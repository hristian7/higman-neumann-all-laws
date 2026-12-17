#!/usr/bin/env python3
"""Check every reported proof's type against the pinned classified law data."""

import argparse
from collections import Counter
import csv
import re
from pathlib import Path
import subprocess

from audit import ALLOWED_AXIOMS, REPORT
from generate_laws import CLASSES, REFERENCE, load_laws


def expected_targets(laws):
    targets = {}
    for law in laws:
        category = law['class']
        if category not in CLASSES:
            continue
        law_id = law['id']
        forward = 'to_hn_finite' if category == 'finite-equivalent' else 'to_hn'
        targets[law_id, forward] = category
        targets[law_id, 'from_hn'] = category
    return targets


def proof_statement(law_id, direction):
    finite = ' [Finite G]' if direction == 'to_hn_finite' else ''
    if law_id == REFERENCE:
        name = f'Equation{REFERENCE}_iff_Equation{REFERENCE}'
        statement = f'Equation{REFERENCE} G ↔ Equation{REFERENCE} G'
    else:
        source, target = (REFERENCE, law_id) if direction == 'from_hn' else (law_id, REFERENCE)
        name = f'Equation{source}_implies_Equation{target}'
        statement = f'Equation{source} G → Equation{target} G'
    full_name = 'HNAllLaws.' + name
    return full_name, f'example : ∀ (G : Type u) [Magma G]{finite}, {statement} := @{full_name}\n'


def verify_statements(case_dir, etp, work_dir):
    laws = load_laws(etp)
    targets = expected_targets(laws)
    with (case_dir / 'PROGRESS.csv').open(newline='', encoding='utf-8') as file:
        rows = list(csv.DictReader(file))
    actual = [(int(row['law_id']), row['direction']) for row in rows]
    if len(actual) != len(targets) or set(actual) != targets.keys():
        raise ValueError('Progress must have exactly the in-scope law directions')
    modules = {'equational_theories.HNAllLaws.' + '.'.join(file.relative_to(case_dir / 'lean').with_suffix('').parts)
               for file in (case_dir / 'lean').rglob('*.lean')}
    statements = set()
    expected_declarations = {}
    counts = Counter()
    for row, key in zip(rows, actual, strict=True):
        status = row['status']
        if status not in {'proved', 'failed', 'skipped'}:
            raise ValueError(f'Unexpected proof status for {key}: {status}')
        counts[targets[key], status] += 1
        if status == 'proved':
            file = Path(row['file'])
            if file.parts[0] != 'lean' or not (case_dir / file).is_file():
                raise ValueError(f'Missing proof source for {key}')
            module = 'equational_theories.HNAllLaws.' + '.'.join(file.with_suffix('').parts[1:])
            name, signature = proof_statement(*key)
            if expected_declarations.setdefault(name, module) != module:
                raise ValueError(f'Inconsistent file entries for {name}')
            statements.add(signature)
    new_laws = [law['id'] for law in laws if law['class'] in CLASSES and law['id'] != REFERENCE]
    model_lemmas = {f'Law{law_id}.models_iff' for law_id in new_laws}
    axiom_names = model_lemmas | {'Law42323216_implies_Law11'} | expected_declarations.keys()
    axiom_commands = [f'#print axioms {name}\n' for name in sorted(axiom_names)]
    imports = ''.join(f'import {module}\n' for module in sorted(modules))
    inventory = """
run_cmd do
  let env ← Lean.getEnv
  for (decl, info) in env.constants do
    if decl.getPrefix == `HNAllLaws && decl.toString.startsWith "HNAllLaws.Equation" then
      if let .thmInfo _ := info then
        if let some origin := env.getModuleIdxFor? decl then
          Lean.logInfo m!"HNDECL {decl} {env.header.moduleNames[origin]!}"

"""
    contents = imports + '\nuniverse u\n\n' + inventory + ''.join(sorted(statements) + axiom_commands)
    file = work_dir / 'Statements.lean'
    file.write_text(contents, encoding='utf-8')
    result = subprocess.run(['lean', '-DwarningAsError=true', str(file)],
                            cwd=etp, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError(result.stdout)
    found = dict(re.findall(r'^HNDECL (\S+) (\S+)$', result.stdout, re.MULTILINE))
    # Intermediate theorems use an explicit prefix. The canonical implication
    # names encode a progress direction, so the two sets must be identical.
    pattern = re.compile(r'HNAllLaws\.Equation(?:\d+_implies_Equation42323216|42323216_implies_Equation\d+|42323216_iff_Equation42323216)$')
    found = {name: module for name, module in found.items() if pattern.fullmatch(name)}
    if found != expected_declarations:
        missing = expected_declarations.items() - found.items()
        extra = found.items() - expected_declarations.items()
        raise ValueError(f'Proof inventory and PROGRESS.csv differ. Missing or moved {sorted(missing)}. Extra or moved {sorted(extra)}.')
    reports = dict(REPORT.findall(result.stdout))
    if reports.keys() != axiom_names:
        raise ValueError('Missing axiom reports for ETP-generated lemmas')
    for name, axioms in reports.items():
        dependencies = {item.strip() for item in axioms.split(',') if item.strip()}
        if extra := dependencies - ALLOWED_AXIOMS:
            raise ValueError(f'{name} uses prohibited axioms {sorted(extra)}')
    print(result.stdout, end='')
    print(f'Matched {len(found)} compiled theorem names and defining modules to PROGRESS.csv.')
    print(f'Checked {len(statements)} theorem signatures and audited {len(reports)} named declarations.')
    for category in sorted(CLASSES):
        tally = ', '.join(f'{counts[category, status]} {status}'
                          for status in ('proved', 'failed', 'skipped'))
        print(f'{category}: {tally}')


def patch_bytes(case_dir, etp):
    patch = []
    for file in sorted((case_dir / 'lean').rglob('*.lean')):
        target = Path('equational_theories/HNAllLaws') / file.relative_to(case_dir / 'lean')
        result = subprocess.run(
            ['git', 'diff', '--no-index', '--no-ext-diff', '--', '/dev/null', str(target)],
            cwd=etp, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        if result.returncode != 1 or not result.stdout:
            raise ValueError(f'Could not export patch for {target}: {result.stderr.decode()}')
        patch.append(result.stdout)
    return b''.join(patch)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('etp', type=Path)
    parser.add_argument('work', type=Path)
    parser.add_argument('--source-root', type=Path)
    parser.add_argument('--write-patch', action='store_true')
    args = parser.parse_args()
    case_dir = Path(__file__).parent.resolve()
    patch = case_dir / 'patches/lean.diff'
    if args.write_patch:
        patch.parent.mkdir(exist_ok=True)
        patch.write_bytes(patch_bytes(case_dir, args.source_root or args.etp))
        return
    verify_statements(case_dir, args.etp, args.work)
    if patch.is_file():
        if patch.read_bytes() != patch_bytes(case_dir, args.source_root or args.etp):
            raise ValueError('Patch differs from the checked Lean sources')
        subprocess.run(['git', 'apply', '--cached', '--check', str(patch)], cwd=args.etp, check=True)
        print('The patch matches the checked files and applies to the pinned ETP index.')


if __name__ == '__main__':
    main()

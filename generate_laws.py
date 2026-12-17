#!/usr/bin/env python3
"""Generate and verify additive Lean declarations from the pinned ETP law data."""

import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess

PIN = '6f6814bdea928079dafad061ee84ca65c7746791'
REFERENCE = 42323216
CLASSES = {'HN-equivalent', 'finite-equivalent'}
HEADER = '''import equational_theories.Equations.All

/-! Generated from ETP's data/Higman-Neumann.json by generate_laws.py. -/

'''


def require_pinned_etp(etp):
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=etp, text=True).strip()
    if head != PIN:
        raise ValueError(f'ETP must be at {PIN}, got {head}')
    subprocess.run(['git', 'diff', 'HEAD', '--quiet', '--exit-code'], cwd=etp, check=True)


def load_laws(etp):
    laws = json.loads((etp / 'data/Higman-Neumann.json').read_text(encoding='utf-8'))
    if len({law['id'] for law in laws}) != len(laws):
        raise ValueError('Duplicate IDs in pinned ETP data')
    return laws


def existing_ids(etp, ids):
    paths = subprocess.check_output(['git', 'ls-files', '-z', '--', '*.lean'], cwd=etp)
    symbol = re.compile(r'\b(?:Equation|Law|equation\s+)(\d+)\b')
    definition = re.compile(r'^\s*equation\s+(\d+)\s*:= ([^\r\n]*)', re.MULTILINE)
    matches = {}
    for path in paths.decode().split('\0'):
        if not path:
            continue
        text = (etp / path).read_text(encoding='utf-8')
        hits = ids.intersection(int(value) for value in symbol.findall(text))
        if not hits:
            continue
        definitions = {int(value): term.lstrip() for value, term in definition.findall(text)}
        for law_id in hits:
            term = definitions.get(law_id)
            if term is None and law_id not in matches:
                raise ValueError(f'Check existing Equation{law_id} or Law{law_id} in {path}')
            if term is not None:
                if law_id in matches:
                    raise ValueError(f'Duplicate ETP declaration for Equation{law_id}')
                matches[law_id] = (path, term)
    return matches


def render(laws, existing):
    lines = []
    for law in laws:
        law_id, statement = law['id'], law['law']
        if law['class'] not in CLASSES:
            continue
        if law_id in existing:
            source, original = existing[law_id]
            if statement != original:
                raise ValueError(f'Equation{law_id} differs from JSON in {source}')
            continue
        if '\n' in statement or '\r' in statement:
            raise ValueError(f'Equation{law_id} is not a single line')
        lines.append(f'equation {law_id} := {statement}\n')
    return HEADER + ''.join(lines)


def verify_ids(etp, laws):
    import sympy

    module = importlib.util.spec_from_file_location('etp_find_equation_id',
                                                    etp / 'scripts/find_equation_id.py')
    numbering = importlib.util.module_from_spec(module)
    module.loader.exec_module(numbering)
    for law in laws:
        actual = numbering.Equation.from_str(law['law']).id
        if actual != law['id']:
            raise ValueError(f"ETP computes ID {actual}, JSON gives {law['id']}")
    print(f'ETP find_equation_id.py with SymPy {sympy.__version__}: {len(laws)}/{len(laws)} match.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('etp', type=Path)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--verify-ids', action='store_true')
    args = parser.parse_args()
    require_pinned_etp(args.etp)
    laws = load_laws(args.etp)
    in_scope = {law['id'] for law in laws if law['class'] in CLASSES}
    existing = existing_ids(args.etp, in_scope)
    if REFERENCE not in existing:
        raise ValueError('The reference declaration must come from ETP')
    contents = render(laws, existing).encode('utf-8')
    output = Path(__file__).with_name('lean') / 'Laws.lean'
    if args.check:
        if contents != output.read_bytes():
            raise ValueError('Generated Lean file differs from the pinned JSON rendering')
    else:
        output.write_bytes(contents)
    print(f'{len(in_scope) - len(existing)} exact JSON declarations, {len(existing)} reused from ETP.')
    if args.verify_ids:
        verify_ids(args.etp, laws)


if __name__ == '__main__':
    main()

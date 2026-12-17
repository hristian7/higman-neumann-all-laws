#!/usr/bin/env python3
"""Build the new modules and check the axioms reported by Lean."""

from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|native_decide|skipKernelTC)\b')
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])$",
                    re.MULTILINE)


def check(paths):
    expected = {}
    for path in paths:
        source = path.read_text(encoding='utf-8')
        if match := FORBIDDEN.search(source):
            sys.exit(f'{path}: forbidden token {match[0]}')
        expected[path] = set(re.findall(r'^#print axioms (\S+)', source, re.MULTILINE))
    targets = ['+' + '.'.join(path.with_suffix('').parts) for path in paths]
    subprocess.run(['lake', 'build', *targets], check=True)
    checked_names = set()
    for path, names in expected.items():
        if not names:
            continue
        result = subprocess.run(['lake', 'env', 'lean', str(path)], stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding='utf-8')
        print(result.stdout, end='', flush=True)
        result.check_returncode()
        found = set()
        for name, axioms in REPORT.findall(result.stdout):
            dependencies = {item.strip() for item in axioms.split(',') if item.strip()}
            if extra := dependencies - ALLOWED_AXIOMS:
                sys.exit(f'{name}: forbidden axioms {sorted(extra)}')
            found.add(name)
        if found != names:
            sys.exit(f'{path}: expected axiom reports {sorted(names)}; got {sorted(found)}')
        checked_names.update(found)
    if not checked_names:
        sys.exit('No theorems were audited')
    print(f'Audited {len(checked_names)} Lean theorem declarations.')


def build_clean(case_dir, check_dir):
    prefix = 'equational_theories.HNAllLaws'
    source_root = check_dir / 'source'
    module_root = source_root / 'equational_theories/HNAllLaws'
    objects = check_dir / 'olean'
    shutil.copytree(case_dir / 'lean', module_root)
    names = {'.'.join(p.relative_to(source_root).with_suffix('').parts): p
             for p in module_root.rglob('*.lean')}
    imports = {m: set(re.findall(r'^import[ \t]+(\S+)', p.read_text(), re.M))
               for m, p in names.items()}
    external = set().union(*imports.values()) - names.keys()
    if unknown := sorted(m for m in external if m.startswith(prefix + '.')):
        raise ValueError(f'Missing case modules: {unknown}')
    if external:
        subprocess.run(['lake', 'build', *('+' + m for m in sorted(external))], check=True)
    lean_path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], text=True).strip()
    # Lean resolves each root module against its first directory. Mirror the pinned
    # ETP objects beside the fresh case objects, with no links to old case outputs.
    package = objects / 'equational_theories'
    package.mkdir(parents=True, exist_ok=True)
    pinned = next(Path(d) / 'equational_theories' for d in lean_path.split(os.pathsep)
                  if (Path(d) / 'equational_theories' / 'Equations' / 'All.olean').is_file())
    for child in pinned.iterdir():
        if child.name != 'HNAllLaws':
            (package / child.name).symlink_to(child)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(objects), lean_path)))
    print(f'Building {len(names)} case modules into empty directory {objects}', flush=True)
    for module in TopologicalSorter({m: deps & names.keys() for m, deps in imports.items()}).static_order():
        path = names[module]
        output = objects / path.relative_to(source_root).with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        print(f'Building {module} with warnings as errors', flush=True)
        result = subprocess.run(
            ['lean', '--root=' + str(source_root), '--tstack=262144', '-DwarningAsError=true',
             '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-Dpp.unicode.fun=true',
             '-o', str(output), str(path)],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env,
        )
        print(result.stdout, end='', flush=True)
        result.check_returncode()
        report = {name: axioms for name, axioms in REPORT.findall(result.stdout)}
        expected = set(re.findall(r'^#print axioms (\S+)', path.read_text(), re.M))
        if report.keys() != expected:
            raise ValueError(f'{module}: expected axiom reports {sorted(expected)}; got {sorted(report)}')
        for name, axioms in report.items():
            dependencies = {item.strip() for item in axioms.split(',') if item.strip()}
            if extra := dependencies - ALLOWED_AXIOMS:
                raise ValueError(f'{name}: forbidden axioms {sorted(extra)}')


if __name__ == '__main__':
    if sys.argv[1] == '--clean':
        build_clean(*(Path(arg).resolve() for arg in sys.argv[2:]))
    else:
        check([Path(arg) for arg in sys.argv[1:]])

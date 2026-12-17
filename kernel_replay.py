#!/usr/bin/env python3
"""Replay every checked case module through the kernel with Lean's leanchecker."""

import os
from pathlib import Path
import re
import subprocess
import sys


def run(modules):
    print(f'leanchecker: replaying {len(modules)} case modules', flush=True)
    result = subprocess.run(['leanchecker', '--verbose', *modules],
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                            env=dict(os.environ, LEAN_NUM_THREADS='2'))
    print(result.stdout, end='', flush=True)
    if result.returncode == 0:
        replayed = set(re.findall(r'^replaying (\S+)$', result.stdout, re.MULTILINE))
        if replayed != set(modules):
            raise ValueError(f'Unexpected leanchecker coverage: {sorted(replayed)}')
    return result


def check(source_root):
    modules = sorted('.'.join(path.relative_to(source_root).with_suffix('').parts)
                     for path in (source_root / 'equational_theories/HNAllLaws').rglob('*.lean'))
    if not modules:
        raise ValueError('No case modules submitted to leanchecker')
    result = run(modules)
    if result.returncode in {-9, 137} or re.search(r'out of memory|bad_alloc|memory limit', result.stdout, re.I):
        print('Combined leanchecker run was killed or exhausted memory. Replaying module by module.', flush=True)
        for module in modules:
            run([module]).check_returncode()
    else:
        result.check_returncode()
    print(f'leanchecker passed for all declarations in {len(modules)} case modules.')


if __name__ == '__main__':
    check(Path(sys.argv[1]))

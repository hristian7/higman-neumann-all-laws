#!/usr/bin/env python3
"""Audit the full Lean sources and the added lines of the distribution patch."""

from pathlib import Path
import re
import sys

FORBIDDEN = re.compile(r'\b(?:sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|set_option|skipKernelTC)\b')
# Work-limit settings are allowed only in scoped form, on the line directly above a theorem.
# A work limit can only make a build fail; it cannot make Lean accept a proof. Every other set_option is forbidden.
WORK_LIMIT = re.compile(r'^set_option (?:maxHeartbeats|maxRecDepth) [0-9]+ in$')
DECLARATION = re.compile(r'^(?:theorem|lemma) ')


def check_lines(label, lines):
    lines = list(lines)
    allowed = 0
    for index, (number, line) in enumerate(lines):
        if WORK_LIMIT.match(line):
            following = lines[index + 1][1] if index + 1 < len(lines) else ''
            if not DECLARATION.match(following):
                raise ValueError(f'{label}:{number}: work-limit setting not directly above a theorem')
            allowed += 1
            continue
        if hit := FORBIDDEN.search(line):
            raise ValueError(f'{label}:{number}: forbidden token {hit[0]}')
    return allowed


def check(case_dir):
    sources = sorted(case_dir.rglob('*.lean'))
    if not sources:
        raise ValueError('No Lean files found for policy scan')
    limits = 0
    for source in sources:
        limits += check_lines(source, enumerate(source.read_text(encoding='utf-8').splitlines(), 1))
    patch = case_dir / 'patches/lean.diff'
    added = []
    in_hunk = False
    for number, line in enumerate(patch.read_text(encoding='utf-8').splitlines(), 1):
        if line.startswith('diff --git '):
            in_hunk = False
        elif line.startswith('@@ '):
            in_hunk = True
        elif in_hunk and line.startswith('+'):
            added.append((number, line[1:]))
    if not added:
        raise ValueError('No added patch lines found for policy scan')
    patch_limits = check_lines(patch, added)
    if patch_limits != limits:
        raise ValueError(f'Work-limit settings differ: {limits} in sources, {patch_limits} in the patch')
    print(f'Policy scan passed for {len(sources)} Lean files and {len(added)} added patch lines; '
          f'{limits} scoped work-limit settings, each directly above a theorem.')


if __name__ == '__main__':
    check(Path(sys.argv[1]))

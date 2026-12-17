#!/usr/bin/env python3
"""Run the ETP Vampire translator without its hard-coded four-operation batch driver."""

import argparse
import ast
from pathlib import Path
import re
import subprocess

TRANSLATOR = Path('equational_theories/Generated/VampireProven/src/vampire_proofs.py')
TRANSLATOR_FUNCTIONS = {'natural_sort', 'leanifyS', 'leanifyP', 'leanify'}
REFERENCE = 42323216
GROUND_DEFINITION = re.compile(r'(\d+)\. (sF\d+) = (.+) \[function_definition\]')


def load_translator(etp, goal_id, goal_arity):
    path = etp / TRANSLATOR
    tree = ast.parse(path.read_text(encoding='utf-8'), filename=str(path))
    functions = [node for node in tree.body
                 if isinstance(node, ast.FunctionDef) and node.name in TRANSLATOR_FUNCTIONS]
    if {node.name for node in functions} != TRANSLATOR_FUNCTIONS:
        raise ValueError(f'Unexpected ETP translator functions in {path}')
    bindings = {'re': re, 'eqs': {goal_id - 1: goal_arity}, 'count_vars': int}
    exec(compile(ast.Module(body=functions, type_ignores=[]), str(path), 'exec'), bindings)
    original_step = bindings['leanifyP']

    def translate_step(inference):
        if inference.startswith('local definition '):
            return 'rfl'
        if match := re.match(r'definition (?:folding|unfolding) (\d+)', inference):
            return f'mod_symm eq{match[1]}'
        if match := re.fullmatch(r'reorient equations (\d+)', inference):
            return f'mod_symm (eq{match[1]} ..)'
        return original_step(inference)

    bindings['leanifyP'] = translate_step
    return bindings['leanify']


def skolem_names(statement):
    # ETP's printer treats identifiers beginning with sK as local constants.
    return re.sub(r'\bsF(\d+)\b', r'sKf\1', statement)


def normalize_vampire_output(proof):
    """Adapt Vampire 5 quantified clauses and inference spelling to the ETP parser."""
    for line in proof.splitlines():
        if definition := GROUND_DEFINITION.fullmatch(line):
            number, symbol, term = definition.groups()
            yield f'{number}. {skolem_names(symbol)} = {skolem_names(term)} [local definition {number}]'
            continue
        match = re.fullmatch(r'(\d+)\. (.*?) \[([a-z_]+) ([^\]]*)\](?: \{.*)?', line)
        if not match:
            continue
        number, statement, rule, details = match.groups()
        if rule in {'input', 'input_conjecture', 'conjecture_negation',
                    'ennf_transformation', 'skolemize', 'rectify', 'flattening',
                    'foolelim', 'negated_conjecture'}:
            continue
        statement = re.sub(r'^! \[[^\]]+\]: ', '', statement)
        parents = re.match(r'\d+(?:,\d+)*', details)
        if parents is None:
            raise ValueError(f'Unsupported proof line: {line}')
        if rule in {'forward_subsumption_resolution', 'backward_subsumption_resolution'}:
            rule = 'subsumption_resolution'
        yield f'{number}. {skolem_names(statement)} [{rule.replace("_", " ")} {parents[0]}]'


def add_ground_definitions(lean, proof, format_statement):
    definitions = []
    for line in proof.splitlines():
        if match := GROUND_DEFINITION.fullmatch(line):
            _, symbol, term = match.groups()
            rendered = format_statement(skolem_names(term))
            if not rendered.startswith(': '):
                raise ValueError(f'Non-ground Vampire definition {line}')
            definitions.append(f'  let {skolem_names(symbol)} : G := {rendered[2:]}\n')
    return re.sub(r'(^  obtain ⟨[^\n]+:= nh\n)',
                  lambda match: match[0] + ''.join(definitions), lean, count=1, flags=re.MULTILINE)


def translate(etp, proof, source, target, arity):
    if '% SZS status Theorem ' not in proof:
        raise ValueError('Vampire did not report a theorem')
    normalized = '\n'.join(normalize_vampire_output(proof))
    leanify = load_translator(etp, target, arity)
    theorem = leanify(normalized, {'lhs': f'Equation{source}', 'rhs': f'Equation{target}'})
    theorem = add_ground_definitions(theorem, proof, leanify.__globals__['leanifyS'])
    if not theorem.strip().splitlines()[-1].strip().startswith('subsumption '):
        raise ValueError('The ETP translator did not emit a final contradiction')
    return theorem


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('etp', type=Path)
    parser.add_argument('vampire', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    problem = Path(__file__).with_name('replay.p')
    proof = subprocess.run(
        [str(args.vampire.resolve()), '--proof_extra', 'full', '-t', '10', str(problem)],
        capture_output=True, text=True, check=True,
    ).stdout
    template = '''import equational_theories.Superposition
import equational_theories.Equations.All
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.ByContra

namespace HNAllLaws.Replay

'''
    theorem = translate(args.etp, proof, REFERENCE, 11, 2)
    args.output.write_text(template + theorem + '''end HNAllLaws.Replay

#print axioms HNAllLaws.Replay.Equation42323216_implies_Equation11
''', encoding='utf-8')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Export exact finite data; this script grants no Lean proof credit."""
from pathlib import Path
import hashlib
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'evidence/target-selection/certificates/coinvariant_test.py'
spec = importlib.util.spec_from_file_location('exact_original_generator', SOURCE)
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)

def integers(matrix):
    assert all(x.denominator == 1 for row in matrix for x in row)
    return [[int(x) for x in row] for row in matrix]

def sparse(matrix):
    return [[i, j, str(x)] for i, row in enumerate(matrix)
            for j, x in enumerate(row) if x]

record = {
    'generator_source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    'basis': model.basis,
    'basis_order': 'lexicographic exponent tuples (0,a,b,c), c fastest',
    'source_dot_sign': 'x_source_i=-Z_i',
    'source_cross_relation': 'S_i*x_source_(i+1)-x_source_i*S_i=I',
    'Z': [integers(matrix) for matrix in model.X],
    'S': [integers(matrix) for matrix in model.S],
    'Z_sparse': [sparse(matrix) for matrix in model.X],
    'S_sparse': [sparse(matrix) for matrix in model.S],
    'finite_checks_executed_by_python': model.checks,
    'lean_verification': False,
}
for j, matrix in enumerate(model.Mons):
    assert [matrix[i][0] for i in range(24)] == [int(i == j) for i in range(24)]
record['cyclic_column_checks'] = 24
out = ROOT / 'data/raw-generators.json'
out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'file': str(out), 'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
                  'Z_nonzero': [len(sparse(m)) for m in model.X],
                  'S_nonzero': [len(sparse(m)) for m in model.S],
                  'cyclic_columns': 24}))

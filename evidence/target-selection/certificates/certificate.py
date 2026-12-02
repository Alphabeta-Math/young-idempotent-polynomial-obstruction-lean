#!/usr/bin/env python3
"""Construct/verify exact certificate for the fixed seminormal example."""
from fractions import Fraction as F
from functools import reduce
from math import gcd,lcm
from pathlib import Path
import json,hashlib,sys
import coinvariant_test as c
T=((0,3),(1,),(2,));S=((0,1),(2,3));R=((0,1,2),(3,))
mode=sys.argv[1] if len(sys.argv)>1 else 'seminormal'
fn=c.seminormal if mode=='seminormal' else lambda t:c.young(t,mode)
et,es,er=map(fn,(T,S,R))
columns=[c.flatten(c.mul(c.mul(et,M),er)) for M in c.Mons]
target=c.flatten(c.mul(c.mul(c.mul(c.mul(et,c.X[0]),es),c.X[0]),er))
span=c.Span()
for v in columns:span.put(v)
rem=span.remainder(target);assert rem
k=min(rem)
# Coordinate k of the exact echelon remainder is a rational dual functional.
L={k:F(1)}
for pivot,row in reversed(list(span.pivots.items())):
 a=sum(L.get(i,0)*x for i,x in row.items())
 L[pivot]=L.get(pivot,0)-a
 L={i:x for i,x in L.items() if x}
den=lcm(*(x.denominator for x in L.values()))
ints={i:int(x*den) for i,x in L.items()}
g=reduce(gcd,ints.values());ints={i:x//g for i,x in ints.items()}
# Coefficients outside the full image are certified directly, no rank routine needed.
def value(v):return sum(x*v[i] for i,x in ints.items())
assert all(value(v)==0 for v in columns)
assert value(target)!=0
if value(target)<0:ints={i:-x for i,x in ints.items()}
# With source convention dots act as -X. Every degree-d monomial is multiplied
# by (-1)^d, and the two-dot target is unchanged, so this exact same L certifies it.
assert all(value(tuple((-1)**sum(a)*x for x in v))==0 for a,v in zip(c.basis,columns))
source_target=c.flatten(c.mul(c.mul(c.mul(c.mul(et,c.scale(c.X[0],-1)),es),c.scale(c.X[0],-1)),er))
assert source_target==target
out={
 'n':4,'field':'Q','source_cross_relation':'s_i x_(i+1) - x_i s_i = 1',
 'source_representation':'x_i acts by negative multiplication, s_i=swap_i+divided_difference_i',
 'shape_chain':[[2,1,1],[2,2],[3,1]],'tableau_labels':'one-based',
 'T':[[1,4],[2],[3]],'S':[[1,2],[3,4]],'R':[[1,2,3],[4]],
 'idempotents':mode,'idempotent_details':'JM spectral recursion' if mode=='seminormal' else 'row symmetrizer times column antisymmetrizer divided by hook product',
 'P':'x1','Q':'x1','artin_basis':c.basis,
 'matrix_flattening':'row-major, zero-based coordinate = 24*row+column',
 'polynomial_image_rank':len(span.pivots),'dual_integer_coefficients':{str(i):x for i,x in ints.items()},
 'dual_on_all_24_monomial_images':[str(value(v)) for v in columns],
 'dual_on_target':str(value(target)),
 'columns':[[str(x) for x in v] for v in columns],
 'target':[str(x) for x in target],
 'representation_relation_checks':c.checks,'idempotency_checked':True,
 'source_sign_transport_checked':True,
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'matrix_generator_sha256':hashlib.sha256(Path(c.__file__).read_bytes()).hexdigest()
}
p=Path(__file__).with_suffix('.json') if mode=='seminormal' else Path(__file__).with_name('certificate-'+mode+'.json');p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ('columns','target','dual_on_all_24_monomial_images')},indent=2))

"""Independent direct polynomial-action check of the five-entry certificate.
No matrices or numerical elimination, and no import from the other worker's code.
"""
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from pathlib import Path
import json
Q=Fraction
n=4
zero_exp=(0,0,0,0)
def add(f,g,c=Q(1)):
 h=dict(f)
 for a,v in g.items():
  h[a]=h.get(a,Q(0))+c*v
  if not h[a]:del h[a]
 return h
@cache
def weak_compositions(total,count):
 if count==1:return ((total,),)
 return tuple((a,)+b for a in range(total+1) for b in weak_compositions(total-a,count-1))
@cache
def normal_monomial(a):
 # Leading monomials x_i^i of the triangular complete-symmetric Groebner basis.
 bad=next((i for i in range(n) if a[i]>=i+1),None)
 if bad is None:return {a:Q(1)}
 answer={}
 for b in weak_compositions(bad+1,n-bad):
  if b[0]==bad+1:continue
  c=list(a);c[bad]-=bad+1
  for j,d in enumerate(b,bad):c[j]+=d
  answer=add(answer,normal_monomial(tuple(c)),Q(-1))
 return answer
def normal(f):
 h={}
 for a,c in f.items():h=add(h,normal_monomial(a),c)
 return h
def multiply(f,g):
 h={}
 for a,c in f.items():
  for b,d in g.items():
   ab=tuple(x+y for x,y in zip(a,b));h[ab]=h.get(ab,Q(0))+c*d
 return normal(h)
def simple(i,f):
 # tau_i = variable swap + (1-swap)/(x_i-x_(i+1)).
 h={}
 for a,c in f.items():
  b=list(a);b[i],b[i+1]=b[i+1],b[i];h=add(h,{tuple(b):c})
  r,s=a[i],a[i+1]
  if r>s:
   for k in range(r-s):
    b=list(a);b[i],b[i+1]=r-1-k,s+k;h=add(h,{tuple(b):c})
  elif s>r:
   for k in range(s-r):
    b=list(a);b[i],b[i+1]=s-1-k,r+k;h=add(h,{tuple(b):-c})
 return normal(h)
def action(p,f):
 p=list(p)
 while True:
  i=next((i for i in range(n-1) if p[i]>p[i+1]),None)
  if i is None:return f
  f=simple(i,f);p[i],p[i+1]=p[i+1],p[i]
def group(blocks):
 for choices in product(*(permutations(b) for b in blocks)):
  p=list(range(n))
  for b,c in zip(blocks,choices):
   for i,j in zip(b,c):p[i]=j
  yield tuple(p)
def sign(p):return (-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
def young(tableau,f):
 rows=tableau;cols=tuple(tuple(r[j] for r in rows if j<len(r)) for j in range(len(rows[0])))
 h={}
 for p in group(cols):h=add(h,action(p,f),Q(sign(p)))
 k={}
 for p in group(rows):k=add(k,action(p,h))
 hooks=1
 for i,r in enumerate(rows):
  for j in range(len(r)):hooks*=len(r)-j+sum(j<len(s) for s in rows[i+1:])
 return {a:c/hooks for a,c in k.items()}
T=((0,3),(1,),(2,));S=((0,1),(2,3));R=((0,1,2),(3,))
monomials=list(product(range(1),range(2),range(3),range(4)))
x1={(1,0,0,0):Q(1)}
def sandwich(F,f):return young(T,multiply(F,young(R,f)))
def triple(f):return young(T,multiply(x1,young(S,multiply(x1,young(R,f)))))
weights=[(1,0,-169),(2,0,-209),(3,0,-2),(1,1,32),(2,1,39)]
def certificate(op):
 outputs={k:op({(0,0,0,k):Q(1)}) for k in [1,2,3]}
 return sum(Q(c)*outputs[k].get((0,0,0,j),Q(0)) for k,j,c in weights)
values=[]
for a in monomials:
 v=certificate(lambda f,a=a:sandwich({a:Q(1)},f));assert not v;values.append(str(v))
target=certificate(triple);assert target==Q(13,4)
record={'method':'direct polynomial dictionaries, no imported matrices or row elimination','relation_convention':'tau_i*x_i-x_(i+1)*tau_i=1','Young_convention':'row symmetrizer times column antisymmetrizer, divided by hook product','T':T,'S':S,'R':R,'all24_basis_image_values':values,'target_value':str(target),'certificate':'-169 const(A x4)-209 const(A x4^2)-2 const(A x4^3)+32 coeff_x4(A x4)+39 coeff_x4(A x4^2)','scope':'all polynomials in the coinvariant quotient, hence a necessary obstruction to any polynomial collapse in H4'}
Path(__file__).with_suffix('.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))

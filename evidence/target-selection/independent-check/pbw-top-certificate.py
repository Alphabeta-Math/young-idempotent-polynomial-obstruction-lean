from fractions import Fraction as Q
from itertools import permutations,product
from pathlib import Path
import json
n=4
T=((0,3),(1,),(2,));S=((0,1),(2,3));R=((0,1,2),(3,))
def comp(a,b):return tuple(a[b[i]] for i in range(n))
def group(blocks):
 for choices in product(*(permutations(b) for b in blocks)):
  p=list(range(n))
  for b,c in zip(blocks,choices):
   for i,j in zip(b,c):p[i]=j
  yield tuple(p)
def sign(p):return (-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
def young(tableau):
 cols=tuple(tuple(r[j] for r in tableau if j<len(r)) for j in range(len(tableau[0])))
 hook=1
 for i,row in enumerate(tableau):
  for j in range(len(row)):hook*=len(row)-j+sum(j<len(s) for s in tableau[i+1:])
 out={}
 for a in group(tableau):
  for b in group(cols):
   w=comp(a,b);out[w]=out.get(w,Q(0))+Q(sign(b),hook)
 return out
ET,ES,ER=map(young,[T,S,R]);top={}
for a,ca in ET.items():
 for b,cb in ES.items():
  ab=comp(a,b);xs=tuple(sorted((a[0],ab[0])))
  for c,cc in ER.items():
   key=(comp(ab,c),xs);top[key]=top.get(key,Q(0))+ca*cb*cc
nonzero={key:v for key,v in top.items() if v};identity=tuple(range(n))
rows=[{'group':list(w),'variable_pair':[i+1 for i in xs],'coefficient':str(c)} for (w,xs),c in sorted(nonzero.items())]
selected=[r for r in rows if tuple(r['group'])==identity]
record={'convention':'associated-graded PBW, polynomial left and group right; permutations as maps composed a after b','T':T,'S':S,'R':R,'target':'eT*x1*eS*x1*eR','degree2_nonzero_coefficient_count':len(rows),'identity_group_coefficient':selected,'first_nonzero':rows[0] if rows else None}
Path(__file__).with_suffix('.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))

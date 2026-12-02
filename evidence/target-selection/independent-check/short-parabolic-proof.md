> Historical exploration: superseded by parabolic-pbw-obstruction.md, whose proof requires no deformed antisymmetrizer identity.

# MO469530: short parabolic PBW obstruction (row-column convention)

This is a research proof, conditional only on adopting the standard normalized row-symmetrizer/column-antisymmetrizer meaning of the source's Young idempotents. It does not settle that terminology question. The source convention below is `s_i x_(i+1)-x_i s_i=1`. Replacing all x by -x gives the other convention; the degree-two symbol and obstruction are unchanged.

Let H4 have its ordinary PBW filtration, with polynomial degree1 and group degree0. Its associated graded algebra is C[x1,x2,x3,x4] semidirect C[S4]. Put J=S_{123}, t=(14),

A=sum_(w in J) sign(w) w,    P=sum_(w in J) w,
Delta=(x1-x2)(x1-x3)(x2-x3),
Delta_plus=(x1-x2+1)(x1-x3+1)(x2-x3+1).

For the standard tableaux

T=((1,4),(2),(3)), S=((1,2),(3,4)), R=((1,2,3),(4)),

the normalized row-column Young idempotents are

 eT=(1+t)A/8,
 eS=(1+(12))(1+(34))(1-(13))(1-(24))/12,
 eR=P(1-t)/8.

Their shapes211<22<31 form a saturated two-step dominance chain: the entire dominance chain of partitions of4 is1111<211<22<31<4.

## Exact parabolic antisymmetrizer identity, for every polynomial F

Write sigma_i for ordinary variable permutation, d_i=x_i-x_(i+1), and D_i=(1-sigma_i)/d_i. The polynomial representation of the source convention is tau_i=sigma_i-D_i. Then

 A F P = Delta_plus * G * P,    G=Alt_J(F)/Delta,

where Alt_J(F)=sum sign(w) sigma_w(F). In particular G is an actual J-symmetric polynomial, not a rational function.

Here is a proof requiring no unproved specialization principle. First prove the operator identity

 sum_(w in J) sign(w) tau_w = (Delta_plus/Delta) Alt_J

inside the rational crossed-product algebra C(x1,x2,x3,x4) semidirect J. Denote the left side by B. Since B(tau_i+1)=0 and

 tau_i+1=(1+sigma_i) M_(1-1/d_i),

with the multiplication operator on the right invertible over the rational field, B(1+sigma_i)=0. Thus B=c Alt_J for one rational function c: right multiplication by each simple permutation changes every group coefficient's sign.

To identify c, apply B to Delta. Let f=B(Delta). Each tau_i preserves polynomial degree, and its degree-preserving part is sigma_i. Hence f has degree at most3 and leading homogeneous term6Delta. Also tau_i f=-f gives

 (d_i+1) sigma_i(f)=-(d_i-1) f.

Consequently x1-x2+1 and x2-x3+1 divide f. Applying sigma_2 to the first divisibility shows x1-x3+1 divides sigma_2(f). The displayed equation for i=2 then implies x1-x3+1 divides (x2-x3-1)f; those linear polynomials are relatively prime, so x1-x3+1 divides f. The three factors are pairwise relatively prime. Therefore Delta_plus divides f; the degree bound and leading coefficient force f=6Delta_plus. Since Alt_J(Delta)=6Delta, c=Delta_plus/Delta, as claimed. Finally Alt_J(F) is alternating, hence divisible by Delta; the quotient G is J-symmetric and polynomial.

To transfer the operator identity into H4, PBW implies C[x]P is a free rank-one polynomial space with element F P corresponding to F. Commuting a simple group generator past F shows that its left action on this space is exactly tau_i. Thus A F P=(B F)P. No faithfulness of an arbitrary finite representation is assumed.

## Every nonzero eT F eR has PBW degree at least3

The preceding identity gives

 eT F eR = (1+t) Delta_plus G P(1-t)/64.

If G=0 this vanishes. Otherwise let g be the top homogeneous part of G and h=Delta*g. The putative degree(deg G+3) symbol is

 (1+t) h P(1-t)/64

in the ordinary crossed product. Its coefficient at the identity permutation is (h-t(h))/64: only the first and fourth expanded terms can contribute the identity.

This coefficient is nonzero. Indeed, h is J-alternating. If t(h)=h, putting r=(12) gives r(h)=-h and (tr)(h)=-h. But tr is a3-cycle, so (tr)^3=1 would give h=-h, forcing h=0 in characteristic0. This contradicts G nonzero. Thus the symbol is nonzero, and the sandwich has exact PBW degree deg G+3, at least3. This argument covers arbitrary-degree polynomials F, including those whose highest part is killed by the divided antisymmetrizer.

## The proposed triple product has exact PBW degree2

Let W=eT x1 eS x1 eR. Its filtration degree is at most2. Compute its symbol in the ordinary crossed product. The coefficient of x1^2*(34) is1/256.

For completeness the coefficient can be checked without large matrices. A contributing triple (a,b,c) of group terms in eT,eS,eR must satisfy a(1)=b(1)=1 and abc=(34). The first condition leaves a in{1,(23)} and b in{1,(24),(34),(34)(24)}. Exactly three combinations have c in the support of eR:

 (a,b,c)=(1,(34),1),
 ((23),(24),(23)),
 ((23),(34)(24),1).

Every one has positive product of signs. Each contributes1/(8*12*8)=1/768, and all other combinations fail the support condition. Their sum is3/768=1/256. Therefore W is nonzero and has exact PBW degree2.

It follows that there is no polynomial F such that W=eT F eR. This completely refutes universal polynomial collapse under the declared normalized row-column convention. It makes no claim about Koszulity, and no claim that the same three tableaux work unchanged for every other definition of Young idempotents.

## Independent calculation and theory role

`pbw-top-certificate.py/.json` computes only the associated-graded group coefficient above, independently of the24-dimensional coinvariant calculation. `direct-polynomial-certificate.py/.json` separately checks the full deformation using direct polynomial operations and finds a functional value13/4 versus0 on all24 polynomial images.

The parabolic subgroup J is substantive here: its sign and trivial projectors force a degree-three deformed Vandermonde in the collapsed corner. The extra middle projector permits a nonzero degree-two path. Diagrammatically this is a dot-sliding/projector calculation. This is the precise useful parabolic/string-diagram role; it does not require importing a full Mackey theory or claiming a new categorical functor.

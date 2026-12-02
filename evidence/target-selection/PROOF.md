# Independently validated short obstruction for MO469530

Source: Fan Zhou, “How to multiply dots with Young idempotents in the degenerate affine Hecke algebra (type A)”, MathOverflow469530,19April2024, https://mathoverflow.net/questions/469530. Fresh StackExchange API question/answers/comments are saved beside this report: no answers and no comments returned. This report concerns the universal existence of a polynomial F in the displayed sandwich identity. The term “Young idempotent” must explicitly mean the standard normalized row-symmetrizer times column-antisymmetrizer for the result below. Source-semantic/prior-work review remains separate.

## Proposition

In the type-A degenerate affine Hecke algebra H4 over C, there are standard tableaux of a saturated dominance chain211<22<31 and polynomials P=Q=x1 such that

 eT x1 eS x1 eR != eT F eR

for every polynomial F. This is true for either sign convention in the cross relation. More generally the same argument works for every scalar deformation parameter for which the usual PBW presentation is used.

### Explicit idempotents

Use permutations composed right factor first. Let J=S_{123}, t=(14),

 A=sum_(w in J) sign(w)w,    B=sum_(w in J)w.

Take the standard tableaux

 T=((1,4),(2),(3)),
 S=((1,2),(3,4)),
 R=((1,2,3),(4)).

Their hook products are8,12,8, respectively. Their normalized row-column Young idempotents are

 eT=(1+t)A/8,
 eS=(1+(12))(1+(34))(1-(13))(1-(24))/12,
 eR=B(1-t)/8.

They are idempotents by the ordinary Young symmetrizer identity. The five partitions of4 form the dominance chain1111<211<22<31<4, so the source's tight-chain requirement holds.

### Proof: a degree gap for every collapsed sandwich

Give H4 its PBW filtration with deg(xi)=1 and deg(w)=0. Its associated graded algebra is the ordinary polynomial crossed product C[x1,x2,x3,x4] semidirect C[S4].

For an arbitrary polynomial F, normal-order A F B using PBW. Every resulting group term lies in J: moving dots past a word in the generators(12),(23) never introduces group terms outside J. Right multiplication by any u in J fixes A F B because B u=B. Uniqueness of PBW coefficients therefore implies the exact identity

 A F B=D_F(x) B

for one actual polynomial D_F, with no localization or rational coefficients.

If D_F=0, then eT F eR=0. Otherwise let h be the highest homogeneous part of D_F. Left multiplication by each simple reflection r in J negates A F B. In the associated graded algebra, using rB=B, this gives r(h)B=-hB, hence r(h)=-h by PBW. Thus h is J-alternating. In characteristic0 it is divisible by

 (x1-x2)(x1-x3)(x2-x3),

so deg D_F>=3.

Now

 eT F eR=(1+t)D_F B(1-t)/64.

The prospective highest-degree symbol is (1+t)hB(1-t)/64. Its coefficient at the identity permutation is (h-t(h))/64: the middle terms have group support Jt or tJ, neither containing the identity, and the first/fourth terms contribute h and -t(h).

This coefficient cannot vanish. If t(h)=h, put r=(12). Since r(h)=-h, (tr)(h)=-h. But tr has order3, so h=(tr)^3(h)=-h, contradicting h!=0 over C. Hence the highest symbol survives. Every nonzero collapsed sandwich eT F eR has PBW degree exactly deg D_F and in particular at least3. This argument handles arbitrary-degree F and all cancellations inside A F B; it makes no assumption about the leading part of F itself.

### Proof: the proposed triple product has degree2

Let W=eT x1 eS x1 eR. It has filtration degree at most2. Compute its symbol in the ordinary crossed product. The coefficient of x1^2*(34) is1/256.

Indeed a contributing triple(a,b,c) of group terms in eT,eS,eR must satisfy a(1)=b(1)=1 and abc=(34). The first conditions leave

 a in{1,(23)},
 b in{1,(24),(34),(34)(24)}.

Of these eight possibilities, exactly three have c=(ab)^(-1)(34) in the support J union Jt of eR:

| a | b | c | Product of Young-symmetrizer coefficient signs |
|---|---|---|---|
| 1 | (34) | 1 | + |
| (23) | (24) | (23) | + |
| (23) | (34)(24) | 1 | + |

Each contributes1/(8*12*8)=1/768, so the coefficient is3/768=1/256. Therefore W is nonzero and has exact PBW degree2. It cannot equal any nonzero collapsed sandwich, whose degree is at least3, and it cannot equal a zero one. This proves the proposition.

## Scope and actual theory role

The proof uses only ordinary Young idempotents, the PBW theorem, and the proper Young/parabolic subgroup S3 inside S4. Its substantive mechanism is the degree-three alternating factor forced between the parabolic sign and trivial projectors, while an inserted middle projector supports a nonzero degree-two path. This is a precise dot/projector and parabolic calculation; full Mackey decomposition and extra categorical claims are unnecessary.

The source's end goal concerning a particular subalgebra's grading, quadraticity, or Koszulity is not refuted by this example; no such subalgebra was specified in the question. The result refutes universal polynomial collapse under the declared idempotent convention.

## General computational answer

For fixed idempotents and P,Q, actual polynomial existence is an exact finite module-membership problem over Z=C[x]^S4 (and likewise over the symmetric center for general n). The polynomial algebra is free of rank n! over Z, and Hn is free of rank(n!)^2 over Z by PBW. Express eT b eR for the finitely many Artin/Schubert basis elements b and the proposed triple product in this central PBW basis. A module Gröbner-basis computation decides whether the latter is in their Z-span and, if so, returns F. Solving only after passing to Frac(Z) permits central-rational F and is a different question. This gives a general method without claiming that a collapsed F always exists or that the resulting relations are quadratic.

## Calculation evidence and independence

`pbw-top-certificate.py/.json` independently computes the degree-two group coefficient1/256; it does not use a finite quotient or matrices. `direct-polynomial-certificate.py/.json` independently evaluates direct polynomial actions in the coinvariant quotient, with no imported matrices or elimination, and verifies a separating functional value13/4 versus0 on all24 polynomial basis images. The short proof above no longer needs the quotient calculation or any deformed Vandermonde identity.

The earlier `short-parabolic-proof.md` explored an unnecessary deformed antisymmetrizer formula; this report supersedes it and deliberately avoids that extra supplier.

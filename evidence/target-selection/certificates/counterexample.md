# MO469530: exact n=4 obstruction to the requested polynomial collapse

The requested collapse does not always exist. The example below uses the tight dominance chain (2,1,1)<(2,2)<(3,1), standard tableaux

- T: first row 1,4; second row 2; third row 3;
- S: first row 1,2; second row 3,4;
- R: first row 1,2,3; second row 4;

and P=Q=x1. For both conventional normalized row-column Young symmetrizers and seminormal primitive orthogonal idempotents, there is no complex polynomial F with eT x1 eS x1 eR=eT F eR.

This is a negative answer to the proposed general existence of F. It does not classify all triples that do admit F, compute the author's unspecified subalgebra, or settle the subsequent desired Koszulity application.

## Source scope and status

The complete current MO question and empty answer/comment lists are preserved in source-question.json/.txt, source-answers.json and source-comments.json. The source says exactly that T,S,R are standard tableaux with a tight dominance chain, and asks for F in the displayed sandwich identity. It does not impose further restrictions on the chosen tableaux. It does not define the idempotent convention; the two explicit conventions below are therefore distinguished.

The captured current LTS response lts-status.json says unformalized and records no solution. Parent/other reviewer handle the separate current-PR and later-literature eligibility search; this computation itself makes no exhaustive absence-of-prior-work claim. No Lean compilation or publication was performed.

The author's documented cross-relation convention is s_i x_(i+1)-x_i s_i=1. This test explicitly uses that convention. The question's observation about symmetric polynomials is not used to assert that an arbitrary full-algebra identity can be reduced modulo the positive center. Instead, we apply a genuine representation with center specialized to zero. An equality in the full algebra would hold in this representation, so a failure here rules out the equality in the full algebra.

## A finite representation and a polynomial spanning set

Let V=Q[z1,z2,z3,z4]/(e1,e2,e3,e4), with the e_j the positive elementary symmetric polynomials in z. Extend scalars to C at the end. Write sigma_i for exchange of z_i,z_(i+1), and partial_i=(1-sigma_i)/(z_i-z_(i+1)). Represent the source generators by

    x_i = negative multiplication by z_i,
    s_i = sigma_i + partial_i.

The symmetric ideal is stable because sigma_i fixes each e_j and partial_i(e_j f)=e_j partial_i(f). These operators satisfy the symmetric-group relations, commuting dots, and s_i x_(i+1)-x_i s_i=1. The matrix implementation checks the defining relations on every basis vector (28 exact matrix identities, including the symmetric specialization and both displayed sign conventions). This is a 24-dimensional representation; no faithfulness of this quotient is needed.

A lexicographic Groebner basis of the ideal, z1>z2>z3>z4, is

    h1(z1,z2,z3,z4), h2(z2,z3,z4), h3(z3,z4), h4(z4).

Here h_r is the complete homogeneous symmetric polynomial of degree r. For completeness, multiplying the series for h_r(z_i,...,z4) by product_(j=1)^4(1-z_j t) leaves product_(j<i)(1-z_j t), whose degree is i-1. The coefficient of t^i expresses h_i(z_i,...,z4) as (-1)^(i+1)e_i plus a combination of e1,...,e_(i-1). Thus these triangular generators and e1,...,e4 generate the same ideal. Their leading monomials z_i^i are pairwise relatively prime, so they form a Groebner basis.

Consequently the 24 monomials z2^a z3^b z4^c with 0<=a<2, 0<=b<3, 0<=c<4 form a basis. Every polynomial operator is a linear combination of these multiplication operators. The source dots act by -z, so each source monomial differs from the corresponding z-monomial by only a sign.

For a linear operator A on V define its five selected entries as

    v(A) = ([1]A(z4), [1]A(z4^2), [1]A(z4^3),
            [z4]A(z4), [z4]A(z4^2)).

These are matrix entries A[0,1],A[0,2],A[0,3],A[1,1],A[1,2] in the product-ordered Artin basis beginning 1,z4,z4^2,z4^3,... . The coefficient notation refers to the unique Artin normal form.

## Conventional row-column Young idempotents

Let A3=sum_(tau in S_{1,2,3}) sign(tau) tau and B3=sum_(tau in S_{1,2,3}) tau. With permutations multiplied as composition of operators, take

    eT=(1+(14)) A3 /8,
    eR=B3 (1-(14)) /8,
    eS=(1+(12))(1+(34))(1-(13))(1-(24)) /12.

These are precisely row symmetrizer times column antisymmetrizer, divided by the hook product, for the three displayed tableaux. Their idempotency is checked exactly.

For A_m=eT multiplication(m) eR, the selected entries vanish for all Artin basis monomials except the following four. All entries in this table were independently reproduced by a direct polynomial implementation using these explicit group-algebra products.

| m | v(A_m) |
|---|---|
| z2 z3^2 | (1/4,-1/8,-1/16,1/2,0) |
| z2 z3^2 z4 | (-1/16,0,-1/32,1/8,-3/8) |
| z2 z3^2 z4^2 | (1/16,-1/8,1/32,1/8,-1/2) |
| z2 z3^2 z4^3 | (-3/16,1/8,-1/32,-15/16,5/8) |

The integer linear functional

    L_rc(A)=(-169,-209,-2,32,39) dot v(A)

annihilates each of these four rows, and hence eT F eR for every complex polynomial F. On the proposed target B=eT x1 eS x1 eR the selected entries are

    v(B)=(1/8,-1/8,0,1/4,-1/4),
    L_rc(B)=13/4 != 0.

Thus no such F exists. Notice that the source-sign transport leaves B unchanged because it contains two dots.

## Seminormal companion

The same tableaux and dots also fail for the standard seminormal primitive orthogonal idempotents. Put J3=(13)+(23), J4=(14)+(24)+(34), Alt3=A3/6 and Sym3=B3/6. Their explicit formulas are

    eT=Alt3 (J4+3)/4,
    eR=Sym3 (3-J4)/4,
    eS=(1+(12))(2-J3)(4-J4^2)/24.

These agree with the standard Jucys-Murphy spectral recursion for the displayed tableaux. The corresponding table of selected entries is

| m | v(A_m) |
|---|---|
| z2 z3^2 | (1/4,-1/6,0,2/3,-1/3) |
| z2 z3^2 z4 | (0,-1/24,0,1/4,-5/12) |
| z2 z3^2 z4^2 | (-1/24,0,0,-1/4,0) |
| z2 z3^2 z4^3 | (-1/16,1/24,-1/96,-3/8,1/4) |

Again the other20 selected rows are zero. Now

    L_sn(A)=(-48,-62,16,8,11) dot v(A),
    v(B)=(1/24,-1/24,0,1/12,-1/12),
    L_sn(B)=1/3 != 0.

Every row in the polynomial table has L_sn=0. Thus the same negative conclusion holds in the seminormal convention as well.

## Reproduction and independent checks

Run with Python3, using only the standard library:

    python3 coinvariant_test.py
    python3 certificate.py
    python3 certificate.py row-column
    python3 independent_scalar_check.py
    python3 independent_scalar_check.py row-column

coinvariant_test.py constructs all 24x24 matrices over Fraction, checks the defining relations, enumerates all standard tableaux of the three shapes, and checks all32 linear-dot sandwiches per endpoint pair and idempotent convention. Its exploratory result coinvariant_test.json records 27 endpoint/convention cases, 864 sandwiches, and counterexamples for both normalized Young orders and seminormal idempotents. The current focused certificates concern only the explicitly displayed row-column and seminormal examples.

certificate.py constructs the full24 corner matrices for the fixed tableaux and records an exact integer dual certificate in certificate.json (seminormal) and certificate-row-column.json. The all-polynomial image rank is4 in both cases; the rank is descriptive and is not needed for the direct dual check.

independent_scalar_check.py is a separate implementation. It imports none of the matrix/span code, performs no Gaussian elimination or matrix multiplication, uses iterative rather than recursive polynomial normal reduction, and uses the explicit group-algebra formulas above rather than the generic idempotent constructor. It directly computes the five scalar coefficients for all24 Artin monomials and the target, verifies the displayed dual functional, and compares against the complete matrix evidence. Both conventions pass. Its output is independent_scalar_check.json / independent-scalar-row-column.json.

All numerical arithmetic is exact rational arithmetic. The finite certificate rules out F with arbitrary complex coefficients by complex linearity; it is not a search bounded by degree. Source/result hashes are preserved in artifact-hashes.json. This is an exact computationally checked mathematical counterexample, not Lean or native proof evidence.

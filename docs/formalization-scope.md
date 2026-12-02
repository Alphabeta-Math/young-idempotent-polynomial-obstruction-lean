# Formalization scope

The original question is Fan Zhou's MathOverflow469530, 19 April 2024:
https://mathoverflow.net/questions/469530.

The principal public positive statement quantifies over every positive size n,
every standard tableau triple T,S,R with both successive dominance relations
covers, and every pair of ordinary complex dot polynomials P,Q. It asserts
existence of an ordinary complex dot polynomial F satisfying

    e_T P(x) e_S Q(x) e_R = e_T F(x) e_R

in the presentation-defined type-A degenerate affine Hecke algebra. Its
cross relation is s_i*x_(i+1)-x_i*s_i=1. The principal convention is the
normalized row symmetrizer times column antisymmetrizer, divided by the hook
product. Seminormal projectors give a separately declared companion question.
Do not replace the principal question by the conjunction of the two readings.

The native disproof must instantiate the full source statement at n=4 and
the specified standard tableaux; it must establish their dominance covers,
the actual source projector formulas, and the representation map. A false
identity between unrelated matrices is not the target. No restriction on the
degree of F is permitted. A representation need not be faithful to disprove
an equality, but its defining relations and map from the source algebra must
be proved. Polynomial images lie in a 24-element span by the proved cyclic
commutant argument, rather than an assumed or experimentally bounded search.

The source leaves the projector convention unspecified. Both principal
standard readings are addressed in the English paper; no claim is made about
arbitrary choices of primitive idempotents, central rational functions, or
the source author's unspecified intended Koszul subalgebra.

The English proof includes a global PBW argument and a genuine finite
representation argument. If the finite argument is used in Lean because a
general PBW library is unavailable, record that adaptation and its exact
English steps. The workflow must not grant proof credit to a conditional
claim whose assumptions include the desired certificate identities or the
polynomial spanning property.

The engine will inventory and review the frozen English paper. Root does
not manually prefill that inventory, substitute reviews, or fabricate proof
credit. Native Step 4 completion requires successful compilation, recursive
allowed-axiom checks and the same continuing coordinator's proof-link audit.
The permitted standard logical axioms are propext, Classical.choice and
Quot.sound; no further mathematical axioms are allowed.

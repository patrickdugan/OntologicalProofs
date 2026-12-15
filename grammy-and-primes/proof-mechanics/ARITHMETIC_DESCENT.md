# GAP-DEC-02: cyclotomic arithmetic descent and the limits of the Logos bridge

2026-12-14. Continues GAP-DEC-01 on the Grammy and Primes branch.
Result: FAITHFUL_CYCLOTOMIC_TRANSPORT / EXACT_PRODUCT_FORMULA /
INDEPENDENT_GROUNDING_COUNTERMODEL / SURPLUS_BRIDGE_OPEN.

## 1. What was repaired and what the sources say

CI run 49277479404 accepted the old executable audit and rejected one
addition-order step in SplitLedger.lean (line 143). The Lean v4.35.0
add_le_add_right lemma inferred addition on the left. The repair uses
linarith on the given bound. Two new theorems characterize the remaining
ledger premise: given the analytic envelope it is equivalent to the
absence of distinct coalescing roots, and under well-foundedness,
common effect and a seed it is equivalent to the existence of the
unique first principle. Kernel acceptance of the repaired source must
be checked on the new commit.

The proof guides, read on December 14, are explicit about the location
of the nondegeneracy argument. In OpenAI's arithmetic tensor proof,
the arithmetic upper bound uses a hypothetical bad zero to certify a
prime excess; the independently generated lower bound comes from
placed tensor geometry. The shortened Alpöge–Claude argument gets the
prime-sum bound from arithmetic period nonvanishing and divisibility
in a theta-lift tower. These distinctions matter: a general integral
transport gives neither the needed prime-excess implication nor the
analytic/automorphic nonvanishing statement.

Sources:
- Rubinstein's technical guide, p. 1 and p. 4:
  https://www.math.uwaterloo.ca/~mrubinst/openai_erh/openai-rh-guide.pdf
- Eto, sections 8–9 and figure 15:
  https://hexagonmath.org/pdf/2612.01637v1
- Rubinstein's guide to the shorter Alpöge–Claude proof:
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/
- Sutherland's independent verification, including the exact
  Schoenfeld equivalence and the RH proof:
  https://math.mit.edu/~drew/shortgrh/

The full proof packages were not rebuilt here. We fetched the precise
Schoenfeld source and verified its complete dependency revision list
against this repository. The public upstream is pinned to
0e52d7b1a83fb548f6395546828a923a2e3d9627; it proves the actual
SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis theorem. The
new check_schoenfeld.sh script builds the upstream solution in an
isolated temporary checkout, checks the pins, shares the existing
Mathlib dependency cache, and compiles a composed theorem using the
actual imported result. The ordinary lightweight build remains free
of this external dependency. VerifiedLedger.lean.inc is a source
fragment used only by the integration script, not a standalone module.
The script needs GitHub network access and a populated Lake cache.
This environment has neither Lean/Lake nor github.com DNS; the remote
integration replay is a separate acceptance gate.

## 2. A genuine arithmetic target for the defect lattice

Let R = {r_0,...,r_{k-1}} be the ordered finite root set. Common effect
makes its coalescence graph complete. Its augmentation lattice is

    D_R = { (x_0,...,x_{k-1}) in Z^k : sum x_i = 0 }.

Choose an odd prime l >= k, with l > k when saturation is desired,
and a primitive l-th root of unity zeta_l. In the ring of integers
O = Z[zeta_l] of K = Q(zeta_l), define

    F_R(x) = sum_i x_i zeta_l^i.

This is an explicit integral arithmetic transport of every root
contrast. For k <= l-1 the coefficients of the standard integral
basis 1,zeta_l,...,zeta_l^(l-2) recover x, so the embedding of D_R
is saturated and injective modulo every prime p. Explicitly the
basis e_i-e_0 maps to zeta_l^i-1, and projecting onto coordinates
1,...,k-1 gives the identity matrix. Transport is functorial on
inclusions preserving these chosen labels; it is not a canonical
functor on unordered roots with fixed target.

At k=l the image is exactly (1-zeta_l)O. Indeed the generator
differences are divisible by 1-zeta_l, and their successive differences
give zeta_l^i(zeta_l-1) for i=0,...,l-2, the integral basis of that
ideal. Its index is l. At p=l the reduction loses one rank; at
p != l it retains full rank l-1. The k=l map remains injective over
Z, since the only rational relation on the l powers is the all-ones
relation, which has coefficient sum l, whereas D_R has sum zero.

For any pair r_i != r_j the image delta = zeta_l^i-zeta_l^j satisfies

    |Norm_{K/Q}(delta)| = l.

Proof: zeta_l is a unit and zeta_l^(j-i) is primitive, so the product
of the conjugates of 1-zeta_l^(j-i) is Phi_l(1)=l. In fact the norm
is positive for the odd prime conductors here. Thus at every
unramified prime p != l, multiplication by delta on O/pO is
invertible. At l it has rank l-2, since
Phi_l(X) = (X-1)^(l-1) mod l and delta is a unit times X-1 in
F_l[X]/(X-1)^(l-1). Individual nonzero contrast vectors survive at
every prime, including l, in O/pO.

If p is split (p = 1 mod l), each nontrivial l-th root w in F_p gives
a reduction character zeta_l -> w. All such characters detect each
pair difference: w^i-w^j != 0. The full l-1 by l-1 evaluation matrix
is invertible by Vandermonde. This gives a concrete algebraic link to
cyclotomic number fields and characters, the arithmetic settings of
the two RH proof programs. It uses neither RH nor ERH. These are
characters of the cyclotomic label group; they are not the theta-lift
automorphic periods or the analytic Dirichlet L-function argument.

## 3. The exact product formula obstruction

Choose an auxiliary prime q != l, and any finite set S of rational
primes excluding q. Let P=product_{p in S} p, and m>=1. Define

    delta_S = P^m (zeta_l^i-zeta_l^j).

Multiplication by delta_S stays invertible modulo q. It vanishes as
a reduction at every prime over every p in S, with at least m-fold
divisibility by p. The exact norm and valuation ledger is

    N(delta_S) = l P^(m(l-1)),
    v_p(N(delta_S)) = 1_{p=l} + m(l-1) 1_{p in S}.

For the finite norm budget (positive real log),

    log |N(delta_S)| = sum_p v_p(N(delta_S)) log p
                    = log l + m(l-1) sum_{p in S} log p.

Thus all the accumulated local information cost has been paid,
exactly, at the global norm. This holds for arbitrary S, including
split primes in any finite range and arbitrary amplification m.
The growing divisibility budget is saturated without annihilating
the contrast. This is a concrete negative result for a naive
translation of the OpenAI mechanism: divisibility with an auxiliary
prime witness does not give an independently tight upper height bound.

Tensor products retain the exact determinant law. For square
matrices of dimensions a,b, det(A tensor B)=det(A)^b det(B)^a,
and over a field rank(A tensor B)=rank(A)rank(B). Consequently
tensorizing these transports preserves independent detectability
at q and scales their cost with the dimension. Iterating multiplication
similarly adds exact finite valuations and log covolumes.
This also supplies a genuine lattice model of amplification in the
Alpöge–Claude direction. A theta-lift-inspired obstruction would
require a proven additional bound on heights or denominators, which
the root labels do not furnish.

The Lean file ArithmeticDescent.lean uses explicit Eisenstein
coordinates (l=3), verifies the multiplication, conjugate, determinant,
norm and evaluation laws, establishes injectivity of multiplication
by the contrast when 3 != 0, and gives a symmetry obstruction.
The general cyclotomic ring and product formula above are written
proofs with exact finite experiments, not yet general Lean theorems.

## 4. A naturality barrier

A root-label permutation may change the chosen cyclotomic embedding.
Suppose a scalar additive detector obs(r,s) has the usual cocycle
law obs(r,s)+obs(s,t)=obs(r,t). Suppose that all ordered pairs of
distinct root labels have the same scalar observation c. If at least
three roots exist, the cocycle gives c+c=c, hence c=0 in any additive
group. This includes characteristic two, where the two-root sign
argument alone can fail.

Therefore a nonzero additive transport cannot simultaneously forget
all label structure and preserve pair contrast. A covariant target
carrying the permutation action, a chosen ordering, or independent
structure tying roots to arithmetic is needed. In particular, simply
replacing scalar RH with all number-field ERH statements does not
supply such a tie.

## 5. A stronger countermodel on the actual arithmetic domain

Keep the ordinary natural-number arithmetic unchanged. Expand it
with the binary grounding relation

    P(a,b) iff a < b and b >= 2.

This is a subrelation of the ordinary natural-number order, hence
well-founded. Every a,b shares a later effect max(a,b)+2. The two
roots 0 and 1 have no incoming edges. No universal first principle
exists: a root ancestor of another root must be that root itself.
The arithmetic realization is the identity, so even injective
realization of every natural number is present. All original
arithmetical statements remain unchanged in this expansion.

ArithmeticDescent.lean explicitly proves the conjunction of the
actual Mathlib RiemannHypothesis (when supplied), well-foundedness,
common effect, an injective realization, and failure of universal
first principle. The more general theorem takes *any* true
arithmetic proposition. This does not assert that RH is independent
of arithmetic axioms. It establishes a counterexample to the proposed
inference from arithmetic plus an unconstrained grounding relation.
The same two roots can receive the explicit cyclotomic labels 1 and
zeta_3, so adding a faithful character transport does not remove the
counterexample.

For comparison the ordinary strict natural-number relation a<b
has unique root 0, with identical arithmetic and hence identical RH
and all Dirichlet or Dedekind L-function assertions. Any transport
theorem that distinguishes those grounding relations must inspect
their structure in a way that actually restricts the admitted
grounding relations. The old SplitLedger premise cannot be derived
from arithmetic and faithfulness alone.

## 6. Reproduction

    node grammy-and-primes/proof-mechanics/cyclotomic_audit.js
    lake build Neoplatonic
    lake env lean grammy-and-primes/proof-mechanics/ArithmeticDescent.lean
    lake env lean grammy-and-primes/proof-mechanics/SplitLedger.lean
    bash grammy-and-primes/proof-mechanics/check_schoenfeld.sh

The executable audit uses exact BigInt coefficient arithmetic in
Z[X]/Phi_l, fraction-free Bareiss determinants, rank over prime fields,
and character evaluations. It covers l=3,5,7,11,13 and all 25 primes
through 97. The observed counts are 850 root-embedding rank checks,
167 pair norms, 8,350 local rank/vector checks, 4,166 character
evaluations, 24 full-character ranks, 840 tag-budget checks, five
ramified index controls, and 54 tensor checks. The committed JSON
records the full result.

Remaining research target: fix a particular independently justified
grounding category (e.g. a category of arithmetic observables rather
than arbitrary physical things), and derive a compatibility property
linking its composition to analytic test functions. Any claim about a
personal deity still requires a distinct interpretation and additional
premises. The present result narrows the required bridge and gives
a faithful arithmetic transport whose exact product-formula budget
explains why generic arithmetic amplification cannot supply it.

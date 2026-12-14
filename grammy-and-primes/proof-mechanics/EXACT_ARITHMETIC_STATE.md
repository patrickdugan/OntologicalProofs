# GAP-DEC-06: exact arithmetic state and the Bernstein route to the Logos

Date: 2026-12-14.
Status: EXACT_XI_GERM_SOURCE / CONSTRUCTIVE_HAUSDORFF_REPRESENTATION /
EXACT_BERNSTEIN_AUDIT_PASS / KERNEL_ACCEPTANCE_PENDING.

## 1. Verification boundary inherited from GAP-DEC-05

CI run 49294275759 failed in standalone compilation. It accepted the
entire real Hilbert-completion module, including completeModel,
localizers_iff_model and model_orbit. The corresponding printed
dependencies contain only propext, Classical.choice and Quot.sound.
AnalyticLogos.finite_order and several resolvent declarations did not
elaborate. The integrated upstream xi replay was skipped.

This continuation repairs the identified namespace errors, the
simplified imaginary-part disjunction, the explicit analytic composition,
and the evaluation of the geometric-series coefficient. The repaired
sources require a fresh kernel replay. The earlier connector safety block
on the edit to check_schoenfeld.sh remains in force; that script was not
modified or retried. The prior VerifiedResolvent.lean.inc is still
outside its integration replay. The new arithmetic source uses Mathlib
directly and has no dependency on that fragment.

AGENTS.md was requested at the repository root and both research
directory levels; all three paths returned 404. No instructions file
was available there.

## 2. Fix the exact arithmetic state before choosing any model

Use Mathlib's pole-removed completed zeta, with the actual entire xi
definition

    xi(s) = (s(s-1) completedRiemannZeta₀(s) + 1)/2.

This is the same defining expression as Complex.riemannXi in the pinned
Schoenfeld upstream. AnalyticLogos.lean now contains an ExactXiState
namespace defining xi directly from Mathlib, with its own proposed
proofs of entirety, functional symmetry, the product expression off
the poles, and the correspondence with Mathlib nontrivial zeta zeros.

Fix the branch of the square root positive at 1, and define the
unconditional germ at w=0:

    s(w) = 1/2 + sqrt(1-w),
    F(w) = xi'(s(w)) / (2 sqrt(1-w) xi(s(w))).

In a neighborhood of zero the square root is analytic and xi(s(w))
is nonzero, since Re(s(w))>1 there. Thus F is analytic there.

Let a_n=[w^n]F(w), and A=a_0. Unlike the arbitrary-F premise in
GAP-DEC-05, this fixes the full arithmetic state. In the source,
arithmeticSeries is chosen from the proof of analyticity and rawMoment
is its all-ones multilinear evaluation. Any other convergent series
for F is equal by Mathlib's one-variable uniqueness theorem. This is
a definition by exact mathematical data, not by a numerical zero table.

The analytic factor

    arch(s) = s(s-1) Gamma_R(s)/2

satisfies xi(s)=arch(s) zeta(s) when Re(s)>1. Both factors are
nonzero on that half-plane. The product rule and Mathlib's actual
ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
give

    xi'(s)/xi(s) = arch'(s)/arch(s) - L(Lambda,s).

Consequently, near zero, the entire moment germ is also

    F(w) = [arch'(s(w))/arch(s(w))
              - sum_(n>=2) Lambda(n) n^(-s(w))]
           / (2 sqrt(1-w)).

The source uses the bundled von Mangoldt L-series and the
archimedean derivative, avoiding an extra digamma simplification.
The series is absolutely convergent on this neighborhood. The
primeGerm definition and primeSeries_valid declaration target
equality of all Taylor coefficients, rather than just a finite
moment calculation. This use of prime arithmetic is independent of
RH. The raw coefficients are unnormalized; the real-valuedness and
strict positivity of A needed to construct the normalized real
functional L remain to be formalized, as does the forward Hadamard
moment positivity argument. GAP-DEC-03 gives written proofs of
these facts.

## 3. A fixed-germ analytic equivalence

The following is a written mathematical theorem, with corresponding
Lean source in ExactXiState.

**Theorem.** RH holds iff there is a holomorphic G on
D = C \ (-infinity,0] agreeing with F(1-v) near v=1.

Forward: under RH, every zero of xi has real part 1/2. The principal
sqrt has positive real part throughout D. Set

    G(v)=xi'(1/2+sqrt(v))/(2 sqrt(v) xi(1/2+sqrt(v))).

Every denominator is nonzero on D, so this is holomorphic and
agrees with the exact germ.

Reverse: on the right half-plane Re(s)>1/2, the square
(s-1/2)^2 lies in D. Define the holomorphic function

    J(s) = 2(s-1/2) G((s-1/2)^2).

The branch identity sqrt((s-1/2)^2)=s-1/2 near s=3/2 supplies
xi'=xi J there. The analytic identity theorem propagates this
equation on the convex right half-plane. A zero of xi there has
finite positive order, since xi(1)=1/2. The order of its derivative
is one less, whereas multiplication by the holomorphic J cannot
reduce its order. This contradiction excludes such zeros. The
functional equation xi(1-s)=xi(s) excludes zeros in the left
half-plane. The actual zeta-zero correspondence gives RH.

The new exact-moment extension theorem targets the same conclusion
from equality of every Taylor coefficient of G(1-w) with rawMoment.
It no longer requires a separate assumed identification of an
arbitrary F with xi. Once a complex scalar resolvent supplies those
coefficients and holomorphy, this theorem is the converse interface.

This equivalence is a reformulation of RH and uses classical
analytic facts. It makes no new claim to a proof of RH.

## 4. A direct route from localizers to the complex state

Let L:R[X]->R be normalized by L(1)=1 and assume both localizers
from GAP-DEC-03. A useful improvement is to construct the actual
representing measure directly, without needing complexification of
the real Hilbert model in the analytic converse.

For all nonnegative integers a,b,

    L(X^a (1-X)^b) >= 0.

To see this, split the exponents by parity. Both even gives a square;
one odd uses the corresponding localizer. For both odd, write
X^a(1-X)^b=X(1-X)p^2 and use

    X(1-X)p^2 =
      X((1-X)p)^2 + (1-X)(Xp)^2.

Thus the finite Hausdorff differences of the moment sequence are
all nonnegative.

For N>=1 set

    W_(N,k)=binom(N,k) L(X^k (1-X)^(N-k)),  k=0,...,N,
    mu_N=sum_k W_(N,k) delta_(k/N).

The weights are nonnegative and sum to 1 by the binomial theorem.
For c_n=L(X^n), they are computed only from c_0,...,c_N:

    W_(N,k)=binom(N,k) sum_(j=0)^(N-k)
                         (-1)^j binom(N-k,j)c_(k+j).

For r<=N, the falling factorial identity is exact:

    sum_k W_(N,k) (k)_r/(N)_r = c_r,

where (x)_r=x(x-1)...(x-r+1). Indeed
(k)_r binom(N,k)=(N)_r binom(N-r,k-r). Summing the shifted
binomial expansion yields X^r, then applying L gives the identity.
For fixed r, the normalized falling factorial differs from
(k/N)^r uniformly by O_r(1/N), as follows by expanding the
finite-degree polynomial and dividing by (N)_r. Thus
integral t^r dmu_N tends to c_r for every fixed r.

Probability measures on the compact interval [0,1] are weakly
sequentially compact. Every weak subsequential limit mu represents
all c_r. Two probability measures with the same polynomial moments
are equal by Weierstrass approximation and uniqueness of the
representing measure. Therefore the whole sequence converges
weakly to a unique mu. Conversely, any such probability measure
supplies both localizer inequalities.

This constructs the Hausdorff measure and its multiplication
operator on L^2(mu) directly. The real construction and complex
construction are the same scalar measure, so the complex
resolvent is obtained without a separate abstract operator
complexification theorem. The full written equivalence remains
conditional on the exact arithmetic moment positivity.

The new section in HilbertMoments.lean targets the mixed-power
positivity, the Bernstein nonnegative weights, total mass, first
factorial moment, and second factorial moment, using the existing
Mathlib Bernstein polynomial identities. The general factorial
identity, weak compactness and resulting measure are written
mathematics rather than new verified Lean declarations.

## 5. Quantitative approximation of the scalar Logos

The Bernstein route yields an explicit, uniform rate for the
resolvent itself. Write

    f_v(t)=1/(1+(v-1)t),
    m(v)=min_(0<=t<=1) |1+(v-1)t|.

For v in D, m(v)>0. For normalized state mu and its Bernstein
grid approximant mu_N, define

    G_N(v)=integral f_v(t) dmu_N(t),
    G(v)=integral f_v(t) dmu(t).

For a fixed x in [0,1], let Y=K/N with K distributed as Bin(N,x).
This conditional distribution is exactly the Bernstein weights
at x. Then E(Y-x)=0 and E((Y-x)^2)=x(1-x)/N.

Put d(t)=1+(v-1)t and h=Y-x. The elementary exact identity

    f_v(Y)-f_v(x)
      = -(v-1)h/d(x)^2 + (v-1)^2 h^2/(d(x)^2 d(Y))

cancels the linear term after expectation. Integrate over x
according to mu. This proves

    |G_N(v)-G(v)| <= |v-1|^2 / [4 N m(v)^3].

This improves the elementary Lipschitz/variance O(N^(-1/2))
estimate to O(N^(-1)). It is locally uniform throughout the slit
domain, including its nonreal left half-plane. It deteriorates
near the removed real ray, as expected from the denominator.
For the actual unnormalized germ multiply the bound by |A|.

Each G_N is a finite rational function with poles only on the
removed ray; the limit is holomorphic by locally uniform
convergence. Its expansion about v=1 has the complete moment
sequence, by geometric-series convergence for |1-v|<1. When the
moments are precisely a_n/A, A G supplies the fixed xi extension
of section 3. This is the desired analytic link, via a probability
measure rather than a complexified abstract operator.

The canonical cyclic representation is the multiplication model
on L^2(mu) with vector 1. The unique measure determines this
representation up to pointed unitary equivalence; polynomial
density follows from Weierstrass and density of continuous
functions in L^2 of a finite regular measure. The continuous
initial-morphism theorem from GAP-DEC-03 remains a written
proof. Hidden sectors still exist in noncyclic ambient models.

## 6. Reproducibility and negative control

The dependency-free script bernstein_audit.js uses exact rational
and rational-complex arithmetic. It checks four synthetic measures
including endpoints and interior atoms, ten grid sizes through
N=32, factorial orders through eight, and eight slit-domain points.
The squared resolvent error bound is checked with the exact
minimum of the quadratic |1+(v-1)t|^2 over [0,1]. A signed
probability-mass-one functional with weights 2 at 0 and -1 at 1
is rejected by its negative Bernstein weight.

    node grammy-and-primes/proof-mechanics/bernstein_audit.js

Executed results are in bernstein_results.json:

    mass                       40
    nonnegative weights       468
    finite-difference checks  468
    exact factorial moments   260
    second-moment bias          36
    resolvent error bounds     320
    negative controls            1
    total                     1593

These experiments verify the finite synthetic identities; they
do not certify actual xi positivity or the Riemann hypothesis.

From the repository root the new source can be checked using
the existing Mathlib pin:

    lake build Neoplatonic
    lake env lean grammy-and-primes/proof-mechanics/AnalyticLogos.lean
    lake env lean grammy-and-primes/proof-mechanics/HilbertMoments.lean
    lake env lean grammy-and-primes/proof-mechanics/ResolventLogos.lean

Lean/Lake are not installed locally and direct git access fails
with "Could not resolve host: github.com". All source was written
through the GitHub connector. The newly committed source has not
yet been kernel-replayed successfully. The exact executable audit
was run and can be rerun independently.

## 7. Next gate

Complete the remaining Lean checks, then prove the actual raw
moment normalization and realness, all-order factorial identity,
compactness-based Hausdorff representation and its scalar
resolvent convergence. The forward RH-to-localizers direction
still needs the actual xi Hadamard/Poisson sum formalization.
The existing categorical Logos argument receives an arithmetic
canonical state from these constructions, conditional on RH.
Relating this state or its initial representation to physical
grounding or a personal deity is a separate substantive premise.

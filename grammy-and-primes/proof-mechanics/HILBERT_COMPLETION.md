# GAP-DEC-04: Hilbert completion and the analytic Logos converse

2026-12-14. Continuation of GAP-DEC-03.
Status: ABSTRACT_COMPLETION_SOURCE / ANALYTIC_ORDER_REDUCTION_SOURCE /
PINNED_XI_BRIDGE_SOURCE / RESOLVENT_LINK_OPEN. Kernel acceptance of the
new source is a CI gate, rather than an asserted result of this note.

## Prior verification

GAP-DEC-03 at 03b6a442e7726f45a1bd30d3db45d37c8734b64b passed
CI run 49289602691, including its finite localizers and universal
observational quotient. GAP-DEC-02 had already passed the real
Schoenfeld import at the existing upstream pin. In this continuation
the actual xi numerical probe was independently re-executed in the
local Python environment. Its output is byte-identical to the
previous result file (SHA-256 f0898cab6831f3ac7ca73aa8ab8ef20e1ab5ae4f402423f4d863818531d59b10).
Those numerical values remain non-interval-certified.

## 1. The pre-inner-product space, now as formal source

HilbertMoments.lean starts from a real linear polynomial functional
L and the two localizers

    L(X p^2)>=0, L((1-X) p^2)>=0.

No finite-rank or strict-positivity condition is imposed. The
pre-inner-product core is B(p,q)=L(pq), with norm sqrt(L(p^2)).
The shifted functional Lx(p)=L(Xp) is also positive semidefinite.
Its Cauchy-Schwarz inequality, applied to p and Xp, gives

    L((Xp)^2)^2 <= L(Xp^2) L(X(Xp)^2)
                 <= L(p^2) L((Xp)^2).

All self-forms are nonnegative. Cancel a positive L((Xp)^2),
or handle the zero case directly, to get

    L((Xp)^2) <= L(p^2).

In particular, the nullspace is invariant under multiplication by X.
The source constructs the seminormed inner-product space using
Mathlib's PreInnerProductSpace.Core and then its uniform completion.
The completion identifies zero-distance polynomials automatically.
The contractive shift becomes a continuous linear endomorphism,
and its extension to the Hilbert completion gives the generator T.
The symmetric identity and two quadratic bounds extend from
polynomials by density and closedness. The resulting Model structure
specifies the full observed Gram kernel, intertwining, dense
generation, symmetry, positivity, upper bound by the identity,
and contraction. The converse localizer theorem uses those
properties directly. The unit polynomial and all its X-power
orbits supply the normalized moments.

This implements the forward Hilbert-space construction at the
abstract functional level, including the genuinely infinite-
dimensional completion. It does not yet instantiate L using xi.
The desired cyclic model's initiality follows by extending the
isometry determined by polynomial vectors into any Hilbert model
of the same moments; GAP-DEC-03 kernel-checked the algebraic
observational version. A separate theorem about the continuous
initial morphism is still needed.

## 2. An analytic converse without assuming simple zeros

The previous written proof used the genuine poles of the meromorphic
logarithmic derivative. AnalyticLogos.lean instead cross-multiplies
the identity and compares analytic orders, allowing use of existing
Mathlib theorems rather than importing a pole classification.

For H entire, not identically zero, and G holomorphic on a connected
open domain U, suppose H'=H G as germs at one point of U.
The analytic identity principle propagates this equation on U.
If H vanishes at z in U, its analytic order m is finite and positive.
Differentiation lowers the order by one in characteristic zero, while
multiplication by an analytic G increases it or makes it infinite:

    ord_z(H') = m-1,
    ord_z(H G) = m + ord_z(G) >= m.

The contradiction excludes every zero of H on U, without any
assumption that zeros are simple. AnalyticLogos.lean implements
this reduction, connectedness of the slit plane
C \ (-infinity,0] using Mathlib star-convexity, and the exact
coordinate fact

    u^2 outside that slit plane => Re(u)=0.

With an explicit zero correspondence for H((s-1/2)^2) and
an explicit holomorphic extension of H'/H, the theorem concludes
Mathlib's actual RiemannHypothesis. These inputs are hypotheses.

## 3. Removing the squared-entire-function correspondence obligation

VerifiedXi.lean.inc uses the already pinned public upstream
AndrewVSutherland/schoenfeld-rh-lean
at 0e52d7b1a83fb548f6395546828a923a2e3d9627.
It imports the same xi function and functional equation previously
replayed in the Schoenfeld package.

The new source shows every Mathlib nontrivial zero is a zero of
the actual Complex.riemannXi: zero at s=0 is excluded by the
known value of zeta; Gamma_R(s)=0 occurs only at nonpositive even
integers, excluded by those premises; the completed zeta and xi
formulas then give the claim. Use the existing entire xi theorem
and xi(1)=1/2 to ensure finite zero order. The right half-plane
Re(s)>1/2 is open and convex. Any analytic logarithmic derivative
there agreeing near s=3/2 excludes its zeros by section 2. The
actual functional equation xi(1-s)=xi(s) excludes the reflected
left half-plane.

A further theorem takes G holomorphic on the slit v-plane,
with the actual xi germ identity

    xi'(s) = xi(s) 2(s-1/2) G((s-1/2)^2)

near s=3/2. Since (s-1/2)^2 is in the slit plane whenever
Re(s)>1/2, composition gives the required right-half-plane
logarithmic derivative. This route avoids formalizing the global
centered-square entire function at v=0 just to prove the converse.

The existing isolated upstream replay script now compiles this
fragment under its pinned imports after the Schoenfeld replay.
No extra repository dependency or theorem-level axiom is added.

## 4. Exact finite regression

The committed completion_audit.js executes BigInt polynomial
arithmetic, using integer shifts to determine exact zero order.
It exercises zero multiplicities 1..12, multiplier orders 0..8,
and the identically zero multiplier. In every case, the leading
coefficient of H'-HG survives at order m-1. A separate synthetic
six-atom positive measure on [0,1] exercises both localizers,
their Cauchy-Schwarz bound, the contractive shift, and nonzero
null polynomials with their shifted multiples. Results:

- 360 zero/derivative order checks.
- 1,620 product order checks.
- 1,800 exact obstruction controls.
- 400 localizer splitting, 400 Cauchy-Schwarz, 400 contraction checks.
- 192 nullspace evaluations.

These are finite regressions for the abstract proof mechanisms,
not numerical or formal verification of actual zeta zeros.

Reproduction:

    node grammy-and-primes/proof-mechanics/completion_audit.js
    lake build Neoplatonic
    lake env lean grammy-and-primes/proof-mechanics/HilbertMoments.lean
    lake env lean grammy-and-primes/proof-mechanics/AnalyticLogos.lean
    bash grammy-and-primes/proof-mechanics/check_schoenfeld.sh

Local Lean/Lake are unavailable and local git cannot resolve github.com.
All source was committed through the GitHub connector. The new kernel
proofs and imported xi integration require remote CI acceptance.

## 5. Remaining mathematical boundary

The two new abstract modules leave one central analytic composition:
construct the holomorphic scalar resolvent G from the positive
contraction and prove its local Taylor coefficients equal the
actual normalized prime-defined xi moments. Concretely, for T
complexified and 0<=T<=I, put

    G(v)=A <Omega,(I+(v-1)T)^(-1) Omega>.

The spectrum is in [0,1]. For v outside the closed negative real
axis, no factor 1+(v-1)t vanishes for t in [0,1]; hence the operator
is invertible and G is holomorphic there. At v=1 the Neumann
expansion supplies the moments c_n with w=1-v. The actual xi
germ is the prime-side formula in MOMENT_LOGOS.md. Formalize
this resolvent lemma with the complexification and spectral
calculus API, then discharge the germ coefficient equality via
analytic Taylor uniqueness. The forward RH-to-localizers
arithmetic identification via the upstream Hadamard expansion
also remains to be kernel-checked.

The new code thus addresses the Hilbert and multiple-zero analytic
obligations separately. It is still a conditional arithmetic
argument. The original extension from arithmetic initiality to
a metaphysical ground is outside these premises and remains open.

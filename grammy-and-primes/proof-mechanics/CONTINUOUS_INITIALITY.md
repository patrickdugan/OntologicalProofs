# GAP-DEC-09: continuous initiality and the grounding boundary

Date: 2026-12-14.
Status: CONTINUOUS_INITIALITY_SOURCE / EXACT_RATIONAL_REPLAY_PASS /
GROUNDING_TRANSPORT_CONDITIONAL / KERNEL_ACCEPTANCE_PENDING.

## 1. Prior verification and repairs

GAP-DEC-08 run 49317713037 passed its registered executable audits.
Its logs establish ordinary Lean dependencies for the reflected
Hadamard sum, positive real normalization (with the stated contract
and nonempty zero premise), centered germ, and all four abstract
AtomicSeries declarations. In particular the product-indexed
absolute-convergence/Fubini step and all-coefficient uniqueness
compiled. Two errors remained in the actual xi coefficient
instantiation: the function shape in centeredWeight_hasSum and
a denominator rearrangement in centeredWeight_of_rh. The overall
run failed, so the upstream integration was skipped.

GAP-DEC-09 repairs both source errors using explicit HasSum function
types and a nonzero-denominator calculation. No new claim of
kernel acceptance is made until the new CI finishes. The older
accepted abstract real Hilbert construction, scalar resolvent,
Bernstein identities, atomic functional and fixed-prime-germ RH
equivalence remain the prior verified foundations.

All three AGENTS.md lookups at the root and research directory
levels returned 404. The earlier blocked shell-script update has
not been retried or bypassed. The optional integrated proof remains
outside that replay. Local Lean/Lake were unavailable in previous
phases; new Lean acceptance is tracked by remote CI.

## 2. Existence of a nonempty xi zero set from the actual sum

An independent zero table is unnecessary for nonemptiness, provided
the Hadamard contract has been imported.

Suppose xi has no zeros. The reflected Hadamard sum is then empty.
For every complex s it yields

    2 xi'(s)/xi(s) = 0.

Because xi(s) is nonzero everywhere under this supposition, xi'
vanishes identically. An entire function with identically zero
derivative is constant. But the exact classical special values are

    xi(1)=1/2,
    xi(2)=pi/6>1/2.

The second follows from zeta(2)=pi^2/6 and Gamma_R(2)=1/pi.
The contradiction proves nonemptiness. This is independent of RH.
The new xi_two and xi_nonempty_of_hadamard declarations in
AnalyticLogos.lean target this proof using Mathlib's actual
Bernoulli zeta-value theorem and pi>3. The Hadamard contract remains
an explicit theorem input in standalone source.

## 3. A continuous universal morphism

Fix a real linear functional L on R[X] satisfying both Hausdorff
localizers. The already accepted completeModel constructs a
real Hilbert space H with dense observations j(p), Gram kernel

    <j(p),j(q)> = L(pq),

and bounded generator T j(p)=j(Xp). Its distinguished vector
is Omega=j(1). When L(1)=1, Omega has norm one.

Let K be any ambient real Hilbert representation with observations
k(p) of the same Gram kernel and continuous generator S satisfying
S k(p)=k(Xp). K may have additional directions beyond the closed
span of the polynomial observations.

The formula

    U j(p) = k(p)

defines a linear isometry on the dense image of the polynomials.
Indeed both norms squared equal L(p^2), and equality of two
observations is equivalent to their difference having zero Gram norm.
Completeness extends U uniquely to H. It preserves Omega and
intertwines T and S on the dense domain, hence on H by continuity.

For any other linear isometry V:H->K preserving the distinguished
vector and intertwining the generators, induction on powers gives
V j(X^n)=k(X^n). Linearity then gives equality on every polynomial.
Density yields V=U. Thus the distinguished cyclic model is initial
in the stated category with linear isometric pointed intertwiners.

Its exact image is the closed cyclic subspace:

    range(U) = closure({k(p): p in R[X]}).

The inclusion in the closure follows from density and continuity.
The reverse follows because the range of an isometry from a complete
space is closed, and it contains all k(p). When K is cyclic, U is
surjective and therefore a pointed orthogonal isomorphism. Otherwise,
additional ambient degrees of freedom may remain.

HilbertMoments.lean now implements this theorem using Mathlib's
LinearMap.extendOfIsometry, its equality and uniqueness API, and
DenseRange.induction_on. Ambient includes a generator and exact
Gram/shift observations without requiring cyclicity. It permits a
larger class of bounded generators than the original positive-
contraction category, so the theorem also applies to the latter
when restricted to those objects. The type uses a fixed small
universe. The code states the universal property directly as unique
existence of a pointed linear isometry, without claiming to have
installed a CategoryTheory instance.

For the actual arithmetic functional, the optional
VerifiedHadamard.lean.inc now has xi_initial_model:
given Mathlib RH and the imported pinned Hadamard theorem, it
constructs the normalized exact arithmetic state, a completed
real Hilbert model, and its unique pointed morphism into each
ambient representation. Nonemptiness is supplied by section 2.
The source is an integration target, not a successful kernel
replay. The converse RH from existence of the exact positive
representation still requires the abstract scalar resolvent to
be composed with that representation (or the Hausdorff measure
construction); the written equivalence was proved in GAP-DEC-03
and GAP-DEC-06.

## 4. What is genuinely a first principle in the arithmetic category?

Define A embeds B when a pointed linear isometric intertwiner
A->B exists. Identity and composition make this a preorder.
Define strict extension by

    A <_e B iff A embeds B and B does not embed A.

The cyclic model M embeds every ambient representation. It has
no strict predecessor. More generally, an ambient object N has
no strict predecessor exactly when N embeds M as well. Proof:
if the reverse embedding is absent, M is a strict predecessor.
If N embeds M, any strict predecessor P would have a reverse
embedding N->M->P, a contradiction.

After quotienting by mutual embeddability, this is a single
least class in a partial order. In this particular class,
mutual embeddability even gives pointed isomorphism: any
embedding into the cyclic model maps the polynomial observations
onto a dense subset, so its closed range is all of that model.
The corresponding strict order has a unique root reaching
every class. This matches the existing mathematical
Neoplatonic.FirstPrinciple definition on that quotient, without
a new global well-foundedness assumption. The new source
kernel target arithmetic_root_class proves the precise
root-class identity; the quotient and isomorphism conclusion
are explained here in ordinary mathematics.

## 5. Transport to an ontology: explicit extra hypotheses

Let B be a type of entities and prior an independently specified
relation of explanatory priority on B. Let f map each arithmetic
ambient representation into B. The new conditional theorem
arithmetic_to_ground requires:

* Reach preservation: if A embeds B then f(A) reaches f(B) in
  the reflexive-transitive closure of prior.
* Coverage: every entity x in B lies downstream of some f(N).
* Acyclicity: prior x y excludes any reachability from y back to x.

The arithmetic cyclic object then gives a distinguished entity
g=f(M). Given any x, choose N by coverage. Initiality gives
an embedding M->N, so reach preservation and transitivity yield
Reach prior g x. If a predecessor y of g existed, the reach from
g to y would violate acyclicity. Thus g is a Root and reaches all
entities, and it is unique by the previously formalized
ancestor_of_root_eq theorem.

This is a structural transport premise rather than merely naming
the implication RH->God. The decisive ontological inputs remain
the map, preservation and coverage of actual reality. In particular,
coverage has not been deduced from arithmetic. No consciousness,
agency, goodness, creation in time, or religious identification
follows from FirstPrinciple as defined in Neoplatonic/Core.lean.

A formal countermodel for coverage uses two disjoint copies of
the natural-number strict order, on Bool x Nat. The first copy
is faithfully embedded in the combined domain and the combined
priority relation remains well-founded, yet each chain has its
own root and no entity reaches both. The same construction
can be made with a disjoint copy of any arithmetic representation
poset. Thus merely preserving all arithmetic structure cannot
establish that every entity is grounded in the arithmetic object.

The intended original conclusion now has the following dependency
inventory. The mathematical part is the fixed prime-defined
positive moment state and its canonical initial representation
conditional on RH. The metaphysical part is a separately justified
grounding transport satisfying the three conditions above. A
further identification of the resulting first principle with
a personal deity is an additional philosophical assertion.

## 6. Exact finite regressions

Run from the repository root:

    node grammy-and-primes/proof-mechanics/initiality_audit.js

The executed JS test constructs 30 synthetic positive spectral
models with dimensions 2 through 6 and 0, 1 or 3 hidden directions.
Each ambient coordinate system is changed by rational orthogonal
Householder maps. The recovery of the unique embedding uses the
independently constructed cyclic orbit matrices and an exact
rational Gaussian inverse of the Vandermonde basis.

A second isometry is produced by reflecting across the span
of the first k-1 polynomial observations. It agrees on all those
observations, including the pointed vector, but fails at the
last basis vector and violates the operator-intertwining
equation. This separates finite-prefix agreement from the
full universal property.

Executed results (BigInt rational arithmetic):
    orthogonality                 60
    unique map recovery           60
    pointed / intertwining        60
    observation identities       360
    Gram matrices                 30
    hidden-sector controls        80
    matching prefix controls     120
    rejected alternative maps     60
    total                        830

These are finite synthetic regression controls. They are not
computations of actual xi zeros or a proof of RH.

## 7. Acceptance gate

The exact all-order extraction and reflected Hadamard repairs,
the continuous universal property and grounding transport source
are committed. The next gate is a clean standalone CI run,
followed by an independently reviewed integrated replay of
VerifiedHadamard.lean.inc with the actual upstream pin
0e52d7b1a83fb548f6395546828a923a2e3d9627 and the three local
modules. The earlier blocked replay-script edit is unchanged.
Further research should target that verification boundary before
adding additional ontological axioms or making a stronger claim
than the conditional first-principle theorem.

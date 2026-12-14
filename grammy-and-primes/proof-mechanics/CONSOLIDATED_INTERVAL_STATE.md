# GAP-DEC-11: consolidated arithmetic state and concrete interval criterion

2026-12-14. Source commit: 13714d7d67ce2ed9fc46f66e495c00ac641b1f22.

Status: LOCAL_COMPOSITION_KERNEL_PASS / COMPATIBILITY_REPORT_REPAIRED /
CONCRETE_INTERVAL_EQUIVALENCE_SOURCE / PINNED_COMPOSITION_REPLAY_PENDING.

## 1. Exact prior kernel result

The GAP-DEC-10 workflow run 49325255838, job 151779265021, successfully
built the entire ordinary Neoplatonic library, including InitialState.
The build logs give precisely [propext, Classical.choice, Quot.sound]
for these declarations:

- ExactXiState.atomicMass_eq_rawMoment
- ExactXiState.atomicRaw_eq_rawMoment
- ExactXiState.normalized_state_of_hadamard
- ExactXiState.initial_model_of_hadamard
- ExactXiState.rh_of_exact_interval_resolvent
- HilbertMoments.universalMap_unique
- HilbertMoments.existsUnique_pointed
- GroundingBridge.arithmetic_to_ground
- ExactXiState.rawMoment_centered_all

The prefix GrammyAndPrimes applies to each name above. The actual
Hadamard theorem remains an explicit theorem input in the local
composition. No RH proof or extra global axiom is implied.

All registered executable CI steps succeeded. The overall run failed
because the compatibility axiom-report wrapper qualified embeds_trans
and arithmetic_root_class in GroundingBridge instead of HilbertMoments.
Both namespace references were repaired in commit
4989dc74260c26ce9255cafd2554d52c2d77b66b. This did not modify the
underlying proofs. The pinned upstream replay was skipped in the
failed run. The unrelated GK-01 workflow 49325256021 succeeded.

## 2. Consolidation receipt

The previous standalone modules at 592fda77610817ec268ffdf462dccb6b08565e13
were checked against the canonical library at 4989dc74260c26ce9255cafd2554d52c2d77b66b.
All four source blob identities matched exactly. The compatibility
reports preserved 107 prior axiom requests, with the two namespace
references now corrected.

| Canonical module | Git blob | Prior audit declarations |
|---|---|---:|
| AnalyticLogos | d6d2c4993321fe55c72af5a50ad2c5f3a87a99e5 | 51 |
| AtomicMoments | f8fd4a289f94be40b52615165b14929fbd0a7f6b | 13 |
| HilbertMoments | 599fac0b4e7196c13885e1e75e9eb8d3c8949125 | 34 |
| ResolventLogos | b42c18025215df6f285a6d8b5e8cc7b103a8994f | 9 |

The previous turn independently retrieved and replayed nine exact
JavaScript regression suites at 592fda77610817ec268ffdf462dccb6b08565e13:
audit, cyclotomic_audit, moment_audit, completion_audit, resolvent_audit,
bernstein_audit, hadamard_reflection_audit, atomic_series_audit and
initiality_audit. All nine receipts matched. No new synthetic experiment
is needed for the mathematical construction in section 3.

## 3. Fixed complex Banach algebra

The previously kernel-checked converse used a Banach algebra B with
an interval-spectrum element T and a continuous linear functional phi
whose power coefficients equal the actual raw xi moments.

There is a particularly simple concrete choice of B which also gives
the forward direction. Fix

    B = C([0,1], C),    T(t)=t.

This is a unital complex Banach algebra with pointwise multiplication
and the supremum norm. Its spectrum satisfies

    sigma(T) = range(T) = [0,1].

For the summable positive atomic weights W_rho and nodes t_rho
obtained under RH, define

    phi(f) = sum_rho W_rho f(t_rho).

Absolute convergence follows from |f(t_rho)| <= ||f||_infty.
Consequently phi is complex linear and bounded:

    |phi(f)| <= A ||f||_infty,    A=sum_rho W_rho.

The exact power identity is

    phi(T^n) = sum_rho W_rho t_rho^n = a_n.

Thus, given the precise Hadamard theorem, RH implies existence of a
continuous complex-linear functional on this single fixed algebra
matching every raw arithmetic moment. Conversely, any such continuous
linear functional, even without an explicit positivity hypothesis,
supplies the holomorphic scalar resolvent on the slit plane, by the
previously kernel-checked rh_of_exact_interval_resolvent. Its exact
all-order coefficient equality proves RH.

This gives the following mathematical equivalence:

    RH iff exists phi in C([0,1],C)*,
                    forall n, phi(T^n)=a_n.

Here the star denotes the continuous complex-linear dual, not an
algebraic dual. The functional furnished under RH is positive on
nonnegative real continuous functions, by its explicit weights.
The converse only needs continuity and all the coefficient identities.
The norm bound and power identity are implemented in InitialState.lean
under GrammyAndPrimes.IntervalAlgebra. The equivalence declaration is
ExactXiState.rh_iff_concrete_interval_state. These new declarations
await kernel acceptance.

This route gives a concrete complex scalar resolvent directly from
the positive atomic state, avoiding abstract complexification of the
real cyclic Hilbert model. It does not assert that the real-Hilbert
localizers imply the concrete bounded functional without the separate
Hausdorff representation argument.

## 4. Actual upstream composition

The fixed upstream pin is unchanged:
AndrewVSutherland/schoenfeld-rh-lean at
0e52d7b1a83fb548f6395546828a923a2e3d9627.
The exact upstream xi definition was fetched and inspected again.
It is definitionally the same function as the local xi. The upstream
Hadamard theorem supplies the required contract, with its constant
and actual multiplicities.

VerifiedXi.lean.inc now includes:

    pinned_xi_initial_model
    pinned_rh_iff_concrete_interval_state

These specialize the ordinary library theorems to the exact upstream
Hadamard theorem. The compatibility analytic module now imports
InitialState and prints the composed axiom reports. The existing xi
replay consumes that same ordinary Lean proof fragment. No shell
script, workflow, dependency manifest, toolchain pin or upstream source
was modified in this phase. The earlier blocked shell-script edit was
not retried. The older optional VerifiedHadamard fragment remains as
historical source.

The integrated theorem specializes RH to the actual fixed prime-defined
state, and its initial real Hilbert representation remains unique up to
pointed isometry. The conditional explanatory-grounding theorem is
kernel accepted under its separate transport premises. No inference
from the arithmetic model to a personal deity is established.

## 5. Remaining verification

The source commit's CI run 49327214549 was queued at inspection.
Because each PR commit starts the existing concurrency group, this
report may supersede that run. The final head's workflow status is
the acceptance gate. Require successful ordinary library compilation,
all compatibility axiom reports, and the actual pinned xi replay.
In particular check the new fixed-algebra and pinned-initial-model
declarations for admitted or extra axioms.

All five AGENTS.md lookups for the root, canonical library and research
directories returned 404. No repository instruction file was available
there. The work was committed through the GitHub connector; previous
phases established the local Lean and direct GitHub network limitations.
No claim of a successful new end-to-end replay is made before CI.

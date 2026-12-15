# GAP-DEC-07: reflected Hadamard normalization and the atomic Logos

Date: 2026-12-14.
Status: REFLECTED_HADAMARD_WRITTEN_PROOF / ATOMIC_STATE_SOURCE /
EXACT_SYNTHETIC_REPLAY_PASS / KERNEL_ACCEPTANCE_PENDING.

## 1. Prior CI and repairs

GAP-DEC-06 run 49312338892 failed in the standalone Lean step.
Its executable CI checks passed. The logs show successful kernel
checking of the original Hilbert completion, the abstract analytic
order reduction (including finite_order), and all nine reported
ResolventLogos theorems, with their ordinary Lean axiom dependencies.
The failures were in the new fixed-xi germ composition proofs and
in polynomial type inference in the Bernstein parity cases.
The downstream integrated upstream replay was skipped.

The repairs in this phase explicitly type the analytic compositions,
the double inverse of Gamma_R, the product derivative, and the
cancellation of the two nonzero factors in the xi germ identity.
The Bernstein parity witnesses now fix the polynomial carrier.
These edits need their own successful CI replay. Local Lean and Lake
are unavailable. All three searched AGENTS.md locations returned 404.
The earlier blocked update to check_schoenfeld.sh was not retried.

## 2. Direct use of the actual Hadamard sum

The relevant pinned upstream is AndrewVSutherland/schoenfeld-rh-lean,
commit 0e52d7b1a83fb548f6395546828a923a2e3d9627. Its exact source
SchoenfeldRH/Xi/Compat.lean supplies hasSum_hadamard_riemannXi,
using SchoenfeldRH/Xi/Hadamard.lean. The Lean statement sums over
the distinct zeros of the actual entire Complex.riemannXi with
analyticOrderNatAt as multiplicity. It is

    sum_rho m_rho [1/(s-rho) + 1/rho] = xi'(s)/xi(s) + C

for every nonzero value xi(s), with C=xiConst. The actual summability
statement in Xi/Hadamard.lean also controls m_rho/|rho|^tau for
every tau>1. The proof package was previously built at this pin by
GAP-DEC-02's successful CI; the new integration is not yet replayed.

Write Lxi(s)=xi'(s)/xi(s). Differentiating xi(1-s)=xi(s) gives
Lxi(1-s)=-Lxi(s). Subtract the Hadamard identity at 1-s from the
identity at s. The entire genus-one regularization constant and the
1/rho terms cancel:

    2 Lxi(s) = sum_rho m_rho [1/(s-rho)-1/(1-s-rho)].

Let u=s-1/2 and z_rho=rho-1/2. For u nonzero and xi(s) nonzero,
the exact scalar identity is

    [1/(u-z)-1/(-u-z)]/(4u) = 1/[2(u^2-z^2)].

For the fixed germ of GAP-DEC-06, take u=sqrt(1-w). It follows that

    F(w) = xi'(1/2+sqrt(1-w)) /
             [2 sqrt(1-w) xi(1/2+sqrt(1-w))]
         = (1/2) sum_rho m_rho/[1-w-z_rho^2]

near w=0, without assuming RH. This route uses the actual upstream
genus-one sum and needs no new global entire function obtained by
squaring the centered coordinate. Both signs of the ordinates occur
in the full zero set; the factor 1/2 must be retained.

AnalyticLogos.lean adds the precise HadamardContract premise,
the functional-equation derivative, the reflected sum, the scalar
kernel identity, and the centered-sum germ. The contract is an
explicit analytic input, not a new global axiom. It is matched to the
upstream theorem in the optional VerifiedHadamard.lean.inc fragment.

## 3. Actual normalization and every raw moment

Write rho=beta+i gamma. The classical critical-strip theorem gives
0<beta<1. Consequently, for d_rho=1-z_rho^2,

    Re d_rho = 1-(beta-1/2)^2+gamma^2 > 3/4+gamma^2.

In particular |d_rho|>3/4, and Re(1/d_rho)>0. The usual xi
zero-count estimate, or the upstream summability at tau=2,
implies sum_rho m_rho/|d_rho|<infinity. For the latter route,
outside a fixed bounded set the displayed lower bound is comparable
to |rho|^2; the finitely many remaining zeros cause no problem.

Fix 0<=r<3/4. For |w|<=r,

    sum_rho (m_rho/(2|d_rho|))
                  sum_(n>=0) |w/d_rho|^n
    <= [1/(1-4r/3)] sum_rho m_rho/(2|d_rho|) < infinity.

This is a normal-convergence majorant for the double series.
Expand each reflected kernel by its geometric series and interchange
the absolutely convergent sums. By uniqueness of Taylor coefficients,
the actual fixed arithmetic moments of GAP-DEC-06 satisfy, at every n,

    a_n = [w^n]F(w)
        = (1/2) sum_rho m_rho/[1-(rho-1/2)^2]^(n+1).

This equality is unconditional in ordinary mathematics. It is the
remaining all-order coefficient extraction in the Lean integration.

The xi zeros are invariant under conjugation, with the same
multiplicity, since xi has real symmetry. Hence every a_n is real.
The normalizing constant A=a_0 is strictly positive, because the
real part of each summand is positive and the xi zero set is nonempty.
Classically that set is infinite, e.g. by the Riemann-von Mangoldt
counting theorem. This argument does not require RH, a numerical
value of xi, or a selected zero table. In particular a positive
normalizer alone cannot distinguish on-line from off-line spectra.

Lean source now obtains rawMoment 0 from arithmeticSeries_valid,
proves positive finite multiplicity and the critical-strip condition,
and gives normalizer_re_positive from HadamardContract and an explicit
nonempty-zero witness. It proves normalizer_real_of_rh from the
positive ordinate sum under RH. The unconditional realness of all
coefficients and the all-order interchange above are written proofs,
not yet kernel-checked declarations.

## 4. Under RH: all localizers and a genuine normalized state

Under RH, d_rho=1+gamma^2 is positive real. Define

    t_rho = 1/(1+gamma^2),
    W_rho = m_rho t_rho / 2.

Then 0<t_rho<=1, W_rho>0 and

    a_n = sum_rho W_rho t_rho^n,
    A = sum_rho W_rho.

The actual normalized measure and polynomial functional are

    mu = sum_rho (W_rho/A) delta_(t_rho),
    L(p) = sum_rho (W_rho/A) p(t_rho).

They satisfy L(1)=1 and L(X^n)=a_n/A. The sums are absolutely
convergent for every polynomial because each polynomial is bounded
on [0,1] and the weights have finite mass. Thus for every real
polynomial p,

    L(X p^2) = sum_rho (W_rho/A) t_rho p(t_rho)^2 >= 0,
    L((1-X) p^2) =
               sum_rho (W_rho/A) (1-t_rho) p(t_rho)^2 >= 0.

This derives the COMPLETE Hausdorff positivity family from the
actual Hadamard sum under RH. It does not postulate positivity as a
separate metaphysical condition. With the analytic converse proved
in earlier written notes, it establishes the RH equivalence to this
specific positive moment representation.

AtomicMoments.lean gives the abstract infinite atomic construction
for an arbitrary summable nonnegative weight family on [0,1] with
at least one positive weight. Its source proves positive total mass,
summability of every power moment and polynomial evaluation,
normalized linearity, and all-degree localizers. No finite-support
restriction is used. The actual xi instantiation and equality of
the total mass with rawMoment 0 are in VerifiedHadamard.lean.inc.
The final xi_normalized_state declaration still takes the exact
all-order coefficient equality as an explicit hypothesis. The
fragment is outside the ordinary standalone CI gate. There has
been no edit to the previously safety-blocked integration script.

## 5. Further operator structure and identifiable spectral data

Under RH, the infinite set of distinct absolute ordinates of zeros
produces infinitely many distinct t values in (0,1) accumulating only
at zero. Each nonzero polynomial has only finitely many roots, so
both localizers in section 4 are strictly positive on every nonzero
polynomial. In this setting the polynomial nullspace is trivial,
and the cyclic Hilbert space is infinite-dimensional.

Group the atoms by the distinct absolute ordinates Gamma_j, ordered
so that t_1>t_2>...>0. The multiplication operator T on L^2(mu)
is diagonal with eigenvalues t_j, one for each distinct atom, and
has no zero eigenspace. It is positive, injective, compact and
trace class. Indeed each positive absolute ordinate occurs with
at least two total multiplicity counts in the full zero set
(the +/- pair). If a central zero occurs its multiplicity is even
by the functional equation, also at least two. The grouped
unnormalized weight W_j therefore satisfies W_j>=t_j, so

    Tr(T) = sum_j t_j <= A.

Here multiplicity is encoded in the weights of the state rather
than an eigenspace of repeated dimension; this is the minimal
cyclic model. All of these statements concern the specified
arithmetic representation and are written mathematics.

Let c_n=a_n/A. Since the weights mu_j of the distinct nodes are
strictly positive and sum to one, dominated convergence gives

    lim_(n->infinity) c_(n+1)/c_n = t_1,
    lim_(n->infinity) c_n/t_1^n = mu_1.

The same formulas, applied to the residual sequence
c_n-mu_1 t_1^n, recover t_2 and mu_2, and so on. Thus the complete
moment sequence identifies every distinct absolute ordinate
Gamma_j=sqrt(1/t_j-1) and its corresponding weight. With A retained,
the paired zero multiplicities can also be recovered. This is an
exact asymptotic reconstruction and carries no guarantee of
stable inversion from finitely many approximate moments.

A useful explicit tail estimate, for every H>=0 and n>=0, is

    0 <= sum_(|gamma|>=H) (W_rho/A) t_rho^n
         <= (1+H^2)^(-n).

It follows immediately from the interval bound on the tail atoms
and normalized total mass. Higher moments suppress distant zeros;
normalization itself still depends on the full state.

This strengthens the arithmetic Logos description. The complete
prime-defined state picks a canonical minimal representation with
a compact trace-class generator under RH. The earlier hidden-sector
obstruction continues to hold for larger noncyclic models.
There is no inference here from this arithmetic category to the
existence of a personal deity or a physical first cause.

## 6. Exact executed regression

Run from the repository root:

    node grammy-and-primes/proof-mechanics/hadamard_reflection_audit.js

The script uses exact rational complex arithmetic for six complete
synthetic centered spectra. They include on-line conjugate pairs,
off-axis quartets, and a central zero of even multiplicity. The
logarithmic derivative is also evaluated independently by constructing
and differentiating the full synthetic polynomial. Tests cover the
factor of 1/2, the unconditional real positive normalization,
the strip majorant, geometric-series remainders, normalized moments,
localizers and the high-ordinate tail inequality.

Executed result:
    reflected terms                  165
    reflected sums / independent P    60
    positive real mass terms          33
    reality checks                   108
    strip majorants                   66
    exact series remainders           90
    normalized/localizer controls    126
    tail checks                      306
    central multiplicity control       1
    total                            955

The committed JSON records the exact result. These are synthetic
finite arithmetic regressions, not tests of actual zeta zeros or
proofs of RH.

## 7. Verification and next gate

Existing recursive CI compiles AnalyticLogos.lean, HilbertMoments.lean,
ResolventLogos.lean and the new AtomicMoments.lean. The optional
VerifiedHadamard.lean.inc needs an environment that imports the
pinned SchoenfeldRH.Xi.Compat and compiles the preceding modules in
the same Lean context. It has not been executed. No new shell script
or change to the previously blocked script was made.

The next kernel targets are the current compiler diagnostics,
the upstream Hadamard contract instantiation, the nonempty-zero
witness, and the actual coefficient interchange in section 3.
Then the exact normalized functional can be linked to the already
accepted abstract Hilbert model and resolvent. The written strict
positivity, trace-class bound and reconstruction theorem provide
additional mathematical checks for that final integrated model.

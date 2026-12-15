# GAP-DEC-05: scalar resolvent and finite-moment obstruction

Date: 2026-12-14
Status: RESOLVENT_AND_GERM_SOURCE / EXACT_FINITE_REPLAY_PASS /
KERNEL_REPLAY_PENDING / ACTUAL_XI_MOMENT_IDENTIFICATION_OPEN.

## 1. Repair the preceding formalization

The GAP-DEC-04 run 49291918118 failed in its standalone Lean compilation
step. Every executable audit passed. The new upstream xi replay was
skipped because that step failed.

Four reported source errors were repaired:

- In AnalyticLogos.finite_order, explicitly type the equation H=0
  and apply congrFun to obtain H(1)=0.
- Use the bottom-element bound for ENat rather than applying zero_le
  as a function.
- Specify the real scalar field and polynomial carrier when installing
  the seminormed core.
- Prove model_unit by the exact reproduces/one_mul/normalization rewrites
  instead of simp, which converted the target into a disjunction.

These are source repairs. Their successful elaboration must be
verified by the new CI run. The real Hilbert model and actual xi
bridge from GAP-DEC-04 must not yet be described as kernel-accepted.

## 2. Construct the actual scalar resolvent

Let B be a unital complex Banach algebra, T an element of B, and
phi a continuous complex-linear functional B -> C. Assume the
entire complex spectrum of T is contained in the real interval [0,1].
Define

    f(w) = phi((1 - w T)^(-1)),
    G(v) = f(1-v).

Here inverse means the algebra inverse at a unit. Lean uses Ring.inverse,
which is a total function; the unit theorem below ensures that the
relevant values really are inverses.

For v in the slit plane D = C \ (-infinity,0], the element
1-(1-v)T is invertible. When v=1 this is the identity. Otherwise,
write w=1-v. If w^(-1) were in [0,1], then for some real t in
that interval,

    (1-v)t = 1.

This forces t>0, Im(v)=0 and Re(v)=1-1/t<=0, contradicting v in D.
Hence w^(-1) lies outside the spectrum of T, so w^(-1)1-T is a
unit. Multiplying by the nonzero scalar w proves the claim.

Inversion in a Banach algebra is analytic at units. Composition
with the affine map v -> 1-(1-v)T and the continuous linear
functional phi shows that G is holomorphic on D.

The ordinary geometric expansion near w=0 is

    f(w) = sum_{n>=0} phi(T^n) w^n.

It converges for |w| ||T|| < 1, with the zero operator handled
by the trivial constant expansion. In the complex Hilbert case
phi(S) = A <Omega,S Omega> is a continuous linear functional in
S; the factor A can be absorbed into phi.

ResolventLogos.lean implements the reciprocal exclusion,
unit proof, analyticity, Mathlib's actual Banach-algebra geometric
power series, and the evaluation of every coefficient. It also
gives a sufficient condition for interval spectrum in a complex
C-star algebra carrying the stated star order and norm-one unit:
0<=T and ||T||<=1. This is a generic source theorem with explicit
typeclass premises. In particular, we have not yet obtained the
needed complex Hilbert realization from the real polynomial model,
or discharged the relevant complex operator order/spectrum instances.

The all-coefficient identity is stronger than an equality of truncated
moment vectors. A one-dimensional continuous multilinear coefficient
is determined by evaluating it on the all-ones tuple. Thus if an analytic
germ F has every Taylor coefficient phi(T^n), its formal series equals
that of f. Subtract the two expansions to obtain the zero series;
their germs agree. This uses no approximate spectral identification.

## 3. Composition with the actual xi

The new VerifiedResolvent.lean.inc fragment states a composition
theorem, using the actual pinned xi from GAP-DEC-04.

Let F be analytic near w=0 and suppose, near s=3/2,

    xi'(s) = xi(s) 2(s-1/2) F(1-(s-1/2)^2).

Suppose every Taylor coefficient of F equals phi(T^n) for the
specified interval-spectrum element T. The result of section 2
identifies F with f as a germ. The coordinate map
w(s)=1-(s-1/2)^2 is continuous at s=3/2, with w(3/2)=0.
Consequently the identity with F becomes the same identity with
G((s-1/2)^2). The actual xi slit-extension theorem from GAP-DEC-04
then excludes noncritical zeros and concludes Mathlib's RH.

This composes the scalar continuation and local coefficient-matching
mechanisms with the arithmetic theorem interface. The germ premise
must still be obtained from the actual prime-defined function, rather
than an arbitrary analytic F. The normalized sequence from GAP-DEC-03
has to be represented by the complexified Hilbert model. The pinned
Hadamard expansion is still required for the other implication
RH -> actual Hausdorff localizers.

The fragment includes the vector-state functional on bounded complex
linear endomorphisms, with the scalar normalization explicit.

Integration status: the fragment was committed, but the attempted
update to check_schoenfeld.sh was blocked by the connector's safety
check. It is not part of that script's current CI replay. The
standalone ResolventLogos.lean file is included by the existing
recursive standalone-Lean check. A future reviewed integration should
compile the fragment in the same environment as VerifiedXi.lean.inc,
with both AnalyticLogos and ResolventLogos loaded. No bypass of the
blocked script edit was attempted.

## 4. A constructive obstruction to finite-moment inference

Even restricting to positive probability measures on [0,1], any
finite initial moment list can be identical for distinct scalar
resolvents.

For integer m>=1 choose t_j=j/m for j=0,...,m. Put

    mu_even = sum_{j even} binom(m,j) delta_(t_j) / 2^(m-1),
    mu_odd  = sum_{j odd}  binom(m,j) delta_(t_j) / 2^(m-1).

Each measure is a probability measure: the alternating binomial
sum vanishes, and the total unsigned sum is 2^m. Their signed
difference integrates t^k to zero for every k<m. Indeed this is
the m-th finite difference of j^k, up to sign and scaling, and
a finite difference lowers polynomial degree. At degree m its
value is exactly

    (-1)^m m! / (2^(m-1) m^m).

Thus the first m moments agree (including the zeroth moment) while
the next one differs.

More strongly, write a=w/m. Their scalar resolvents at w differ
by the exact expression

    [(-1)^m m! a^m] /
    [2^(m-1) product_{j=0}^m (1-a j)].

Proof: let S_m(a) = sum_{j=0}^m (-1)^j binom(m,j)/(1-aj).
At m=0 the expression is 1. For a != 1 and away from the poles,
Pascal's identity gives

    S_m(a) = S_(m-1)(a) -
             (1-a)^(-1) S_(m-1)(a/(1-a)).

Using the induction hypothesis and a common denominator gives
S_m(a)=(-1)^m m! a^m/product_{j=0}^m(1-aj).
The rational-function identity holds at every point where its
denominator is nonzero. Normalizing by 2^(m-1) gives the claim.

This proves a sharp qualitative limitation: for every m the two
finite spectral models are positive contractions and have the same
first m moments, yet their resolvents differ at every nonzero w
away from the indicated poles. No increase in numeric precision
can turn a fixed finite coefficient vector into the needed
all-coefficient theorem. The construction is about finite
observability, not a counterexample to the actual Riemann hypothesis.

## 5. Executed exact controls

Run:

    node grammy-and-primes/proof-mechanics/resolvent_audit.js

The dependency-free audit uses exact rational complex arithmetic.
It checks 17 points of the real spectral interval against eight
complex slit-domain evaluation points, the exact geometric remainder
identity, and the boundary poles on the removed ray. It constructs
the even/odd measures for m=2..24 and checks their normalized moments,
their first nonmatching moments, and the exact rational resolvent
difference at five nonzero real or complex test values.

Results:

- 255 slit and reciprocal-exclusion checks.
- 136 inverse identities.
- 544 exact geometric remainder identities.
- 16 boundary-pole controls.
- 299 equal-moment checks.
- 23 first-differing-moment checks.
- 115 nonzero resolvent differences and 115 product identities.

The largest pair matches all moment orders 0 through 23 and differs
at order 24. No floating point arithmetic is used. The JSON is the
record of the executed result. These are synthetic mathematical
regressions, not actual zeta zero computations.

For the standalone source, after obtaining the pinned Mathlib cache:

    lake build Neoplatonic
    lake env lean grammy-and-primes/proof-mechanics/AnalyticLogos.lean
    lake env lean grammy-and-primes/proof-mechanics/HilbertMoments.lean
    lake env lean grammy-and-primes/proof-mechanics/ResolventLogos.lean

The local environment does not have Lean, Lake or GitHub DNS.
Source and exact test artifacts were committed via the connector.
The current CI result and actual xi integrated replay are independent
acceptance gates.

## 6. Consequences for the original project

The resolvent gives the desired mathematical mechanism: a positive
interval-spectrum representation of the exact arithmetic moments
produces a global holomorphic extension and thereby forbids
off-line zeros. The initial arithmetic Logos remains the written
universal-property theorem of GAP-DEC-03 until the full analytic
chain and continuous initial morphism are kernel-checked.

Next steps: repair and verify GAP-DEC-04 and GAP-DEC-05 source using
the reported compiler diagnostics; review and enable the integrated
actual xi replay; construct the complex Hilbert model (or an
independent complex polynomial completion) and identify the actual
prime-side xi germ with its all-order power coefficients. Then
verify the converse Hadamard-to-localizers theorem and the universal
continuous morphism. No theological or physical grounding premise
has been discharged by these constructions.

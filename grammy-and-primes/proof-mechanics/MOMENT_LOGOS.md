# GAP-DEC-03: a prime-defined moment category and its initial Logos

2026-12-14. Continuation of GAP-DEC-01 and GAP-DEC-02 on the
Grammy and Primes research branch.

Result: PRIME_SIDE_HAUSDORFF_CRITERION / INITIAL_POINTED_REPRESENTATION /
HIDDEN_SECTOR_OBSTRUCTION. The infinite-dimensional result below is a
written proof. The Lean module formalizes the finite positivity controls
and an abstract observational quotient, rather than the full analytic
criterion.

## 1. From the two RH proofs to a common arithmetic object

The preceding phase constructed faithful cyclotomic images of root
contrasts, but its exact norm budget precluded a generic proof of
grounding uniqueness. In this phase we select a concrete category of
arithmetic observables. Its generator and state come from the
logarithmic derivative of the Riemann xi function in the absolutely
convergent Euler-product half-plane. No grounding relation or
positivity premise is inserted into the definition of that state.

The ordinary analytic facts used below are the completed xi function,
its functional equation, its real symmetry, the critical strip for
its zeros, and its entire-function order of one. These are classical.
The genus-zero product after centering and squaring the variable is
the corresponding Hadamard factorization. See Edwards, Riemann's
Zeta Function, ch. 1, and the expositions
https://openmaths.org/courses/AG-LTF/support/NT-ZETA--NT-ZETA-05.html
and https://mathworld.wolfram.com/Xi-Function.html.

Related prior work includes Masatoshi Suzuki's *Aspects of the screw
function corresponding to the Riemann zeta-function*, J. London Math.
Soc., DOI 10.1112/jlms.12785, especially its Hankel moment criteria
(Theorem 1.8). This note makes no novelty claim for positivity criteria
or the GNS construction. Its chosen coordinate, prime-side state and
categorical interpretation are developed explicitly for this project.

## 2. A moment functional specified entirely on the prime side

Put

    xi(s) = (s(s-1)/2) pi^(-s/2) Gamma(s/2) zeta(s).
    Xi0(u) = xi(1/2+u).

Since Xi0 is even and real entire of order one, there is a real entire
H such that H(u^2)=Xi0(u), of order at most 1/2: indeed
M_H(R)=M_Xi0(sqrt(R)). Write v_j for the distinct zeros of H and
m_j for their positive multiplicities. This includes a possible zero
at v=0, with its order in H. The nonzero v_j are the squares of the
centered nontrivial zeta zeros, identifying the +/- pairs. The classical
genus-zero factorization gives

    H'(v)/H(v) = sum_j m_j/(v-v_j).

A possible zero at the origin contributes m_0/v. The sum converges
locally normally away from its poles, since sum_{v_j != 0} m_j/|v_j|
is finite. This also follows from the order bound. H has at least
one zero, as xi has nontrivial zeros. All v_j have Re(v_j)<1/4:
for rho=beta+i gamma, Re(v_j)=(beta-1/2)^2-gamma^2.

Choose the fixed center v=1 and define

    z_j = 1/(1-v_j),
    A   = H'(1)/H(1),
    c_n = [w^n] H'(1-w)/(A H(1-w)),  n>=0.

H(1)=xi(3/2)>0. Every z_j has strictly positive real part and
|z_j|<=4/3. The z_j are distinct, nonzero, with possible accumulation
only at 0, and sum m_j |z_j| is finite. Conjugation pairs these
coordinates and their multiplicities. It follows that

    A = sum_j m_j z_j > 0
    c_n = (sum_j m_j z_j^(n+1))/A,
    c_0 = 1.

The sequence is real, unconditionally. Crucially, its definition
does not require a zero list. Write s=1/2+sqrt(1-w), using the
analytic square-root branch at w=0. Then

    H'(1-w)/H(1-w)
      = (1/(2 sqrt(1-w))) [
          1/s + 1/(s-1) - (log pi)/2
          + digamma(s/2)/2 - sum_{n>=2} Lambda(n) n^(-s)
        ].

The prime-power series and all its finite derivatives converge
absolutely near w=0 because Re(s)>1 there. The formula follows from
the Euler product and differentiation of xi; it fixes every moment
using only prime powers and explicit archimedean terms. The weights
m_j z_j are generally complex before RH. We do not assume that they
form a positive measure.

Define a normalized real linear functional L on R[X] by L(X^n)=c_n.
Its proposed Hilbert-space norm comes from L(p^2). Let

    Q_-(p)=L(X p^2),        Q_+(p)=L((1-X)p^2).

These are the two Hausdorff localizing forms. Their sum is L(p^2).
Equivalently, for every d>=0 require the two (d+1)-square matrices

    (c_(i+j+1))_(0<=i,j<=d),
    (c_(i+j)-c_(i+j+1))_(0<=i,j<=d)

to be positive semidefinite.

## 3. The analytic equivalence

**Theorem (written proof).** The following statements are equivalent:

1. Riemann hypothesis.
2. Q_-(p)>=0 and Q_+(p)>=0 for every real polynomial p.
3. There exists a real Hilbert space K, a bounded self-adjoint
   operator 0<=T<=I on K, and a unit vector Omega, with
   <Omega,T^n Omega>=c_n for all n>=0.

Proof of 1=>2: under RH all v_j<=0 are real, hence 0<z_j<=1.
The weights mu_j=m_j z_j/A are positive and sum to one. Evaluate
the two forms as sums of mu_j z_j p(z_j)^2 and
mu_j(1-z_j)p(z_j)^2. Both are nonnegative.

Proof of 2=>3: define the symmetric bilinear form B(p,q)=L(pq).
It is positive semidefinite as the sum of the localizers. Let
N={p:B(p,p)=0}. Cauchy-Schwarz for B shows N is a subspace and
B descends to an inner product on R[X]/N.

Write B_-(p,q)=L(Xpq). This is positive semidefinite and
0<=B_-(p,p)<=B(p,p). The Cauchy-Schwarz inequality for B_- yields

    ||Xp||^2 = B_-(p,Xp)
             <= ||p|| ||Xp||.

If ||Xp||=0 this already gives the desired bound; otherwise divide
by ||Xp||. Thus ||Xp||<=||p||, and N is stable under multiplication
by X. This defines a symmetric contraction T on the quotient, which
extends to its real Hilbert completion. Moreover
0<=<Tp,p><=||p||^2 by the two localizers; density extends these bounds.
A bounded symmetric operator on the entire Hilbert space is
self-adjoint. The vector Omega=[1] has norm 1, and
T^n Omega=[X^n], yielding the stated moments.

Proof of 3=>1: complexify the Hilbert space and the real operator.
By the spectrum bound sigma(T) subset [0,1], the scalar resolvent

    R(w) = <Omega,(I-wT)^(-1) Omega>

(using the complex inner-product convention linear in the second
argument) is holomorphic on D=C\[1,infinity). For |w|<1 it has the
Neumann series sum c_n w^n. Consequently it agrees near zero with
H'(1-w)/(A H(1-w)). That quotient is meromorphic on D. The identity
theorem on the connected slit domain makes the two meromorphic
functions equal everywhere there. Any zero v_j of H causes a
genuine simple pole at w=1-v_j, with residue -m_j/A, so all these
poles must lie on [1,infinity). Therefore every v_j is real and
nonpositive. If u^2 is real and nonpositive, u has zero real part.
Applying this to u=rho-1/2 proves RH.

This proof uses a resolvent obstruction rather than a hypothetical
separating polynomial for an infinite complex spectrum. It handles
even real off-critical-line zeros: they give v_j>0 and a pole in
(0,1), which the positive contraction cannot accommodate. Testing
L(p^2)>=0 alone cannot exclude such real exterior atoms; the
support-sensitive upper localizer is essential to this argument.

## 4. A universal property, with an exact category

Fix the unconditional moment sequence c. Let M_c be the category
whose objects are triples (K,T,Omega) as in item 3. Morphisms are
linear isometries U:K->K' obeying U Omega=Omega' and UT=T'U.
They need not be surjective.

**Theorem.** RH holds if and only if M_c has an initial object. When
it exists, that initial object is cyclic and is unique up to a unique
pointed intertwining unitary (orthogonal isomorphism over R).

Under RH, use the Hilbert completion H_c from item 2=>3. For every
object (K,T,Omega), the map

    [p] -> p(T) Omega

is well-defined and isometric, since the moments give
<p(T)Omega,q(T)Omega>=L(pq). It extends uniquely by continuity to
the entire H_c and preserves the vector and action. Any morphism
from H_c must agree with this map on every polynomial vector,
which is dense by construction. Hence H_c is initial. An initial
object is in particular an object of M_c, so its existence implies
RH by item 3=>1. Initial objects are uniquely isomorphic in their
category. The unique morphisms in both directions are inverse
isometries.

This initial object has a direct spectral realization when RH holds:
take L^2(mu) for the probability measure mu=sum_j mu_j delta_(z_j),
T multiplication by X, and Omega the constant 1. Polynomial
functions are dense in L^2(mu), since continuous functions on
[0,1] are dense and polynomials uniformly approximate them. The
measure has no atom at 0, so T is injective; the unbounded
self-adjoint operator sqrt(T^(-1)-I), defined by spectral calculus
on its maximal domain, has the absolute ordinates |Im rho| as
its eigenvalues, with the H-zero pairing and weights specified
above. This squared-coordinate model does not recover the sign
of an ordinate. It also does not reproduce a multiplicity-m_j
eigenspace of dimension m_j: m_j enters the distinguished state
as a weight.

The universal object is determined by the Euler-product-side
moments, without externally choosing spectral labels or a list of
zeros. This is a stronger arithmetic specification than the
GAP-DEC-01 weighted coordinate model. It is an abstract observable
ground in the stated category, not a proof of any claim about
physical or theological causality.

## 5. Why categorical universality still permits hidden worlds

For any object (K,T,Omega), adjoin any Hilbert space J and any
self-adjoint contraction 0<=S<=I on J. Then

    (K direct-sum J, T direct-sum S, (Omega,0))

reproduces all the moments exactly. The initial-object morphism
lands inside the cyclic subspace generated by (Omega,0); J is
invisible. For a two-copy representation, the diagonal state
(Omega,Omega)/sqrt(2) gives the same phenomenon with the
anti-diagonal sector invisible. Thus initiality supplies a unique
minimal object and a unique map into every moment model, not
uniqueness of the total ambient representation.

The new Lean file isolates an elementary version of this property:
given a squared-distance kernel d of formal observations and a
compatible generator action, it constructs the intrinsic quotient
by d(a,b)=0 from any realization. It proves unique injective
evaluation into every realization of that kernel, exact image,
intertwining, observed squared-distance preservation, and
bijectivity onto algebraically generated realizations. It also
formalizes the finite localizer identities and negative pair
witness. The analytic identity theorem, infinite-dimensional
completion, and derivation of the kernel from actual xi moments
remain written mathematics, not Lean declarations in this module.

## 6. Exact and numerical experiments

The standard-library JavaScript audit uses exact rational complex
arithmetic. On finite synthetic spectra it verifies 125 coefficients
by independently dividing the formal logarithmic derivative of
the polynomial H(1-w), 1,080 quadratic/moment identities, 21
on-line Gram/localizer determinant controls, 13 interpolation
values, five sign witnesses, and 50 normalized doubled-state
checks.

An off-axis conjugate pair has a real degree-six interpolation
polynomial that takes values i and -i there and vanishes on the
five ordinary atoms. Its normalized Gram value is exactly

    -116985024/540285749.

After multiplying every good multiplicity by 10^18, all 12 leading
principal minors of the three moment forms up to matrix dimension
4 are positive. The same degree-six witness still gives

    -1827891/6614073828125000001827891.

This is a precise low-degree false-positive control. A synthetic
real exterior atom is detected by the upper localizer while its
ordinary Gram and lower-localizer values are positive. The reported
experiments concern artificial spectra, not actual zeta zeros.

The optional Python/mpmath probe computes the actual xi moments
through degree 8 by differentiating the Euler-product-side formula
(no zero list). It repeats at 70 and 100 decimal digits and requires
identical printed values. For example

    A   = 0.02306796403023128767973
    c_1 = 0.001599023983799548235552
    c_2 = 0.000006164564873028078698031.

All 12 numerical leading determinants through dimension 4 are
positive. The fourth lower-localizer determinant is about
3.04516587897813e-47. Numerical conditioning is severe and
these are not interval-certified bounds.

As a separate sanity check, a prime-power sieve through 1,000,000
sums 78,734 terms of -zeta'/zeta(3/2). The exact omitted positive
tail is bounded by

    integral_N^infinity log(x) x^(-3/2) dx
      = 2(log N+2)/sqrt(N),

using Lambda(n)<=log n and monotonicity for n>=2. The floating
evaluation of the resulting enclosure for A is approximately
[0.00825265216794341, 0.0240681627259077], containing the direct
high-precision result. The arithmetic bound is exact; the floating
endpoints are not certified intervals.

Reproduction from the repo root:

    node grammy-and-primes/proof-mechanics/moment_audit.js
    lake env lean grammy-and-primes/proof-mechanics/MomentLogos.lean
    python -m pip install mpmath==1.3.0
    python grammy-and-primes/proof-mechanics/xi_moment_probe.py

The numerical probe is optional and is kept out of the normal
dependency-free CI audit. Both results JSON files record their
respective executed experiments.

## 7. Implications for the original question

The prior GAP-DEC-02 CI run 49286731372 completed successfully,
including the actual imported Schoenfeld theorem at its pinned
commit. That proves the analytic interface in GAP-DEC-01 was
discharged; the cofinal ontological ledger remains a conditional
premise. This new result instead selects a concrete category with
an arithmetic state determined independently on the Euler-product
side. Either independently verified RH proof, once supplied to
the classical argument, gives exactly the same universal object.
No preference between the proof architectures is needed at this
interface. The next actual bridge is from this category to an
independently justified relation of physical or metaphysical
grounding. The hidden-sector construction precisely limits what
such a bridge can infer from arithmetic observables.

A useful next formal target is the Hausdorff moment / scalar
resolvent equivalence, using the already pinned upstream xi
factorization library from GAP-DEC-02. First prove the abstract
moment-to-contraction theorem for real polynomials and the
complexified resolvent identity. Then instantiate its arithmetic
coefficients through the centered xi factorization. That would
kernel-check the conditional existence of this categorical Logos,
without adding divine-existence axioms or treating a spectral
projection as metaphysical evidence.

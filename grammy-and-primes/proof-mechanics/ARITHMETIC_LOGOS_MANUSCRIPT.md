# Prime-defined moments, the Riemann hypothesis, and a canonical arithmetic representation

**Consolidated research manuscript, GAP-DEC-12.** December 14, 2026.

Verified mathematical baseline:
[ce5c02969a1fdd18e725c2b402c0e5f12eca41c9](https://github.com/patrickdugan/OntologicalProofs/tree/ce5c02969a1fdd18e725c2b402c0e5f12eca41c9).
[Successful integrated kernel replay](https://github.com/patrickdugan/OntologicalProofs/actions/runs/49327434970).
This is a formalization and synthesis of classical analytic and moment-theoretic
arguments. No claim of priority for a new criterion, or of a proof of RH, is
made. The ontological application is explicitly conditional.

## Abstract

We associate a canonical sequence of Taylor coefficients to the Riemann xi
function using its centered squared coordinate near a point in the half-plane
of absolute convergence. Its germ has a direct prime-side formula. Reflection
of the genus-one Hadamard logarithmic derivative cancels the regularization
constant and gives an absolutely convergent expression for every coefficient in
terms of the actual xi zeros and their multiplicities. The Riemann hypothesis is
equivalent to the existence of a continuous complex-linear functional on
\(C([0,1],\mathbb C)\) matching all these coefficients on powers of the fixed
coordinate function. Under RH the functional is positive and explicitly atomic.
Its normalized polynomial Gram form determines a completed cyclic Hilbert
representation with a unique pointed isometric intertwiner into every ambient
representation of the same state. We formalize these results in Lean against
the pinned actual Hadamard theorem, then isolate the extra assumptions required
to transport the arithmetic initial object into a theory of explanatory
grounding.

## 1. Definitions and the arithmetic state

Let

\[
\xi(s)=\frac{s(s-1)}2\,\pi^{-s/2}\Gamma(s/2)\zeta(s).
\]

The entire extension, including its removable values at zero and one, is
defined in the formalization using the pole-removed completed zeta:

\[
\xi(s)=\frac{s(s-1)\Lambda_0(s)+1}{2}.
\]

Here \(\Lambda_0\) denotes the modified completed zeta, while \(\Lambda(n)\)
below denotes the von Mangoldt function. These are different objects.

Use the principal square root near \(1\), and set

\[
s(w)=\frac12+\sqrt{1-w},\qquad
F(w)=\frac{\xi'(s(w))}{2\sqrt{1-w}\,\xi(s(w))},\qquad
a_n=[w^n]F(w).
\tag{1}
\]

The germ is analytic at zero. Indeed \(s(0)=3/2\), where the Euler
product and gamma factor are nonzero. The square root and denominator
remain analytic and nonzero in a neighborhood of this point. Equation (1)
fixes every coefficient independently of any proposed representation.

**Proposition 1 (prime-side definition).** Put
\(\operatorname{arch}(s)=s(s-1)\Gamma_{\mathbb R}(s)/2\), with
\(\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)\). Near \(w=0\),

\[
F(w)=\frac{1}{2\sqrt{1-w}}
\left(\frac{\operatorname{arch}'(s(w))}{\operatorname{arch}(s(w))}
-\sum_{m\ge2}\frac{\Lambda(m)}{m^{s(w)}}\right).
\tag{2}
\]

*Proof.* For \(\Re s>1\), the standard logarithmic derivative of the Euler
product gives
\(\zeta'(s)/\zeta(s)=-\sum_{m\ge2}\Lambda(m)m^{-s}\).
Use \(\xi=\operatorname{arch}\,\zeta\) and the product rule. Since
\(\Re s(0)>1\), the Dirichlet series converges absolutely in a neighborhood
of the germ. \(\square\)

Lean uses Mathlib's bundled von Mangoldt L-series and its exact derivative
identity. It proves germ analyticity and uniqueness of the chosen
multilinear Taylor series. Relevant declarations in
\(\texttt{GrammyAndPrimes.ExactXiState}\) are
\(\texttt{germ_analytic}\), \(\texttt{arithmeticSeries_unique}\),
\(\texttt{xi_log_prime}\), and \(\texttt{primeSeries_valid}\).

## 2. Reflected Hadamard formula

Let \(\mathcal Z=\{\rho:\xi(\rho)=0\}\) be the set of distinct complex zeros;
write \(m_\rho\) for the positive order of vanishing. The entire function
has the functional equation \(\xi(1-s)=\xi(s)\) and its zeros are in
\(0<\Re\rho<1\). The actual genus-one Hadamard theorem used here states, at
every nonzero value of \(\xi\),

\[
\frac{\xi'(s)}{\xi(s)}+C
=\sum_{\rho\in\mathcal Z}m_\rho
\left(\frac1{s-\rho}+\frac1{\rho}\right).
\tag{3}
\]

The summation convention is the convergent grouped-by-distinct-zero
sum in the pinned Lean theorem, including multiplicity. All manipulations
below preserve that convention.

**Theorem 2 (all-order coefficient identity).** Define

\[
d_\rho=1-(\rho-\tfrac12)^2,\quad
z_\rho=d_\rho^{-1},\quad b_\rho=\frac{m_\rho}{2d_\rho}.
\]

Then \(\sum_\rho |b_\rho|<\infty\), and

\[
\boxed{a_n=\sum_{\rho\in\mathcal Z}b_\rho z_\rho^n
=\frac12\sum_{\rho\in\mathcal Z}
\frac{m_\rho}{[1-(\rho-\tfrac12)^2]^{n+1}}.}
\tag{4}
\]

*Proof.* Reflection yields
\(\xi'(1-s)/\xi(1-s)=-\xi'(s)/\xi(s)\). Subtract (3) at \(1-s\)
from (3) at \(s\). Both constant terms and all \(1/\rho\) terms cancel.
With \(u=s-\tfrac12\), \(q=\rho-\tfrac12\),

\[
\frac{1}{4u}\left(\frac1{u-q}-\frac1{-u-q}\right)
=\frac1{2(u^2-q^2)}.
\]

At \(u=\sqrt{1-w}\) this gives the centered sum

\[
F(w)=\sum_{\rho\in\mathcal Z}\frac{b_\rho}{1-wz_\rho}
\tag{5}
\]

near \(w=0\). In particular \(\sum_\rho b_\rho=F(0)\) is an
unconditionally convergent complex sum (Lean's \(\texttt{HasSum}\)).
In the finite-dimensional complex target, unconditional summability
implies summability of the norms. Alternatively the usual Hadamard
growth estimate gives absolute convergence directly.

Writing \(\rho=\beta+i\gamma\), the critical strip gives

\[
\Re d_\rho=1-(\beta-\tfrac12)^2+\gamma^2>
\tfrac34+\gamma^2.
\]

Thus \(|z_\rho|<4/3\). For \(|w|\le r<3/4\), the geometric
double series has the summable majorant

\[
\sum_\rho |b_\rho|\sum_{n\ge0}|wz_\rho|^n
\le\frac{\sum_\rho|b_\rho|}{1-4r/3}.
\]

Interchange the absolutely convergent sums and use the uniqueness of
Taylor coefficients. The kernel implementation uses the slightly weaker
uniform node bound \(2\) and a guaranteed radius \(1/2\); this suffices
to identify *every* Taylor coefficient. \(\square\)

**Normalization.** Put \(A=a_0\). The zero set is nonempty: otherwise
the reflected sum forces \(\xi'/\xi=0\) everywhere, hence the entire
function is constant, contrary to the exact values
\(\xi(1)=1/2\), \(\xi(2)=\pi/6>1/2\).
Since \(\Re(1/d_\rho)>0\), equation (4) implies \(\Re A>0\).
Complex conjugation preserves the zero set and its multiplicities by
the real symmetry of \(\xi\). The absolutely convergent sum (4) is
therefore real for every \(n\); in particular \(A>0\).

The pinned Lean replay checks (3), the nonempty-zero proof,
\(\Re A>0\), the absolute double-series interchange and (4). Realness
of all coefficients under RH is kernel-checked. The unconditional
realness argument by conjugation is included here as ordinary
mathematics; no additional Lean declaration for it is asserted.

## 3. Fixed-algebra characterization of RH

Use the single fixed unital complex Banach algebra
\(B=C([0,1],\mathbb C)\), with supremum norm and pointwise
multiplication. Let \(X\in B\) be the coordinate \(X(t)=t\).
Its spectrum in \(B\) is exactly its range \([0,1]\).

**Theorem 3 (verified fixed interval criterion).** The following are
equivalent.

1. The Riemann hypothesis.
2. There is a continuous complex-linear functional \(\phi:B\to\mathbb C\)
   with \(\phi(X^n)=a_n\) for every \(n\ge0\).

*Proof, forward.* Under RH, \(\rho=\frac12+i\gamma_\rho\). Therefore

\[
t_\rho=\frac1{1+\gamma_\rho^2}\in(0,1],\qquad
W_\rho=\frac{m_\rho t_\rho}2>0,\qquad
a_n=\sum_\rho W_\rho t_\rho^n.
\tag{6}
\]

The total mass is \(A=\sum_\rho W_\rho>0\).
Define \(\phi(f)=\sum_\rho W_\rho f(t_\rho)\).
Absolute convergence and the bound
\(|\phi(f)|\le A\|f\|_\infty\) give a continuous linear functional.
Its power moments are exactly (6).

*Proof, reverse.* For \(v\) in the slit domain
\(D=\mathbb C\setminus(-\infty,0]\), define

\[
G(v)=\phi((1-(1-v)X)^{-1}).
\tag{7}
\]

For \(v=1\) the inverse is the unit. Otherwise, if the inverse failed to
exist, \((1-v)^{-1}\) would lie in \(\sigma(X)=[0,1]\).
Then \((1-v)t=1\) for a real \(0<t\le1\), forcing \(v=1-1/t\le0\)
real, a contradiction. Inversion in the Banach algebra is analytic at
units, so \(G\) is holomorphic on \(D\).
Its geometric expansion near \(w=0\) is

\[
G(1-w)=\sum_{n\ge0}\phi(X^n)w^n=F(w).
\]

On the connected half-plane \(\Re s>1/2\),
\((s-\tfrac12)^2\in D\). The holomorphic function

\[
J(s)=2(s-\tfrac12)G((s-\tfrac12)^2)
\]

satisfies \(\xi'=\xi J\) near \(3/2\) by (1). The identity theorem
propagates the equation throughout that half-plane. A zero there
would have finite positive order \(m\), because the entire \(\xi\)
is nontrivial. Its derivative has order \(m-1\), while multiplication
by the holomorphic \(J\) has order at least \(m\) (or is identically
zero). This is impossible. Reflection excludes the left half-plane
as well. The actual nontrivial zeta-zero correspondence proves RH.
\(\square\)

The converse is valid for any unital complex Banach algebra and any
element of spectrum contained in \([0,1]\), if its scalar power moments
are the exact sequence (1). Positivity of the candidate functional is
unnecessary in that direction. The forward construction supplies it.

The exact Lean headline is
\(\texttt{GrammyAndPrimes.ExactXiState.pinned_rh_iff_concrete_interval_state}\).
The full upstream instantiation passed CI, rather than merely taking
the Hadamard contract as an unproved premise.

### 3.1 Polynomial boundedness and uniqueness (written consequences)

Let \(\ell:\mathbb C[X]\to\mathbb C\) be the polynomial functional
\(\ell(\sum_n p_n X^n)=\sum_n p_n a_n\).
By Weierstrass approximation, the polynomials are dense in \(B\).
Any continuous functional on \(B\) matching \(\ell\) is unique.
It exists exactly when \(\ell\) is bounded in the supremum norm of
\([0,1]\), by unique continuous extension.

Under RH, \(\phi(1)=A\) and the estimate in the forward proof implies
\(\|\phi\|=A\). Consequently another equivalent condition is

\[
\boxed{
\sup_{\substack{p\in\mathbb C[X]\\\|p\|_{\infty,[0,1]}\le1}}
|\ell(p)|=A.
}
\tag{8}
\]

Under failure of RH, the supremum is infinite. The same criterion may
use real polynomials: boundedness on the real polynomials extends to
complex polynomials by splitting into real and imaginary parts.
Under RH the norm of the real functional is also \(A\).
Thus if RH is false, every proposed finite bound admits a polynomial
witness violating it. This is a qualitative existence assertion;
it supplies neither an effective witness degree nor a decision procedure.

Equations (8) and the uniqueness and norm conclusions are written
corollaries of Theorem 3, not separate kernel-checked statements in
this release.

## 4. The real moment and Hilbert constructions

Set \(c_n=a_n/A\) and let \(L:\mathbb R[X]\to\mathbb R\) be the unique
polynomial functional \(L(X^n)=c_n\).
Under RH its measure is explicitly

\[
\mu=\sum_{\rho\in\mathcal Z}\frac{W_\rho}{A}\delta_{t_\rho}.
\tag{9}
\]

This is a probability measure on the compact interval, and
\(L(p)=\int p\,d\mu\).

**Proposition 4 (written Hausdorff equivalence).** The existence of the
probability measure representing \(L\), and hence RH for this particular
fixed arithmetic state, is equivalent to the two localizer conditions

\[
L(Xp^2)\ge0,\qquad L((1-X)p^2)\ge0\qquad(p\in\mathbb R[X]).
\tag{10}
\]

The implication from RH to (10) is included in the checked
initial-state theorem. The converse here uses the ordinary Hausdorff
moment argument.

*Proof.* A probability measure on the interval gives (10).
Conversely, the two inequalities imply \(L(p^2)\ge0\) by addition.
Splitting exponents by parity gives \(L(X^a(1-X)^b)\ge0\) for all
nonnegative integers \(a,b\). In the odd-odd case use

\[
X(1-X)p^2=X((1-X)p)^2+(1-X)(Xp)^2.
\]

For \(N\ge1\), form the Bernstein-grid probability measure with weights
\(\binom Nk L(X^k(1-X)^{N-k})\) at \(k/N\).
The weights sum to \(L(1)=1\) by the binomial identity, and their
normalized falling-factorial moments are exactly \(c_r\) for \(r\le N\).
This follows by applying \(L\) to the polynomial identity obtained from
\((k)_r\binom Nk=(N)_r\binom{N-r}{k-r}\).
Ordinary moments tend to \(c_r\) for each fixed \(r\), since normalized
falling factorials uniformly approximate \((k/N)^r\).
Weak compactness of probability measures on the interval gives a
representing measure. Polynomial density gives uniqueness.
Its continuous integration functional multiplied by \(A\) realizes the
raw sequence in Theorem 3, proving the converse. \(\square\)

The nonnegative Bernstein weights, their mass and their first two
factorial-moment identities have been kernel-checked. The full weak-limit
argument in Proposition 4 remains a written proof.

### 4.1 Hilbert completion and initiality

For any real \(L\) satisfying (10), define the semidefinite Gram form
\(\langle p,q\rangle_L=L(pq)\). Multiplication by \(X\) is symmetric
and contractive in the induced seminorm. One direct estimate applies
Cauchy--Schwarz to the positive semidefinite form \(L(Xpq)\) and the
upper localizer inequality. It gives

\[
L(X^2p^2)\le L(p^2).
\]

In particular the nullspace is invariant under multiplication by \(X\).
Quotient by the nullspace and complete to obtain a real Hilbert space
\(\mathcal H\), dense polynomial observations \(j(p)\), and bounded
operator \(Tj(p)=j(Xp)\). Its quadratic forms satisfy
\(0\le T\le I\), and the distinguished vector \(\Omega=j(1)\) is a unit
vector when \(L(1)=1\).

**Theorem 5 (verified initiality).** Given such \(L\), every ambient
Hilbert representation \((K,S,k)\) with continuous generator and
linear polynomial observations satisfying

\[
\langle k(p),k(q)\rangle=L(pq),\qquad Sk(p)=k(Xp)
\]

admits a unique linear isometry \(U:\mathcal H\to K\) such that

\[
U\Omega=k(1),\qquad UT=SU.
\tag{11}
\]

Its range is exactly the closed polynomial-generated subspace
\(\overline{\{k(p):p\in\mathbb R[X]\}}\).

*Proof.* The assignment \(Uj(p)=k(p)\) preserves the seminorm, is
well-defined on its null quotient, and extends uniquely and isometrically
by completeness. The pointed and intertwining identities hold on the
dense domain and extend continuously. Any other pointed intertwiner
agrees on the orbit of the unit, then on polynomials by linearity, and
on its closure by continuity. The range of an isometry from a complete
space is closed; the range contains the polynomial observations and is
contained in their closure. \(\square\)

The entire construction, including the uniqueness and range assertions,
is kernel-checked using ordinary Lean Hilbert and isometric-extension APIs.
The actual arithmetic instance is the theorem
\(\texttt{GrammyAndPrimes.ExactXiState.pinned_xi_initial_model}\), whose
only remaining mathematical hypothesis is Mathlib's RH.

The adjective *initial* is used for the category with the stated objects
and pointed isometric intertwiners. It specifies an object up to unique
pointed isomorphism among cyclic models. Literal equality of carriers
is unnecessary. The current formalization proves the universal property
directly; it does not implement a separate CategoryTheory instance.

### 4.2 Additional spectral consequences (written mathematics)

In the atomic model (9), the cyclic completion is \(L^2(\mu)\) with
\(T\) multiplication by \(t\). Polynomial density follows from
Weierstrass approximation and density of continuous functions in
\(L^2\) of a finite regular measure. Group repeated nodes and write
the distinct positive nodes in decreasing order as \(t_j\).
The zeros of the entire function are discrete, hence only finitely
many have bounded ordinate in the critical strip. The distinct nodes
can accumulate only at zero.

The minimal operator is positive, injective, compact and trace class.
The sum of multiplicities at a positive absolute ordinate is at least
two by reflection, and the central zero, if present, has even positive
multiplicity. Thus each grouped raw weight is at least its node and

\[
\operatorname{Tr}T=\sum_j t_j\le A.
\]

The complete normalized moments determine the nodes and their grouped
probability weights. The largest node and its weight are recovered by
\(t_1=\lim_n c_{n+1}/c_n\) and
\(\mu_1=\lim_n c_n/t_1^n\), by dominated convergence; subtract its
contribution and iterate. This gives exact asymptotic reconstruction,
with no finite-precision stability claim. For every \(H\ge0\), the
normalized contribution of zeros with \(|\gamma|\ge H\) to \(c_n\) is
at most \((1+H^2)^{-n}\). These conclusions are mathematical
corollaries; the trace-class and reconstruction statements have no
separate kernel certificates in this release.

## 5. What the universal property says about grounding

For the fixed state \(L\), write \(P\preceq Q\) when a pointed
isometric intertwiner from \(P\) to \(Q\) exists. This is a preorder.
Its strict part consists of embeddings without a reverse embedding.
The cyclic object \(M\) embeds every ambient object. The strict
extension roots are exactly its mutual-embedding class: if \(Q\)
does not embed \(M\), then \(M\) is a strict predecessor of \(Q\);
if \(Q\) embeds \(M\), any proposed strict predecessor \(P\)
admits a reverse embedding \(Q\to M\to P\), a contradiction.

The quotient by mutual embeddability therefore has a unique least class.
For the class of the cyclic object, mutual embeddability implies
pointed isomorphism since any embedding into the cyclic object
has closed range containing its dense polynomial observations.
This is the mathematical first-principle interpretation of the
arithmetic category. Lean verifies the root-class identity
\(\texttt{arithmetic_root_class}\); the quotient interpretation is
the written consequence just described.

**Theorem 6 (verified conditional grounding transport).** Let
\(\mathcal E\) be a type of entities with an independently specified
priority relation \(R\). Write \(R^*\) for reflexive-transitive
reachability. Suppose there is a map \(f\) from the arithmetic ambient
representation type into \(\mathcal E\) satisfying:

- If \(P\preceq Q\), then \(f(P)R^*f(Q)\).
- Every \(x\in\mathcal E\) has \(f(Q)R^*x\) for some ambient \(Q\).
- \(xRy\) implies that \(yR^*x\) is false.

Then there exists a unique entity with no priority predecessor that
reaches every entity.

*Proof.* The cyclic \(M\) reaches every representation under
\(\preceq\). The first two conditions and transitivity give
\(f(M)R^*x\) for every \(x\). A predecessor \(yRf(M)\) would contradict
acyclicity because \(f(M)R^*y\). Thus \(f(M)\) has no predecessor.
If another predecessor-free entity reaches every entity, it reaches
\(f(M)\), and any ancestor of a root equals that root. \(\square\)

This is the precise result checked by
\(\texttt{GrammyAndPrimes.GroundingBridge.arithmetic_to_ground}\).
Its arithmetic input is independently constructed under RH.
Existence of the map, explanatory-reach preservation, coverage and
acyclicity are substantive hypotheses about the intended domain.

Coverage cannot be inferred simply from a faithful arithmetic
embedding. The disjoint union of two natural-number chains supplies
a formal well-founded countermodel with a faithfully embedded
arithmetic copy and no universal root. More generally adjoining
an isolated component to a representation preorder preserves its
internal arithmetic structure while destroying coverage. An ambient
Hilbert representation can likewise contain hidden orthogonal
directions while retaining every observation of the cyclic state.

The initial object is a property of the specified mathematical
representation category. Its application to physical reality depends
on the explanatory transport. Attribution of consciousness, will,
goodness, creative agency or any religious identification requires
further philosophical premises. The original proposition "RH implies
God exists" consequently has a conditional first-principle version
with these premises displayed; it is not a theorem about an
independently specified personal deity.

## 6. Finite observability and limitations

For any integer \(m\ge1\), place probability weights
\(2^{1-m}\binom mj\) on the points \(j/m\), taking even \(j\) for
one measure and odd \(j\) for another. Their moments of degrees
\(0,\ldots,m-1\) agree, by the finite difference of a polynomial
of degree below \(m\). Their degree-\(m\) difference is
\((-1)^m m!/(2^{m-1}m^m)\). Their scalar resolvents differ by

\[
\frac{(-1)^m m!(w/m)^m}
{2^{m-1}\prod_{j=0}^m(1-wj/m)}.
\]

Thus even positive finite models admit arbitrarily long identical
moment prefixes. Off-axis synthetic spectral controls elsewhere in
the bundle also admit deceptive finite prefixes. The exact criterion
requires the complete coefficient sequence. Neither the Taylor
definition, the atomic proof, nor the universal-property theorem
supplies an all-orders certificate of positivity for the actual xi
without assuming RH.

This finite ambiguity is compatible with the uniqueness theorem for
the complete state. It also illustrates why no finite experiment
constitutes evidence for the physical coverage premise in Theorem 6.

## 7. Formal verification, scope and reproducibility

The immutable verified baseline is the branch commit
ce5c02969a1fdd18e725c2b402c0e5f12eca41c9, tested as the PR merge
checkout recorded in workflow run 49327434970, job 151787048738.
Every step, including the ordinary Neoplatonic build, all registered
finite tests, standalone axiom-report checks, and the actual pinned
Schoenfeld and xi replay, succeeded. The independent GK-01 workflow
49327434912 also succeeded.

The machine-readable companion receipt
[GAP_DEC_12_KERNEL_RECEIPT.json](GAP_DEC_12_KERNEL_RECEIPT.json)
records the full parsed declaration reports from the successful
Grammy and Primes job: 502 occurrences, 207 distinct declarations,
and no dependencies outside the allowed classical Lean axioms
\(\texttt{propext}\), \(\texttt{Classical.choice}\), and
\(\texttt{Quot.sound}\). These are counts of reported declarations,
not the size of the dependency closure or the number of novel theorems.

| Mathematical claim | Checked declaration or boundary |
|---|---|
| Prime-defined analytic germ | ExactXiState.primeSeries_valid |
| Actual upstream Hadamard sum | ExactXiState.pinned_xi_hadamard |
| Nonempty xi zero set, positive real part of A | ExactXiState.pinned_xi_nonempty, pinned_xi_normalizer_positive |
| All raw coefficients from actual xi zeros | ExactXiState.pinned_xi_all_coefficients |
| Positive atomic moments under RH | ExactXiState.pinned_xi_positive_moments |
| RH iff concrete continuous functional | ExactXiState.pinned_rh_iff_concrete_interval_state |
| Norm-bounded polynomial criterion, exact dual norm and uniqueness | Written corollaries of Theorem 3 |
| Full localizer-to-measure implication | Written Proposition 4; finite Bernstein lemmas checked |
| Actual arithmetic initial model | ExactXiState.pinned_xi_initial_model |
| Continuous uniqueness and exact image | HilbertMoments.existsUnique_pointed, universalMap_range |
| Trace class and spectral recovery | Written corollaries |
| Arithmetic root class | HilbertMoments.arithmetic_root_class |
| Conditional ontological transport | GroundingBridge.arithmetic_to_ground |
| Coverage countermodel | GroundingBridge.disjoint_no_first_principle |

All Lean names in the table have the namespace prefix
GrammyAndPrimes. Canonical source lives in
Neoplatonic/ArithmeticLogos/{AnalyticLogos,AtomicMoments,HilbertMoments,
ResolventLogos,InitialState}.lean. The actual upstream specialization
lives in grammy-and-primes/proof-mechanics/VerifiedXi.lean.inc.

To reproduce, use the repository's verified baseline, matching
lean-toolchain and lake-manifest.json, then the existing workflow
.github/workflows/grammy-and-primes.yml. It builds Neoplatonic, runs
the registered finite tests, checks each standalone Lean script and
runs the already committed check_schoenfeld.sh replay at the exact
upstream pin. The additional nine synthetic JS suites were
independently retrieved and replayed at the earlier source commit
592fda77610817ec268ffdf462dccb6b08565e13 with matching JSON receipts.
They are regression controls and do not test the truth of RH.

The fixed external mathematical source is
[AndrewVSutherland/schoenfeld-rh-lean, commit 0e52d7b](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627),
particularly SchoenfeldRH/Xi/Compat.lean and the vendored
CompletedXi definition and Hadamard development. Mathlib is pinned
at [56a005855ea17e0b0958f73ec801ae140b0a1679](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).
The classical ingredients are the completed zeta functional equation,
Hadamard factorization, the Hausdorff moment problem, Weierstrass
approximation and the cyclic Hilbert/GNS construction. A separate
literature comparison would be required for any priority claim about
this specific change of coordinate and formulation.

## 8. Conclusion

The complete arithmetic state is now fixed by the prime side,
identified with the actual spectral sum, and connected by a
kernel-checked equivalence to a concrete continuous functional.
Under RH its canonical cyclic Hilbert representation and continuous
universal property follow in the same checked development. The
mathematical representation theorem is ready for independent
reproduction at its pinned baseline. The written strengthening
lemmas and philosophical grounding hypotheses retain the distinct
verification boundaries recorded above.

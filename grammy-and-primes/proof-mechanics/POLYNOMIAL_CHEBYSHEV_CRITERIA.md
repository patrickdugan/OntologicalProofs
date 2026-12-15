# GAP-DEC-13: polynomial norm and shifted Chebyshev criteria

Date: 2026-12-15.
Status: PRIOR_END_TO_END_KERNEL_PASS / POLYNOMIAL_NORM_LEAN_SOURCE /
CHEBYSHEV_WRITTEN_PROOF / EXACT_SYNTHETIC_REPLAY_PASS.

## 1. Verified baseline and scope

The mathematical baseline ce5c02969a1fdd18e725c2b402c0e5f12eca41c9
passed the full integrated workflow 49327434970, and the documentation
head a1befa567a52c1eda0057dbc2e6bb3dcd5b7fb44 also passed both workflows
(Grammy and Primes 49329809603 and GK-01 49329809863).
The previous 207-declaration receipt records the classical axiom audit.
The new source has not yet passed its own complete kernel replay.

This phase pursues the manuscript's polynomial criterion using ordinary
Lean imports, and derives a scalar Chebyshev criterion with a conformal
pole formula. It does not assert a proof of RH, a new unconditional
positivity bound, or a theological consequence beyond the prior explicit
grounding hypotheses.

## 2. Formal polynomial norm and uniqueness targets

Write \(B=C([0,1],\mathbb C)\) and \(X(t)=t\). The exact raw
coefficients \(a_n\) are already defined by the prime-side germ and
identified with the actual reflected Hadamard sum by the verified
baseline. Define, for finitely supported complex coefficient vectors \(p\),

\[
E(p)=\sum_n p_n X^n,\qquad
\ell(p)=\sum_n p_n a_n.
\]

The implementation uses \(\mathbb N\to_0\mathbb C\), with both maps
constructed using Finsupp.linearCombination. This gives the same
formal polynomial space and avoids placing a topology on the coefficient
vectors independently of their interval evaluation.

**Theorem (written; new Lean source).** RH is equivalent to existence
of a finite \(K\in\mathbb R\) such that

\[
\|\ell(p)\|\le K\|E(p)\|_\infty
\quad\text{for every finitely supported }p.
\]

Indeed, the boundedness forces \(\ell\) to vanish on \(\ker E\).
The evaluation image is dense in \(B\): the complex polynomial
subalgebra in the real coordinate contains constants, separates
points, and is closed under conjugation. The complex Stone-Weierstrass
theorem gives density. Therefore the induced linear functional on the
image extends uniquely and continuously to \(B\). Its moments are
exactly the \(a_n\). Apply the previously verified fixed-algebra
equivalence. Conversely a continuous functional gives the bound with
its operator norm.

Under RH the positive atomic evaluation state has operator norm exactly
\(A=a_0>0\), as witnessed by the constant function 1. Thus the sharp
version is

\[
\mathrm{RH}\quad\Longleftrightarrow\quad
|\ell(p)|\le |a_0|\|E(p)\|_\infty\quad(\forall p).
\]

Moreover the continuous state, when it exists, is unique. Under
failure of RH, for every proposed finite \(K\), some finite coefficient
vector violates the inequality. This is existential; it supplies no
effective degree bound.

InitialState.lean now contains polynomialStarAlgebra, its separating
points proof, polynomialEval_dense, the continuous extension through
LinearMap.extendOfNorm, unique_extension and evalCLM_norm. The four
headline xi declarations are rh_iff_polynomial_bound,
rh_iff_sharp_polynomial_bound, unique_concrete_state_of_rh and
polynomial_witness_of_not_rh. VerifiedXi.lean.inc specializes them to the
unchanged pinned upstream Hadamard theorem. The new Lean code needs
kernel acceptance. The earlier complete state and resolvent converse
are independently verified; the new norm criterion does not alter them.

## 3. A single scalar Chebyshev sequence

Let \(T_n\) be the ordinary first-kind Chebyshev polynomials and put

\[
P_n(t)=T_n(2t-1),\qquad u_n=\ell(P_n).
\]

This is a finite integer triangular transformation of the raw moments
at every n. The coefficient recurrence is

\[
P_0=1,\quad P_1=2t-1,\quad
P_{n+1}=(4t-2)P_n-P_{n-1}.
\]

In particular \(u_0=A\). Under RH, \(P_n\) has sup norm at most one
on \([0,1]\); the positive state therefore gives \(|u_n|\le A\).

The converse is stronger than one might first expect. Merely
subexponential growth of these particular scalar moments suffices.

**Theorem (written).** The following conditions are equivalent:
RH; the inequalities \(|u_n|\le A\) for all n; boundedness of \(u_n\);
and \(\limsup_{n\to\infty}|u_n|^{1/n}\le1\).

*Proof.* Let \(F(w)\) be the exact xi germ of GAP-DEC-12. Form the
generating series \(U(r)=\sum_{n\ge0}u_n r^n\).
The Chebyshev generating identity holds coefficientwise in the
polynomial ring, so applying \(\ell\) coefficientwise is legitimate.
Using

\[
\sum_{n\ge0}T_n(x)r^n
=\frac{1-xr}{1-2xr+r^2}
=\frac12+\frac{1-r^2}{2(1-2xr+r^2)}
\]

at \(x=2t-1\), one obtains

\[
\boxed{2U(r)-A=\frac{1-r}{1+r}
F\!\left(\frac{4r}{(1+r)^2}\right).}
\tag{1}
\]

The equality is initially formal, and gives a convergent analytic
germ near zero since \(F\) is analytic there. In fact the branch of
the square root fixed at 1 gives

\[
s(r)=\frac12+\frac{1-r}{1+r},\qquad
\boxed{U(r)=\frac A2+\frac14\,\frac{\xi'(s(r))}{\xi(s(r))}.}
\tag{2}
\]

The map \(s(r)\) sends the open unit disk biholomorphically to
\(\Re s>1/2\), with \(s(0)=3/2\). If the coefficient growth is
subexponential, \(U\) is holomorphic on the disk. Equation (2) and
the identity theorem exclude all zeros of \(\xi\) in that half-plane:
the logarithmic derivative has a genuine simple pole at any zero
of positive multiplicity, including multiple zeros. Equivalently,
one can use the previously checked analytic-order obstruction on the
equation for \(\xi'\). Reflection excludes the left half-plane.
This gives RH. The remaining implications follow from the sharp
positive bound and elementary Cauchy-Hadamard theory. \(\square\)

In this phase the Chebyshev theorem is a written consequence of the
checked arithmetic germ. The exact finite generating identity is
independently tested below; it is not yet a Lean theorem.

## 4. Exact pole radius and high-ordinate conditioning

If a zero \(\rho=\frac12+\delta+i\gamma\) has \(\delta>0\), its
conformal image

\[
r_\rho=\frac{1-(\rho-\frac12)}{1+(\rho-\frac12)}
\]

is strictly inside the disk, with

\[
|r_\rho|^2=
\frac{(1-\delta)^2+\gamma^2}{(1+\delta)^2+\gamma^2}.
\tag{3}
\]

The Möbius derivative is nonzero in the disk and distinct zeros
map to distinct points. The pole of (2) cannot disappear by
combining contributions of different zeros. The Taylor radius is
therefore exactly

\[
R=\min\left(1,\inf_{\Re\rho>1/2}|r_\rho|\right).
\]

If the set is empty use \(R=1\): by nonemptiness of the xi zero
set and RH, at least one zero maps to the unit circle away from -1,
so (2) has a boundary pole. If an off-line zero exists, discreteness
of the xi zeros, the critical-strip bound, and \(|r_\rho|\to1\)
as \(|\gamma|\to\infty\) imply that the minimum interior radius is
attained. Analyticity up to the nearest pole and Cauchy-Hadamard
then give

\[
\limsup_{n\to\infty}|u_n|^{1/n}=R^{-1}.
\]

In particular a specific off-line zero forces a lower bound on
the limiting exponential growth rate:

\[
\limsup_n \frac{\log |u_n|}{n}
\ge \frac12\log\frac{(1+\delta)^2+\gamma^2}
{(1-\delta)^2+\gamma^2}.
\]

Interpret \(\log0=-\infty\). For bounded positive delta and large
absolute gamma, the right side is \(2\delta/\gamma^2+O(\gamma^{-4})\).
This is a conditioning obstruction: high-ordinate, small-offset
violations can give arbitrarily weak exponential rates. It does not
bound the first violating degree. Contributions may interfere for
a finite prefix, and the nearest pole controls the asymptotic radius.

## 5. Executed exact synthetic audit

chebyshev_interval_audit.js uses rational complex arithmetic and
five complete finite synthetic spectra represented as reflected pairs.
The off-axis examples include conjugate quartets. It checks
the triangular coefficient transform through degree 32 and the
sharp bound through degree 256. It verifies the Joukowski relation
\(T_n(2t-1)=(r^n+r^{-n})/2\), the conformal radius, and the exact
finite generating remainder

\[
(1-2xr+r^2)\sum_{n=0}^N T_n(x)r^n
=1-xr-T_{N+1}(x)r^{N+1}+T_N(x)r^{N+2}.
\]

| Synthetic model | Smallest pole radius squared | First degree with abs(u_n)>A, up to 256 |
|---|---:|---:|
| Positive line | 1 | None |
| Central even multiplicity | 1 | None |
| Off-axis low | 13/25 | 2 |
| Off-axis conjugate | 61/221 | 2 |
| Off-axis high (delta=1/4, gamma=8 plus line pair) | 1033/1049 | 112 |

There are 2,841 exact checks: 14 conformal radii, 476 root identities,
165 triangular transforms, 1,290 realness checks, 514 positive
bounds, 40 generating identities, 336 finite remainders and six
off-axis margin controls. All passed. The JSON receipt is
chebyshev_interval_results.json. Run:

    node grammy-and-primes/proof-mechanics/chebyshev_interval_audit.js

These are synthetic finite controls. They do not estimate the
locations of actual zeta zeros or prove a bound on the actual sequence.

## 6. Related work and priority boundary

A focused literature check confirms considerable mathematical overlap
with published and preprint criteria. No priority claim is appropriate.

* Suvrit Sra, "On some positivity properties of the Riemann Xi
  function", arXiv:2611.02944v1, 2 November 2026
  (https://arxiv.org/html/2611.02944v1, equation (1.2), Proposition A.1
  and section 5.4). Sra uses the same squared centered coordinate
  \(h(v)=\xi(1/2+\sqrt v)/\xi(1/2)\), and the RH criteria include
  complete monotonicity and slit-plane extension of its logarithmic
  derivative. The present germ is precisely \(h'(1-w)/h(1-w)\).
  The analytic zero-exclusion mechanism is shared. The distinguishing
  emphasis here is its prime-defined compact interval functional,
  the actual Lean verification and the initiality/grounding analysis.
* Blaize Rouyea and Corey Bourgeois, "A Chebyshev Trace Criterion for
  the Riemann Hypothesis", August 2026, author abstract and results
  register (https://www.rblabs.cloud/chebyshev-trace and
  https://www.rblabs.cloud/research/lean). Their order-three anharmonic
  descent produces a different moment sequence, then a Chebyshev
  boundedness criterion and unit-disk pole obstruction. The present
  elementary squared-coordinate version is closely analogous. Its
  particular simplification is (2), a direct Möbius composition of
  the logarithmic derivative at 3/2. This comparison is based on the
  author abstract/register and indexed preprint abstract, not an
  independent audit of their complete proof.
* Payam Danesh, "A Moment Framework for the Riemann Hypothesis",
  viXra:2605.0060v1, 16 May 2026
  (https://vixra.org/numth/2605 and
  https://vixra.org/pdf/2605.0060v1.pdf). The abstract describes
  central logarithmic coefficients and Hausdorff/Stieltjes positivity
  as a reduction. This is an unreviewed related preprint; only its
  stated scope was assessed here, not the full proof.
* Nicholas G. Polson, "Riemann Hypothesis: a GGC factorisation",
  arXiv:1806.07964 (https://arxiv.org/abs/1806.07964), is an earlier
  related direction through generalized gamma convolutions. See Sra's
  section 5.4 for a recent comparison with the reciprocal-law literature.

This is a limited literature check, not an exhaustive review. The
mathematical value of this repository is the reproducible actual
Lean composition and the careful separation of the arithmetic result
from metaphysical transport. The new Chebyshev result is a synthesis
in the fixed coordinate; its boundedness criterion has clear precedent
in the related literature.

## 7. Verification boundary and next gate

The new polynomial norm and uniqueness source, the specialization
fragment, the Chebyshev written proof and the exact synthetic receipt
are committed on the existing research branch. The previously
successful full Lean baseline and pinned dependencies remain in
history. No change to the integration shell script or CI workflow
was made in this phase.

The next gate is kernel acceptance of the polynomial norm theorem
and its specialization, followed by a formal Chebyshev generating
identity and Möbius/analytic-order converse. The user-visible
mathematical conclusion remains an equivalent criterion for RH,
with the actual proof of its all-orders bound open.

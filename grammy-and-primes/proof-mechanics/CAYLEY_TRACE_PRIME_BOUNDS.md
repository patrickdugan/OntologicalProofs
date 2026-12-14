# GAP-DEC-14: scalar trace formalization and prime-side cutoff bounds

Date: 2026-12-15.

Status: PRIOR_INTEGRATED_BASELINE_PASS / POLYNOMIAL_INDUCTION_REPAIR /
CAYLEY_TRACE_LEAN_SOURCE / WRITTEN_PRIME_CUTOFF_BOUNDS /
EXACT_SYNTHETIC_REPLAY_PASS.

## 1. Verification boundary

The last completely accepted integrated baseline remains
ce5c02969a1fdd18e725c2b402c0e5f12eca41c9. The documentation head
a1befa567a52c1eda0057dbc2e6bb3dcd5b7fb44 passed both workflows as well.

GAP-DEC-13 run 49392436891 failed during the ordinary library build:
the polynomial star-closure proof retained the original range-membership
hypothesis when inducting on the polynomial. This produced conditional
induction hypotheses of the wrong type. Commit
6bfc42123ce8541099c6e0c47fc8471294699485 clears that dependency.
The upstream replay was skipped by the failed run. The repaired
polynomial norm theorem still needs its own successful kernel replay.

This phase adds ChebyshevLogos.lean to the normal Neoplatonic build,
extends the existing compatibility axiom reports, and specializes the
new declarations in VerifiedXi.lean.inc. No change to the existing
integration shell script, workflow, upstream pin or dependency manifest
was required. The new Lean source awaits kernel acceptance. Local Lean
and Lake are absent. All five AGENTS.md lookups returned 404.

## 2. Formalization target

Let \(a_n\) be the exact raw arithmetic moments of the previous
verified manuscript. Define the shifted polynomials recursively:

\[
P_0=1,\quad P_1=2X-1,\quad
P_{n+2}=(4X-2)P_{n+1}-P_n,\qquad
u_n=\ell(P_n).
\]

For two nonzero complex roots \(q,p\) with \(qp=1\),
\(q+p=4t-2\), induction gives the finite identity

\[
P_n(t)=\tfrac12(q^n+p^n).
\]

The rational generating kernel follows by a common denominator:

\[
\frac1{1-rq}+\frac1{1-rp}-1
=\frac{(1-r)/(1+r)}{1-[4r/(1+r)^2]t}.
\tag{1}
\]

For an actual xi zero write \(z=\rho-\frac12\), \(t=(1-z^2)^{-1}\)
and \(b=m_\rho t/2\). The roots are

\[
q=\frac{1-z}{1+z},\qquad p=\frac{1+z}{1-z}.
\]

The open critical strip gives nonzero denominators and
\(|q|,|p|\le3\); under RH both norms are exactly one.
All-order coefficient extraction already identifies the raw
moments with the centered Hadamard sum. Summability and finite
polynomial linearity therefore give

\[
u_n=\sum_\rho b_\rho(q_\rho^n+p_\rho^n)/2.
\tag{2}
\]

The new Lean source implements this finite polynomial transformation
through its finitely supported coefficient vector. It uses the previously
accepted double-series identity at half-scaled Cayley nodes. A conservative
norm bound four gives a common disk of convergence of radius 1/4.
Apply (1) and the actual centered sum there to obtain the local identity

\[
U(r)=\sum_{n\ge0}u_n r^n
=\frac{a_0}{2}+\frac14\frac{\xi'(s(r))}{\xi(s(r))},
\qquad
s(r)=\tfrac12+\frac{1-r}{1+r}.
\tag{3}
\]

The square-coordinate relation used in this composition is
\(1-(s(r)-1/2)^2=4r/(1+r)^2\).

The analytic converse is independent of the Hadamard sum once the
actual germ (3) has been identified. The map \(c(z)=(1-z)/(1+z)\)
is involutive away from its pole. It sends the right half-plane into
the open disk. A holomorphic extension \(U\) of the germ throughout
that disk would provide

\[
J(s)=4[U(c(s-\tfrac12))-a_0/2]
\]

on \(\Re s>1/2\). The local equation \(\xi'=\xi J\) propagates
by the identity theorem; the verified analytic-order obstruction
excludes zeros there. Reflection supplies RH.

The headline formalization targets are:

* shifted_eval_two_roots, two_root_generating_kernel;
* polynomial_from_centered_sum, traceMoment_spectral;
* trace_warp_germ, diskGerm_warp_identity, diskMoment_eq_traceMoment;
* rh_of_disk_extension, rh_iff_trace_bound, rh_iff_bounded_trace,
  rh_iff_unit_radius.

The pinned fragment specializes the last criteria to the actual
upstream Hadamard theorem. These declarations are new source,
not yet a verified extension of the earlier accepted baseline.

## 3. An unconditional coefficient envelope

The strip supplies a uniform comparison between the absolute
spectral mass and its real part. Put \(\delta=\Re\rho-1/2\),
\(\gamma=\Im\rho\), \(d=1-(\delta+i\gamma)^2\).
Then

\[
\Re d\ge 3/4+\gamma^2,\qquad |\Im d|\le|\gamma|.
\]

The elementary inequality
\((\gamma^2+3/4)^2-3\gamma^2=(\gamma^2-3/4)^2\ge0\)
implies \(|d|/\Re d\le2/\sqrt3\). Since
\(b_\rho=m_\rho/(2d)\),

\[
\sum_\rho |b_\rho|
\le \frac2{\sqrt3}\Re\sum_\rho b_\rho
=\frac2{\sqrt3}a_0.
\]

Here the realness of \(a_0\) follows from conjugation as in the
written baseline manuscript. In particular

\[
\boxed{|u_n|\le (2/\sqrt3)a_0\,3^n.}
\tag{4}
\]

This is an unconditional bound from classical xi properties, but
the exponential factor remains too large for the RH criterion.

A certified low-height band would improve the exponential factor:
if all zeros with \(|\gamma|<H\) lie on the critical line, then every
root in (2) has norm at most

\[
L_H=\sqrt{\frac{H^2+9/4}{H^2+1/4}},
\qquad |u_n|\le(2/\sqrt3)a_0 L_H^n.
\tag{5}
\]

For the high band, each numerator squared is at most
\(\gamma^2+9/4\) and each denominator squared is at least
\(\gamma^2+1/4\); their ratio decreases with \(\gamma^2\).
For the low band the root norms are one. This is a conditional
statement for any certified H, without claiming a particular current
verification height. The factor \(L_H-1\) is asymptotic to \(H^{-2}\).
It quantifies why a large verified band gives only an approximate
radius criterion.

The sector estimate, (4) and (5) are written consequences. The
source proves the separate elementary root bound, subject to CI.

## 4. Direct prime-coordinate coefficients

The conversion from monomial moments is badly conditioned. All
roots of \(P_n\) lie in (0,1) for n>0, so its coefficients
alternate in sign. Consequently its coefficient one-norm is

\[
\|P_n\|_1=|P_n(-1)|=T_n(3)
=\tfrac12[(3+2\sqrt2)^n+(3-2\sqrt2)^n].
\]

If each raw moment has absolute error at most \(\epsilon\), the
worst-case propagated error is exactly \(\epsilon T_n(3)\).
This follows by maximizing the finite linear combination over
independent errors of modulus at most epsilon. In particular, forming
the triangular transformation from approximate monomial moments is
a poor numerical route at large n.

Instead, compute (3) directly in its Cayley coordinate. Since

\[
s(r)=3/2-\frac{2r}{1+r},
\quad
k^{-s(r)}=k^{-3/2}\exp\!\left(2\log(k)\frac r{1+r}\right),
\]

define

\[
B_n(x)=[r^n]\exp\!\left(\frac{xr}{1+r}\right).
\]

They are signed generalized Laguerre coefficients, with
\(B_0=1\), \(B_1=x\), and

\[
(n+1)B_{n+1}=(x-2n)B_n-(n-1)B_{n-1}.
\tag{6}
\]

Derive (6) by differentiating the exponential:
\((1+r)^2 E'(r)=xE(r)\), then comparing coefficients.
For \(n\ge1\) the independent finite expression is

\[
B_n(x)=\sum_{j=1}^n
\frac{x^j}{j!}(-1)^{n-j}\binom{n-1}{j-1}.
\]

This gives a direct prime-side evaluation scheme for each \(u_n\)
with \(n\ge1\):

\[
u_n=\tfrac14[r^n]\frac{\operatorname{arch}'(s(r))}
{\operatorname{arch}(s(r))}
-\tfrac14\sum_{k\ge2}\Lambda(k)k^{-3/2} B_n(2\log k).
\tag{7}
\]

The constant normalization term in (3) contributes only at n=0.
On any closed disk of radius \(R<1/3\), absolute convergence of
the Dirichlet series justifies coefficientwise extraction in (7).

## 5. A rigorous raw prime-tail bound

Let \(N\ge3\) be an integer cutoff and \(0<R<1/3\).
On \(|r|=R\),

\[
\Re s(r)\ge \sigma_R=\tfrac12+\frac{1-R}{1+R}>1.
\]

The difference between the exact coefficient \(u_n\) and the
coefficient \(u_n^{(N)}\) of (7) using only \(k\le N\), with
the archimedean term exact, satisfies for every \(n\ge1\)

\[
\boxed{
|u_n-u_n^{(N)}|\le
\frac{R^{-n}N^{1-\sigma_R}}4
\left[\frac{\log N}{\sigma_R-1}
+\frac1{(\sigma_R-1)^2}\right].
}
\tag{8}
\]

Indeed \(\Lambda(k)\le\log k\), so the absolute tail on the
circle is bounded by \(\sum_{k>N}\log(k)k^{-\sigma_R}\).
The summand is decreasing beyond N>=3. Its integral evaluates
to the displayed expression without \(R^{-n}/4\).
Apply the Cauchy coefficient bound.

This is unconditional. It addresses only truncation of the prime
sum, not floating-point errors or computation of the archimedean
derivatives. The constraint \(R<1/3\) makes it ineffective at
high order unless N is very large.

## 6. Remove the common density pole before expanding

Let \(E(x)=\psi(x)-x\), where \(\psi\) is the Chebyshev function
of primes. For \(\Re s>1\), partial summation gives

\[
\sum_{k\ge2}\Lambda(k)k^{-s}
=\frac{s}{s-1}+s\int_1^\infty E(x)x^{-s-1}\,dx.
\]

Write \(\digamma=\Gamma'/\Gamma\) for the digamma function,
distinct from the prime Chebyshev function. The exact pole
cancellation in the logarithmic derivative is

\[
\boxed{\frac{\xi'(s)}{\xi(s)}
=\frac1s-1-\frac{\log\pi}{2}+\frac12\digamma(s/2)
-s\int_1^\infty E(x)x^{-s-1}\,dx.}
\tag{9}
\]

The explicit \(1/(s-1)\) in the archimedean derivative and
the \(s/(s-1)\) prime-density term cancel, leaving -1.
This is valuable numerical conditioning independently of any
attempt to prove RH.

Under RH the exact pinned Schoenfeld theorem supplies
\(|E(x)|\le\sqrt x\log^2x/(8\pi)\) for \(x\ge73.2\).
The integral in (9) is then locally normally convergent on
\(\Re s>1/2\). For any cutoff \(N\ge74\), truncate only that
integral at N, retaining the exact remaining terms. The finite
integral has an equivalent finite prime-sum form via partial
summation. It is regular at s=1, so no separate subtraction of
two large pole-containing Taylor series is needed.

For \(0<R<1\), put
\(\eta=(1-R)/(1+R)\), \(S=1/2+1/\eta\). On \(|r|=R\),
\(\Re s(r)-1/2\ge\eta\) and \(|s(r)|\le S\).
The conditional error bound for every \(n\ge1\) becomes

\[
\boxed{
|u_n-u_n^{(N),\mathrm{comp}}|
\le\frac{S R^{-n}N^{-\eta}}{32\pi}
\left[
\frac{\log^2N}{\eta}
+\frac{2\log N}{\eta^2}
+\frac2{\eta^3}
\right].
}
\tag{10}
\]

This is Cauchy's coefficient estimate applied to the tail
integral in (9). Substitute \(x=e^y\) and integrate
\(y^2e^{-\eta y}\) from \(\log N\) to infinity to obtain
the bracket. Crucially, the extension of the cutoff analysis to
all \(R<1\) uses RH via Schoenfeld. It cannot establish RH
without an independent substitute for that bound.

The fixed-mesh numerical comparison in the receipt merely evaluates
these analytic upper bounds in floating point. At N=10^12,
for n=4 the raw bound is about 31.49 and the compensated
conditional bound about 2.38e-5. At n=16 the corresponding
bounds remain about 2.16e10 and 618.4. These are illustrative
estimates, not certified numerical enclosures or a prime sieve
to that cutoff. The underlying formulas make clear why the
density subtraction helps and why high-order certification is
still expensive.

## 7. Executed controls

The dependency-free prime_cayley_audit.js checks the recurrence
against its independent finite formula and the formal derivative
identity for 12 rational parameters and degrees through 64.
It also checks the Chebyshev coefficient one-norm, the strip
sector bound and the high-ordinate root bounds by exact BigInt
rational arithmetic.

    node grammy-and-primes/proof-mechanics/prime_cayley_audit.js

Executed receipt:
- independent Laguerre/exponential coefficients: 768
- derivative identity: 768
- triangular error amplification: 65
- strip sector: 48
- high-ordinate bound: 168
- total: 1,817 exact checks.

The preceding 2,841 Chebyshev controls remain in their own receipt.
Neither audit computes actual zeta-zero locations or certifies the
sharp all-order bound on the true arithmetic sequence. Sections 3
through 6 are written mathematical results; their new quantitative
claims have not been formalized in Lean in this phase.

The next gate is acceptance of the new Lean trace module and the
actual upstream specialization. Further work can derive exact
coefficient-level prime error certificates after the main-density
subtraction, or seek an independent bound replacing the conditional
Schoenfeld premise. The currently verified RH equivalence and
conditional first-principle theorem remain the mathematical boundary.

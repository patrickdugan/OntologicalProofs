# GAP-DEC-16: anchored Haar covariance and an eventual-sign criterion

Date: 2026-12-15.

Status: INTEGRATED_CHEBYSHEV_KERNEL_PASS / ANCHORED_COVARIANCE_CRITERION_WRITTEN /
FINITE_ACTUAL_PRIME_INTERVALS_PASS.

## 1. Kernel acceptance and research boundary

The complete mathematical head 394b5cc01fb3e18553543b9fb926a663d7e251eb
passed both workflows. Grammy and Primes run 49398209044, job 152040526373,
accepted the ordinary Lean build, registered arithmetic tests, compatibility
axiom reports and actual pinned upstream replay. GK-01 run 49398208965
also passed.

The new machine-readable GAP_DEC_16_KERNEL_RECEIPT.json records 600
axiom-report occurrences for 252 distinct declarations, with no reported
dependencies outside propext, Classical.choice and Quot.sound. In particular
the actual pinned versions of the sharp polynomial bound, polynomial
witness, unique continuous state, all-order Chebyshev transform, sharp
trace bound, bounded trace and unit-radius equivalence are accepted.

This phase preserves that verified proof source. The new covariance
theorems below are written mathematical reductions and their finite
certificates are executable rational-interval calculations. No new Lean
certificate for the infinite covariance claims is asserted. All five
checked AGENTS.md paths returned 404. No workflow, toolchain, upstream
dependency or replay-script changes were made.

## 2. Classical mean-square literature

The preceding dyadic energy criterion overlaps directly with classical
mean-square estimates for the prime number theorem. In particular Brent,
Platt and Trudgian, *The mean square of the error term in the prime number
theorem*, Journal of Number Theory 238 (2022), 740–762,
DOI 10.1016/j.jnt.2021.09.016, establish under RH

\[
\limsup_{X\to\infty}\frac1{X^2}\int_X^{2X}(\psi(x)-x)^2\,dx\le0.8603.
\]

They also give a positive unconditional eventual lower bound and prove
nonconvergence of the continuous-X normalized mean square. See the
published abstract and arXiv:2008.06140:

- https://doi.org/10.1016/j.jnt.2021.09.016
- https://arxiv.org/abs/2008.06140

This is a stronger conditional uniform energy bound than the
Schoenfeld-derived logarithmic polynomial ceiling used in GAP-DEC-15.
Cramér's classical conditional mean-square theorem already suffices for
boundedness. The present work uses that established conditional result
in the forward direction. It supplies an exact finite weighted
covariance formulation of the arithmetic target. No priority claim
is made for the mean-square characterization.

## 3. Exact Haar decomposition on an integer dyadic interval

Let \(E(x)=\psi(x)-x\), \(X=2^j\), and take an interval
\(I=[L,L+X]\) where \(L=0\) or \(L=X\). Let

\[
A_I=X^{-1}\int_I E(x)\,dx,\qquad
Q_I=X^{-2}\int_I E(x)^2\,dx.
\]

Partition \(I\) into its ordinary aligned dyadic blocks
\(B=[a,a+h]\), \(h=2,4,\ldots,X\). Define the triangular weight
\(w_B(t)=\min(t-a,a+h-t)\) on the block, and put
\(\nu(n)=\Lambda(n)-1\) for positive integers. The triangular
discrepancy is

\[
S_B=\sum_{a<n<a+h} w_B(n)\nu(n).
\]

On each block, integration by parts against \(w_B\) gives

\[
\frac{2}{h}S_B=\operatorname{mean}_{B_{\rm right}}E-
                    \operatorname{mean}_{B_{\rm left}}E.
\tag{1}
\]

Indeed \(dE=d\psi-dx\); \(w_B\) vanishes at the endpoints and its
derivative is \(+1\) on the left and \(-1\) on the right. For even
integer \(h\), both \(\int_B w_B(t)\,dt\) and the sum of \(w_B(n)\)
over interior integers equal \(h^2/4\). Thus centering by \(\nu(n)\)
is exact, including the block containing the origin.

The squared Haar coefficient for this block equals
\(S_B^2/h\). Orthogonal decomposition down to the unit cells leaves
a final within-cell residual: on \([n,n+1)\), \(E\) is affine
with slope -1, so its squared deviation from its cell mean integrates
to \(1/12\). Summing gives the exact finite identity

\[
\boxed{
Q_I=\frac{A_I^2}{X}
+\sum_{B\subset I}\frac{S_B^2}{h_B X^2}
+\frac1{12X}.}
\tag{2}
\]

The sum is over the specified blocks of integer length at least two.
In particular no limiting Haar basis or analytic approximation
is necessary for (2).

Write its weighted diagonal and off-diagonal terms as

\[
D_I=\sum_{B\subset I}\frac{1}{h_B X^2}
          \sum_{a<n<a+h_B}w_B(n)^2\nu(n)^2,
\]

\[
C_I=\sum_{B\subset I}\frac{2}{h_B X^2}
       \sum_{a<m<n<a+h_B}w_B(m)w_B(n)\nu(m)\nu(n).
\]

Then

\[
\boxed{Q_I=A_I^2/X+D_I+C_I+1/(12X).}
\tag{3}
\]

The off-diagonal quantity is a signed weighted pair sum, called
covariance here. It is not a probabilistic covariance estimated
from independently sampled primes. Diagonal and cross-term
normalizations are fixed by the Haar identity.

## 4. Removing the mean mode by anchoring the interval

Write \(J_j=Q_{[0,X]}\), \(A_j=A_{[0,X]}\),
\(V_j=J_j-A_j^2/X\), \(D_j=D_{[0,X]}\), \(C_j=C_{[0,X]}\).
The earlier shell energy satisfies

\[
B_j=4J_{j+1}-J_j.
\]

It follows by the dyadic recursion that \(B_j\) and \(J_j\) are
simultaneously subexponentially bounded in \(j\), in the sense
that for every \(\epsilon>0\) the sequence is
\(O_\epsilon(2^{2\epsilon j})\). The same equivalence holds for
uniform boundedness.

The root Haar coefficient on \([0,2^j]\) controls the change in
the anchored mean:

\[
\frac{(A_j-A_{j-1})^2}{2^j}\le V_j,\qquad j\ge1.
\]

This follows from (1): the left half mean is \(A_{j-1}\), while
\(A_j\) is the mean of the two half means. In particular,

\[
2^{-j/2}|A_j|\le 2^{-j/2}|A_0|+
\sum_{k=1}^j 2^{-(j-k)/2}\sqrt{V_k}.
\tag{4}
\]

Here \(A_0=-1/2\). The geometric kernel in (4) has bounded
\(\ell^1\) norm, so \(V_j=O(1)\) implies \(J_j=O(1)\).
If \(V_j=O_\epsilon(2^{2\epsilon j})\) for every epsilon, use
the same convolution estimate to obtain the corresponding bound
on \(J_j\). The reverse implications follow from \(V_j\le J_j\).
The anchored mean can therefore be removed from the criterion.

## 5. Unconditional diagonal asymptotic

The prime number theorem gives the classical estimate

\[
\sum_{n\le Y}\nu(n)^2\sim Y\log Y.
\tag{5}
\]

For completeness, the prime terms of \(\sum\Lambda(n)^2\) equal
\(\sum_{p\le Y}(\log p)^2\sim Y\log Y\) by partial summation
from \(\vartheta(Y)\sim Y\). Higher prime powers contribute
\(O(\sqrt Y\log^3 Y)=o(Y\log Y)\). Expanding
\((\Lambda(n)-1)^2\) changes the sum by \(O(Y)\), since
\(\psi(Y)=O(Y)\). This proves (5).

For any fixed \(k\ge0\), consider blocks of length \(h=X/2^k\)
in \([0,X]\), as \(j\to\infty\). After rescaling \(n/X\), (5)
says the measures with weights \(\nu(n)^2/(X\log X)\) converge
weakly to Lebesgue measure on \([0,1]\). Indeed their cumulative
masses converge at every fixed rescaled endpoint; bounded
continuous functions follow by step-function approximation.
The rescaled squared triangular weight at this fixed level
is a continuous piecewise quadratic function. Since

\[
\sum_{B:\,h_B=h}\int_B w_B(x)^2\,dx
=\frac{Xh^2}{12},
\]

the contribution \(D_{j,k}\) at that level satisfies

\[
\frac{D_{j,k}}{\log X}\longrightarrow\frac{2^{-k}}{12}.
\]

For every level, \(w_B^2\le h^2/4\) and
\(\sum_{n\le X}\nu(n)^2=O(X\log X)\), giving the summable
majorant \(D_{j,k}/\log X\le K\,2^{-k}\) for \(X\ge2\).
Treat absent levels as zero and apply dominated convergence
to the sum over \(k\). Thus

\[
\boxed{D_j\sim\frac16\log X.}
\tag{6}
\]

The same asymptotic holds for the diagonal on the shell \([X,2X]\),
using (5) on rescaled intervals in \([1,2]\). The asymptotic does not
assume RH. A simpler direct upper bound
\(D_I\le\tfrac12(1+\log(2X))^2\) follows from the pointwise
bound on \(\Lambda\), the triangular weight bound, and
\(\sum_{h=2,4,\ldots,X}h<2X\).

## 6. Exact remaining cancellation criterion

By (3),

\[
V_j=D_j+C_j+1/(12X).
\]

Combining GAP-DEC-15 with (4) and (6) proves the following written
equivalences:

\[
\begin{aligned}
\mathrm{RH}
&\iff (C_j)^+=O_\epsilon(2^{2\epsilon j})
                  \quad\text{for every }\epsilon>0\\
&\iff C_j\le0 \quad\text{for all sufficiently large }j\\
&\iff \frac{C_j}{\log(2^j)}\longrightarrow-\frac16.
\end{aligned}
\tag{7}
\]

Here \(C_j^+=\max(C_j,0)\); the second and third equivalences
use the established conditional uniform mean-square bound in
Section 2.

To prove sufficiency of the first condition, use the polynomial
diagonal bound and \(V_j\le D_j+C_j^++1/(12X)\), then (4) and
the earlier energy criterion. Eventual nonpositivity is a
special case. The stated limit also implies a subexponential
positive part. Conversely, RH implies bounded \(J_j\) by
the classical mean-square estimate, and therefore bounded
\(V_j\). Equation (3) gives \(C_j=-D_j+O(1)\);
(6) proves both eventual negativity and the stated limit.
All of these assertions are ordinary written mathematics.

This identifies one concrete target for an arithmetic proof:
control the positive part of a weighted signed pair sum on
anchored dyadic partitions. The diagonal growth is already known,
and the mean mode follows from the root coefficient. In particular,
proving eventual nonpositivity from independent arithmetic
arguments would prove RH. An absolute-value bound on every
individual off-diagonal product discards the needed cancellation.
No such global sign or positive-part estimate is proved here.

The conditional uniform energy bound also improves the prior
Cayley cutoff estimate. Given any constant \(M>0.8603\), the
published theorem under RH supplies \(B_j\le M\) eventually.
For cutoffs beyond that threshold, with the notation of
GAP-DEC-15,

\[
|u_n-u_n^{(J)}|
\le \frac{S\sqrt M}{4R^n}
       \frac{2^{-J\eta}}{1-2^{-\eta}}.
\]

This is conditional; the literature statement alone does not give
a specific effective cutoff for its limsup. It does not license a
finite computation to assume a uniform bound on unmeasured shells.

## 7. Actual finite covariance certificate

The new dyadic_covariance_audit.js uses the same directed 64-bit
fixed-point logarithm enclosures, 24 atanh terms and prime-power
sieve as the GAP-DEC-15 audit. It handles all 18 shells through
262144 and the 19 anchored prefixes from length 1 to 262144.
For each block it computes the triangular sum independently of
the cumulative discrepancy. The two directed logarithm surrogates
are checked against the difference of the half-integrals in (1).

A streamed direct cross-term calculation for the lower surrogate
verifies the expansion \(S_B^2=\sum u_m^2+2\sum_{m<n}u_mu_n\)
with \(u_m=w_B(m)\nu(m)\). For the true log values, the positive
weights yield directed intervals for \(S_B\); squared interval
arithmetic encloses each Haar term and each diagonal term. Their
difference encloses the signed covariance. The exact Parseval
identity is checked separately for both logarithm surrogates.
The true energy interval computed by direct unit integration
overlaps the independent reconstructed interval in every window.

All certificates are stored as integer numerator/denominator
intervals. Decimal display fields are directed endpoints
multiplied by \(10^8\). They are not the exact endpoints.

Selected anchored-prefix results, rounded for readability:

| X | Total energy J | Diagonal D | Covariance C | Haar energy D+C |
|---:|---:|---:|---:|---:|
| 1,024 | 0.022903 | 0.829614 | -0.811607 | 0.018007 |
| 8,192 | 0.020255 | 1.188094 | -1.168180 | 0.019914 |
| 65,536 | 0.027262 | 1.540119 | -1.512886 | 0.027234 |
| 262,144 | 0.018527 | 1.772223 | -1.753700 | 0.018522 |

For the final prefix the exact directed decimal enclosures are
\(D\in[1.77222264,1.77222265]\),
\(C\in[-1.75370015,-1.75370014]\), and
\(D+C\in[0.01852249,0.01852250]\).
The observed off-diagonal sum cancels over 98.95 percent of the
diagonal. The mean term is within [0.00000426,0.00000427].

Every anchored prefix of length at least 8 in the tested range
has strictly negative total covariance. At each of those prefixes
every tested level with block length at least four is strictly
negative. For the length-four prefix the total is positive, so
a universal nonpositivity conjecture starting at the origin is
already false. The length-two levels have no cross terms and
are enclosed around zero. For the final shell [131072,262144],
the diagonal is approximately 1.86167240 and the covariance
approximately -1.80684188, giving a separate 97-percent-scale
cancellation observation.

The executable receipt includes:
- 262,142 sieve parity controls;
- 1,024 log-additivity interval checks;
- 1,572,786 triangular-sum comparisons;
- 786,393 direct cross-term identities;
- 74 exact surrogate Parseval checks;
- 37 interval overlap checks.

Total: 2,622,456 checks, across 324 window/scale combinations.
The computation covers 23,000 primes and 23,149 prime powers.
The intervals depend only on the explicit sieve, logarithm
enclosures, and finite algebra. They neither assume RH nor
test any infinite tail. The exact sign observations hold for
the registered finite windows only.

Reproduce with Node:

    node grammy-and-primes/proof-mechanics/dyadic_covariance_audit.js

Compare output against dyadic_covariance_results.json.

## 8. Next gate

The arithmetic initiality, sharp polynomial criterion, and scalar
trace equivalence have passed end-to-end kernel verification.
The new anchored covariance reduction separates the elementary
diagonal and mean terms from the unresolved signed prime
correlations. A meaningful next phase would either formalize
(1)–(7) with explicit analytic dependencies or develop a genuinely
independent bound for the cross terms. Fitting the finite negative
values or substituting a conditional mean-square theorem into
the converse would not establish such a bound.

The original ontological transport still needs independently
justified explanatory reach, coverage of reality and acyclicity.
None of the prime covariance measurements supplies those premises.

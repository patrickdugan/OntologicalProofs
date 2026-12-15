# GAP-DEC-17: coarse-scale localization and a matched-fine obstruction

Date: 2026-12-15.

Status: PRIOR_INTEGRATED_KERNEL_PASS / FINITE_HAAR_LEAN_SOURCE /
COARSE_SCALE_CRITERION_WRITTEN / EXACT_ACTUAL_AND_SYNTHETIC_CONTROLS_PASS.

## 1. Baseline and verification scope

GAP-DEC-16 head d56ebc0badf3954d6f5197baf75228b0c55115e2
passed both workflows, including Grammy and Primes 49400302204
and GK-01 49400301801. The underlying mathematical baseline
394b5cc01fb3e18553543b9fb926a663d7e251eb and its 252-declaration
axiom receipt remain intact.

This phase adds a standalone finite-algebra Lean module,
DyadicHaar.lean, with the usual recursive CI coverage.
Its declarations target the exact finite variance decomposition,
root-mean step, triangular squared-weight budget, weighted
Cauchy-Schwarz bound, covariance identity and geometric scale
budget. No hypothesis about prime distribution is used in that
module. Kernel acceptance of the new module is pending.

The analytic conclusions below are written mathematics. They use
the previous dyadic energy and anchored mean criteria, the prime
number theorem (PNT), and, where explicitly indicated, the classical
conditional mean-square bound under RH. No independent infinite
coarse-scale estimate is claimed. No workflow, external dependency,
or previously accepted theorem source was modified in this phase.

All five AGENTS.md lookups at the root and relevant directories
returned 404. Repository commits were made through the GitHub
connector. Local Lean and Lake remain unavailable.

## 2. Fine-scale localization theorem

Use the notation of ANCHORED_DYADIC_COVARIANCE.md. For a dyadic
integer interval I of length X=2^j, write its normalized Haar energy
at block length h=2^l, 1<=l<=j, as

\[
\mathcal H_I(h)=\frac1{hX^2}\sum_{B:\,|B|=h}
 \left(\sum_{a_B<n<a_B+h}w_B(n)\nu(n)\right)^2,
\quad \nu(n)=\Lambda(n)-1,
\]

where \(w_B(n)=\min(n-a_B,a_B+h-n)\). Put

\[
M_2(I)=\sum_{n\in I\cap\mathbb Z,\ n>0}\nu(n)^2,
\]

using half-open endpoints. The omitted block endpoints have zero
triangular weight, so the half-open convention is sufficient.

For h=2m, the squared-weight sum on one block is exactly

\[
\begin{aligned}
\sum_{a_B<n<a_B+h}w_B(n)^2
&=2\sum_{k=0}^{m-1}k^2+m^2\\
&=\frac{h(h^2+2)}{12}.
\end{aligned}
\tag{1}
\]

Weighted Cauchy-Schwarz, summed over the disjoint block interiors,
therefore gives the unconditional finite estimate

\[
\boxed{\mathcal H_I(h)\le\frac{h^2+2}{12X^2}M_2(I).}
\tag{2}
\]

Let H=2^m<=X, with m>=0, and sum (2) over h<=H. Define

\[
F_I(H)=\sum_{2\le h\le H}\mathcal H_I(h),
\qquad
G_I(H)=\sum_{H<h\le X}\mathcal H_I(h),
\]

where both sums use dyadic h. The fine part obeys

\[
\boxed{
F_I(H)\le
 \frac{M_2(I)}{12X^2}
 \left[\frac{4(H^2-1)}3+2m\right]
 \le\frac{H^2M_2(I)}{6X^2}.}
\tag{3}
\]

The first bracket is exactly the sum of h^2+2 over the fine levels.
For the second inequality, use \(m\le4^m/3+2/3\), which follows
by induction (and also holds at m=0).

For anchored prefixes [0,X] and shells [X,2X], PNT and partial
summation give \(M_2(I)\sim X\log X\) as j tends to infinity, as
proved in GAP-DEC-16. Consequently, choosing the dyadic cutoff

\[
H_j=2^{\lfloor j/2\rfloor}
\]

gives the unconditional estimate \(F_I(H_j)=O(\log X)\).
Thus the fine half of the dyadic levels already has subexponential
energy in j. This result uses only the square mass of the centered
prime increments, not cancellation estimates for their cross terms.

For the anchored prefix let \(G_j=G_{[0,X]}(H_j)\). The prior
anchored mean recurrence and exact Haar identity give

\[
\boxed{
\mathrm{RH}\quad\Longleftrightarrow\quad
 G_j=O_\varepsilon(2^{2\varepsilon j})
 \text{ for every }\varepsilon>0.}
\tag{4}
\]

Indeed, under RH the classical conditional mean-square bound makes
the whole anchored energy bounded, hence also \(G_j\). Conversely,
(3) makes the fine term subexponential. The unit-cell residual is
\(1/(12X)\), and the anchored mean is controlled by the geometric
root-mean recurrence. The full energy thus satisfies the dyadic RH
criterion of GAP-DEC-15.

More generally, for any \(\theta\) with \(0<\theta<1\), take
\(H=2^{\lfloor\theta j\rfloor}\). Then (3) gives
\(F_{[0,X]}(H)=O(X^{2\theta-1}\log X)\). If a zero has real part
\(\beta>1/2\), the previous energy growth obstruction, the anchored
mean recurrence, and (3) show that for every \(\theta<\beta\),

\[
\boxed{
\limsup_{j\to\infty}
G_{[0,2^j]}(2^{\lfloor\theta j\rfloor})^{1/j}
\ge2^{2\beta-1}.}
\tag{5}
\]

To justify this last step, suppose the left side is smaller than
\(2^{2\beta-1}\). Choose a positive epsilon with
\(\max(0,\theta-1/2)<\varepsilon<\beta-1/2\) and with the supposed
coarse growth rate below \(2^{2\varepsilon}\). Both fine and coarse
energies are then \(O(2^{2\varepsilon j})\). The geometric convolution
for the normalized anchored mean gives the same growth bound on
the full prefix energy, hence on the shell energy. The analytic
argument in GAP-DEC-15 excludes the given zero, a contradiction.

## 3. A coarse-only eventual-sign criterion

Write \(D_j^{\rm fine}\) and \(D_j^{\rm coarse}\) for the corresponding
pieces of the diagonal in GAP-DEC-16. On a single level,

\[
D_j(h)\le\frac{h}{4X^2}M_2([0,X]),
\]

because \(w_B^2\le h^2/4\). Summing over dyadic h<=H gives

\[
D_j^{\rm fine}\le\frac{H}{2X^2}M_2([0,X]).
\]

For the square-root cutoff, this is \(O(X^{-1/2}\log X)=o(1)\).
Thus the unconditional diagonal asymptotic survives removal of all
fine scales:

\[
D_j^{\rm coarse}\sim\frac16\log X.
\tag{6}
\]

Define the coarse signed covariance by the exact ordered off-diagonal
pair sum of those levels, \(C_j^{\rm coarse}=G_j-D_j^{\rm coarse}\).
The same proof as for the full covariance now yields

\[
\begin{aligned}
\mathrm{RH}
&\iff (C_j^{\rm coarse})^+
    =O_\varepsilon(2^{2\varepsilon j})
       \text{ for every }\varepsilon>0\\
&\iff C_j^{\rm coarse}\le0
       \text{ for all sufficiently large }j\\
&\iff \frac{C_j^{\rm coarse}}{\log X}\longrightarrow-\frac16.
\end{aligned}
\tag{7}
\]

The forward direction uses the established conditional uniform
mean-square bound; the backward direction uses the unconditional
localization and (4). This isolates the remaining cancellation
obligation to blocks of length greater than the square-root cutoff.

Equations (4), (5), and (7) are written deductions from the existing
analytic criteria. The new finite Lean module implements their
algebraic ingredients without formalizing the PNT or the infinite
analytic implication in this phase.

## 4. Negative result: matched fine-scale data does not control the tail

A finite collection of local covariance tests can be misleading
even when a nonnegative counting measure has PNT-type global density,
logarithmic-size jumps, and the correct order of the diagonal square
mass. The following construction makes that obstruction exact.

For j>=4, let X=2^j, H=2^floor(j/2), and
P=2^floor(log2 j). Then P divides H and 4H divides X.
On the synthetic shell (X,2X], the counting measure has jumps
only at packet endpoints of length P. In a run of sign b=+1 or -1,
each jump has weight P(1+b/j), and the other P-1 increments are zero.
All jumps are nonnegative and O(log X).

The sign pattern consists of repeating four equal runs with signs
(+,-,-,+). Compare:

* short runs of length H;
* long runs of length X/4.

Both constructions consist of the same multiset of aligned H-blocks:
half use the positive packet weights and half use the negative ones.
Their aligned triangular block data, including the exact multiset of
weighted sums and the diagonal and signed covariance aggregates, are
therefore identical at every dyadic level h<=H. The counting increment
over the entire shell equals X in both cases.

Concatenate these shell constructions, taking unit increments before
the first shell. Since each shell resets the discrepancy to zero,
the accumulated counting function \(N(x)\) satisfies

\[
N(x)=x+o(x)
\]

in both infinite synthetic models. In a shell the absolute discrepancy
is at most run/j + P, so the PNT-type ratio tends to zero even in
the long-run model. The total centered increment square mass is
the same in both models and equals

\[
M_2=X(P-1+P/j^2)=\Theta(X\log X).
\tag{8}
\]

The shell mean discrepancy is \(-P/2\) for either choice.

An exact energy calculation is available. Write L for the run length.
At packet boundaries the drift changes by \(+P/j\) or \(-P/j\).
Over one four-run cycle the drift has zero discrete mean and mean
square \(L^2/(3j^2)+P^2/(6j^2)\). Between successive packet boundaries
the discrepancy decreases with slope -1, with no interior jump.
Integrating its square over the packet therefore adds \(P^2/3\)
to the shell mean square; the cross term vanishes because the drift
mean is zero. Dividing by X gives

\[
\boxed{
B_j^{\rm model}(L)=\frac1X
 \left(\frac{L^2}{3j^2}+\frac{P^2}{6j^2}+\frac{P^2}3\right).}
\tag{9}
\]

The short-run energy tends to zero, since H^2<=X.
The long-run energy is asymptotic to \(X/(48j^2)\), with
\(\lim_{j\to\infty}(B_j^{\rm long})^{1/j}=2\).

Thus PNT-type density, nonnegative logarithmic-size jumps, centered
square mass of order \(X\log X\), exact endpoint balance, the same
mean discrepancy and even complete aligned fine-block multisets
cannot alone establish the needed subexponential energy bound.
The missing coarse ordering information is essential.

These are explicitly synthetic real-weight counting measures.
They are not von Mangoldt functions, do not satisfy all prime-specific
arithmetic identities, and do not disprove any assertion about the
actual primes. They are an obstruction to a restricted strategy
based only on the listed properties.

## 5. Exact executed audit

scale_localization_audit.js uses the same exact prime-power sieve
and directed logarithm intervals at scale 2^64 as GAP-DEC-15.
For 18 shells and 19 anchored prefixes it independently calculates
the triangular weights, the half-integral differences, the per-block
Cauchy-Schwarz budgets and the aggregate fine-scale bound. All
enclosures use integer numerator and denominator endpoints.

Selected actual anchored-prefix measurements, with decimals
rounded to about six places:

| X | H | Fine Haar energy | Coarse Haar energy | Fine upper budget |
|---:|---:|---:|---:|---:|
| 1,024 | 32 | 0.008968 | 0.009038 | 0.539443 |
| 8,192 | 64 | 0.004643 | 0.015271 | 0.386542 |
| 65,536 | 256 | 0.002537 | 0.024697 | 1.006727 |
| 262,144 | 512 | 0.001486 | 0.017037 | 1.162266 |

At the largest actual prefix, approximately 92 percent of the Haar
energy lies in the coarse levels. The deterministic fine bound is
deliberately loose numerically; its purpose is to remove that part
from the infinite growth problem.

The same audit constructs both synthetic models for j=4 through 18,
checks their independent packet energy formula, positivity and size
of the jumps, mean and endpoint balance, square mass, and equality
of their fine-level aggregate diagonal and covariance data.

| Synthetic X | P | H | Short-run energy | Long-run energy |
|---:|---:|---:|---:|---:|
| 256 | 8 | 16 | 0.089193 | 0.167318 |
| 4,096 | 8 | 64 | 0.007541 | 0.597819 |
| 65,536 | 16 | 256 | 0.002607 | 5.334638 |
| 262,144 | 16 | 512 | 0.001355 | 16.856293 |

The exact final synthetic energy ratio exceeds 12,000 despite
identical registered fine-scale data. The infinite separation is
established by (9), not extrapolated from these finite values.

Executed check counts:

| Check | Count |
|---|---:|
| Sieve parity | 262,142 |
| Log interval consistency | 1,024 |
| Exact triangular squared-weight mass | 786,393 |
| Half-integral comparisons | 1,572,786 |
| Weighted Cauchy-Schwarz surrogate checks | 1,572,786 |
| Directed scale bounds | 324 |
| Fine localization controls | 74 |
| Synthetic packet controls | 1,048,694 |
| Matched fine-scale comparisons | 79 |
| Total | 5,244,302 |

The count is of executed arithmetic assertions, not independent
theorems or statistically independent trials. Some integer
conditions, such as ordering of interval endpoints, are checked
without incrementing a separate counter. Exact receipts are in
scale_localization_results.json. Reproduce with:

    node grammy-and-primes/proof-mechanics/scale_localization_audit.js

## 6. Decision and next gate

The localization removes the fine half of the dyadic scales from
the analytic obstruction by an unconditional estimate. It also
rules out a strategy that tries to establish the coarse bound from
matched fine-scale statistics and ordinary PNT-type data alone.
A useful further attack must exploit an additional global identity
specific to the von Mangoldt function, or obtain new analytic
control of long weighted prime sums. None is supplied here.

Prior RH equivalences and the conditional arithmetic grounding
theorem remain unchanged. This phase does not add an ontological
coverage or agency premise. The immediate formal verification gate
is the standalone DyadicHaar module, followed by any correction
of its reported elaboration errors.

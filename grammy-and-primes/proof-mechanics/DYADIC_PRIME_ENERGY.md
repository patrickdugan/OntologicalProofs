# GAP-DEC-15: dyadic prime-discrepancy energy and the Cayley criterion

Date: 2026-12-15.

Status: POLYNOMIAL_NORM_LOCAL_KERNEL_PASS / CAYLEY_ELABORATION_REPAIR /
DYADIC_ENERGY_EQUIVALENCE_WRITTEN / FINITE_ACTUAL_PRIME_INTERVALS_PASS.

## 1. Verification boundary

The last fully accepted integrated mathematical baseline remains
ce5c02969a1fdd18e725c2b402c0e5f12eca41c9. Its manuscript head
a1befa567a52c1eda0057dbc2e6bb3dcd5b7fb44 passed both workflows.

GAP-DEC-14 run 49395841543 failed in the new Chebyshev module, after
successfully compiling InitialState.lean. Job 152032237291 printed
only the ordinary classical Lean axioms for the polynomial density,
extension and uniqueness, sharp polynomial bound, and finite witness
declarations. These include rh_iff_polynomial_bound,
rh_iff_sharp_polynomial_bound, unique_concrete_state_of_rh and
polynomial_witness_of_not_rh. Their local composition with the explicit
Hadamard premise is kernel accepted; the pinned specialization was
skipped because the overall build failed.

The same log accepted the finite shifted Chebyshev identity,
two-root rational kernel, Cayley involution and disk geometry,
rh_of_disk_extension, rh_of_diskSeries_radius, all-order spectral
trace identity, and the sharp trace bound under RH. The remaining
errors concerned the disk coefficient bound and the final convergent
series composition. Specifically: recursive simplification of the
multilinear coefficient, an ambiguous resolvent identifier, the name
of the summable-series addition theorem, transport of an eventual
HasSum proposition through a continuous map, and distributive
normalization of the weighted rational kernel.

Commit 573265419edde24665371cf2b6aa7b57f44fd09a repairs those five
reported diagnostics. The new proof source is subject to the next
full kernel replay. No new admitted declaration was added. The
workflow, the existing upstream replay script and the dependency pins
were left unchanged. Local Lean and Lake remain unavailable. All
five checked AGENTS.md paths returned 404.

## 2. Replacing a pointwise prime-error bound with an energy condition

Let \(\Lambda\) be the von Mangoldt function,
\(\psi(x)=\sum_{n\le x}\Lambda(n)\), and \(E(x)=\psi(x)-x\).
Define the nonnegative dyadic discrepancy energies

\[
B_j=2^{-2j}\int_{2^j}^{2^{j+1}} |E(x)|^2\,dx,\qquad j\ge0.
\tag{1}
\]

The exact prime-density cancellation from GAP-DEC-14 gives, initially
on \(\Re s>1\),

\[
\frac{\xi'(s)}{\xi(s)}
=H(s)-sI(s),\qquad
H(s)=\frac1s-1-\frac{\log\pi}{2}+\frac12\digamma(s/2),\quad
I(s)=\int_1^\infty E(x)x^{-s-1}\,dx.
\tag{2}
\]

Here \(H\) is holomorphic on \(\Re s>1/2\).

**Theorem (written).** The following conditions are equivalent:

1. RH.
2. For every \(\varepsilon>0\), there is a finite \(C_\varepsilon>0\)
   such that \(B_j\le C_\varepsilon 2^{2\varepsilon j}\) for all \(j\ge0\).
3. \(\limsup_{j\to\infty} B_j^{1/j}\le1\), with the limit over \(j\ge1\).
4. For every \(\eta>0\),
   \[
   \int_1^\infty |E(x)|^2 x^{-2-2\eta}\,dx<\infty.
   \]

*Proof.* Under RH, the pinned Schoenfeld inequality gives, for \(j\ge7\),

\[
B_j
\le \frac{2^{-2j}}{64\pi^2}
\int_{2^j}^{2^{j+1}}x\log^4 x\,dx
\le\frac{3}{128\pi^2}\bigl((j+1)\log2\bigr)^4.
\tag{3}
\]

Finitely many smaller shells are harmless. This proves 2, and the
equivalence of 2 and 3 follows from the definition of limsup.

For each \(\eta>0\) the integral in 4 over the \(j\)-th shell is
between \(2^{-2-2\eta}2^{-2\eta j}B_j\) and
\(2^{-2\eta j}B_j\). Condition 2 implies convergence by taking
\(0<\varepsilon<\eta\). Conversely, convergence for every \(\eta\)
bounds each nonnegative shell term by the total, proving 2.

To see that 2 implies RH, put \(\sigma=\Re s>1/2\).
By Cauchy-Schwarz on one shell,

\[
\begin{aligned}
\left|\int_{2^j}^{2^{j+1}} E(x)x^{-s-1}\,dx\right|
&\le \left(\int_{2^j}^{2^{j+1}}|E(x)|^2\,dx\right)^{1/2}
\left(\int_{2^j}^{2^{j+1}} x^{-2\sigma-2}\,dx\right)^{1/2}\\
&\le \sqrt{B_j}\,2^{-j(\sigma-1/2)} .
\end{aligned}
\tag{4}
\]

Each finite-shell integral is entire in \(s\), by differentiation
under a finite-interval integral. On any compact subset of the
right half-plane, choose a positive \(\varepsilon\) smaller than
the minimum value of \(\Re s-1/2\). Condition 2 and (4) give normal
convergence. Thus \(I\) is holomorphic there. Equation (2) produces
the holomorphic logarithmic-derivative extension from the
prime-defined half-plane. The identity theorem yields
\(\xi'=\xi(H-sI)\) on \(\Re s>1/2\). At any zero of positive order,
the two sides would have different orders of vanishing, by the
previously kernel-checked analytic-order obstruction. Reflection
then proves RH. \(\square\)

This criterion relaxes the pointwise Schoenfeld inequality to an
averaged discrepancy estimate. The analytic proof is classical.
No claim of priority is made, and this phase does not derive
condition 2 from independent arithmetic estimates. The theorem
shows precisely why such an independent estimate would resolve RH.
The new energy equivalence is a written result, not a new Lean
certificate.

### 2.1. Quantitative obstruction from an off-line zero

A zero \(\rho\) of \(\xi\) with \(\beta=\Re\rho>1/2\) forces

\[
\boxed{\limsup_{j\to\infty} B_j^{1/j}\ge 2^{2\beta-1}.}
\tag{5}
\]

Indeed, if the limsup were strictly less than \(2^{2\beta-1}\), one
could choose \(0<\varepsilon<\beta-1/2\) with the limsup less than
\(2^{2\varepsilon}\). The same argument gives a holomorphic
logarithmic derivative on \(\Re s>1/2+\varepsilon\), excluding
that zero. The bound also holds if the limsup is infinite.

The elementary bound \(\psi(x)\le x\log x\) gives
\(B_j=O(2^j(j+1)^2)\), hence an unconditional upper bound of 2
for the limsup. The target value 1 would require control beyond
the trivial growth exponent.

## 3. Energy-controlled prime cutoff for the Cayley coefficients

Write

\[
s(r)=\frac12+\frac{1-r}{1+r},\qquad
U(r)=\frac{a_0}{2}+\frac14\,\frac{\xi'(s(r))}{\xi(s(r))}.
\]

For \(N=2^J\), define the compensated approximation of \(U\) by
truncating only \(I(s)\) in (2) at \(N\), preserving the other
terms including the constant \(a_0/2\). Let \(u_n^{(J)}\) be its
Taylor coefficient at zero. This choice isolates truncation of
the integral; numerical error in \(a_0\) and other terms is a
separate problem.

Fix \(0<R<1\), \(\eta=(1-R)/(1+R)\),
and \(S=1/2+1/\eta\). On the circle \(|r|=R\),
\(\Re s(r)-1/2\ge\eta\) and \(|s(r)|\le S\).
If the weighted tail of the \(B_j\) is summable at this \(\eta\),
the same continuation argument gives the coefficient estimate

\[
\boxed{|u_n-u_n^{(J)}|
 \le \frac{S}{4R^n}\sum_{j\ge J}\sqrt{B_j}\,2^{-\eta j}.}
\tag{6}
\]

The hypothesis guarantees a uniform absolutely convergent shell
tail on the circle and analyticity inside it. Apply Cauchy's
coefficient formula; the factor \(S/4\) comes from \(s(r)/4\)
in the exact identity. In particular, an independently proved
\(B_j\le C_\varepsilon 2^{2\varepsilon j}\) on \(j\ge J\),
where \(0\le\varepsilon<\eta\), implies

\[
|u_n-u_n^{(J)}|
\le\frac{S\sqrt{C_\varepsilon}}{4R^n}
\frac{2^{-J(\eta-\varepsilon)}}{1-2^{-(\eta-\varepsilon)}}.
\tag{7}
\]

If such bounds are available for every positive epsilon, the
energy criterion already proves RH. Bounds for a fixed epsilon
give a weaker zero-free region and a restricted radius. Finite
energy measurements cannot substitute for the infinite tail
hypothesis. They can give interval-certified contributions for
a finite band in (6), with a separate residual bound beyond it.

## 4. Actual finite-shell energy certification

The dependency-free JS audit computes rigorous rational enclosures
of (1) for all 18 shells through \(2^{18}=262144\).
Unlike the previous synthetic zero controls, these are actual
finite prime-power computations.

We use directed integer arithmetic at scale \(S_0=2^{64}\).
For \(0\le z=u/v\le1/3\), the logarithm identity is

\[
\log\frac{1+z}{1-z}=2\sum_{k=0}^\infty\frac{z^{2k+1}}{2k+1}.
\]

Take the first 24 terms, rounding each scaled rational term down
and up. The nonnegative omitted tail is bounded by

\[
\frac{2 z^{49}}{49(1-z^2)}.
\]

Round this bound upward and add it to the upper endpoint.
For an integer \(m\ge1\), write \(m=2^k y\), \(1\le y<2\).
Apply the series with \(z=(y-1)/(y+1)\), and obtain the
\(\log2\) enclosure by \(z=1/3\). Addition gives a directed
integer interval for \(\log m\). This procedure uses only
nonnegative rational terms, integer division and exact powers;
no floating logarithm enters any interval endpoint.

The sieve constructs smallest prime factors and enumerates
prime powers. Each integer is separately checked against the
factorization obtained from its smallest prime factor. At each
integer \(n\), update the interval for \(\psi(n)\) by the
enclosed logarithm of its base prime if it is a prime power.

On \([n,n+1)\), the prime sum is constant. For \(d=\psi(n)-n\),
the exact integrated square is

\[
\int_n^{n+1}|\psi(x)-x|^2\,dx
=d^2-d+\tfrac13=(d-\tfrac12)^2+\tfrac1{12}.
\tag{8}
\]

This quadratic has its unique minimum at \(d=1/2\).
If the interval for \(d\) straddles \(1/2\), the minimum is
\(1/12\); otherwise the minimum is the smaller endpoint value.
The maximum is the larger endpoint value. Multiplying by
\(3S_0^2\) turns all of these bounds into integers, since
\(S_0\) is even. Sum the exact endpoints in each dyadic shell
and divide by \(3S_0^2 2^{2j}\). The JSON preserves numerator and
denominator integers for independent interval inspection.

Selected resulting bounds (decimal endpoints rounded outward):

| Shell | Lower bound on B_j | Upper bound on B_j |
|---|---:|---:|
| [128,256] | 0.11100837 | 0.11100838 |
| [1,024,2,048] | 0.08079293 | 0.08079294 |
| [8,192,16,384] | 0.08023685 | 0.08023686 |
| [32,768,65,536] | 0.08367701 | 0.08367702 |
| [65,536,131,072] | 0.04827660 | 0.04827661 |
| [131,072,262,144] | 0.05522378 | 0.05522379 |

The exact width of the last interval is about \(4.07\cdot10^{-16}\).
The maximum width of any \(\psi(n)\) enclosure is exactly
\(9710025/2^{64}\), about \(5.27\cdot10^{-13}\).
All 11 shells for \(j\ge7\) satisfy a loose rational ceiling
on (3) obtained by replacing \(\pi\) by its lower bound 3 and
\(\log 2\) by its upper bound \(7/10\). The latter is checked
using the same directed series. This is a finite comparison
against the conditional ceiling, with no assumption of RH
needed to calculate or enclose the actual shell energies.

The audit runs 262,142 sieve parity controls, 1,024 log-additivity
interval checks, 524,286 quadratic interval controls, and two
partition/constant checks, totaling 787,454. It covers 23,000
primes and 23,149 prime powers below 262,144, integrating
262,143 unit intervals. The exact endpoints are an arithmetic
certificate based on the proved logarithm and quadratic formulas;
they have not been independently kernel-verified in Lean.

Reproduce with:

    node grammy-and-primes/proof-mechanics/dyadic_prime_energy_audit.js

Compare the JSON output with dyadic_prime_energy_results.json.
The decimal estimates and approximateEnergy fields are for
display only. All certification decisions and endpoint arithmetic
are integer-exact. The finite data are compatible with bounded
energy, but do not establish any infinite growth exponent.

## 5. Next gate

The most immediate formal task remains a clean build and actual
upstream replay of the repaired Chebyshev composition. The analytic
research target is a uniform estimate of the dyadic discrepancy
energies, or an independently justified signed smoothing estimate
that extends (2) into the critical half-plane. At present no such
global estimate has been derived here. The verified arithmetic
initiality theorem and its conditional ontological transport retain
their previous status.

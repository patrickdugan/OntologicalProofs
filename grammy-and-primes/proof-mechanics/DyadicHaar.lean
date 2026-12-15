import Mathlib

/-!
# GAP-DEC-17: finite Haar energy identities and scale localization

This module isolates the deterministic finite algebra of the prime-discrepancy
problem. No prime distribution estimate, RH, or analytic continuation statement
is assumed. The analytic application is described separately.
-/

noncomputable section
namespace GrammyAndPrimes.DyadicHaar
open Finset
open scoped BigOperators

/-- Mean on the block beginning at a, with 2^k leaves. -/
def blockMean (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, a => f a
  | k+1, a => (blockMean f k a + blockMean f k (a+2^k))/2

/-- Variance computed by the binary averaging tree. -/
def haarVariance (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, a =>
    (haarVariance f k a + haarVariance f k (a+2^k))/2 +
    (blockMean f k (a+2^k) - blockMean f k a)^2/4

theorem haarVariance_nonneg (f : ℕ → ℝ) (k a : ℕ) :
    0 ≤ haarVariance f k a := by
  induction k generalizing a with
  | zero => simp [haarVariance]
  | succ k ih =>
    rw [haarVariance]
    exact add_nonneg
      (div_nonneg (add_nonneg (ih a) (ih (a+2^k))) (by norm_num))
      (div_nonneg (sq_nonneg _) (by norm_num))

/-- Exact finite orthogonal decomposition of the second moment. -/
theorem mean_square_eq (f : ℕ → ℝ) (k a : ℕ) :
    blockMean (fun n => (f n)^2) k a =
      (blockMean f k a)^2 + haarVariance f k a := by
  induction k generalizing a with
  | zero => simp [blockMean, haarVariance]
  | succ k ih =>
    rw [blockMean, ih a, ih (a+2^k), blockMean, haarVariance]
    ring

/-- The root coefficient controls the change from the anchored left half
to the parent mean. -/
theorem root_mean_step (f : ℕ → ℝ) (k a : ℕ) :
    (blockMean f (k+1) a - blockMean f k a)^2 ≤
      haarVariance f (k+1) a := by
  rw [blockMean, haarVariance]
  have h := div_nonneg
    (add_nonneg (haarVariance_nonneg f k a)
      (haarVariance_nonneg f k (a+2^k))) (by norm_num : (0:ℝ) ≤ 2)
  linarith [show
    ((blockMean f k a + blockMean f k (a+2^k))/2 - blockMean f k a)^2 =
    (blockMean f k (a+2^k)-blockMean f k a)^2/4 by ring]

/-- The sum of squares of the interior integer triangular weights at
length h=2m: two copies of 0,...,m-1 and one copy of m. -/
def triangleSquareBudget (m : ℕ) : ℝ :=
  2 * (∑ i ∈ range m, (i:ℝ)^2) + (m:ℝ)^2

theorem triangleSquareBudget_formula (m : ℕ) :
    triangleSquareBudget m = (2*(m:ℝ)^3+(m:ℝ))/3 := by
  induction m with
  | zero => norm_num [triangleSquareBudget]
  | succ m ih =>
    unfold triangleSquareBudget at ih ⊢
    rw [sum_range_succ, Nat.cast_succ]
    linarith [show
      (2*((m:ℝ)+1)^3+((m:ℝ)+1))/3 =
      (2*(m:ℝ)^3+(m:ℝ))/3 + 2*(m:ℝ)^2 +
        ((m:ℝ)+1)^2-(m:ℝ)^2 by ring]

theorem triangleSquareBudget_length (m : ℕ) :
    triangleSquareBudget m =
      (2*(m:ℝ))*((2*(m:ℝ))^2+2)/12 := by
  rw [triangleSquareBudget_formula]
  ring

/-- Finite weighted Cauchy-Schwarz, with the weight budget exposed. -/
theorem weighted_square_bound {ι : Type*} (s : Finset ι)
    (w v : ι → ℝ) (W : ℝ) (hw : (∑ i ∈ s, (w i)^2) ≤ W) :
    (∑ i ∈ s, w i*v i)^2 ≤ W*(∑ i ∈ s, (v i)^2) :=
  (sum_mul_sq_le_sq_mul_sq s w v).trans
    (mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => sq_nonneg _))

/-- A collection of disjoint blocks may share one weight budget.
The actual partition and total square mass enter explicitly. -/
theorem scale_square_bound {ι κ : Type*} (blocks : Finset ι)
    (cells : ι → Finset κ) (w v : ι → κ → ℝ)
    (W M : ℝ) (hW : 0 ≤ W)
    (hw : ∀ b ∈ blocks, (∑ i ∈ cells b, (w b i)^2) ≤ W)
    (hm : (∑ b ∈ blocks, ∑ i ∈ cells b, (v b i)^2) ≤ M) :
    (∑ b ∈ blocks, (∑ i ∈ cells b, w b i*v b i)^2) ≤ W*M := by
  calc
    _ ≤ ∑ b ∈ blocks, W*(∑ i ∈ cells b, (v b i)^2) :=
      sum_le_sum fun b hb => weighted_square_bound (cells b) (w b) (v b) W (hw b hb)
    _ = W*(∑ b ∈ blocks, ∑ i ∈ cells b, (v b i)^2) := by
      rw [mul_sum]
    _ ≤ W*M := mul_le_mul_of_nonneg_left hm hW

/-- Ordered cross terms count each unordered off-diagonal pair twice. -/
def diagonal {ι : Type*} (s : Finset ι) (v : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (v i)^2

def covariance {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else v i*v j

theorem covariance_identity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    diagonal s v + covariance s v = (∑ i ∈ s, v i)^2 := by
  unfold diagonal covariance
  rw [← sum_add_distrib, pow_two, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  have hd : (∑ j ∈ s, if i = j then (v i)^2 else 0) = (v i)^2 := by
    simp [hi]
  rw [← hd, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases he : i = j
  · subst j
    simp [pow_two]
  · simp [he]

theorem covariance_lower_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) :
    -diagonal s v ≤ covariance s v := by
  linarith [covariance_identity s v, sq_nonneg (∑ i ∈ s, v i)]

/-- Sum of the geometric fine-scale square budgets, including h=1. -/
theorem geometric_square_budget (m : ℕ) :
    (∑ k ∈ range (m+1), (4:ℝ)^k) = (4^(m+1)-1)/3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    change (∑ k ∈ range (m+1+1), (4:ℝ)^k) = (4^(m+1+1)-1)/3
    rw [sum_range_succ, ih, pow_succ (4:ℝ) (m+1)]
    ring

/-- A finite scale family whose individual energies are bounded by
a common mass times 4^k has a geometric total budget. -/
theorem fine_scale_budget (F : ℕ → ℝ) (M : ℝ) (m : ℕ)
    (hM : 0 ≤ M) (hF : ∀ k ≤ m, F k ≤ M*(4:ℝ)^k) :
    (∑ k ∈ range (m+1), F k) ≤ M*((4:ℝ)^(m+1)-1)/3 := by
  calc
    _ ≤ ∑ k ∈ range (m+1), M*(4:ℝ)^k :=
      sum_le_sum fun k hk => hF k (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by rw [← mul_sum, geometric_square_budget]; ring

/-- An abstract recurrence for the normalized anchored mean. -/
theorem geometric_mean_bound (a v : ℕ → ℝ) (r K A : ℝ)
    (hr : 0 ≤ r) (hA : a 0 ≤ A)
    (hv : ∀ n, v n ≤ K)
    (hstep : ∀ n, a (n+1) ≤ r*a n+v (n+1))
    (hbudget : r*A+K ≤ A) : ∀ n, a n ≤ A := by
  intro n
  induction n with
  | zero => exact hA
  | succ n ih =>
    calc
      _ ≤ r*a n+v (n+1) := hstep n
      _ ≤ r*A+K := add_le_add (mul_le_mul_of_nonneg_left ih hr) (hv _)
      _ ≤ A := hbudget

#print axioms haarVariance_nonneg
#print axioms mean_square_eq
#print axioms root_mean_step
#print axioms triangleSquareBudget_formula
#print axioms triangleSquareBudget_length
#print axioms weighted_square_bound
#print axioms scale_square_bound
#print axioms covariance_identity
#print axioms covariance_lower_bound
#print axioms geometric_square_budget
#print axioms fine_scale_budget
#print axioms geometric_mean_bound

end GrammyAndPrimes.DyadicHaar

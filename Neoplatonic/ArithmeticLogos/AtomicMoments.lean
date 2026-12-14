import Mathlib

/-!
# Summable positive atomic moment states

This module isolates the infinite-sum step of the xi Hadamard argument.
It accepts actual summable positive weights and interval-valued nodes,
constructs the polynomial functional and proves the two localizers at
every degree. The arithmetic identification with xi is a separate input.
-/

noncomputable section
namespace GrammyAndPrimes.AtomicMoments
open Polynomial
open scoped Polynomial BigOperators

abbrev Poly := Polynomial ℝ

structure AtomicState (ι : Type*) where
  weight : ι → ℝ
  node : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  node_nonneg : ∀ i, 0 ≤ node i
  node_le_one : ∀ i, node i ≤ 1
  summable : Summable weight
  positive : ∃ i, 0 < weight i

variable {ι : Type*} (D : AtomicState ι)

def mass : ℝ := ∑' i, D.weight i

theorem mass_pos : 0 < mass D := by
  obtain ⟨i, hi⟩ := D.positive
  exact D.summable.tsum_pos D.weight_nonneg i hi

def raw (n : ℕ) : ℝ := ∑' i, D.weight i * D.node i ^ n

theorem raw_summable (n : ℕ) :
    Summable (fun i => D.weight i * D.node i ^ n) := by
  apply Summable.of_nonneg_of_le
    (fun i => mul_nonneg (D.weight_nonneg i) (pow_nonneg (D.node_nonneg i) n))
    _ D.summable
  intro i
  exact mul_le_of_le_one_right (D.weight_nonneg i)
    (pow_le_one₀ (D.node_nonneg i) (D.node_le_one i))

theorem raw_nonneg (n : ℕ) : 0 ≤ raw D n :=
  tsum_nonneg (fun i => mul_nonneg (D.weight_nonneg i)
    (pow_nonneg (D.node_nonneg i) n))

theorem raw_zero : raw D 0 = mass D := by
  simp [raw, mass]

theorem raw_mono_step (n : ℕ) : raw D (n + 1) ≤ raw D n := by
  apply (raw_summable D (n+1)).tsum_le_tsum _ (raw_summable D n)
  intro i
  rw [pow_succ, ← mul_assoc]
  exact mul_le_of_le_one_right
    (mul_nonneg (D.weight_nonneg i) (pow_nonneg (D.node_nonneg i) n))
    (D.node_le_one i)

theorem raw_le_mass (n : ℕ) : raw D n ≤ mass D := by
  apply (raw_summable D n).tsum_le_tsum _ D.summable
  intro i
  exact mul_le_of_le_one_right (D.weight_nonneg i)
    (pow_le_one₀ (D.node_nonneg i) (D.node_le_one i))

/-- Every polynomial is absolutely integrable against these weights.
This uses compactness of the fixed interval, so no finite support is
required and the polynomial degree is unrestricted. -/
theorem eval_summable (p : Poly) :
    Summable (fun i => D.weight i * p.eval (D.node i)) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      p.continuous.continuousOn
  refine Summable.of_norm_bounded (D.summable.mul_right C) (fun i => ?_)
  rw [norm_mul, Real.norm_eq_abs (D.weight i), abs_of_nonneg (D.weight_nonneg i)]
  exact mul_le_mul_of_nonneg_left (hC _ ⟨D.node_nonneg i, D.node_le_one i⟩)
    (D.weight_nonneg i)

/-- Unnormalized real linear functional from an actual summable state. -/
def functional : Poly →ₗ[ℝ] ℝ where
  toFun p := ∑' i, D.weight i * p.eval (D.node i)
  map_add' p q := by
    simp only [Polynomial.eval_add, mul_add]
    exact (eval_summable D p).tsum_add (eval_summable D q)
  map_smul' c p := by
    change (∑' i, D.weight i * (c • p).eval (D.node i)) =
      c * (∑' i, D.weight i * p.eval (D.node i))
    have he : (fun i => D.weight i * (c • p).eval (D.node i)) =
        (fun i => c * (D.weight i * p.eval (D.node i))) := by
      funext i
      simp [Polynomial.eval_smul, smul_eq_mul]
      <;> ring
    rw [he, tsum_mul_left]

theorem functional_power (n : ℕ) : functional D (X ^ n) = raw D n := by
  change (∑' i, D.weight i * (X ^ n : Poly).eval (D.node i)) = raw D n
  simp [raw]

theorem functional_one : functional D 1 = mass D := by
  change (∑' i, D.weight i * (1 : Poly).eval (D.node i)) = mass D
  simp [mass]

theorem functional_lower (p : Poly) :
    0 ≤ functional D (X * (p * p)) := by
  change 0 ≤ ∑' i, D.weight i * (X * (p * p)).eval (D.node i)
  apply tsum_nonneg
  intro i
  simp only [Polynomial.eval_mul, Polynomial.eval_X]
  exact mul_nonneg (D.weight_nonneg i)
    (mul_nonneg (D.node_nonneg i) (mul_self_nonneg _))

theorem functional_upper (p : Poly) :
    0 ≤ functional D ((1 - X) * (p * p)) := by
  change 0 ≤ ∑' i, D.weight i * (((1 : Poly) - X) * (p * p)).eval (D.node i)
  apply tsum_nonneg
  intro i
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]
  exact mul_nonneg (D.weight_nonneg i)
    (mul_nonneg (sub_nonneg.mpr (D.node_le_one i)) (mul_self_nonneg _))

def normalized : Poly →ₗ[ℝ] ℝ := (mass D)⁻¹ • functional D

theorem normalized_one : normalized D 1 = 1 := by
  change (mass D)⁻¹ * functional D 1 = 1
  rw [functional_one, inv_mul_cancel₀ (mass_pos D).ne']

theorem normalized_power (n : ℕ) :
    normalized D (X ^ n) = raw D n / mass D := by
  change (mass D)⁻¹ * functional D (X ^ n) = raw D n / mass D
  rw [functional_power, div_eq_mul_inv, mul_comm]

theorem normalized_localizers :
    (∀ p : Poly, 0 ≤ normalized D (X * (p * p))) ∧
    (∀ p : Poly, 0 ≤ normalized D ((1 - X) * (p * p))) := by
  constructor
  · intro p
    exact mul_nonneg (inv_nonneg.mpr (mass_pos D).le) (functional_lower D p)
  · intro p
    exact mul_nonneg (inv_nonneg.mpr (mass_pos D).le) (functional_upper D p)

/-- No finite moment cutoff is needed. All coefficients of a polynomial
functional built from this atomic model obey the interval localizers. -/
theorem exists_normalized_state :
    ∃ L : Poly →ₗ[ℝ] ℝ, L 1 = 1 ∧
      (∀ n : ℕ, L (X ^ n) = raw D n / mass D) ∧
      (∀ p : Poly, 0 ≤ L (X * (p * p))) ∧
      (∀ p : Poly, 0 ≤ L ((1 - X) * (p * p))) :=
  ⟨normalized D, normalized_one D, normalized_power D, normalized_localizers D⟩

/-- Under the xi Poisson formula the atomic coordinate is the reciprocal
of 1+gamma^2; this automatically lies in the required interval. -/
theorem ordinate_node_bounds (gamma : ℝ) :
    0 < (1 + gamma ^ 2)⁻¹ ∧ (1 + gamma ^ 2)⁻¹ ≤ 1 := by
  constructor
  · positivity
  · exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg gamma])

/-- At a zero of finite positive multiplicity the corresponding weight
is strictly positive. -/
theorem ordinate_weight_pos (gamma : ℝ) (m : ℕ) (hm : 0 < m) :
    0 < (m : ℝ) / (2 * (1 + gamma ^ 2)) := by positivity

#print axioms mass_pos
#print axioms raw_summable
#print axioms raw_nonneg
#print axioms raw_zero
#print axioms raw_mono_step
#print axioms raw_le_mass
#print axioms eval_summable
#print axioms functional
#print axioms functional_power
#print axioms normalized_localizers
#print axioms exists_normalized_state
#print axioms ordinate_node_bounds
#print axioms ordinate_weight_pos

end GrammyAndPrimes.AtomicMoments

import Mathlib

/-!
# Categorical arithmetic Logos: algebraic observational quotient

The full prime-side Hausdorff moment equivalence and Hilbert completion are
proved in MOMENT_LOGOS.md, not formalized here. This module kernel-checks
finite localizing forms and the universal algebraic observational quotient.
The metric data is explicit, rather than postulated to come from zeta.
-/

noncomputable section
namespace GrammyAndPrimes.MomentLogos

section Finite

open scoped BigOperators

/-- A finite spectral moment quadratic with the extra factor x for the
first Hausdorff localizer. The weights in this section are real. -/
def lowerForm {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (p : ℝ → ℝ) : ℝ :=
  ∑ i, w i * x i * (p (x i)) ^ 2

def upperForm {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (p : ℝ → ℝ) : ℝ :=
  ∑ i, w i * (1 - x i) * (p (x i)) ^ 2

theorem lower_positive {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (p : ℝ → ℝ) : 0 ≤ lowerForm w x p := by
  unfold lowerForm
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (hw i) (hx i)) (sq_nonneg _))

theorem upper_positive {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ≤ 1)
    (p : ℝ → ℝ) : 0 ≤ upperForm w x p := by
  unfold upperForm
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (hw i) (sub_nonneg.mpr (hx i))) (sq_nonneg _))

/-- A positive-weight atom beyond 1 is rejected by the upper localizer
after the other atoms have been removed by an interpolating test. -/
theorem isolated_above_one_negative (w x : ℝ)
    (hw : 0 < w) (hx : 1 < x) : w * (1 - x) * 1 ^ 2 < 0 := by
  have h : 1 - x < 0 := sub_neg.mpr hx
  simpa using mul_neg_of_pos_of_neg hw h

/-- The two localizers add to the ordinary Gram quadratic. -/
theorem localizers_sum {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (p : ℝ → ℝ) :
    lowerForm w x p + upperForm w x p =
      ∑ i, w i * (p (x i)) ^ 2 := by
  unfold lowerForm upperForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A conjugate spectral pair can be isolated by a real polynomial with
values i and -i. For weights z and conjugate z the contribution is
strictly negative as soon as Re z > 0. -/
theorem complex_pair_negative (z : ℂ) (hz : 0 < z.re) :
    (z * Complex.I ^ 2 + (star z) * (-Complex.I) ^ 2).re < 0 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hnI : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, hI]
  rw [hI, hnI]
  simp [Complex.add_re, Complex.mul_re]
  linarith

/-- With the same polynomial-square kernel, a doubled diagonal state
has an invisible anti-diagonal vector. -/
theorem diagonal_anti_orthogonal (a b : ℝ) :
    a * b + a * (-b) = 0 := by ring

end Finite

universe u v

/-- A realization of an already specified squared-distance kernel between
formal observations. An action corresponds to multiplication by a chosen
generator; its compatibility is an explicit premise. A genuine Hilbert
representation supplies this data with its ordinary squared distance. -/
structure Realization (A : Type u) (d : A → A → ℝ) (step : A → A) where
  V : Type v
  eval : A → V
  distSq : V → V → ℝ
  separates : ∀ x y, distSq x y = 0 ↔ x = y
  reproduces : ∀ a b, distSq (eval a) (eval b) = d a b
  op : V → V
  compatible : ∀ a, eval (step a) = op (eval a)

variable {A : Type u} {d : A → A → ℝ} {step : A → A}

theorem eval_eq_iff (M : Realization.{u,v} A d step) (a b : A) :
    M.eval a = M.eval b ↔ d a b = 0 := by
  rw [← M.reproduces a b, M.separates]

/-- Existence of one realization proves that the intrinsic kernel is an
equivalence relation. The carrier itself consists of formal observations. -/
def kernelSetoid (M : Realization.{u,v} A d step) : Setoid A where
  r := fun a b => d a b = 0
  iseqv := {
    refl := fun a => (eval_eq_iff M a a).mp rfl
    symm := fun {a b} h => (eval_eq_iff M b a).mp ((eval_eq_iff M a b).mpr h).symm
    trans := fun {a b c} hab hbc => (eval_eq_iff M a c).mp
      (((eval_eq_iff M a b).mpr hab).trans ((eval_eq_iff M b c).mpr hbc))
  }

def CyclicHull (M : Realization.{u,v} A d step) := Quotient (kernelSetoid M)

/-- Class of a formal observation. -/
def cls (M : Realization.{u,v} A d step) (a : A) : CyclicHull M :=
  Quotient.mk (kernelSetoid M) a

/-- The unique candidate embedding into any realization of the same data. -/
def embed (M N : Realization.{u,v} A d step) : CyclicHull M → N.V :=
  Quotient.lift N.eval (fun a b h => (eval_eq_iff N a b).mpr h)

theorem embed_cls (M N : Realization.{u,v} A d step) (a : A) :
    embed M N (cls M a) = N.eval a := rfl

theorem embed_injective (M N : Realization.{u,v} A d step) :
    Function.Injective (embed M N) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  apply Quotient.sound
  exact (eval_eq_iff N a b).mp h

theorem embed_range (M N : Realization.{u,v} A d step) :
    Set.range (embed M N) = Set.range N.eval := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    revert hx
    refine Quotient.inductionOn x ?_
    intro a h
    exact ⟨a, h⟩
  · rintro ⟨a, rfl⟩
    exact ⟨cls M a, rfl⟩

/-- A map respecting the observed representatives is unique. -/
theorem embed_unique (M N : Realization.{u,v} A d step)
    (f : CyclicHull M → N.V) (h : ∀ a, f (cls M a) = N.eval a) :
    f = embed M N := by
  funext x
  refine Quotient.inductionOn x ?_
  exact h

/-- Multiplication by the generator descends to the intrinsic quotient. -/
def hullOp (M : Realization.{u,v} A d step) : CyclicHull M → CyclicHull M :=
  Quotient.lift (fun a => cls M (step a)) (by
    intro a b h
    apply Quotient.sound
    apply (eval_eq_iff M (step a) (step b)).mp
    rw [M.compatible, M.compatible, (eval_eq_iff M a b).mpr h])

theorem intertwines (M N : Realization.{u,v} A d step) (x : CyclicHull M) :
    embed M N (hullOp M x) = N.op (embed M N x) := by
  refine Quotient.inductionOn x ?_
  intro a
  exact N.compatible a

/-- Any two realizations of the observed data have exactly the same
squared distances on corresponding algebraic cyclic elements. -/
theorem observed_distance (M N : Realization.{u,v} A d step) (a b : A) :
    N.distSq (embed M N (cls M a)) (embed M N (cls M b)) = d a b :=
  N.reproduces a b

/-- The universal embedding is onto precisely for algebraically generated
realizations. This excludes additional hidden sectors only by generation. -/
theorem embed_bijective_of_generated (M N : Realization.{u,v} A d step)
    (h : Function.Surjective N.eval) :
    Function.Bijective (embed M N) := by
  refine ⟨embed_injective M N, ?_⟩
  intro y
  obtain ⟨a, ha⟩ := h y
  exact ⟨cls M a, ha⟩

#print axioms lower_positive
#print axioms upper_positive
#print axioms isolated_above_one_negative
#print axioms localizers_sum
#print axioms complex_pair_negative
#print axioms diagonal_anti_orthogonal
#print axioms eval_eq_iff
#print axioms embed_injective
#print axioms embed_range
#print axioms embed_unique
#print axioms hullOp
#print axioms intertwines
#print axioms observed_distance
#print axioms embed_bijective_of_generated

end GrammyAndPrimes.MomentLogos

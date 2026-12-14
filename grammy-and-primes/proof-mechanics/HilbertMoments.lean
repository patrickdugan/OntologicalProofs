import Mathlib

/-!
# From polynomial localizers to a completed real Hilbert model

All moment data are supplied by a real linear functional on polynomials.
This is the abstract forward half of the Hausdorff argument in
MOMENT_LOGOS.md. It uses the seminormed inner-product completion, which
automatically identifies zero-distance polynomials, rather than assuming
positive definiteness of the original functional.
-/

noncomputable section
namespace GrammyAndPrimes.HilbertMoments
open Polynomial
open scoped Polynomial

abbrev Poly := Polynomial ℝ

/-- Positivity for both interval localizers, at every polynomial. -/
structure Localizers (L : Poly →ₗ[ℝ] ℝ) : Prop where
  lower : ∀ p : Poly, 0 ≤ L (X * (p * p))
  upper : ∀ p : Poly, 0 ≤ L ((1 - X) * (p * p))

def shift : Poly →ₗ[ℝ] Poly where
  toFun p := X * p
  map_add' p q := mul_add _ _ _
  map_smul' a p := by simp [mul_smul_comm]

theorem gram_split (L : Poly →ₗ[ℝ] ℝ) (p : Poly) :
    L (X * (p * p)) + L ((1 - X) * (p * p)) = L (p * p) := by
  rw [← map_add]
  congr 1
  ring

theorem gram_nonneg {L : Poly →ₗ[ℝ] ℝ} (h : Localizers L) (p : Poly) :
    0 ≤ L (p * p) := by
  linarith [h.lower p, h.upper p, gram_split L p]

theorem lower_le_gram {L : Poly →ₗ[ℝ] ℝ} (h : Localizers L) (p : Poly) :
    L (X * (p * p)) ≤ L (p * p) := by
  linarith [h.upper p, gram_split L p]

/-- A positive semidefinite polynomial functional gives a genuine
pre-inner-product core, with no assumption that its nullspace vanishes. -/
def formCore (L : Poly →ₗ[ℝ] ℝ) (h : ∀ p : Poly, 0 ≤ L (p * p)) :
    PreInnerProductSpace.Core ℝ Poly where
  inner p q := L (p * q)
  conj_inner_symm p q := by simp [mul_comm]
  re_inner_nonneg p := by exact h p
  add_left p q r := by simp [add_mul]
  smul_left p q r := by
    rw [smul_mul_assoc, map_smul]
    simp [smul_eq_mul]

/-- Cauchy–Schwarz for a possibly degenerate moment form. -/
theorem gram_cauchy_schwarz (L : Poly →ₗ[ℝ] ℝ)
    (h : ∀ p : Poly, 0 ≤ L (p * p)) (p q : Poly) :
    (L (p * q)) ^ 2 ≤ L (p * p) * L (q * q) := by
  letI : PreInnerProductSpace.Core ℝ Poly := formCore L h
  have hc := InnerProductSpace.Core.inner_mul_inner_self_le
    (𝕜 := ℝ) (F := Poly) p q
  change ‖L (p * q)‖ * ‖L (q * p)‖ ≤ L (p * p) * L (q * q) at hc
  rw [mul_comm q p, Real.norm_eq_abs, ← sq, sq_abs] at hc
  exact hc

/-- The two localizers make multiplication by X contractive in the
semidefinite metric. This is the key nontrivial estimate before completion. -/
theorem shift_gram_le {L : Poly →ₗ[ℝ] ℝ} (h : Localizers L) (p : Poly) :
    L ((X * p) * (X * p)) ≤ L (p * p) := by
  let Lx : Poly →ₗ[ℝ] ℝ := L.comp shift
  have hp : ∀ q : Poly, 0 ≤ Lx (q * q) := h.lower
  have hc := gram_cauchy_schwarz Lx hp p (X * p)
  change (L (X * (p * (X * p)))) ^ 2 ≤
    L (X * (p * p)) * L (X * ((X * p) * (X * p))) at hc
  rw [show X * (p * (X * p)) = (X * p) * (X * p) by ring] at hc
  have hmul := mul_le_mul (lower_le_gram h p) (lower_le_gram h (X * p))
    (h.lower (X * p)) (gram_nonneg h p)
  have hbound := hc.trans hmul
  have ha := gram_nonneg h (X * p)
  by_contra hn
  have hgt := lt_of_not_ge hn
  have hapos : 0 < L ((X * p) * (X * p)) :=
    lt_of_le_of_lt (gram_nonneg h p) hgt
  have hcontra := mul_lt_mul_of_pos_right hgt hapos
  nlinarith only [hbound, hcontra]

/-- Null polynomials are stable under multiplication by X. -/
theorem null_shift {L : Poly →ₗ[ℝ] ℝ} (h : Localizers L)
    (p : Poly) (hp : L (p * p) = 0) :
    L ((X * p) * (X * p)) = 0 := by
  apply le_antisymm
  · simpa [hp] using shift_gram_le h p
  · exact gram_nonneg h (X * p)

/-- A completed realization with every polynomial observable represented,
including the whole Gram kernel and a dense generated subspace. -/
structure Model (L : Poly →ₗ[ℝ] ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  T : H →L[ℝ] H
  obs : Poly →ₗ[ℝ] H
  reproduces : ∀ p q, inner ℝ (obs p) (obs q) = L (p * q)
  intertwines : ∀ p, T (obs p) = obs (X * p)
  dense : DenseRange obs
  symmetric : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)
  lower : ∀ x, 0 ≤ inner ℝ x (T x)
  upper : ∀ x, inner ℝ x (T x) ≤ inner ℝ x x
  contractive : ∀ x, ‖T x‖ ≤ ‖x‖

attribute [instance] Model.normed Model.hilbert Model.complete

/-- Build a real Hilbert model from the functional, without any
finite-dimensional, finite-rank, or strict-positivity assumption. -/
def completeModel (L : Poly →ₗ[ℝ] ℝ) (h : Localizers L) : Model L := by
  let core := formCore L (gram_nonneg h)
  letI : PreInnerProductSpace.Core ℝ Poly := core
  letI : SeminormedAddCommGroup Poly := InnerProductSpace.Core.toSeminormedAddCommGroup
  letI : InnerProductSpace ℝ Poly := InnerProductSpace.ofCore core
  have hnorm (p : Poly) : ‖shift p‖ ≤ ‖p‖ := by
    change Real.sqrt (L ((X * p) * (X * p))) ≤ Real.sqrt (L (p * p))
    exact Real.sqrt_le_sqrt (shift_gram_le h p)
  let f : Poly →L[ℝ] Poly := shift.mkContinuous 1 (by
    intro p
    simpa using hnorm p)
  let H := UniformSpace.Completion Poly
  let T : H →L[ℝ] H := f.completion
  let obs : Poly →ₗ[ℝ] H :=
    (UniformSpace.Completion.toComplL : Poly →L[ℝ] H).toLinearMap
  have hobs (p : Poly) : obs p = (p : H) := rfl
  have hT (p : Poly) : T (p : H) = ((X * p : Poly) : H) := by
    exact f.completion_apply_coe p
  have hgram (p q : Poly) : inner ℝ (p : H) (q : H) = L (p * q) := by
    rw [UniformSpace.Completion.inner_coe]
    rfl
  refine {
    H := H
    T := T
    obs := obs
    reproduces := fun p q => by rw [hobs, hobs, hgram]
    intertwines := fun p => by rw [hobs, hT, hobs]
    dense := by
      change DenseRange (fun p : Poly => (p : H))
      exact UniformSpace.Completion.denseRange_coe
    symmetric := ?_
    lower := ?_
    upper := ?_
    contractive := ?_
  }
  · intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih p q =>
      rw [hT, hT, hgram, hgram]
      congr 1
      ring
  · intro x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le continuous_const (by fun_prop)
    | ih p =>
      rw [hT, hgram]
      convert h.lower p using 2 <;> ring
  · intro x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih p =>
      rw [hT, hgram, hgram]
      convert lower_le_gram h p using 2 <;> ring
  · intro x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih p =>
      rw [hT, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact hnorm p

/-- Converse: the defining quadratic bounds of a realization give
both polynomial localizers. The first half uses only intertwining
and the Gram identity; no spectral theorem is needed. -/
theorem localizers_of_model {L : Poly →ₗ[ℝ] ℝ} (M : Model L) : Localizers L := by
  constructor
  · intro p
    have hp := M.lower (M.obs p)
    rw [M.intertwines, M.reproduces] at hp
    convert hp using 2 <;> ring
  · intro p
    have hp := M.upper (M.obs p)
    rw [M.intertwines, M.reproduces, M.reproduces] at hp
    have hsum := gram_split L p
    rw [show p * (X * p) = X * (p * p) by ring] at hp
    linarith

theorem localizers_iff_model (L : Poly →ₗ[ℝ] ℝ) :
    Localizers L ↔ Nonempty (Model L) :=
  ⟨fun h => ⟨completeModel L h⟩, fun ⟨M⟩ => localizers_of_model M⟩

/-- The unit polynomial gives a normalized cyclic state whenever L(1)=1. -/
theorem model_unit {L : Poly →ₗ[ℝ] ℝ} (M : Model L) (h : L 1 = 1) :
    inner ℝ (M.obs 1) (M.obs 1) = 1 := by
  simpa using (M.reproduces 1 1).trans (by simpa using h)

/-- All polynomial moments are exact. -/
theorem model_moment {L : Poly →ₗ[ℝ] ℝ} (M : Model L) (n : ℕ) :
    inner ℝ (M.obs 1) (M.obs (X ^ n)) = L (X ^ n) := by
  rw [M.reproduces, one_mul]

theorem model_orbit {L : Poly →ₗ[ℝ] ℝ} (M : Model L) (n : ℕ) :
    (M.T^[n]) (M.obs 1) = M.obs (X ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, M.intertwines, pow_succ']
    
#print axioms gram_split
#print axioms gram_nonneg
#print axioms lower_le_gram
#print axioms gram_cauchy_schwarz
#print axioms shift_gram_le
#print axioms null_shift
#print axioms completeModel
#print axioms localizers_of_model
#print axioms localizers_iff_model
#print axioms model_unit
#print axioms model_moment
#print axioms model_orbit

end GrammyAndPrimes.HilbertMoments

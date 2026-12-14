import Mathlib
import Neoplatonic.Core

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
  letI : SeminormedAddCommGroup Poly := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (F := Poly)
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
  rw [M.reproduces, one_mul, h]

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


/-!
# GAP-DEC-06: finite positive representing measures

This section constructs the Bernstein-grid probability weights from the
same localizers. They give a direct route to the scalar resolvent by
compactness, without first requiring a formal complexification of the real
Hilbert model. The weak-limit argument is in EXACT_ARITHMETIC_STATE.md.
-/

namespace GrammyAndPrimes.HilbertMoments
open Polynomial
open scoped Polynomial BigOperators

/-- Every product X^a(1-X)^b is positive under the two localizers.
The odd/odd case follows from X(1-X)=X(1-X)^2+(1-X)X^2. -/
theorem mixed_powers_nonneg {L : Poly →ₗ[ℝ] ℝ} (h : Localizers L)
    (a b : ℕ) : 0 ≤ L ((X : Poly) ^ a * (1 - (X : Poly)) ^ b) := by
  obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' a
  all_goals obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' b
  · have ha : a = i + i := by omega
    have hb : b = j + j := by omega
    rw [ha, hb, pow_add, pow_add]
    rw [show (X : Poly) ^ i * (X : Poly) ^ i * ((1 - (X : Poly)) ^ j * (1 - (X : Poly)) ^ j) =
      ((X : Poly) ^ i * (1 - (X : Poly)) ^ j) * ((X : Poly) ^ i * (1 - (X : Poly)) ^ j) by ring]
    exact gram_nonneg h _
  · have ha : a = i + i := by omega
    have hb : b = j + j + 1 := by omega
    rw [ha, hb, pow_succ, pow_add, pow_add]
    rw [show (X : Poly) ^ i * (X : Poly) ^ i * ((1 - (X : Poly)) ^ j * (1 - (X : Poly)) ^ j * (1 - (X : Poly))) =
      (1 - (X : Poly)) * (((X : Poly) ^ i * (1 - (X : Poly)) ^ j) * ((X : Poly) ^ i * (1 - (X : Poly)) ^ j)) by ring]
    exact h.upper _
  · have ha : a = i + i + 1 := by omega
    have hb : b = j + j := by omega
    rw [ha, hb, pow_succ, pow_add, pow_add]
    rw [show (X : Poly) ^ i * (X : Poly) ^ i * (X : Poly) * ((1 - (X : Poly)) ^ j * (1 - (X : Poly)) ^ j) =
      (X : Poly) * (((X : Poly) ^ i * (1 - (X : Poly)) ^ j) * ((X : Poly) ^ i * (1 - (X : Poly)) ^ j)) by ring]
    exact h.lower _
  · have ha : a = i + i + 1 := by omega
    have hb : b = j + j + 1 := by omega
    rw [ha, hb, pow_succ, pow_succ, pow_add, pow_add]
    let p : Poly := (X : Poly) ^ i * (1 - (X : Poly)) ^ j
    have he :
      (X : Poly) ^ i * (X : Poly) ^ i * (X : Poly) * ((1 - (X : Poly)) ^ j * (1 - (X : Poly)) ^ j * (1 - (X : Poly))) =
        (X : Poly) * (((1 - (X : Poly)) * p) * ((1 - (X : Poly)) * p)) +
        (1 - (X : Poly)) * (((X : Poly) * p) * ((X : Poly) * p)) := by
      dsimp [p]
      ring
    rw [he, map_add]
    exact add_nonneg (h.lower _) (h.upper _)

noncomputable def bernsteinWeight (L : Poly →ₗ[ℝ] ℝ) (n k : ℕ) : ℝ :=
  L (bernsteinPolynomial ℝ n k)

theorem bernstein_weight_nonneg {L : Poly →ₗ[ℝ] ℝ} (h : Localizers L)
    (n k : ℕ) : 0 ≤ bernsteinWeight L n k := by
  unfold bernsteinWeight bernsteinPolynomial
  have he : (n.choose k : Poly) * X ^ k * (1 - X) ^ (n - k) =
      (n.choose k : ℕ) • (X ^ k * (1 - X) ^ (n - k)) := by
    rw [nsmul_eq_mul]
    ring
  rw [he, map_nsmul]
  exact nsmul_nonneg (mixed_powers_nonneg h k (n - k)) _

theorem bernstein_mass (L : Poly →ₗ[ℝ] ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), bernsteinWeight L n k) = L 1 := by
  unfold bernsteinWeight
  rw [← map_sum, bernsteinPolynomial.sum]

theorem bernstein_first (L : Poly →ₗ[ℝ] ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), k • bernsteinWeight L n k) = n • L X := by
  unfold bernsteinWeight
  simp_rw [← map_nsmul]
  rw [← map_sum, bernsteinPolynomial.sum_smul]

theorem bernstein_second_factorial (L : Poly →ₗ[ℝ] ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k * (k - 1)) • bernsteinWeight L n k) =
      (n * (n - 1)) • L (X ^ 2) := by
  unfold bernsteinWeight
  simp_rw [← map_nsmul]
  rw [← map_sum, bernsteinPolynomial.sum_mul_smul]

#print axioms mixed_powers_nonneg
#print axioms bernstein_weight_nonneg
#print axioms bernstein_mass
#print axioms bernstein_first
#print axioms bernstein_second_factorial

end GrammyAndPrimes.HilbertMoments


/-! # GAP-DEC-09: continuous universal property of the cyclic state.

The target may have additional Hilbert directions and an arbitrary
bounded generator consistent with the polynomial observations. Thus
the universal theorem also applies to the smaller category in which
every generator is a symmetric positive contraction.
-/

namespace GrammyAndPrimes.HilbertMoments
open Polynomial
open scoped Polynomial

/-- An ambient representation of the full Gram kernel. Generation is
deliberately not required of the ambient space. -/
structure Ambient (L : Poly →ₗ[ℝ] ℝ) where
  H : Type
  [normed : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  T : H →L[ℝ] H
  obs : Poly →ₗ[ℝ] H
  reproduces : ∀ p q, inner ℝ (obs p) (obs q) = L (p * q)
  intertwines : ∀ p, T (obs p) = obs (X * p)

attribute [instance] Ambient.normed Ambient.hilbert Ambient.complete

def Model.toAmbient {L : Poly →ₗ[ℝ] ℝ} (M : Model L) : Ambient L where
  H := M.H
  T := M.T
  obs := M.obs
  reproduces := M.reproduces
  intertwines := M.intertwines

variable {L : Poly →ₗ[ℝ] ℝ} (M : Model L) (N : Ambient L)

theorem equal_observation_norm (p : Poly) : ‖N.obs p‖ = ‖M.obs p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖N.obs p‖ ^ 2 = inner ℝ (N.obs p) (N.obs p) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = L (p * p) := N.reproduces p p
    _ = inner ℝ (M.obs p) (M.obs p) := (M.reproduces p p).symm
    _ = ‖M.obs p‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Extension through the dense source observations, automatically
well-defined even if the polynomial functional has null vectors. -/
def universalMap : M.H →ₗᵢ[ℝ] N.H :=
  N.obs.extendOfIsometry (e := M.obs) M.dense (equal_observation_norm M N)

@[simp]
theorem universalMap_obs (p : Poly) :
    universalMap M N (M.obs p) = N.obs p :=
  LinearMap.extendOfIsometry_eq (f := N.obs) (e := M.obs)
    M.dense (equal_observation_norm M N) p

theorem universalMap_intertwines (x : M.H) :
    universalMap M N (M.T x) = N.T (universalMap M N x) := by
  refine M.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [M.intertwines, universalMap_obs, universalMap_obs, N.intertwines]

def PointedIntertwiner (U : M.H →ₗᵢ[ℝ] N.H) : Prop :=
  U (M.obs 1) = N.obs 1 ∧ ∀ x, U (M.T x) = N.T (U x)

theorem universalMap_pointed : PointedIntertwiner M N (universalMap M N) :=
  ⟨universalMap_obs M N 1, universalMap_intertwines M N⟩

/-- The pointed state and the generator suffice to determine every
polynomial observation, including arbitrary real linear combinations. -/
theorem pointed_preserves_observations (U : M.H →ₗᵢ[ℝ] N.H)
    (h : PointedIntertwiner M N U) (p : Poly) : U (M.obs p) = N.obs p := by
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a
    rw [show Polynomial.C a = a • (1 : Poly) by
      rw [Polynomial.smul_eq_C_mul, mul_one]]
    simp only [map_smul, h.1]
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro n a ih
    have he : Polynomial.C a * (X : Poly) ^ (n + 1) =
        X * (Polynomial.C a * X ^ n) := by
      rw [pow_succ]
      ring
    rw [he, ← M.intertwines, ← N.intertwines, h.2, ih]

theorem universalMap_unique (U : M.H →ₗᵢ[ℝ] N.H)
    (h : PointedIntertwiner M N U) : U = universalMap M N := by
  symm
  apply LinearMap.extendOfIsometry_unique (f := N.obs) (e := M.obs)
    M.dense (equal_observation_norm M N)
  apply LinearMap.ext
  intro p
  exact pointed_preserves_observations M N U h p

/-- Explicit initial-object universal property, with continuous linear
isometries as the morphisms. The target can be noncyclic. -/
theorem existsUnique_pointed : ∃! U : M.H →ₗᵢ[ℝ] N.H,
    PointedIntertwiner M N U :=
  ⟨universalMap M N, universalMap_pointed M N, universalMap_unique M N⟩

/-- Exactly the closed cyclic subspace is recovered by the universal map.
Invisible ambient directions are outside this image. -/
theorem universalMap_range :
    Set.range (universalMap M N) = closure (Set.range N.obs) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    refine M.dense.induction_on x
      (isClosed_closure.preimage (universalMap M N).continuous) ?_
    intro p
    rw [universalMap_obs]
    exact subset_closure ⟨p, rfl⟩
  · apply closure_minimal
    · rintro y ⟨p, rfl⟩
      exact ⟨M.obs p, universalMap_obs M N p⟩
    · exact (universalMap M N).isometry.isClosedEmbedding.isClosed_range

theorem universalMap_surjective_of_dense (hN : DenseRange N.obs) :
    Function.Surjective (universalMap M N) := by
  apply Set.range_eq_univ.mp
  rw [universalMap_range, hN.closure_eq]

/-- A localizer functional has a cyclic model carrying the stated
universal property, and any such model supplies the two localizers. -/
theorem localizers_iff_initial (L : Poly →ₗ[ℝ] ℝ) :
    Localizers L ↔ ∃ M : Model L, ∀ N : Ambient L,
      ∃! U : M.H →ₗᵢ[ℝ] N.H, PointedIntertwiner M N U := by
  constructor
  · intro h
    exact ⟨completeModel L h, fun N => existsUnique_pointed (completeModel L h) N⟩
  · rintro ⟨M, _⟩
    exact localizers_of_model M

#print axioms equal_observation_norm
#print axioms universalMap
#print axioms universalMap_obs
#print axioms universalMap_intertwines
#print axioms pointed_preserves_observations
#print axioms universalMap_unique
#print axioms existsUnique_pointed
#print axioms universalMap_range
#print axioms universalMap_surjective_of_dense
#print axioms localizers_iff_initial

end GrammyAndPrimes.HilbertMoments


/-! # Grounding boundary: strict arithmetic extension versus physical reach. -/
namespace GrammyAndPrimes.HilbertMoments

variable {L : Poly →ₗ[ℝ] ℝ}

/-- Existence of a pointed, isometric intertwiner between ambient
representations. This is a preorder even when literal object equality
depends on the choice of a Hilbert carrier. -/
def Embeds (A B : Ambient L) : Prop :=
  ∃ U : A.H →ₗᵢ[ℝ] B.H,
    U (A.obs 1) = B.obs 1 ∧ ∀ x, U (A.T x) = B.T (U x)

theorem embeds_refl (A : Ambient L) : Embeds A A :=
  ⟨LinearIsometry.id, rfl, fun _ => rfl⟩

theorem embeds_trans {A B C : Ambient L} (hab : Embeds A B)
    (hbc : Embeds B C) : Embeds A C := by
  obtain ⟨U, hu, hU⟩ := hab
  obtain ⟨V, hv, hV⟩ := hbc
  refine ⟨V.comp U, ?_, ?_⟩
  · change V (U (A.obs 1)) = C.obs 1
    rw [hu, hv]
  · intro x
    change V (U (A.T x)) = C.T (V (U x))
    rw [hU, hV]

def StrictEmbeds (A B : Ambient L) : Prop :=
  Embeds A B ∧ ¬ Embeds B A

theorem strictEmbeds_irrefl (A : Ambient L) : ¬ StrictEmbeds A A :=
  fun h => h.2 h.1

theorem strictEmbeds_trans {A B C : Ambient L}
    (hab : StrictEmbeds A B) (hbc : StrictEmbeds B C) :
    StrictEmbeds A C :=
  ⟨embeds_trans hab.1 hbc.1, fun hca => hab.2 (embeds_trans hbc.1 hca)⟩

theorem cyclic_embeds_all (M : Model L) (N : Ambient L) :
    Embeds M.toAmbient N :=
  ⟨universalMap M N, universalMap_pointed M N⟩

/-- The roots of strict extension are exactly the mutual-embedding
class of the cyclic model. In the quotient by mutual embedding this
is a single least class. No well-foundedness assumption is required. -/
theorem arithmetic_root_class (M : Model L) (N : Ambient L) :
    Neoplatonic.Root StrictEmbeds N ↔ Embeds N M.toAmbient := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨M.toAmbient, cyclic_embeds_all M N, hn⟩
  · intro h
    rintro ⟨P, hp⟩
    exact hp.2 (embeds_trans h (cyclic_embeds_all M P))

theorem strict_extension_from_cyclic (M : Model L) (N : Ambient L)
    (h : ¬ Embeds N M.toAmbient) : StrictEmbeds M.toAmbient N :=
  ⟨cyclic_embeds_all M N, h⟩

end GrammyAndPrimes.HilbertMoments

namespace GrammyAndPrimes.GroundingBridge

/-- Transitivity of the existing inductive reachability relation. -/
theorem reach_trans {α : Type*} {prior : α → α → Prop} {x y z : α}
    (hxy : Neoplatonic.Reach prior x y) (hyz : Neoplatonic.Reach prior y z) :
    Neoplatonic.Reach prior x z := by
  induction hyz with
  | refl => exact hxy
  | step _ hstep ih => exact Neoplatonic.Reach.step ih hstep

/-- Any universe admitting a universal ancestor, and with no cycles
through that ancestor, has a unique first principle. This isolates
the exact non-arithmetic obligation of the proposed bridge. -/
theorem firstPrinciple_of_universal_ancestor {α : Type*}
    (prior : α → α → Prop) (a : α)
    (hall : ∀ x, Neoplatonic.Reach prior a x)
    (hacyclic : ∀ x y, prior x y → ¬ Neoplatonic.Reach prior y x) :
    ∃! x, Neoplatonic.FirstPrinciple prior x := by
  have hr : Neoplatonic.Root prior a := by
    rintro ⟨x, hx⟩
    exact hacyclic x a hx (hall x)
  refine ⟨a, ⟨hr, hall⟩, ?_⟩
  intro x hx
  exact Neoplatonic.ancestor_of_root_eq hr (hx.2 a)

open GrammyAndPrimes.HilbertMoments

/-- Conditional ontological transport for the actual arithmetic
representation type. The map, preservation of explanatory reach,
coverage of all entities, and acyclicity are separate hypotheses.

The moment theorem supplies the cyclic M. The remaining premises
must come from an independently justified ontology. -/
theorem arithmetic_to_ground {L : Poly →ₗ[ℝ] ℝ} (M : Model L)
    {α : Type*} (prior : α → α → Prop) (f : Ambient L → α)
    (hpres : ∀ A B, Embeds A B → Neoplatonic.Reach prior (f A) (f B))
    (hcoverage : ∀ x : α, ∃ N : Ambient L, Neoplatonic.Reach prior (f N) x)
    (hacyclic : ∀ x y, prior x y → ¬ Neoplatonic.Reach prior y x) :
    ∃! x : α, Neoplatonic.FirstPrinciple prior x := by
  apply firstPrinciple_of_universal_ancestor prior (f M.toAmbient) _ hacyclic
  intro x
  obtain ⟨N, hN⟩ := hcoverage x
  exact reach_trans (hpres _ _ (cyclic_embeds_all M N)) hN

/-- Coverage does not follow from a faithful arithmetic embedding:
two disjoint well-founded chains have no common first principle. -/
def disjointPrior (x y : Bool × ℕ) : Prop := x.1 = y.1 ∧ x.2 < y.2

theorem disjoint_reach_component {x y : Bool × ℕ}
    (h : Neoplatonic.Reach disjointPrior x y) : x.1 = y.1 := by
  induction h with
  | refl => rfl
  | step _ hstep ih => exact ih.trans hstep.1

theorem disjointPrior_wf : WellFounded disjointPrior :=
  (InvImage.wf Prod.snd Nat.lt_wfRel.wf).mono (fun _ _ h => h.2)

theorem disjoint_no_first_principle :
    ¬ ∃ x : Bool × ℕ, Neoplatonic.FirstPrinciple disjointPrior x := by
  rintro ⟨x, hx⟩
  have hc := disjoint_reach_component (hx.2 (!x.1, 0))
  cases h : x.1 <;> simp [h] at hc

theorem arithmetic_copy_faithful (a b : ℕ) :
    disjointPrior (false, a) (false, b) ↔ a < b := by
  simp [disjointPrior]

#print axioms embeds_trans
#print axioms arithmetic_root_class
#print axioms firstPrinciple_of_universal_ancestor
#print axioms arithmetic_to_ground
#print axioms disjointPrior_wf
#print axioms disjoint_no_first_principle
#print axioms arithmetic_copy_faithful

end GrammyAndPrimes.GroundingBridge

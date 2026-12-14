import Mathlib

/-!
# Scalar resolvent of an interval spectrum

This module supplies the missing analytic continuation mechanism at the
abstract complex Banach algebra level. The scalar functional need not be
multiplicative. In a complex Hilbert model it is the vector state.
The identification of these coefficients with the actual xi germ remains
an explicit interface.
-/

noncomputable section
namespace GrammyAndPrimes.ResolventLogos

open Filter Set
open scoped Topology NNReal ENNReal ComplexOrder
open ContinuousMultilinearMap

/-- The inverse coordinate of a point on the slit plane cannot lie in the
unit interval (except that v=1 is treated separately). -/
theorem reciprocal_excluded (v : ℂ) (hv : v ∈ Complex.slitPlane)
    (hw : 1 - v ≠ 0) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - v)⁻¹ ≠ (t : ℂ) := by
  intro h
  have hm : (1 - v) * (t : ℂ) = 1 := by
    rw [← h]
    exact mul_inv_cancel₀ hw
  have hr := congrArg Complex.re hm
  have hi := congrArg Complex.im hm
  simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at hr hi
  have ht : 0 < t := by
    by_contra hn
    have htzero : t = 0 := le_antisymm (le_of_not_gt hn) ht0
    simp [htzero] at hr
  have him : v.im = 0 := by
    exact hi.resolve_right ht.ne'
  have hre : v.re ≤ 0 := by
    by_contra hn
    have hpos : 0 < v.re * t := mul_pos (lt_of_not_ge hn) ht
    nlinarith only [hr, ht1, hpos]
  exact (Complex.mem_slitPlane_iff.mp hv).elim (fun hpos => (not_lt_of_ge hre) hpos)
    (fun hn => hn him)

section Banach
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def IntervalSpectrum (T : B) : Prop :=
  ∀ z ∈ spectrum ℂ T, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ)

def scalarGerm (T : B) (φ : B →L[ℂ] ℂ) (w : ℂ) : ℂ :=
  φ (Ring.inverse (1 - w • T))

def scalarResolvent (T : B) (φ : B →L[ℂ] ℂ) (v : ℂ) : ℂ :=
  scalarGerm T φ (1 - v)

/-- A spectrum in [0,1] gives a unit at every point of the slit plane.
In particular, no artificial poles are introduced by Ring.inverse. -/
theorem unit_on_slit {T : B} (hs : IntervalSpectrum T) (v : ℂ)
    (hv : v ∈ Complex.slitPlane) : IsUnit (1 - (1 - v) • T) := by
  by_cases hw : (1 : ℂ) - v = 0
  · simp [hw]
  · let u := Units.mk0 (1 - v) hw
    suffices hu : IsUnit (u⁻¹ • (1 : B) - T) by
      rwa [IsUnit.smul_sub_iff_sub_inv_smul, inv_inv u] at hu
    rw [Units.smul_def, ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_resolventSet_iff]
    change (1 - v)⁻¹ ∈ resolventSet ℂ T
    by_contra hn
    have hm : (1 - v)⁻¹ ∈ spectrum ℂ T := hn
    obtain ⟨t, ht0, ht1, he⟩ := hs _ hm
    exact reciprocal_excluded v hv hw t ht0 ht1 he

/-- The scalar matrix coefficient of the actual inverse is holomorphic
on the entire slit plane, including v=1 and the nonreal left half-plane. -/
theorem scalar_analytic {T : B} (hs : IntervalSpectrum T) (φ : B →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (scalarResolvent T φ) Complex.slitPlane := by
  intro v hv
  have hu := unit_on_slit hs v hv
  have ha : AnalyticAt ℂ (fun z : ℂ => (1 : B) - (1 - z) • T) v := by
    fun_prop
  have hi : AnalyticAt ℂ Ring.inverse (1 - (1 - v) • T) := by
    exact analyticAt_inverse (𝕜 := ℂ) hu.unit
  have hf : AnalyticAt ℂ (fun z : ℂ => Ring.inverse (1 - (1 - z) • T)) v :=
    hi.comp (f := fun z : ℂ => (1 : B) - (1 - z) • T) ha
  exact (φ.analyticAt _).comp hf

def momentSeries (T : B) (φ : B →L[ℂ] ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  φ.compFormalMultilinearSeries (fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T ^ n))

/-- The unshifted scalar germ has the actual convergent geometric
series. No estimate of individual zeta zeros enters. -/
theorem scalar_has_series (T : B) (φ : B →L[ℂ] ℂ) :
    HasFPowerSeriesAt (scalarGerm T φ) (momentSeries T φ) 0 := by
  exact (φ.comp_hasFPowerSeriesOnBall
    (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ T)).hasFPowerSeriesAt

theorem moment_coefficient (T : B) (φ : B →L[ℂ] ℂ) (n : ℕ) :
    momentSeries T φ n (fun _ => 1) = φ (T ^ n) := by
  change φ (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T ^ n) (fun _ => 1)) = φ (T ^ n)
  simp

/-- Equality of ALL Taylor coefficients identifies the analytic germ.
The theorem intentionally cannot accept a finite list of coefficients. -/
theorem germ_of_matching_coefficients (T : B) (φ : B →L[ℂ] ℂ)
    (F : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt F p 0)
    (hc : ∀ n, p n (fun _ => 1) = φ (T ^ n)) :
    F =ᶠ[𝓝 (0 : ℂ)] scalarGerm T φ := by
  have he : p = momentSeries T φ := by
    funext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p n),
      ← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (momentSeries T φ n),
      hc, moment_coefficient]
  have hsub := hp.sub (scalar_has_series T φ)
  rw [he, sub_self] at hsub
  filter_upwards [hsub.eventually_eq_zero] with z hz
  exact sub_eq_zero.mp hz

/-- Rescale a normalized moment sequence by absorbing the normalization
into the functional, and retain the exact coefficient equality. -/
theorem scaled_moment_coefficient (T : B) (φ : B →L[ℂ] ℂ) (A : ℂ) (n : ℕ) :
    momentSeries T (A • φ) n (fun _ => 1) = A * φ (T ^ n) := by
  rw [moment_coefficient]
  simp

end Banach

section Positive
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormOneClass B]

/-- The interval-spectrum premise is automatic for an actual positive
element of a complex C-star algebra with operator norm at most one.
The positivity/order and norm are the existing Mathlib structures. -/
theorem interval_of_positive_contraction {T : B} (hT : 0 ≤ T) (hn : ‖T‖ ≤ 1) :
    IntervalSpectrum T := by
  intro z hz
  have hp : (0 : ℂ) ≤ z := spectrum_nonneg_of_nonneg hT hz
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hp
  have he : z = (z.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him.symm
  have hnorm : ‖z‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hz).trans hn
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre] at hnorm
  exact ⟨z.re, hre, hnorm, he⟩

theorem positive_contraction_resolvent {T : B} (hT : 0 ≤ T) (hn : ‖T‖ ≤ 1)
    (φ : B →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (scalarResolvent T φ) Complex.slitPlane :=
  scalar_analytic (interval_of_positive_contraction hT hn) φ

end Positive

#print axioms reciprocal_excluded
#print axioms unit_on_slit
#print axioms scalar_analytic
#print axioms scalar_has_series
#print axioms moment_coefficient
#print axioms germ_of_matching_coefficients
#print axioms scaled_moment_coefficient
#print axioms interval_of_positive_contraction
#print axioms positive_contraction_resolvent

end GrammyAndPrimes.ResolventLogos

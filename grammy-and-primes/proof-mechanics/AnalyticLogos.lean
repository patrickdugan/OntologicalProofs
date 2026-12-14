import Neoplatonic.RH
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-!
# Analytic converse interface for the arithmetic moment model

A holomorphic logarithmic derivative on the slit plane rules out all
zeros there, including multiple zeros. The proof uses the analytic
order and the identity theorem, rather than an assumed simple pole
or a finite truncation of the spectrum. The arithmetic identification
of the centered/squared xi and the construction of this holomorphic
extension from its moments are distinct remaining obligations.
-/

noncomputable section
namespace GrammyAndPrimes.AnalyticLogos
open Filter Set
open scoped Topology

/-- The natural domain in the squared coordinate v: remove the closed
negative real ray. It is star-convex about 1. -/
theorem slit_star : StarConvex ℝ (1 : ℂ) Complex.slitPlane := by
  intro z hz a b ha hb hab
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  by_cases hzero : b = 0
  · left
    have ha1 : a = 1 := by linarith
    simp [hzero, ha1]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hzero)
    rcases hz with hz | hz
    · left
      have hre : (a • (1 : ℂ) + b • z).re = a + b * z.re := by
        simp [Complex.add_re, RCLike.smul_re]
      rw [hre]
      exact add_pos_of_nonneg_of_pos ha (mul_pos hbpos hz)
    · right
      have him : (a • (1 : ℂ) + b • z).im = b * z.im := by
        simp [Complex.add_im, RCLike.smul_im]
      rw [him]
      exact mul_ne_zero hzero hz

theorem slit_preconnected : IsPreconnected Complex.slitPlane :=
  (slit_star.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected

/-- A genuine zero of a nonzero entire function has finite analytic order. -/
theorem finite_order {H : ℂ → ℂ}
    (hH : ∀ z, AnalyticAt ℂ H z) (h1 : H 1 ≠ 0) (z : ℂ) :
    analyticOrderAt H z ≠ ⊤ := by
  intro htop
  have heq := (analyticOrderAt_eq_top_iff_eq_zero z hH).mp htop
  exact h1 (by rw [heq]; rfl)

/-- A holomorphic solution of H' = H G cannot have a zero of finite
positive order: differentiation drops its order, multiplication by G
cannot drop it. This excludes zeros of arbitrary multiplicity. -/
theorem no_zero_of_logderivative_germ {H G : ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H z) (hG : AnalyticAt ℂ G z)
    (hfinite : analyticOrderAt H z ≠ ⊤)
    (heq : deriv H =ᶠ[𝓝 z] H * G) :
    H z ≠ 0 := by
  intro hz
  have hder : analyticOrderAt (deriv H) z + 1 = analyticOrderAt H z := by
    simpa [hz] using hH.analyticOrderAt_deriv_add_one
  have hprod := analyticOrderAt_congr heq
  rw [analyticOrderAt_mul hH hG] at hprod
  have hderfinite : analyticOrderAt (deriv H) z ≠ ⊤ := by
    intro ht
    apply hfinite
    rw [ht] at hder
    simpa using hder.symm
  have hlt : analyticOrderAt (deriv H) z < analyticOrderAt H z :=
    (ENat.add_one_le_iff hderfinite).mp hder.le
  have hle : analyticOrderAt H z ≤ analyticOrderAt (deriv H) z := by
    rw [hprod]
    exact le_add_of_nonneg_right (zero_le _)
  exact (not_lt_of_ge hle) hlt

/-- The local logarithmic-derivative identity at v=1 propagates along
the entire slit domain. Cross multiplication avoids division at zeros. -/
theorem slit_zero_free_of_extension {H G : ℂ → ℂ}
    (hH : ∀ z, AnalyticAt ℂ H z) (h1 : H 1 ≠ 0)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (heq : deriv H =ᶠ[𝓝 (1 : ℂ)] H * G) :
    ∀ z ∈ Complex.slitPlane, H z ≠ 0 := by
  have hd : AnalyticOnNhd ℂ (deriv H) Complex.slitPlane :=
    fun z _ => (hH z).deriv
  have hp : AnalyticOnNhd ℂ (H * G) Complex.slitPlane :=
    (show AnalyticOnNhd ℂ H Complex.slitPlane from fun z _ => hH z).mul hG
  have hevery := hd.eqOn_of_preconnected_of_eventuallyEq hp slit_preconnected
    Complex.one_mem_slitPlane heq
  intro z hz
  have hlocal : deriv H =ᶠ[𝓝 z] H * G :=
    eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hz) hevery
  exact no_zero_of_logderivative_germ (hH z) (hG z hz)
    (finite_order hH h1 z) hlocal

/-- Outside the slit plane, a square has a nonpositive real value,
which forces the unsquared coordinate to be purely imaginary. -/
theorem re_zero_of_square_outside_slit (u : ℂ)
    (h : u ^ 2 ∉ Complex.slitPlane) : u.re = 0 := by
  have hre : (u ^ 2).re ≤ 0 := le_of_not_gt (fun hp =>
    h (Complex.mem_slitPlane_iff.mpr (Or.inl hp)))
  have him : (u ^ 2).im = 0 := by
    by_contra hn
    exact h (Complex.mem_slitPlane_iff.mpr (Or.inr hn))
  rw [pow_two, Complex.mul_re] at hre
  rw [pow_two, Complex.mul_im] at him
  by_contra hn
  have hprod : u.re * u.im = 0 := by linarith
  have hi : u.im = 0 := (mul_eq_zero.mp hprod).resolve_left hn
  rw [hi] at hre
  nlinarith [sq_pos_of_ne_zero hn]

/-- A genuine analytic reduction to Mathlib's actual RiemannHypothesis.
The two remaining arithmetic inputs are explicit: the centered-square
zero correspondence and the holomorphic extension of the logarithmic
derivative. No theorem-level axiom is introduced. -/
theorem rh_of_slit_logderivative {H G : ℂ → ℂ}
    (hH : ∀ z, AnalyticAt ℂ H z) (h1 : H 1 ≠ 0)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (heq : deriv H =ᶠ[𝓝 (1 : ℂ)] H * G)
    (hzeros : ∀ s : ℂ, Neoplatonic.CriticalZero s →
      H ((s - (1 / 2 : ℂ)) ^ 2) = 0) :
    RiemannHypothesis := by
  intro s hz ht hp
  have hzero := hzeros s ⟨hz, ht, hp⟩
  have hnot : (s - (1 / 2 : ℂ)) ^ 2 ∉ Complex.slitPlane := by
    intro hmem
    exact slit_zero_free_of_extension hH h1 hG heq _ hmem hzero
  have hreal := re_zero_of_square_outside_slit _ hnot
  have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
  rw [Complex.sub_re, hhalf] at hreal
  linarith

#print axioms slit_star
#print axioms slit_preconnected
#print axioms finite_order
#print axioms no_zero_of_logderivative_germ
#print axioms slit_zero_free_of_extension
#print axioms re_zero_of_square_outside_slit
#print axioms rh_of_slit_logderivative

end GrammyAndPrimes.AnalyticLogos

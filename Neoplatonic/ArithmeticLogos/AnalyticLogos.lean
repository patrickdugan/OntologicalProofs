import Neoplatonic.RH
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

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
theorem slit_star : StarConvex ℝ (1 : ℂ) Complex.slitPlane :=
  Complex.starConvex_one_slitPlane

theorem slit_preconnected : IsPreconnected Complex.slitPlane :=
  (slit_star.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected

/-- A genuine zero of a nonzero entire function has finite analytic order. -/
theorem finite_order {H : ℂ → ℂ}
    (hH : ∀ z, AnalyticAt ℂ H z) (h1 : H 1 ≠ 0) (z : ℂ) :
    analyticOrderAt H z ≠ ⊤ := by
  intro htop
  have heq : H = 0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hH).mp htop
  apply h1
  exact congrFun heq 1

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
    exact le_add_of_nonneg_right (by exact bot_le)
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


/-!
# GAP-DEC-06: fix the actual arithmetic germ before choosing a representation

The function below is the classical xi written using Mathlib's pole-removed
completed zeta. It is definitionally the formula used by the pinned
Schoenfeld library, but this section only needs Mathlib. In particular the
coefficient sequence is no longer an arbitrary analytic F supplied by a
caller. The proof of a complex spectral realization with these moments
remains separate.
-/

namespace GrammyAndPrimes.ExactXiState
open Complex Filter Set
open scoped Topology ArithmeticFunction LSeries.notation

noncomputable def xi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

theorem xi_entire : Differentiable ℂ xi := by
  exact (((differentiable_id.mul (differentiable_id.sub
    (differentiable_const (1 : ℂ)))).mul differentiable_completedZeta₀).add
    (differentiable_const (1 : ℂ))).div_const 2

theorem xi_analytic (s : ℂ) : AnalyticAt ℂ xi s :=
  ((analyticOnNhd_univ_iff_differentiable).mpr xi_entire) s (mem_univ s)

theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

theorem xi_symm (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xi_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [xi, completedRiemannZeta_eq]
  have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp [hs0, hs']
  ring

theorem xi_right_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · rw [xi_one]; norm_num
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hζ := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero h0] at hζ
  have hΛ : completedRiemannZeta s ≠ 0 := by
    intro h
    exact hζ (by rw [h, zero_div])
  rw [xi_completed h0 h1]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hΛ)
    two_ne_zero

theorem xi_critical_zero (s : ℂ) (hs : Neoplatonic.CriticalZero s) :
    xi s = 0 := by
  obtain ⟨hz, ht, hp⟩ := hs
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hg : Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => exact h0 (by simpa using hn)
    | succ n =>
      apply ht
      refine ⟨n, ?_⟩
      rw [hn, Nat.cast_succ]
      ring
  rw [riemannZeta_def_of_ne_zero h0] at hz
  have hΛ : completedRiemannZeta s = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hg
  rw [xi_completed h0 hp, hΛ]
  ring

/-- The arithmetic coordinate and the unnormalized moment germ. -/
noncomputable def point (w : ℂ) : ℂ := 1 / 2 + Complex.sqrt (1 - w)

noncomputable def germ (w : ℂ) : ℂ :=
  (deriv xi (point w) / xi (point w)) / (2 * Complex.sqrt (1 - w))

theorem point_zero : point 0 = 3 / 2 := by norm_num [point]

theorem sqrt_analytic_slit {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.sqrt v :=
  (analyticOnNhd_iff_differentiableOn Complex.isOpen_slitPlane).mpr
    Complex.differentiableOn_sqrt v hv

theorem point_analytic : AnalyticAt ℂ point 0 := by
  have ha : AnalyticAt ℂ (fun w : ℂ => 1 - w) 0 := by fun_prop
  have hb : AnalyticAt ℂ Complex.sqrt ((fun w : ℂ => 1 - w) 0) := by
    simpa using sqrt_analytic_slit Complex.one_mem_slitPlane
  exact analyticAt_const.add (hb.comp ha)

theorem germ_analytic : AnalyticAt ℂ germ 0 := by
  have h1 : xi (point 0) ≠ 0 := by
    rw [point_zero]
    apply xi_right_ne_zero
    norm_num
  have h2 : (2 * Complex.sqrt (1 - (0 : ℂ))) ≠ 0 := by norm_num
  have ha : AnalyticAt ℂ (fun w : ℂ => Complex.sqrt (1 - w)) 0 := by
    have hf : AnalyticAt ℂ (fun w : ℂ => 1 - w) 0 := by fun_prop
    have hg : AnalyticAt ℂ Complex.sqrt ((fun w : ℂ => 1 - w) 0) := by
      simpa using sqrt_analytic_slit Complex.one_mem_slitPlane
    exact hg.comp hf
  have hn : AnalyticAt ℂ (fun w => deriv xi (point w)) 0 :=
    (xi_analytic (point 0)).deriv.comp point_analytic
  have hd : AnalyticAt ℂ (fun w => xi (point w)) 0 :=
    (xi_analytic (point 0)).comp point_analytic
  have hden : AnalyticAt ℂ (fun w : ℂ => 2 * Complex.sqrt (1 - w)) 0 :=
    analyticAt_const.mul ha
  exact (hn.div hd h1).div hden h2

/-- The chosen all-order coefficients are canonical: any other power
series at zero is equal by the one-variable uniqueness theorem. -/
noncomputable def arithmeticSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  Classical.choose germ_analytic

theorem arithmeticSeries_valid :
    HasFPowerSeriesAt germ arithmeticSeries 0 :=
  Classical.choose_spec germ_analytic

noncomputable def rawMoment (n : ℕ) : ℂ :=
  arithmeticSeries n (fun _ => 1)

theorem arithmeticSeries_unique (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (h : HasFPowerSeriesAt germ p 0) : p = arithmeticSeries :=
  h.eq_formalMultilinearSeries arithmeticSeries_valid

/-- Fixed prime-side archimedean factor; leave its derivative explicit
rather than requiring a separate digamma simplification. -/
noncomputable def arch (s : ℂ) : ℂ := s * (s - 1) * Gammaℝ s / 2

theorem arch_ne_zero {s : ℂ} (hs : 1 < s.re) : arch s ≠ 0 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hg := Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hg)
    two_ne_zero

theorem arch_differentiable {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ arch s := by
  have hg := Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have hd : DifferentiableAt ℂ Gammaℝ s := by
    have he : (fun z : ℂ => (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by
      funext z
      change ((Gammaℝ z)⁻¹)⁻¹ = Gammaℝ z
      exact inv_inv _
    rw [← he]
    exact (differentiable_Gammaℝ_inv s).inv (inv_ne_zero hg)
  exact (((differentiableAt_id.mul
    (differentiableAt_id.sub_const (1 : ℂ))).mul hd).div_const 2)

theorem xi_factor {s : ℂ} (hs : 1 < s.re) :
    xi s = arch s * riemannZeta s := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hg := Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith)
  rw [xi_completed h0 h1, riemannZeta_def_of_ne_zero h0, arch]
  field_simp
  <;> ring

/-- A genuine Mathlib Dirichlet-series identity for the xi logarithmic
derivative, valid on the absolutely convergent prime-side half-plane. -/
theorem xi_log_prime {s : ℂ} (hs : 1 < s.re) :
    deriv xi s / xi s = deriv arch s / arch s - L ↗Λ s := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs
  have ha := arch_ne_zero hs
  have hloc : xi =ᶠ[𝓝 s] (fun z => arch z * riemannZeta z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact xi_factor hz
  have hd := ((arch_differentiable hs).hasDerivAt.mul
    (differentiableAt_riemannZeta h1).hasDerivAt).deriv
  rw [hloc.deriv_eq]
  change deriv (arch * riemannZeta) s / xi s = _
  rw [hd, xi_factor hs,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  field_simp
  <;> ring

noncomputable def primeGerm (w : ℂ) : ℂ :=
  (deriv arch (point w) / arch (point w) - L ↗Λ (point w)) /
    (2 * Complex.sqrt (1 - w))

theorem germ_prime_identity : germ =ᶠ[𝓝 (0 : ℂ)] primeGerm := by
  have hbase : point 0 ∈ {s : ℂ | 1 < s.re} := by
    rw [point_zero]
    norm_num
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), point w ∈ {s : ℂ | 1 < s.re} :=
    point_analytic.continuousAt.tendsto.eventually
      ((isOpen_lt continuous_const continuous_re).mem_nhds hbase)
  filter_upwards [hnear] with w hw
  unfold germ primeGerm
  rw [xi_log_prime hw]

theorem primeSeries_valid : HasFPowerSeriesAt primeGerm arithmeticSeries 0 :=
  arithmeticSeries_valid.congr germ_prime_identity

/-- The branch of sqrt is fixed near 3/2, giving the required xi identity
without assuming a global entire squared-coordinate function. -/
theorem germ_xi_identity : deriv xi =ᶠ[𝓝 (3 / 2 : ℂ)]
    (fun s => xi s * (2 * (s - (1 / 2 : ℂ)) *
      germ (1 - (s - (1 / 2 : ℂ)) ^ 2))) := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} :=
    isOpen_lt continuous_const continuous_re
  have hbase : (3 / 2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  filter_upwards [hopen.mem_nhds hbase] with s hs
  have hs' : 1 < s.re := hs
  have hu : 0 < (s - (1 / 2 : ℂ)).re := by
    simp [Complex.sub_re]
    linarith
  have he : Complex.sqrt (1 - (1 - (s - (1 / 2 : ℂ)) ^ 2)) =
      s - (1 / 2 : ℂ) := by
    rw [sub_sub_cancel, Complex.sqrt]
    exact Complex.sq_cpow_two_inv hu
  have hp : point (1 - (s - (1 / 2 : ℂ)) ^ 2) = s := by
    unfold point
    rw [he]
    ring
  have hn : s - (1 / 2 : ℂ) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hu
    exact (lt_irrefl _ hu)
  have hx := xi_right_ne_zero hs'.le
  unfold germ
  rw [he, hp]
  have hden : 2 * (s - (1 / 2 : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hn
  calc
    deriv xi s = (deriv xi s / xi s) * xi s := (div_mul_cancel₀ _ hx).symm
    _ = xi s * (((deriv xi s / xi s) / (2 * (s - (1 / 2 : ℂ)))) *
        (2 * (s - (1 / 2 : ℂ)))) := by
      rw [div_mul_cancel₀ _ hden, mul_comm (xi s)]
    _ = _ := by ring

/-- Explicitly fixing the entire xi function and its local prime-defined
germ removes the arbitrary-F hypothesis from the analytic converse. -/
theorem rh_of_prime_germ_extension (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hmatch : germ =ᶠ[𝓝 (0 : ℂ)] (fun w => G (1 - w))) :
    RiemannHypothesis := by
  let U : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re}
  let W : ℂ → ℂ := fun s => 1 - (s - (1 / 2 : ℂ)) ^ 2
  let J : ℂ → ℂ := fun s => 2 * (s - (1 / 2 : ℂ)) *
    G ((s - (1 / 2 : ℂ)) ^ 2)
  have hw : Continuous W := by dsimp [W]; fun_prop
  have hw0 : W (3 / 2 : ℂ) = 0 := by norm_num [W]
  have hwt : Tendsto W (𝓝 (3 / 2 : ℂ)) (𝓝 (0 : ℂ)) := by
    have ht : Tendsto W (𝓝 (3 / 2 : ℂ)) (𝓝 (W (3 / 2 : ℂ))) :=
      hw.continuousAt.tendsto
    rwa [hw0] at ht
  have hloc : deriv xi =ᶠ[𝓝 (3 / 2 : ℂ)] xi * J := by
    filter_upwards [germ_xi_identity, hmatch.comp_tendsto hwt] with s hs hm
    change germ (W s) = G (1 - W s) at hm
    have hW : 1 - W s = (s - (1 / 2 : ℂ)) ^ 2 := by simp [W]
    rw [hW] at hm
    change deriv xi s = xi s * J s
    dsimp [J]
    change deriv xi s = xi s * (2 * (s - (1 / 2 : ℂ)) *
      germ (W s)) at hs
    rw [hm] at hs
    exact hs
  have hJ : AnalyticOnNhd ℂ J U := by
    intro s hs
    have hs' : (1 / 2 : ℝ) < s.re := hs
    have hmem : (s - (1 / 2 : ℂ)) ^ 2 ∈ Complex.slitPlane := by
      by_contra h
      have hr := GrammyAndPrimes.AnalyticLogos.re_zero_of_square_outside_slit _ h
      simp [Complex.sub_re] at hr
      linarith
    have hf : AnalyticAt ℂ (fun z : ℂ => (z - (1 / 2 : ℂ)) ^ 2) s := by
      fun_prop
    have hg : AnalyticAt ℂ (fun z : ℂ => G ((z - (1 / 2 : ℂ)) ^ 2)) s :=
      (hG _ hmem).comp (f := fun z : ℂ => (z - (1 / 2 : ℂ)) ^ 2) hf
    have hlin : AnalyticAt ℂ (fun z : ℂ => 2 * (z - (1 / 2 : ℂ))) s := by
      fun_prop
    exact hlin.mul hg
  have hd : AnalyticOnNhd ℂ (deriv xi) U := fun s _ => (xi_analytic s).deriv
  have hp : AnalyticOnNhd ℂ (xi * J) U :=
    (show AnalyticOnNhd ℂ xi U from fun s _ => xi_analytic s).mul hJ
  have hbase : (3 / 2 : ℂ) ∈ U := by norm_num [U]
  have hU : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hall := hd.eqOn_of_preconnected_of_eventuallyEq hp hU hbase hloc
  have hnz : ∀ s ∈ U, xi s ≠ 0 := by
    intro s hs
    have h1 : xi 1 ≠ 0 := by rw [xi_one]; norm_num
    exact GrammyAndPrimes.AnalyticLogos.no_zero_of_logderivative_germ
      (xi_analytic s) (hJ s hs)
      (GrammyAndPrimes.AnalyticLogos.finite_order xi_analytic h1 s)
      (eventually_of_mem (hopen.mem_nhds hs) hall)
  intro s hz ht hpole
  have hx := xi_critical_zero s ⟨hz, ht, hpole⟩
  by_contra hre
  rcases lt_or_gt_of_ne hre with h | h
  · have hs : (1 - s : ℂ) ∈ U := by
      change (1 / 2 : ℝ) < (1 - s).re
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact hnz _ hs (by rw [xi_symm, hx])
  · exact hnz s h hx

/-- Under RH the actual entire xi has no zeros away from the line.
This direction needs no assumed zero correspondence. -/
theorem xi_zero_line_of_rh (hRH : RiemannHypothesis) {s : ℂ}
    (hs : xi s = 0) : s.re = 1 / 2 := by
  have hlt : s.re < 1 := by
    by_contra hn
    exact xi_right_ne_zero (le_of_not_gt hn) hs
  have hpos : 0 < s.re := by
    by_contra hn
    have h1 : 1 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [le_of_not_gt hn]
    exact xi_right_ne_zero h1 (by rw [xi_symm, hs])
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hpos
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hlt
  have hprod : s * (s - 1) * completedRiemannZeta s = 0 := by
    rw [xi_completed h0 h1] at hs
    exact (div_eq_zero_iff.mp hs).resolve_right two_ne_zero
  have hΛ := (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  apply hRH s
  · rw [riemannZeta_def_of_ne_zero h0, hΛ, zero_div]
  · rintro ⟨n, rfl⟩
    have hneg : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [hneg] at hpos
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact h1

theorem sqrt_re_positive {v : ℂ} (hv : v ∈ Complex.slitPlane) :
    0 < (Complex.sqrt v).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  apply Real.sqrt_pos.2
  rcases Complex.mem_slitPlane_iff.mp hv with h | h
  · linarith [norm_nonneg v]
  · have hn := Complex.abs_re_lt_norm.mpr h
    have hneg : -v.re ≤ |v.re| := neg_le_abs _
    linarith

/-- The genuine arithmetic germ itself extends to the slit plane under RH. -/
theorem prime_germ_extension_of_rh (hRH : RiemannHypothesis) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Complex.slitPlane ∧
      germ =ᶠ[𝓝 (0 : ℂ)] (fun w => G (1 - w)) := by
  let G : ℂ → ℂ := fun v =>
    (deriv xi (1 / 2 + Complex.sqrt v) / xi (1 / 2 + Complex.sqrt v)) /
      (2 * Complex.sqrt v)
  refine ⟨G, ?_, ?_⟩
  · intro v hv
    have hpos := sqrt_re_positive hv
    have hs : (1 / 2 : ℝ) < ((1 / 2 : ℂ) + Complex.sqrt v).re := by
      simp [Complex.add_re]
      linarith
    have hn : xi ((1 / 2 : ℂ) + Complex.sqrt v) ≠ 0 := by
      intro h
      exact (ne_of_gt hs) (xi_zero_line_of_rh hRH h)
    have hden : 2 * Complex.sqrt v ≠ 0 := by
      apply mul_ne_zero two_ne_zero
      intro h
      rw [h, Complex.zero_re] at hpos
      exact lt_irrefl _ hpos
    have hsqrt := sqrt_analytic_slit hv
    have hpoint : AnalyticAt ℂ (fun z : ℂ => 1 / 2 + Complex.sqrt z) v :=
      analyticAt_const.add hsqrt
    have hnum : AnalyticAt ℂ (fun z => deriv xi (1 / 2 + Complex.sqrt z)) v :=
      (xi_analytic ((1 / 2 : ℂ) + Complex.sqrt v)).deriv.comp
        (f := fun z : ℂ => 1 / 2 + Complex.sqrt z) hpoint
    have hdiv : AnalyticAt ℂ (fun z => xi (1 / 2 + Complex.sqrt z)) v :=
      (xi_analytic ((1 / 2 : ℂ) + Complex.sqrt v)).comp
        (f := fun z : ℂ => 1 / 2 + Complex.sqrt z) hpoint
    have hdena : AnalyticAt ℂ (fun z : ℂ => 2 * Complex.sqrt z) v :=
      analyticAt_const.mul hsqrt
    exact (hnum.div hdiv hn).div hdena hden
  · exact Filter.Eventually.of_forall (fun w => by rfl)

theorem rh_iff_prime_germ_extension :
    RiemannHypothesis ↔
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Complex.slitPlane ∧
        germ =ᶠ[𝓝 (0 : ℂ)] (fun w => G (1 - w)) :=
  ⟨prime_germ_extension_of_rh, fun ⟨G, hG, hm⟩ =>
    rh_of_prime_germ_extension G hG hm⟩

/-- A candidate's all-order moments are now compared to a fixed sequence,
not to the coefficients of an arbitrary caller-supplied function. -/
theorem rh_of_exact_moment_extension (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt (fun w => G (1 - w)) p 0)
    (hc : ∀ n, p n (fun _ => 1) = rawMoment n) :
    RiemannHypothesis := by
  have he : p = arithmeticSeries := by
    funext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p n),
      ← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (arithmeticSeries n),
      hc]
    rfl
  have hsub := arithmeticSeries_valid.sub hp
  rw [he, sub_self] at hsub
  apply rh_of_prime_germ_extension G hG
  filter_upwards [hsub.eventually_eq_zero] with z hz
  exact sub_eq_zero.mp hz

#print axioms xi_zero_line_of_rh
#print axioms sqrt_re_positive
#print axioms prime_germ_extension_of_rh
#print axioms rh_iff_prime_germ_extension
#print axioms rh_of_exact_moment_extension

#print axioms xi_entire
#print axioms xi_symm
#print axioms xi_completed
#print axioms xi_critical_zero
#print axioms germ_analytic
#print axioms arithmeticSeries_valid
#print axioms arithmeticSeries_unique
#print axioms xi_log_prime
#print axioms germ_prime_identity
#print axioms primeSeries_valid
#print axioms germ_xi_identity
#print axioms rh_of_prime_germ_extension

end GrammyAndPrimes.ExactXiState


/-! # GAP-DEC-07: actual xi and reflected Hadamard sum.

The explicit Hadamard hypothesis below matches the pinned upstream
hasSum_hadamard_riemannXi statement (with its constant C). The theorem
does not assume RH to obtain the reflected sum or positive normalization
of its real part. Nonemptiness of the zero set is a separate input.
-/

namespace GrammyAndPrimes.ExactXiState
open Complex Filter Set
open scoped Topology

abbrev XiZero := {s : ℂ // xi s = 0}

def multiplicity (ρ : XiZero) : ℕ := analyticOrderNatAt xi ρ.1

theorem xi_zero_strip (ρ : XiZero) : 0 < ρ.1.re ∧ ρ.1.re < 1 := by
  constructor
  · by_contra hn
    have hs : 1 ≤ (1 - ρ.1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [le_of_not_gt hn]
    exact xi_right_ne_zero hs (by rw [xi_symm, ρ.2])
  · by_contra hn
    exact xi_right_ne_zero (le_of_not_gt hn) ρ.2

theorem multiplicity_pos (ρ : XiZero) : 0 < multiplicity ρ := by
  unfold multiplicity analyticOrderNatAt
  apply ENat.toNat_pos
  · exact (xi_analytic ρ.1).analyticOrderAt_ne_zero.mpr ρ.2
  · apply GrammyAndPrimes.AnalyticLogos.finite_order xi_analytic
    rw [xi_one]
    norm_num

theorem xi_deriv_reflect (s : ℂ) : deriv xi (1-s) = -deriv xi s := by
  have h : HasDerivAt (fun z : ℂ => 1-z) (-1) s := by
    have h := (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)
    change HasDerivAt (fun z : ℂ => 1-z) (0-1) s at h
    simpa only [zero_sub] using h
  have hd := ((xi_entire (1-s)).hasDerivAt.comp s h).deriv
  have he : (fun z : ℂ => xi (1-z)) = xi := funext xi_symm
  change deriv (fun z : ℂ => xi (1-z)) s = deriv xi (1-s) * (-1) at hd
  rw [he] at hd
  linear_combination hd

/-- The exact interface to the upstream genus-one Hadamard theorem.
C cancels when the identity is compared at s and 1-s. -/
def HadamardContract (C : ℂ) : Prop :=
  ∀ s : ℂ, xi s ≠ 0 →
    HasSum (fun ρ : XiZero => (multiplicity ρ : ℂ) *
      (1/(s-ρ.1) + 1/ρ.1)) (deriv xi s / xi s + C)

theorem reflected_hadamard {C : ℂ} (hh : HadamardContract C)
    (s : ℂ) (hs : xi s ≠ 0) :
    HasSum (fun ρ : XiZero => (multiplicity ρ : ℂ) *
      (1/(s-ρ.1) - 1/(1-s-ρ.1))) (2 * (deriv xi s / xi s)) := by
  have hs' : xi (1-s) ≠ 0 := by rwa [xi_symm]
  have h := (hh s hs).sub (hh (1-s) hs')
  rw [xi_symm, xi_deriv_reflect] at h
  convert h using 1
  · funext ρ
    ring
  · ring

theorem raw_zero_is_germ : rawMoment 0 = germ 0 :=
  arithmeticSeries_valid.coeff_zero _

theorem raw_zero_value : rawMoment 0 = (deriv xi (3/2) / xi (3/2)) / 2 := by
  rw [raw_zero_is_germ]
  simp [germ, point_zero]

private theorem inv_re_pos (z : ℂ) (h : 0 < z.re) : 0 < (1/z).re := by
  rw [one_div, Complex.inv_re]
  apply div_pos h
  apply Complex.normSq_pos.mpr
  intro he
  rw [he, Complex.zero_re] at h
  exact lt_irrefl _ h

private theorem inv_re_neg (z : ℂ) (h : z.re < 0) : (1/z).re < 0 := by
  rw [one_div, Complex.inv_re]
  apply div_neg_of_neg_of_pos h
  apply Complex.normSq_pos.mpr
  intro he
  rw [he, Complex.zero_re] at h
  exact lt_irrefl _ h

/-- Every zero, even an off-line zero, contributes strictly positive
real mass to the reflected sum at 3/2. -/
theorem reflected_mass_term_pos (ρ : XiZero) :
    0 < ((multiplicity ρ : ℂ) *
      (1/((3/2 : ℂ)-ρ.1) - 1/((1-(3/2 : ℂ))-ρ.1))).re := by
  obtain ⟨hlo, hhi⟩ := xi_zero_strip ρ
  have hp : 0 < ((3/2 : ℂ)-ρ.1).re := by
    simp only [Complex.sub_re]
    norm_num
    linarith
  have hn : (((1-(3/2 : ℂ))-ρ.1)).re < 0 := by
    simp only [Complex.sub_re, Complex.one_re]
    norm_num
    linarith
  have ha := inv_re_pos _ hp
  have hb := inv_re_neg _ hn
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.sub_re]
  exact mul_pos (by exact_mod_cast multiplicity_pos ρ) (by linarith)

theorem reflected_normalizer_hasSum {C : ℂ} (hh : HadamardContract C) :
    HasSum (fun ρ : XiZero => ((multiplicity ρ : ℂ) *
      (1/((3/2 : ℂ)-ρ.1) - 1/((1-(3/2 : ℂ))-ρ.1))) / 4)
      (rawMoment 0) := by
  have hs : xi (3/2 : ℂ) ≠ 0 := xi_right_ne_zero (by norm_num)
  have h := (reflected_hadamard hh _ hs).div_const 4
  rw [raw_zero_value]
  convert h using 1 <;> ring

theorem normalizer_re_positive {C : ℂ} (hh : HadamardContract C)
    (hne : Nonempty XiZero) : 0 < (rawMoment 0).re := by
  obtain ⟨ρ₀⟩ := hne
  have h := Complex.hasSum_re (reflected_normalizer_hasSum hh)
  have hpos (ρ : XiZero) :
      0 < (((multiplicity ρ : ℂ) *
        (1/((3/2 : ℂ)-ρ.1) - 1/((1-(3/2 : ℂ))-ρ.1))) / 4).re := by
    have he (z : ℂ) : (z / (4 : ℂ)).re = z.re / 4 := by
      rw [div_eq_mul_inv, Complex.mul_re]
      norm_num
      <;> ring
    rw [he]
    exact div_pos (reflected_mass_term_pos ρ) (by norm_num)
  have hp := h.summable.tsum_pos (fun ρ => (hpos ρ).le) ρ₀ (hpos ρ₀)
  simpa only [h.tsum_eq] using hp

def ordinateNode (ρ : XiZero) : ℝ := (1 + ρ.1.im^2)⁻¹
def ordinateWeight (ρ : XiZero) : ℝ := (multiplicity ρ : ℝ) * ordinateNode ρ / 2

theorem ordinateNode_pos (ρ : XiZero) : 0 < ordinateNode ρ := by
  unfold ordinateNode
  positivity

theorem ordinateNode_le_one (ρ : XiZero) : ordinateNode ρ ≤ 1 := by
  unfold ordinateNode
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ρ.1.im])

theorem ordinateWeight_pos (ρ : XiZero) : 0 < ordinateWeight ρ := by
  unfold ordinateWeight
  exact div_pos (mul_pos (by exact_mod_cast multiplicity_pos ρ) (ordinateNode_pos ρ))
    (by norm_num)

/-- On RH, the reflected sum at 3/2 becomes a genuine positive atomic
measure, with all zeros counted by their actual multiplicity. -/
theorem reflected_term_of_rh (hRH : RiemannHypothesis) (ρ : XiZero) :
    ((multiplicity ρ : ℂ) *
      (1/((3/2 : ℂ)-ρ.1) - 1/((1-(3/2 : ℂ))-ρ.1))) / 4 =
      (ordinateWeight ρ : ℂ) := by
  have hre := xi_zero_line_of_rh hRH ρ.2
  let y : ℝ := ρ.1.im
  have hr : ρ.1 = (1/2 : ℂ) + Complex.I * (y : ℂ) := by
    apply Complex.ext <;> simp [hre, y]
  have ha : (1 : ℂ) - Complex.I * (y : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
  have hb : (-1 : ℂ) - Complex.I * (y : ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
  have hd : (1 : ℂ) + (y : ℂ)^2 ≠ 0 := by
    have h : (0 : ℝ) < 1 + y^2 := by positivity
    exact_mod_cast h.ne'
  have hp : ((1 : ℂ) - Complex.I * (y : ℂ)) *
      ((-1 : ℂ) - Complex.I * (y : ℂ)) = -(1+(y : ℂ)^2) := by
    calc
      _ = -1 + Complex.I^2 * (y : ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hdiff : 1/((1 : ℂ) - Complex.I * (y : ℂ)) -
      1/((-1 : ℂ) - Complex.I * (y : ℂ)) = 2/(1+(y : ℂ)^2) := by
    calc
      _ = (-2 : ℂ) / (((1 : ℂ) - Complex.I * (y : ℂ)) *
        ((-1 : ℂ) - Complex.I * (y : ℂ))) := by
        field_simp [ha, hb] <;> ring
      _ = _ := by rw [hp, div_neg, neg_div, neg_neg]
  have h1 : (3/2 : ℂ) - ρ.1 = 1 - Complex.I * (y : ℂ) := by rw [hr]; ring
  have h2 : (1-(3/2 : ℂ)) - ρ.1 = -1 - Complex.I * (y : ℂ) := by rw [hr]; ring
  rw [h1, h2, hdiff]
  unfold ordinateWeight ordinateNode
  push_cast
  change (multiplicity ρ : ℂ) * (2/(1+(y : ℂ)^2)) / 4 =
    (multiplicity ρ : ℂ) * (1+(y : ℂ)^2)⁻¹ / 2
  ring

theorem normalizer_atoms_of_rh {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) :
    HasSum (fun ρ : XiZero => (ordinateWeight ρ : ℂ)) (rawMoment 0) := by
  apply (reflected_normalizer_hasSum hh).congr_fun
  exact fun ρ => (reflected_term_of_rh hRH ρ).symm

theorem normalizer_real_of_rh {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) : (rawMoment 0).im = 0 := by
  have h := Complex.hasSum_im (normalizer_atoms_of_rh hh hRH)
  simpa using h.tsum_eq.symm

theorem ordinate_weights_summable {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) : Summable ordinateWeight :=
  Complex.summable_ofReal.mp (normalizer_atoms_of_rh hh hRH).summable

#print axioms xi_zero_strip
#print axioms multiplicity_pos
#print axioms xi_deriv_reflect
#print axioms reflected_hadamard
#print axioms raw_zero_value
#print axioms reflected_mass_term_pos
#print axioms normalizer_re_positive
#print axioms reflected_term_of_rh
#print axioms normalizer_atoms_of_rh
#print axioms normalizer_real_of_rh
#print axioms ordinate_weights_summable

end GrammyAndPrimes.ExactXiState


namespace GrammyAndPrimes.ExactXiState
open Complex Filter Set
open scoped Topology

/-- Exact cancellation of the genus-one subtraction terms under
reflection. The factor of one half counts the full xi zero set. -/
theorem reflected_kernel (u z : ℂ) (hu : u ≠ 0)
    (ha : u-z ≠ 0) (hb : -u-z ≠ 0) :
    (1/(u-z) - 1/(-u-z)) / (4*u) = 1/(2*(u^2-z^2)) := by
  have hp : (u-z)*(-u-z) = -(u^2-z^2) := by ring
  have hd : u^2-z^2 ≠ 0 := by
    intro he
    rw [he, neg_zero] at hp
    exact mul_ne_zero ha hb hp
  have hdiff : 1/(u-z) - 1/(-u-z) = (-2*u)/((u-z)*(-u-z)) := by
    field_simp [ha, hb] <;> ring
  rw [hdiff, hp]
  field_simp [hu, hd] <;> ring

/-- The actual prime germ is the centered-square resolvent of ALL xi
zeros, before RH is imposed. Only the precise upstream Hadamard sum
is supplied as an external analytic premise. -/
theorem germ_hasSum_centered {C : ℂ} (hh : HadamardContract C)
    {w : ℂ} (hs : xi (point w) ≠ 0) (hu0 : Complex.sqrt (1-w) ≠ 0) :
    HasSum (fun ρ : XiZero => (multiplicity ρ : ℂ) /
      (2*(1-w-(ρ.1-(1/2 : ℂ))^2))) (germ w) := by
  let u : ℂ := Complex.sqrt (1-w)
  have hu : u ≠ 0 := hu0
  have hu2 : u^2 = 1-w := by
    simp [u, Complex.sqrt]
  have hpt : point w = 1/2 + u := rfl
  have hsr : xi (1-point w) ≠ 0 := by rwa [xi_symm]
  have h := (reflected_hadamard hh (point w) hs).div_const (4*u)
  convert h using 1
  · funext ρ
    let z : ℂ := ρ.1-(1/2 : ℂ)
    have e1 : point w - ρ.1 = u-z := by rw [hpt]; dsimp [z]; ring
    have e2 : 1-point w-ρ.1 = -u-z := by rw [hpt]; dsimp [z]; ring
    have ha : u-z ≠ 0 := by
      rw [← e1]
      exact sub_ne_zero.mpr (fun he => hs (he.symm ▸ ρ.2))
    have hb : -u-z ≠ 0 := by
      rw [← e2]
      exact sub_ne_zero.mpr (fun he => hsr (he.symm ▸ ρ.2))
    rw [e1, e2]
    change (multiplicity ρ : ℂ) / (2*(1-w-z^2)) =
      (multiplicity ρ : ℂ) * (1/(u-z) - 1/(-u-z)) / (4*u)
    rw [mul_div_assoc, reflected_kernel u z hu ha hb, hu2]
    ring
  · change germ w = (2 * (deriv xi (point w) / xi (point w))) / (4*u)
    unfold germ
    change (deriv xi (point w) / xi (point w)) / (2*u) =
      (2*(deriv xi (point w) / xi (point w))) / (4*u)
    field_simp [hu] <;> ring

theorem germ_hasSum_centered_near_zero {C : ℂ} (hh : HadamardContract C) :
    ∀ᶠ w in 𝓝 (0 : ℂ), HasSum (fun ρ : XiZero => (multiplicity ρ : ℂ) /
      (2*(1-w-(ρ.1-(1/2 : ℂ))^2))) (germ w) := by
  have hb : point 0 ∈ {s : ℂ | 1 < s.re} := by rw [point_zero]; norm_num
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), point w ∈ {s : ℂ | 1 < s.re} :=
    point_analytic.continuousAt.tendsto.eventually
      ((isOpen_lt continuous_const continuous_re).mem_nhds hb)
  have hv : ∀ᶠ w in 𝓝 (0 : ℂ), 1-w ∈ Complex.slitPlane := by
    have hc : Continuous (fun w : ℂ => 1-w) := by fun_prop
    have ht : Tendsto (fun w : ℂ => 1-w) (𝓝 0) (𝓝 1) := by
      have h := (hc.continuousAt (x := (0 : ℂ))).tendsto
      simpa using h
    exact ht.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  filter_upwards [hnear, hv] with w hw hvw
  have hs : (1 : ℝ) < (point w).re := hw
  have hu : Complex.sqrt (1-w) ≠ 0 := by
    intro h
    have hp := sqrt_re_positive hvw
    rw [h, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  exact germ_hasSum_centered hh (xi_right_ne_zero hs.le) hu

#print axioms reflected_kernel
#print axioms germ_hasSum_centered
#print axioms germ_hasSum_centered_near_zero

end GrammyAndPrimes.ExactXiState


/-! # GAP-DEC-08: absolute double-series extraction.

A fixed norm bound on complex nodes and absolutely summable weights
suffices. No assumption that the nodes are real or on the critical
line is needed. The radius 1/2 is a convenient conservative choice
for xi (the sharper written majorant is 3/4).
-/
namespace GrammyAndPrimes.AtomicSeries
open Filter Set
open scoped Topology NNReal ENNReal

variable {ι : Type*}

def powerCoeff (a t : ι → ℂ) (n : ℕ) : ℂ :=
  ∑' i, a i * t i ^ n

def powerSeries (a t : ι → ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (powerCoeff a t n)

def resolvent (a t : ι → ℂ) (w : ℂ) : ℂ :=
  ∑' i, a i / (1 - w * t i)

theorem powerCoeff_norm_bound (a t : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (ht : ∀ i, ‖t i‖ ≤ 2) (n : ℕ) :
    ‖powerCoeff a t n‖ ≤ (∑' i, ‖a i‖) * (2 : ℝ)^n := by
  apply tsum_of_norm_bounded (ha.hasSum.mul_right ((2 : ℝ)^n))
  intro i
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (ht i) _) (norm_nonneg _)

/-- This is the coefficient interchange, with an actual convergence
majorant for the product-indexed family and Mathlib's Fubini theorem. -/
theorem double_series_identity (a t : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (ht : ∀ i, ‖t i‖ ≤ 2)
    (w : ℂ) (hw : ‖w‖ < 1/2) :
    HasSum (fun n : ℕ => powerCoeff a t n * w^n) (resolvent a t w) := by
  let q : ℝ := 2 * ‖w‖
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hgeo : Summable (fun n : ℕ => q^n) :=
    summable_geometric_of_lt_one hq0 hq1
  have hmajor : Summable (fun x : ι × ℕ => ‖a x.1‖ * q^x.2) :=
    ha.mul_of_nonneg hgeo (fun _ => norm_nonneg _) (fun _ => pow_nonneg hq0 _)
  let f : ι → ℕ → ℂ := fun i n => a i * (w*t i)^n
  have hs : Summable (Function.uncurry f) := by
    apply Summable.of_norm_bounded hmajor
    intro x
    change ‖a x.1 * (w*t x.1)^x.2‖ ≤ ‖a x.1‖ * q^x.2
    rw [norm_mul, norm_pow, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    dsimp [q]
    nlinarith [mul_le_mul_of_nonneg_left (ht x.1) (norm_nonneg w)]
  have hrow (i : ι) : (∑' n, f i n) = a i / (1 - w*t i) := by
    have hb : ‖w*t i‖ < 1 := by
      rw [norm_mul]
      calc
        ‖w‖ * ‖t i‖ ≤ q := by
          dsimp [q]
          nlinarith [mul_le_mul_of_nonneg_left (ht i) (norm_nonneg w)]
        _ < 1 := hq1
    have h := (hasSum_geometric_of_norm_lt_one hb).mul_left (a i)
    simpa only [f, div_eq_mul_inv] using h.tsum_eq
  have hcol (n : ℕ) : (∑' i, f i n) = powerCoeff a t n * w^n := by
    unfold powerCoeff
    rw [← tsum_mul_right]
    apply tsum_congr
    intro i
    dsimp [f]
    rw [mul_pow]
    ring
  have hsum : Summable (fun n : ℕ => powerCoeff a t n * w^n) := by
    have h := hs.prod_symm.prod
    exact h.congr (fun n => hcol n)
  apply hsum.hasSum_iff.mpr
  calc
    (∑' n : ℕ, powerCoeff a t n * w^n) = ∑' n : ℕ, ∑' i, f i n :=
      tsum_congr (fun n => (hcol n).symm)
    _ = ∑' i, ∑' n : ℕ, f i n := hs.tsum_comm
    _ = resolvent a t w := tsum_congr hrow

theorem resolvent_powerSeries (a t : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (ht : ∀ i, ‖t i‖ ≤ 2) :
    HasFPowerSeriesAt (resolvent a t) (powerSeries a t) 0 := by
  let r : ℝ≥0 := 1/2
  refine ⟨(r : ℝ≥0∞), ?_⟩
  refine {
    r_le := ?_
    r_pos := by norm_num [r]
    hasSum := ?_
  }
  · apply (powerSeries a t).le_radius_of_bound (∑' i, ‖a i‖)
    intro n
    change ‖ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (powerCoeff a t n)‖ *
      (r : ℝ)^n ≤ _
    rw [ContinuousMultilinearMap.norm_mkPiRing]
    calc
      _ ≤ ((∑' i, ‖a i‖) * (2 : ℝ)^n) * (r : ℝ)^n :=
        mul_le_mul_of_nonneg_right (powerCoeff_norm_bound a t ha ht n)
          (pow_nonneg r.coe_nonneg _)
      _ = ∑' i, ‖a i‖ := by
        rw [mul_assoc, ← mul_pow]
        have he : (2 : ℝ) * (r : ℝ) = 1 := by norm_num [r]
        rw [he, one_pow, mul_one]
  · intro w hw
    have hn : ‖w‖ < (1/2 : ℝ) := by
      have h := ENNReal.coe_lt_coe.mp (mem_eball_zero_iff.mp hw)
      exact_mod_cast h
    simpa [powerSeries, smul_eq_mul, mul_comm, zero_add] using
      double_series_identity a t ha ht w hn

/-- Matching an actual analytic germ to a summable resolvent identifies
its coefficient at every degree by uniqueness of analytic series. -/
theorem coefficients_of_germ (a t : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (ht : ∀ i, ‖t i‖ ≤ 2)
    (F : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt F p 0)
    (he : F =ᶠ[𝓝 (0 : ℂ)] resolvent a t) (n : ℕ) :
    p n (fun _ => 1) = powerCoeff a t n := by
  have h := hp.eq_formalMultilinearSeries_of_eventually
    (resolvent_powerSeries a t ha ht) he
  rw [h]
  simp [powerSeries]

#print axioms powerCoeff_norm_bound
#print axioms double_series_identity
#print axioms resolvent_powerSeries
#print axioms coefficients_of_germ

end GrammyAndPrimes.AtomicSeries


namespace GrammyAndPrimes.ExactXiState
open Complex Filter Set
open scoped Topology

/-- These are defined without RH. Off-line zeros have complex nodes. -/
def centeredDen (ρ : XiZero) : ℂ := 1-(ρ.1-(1/2 : ℂ))^2
def centeredNode (ρ : XiZero) : ℂ := (centeredDen ρ)⁻¹
def centeredWeight (ρ : XiZero) : ℂ :=
  (multiplicity ρ : ℂ) / (2*centeredDen ρ)

theorem centeredDen_re_bound (ρ : XiZero) :
    (3/4 : ℝ) < (centeredDen ρ).re := by
  obtain ⟨hp, hq⟩ := xi_zero_strip ρ
  have hm : 0 < ρ.1.re * (1-ρ.1.re) := mul_pos hp (by linarith)
  unfold centeredDen
  simp only [pow_two, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.sub_im]
  norm_num
  nlinarith [sq_nonneg ρ.1.im]

theorem centeredDen_ne_zero (ρ : XiZero) : centeredDen ρ ≠ 0 := by
  intro h
  have hp := centeredDen_re_bound ρ
  rw [h, Complex.zero_re] at hp
  norm_num at hp

theorem centeredNode_norm_le (ρ : XiZero) : ‖centeredNode ρ‖ ≤ 2 := by
  have hnorm : (3/4 : ℝ) < ‖centeredDen ρ‖ :=
    (centeredDen_re_bound ρ).trans_le (Complex.re_le_norm _)
  unfold centeredNode
  rw [norm_inv]
  rw [← one_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖centeredDen ρ‖)).mpr
  linarith

/-- Absolute summability follows from the actual centered sum at zero:
the target space is finite-dimensional over the reals. No additional
zero-count estimate is required at this point. -/
theorem centeredWeight_hasSum {C : ℂ} (hh : HadamardContract C) :
    HasSum centeredWeight (rawMoment 0) := by
  have h := (germ_hasSum_centered_near_zero hh).self_of_nhds
  rw [← raw_zero_is_germ] at h
  change HasSum (fun ρ : XiZero => (multiplicity ρ : ℂ) /
    (2*(1-0-(ρ.1-(1/2 : ℂ))^2))) (rawMoment 0) at h
  change HasSum (fun ρ : XiZero => (multiplicity ρ : ℂ) /
    (2*(1-(ρ.1-(1/2 : ℂ))^2))) (rawMoment 0)
  simpa only [sub_zero] using h

theorem centeredWeight_norm_summable {C : ℂ} (hh : HadamardContract C) :
    Summable (fun ρ : XiZero => ‖centeredWeight ρ‖) :=
  summable_norm_iff.mpr (centeredWeight_hasSum hh).summable

theorem centered_resolvent_term (ρ : XiZero) (w : ℂ) :
    centeredWeight ρ / (1-w*centeredNode ρ) =
      (multiplicity ρ : ℂ) / (2*(1-w-(ρ.1-(1/2 : ℂ))^2)) := by
  let d := centeredDen ρ
  have hd : d ≠ 0 := centeredDen_ne_zero ρ
  have he : 1-w-(ρ.1-(1/2 : ℂ))^2 = d-w := by dsimp [d, centeredDen]; ring
  change (multiplicity ρ : ℂ) / (2*d) / (1-w*d⁻¹) = _
  rw [he]
  have hfactor : 1-w*d⁻¹ = (d-w)/d := by
    field_simp [hd] <;> ring
  rw [hfactor]
  by_cases hz : d-w = 0
  · simp [hz]
  · field_simp [hd, hz] <;> ring

theorem germ_centered_resolvent {C : ℂ} (hh : HadamardContract C) :
    germ =ᶠ[𝓝 (0 : ℂ)]
      GrammyAndPrimes.AtomicSeries.resolvent centeredWeight centeredNode := by
  filter_upwards [germ_hasSum_centered_near_zero hh] with w hw
  change germ w = ∑' ρ : XiZero, centeredWeight ρ / (1-w*centeredNode ρ)
  simp_rw [centered_resolvent_term]
  exact hw.tsum_eq.symm

/-- All exact prime-side coefficients, conditional solely on the
specified Hadamard theorem, with no RH or finite cutoff assumption. -/
theorem rawMoment_centered_all {C : ℂ} (hh : HadamardContract C) (n : ℕ) :
    rawMoment n = GrammyAndPrimes.AtomicSeries.powerCoeff centeredWeight centeredNode n :=
  GrammyAndPrimes.AtomicSeries.coefficients_of_germ centeredWeight centeredNode
    (centeredWeight_norm_summable hh) centeredNode_norm_le
    germ arithmeticSeries arithmeticSeries_valid (germ_centered_resolvent hh) n

theorem centeredDen_of_rh (hRH : RiemannHypothesis) (ρ : XiZero) :
    centeredDen ρ = ((1+ρ.1.im^2 : ℝ) : ℂ) := by
  have hre := xi_zero_line_of_rh hRH ρ.2
  have hz : ρ.1-(1/2 : ℂ) = Complex.I*(ρ.1.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, hre]
  unfold centeredDen
  rw [hz, mul_pow, Complex.I_sq]
  push_cast
  ring

theorem centeredNode_of_rh (hRH : RiemannHypothesis) (ρ : XiZero) :
    centeredNode ρ = (ordinateNode ρ : ℂ) := by
  unfold centeredNode ordinateNode
  rw [centeredDen_of_rh hRH ρ]
  push_cast <;> rfl

theorem centeredWeight_of_rh (hRH : RiemannHypothesis) (ρ : XiZero) :
    centeredWeight ρ = (ordinateWeight ρ : ℂ) := by
  have hn : (1 : ℂ) + (ρ.1.im : ℂ)^2 ≠ 0 := by
    have h : (0 : ℝ) < 1 + ρ.1.im^2 := by positivity
    exact_mod_cast h.ne'
  unfold centeredWeight ordinateWeight ordinateNode
  rw [centeredDen_of_rh hRH ρ]
  push_cast
  field_simp [hn]
  <;> ring

/-- The precise positive real moment identity at every order. -/
theorem rawMoment_ordinate_all {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) (n : ℕ) :
    rawMoment n = ((∑' ρ : XiZero, ordinateWeight ρ * ordinateNode ρ^n : ℝ) : ℂ) := by
  rw [rawMoment_centered_all hh n]
  unfold GrammyAndPrimes.AtomicSeries.powerCoeff
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro ρ
  rw [centeredWeight_of_rh hRH, centeredNode_of_rh hRH]
  push_cast <;> rfl

theorem rawMoment_real_of_rh {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) (n : ℕ) : (rawMoment n).im = 0 := by
  rw [rawMoment_ordinate_all hh hRH]
  simp

#print axioms centeredDen_re_bound
#print axioms centeredWeight_norm_summable
#print axioms centered_resolvent_term
#print axioms germ_centered_resolvent
#print axioms rawMoment_centered_all
#print axioms rawMoment_ordinate_all
#print axioms rawMoment_real_of_rh

end GrammyAndPrimes.ExactXiState


/-! # GAP-DEC-09: nonempty xi spectrum from the Hadamard contract.

This uses the exact special value xi(2)=pi/6 and the reflected sum.
A separate numerical first-zero certificate is unnecessary for this
existence step.
-/

namespace GrammyAndPrimes.ExactXiState
open Complex

theorem xi_two : xi 2 = (Real.pi : ℂ)/6 := by
  have hz : riemannZeta (2 : ℂ) = (Real.pi : ℂ)^2/6 := by
    have h := riemannZeta_two_mul_nat (k := 1) (by decide)
    convert h using 1 <;> norm_num [bernoulli_two] <;> ring
  have hg : Gammaℝ (2 : ℂ) = (Real.pi : ℂ)⁻¹ := by
    rw [Gammaℝ_def, show -(2 : ℂ)/2 = -1 by norm_num,
      show (2 : ℂ)/2 = 1 by norm_num, Complex.cpow_neg_one,
      Complex.Gamma_one, mul_one]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [xi_factor (s := (2 : ℂ)) (by norm_num), arch, hg, hz]
  field_simp [hp] <;> ring

theorem xi_nonempty_of_hadamard {C : ℂ} (hh : HadamardContract C) :
    Nonempty XiZero := by
  classical
  by_contra hn
  letI : IsEmpty XiZero := ⟨fun ρ => hn ⟨ρ⟩⟩
  have hs (s : ℂ) : xi s ≠ 0 := fun h => hn ⟨⟨s,h⟩⟩
  have hd (s : ℂ) : deriv xi s = 0 := by
    have h := (reflected_hadamard hh s (hs s)).tsum_eq
    rw [tsum_empty] at h
    have h0 := (mul_eq_zero.mp h.symm).resolve_left (two_ne_zero : (2 : ℂ) ≠ 0)
    exact (div_eq_zero_iff.mp h0).resolve_right (hs s)
  have he := is_const_of_deriv_eq_zero xi_entire hd (2 : ℂ) 1
  rw [xi_two, xi_one] at he
  have hr := congrArg Complex.re he
  simp at hr
  linarith [Real.pi_gt_three]

#print axioms xi_two
#print axioms xi_nonempty_of_hadamard

end GrammyAndPrimes.ExactXiState

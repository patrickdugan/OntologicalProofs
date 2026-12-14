import Neoplatonic.RH
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.NumberTheory.LSeries.Dirichlet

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

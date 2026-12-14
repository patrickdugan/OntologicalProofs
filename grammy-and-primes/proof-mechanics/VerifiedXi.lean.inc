namespace GrammyAndPrimes.AnalyticLogos
open Complex Filter Set
open scoped Topology

/-- All Mathlib nontrivial zeta zeros are zeros of the actual vendored xi.
The trivial negative even integers and s=0 are explicitly excluded. -/
theorem xi_zero_of_critical_zero (s : ℂ) (hs : Neoplatonic.CriticalZero s) :
    riemannXi s = 0 := by
  obtain ⟨hz, ht, hp⟩ := hs
  have h0 : s ≠ 0 := by
    intro he
    subst s
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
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
    (div_eq_zero_iff.mp hz).resolve_right hGamma
  rw [riemannXi_eq_mul_completedRiemannZeta h0 hp, hΛ]
  ring

/-- Use the actual xi definition and functional equation. Only the local
identity and an analytic extension on the right half-plane are assumed. -/
theorem rh_of_xi_right_logderivative (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G {s : ℂ | (1 / 2 : ℝ) < s.re})
    (heq : deriv riemannXi =ᶠ[𝓝 (3 / 2 : ℂ)] riemannXi * G) :
    RiemannHypothesis := by
  have hH : ∀ z, AnalyticAt ℂ riemannXi z := fun z =>
    ((analyticOnNhd_univ_iff_differentiable).mpr differentiable_riemannXi) z
      (Set.mem_univ z)
  have h1 : riemannXi 1 ≠ 0 := by
    rw [SchoenfeldRH.riemannXi_one]
    norm_num
  let U : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re}
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hconn : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hbase : (3 / 2 : ℂ) ∈ U := by
    change (1 / 2 : ℝ) < ((3 / 2 : ℂ)).re
    norm_num
  have hd : AnalyticOnNhd ℂ (deriv riemannXi) U := fun z _ => (hH z).deriv
  have hm : AnalyticOnNhd ℂ (riemannXi * G) U :=
    (show AnalyticOnNhd ℂ riemannXi U from fun z _ => hH z).mul hG
  have hall := hd.eqOn_of_preconnected_of_eventuallyEq hm hconn hbase heq
  have hnz : ∀ z ∈ U, riemannXi z ≠ 0 := by
    intro z hz
    exact no_zero_of_logderivative_germ (hH z) (hG z hz)
      (finite_order hH h1 z) (eventually_of_mem (hopen.mem_nhds hz) hall)
  intro s hz ht hp
  have hx := xi_zero_of_critical_zero s ⟨hz, ht, hp⟩
  by_contra hre
  rcases lt_or_gt_of_ne hre with h | h
  · have hs : (1 - s : ℂ) ∈ U := by
      change (1 / 2 : ℝ) < (1 - s).re
      simp only [sub_re, one_re]
      linarith
    exact hnz _ hs (by rw [riemannXi_one_sub, hx])
  · exact hnz s h hx

/-- The squared-coordinate extension used by the moment construction
supplies the right-half-plane extension via the chain rule.
This formulation avoids a separate global construction of H at v=0. -/
theorem rh_of_actual_xi_squared_extension (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (heq : deriv riemannXi =ᶠ[𝓝 (3 / 2 : ℂ)]
      fun s => riemannXi s * (2 * (s - (1 / 2 : ℂ)) *
        G ((s - (1 / 2 : ℂ)) ^ 2))) :
    RiemannHypothesis := by
  apply rh_of_xi_right_logderivative
    (fun s => 2 * (s - (1 / 2 : ℂ)) * G ((s - (1 / 2 : ℂ)) ^ 2))
  · intro s hs
    have hs' : (1 / 2 : ℝ) < s.re := hs
    have hmem : (s - (1 / 2 : ℂ)) ^ 2 ∈ Complex.slitPlane := by
      by_contra hn
      have hr := re_zero_of_square_outside_slit _ hn
      have hhalf : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
      rw [Complex.sub_re, hhalf] at hr
      linarith
    have hg := hG _ hmem
    have hf : AnalyticAt ℂ (fun z : ℂ => (z - (1 / 2 : ℂ)) ^ 2) s := by fun_prop
    have hlin : AnalyticAt ℂ (fun z : ℂ => 2 * (z - (1 / 2 : ℂ))) s := by fun_prop
    exact hlin.mul (hg.comp hf)
  · exact heq

#print axioms xi_zero_of_critical_zero
#print axioms rh_of_xi_right_logderivative
#print axioms rh_of_actual_xi_squared_extension

end GrammyAndPrimes.AnalyticLogos

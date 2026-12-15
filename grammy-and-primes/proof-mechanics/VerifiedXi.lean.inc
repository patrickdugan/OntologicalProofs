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
    exact hlin.mul (hg.comp (f := fun z : ℂ => (z - (1 / 2 : ℂ)) ^ 2) hf)
  · exact heq

#print axioms xi_zero_of_critical_zero
#print axioms rh_of_xi_right_logderivative
#print axioms rh_of_actual_xi_squared_extension

end GrammyAndPrimes.AnalyticLogos


/-! GAP-DEC-10: verify the identity of the locally defined xi with
the upstream xi in the existing xi correspondence fragment.
-/
namespace GrammyAndPrimes.ExactXiState
open Complex

theorem xi_eq_pinned_xi : xi = Complex.riemannXi := rfl

/-- The exact Hadamard interface is discharged by the existing
pinned theorem, with no change to the upstream zero type or multiplicity. -/
theorem pinned_xi_hadamard : HadamardContract (SchoenfeldRH.xiConst : ℂ) := by
  intro s hs
  exact SchoenfeldRH.hasSum_hadamard_riemannXi hs

theorem pinned_xi_nonempty : Nonempty XiZero :=
  xi_nonempty_of_hadamard pinned_xi_hadamard

theorem pinned_xi_normalizer_positive : 0 < (rawMoment 0).re :=
  normalizer_re_positive pinned_xi_hadamard pinned_xi_nonempty

theorem pinned_xi_all_coefficients (n : ℕ) :
    rawMoment n =
      GrammyAndPrimes.AtomicSeries.powerCoeff centeredWeight centeredNode n :=
  rawMoment_centered_all pinned_xi_hadamard n

theorem pinned_xi_positive_moments (hRH : RiemannHypothesis) (n : ℕ) :
    rawMoment n =
      ((∑' ρ : XiZero, ordinateWeight ρ * ordinateNode ρ^n : ℝ) : ℂ) :=
  rawMoment_ordinate_all pinned_xi_hadamard hRH n

#print axioms xi_eq_pinned_xi
#print axioms pinned_xi_hadamard
#print axioms pinned_xi_nonempty
#print axioms pinned_xi_normalizer_positive
#print axioms pinned_xi_all_coefficients
#print axioms pinned_xi_positive_moments

end GrammyAndPrimes.ExactXiState


namespace GrammyAndPrimes.ExactXiState
open Polynomial
open scoped Polynomial

/-- Composition of the actual pinned Hadamard theorem with the local,
already separately checked initial-state construction. -/
theorem pinned_xi_initial_model (hRH : RiemannHypothesis) :
    ∃ (L : Polynomial ℝ →ₗ[ℝ] ℝ), L 1 = 1 ∧
      (∀ n : ℕ, (L (X^n) : ℂ) = rawMoment n / rawMoment 0) ∧
      ∃ M : GrammyAndPrimes.HilbertMoments.Model L,
        ∀ N : GrammyAndPrimes.HilbertMoments.Ambient L,
          ∃! U : M.H →ₗᵢ[ℝ] N.H,
            GrammyAndPrimes.HilbertMoments.PointedIntertwiner M N U :=
  initial_model_of_hadamard pinned_xi_hadamard hRH

theorem pinned_rh_iff_concrete_interval_state :
    RiemannHypothesis ↔
      ∃ φ : GrammyAndPrimes.IntervalAlgebra.Algebra →L[ℂ] ℂ,
        ∀ n : ℕ, φ (GrammyAndPrimes.IntervalAlgebra.coordinate^n) = rawMoment n :=
  rh_iff_concrete_interval_state pinned_xi_hadamard

#print axioms pinned_xi_initial_model
#print axioms pinned_rh_iff_concrete_interval_state

end GrammyAndPrimes.ExactXiState


namespace GrammyAndPrimes.ExactXiState
open GrammyAndPrimes.IntervalAlgebra

/-! GAP-DEC-13: the finite-coefficient norm criterion is specialized
to the same actual pinned Hadamard theorem as the interval criterion. -/

theorem pinned_rh_iff_polynomial_bound :
    RiemannHypothesis ↔ ∃ K : ℝ, ∀ p : Coeffs,
      ‖coefficientFunctional rawMoment p‖ ≤ K * ‖polynomialEval p‖ :=
  rh_iff_polynomial_bound pinned_xi_hadamard

theorem pinned_rh_iff_sharp_polynomial_bound :
    RiemannHypothesis ↔ ∀ p : Coeffs,
      ‖coefficientFunctional rawMoment p‖ ≤ ‖rawMoment 0‖ * ‖polynomialEval p‖ :=
  rh_iff_sharp_polynomial_bound pinned_xi_hadamard

theorem pinned_unique_concrete_state (hRH : RiemannHypothesis) :
    ∃! φ : Algebra →L[ℂ] ℂ, ∀ n : ℕ, φ (coordinate ^ n) = rawMoment n :=
  unique_concrete_state_of_rh pinned_xi_hadamard hRH

theorem pinned_polynomial_witness (hn : ¬ RiemannHypothesis) (K : ℝ) :
    ∃ p : Coeffs, K * ‖polynomialEval p‖ < ‖coefficientFunctional rawMoment p‖ :=
  polynomial_witness_of_not_rh pinned_xi_hadamard hn K

#print axioms pinned_rh_iff_polynomial_bound
#print axioms pinned_rh_iff_sharp_polynomial_bound
#print axioms pinned_unique_concrete_state
#print axioms pinned_polynomial_witness

end GrammyAndPrimes.ExactXiState


namespace GrammyAndPrimes.ExactXiState
open GrammyAndPrimes.ChebyshevLogos
open scoped ENNReal

/-! GAP-DEC-14: the finite Chebyshev trace and its analytic continuation
criterion specialized to the previously checked actual xi theorem. -/

theorem pinned_diskMoment_eq_traceMoment (n : ℕ) :
    diskMoment n = traceMoment n :=
  diskMoment_eq_traceMoment pinned_xi_hadamard n

theorem pinned_rh_iff_trace_bound :
    RiemannHypothesis ↔ ∀ n : ℕ, ‖traceMoment n‖ ≤ ‖rawMoment 0‖ :=
  rh_iff_trace_bound pinned_xi_hadamard

theorem pinned_rh_iff_bounded_trace :
    RiemannHypothesis ↔ ∃ K : ℝ, ∀ n : ℕ, ‖traceMoment n‖ ≤ K :=
  rh_iff_bounded_trace pinned_xi_hadamard

theorem pinned_rh_iff_unit_radius :
    RiemannHypothesis ↔ (1:ℝ≥0∞) ≤ diskSeries.radius :=
  rh_iff_unit_radius pinned_xi_hadamard

#print axioms pinned_diskMoment_eq_traceMoment
#print axioms pinned_rh_iff_trace_bound
#print axioms pinned_rh_iff_bounded_trace
#print axioms pinned_rh_iff_unit_radius

end GrammyAndPrimes.ExactXiState


namespace GrammyAndPrimes.ResolventLogos
open Filter Set
open scoped Topology

/-- The holomorphic extension is constructed from an actual resolvent;
the only remaining arithmetic premise identifies the xi germ and its
ALL-order coefficients with the scalar power moments of T. -/
theorem rh_of_resolvent_moments
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (T : B) (φ : B →L[ℂ] ℂ) (hT : IntervalSpectrum T)
    (F : ℂ → ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt F p 0)
    (hc : ∀ n, p n (fun _ => 1) = φ (T ^ n))
    (hlocal : deriv Complex.riemannXi =ᶠ[𝓝 (3 / 2 : ℂ)]
      fun s => Complex.riemannXi s * (2 * (s - (1 / 2 : ℂ)) *
        F (1 - (s - (1 / 2 : ℂ)) ^ 2))) :
    RiemannHypothesis := by
  apply GrammyAndPrimes.AnalyticLogos.rh_of_actual_xi_squared_extension
    (scalarResolvent T φ) (scalar_analytic hT φ)
  let w : ℂ → ℂ := fun s => 1 - (s - (1 / 2 : ℂ)) ^ 2
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hw0 : w (3 / 2 : ℂ) = 0 := by norm_num [w]
  have hwt : Tendsto w (𝓝 (3 / 2 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [hw0] using hw.continuousAt.tendsto
  have hmatch := (germ_of_matching_coefficients T φ F p hp hc).comp_tendsto hwt
  filter_upwards [hlocal, hmatch] with s hs he
  change F (1 - (s - (1 / 2 : ℂ)) ^ 2) =
    scalarGerm T φ (1 - (s - (1 / 2 : ℂ)) ^ 2) at he
  simpa only [scalarResolvent, he] using hs

/-- A vector state is a bona fide continuous complex linear functional on
the algebra of bounded endomorphisms, rather than an unconstrained scalar
observation. The remaining spectrum and arithmetic-moment hypotheses are
stated explicitly for a complex Hilbert model. -/
def vectorState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  (innerSL ℂ Ω).comp (ContinuousLinearMap.apply ℂ H Ω)

theorem vectorState_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (T : H →L[ℂ] H) : vectorState Ω T = inner ℂ Ω (T Ω) := rfl

theorem vectorState_moment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (T : H →L[ℂ] H) (A : ℂ) (n : ℕ) :
    momentSeries T (A • vectorState Ω) n (fun _ => 1) =
      A * inner ℂ Ω ((T ^ n) Ω) := by
  rw [scaled_moment_coefficient, vectorState_apply]

#print axioms rh_of_resolvent_moments
#print axioms vectorState_apply
#print axioms vectorState_moment

end GrammyAndPrimes.ResolventLogos

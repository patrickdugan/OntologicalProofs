import Neoplatonic.ArithmeticLogos.AnalyticLogos
import Neoplatonic.ArithmeticLogos.AtomicMoments
import Neoplatonic.ArithmeticLogos.HilbertMoments
import Neoplatonic.ArithmeticLogos.ResolventLogos

/-!
# Composition of the exact arithmetic state and its initial representation

These ordinary library imports let Lean check the whole local composition
in one environment. The upstream Hadamard theorem is still an explicit
contract here. Its instantiation is audited in the separately pinned xi
proof fragment; no new axioms or dependency pins are introduced.
-/

noncomputable section
namespace GrammyAndPrimes.ExactXiState
open Polynomial
open scoped Polynomial

def atomicStateOfHadamard {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) : GrammyAndPrimes.AtomicMoments.AtomicState XiZero where
  weight := ordinateWeight
  node := ordinateNode
  weight_nonneg := fun ρ => (ordinateWeight_pos ρ).le
  node_nonneg := fun ρ => (ordinateNode_pos ρ).le
  node_le_one := ordinateNode_le_one
  summable := ordinate_weights_summable hh hRH
  positive := by
    obtain ⟨ρ⟩ := xi_nonempty_of_hadamard hh
    exact ⟨ρ, ordinateWeight_pos ρ⟩

theorem atomicMass_eq_rawMoment {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) :
    (GrammyAndPrimes.AtomicMoments.mass (atomicStateOfHadamard hh hRH) : ℂ) =
      rawMoment 0 := by
  change ((∑' ρ : XiZero, ordinateWeight ρ : ℝ) : ℂ) = rawMoment 0
  rw [Complex.ofReal_tsum]
  exact (normalizer_atoms_of_rh hh hRH).tsum_eq

theorem atomicRaw_eq_rawMoment {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) (n : ℕ) :
    rawMoment n =
      (GrammyAndPrimes.AtomicMoments.raw (atomicStateOfHadamard hh hRH) n : ℂ) :=
  rawMoment_ordinate_all hh hRH n

/-- The actual normalized functional and both localizers follow from the
Hadamard theorem and RH, without an assumed coefficient list or a separate
nonempty-zero witness. -/
theorem normalized_state_of_hadamard {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) :
    ∃ L : Polynomial ℝ →ₗ[ℝ] ℝ, L 1 = 1 ∧
      (∀ n : ℕ, (L (X^n) : ℂ) = rawMoment n / rawMoment 0) ∧
      GrammyAndPrimes.HilbertMoments.Localizers L := by
  let D := atomicStateOfHadamard hh hRH
  have hloc := GrammyAndPrimes.AtomicMoments.normalized_localizers D
  refine ⟨GrammyAndPrimes.AtomicMoments.normalized D,
    GrammyAndPrimes.AtomicMoments.normalized_one D, ?_, ⟨hloc.1, hloc.2⟩⟩
  intro n
  rw [GrammyAndPrimes.AtomicMoments.normalized_power, Complex.ofReal_div]
  change (GrammyAndPrimes.AtomicMoments.raw (atomicStateOfHadamard hh hRH) n : ℂ) /
      (GrammyAndPrimes.AtomicMoments.mass (atomicStateOfHadamard hh hRH) : ℂ) =
    rawMoment n / rawMoment 0
  rw [← atomicRaw_eq_rawMoment hh hRH n, atomicMass_eq_rawMoment hh hRH]

/-- Initiality of the full arithmetic state, with RH and the exact
Hadamard interface as the only non-library premises. -/
theorem initial_model_of_hadamard {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) :
    ∃ (L : Polynomial ℝ →ₗ[ℝ] ℝ), L 1 = 1 ∧
      (∀ n : ℕ, (L (X^n) : ℂ) = rawMoment n / rawMoment 0) ∧
      ∃ M : GrammyAndPrimes.HilbertMoments.Model L,
        ∀ N : GrammyAndPrimes.HilbertMoments.Ambient L,
          ∃! U : M.H →ₗᵢ[ℝ] N.H,
            GrammyAndPrimes.HilbertMoments.PointedIntertwiner M N U := by
  obtain ⟨L, h1, hp, hloc⟩ := normalized_state_of_hadamard hh hRH
  let M := GrammyAndPrimes.HilbertMoments.completeModel L hloc
  exact ⟨L, h1, hp, M, fun N =>
    GrammyAndPrimes.HilbertMoments.existsUnique_pointed M N⟩

/-- Converse through an actual scalar resolvent: the arithmetic coefficient
sequence is fixed independently of the candidate Banach algebra. This
does not assume a further identification of the local xi germ. -/
theorem rh_of_exact_interval_resolvent
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (T : B) (φ : B →L[ℂ] ℂ)
    (hT : GrammyAndPrimes.ResolventLogos.IntervalSpectrum T)
    (hc : ∀ n : ℕ, φ (T^n) = rawMoment n) :
    RiemannHypothesis := by
  let G := GrammyAndPrimes.ResolventLogos.scalarResolvent T φ
  apply rh_of_exact_moment_extension G
    (GrammyAndPrimes.ResolventLogos.scalar_analytic hT φ)
    (GrammyAndPrimes.ResolventLogos.momentSeries T φ)
  · have he : (fun w : ℂ => G (1-w)) =
        GrammyAndPrimes.ResolventLogos.scalarGerm T φ := by
      funext w
      simp [G, GrammyAndPrimes.ResolventLogos.scalarResolvent]
    rw [he]
    exact GrammyAndPrimes.ResolventLogos.scalar_has_series T φ
  · intro n
    rw [GrammyAndPrimes.ResolventLogos.moment_coefficient, hc]

#print axioms atomicMass_eq_rawMoment
#print axioms atomicRaw_eq_rawMoment
#print axioms normalized_state_of_hadamard
#print axioms initial_model_of_hadamard
#print axioms rh_of_exact_interval_resolvent

end GrammyAndPrimes.ExactXiState

/-!
Optional integration fragment. Compile with SchoenfeldRH.Xi.Compat,
AnalyticLogos.lean and AtomicMoments.lean in the same Lean environment.
The existing replay shell script is unchanged. This fragment is not
included in the standalone recursive CI gate.

The Hadamard theorem is imported from the actual pinned upstream, rather
than promoted to a new axiom. The exact all-order coefficient extraction
and the nonemptiness of the xi zero set remain explicit inputs in the
final normalization theorem.
-/

namespace GrammyAndPrimes.ExactXiState
open Polynomial
open scoped Polynomial

theorem imported_hadamard_contract :
    HadamardContract (SchoenfeldRH.xiConst : ℂ) := by
  intro s hs
  exact SchoenfeldRH.hasSum_hadamard_riemannXi hs

noncomputable def xiAtomicState (hRH : RiemannHypothesis)
    (hne : Nonempty XiZero) : GrammyAndPrimes.AtomicMoments.AtomicState XiZero where
  weight := ordinateWeight
  node := ordinateNode
  weight_nonneg := fun ρ => (ordinateWeight_pos ρ).le
  node_nonneg := fun ρ => (ordinateNode_pos ρ).le
  node_le_one := ordinateNode_le_one
  summable := ordinate_weights_summable imported_hadamard_contract hRH
  positive := by
    obtain ⟨ρ⟩ := hne
    exact ⟨ρ, ordinateWeight_pos ρ⟩

theorem xi_atomic_mass (hRH : RiemannHypothesis) (hne : Nonempty XiZero) :
    (GrammyAndPrimes.AtomicMoments.mass (xiAtomicState hRH hne) : ℂ) =
      rawMoment 0 := by
  change ((∑' ρ : XiZero, ordinateWeight ρ : ℝ) : ℂ) = rawMoment 0
  rw [Complex.ofReal_tsum]
  exact (normalizer_atoms_of_rh imported_hadamard_contract hRH).tsum_eq

/-- The remaining coefficient extraction is precisely the equality
proved in ordinary mathematics in HADAMARD_REFLECTION.md. Once it is
kernel-checked, the normalized positive polynomial state follows. -/
theorem xi_normalized_state (hRH : RiemannHypothesis) (hne : Nonempty XiZero)
    (hc : ∀ n : ℕ, rawMoment n =
      (GrammyAndPrimes.AtomicMoments.raw (xiAtomicState hRH hne) n : ℂ)) :
    ∃ L : Polynomial ℝ →ₗ[ℝ] ℝ, L 1 = 1 ∧
      (∀ n : ℕ, (L (X^n) : ℂ) = rawMoment n / rawMoment 0) ∧
      (∀ p : Polynomial ℝ, 0 ≤ L (X*(p*p))) ∧
      (∀ p : Polynomial ℝ, 0 ≤ L ((1-X)*(p*p))) := by
  let D := xiAtomicState hRH hne
  refine ⟨GrammyAndPrimes.AtomicMoments.normalized D,
    GrammyAndPrimes.AtomicMoments.normalized_one D, ?_,
    GrammyAndPrimes.AtomicMoments.normalized_localizers D⟩
  intro n
  rw [GrammyAndPrimes.AtomicMoments.normalized_power, Complex.ofReal_div,
    ← hc n, xi_atomic_mass hRH hne]

#print axioms imported_hadamard_contract
#print axioms xi_atomic_mass
#print axioms xi_normalized_state

end GrammyAndPrimes.ExactXiState

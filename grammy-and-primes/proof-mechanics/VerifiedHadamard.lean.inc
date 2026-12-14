/-!
Optional integration fragment. Compile with SchoenfeldRH.Xi.Compat,
AnalyticLogos.lean and AtomicMoments.lean in the same Lean environment.
The existing replay shell script is unchanged. This fragment is not
included in the standalone recursive CI gate.

The Hadamard theorem is imported from the actual pinned upstream, rather
than promoted to a new axiom. The all-order coefficient extraction is now supplied by the standalone
GAP-DEC-08 source. GAP-DEC-09 derives nonemptiness from xi(2) ≠ xi(1) and the reflected Hadamard sum.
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

/-- The all-order identification is now derived from the precise
Hadamard contract, rather than supplied as a premise. -/
theorem xi_atomic_raw (hRH : RiemannHypothesis) (hne : Nonempty XiZero) (n : ℕ) :
    rawMoment n = (GrammyAndPrimes.AtomicMoments.raw (xiAtomicState hRH hne) n : ℂ) :=
  rawMoment_ordinate_all imported_hadamard_contract hRH n

theorem xi_normalized_state (hRH : RiemannHypothesis) (hne : Nonempty XiZero) :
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
    ← xi_atomic_raw hRH hne n, xi_atomic_mass hRH hne]


/-- In a context also containing HilbertMoments.lean, the actual
normalized functional now feeds the existing completeModel theorem. -/
theorem xi_hilbert_model (hRH : RiemannHypothesis) (hne : Nonempty XiZero) :
    ∃ (L : Polynomial ℝ →ₗ[ℝ] ℝ), L 1 = 1 ∧
      (∀ n : ℕ, (L (X^n) : ℂ) = rawMoment n / rawMoment 0) ∧
      Nonempty (GrammyAndPrimes.HilbertMoments.Model L) := by
  obtain ⟨L, h1, hpow, hlo, hhi⟩ := xi_normalized_state hRH hne
  exact ⟨L, h1, hpow, ⟨GrammyAndPrimes.HilbertMoments.completeModel L ⟨hlo,hhi⟩⟩⟩


/-- The exact xi state, nonempty spectrum, completed Hilbert model,
and continuous universal property are now composed in this optional
integration target. RH is the sole non-library premise. -/
theorem xi_initial_model (hRH : RiemannHypothesis) :
    ∃ (L : Polynomial ℝ →ₗ[ℝ] ℝ), L 1 = 1 ∧
      (∀ n : ℕ, (L (X^n) : ℂ) = rawMoment n / rawMoment 0) ∧
      ∃ M : GrammyAndPrimes.HilbertMoments.Model L,
        ∀ N : GrammyAndPrimes.HilbertMoments.Ambient L,
          ∃! U : M.H →ₗᵢ[ℝ] N.H,
            GrammyAndPrimes.HilbertMoments.PointedIntertwiner M N U := by
  obtain ⟨L, h1, hp, ⟨M⟩⟩ :=
    xi_hilbert_model hRH (xi_nonempty_of_hadamard imported_hadamard_contract)
  exact ⟨L, h1, hp, M, fun N =>
    GrammyAndPrimes.HilbertMoments.existsUnique_pointed M N⟩

#print axioms xi_initial_model

#print axioms xi_atomic_raw
#print axioms xi_hilbert_model

#print axioms imported_hadamard_contract
#print axioms xi_atomic_mass
#print axioms xi_normalized_state

end GrammyAndPrimes.ExactXiState

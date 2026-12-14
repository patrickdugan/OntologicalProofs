import Neoplatonic.LocalConfluence
import Neoplatonic.RH
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# RH proof mechanics: a cofinal arithmetic separation budget

The split certificate is a NEW hypothesis, not a consequence of either RH
proof. The exact Schoenfeld bound is imported as an explicit interface until
its external Lean proof is integrated. No global axiom is declared.
-/

noncomputable section
namespace GrammyAndPrimes.ProofMechanics
open Neoplatonic
universe u

/-- The signed endpoint prime-power surplus at X = t^(4k). -/
def PrimeExcess (t : ℝ) (k : ℕ) : ℝ :=
  Chebyshev.psi (t ^ (4 * k)) - t ^ (4 * k)

/-- Exact interface to Schoenfeld's classical RH consequence. -/
def SchoenfeldBound : Prop :=
  ∀ x : ℝ, (366 / 5 : ℝ) ≤ x →
    |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)

/-- A coarser consequence, sufficient for the integer obstruction. -/
def PowerEnvelope : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ A T : ℝ, 0 ≤ A ∧ 1 ≤ T ∧
    ∀ t : ℝ, T ≤ t → PrimeExcess t k ≤ A * t * t ^ (2 * k)

theorem log_sq_le_four_mul {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ^ 2 ≤ 4 * t := by
  have ht0 : 0 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 htpos)
  rw [Real.log_sqrt ht0] at h
  have hl : Real.log t ≤ 2 * Real.sqrt t := by linarith
  have hs := (sq_le_sq₀ (Real.log_nonneg ht)
    (by positivity : 0 ≤ 2 * Real.sqrt t)).2 hl
  nlinarith [Real.sq_sqrt ht0]

theorem power_envelope_of_schoenfeld (h : SchoenfeldBound) : PowerEnvelope := by
  intro k hk
  let K : ℝ := ((4 * k : ℕ) : ℝ)
  let denom : ℝ := 8 * Real.pi
  let A : ℝ := 4 * K ^ 2 / denom
  have hd : 0 < denom := by
    dsimp [denom]
    positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    exact div_nonneg (by positivity) (le_of_lt hd)
  refine ⟨A, 3, hA, by norm_num, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hx : (366 / 5 : ℝ) ≤ t ^ (4 * k) := by
    calc
      (366 / 5 : ℝ) ≤ (3 : ℝ) ^ 4 := by norm_num
      _ ≤ t ^ 4 := by gcongr
      _ ≤ t ^ (4 * k) := pow_le_pow_right₀ ht1 (by omega)
  have hsqrt : Real.sqrt (t ^ (4 * k)) = t ^ (2 * k) := by
    rw [show 4 * k = (2 * k) * 2 by omega, pow_mul,
      Real.sqrt_sq (pow_nonneg ht0 _)]
  have hscaled : (K * Real.log t) ^ 2 ≤ 4 * K ^ 2 * t := by
    calc
      (K * Real.log t) ^ 2 = K ^ 2 * Real.log t ^ 2 := by ring
      _ ≤ K ^ 2 * (4 * t) :=
        mul_le_mul_of_nonneg_left (log_sq_le_four_mul ht1) (sq_nonneg K)
      _ = 4 * K ^ 2 * t := by ring
  have hprime := (le_abs_self (Chebyshev.psi (t ^ (4 * k)) -
    t ^ (4 * k))).trans (le_of_lt (h _ hx))
  rw [hsqrt, Real.log_pow] at hprime
  change PrimeExcess t k ≤ t ^ (2 * k) * (K * Real.log t) ^ 2 / denom at hprime
  calc
    PrimeExcess t k ≤ t ^ (2 * k) * (K * Real.log t) ^ 2 / denom := hprime
    _ ≤ t ^ (2 * k) * (4 * K ^ 2 * t) / denom :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscaled (pow_nonneg ht0 _)) (le_of_lt hd)
    _ = A * t * t ^ (2 * k) := by
      dsimp [A]
      ring

/-- Two distinct roots reaching one effect must, under this proposed
bridge, yield a surviving positive integer at arbitrarily large scales.
Both the exponent k and the cost constant C are fixed before the scale T.
The inequality is the conservative scaled version of the proposed budget;
it is not a theorem of tensor geometry or of the theta-lift proof. -/
def SplitLedger {α : Type u} (prior : α → α → Prop) : Prop :=
  ∀ r s z : α, Root prior r → Root prior s →
    Reach prior r z → Reach prior s z → r ≠ s →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧
        (d : ℝ) * t ^ 2 * t ^ (2 * k) ≤ PrimeExcess t k + C * t ^ (2 * k)

/-- Exact separation in the free root-label module, before arithmetic
transport. This contrast supplies a potential detector, not the ledger. -/
def rootContrast {α : Type u} [DecidableEq α] (r s i : α) : ℤ :=
  (if i = r then 1 else 0) - (if i = s then 1 else 0)

theorem contrast_separates {α : Type u} [DecidableEq α] {r s : α}
    (h : r ≠ s) : rootContrast r s r = 1 := by
  simp [rootContrast, h]

/-- Every surviving positive-integer certificate forces a prime surplus. -/
theorem certificate_forces_excess {t C : ℝ} {k d : ℕ}
    (ht : 1 ≤ t) (hd : 0 < d)
    (h : (d : ℝ) * t ^ 2 * t ^ (2 * k) ≤
      PrimeExcess t k + C * t ^ (2 * k)) :
    t ^ 2 * t ^ (2 * k) - C * t ^ (2 * k) ≤ PrimeExcess t k := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 1 ≤ d by omega)
  have ht0 : 0 ≤ t := by linarith
  have hunit : t ^ 2 * t ^ (2 * k) ≤ (d : ℝ) * t ^ 2 * t ^ (2 * k) := by
    have h' := mul_le_mul_of_nonneg_right hdR (sq_nonneg t)
    simpa using mul_le_mul_of_nonneg_right h' (pow_nonneg ht0 (2 * k))
  linarith [hunit.trans h]

/-- Cofinal survival is incompatible with the analytic envelope. -/
theorem no_split_of_envelope {α : Type u} {prior : α → α → Prop}
    (env : PowerEnvelope) (ledger : SplitLedger prior)
    (r s z : α) (hr : Root prior r) (hs : Root prior s)
    (hrz : Reach prior r z) (hsz : Reach prior s z) : r = s := by
  classical
  by_contra hrs
  obtain ⟨k, hk, C, hC, hc⟩ := ledger r s z hr hs hrz hsz hrs
  obtain ⟨A, T, _hA, hT, hb⟩ := env k hk
  obtain ⟨t, ht, d, hd, hledger⟩ := hc (max T (A + C + 2))
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have hlarge : A + C + 2 ≤ t := (le_max_right _ _).trans ht
  have ht1 : 1 ≤ t := hT.trans htT
  have htpos : 0 < t := by linarith
  have hp : 0 < t ^ (2 * k) := pow_pos htpos _
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 1 ≤ d by omega)
  have hmul : ((d : ℝ) * t ^ 2) * t ^ (2 * k) ≤
      (A * t + C) * t ^ (2 * k) := by
    calc
      _ ≤ PrimeExcess t k + C * t ^ (2 * k) := hledger
      _ ≤ A * t * t ^ (2 * k) + C * t ^ (2 * k) :=
        by linarith only [hb t htT]
      _ = _ := by ring
  have hcancel : (d : ℝ) * t ^ 2 ≤ A * t + C :=
    by
      by_contra hn
      exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hp)
  have hunit : t ^ 2 ≤ (d : ℝ) * t ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hdR (sq_nonneg t)
  have hbad := hunit.trans hcancel
  have hdiff : C + 1 ≤ t - A := by linarith
  have hdiff0 : 0 ≤ C + 1 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hdiff (le_of_lt htpos)
  have h2 : C + 1 ≤ (C + 1) * t := by
    simpa using mul_le_mul_of_nonneg_left ht1 hdiff0
  nlinarith [h1, h2, hbad]

/-- The original grounding target, with a quantitative replacement for
local backward coherence. Common effect and well-foundedness remain. -/
theorem unique_first_principle_of_envelope {α : Type u}
    (prior : α → α → Prop) (wf : WellFounded prior)
    (commonEffect : ∀ x y : α, ∃ z : α, Reach prior x z ∧ Reach prior y z)
    (seed : α) (env : PowerEnvelope) (ledger : SplitLedger prior) :
    ∃! g : α, FirstPrinciple prior g := by
  obtain ⟨r, hr⟩ := exists_root prior wf seed
  have hall : ∀ y : α, Reach prior r y := by
    intro y
    obtain ⟨s, hs, hsy⟩ := exists_root_ancestor prior wf y
    obtain ⟨z, hrz, hsz⟩ := commonEffect r s
    have hrs := no_split_of_envelope env ledger r s z hr hs hrz hsz
    simpa [← hrs] using hsy
  refine ⟨r, ⟨hr, hall⟩, ?_⟩
  intro y hy
  exact ancestor_of_root_eq hr (hy.2 r)

/-- The actual Mathlib RH enters through the external Schoenfeld theorem.
The arithmetic and ontological bridge hypotheses are separately visible. -/
theorem rh_unique_first_principle {α : Type u}
    (prior : α → α → Prop) (wf : WellFounded prior)
    (commonEffect : ∀ x y : α, ∃ z : α, Reach prior x z ∧ Reach prior y z)
    (seed : α) (rhToSchoenfeld : RiemannHypothesis → SchoenfeldBound)
    (rh : RiemannHypothesis) (ledger : SplitLedger prior) :
    ∃! g : α, FirstPrinciple prior g :=
  unique_first_principle_of_envelope prior wf commonEffect seed
    (power_envelope_of_schoenfeld (rhToSchoenfeld rh)) ledger

/-- Once the analytic envelope is available, the ledger has exactly the
strength of ruling out coalescing distinct roots. This is a dependency
audit, not an arithmetic construction of the ledger. -/
theorem split_ledger_iff_no_split {α : Type u} {prior : α → α → Prop}
    (env : PowerEnvelope) :
    SplitLedger prior ↔
      ∀ r s z : α, Root prior r → Root prior s →
        Reach prior r z → Reach prior s z → r = s := by
  constructor
  · intro ledger r s z hr hs hrz hsz
    exact no_split_of_envelope env ledger r s z hr hs hrz hsz
  · intro h r s z hr hs hrz hsz hrs
    exact False.elim (hrs (h r s z hr hs hrz hsz))

/-- The earlier conditional theorem's remaining premise is equivalent to
the desired conclusion when its other mathematical assumptions are fixed. -/
theorem split_ledger_iff_unique_first_principle {α : Type u}
    (prior : α → α → Prop) (wf : WellFounded prior)
    (commonEffect : ∀ x y : α, ∃ z : α, Reach prior x z ∧ Reach prior y z)
    (seed : α) (env : PowerEnvelope) :
    SplitLedger prior ↔ ∃! g : α, FirstPrinciple prior g := by
  constructor
  · exact unique_first_principle_of_envelope prior wf commonEffect seed env
  · rintro ⟨g, hg, _⟩
    intro r s z hr hs _ _ hrs
    exact False.elim (hrs ((ancestor_of_root_eq hr (hg.2 r)).symm.trans
      (ancestor_of_root_eq hs (hg.2 s))))

#print axioms split_ledger_iff_no_split
#print axioms split_ledger_iff_unique_first_principle
#print axioms log_sq_le_four_mul
#print axioms power_envelope_of_schoenfeld
#print axioms contrast_separates
#print axioms certificate_forces_excess
#print axioms no_split_of_envelope
#print axioms unique_first_principle_of_envelope
#print axioms rh_unique_first_principle

end GrammyAndPrimes.ProofMechanics

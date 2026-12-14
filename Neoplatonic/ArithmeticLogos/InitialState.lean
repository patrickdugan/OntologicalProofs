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


/-! # GAP-DEC-11: a concrete complex Banach-algebra realization

The interval coordinate in C([0,1],C) has spectrum [0,1].
Use the positive atomic state as a bounded complex-linear
functional on this algebra. This avoids an abstract complexification
of the real cyclic Hilbert model and closes the forward direction
of the exact interval-resolvent criterion.
-/

namespace GrammyAndPrimes.IntervalAlgebra
open scoped Topology
abbrev UnitInterval := Set.Icc (0 : ℝ) 1
abbrev Algebra := C(UnitInterval, ℂ)

def coordinate : Algebra where
  toFun x := (x.1 : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp continuous_subtype_val

theorem coordinate_interval :
    GrammyAndPrimes.ResolventLogos.IntervalSpectrum coordinate := by
  intro z hz
  rw [ContinuousMap.spectrum_eq_range] at hz
  obtain ⟨t, rfl⟩ := hz
  exact ⟨t.1, t.2.1, t.2.2, rfl⟩

variable {ι : Type*} (D : GrammyAndPrimes.AtomicMoments.AtomicState ι)

def atom (i : ι) : UnitInterval :=
  ⟨D.node i, D.node_nonneg i, D.node_le_one i⟩

theorem eval_summable (f : Algebra) :
    Summable (fun i => (D.weight i : ℂ) * f (atom D i)) := by
  refine Summable.of_norm_bounded (D.summable.mul_right ‖f‖) ?_
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D.weight_nonneg i)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (atom D i)) (D.weight_nonneg i)

/-- Weighted point evaluations define the genuine continuous state.
The weights are unnormalized, matching the raw arithmetic coefficients. -/
def evalLinear : Algebra →ₗ[ℂ] ℂ where
  toFun f := ∑' i, (D.weight i : ℂ) * f (atom D i)
  map_add' f g := by
    change (∑' i, (D.weight i : ℂ) * (f (atom D i) + g (atom D i))) = _
    simp only [mul_add]
    exact (eval_summable D f).tsum_add (eval_summable D g)
  map_smul' c f := by
    change (∑' i, (D.weight i : ℂ) * (c * f (atom D i))) =
      c * (∑' i, (D.weight i : ℂ) * f (atom D i))
    simp_rw [mul_left_comm (D.weight _ : ℂ) c]
    rw [tsum_mul_left]

theorem eval_bound (f : Algebra) :
    ‖evalLinear D f‖ ≤ GrammyAndPrimes.AtomicMoments.mass D * ‖f‖ := by
  change ‖∑' i, (D.weight i : ℂ) * f (atom D i)‖ ≤ _
  apply tsum_of_norm_bounded (D.summable.hasSum.mul_right ‖f‖)
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D.weight_nonneg i)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (atom D i)) (D.weight_nonneg i)

def evalCLM : Algebra →L[ℂ] ℂ :=
  (evalLinear D).mkContinuous (GrammyAndPrimes.AtomicMoments.mass D) (eval_bound D)

theorem eval_power (n : ℕ) :
    evalCLM D (coordinate^n) =
      (GrammyAndPrimes.AtomicMoments.raw D n : ℂ) := by
  change (∑' i, (D.weight i : ℂ) * (coordinate^n) (atom D i)) =
    ((∑' i, D.weight i * D.node i^n : ℝ) : ℂ)
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  simp [coordinate, atom]

#print axioms coordinate_interval
#print axioms eval_summable
#print axioms evalLinear
#print axioms eval_bound
#print axioms eval_power

end GrammyAndPrimes.IntervalAlgebra

namespace GrammyAndPrimes.ExactXiState

/-- An RH-equivalent, concrete representation criterion. The only
external theorem interface is the genus-one Hadamard contract;
the algebra and coordinate are fixed before the scalar state is chosen. -/
theorem rh_iff_concrete_interval_state {C : ℂ} (hh : HadamardContract C) :
    RiemannHypothesis ↔
      ∃ φ : GrammyAndPrimes.IntervalAlgebra.Algebra →L[ℂ] ℂ,
        ∀ n : ℕ, φ (GrammyAndPrimes.IntervalAlgebra.coordinate^n) = rawMoment n := by
  constructor
  · intro hRH
    let D := atomicStateOfHadamard hh hRH
    refine ⟨GrammyAndPrimes.IntervalAlgebra.evalCLM D, ?_⟩
    intro n
    rw [GrammyAndPrimes.IntervalAlgebra.eval_power]
    exact (atomicRaw_eq_rawMoment hh hRH n).symm
  · rintro ⟨φ, hφ⟩
    exact rh_of_exact_interval_resolvent
      GrammyAndPrimes.IntervalAlgebra.coordinate φ
      GrammyAndPrimes.IntervalAlgebra.coordinate_interval hφ

#print axioms rh_iff_concrete_interval_state

end GrammyAndPrimes.ExactXiState


/-! # GAP-DEC-13: polynomial norm criterion and unique continuous state

Finite coefficient vectors avoid introducing a topology on formal
polynomials. Their evaluation norm is the uniform norm on [0,1].
The complex Stone-Weierstrass theorem supplies density of the image.
-/
namespace GrammyAndPrimes.IntervalAlgebra
open Polynomial
open scoped Polynomial

abbrev Coeffs := ℕ →₀ ℂ

def polynomialEval : Coeffs →ₗ[ℂ] Algebra :=
  Finsupp.linearCombination ℂ (fun n : ℕ => coordinate ^ n)

@[simp]
theorem polynomialEval_single (n : ℕ) (c : ℂ) :
    polynomialEval (Finsupp.single n c) = c • coordinate ^ n := by
  simp [polynomialEval]

theorem polynomial_aeval_mem_range (p : Polynomial ℂ) :
    Polynomial.aeval coordinate p ∈ LinearMap.range polynomialEval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (LinearMap.range polynomialEval).add_mem hp hq
  | monomial n c =>
    refine ⟨Finsupp.single n c, ?_⟩
    rw [polynomialEval_single, Polynomial.aeval_monomial, Algebra.smul_def]

def polynomialStarAlgebra : StarSubalgebra ℂ Algebra where
  toSubalgebra := (Polynomial.aeval coordinate : Polynomial ℂ →ₐ[ℂ] Algebra).range
  star_mem' := by
    intro g hg
    obtain ⟨p, rfl⟩ := (Polynomial.aeval coordinate : Polynomial ℂ →ₐ[ℂ] Algebra).mem_range.mp hg
    clear hg
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, star_add]
      exact (Polynomial.aeval coordinate : Polynomial ℂ →ₐ[ℂ] Algebra).range.add_mem hp hq
    | monomial n c =>
      refine ⟨Polynomial.monomial n (star c), ?_⟩
      ext x
      simp [Polynomial.aeval_continuousMap_apply, coordinate]

theorem polynomialStarAlgebra_separates :
    polynomialStarAlgebra.SeparatesPoints := by
  intro x y hxy
  refine ⟨coordinate, ⟨coordinate, ?_, rfl⟩, ?_⟩
  · exact ⟨Polynomial.X, Polynomial.aeval_X coordinate⟩
  · intro h
    apply hxy
    apply Subtype.ext
    exact Complex.ofReal_injective h

theorem polynomialEval_dense : DenseRange polynomialEval := by
  have hc := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    polynomialStarAlgebra polynomialStarAlgebra_separates
  have hd : Dense (polynomialStarAlgebra : Set Algebra) := by
    rw [dense_iff_closure_eq]
    exact congrArg (fun S : StarSubalgebra ℂ Algebra => (S : Set Algebra)) hc
  apply hd.mono
  intro g hg
  obtain ⟨p, rfl⟩ := (Polynomial.aeval coordinate : Polynomial ℂ →ₐ[ℂ] Algebra).mem_range.mp hg
  exact polynomial_aeval_mem_range p

variable (a : ℕ → ℂ)

def coefficientFunctional : Coeffs →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ a

@[simp]
theorem coefficientFunctional_single (n : ℕ) (c : ℂ) :
    coefficientFunctional a (Finsupp.single n c) = c * a n := by
  simp [coefficientFunctional, smul_eq_mul]

theorem exact_on_coefficients (φ : Algebra →L[ℂ] ℂ)
    (hφ : ∀ n : ℕ, φ (coordinate ^ n) = a n) (p : Coeffs) :
    φ (polynomialEval p) = coefficientFunctional a p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single n c => simp [hφ, smul_eq_mul]

/-- Every bounded formal polynomial functional extends continuously.
No injectivity assumption on polynomial evaluation is needed:
the bound forces it to vanish on the kernel. -/
theorem exists_extension_of_polynomial_bound (C : ℝ)
    (h : ∀ p : Coeffs, ‖coefficientFunctional a p‖ ≤ C * ‖polynomialEval p‖) :
    ∃ φ : Algebra →L[ℂ] ℂ, ∀ n : ℕ, φ (coordinate ^ n) = a n := by
  let φ := (coefficientFunctional a).extendOfNorm polynomialEval
  refine ⟨φ, ?_⟩
  intro n
  have he := LinearMap.extendOfNorm_eq (f := coefficientFunctional a)
    (e := polynomialEval) polynomialEval_dense ⟨C, h⟩ (Finsupp.single n (1 : ℂ))
  simpa [φ] using he

theorem polynomial_bound_of_extension (φ : Algebra →L[ℂ] ℂ)
    (hφ : ∀ n : ℕ, φ (coordinate ^ n) = a n) :
    ∀ p : Coeffs, ‖coefficientFunctional a p‖ ≤ ‖φ‖ * ‖polynomialEval p‖ := by
  intro p
  rw [← exact_on_coefficients a φ hφ p]
  exact φ.le_opNorm _

theorem unique_extension (φ ψ : Algebra →L[ℂ] ℂ)
    (hφ : ∀ n : ℕ, φ (coordinate ^ n) = a n)
    (hψ : ∀ n : ℕ, ψ (coordinate ^ n) = a n) : φ = ψ := by
  apply ContinuousLinearMap.ext
  intro g
  refine polynomialEval_dense.induction_on g (isClosed_eq φ.continuous ψ.continuous) ?_
  intro p
  rw [exact_on_coefficients a φ hφ, exact_on_coefficients a ψ hψ]

/-- The positive atomic evaluation state has exactly its mass as norm. -/
theorem evalCLM_norm {ι : Type*} (D : GrammyAndPrimes.AtomicMoments.AtomicState ι) :
    ‖evalCLM D‖ = GrammyAndPrimes.AtomicMoments.mass D := by
  let A := GrammyAndPrimes.AtomicMoments.mass D
  have hA : 0 ≤ A := (GrammyAndPrimes.AtomicMoments.mass_pos D).le
  apply le_antisymm
  · exact (evalCLM D).opNorm_le_bound hA (eval_bound D)
  · have he := eval_power D 0
    rw [pow_zero, GrammyAndPrimes.AtomicMoments.raw_zero] at he
    have h := (evalCLM D).le_opNorm (1 : Algebra)
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA] at h
    have h1 : ‖(1 : Algebra)‖ ≤ 1 := by
      apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro x
      simp
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg (evalCLM D)))

#print axioms polynomialStarAlgebra
#print axioms polynomialStarAlgebra_separates
#print axioms polynomialEval_dense
#print axioms exact_on_coefficients
#print axioms exists_extension_of_polynomial_bound
#print axioms polynomial_bound_of_extension
#print axioms unique_extension
#print axioms evalCLM_norm

end GrammyAndPrimes.IntervalAlgebra

namespace GrammyAndPrimes.ExactXiState
open GrammyAndPrimes.IntervalAlgebra

/-- The complete, actual xi sequence defines a bounded polynomial
functional exactly when RH holds. -/
theorem rh_iff_polynomial_bound {C : ℂ} (hh : HadamardContract C) :
    RiemannHypothesis ↔ ∃ K : ℝ, ∀ p : Coeffs,
      ‖coefficientFunctional rawMoment p‖ ≤ K * ‖polynomialEval p‖ := by
  constructor
  · intro hRH
    obtain ⟨φ, hφ⟩ := (rh_iff_concrete_interval_state hh).mp hRH
    exact ⟨‖φ‖, polynomial_bound_of_extension rawMoment φ hφ⟩
  · rintro ⟨K, hK⟩
    exact (rh_iff_concrete_interval_state hh).mpr
      (exists_extension_of_polynomial_bound rawMoment K hK)

/-- The optimal constant is the modulus of the zeroth raw coefficient. -/
theorem rh_iff_sharp_polynomial_bound {C : ℂ} (hh : HadamardContract C) :
    RiemannHypothesis ↔ ∀ p : Coeffs,
      ‖coefficientFunctional rawMoment p‖ ≤ ‖rawMoment 0‖ * ‖polynomialEval p‖ := by
  constructor
  · intro hRH
    let D := atomicStateOfHadamard hh hRH
    have hφ (n : ℕ) : evalCLM D (coordinate^n) = rawMoment n := by
      rw [eval_power]
      exact (atomicRaw_eq_rawMoment hh hRH n).symm
    have hb := polynomial_bound_of_extension rawMoment (evalCLM D) hφ
    rw [evalCLM_norm] at hb
    have ha : ‖rawMoment 0‖ = GrammyAndPrimes.AtomicMoments.mass D := by
      rw [← atomicMass_eq_rawMoment hh hRH, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (GrammyAndPrimes.AtomicMoments.mass_pos D).le]
    rwa [ha]
  · intro h
    exact (rh_iff_polynomial_bound hh).mpr ⟨‖rawMoment 0‖, h⟩

theorem unique_concrete_state_of_rh {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) :
    ∃! φ : Algebra →L[ℂ] ℂ, ∀ n : ℕ, φ (coordinate ^ n) = rawMoment n := by
  obtain ⟨φ, hφ⟩ := (rh_iff_concrete_interval_state hh).mp hRH
  exact ⟨φ, hφ, fun ψ hψ => unique_extension rawMoment ψ φ hψ hφ⟩

/-- Failure of RH gives a finite polynomial violating any proposed
uniform bound. The theorem does not specify an effective degree. -/
theorem polynomial_witness_of_not_rh {C : ℂ} (hh : HadamardContract C)
    (hn : ¬ RiemannHypothesis) (K : ℝ) :
    ∃ p : Coeffs, K * ‖polynomialEval p‖ < ‖coefficientFunctional rawMoment p‖ := by
  by_contra h
  apply hn
  apply (rh_iff_polynomial_bound hh).mpr
  refine ⟨K, fun p => le_of_not_gt ?_⟩
  exact fun hp => h ⟨p, hp⟩

#print axioms rh_iff_polynomial_bound
#print axioms rh_iff_sharp_polynomial_bound
#print axioms unique_concrete_state_of_rh
#print axioms polynomial_witness_of_not_rh

end GrammyAndPrimes.ExactXiState

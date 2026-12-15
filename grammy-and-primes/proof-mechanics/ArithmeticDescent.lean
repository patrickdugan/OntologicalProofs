import Neoplatonic.LocalConfluence
import Neoplatonic.RH
import Mathlib.Tactic

/-!
# Arithmetic descent of a two-root contrast: Eisenstein coordinates

Pairs (a,b) represent a+bζ with ζ²+ζ+1=0. The following ring identities
give a concrete rank-preserving transport and its exact norm budget.
The general prime-conductor construction is proved in the research note.
No claim is made that these identities are the full arithmetic tensor
geometry or theta-lift constructions.
-/

namespace GrammyAndPrimes.ArithmeticDescent
open Neoplatonic

section Coordinates
variable {R : Type*} [CommRing R]

def emul (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def enorm (x : R × R) : R :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def econj (x : R × R) : R × R :=
  (x.1 - x.2, -x.2)

def escale (c : R) (x : R × R) : R × R :=
  (c * x.1, c * x.2)

/-- Two root labels, 1 and ζ, give the coefficient difference (1,-1). -/
def contrast (R : Type*) [CommRing R] : R × R := (1, -1)

theorem contrast_norm : enorm (contrast R) = (3 : R) := by
  simp [enorm, contrast] <;> ring

theorem norm_multiplicative (x y : R × R) :
    enorm (emul x y) = enorm x * enorm y := by
  simp [enorm, emul] <;> ring

theorem norm_conjugate (x : R × R) :
    emul x (econj x) = (enorm x, 0) := by
  apply Prod.ext <;> simp [emul, econj, enorm] <;> ring

theorem mul_assoc (x y z : R × R) :
    emul (emul x y) z = emul x (emul y z) := by
  apply Prod.ext <;> simp [emul] <;> ring

/-- Multiplication by a+bζ has matrix [[a,-b],[b,a-b]], with determinant N. -/
theorem norm_is_determinant (x : R × R) :
    x.1 * (x.1 - x.2) - (-x.2) * x.2 = enorm x := by
  unfold enorm
  ring

theorem norm_scaled (c : R) (x : R × R) :
    enorm (escale c x) = c ^ 2 * enorm x := by
  simp [enorm, escale] <;> ring

/-- Scalar prime tags pay exactly the corresponding degree-two norm cost. -/
theorem tagged_contrast_norm (c : R) :
    enorm (escale c (contrast R)) = 3 * c ^ 2 := by
  rw [norm_scaled, contrast_norm]
  ring

/-- Character evaluation in any algebra containing a primitive cube root. -/
def evaluate (w : R) (x : R × R) : R := x.1 + x.2 * w

theorem evaluation_preserves_mul (w : R) (hw : w ^ 2 + w + 1 = 0)
    (x y : R × R) :
    evaluate w (emul x y) = evaluate w x * evaluate w y := by
  unfold evaluate emul
  dsimp
  linear_combination -x.2 * y.2 * hw

theorem contrast_evaluates (w : R) :
    evaluate w (contrast R) = 1 - w := by
  simp [evaluate, contrast] <;> ring

/-- No positive-characteristic exception other than the conductor itself
can collapse a primitive cubic character to the trivial character. -/
theorem root_ne_one (w : R) (hw : w ^ 2 + w + 1 = 0)
    (h3 : (3 : R) ≠ 0) : w ≠ 1 := by
  intro h
  subst w
  apply h3
  linear_combination hw

theorem evaluation_detects_contrast (w : R)
    (hw : w ^ 2 + w + 1 = 0) (h3 : (3 : R) ≠ 0) :
    evaluate w (contrast R) ≠ 0 := by
  rw [contrast_evaluates]
  exact sub_ne_zero.mpr (Ne.symm (root_ne_one w hw h3))

end Coordinates

section Field
variable {F : Type*} [Field F]

/-- The two coordinates survive modulo EVERY prime, even the ramified one. -/
theorem contrast_nonzero : contrast F ≠ (0, 0) := by
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

/-- At any auxiliary prime q≠3, transport by the contrast is injective. -/
theorem contrast_transport_injective (h3 : (3 : F) ≠ 0) :
    Function.Injective (emul (contrast F)) := by
  intro x y h
  have h1 : x.1 + x.2 = y.1 + y.2 := by
    have e := congrArg Prod.fst h
    simp [emul, contrast] at e
    linear_combination e
  have h2 : -x.1 + 2 * x.2 = -y.1 + 2 * y.2 := by
    have e := congrArg Prod.snd h
    simp [emul, contrast] at e
    linear_combination e
  have ha : (3 : F) * (x.1 - y.1) = 0 := by
    linear_combination 2 * h1 - h2
  have hb : (3 : F) * (x.2 - y.2) = 0 := by
    linear_combination h1 + h2
  exact Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h3))
    (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left h3))

/-- Forgetting the label permutation while retaining an invariant scalar
linear observation erases the antisymmetric defect in characteristic ≠2. -/
theorem symmetric_scalar_annihilates_contrast
    (f : F × F → F) (swapInvariant : ∀ a b : F, f (a,b) = f (b,a))
    (odd : ∀ x : F × F, f (-x.1,-x.2) = - f x)
    (h2 : (2 : F) ≠ 0) : f (contrast F) = 0 := by
  have hswap : f ((1 : F), -1) = f (-1, 1) := swapInvariant 1 (-1)
  have hneg : f ((-1 : F), 1) = - f (1,-1) := by
    simpa using odd (1,-1)
  have hz : (2 : F) * f (1,-1) = 0 := by
    linear_combination hswap + hneg
  exact (mul_eq_zero.mp hz).resolve_left h2

end Field

section Naturality

/-- Label-invariant additive observations of a root contrast vanish even
in characteristic two as soon as there is a third distinct label.
The hypotheses say the observations are differences (cocycle) and all
ordered pairs of distinct labels are indistinguishable. -/
theorem invariant_cocycle_zero {α A : Type*} [AddGroup A]
    (obs : α → α → A)
    (cocycle : ∀ x y z, obs x y + obs y z = obs x z)
    (uniform : ∀ x y u v, x ≠ y → u ≠ v → obs x y = obs u v)
    (r s t : α) (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t) :
    obs r s = 0 := by
  have h := cocycle r s t
  rw [uniform s t r s hst hrs, uniform r t r s hrt hrs] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

end Naturality

section Expansion

/-- Equip the same natural-number arithmetic with an independent priority
relation. Both 0 and 1 are roots; every pair shares a later effect. -/
def twoRootPrior (a b : ℕ) : Prop := a < b ∧ 2 ≤ b

theorem two_root_wf : WellFounded twoRootPrior := by
  refine Subrelation.wf ?_ Nat.lt_wfRel.wf
  intro a b h
  exact h.1

theorem zero_root : Root twoRootPrior 0 := by
  rintro ⟨x, hx⟩
  have h := hx.2
  omega

theorem one_root : Root twoRootPrior 1 := by
  rintro ⟨x, hx⟩
  have h := hx.2
  omega

theorem two_root_common_effect :
    ∀ a b : ℕ, ∃ c, Reach twoRootPrior a c ∧ Reach twoRootPrior b c := by
  intro a b
  refine ⟨max a b + 2, ?_, ?_⟩
  · exact Reach.step (Reach.refl a) ⟨by omega, by omega⟩
  · exact Reach.step (Reach.refl b) ⟨by omega, by omega⟩

theorem two_root_no_first : ¬ ∃ g, FirstPrinciple twoRootPrior g := by
  rintro ⟨g,hg⟩
  have h0 := ancestor_of_root_eq zero_root (hg.2 0)
  have h1 := ancestor_of_root_eq one_root (hg.2 1)
  omega

/-- Works with any already-established arithmetic proposition, on the
unchanged natural-number carrier. Even an injective realization of every
natural is present (the identity). There is no claim of independence of RH
from ZFC; this is an explicit counterexample to an unconstrained relation. -/
theorem arithmetic_expansion_with_two_roots (P : Prop) (hP : P) :
    P ∧ WellFounded twoRootPrior ∧
      (∀ a b : ℕ, ∃ c, Reach twoRootPrior a c ∧ Reach twoRootPrior b c) ∧
      (∃ f : ℕ → ℕ, Function.Injective f) ∧
      (¬ ∃ g, FirstPrinciple twoRootPrior g) :=
  ⟨hP, two_root_wf, two_root_common_effect,
    ⟨id, fun _ _ h => h⟩, two_root_no_first⟩

theorem rh_expansion_with_two_roots (hRH : RiemannHypothesis) :
    RiemannHypothesis ∧ WellFounded twoRootPrior ∧
      (∀ a b : ℕ, ∃ c, Reach twoRootPrior a c ∧ Reach twoRootPrior b c) ∧
      (∃ f : ℕ → ℕ, Function.Injective f) ∧
      (¬ ∃ g, FirstPrinciple twoRootPrior g) :=
  arithmetic_expansion_with_two_roots RiemannHypothesis hRH

end Expansion

#print axioms contrast_norm
#print axioms norm_multiplicative
#print axioms norm_conjugate
#print axioms mul_assoc
#print axioms norm_is_determinant
#print axioms norm_scaled
#print axioms tagged_contrast_norm
#print axioms evaluation_preserves_mul
#print axioms contrast_evaluates
#print axioms root_ne_one
#print axioms evaluation_detects_contrast
#print axioms contrast_nonzero
#print axioms contrast_transport_injective
#print axioms symmetric_scalar_annihilates_contrast
#print axioms invariant_cocycle_zero
#print axioms two_root_wf
#print axioms zero_root
#print axioms one_root
#print axioms two_root_common_effect
#print axioms two_root_no_first
#print axioms arithmetic_expansion_with_two_roots
#print axioms rh_expansion_with_two_roots

end GrammyAndPrimes.ArithmeticDescent

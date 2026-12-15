import Neoplatonic.ArithmeticLogos.InitialState

/-!
# GAP-DEC-14: shifted Chebyshev coordinates and the Cayley transform

The finite polynomial transform, two-root identity, and analytic
disk criterion are kept separate so their dependencies are auditable.
-/

noncomputable section
namespace GrammyAndPrimes.ChebyshevLogos
open Polynomial Complex Filter Set
open scoped Polynomial Topology NNReal ENNReal
open GrammyAndPrimes.ExactXiState

/-- The shifted first-kind Chebyshev polynomial, defined by recurrence. -/
def shifted : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => 2 * X - 1
  | n + 2 => (4 * X - 2) * shifted (n + 1) - shifted n

theorem shifted_eval_two_roots (t q p : ℂ)
    (hprod : q*p = 1) (hsum : q+p = 4*t-2) (n : ℕ) :
    (shifted n).eval t = (q^n+p^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [shifted]
  | one =>
    simp [shifted]
    linear_combination -hsum / 2
  | more n h0 h1 =>
    rw [shifted]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, h0, h1]
    rw [← hsum]
    simp only [pow_succ]
    linear_combination ((q^n + p^n)/2)*hprod

/-- Exact rational generating kernel of the same recurrence. -/
theorem two_root_generating_kernel (r t q p : ℂ)
    (hprod : q*p = 1) (hsum : q+p = 4*t-2)
    (hr : 1+r ≠ 0) (hq : 1-r*q ≠ 0) (hp : 1-r*p ≠ 0) :
    1/(1-r*q)+1/(1-r*p)-1 =
      ((1-r)/(1+r))/(1-(4*r/(1+r)^2)*t) := by
  have he : (1-r*q)*(1-r*p)=(1+r)^2-4*r*t := by
    linear_combination r^2*hprod-r*hsum
  have hd : (1+r)^2-4*r*t ≠ 0 := by
    rw [← he]
    exact mul_ne_zero hq hp
  have hf : 1-(4*r/(1+r)^2)*t = ((1+r)^2-4*r*t)/(1+r)^2 := by
    field_simp [hr] <;> ring
  calc
    _ = (1-r^2)/((1-r*q)*(1-r*p)) := by
      field_simp [hq,hp]
      linear_combination -r^2*hprod
    _ = (1-r^2)/((1+r)^2-4*r*t) := by rw [he]
    _ = _ := by rw [hf]; field_simp [hr,hd] <;> ring

/-- The half-plane to disk map, which is its own inverse. -/
def cayley (z : ℂ) : ℂ := (1-z)/(1+z)

def diskPoint (r : ℂ) : ℂ := 1/2 + cayley r

def warp (r : ℂ) : ℂ := 4*r/(1+r)^2

theorem one_add_ne_of_re_pos (z : ℂ) (hz : 0 < z.re) : 1+z ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith

theorem cayley_den_ne (z : ℂ) (hz : 1+z ≠ 0) : 1+cayley z ≠ 0 := by
  have h : 1+cayley z = 2/(1+z) := by
    unfold cayley
    field_simp [hz] <;> ring
  rw [h]
  exact div_ne_zero two_ne_zero hz

theorem cayley_involutive (z : ℂ) (hz : 1+z ≠ 0) :
    cayley (cayley z) = z := by
  have h : 1+cayley z = 2/(1+z) := by
    unfold cayley
    field_simp [hz] <;> ring
  have h' : 1-cayley z = 2*z/(1+z) := by
    unfold cayley
    field_simp [hz] <;> ring
  change (1-cayley z)/(1+cayley z) = z
  rw [h,h']
  field_simp [hz] <;> ring

theorem cayley_norm_lt (z : ℂ) (hz : 0 < z.re) : ‖cayley z‖ < 1 := by
  have hden := one_add_ne_of_re_pos z hz
  unfold cayley
  rw [norm_div]
  apply (div_lt_iff₀ (norm_pos_iff.mpr hden)).mpr
  rw [one_mul, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im]
  nlinarith

theorem warp_identity (r : ℂ) (hr : 1+r ≠ 0) :
    warp r = 1-(diskPoint r-(1/2 : ℂ))^2 := by
  unfold warp diskPoint cayley
  field_simp [hr] <;> ring

theorem cayley_analytic {z : ℂ} (hz : 1+z ≠ 0) :
    AnalyticAt ℂ cayley z := by
  have ha : AnalyticAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  have hb : AnalyticAt ℂ (fun w : ℂ => 1+w) z := by fun_prop
  exact ha.div hb hz

theorem diskPoint_zero : diskPoint 0 = 3/2 := by norm_num [diskPoint,cayley]

theorem diskPoint_analyticAt_zero : AnalyticAt ℂ diskPoint 0 :=
  analyticAt_const.add (cayley_analytic (by norm_num))

/-- The actual xi germ in the Cayley coordinate. This definition
uses no RH, zero table or candidate interval functional. -/
def diskGerm (r : ℂ) : ℂ :=
  rawMoment 0 / 2 + (deriv xi (diskPoint r) / xi (diskPoint r)) / 4

theorem diskGerm_analytic : AnalyticAt ℂ diskGerm 0 := by
  have hn : xi (diskPoint 0) ≠ 0 := by
    rw [diskPoint_zero]
    exact xi_right_ne_zero (by norm_num)
  have ha : AnalyticAt ℂ (fun r => deriv xi (diskPoint r)) 0 :=
    (xi_analytic (diskPoint 0)).deriv.comp diskPoint_analyticAt_zero
  have hb : AnalyticAt ℂ (fun r => xi (diskPoint r)) 0 :=
    (xi_analytic (diskPoint 0)).comp diskPoint_analyticAt_zero
  exact analyticAt_const.add ((ha.div hb hn).div analyticAt_const (by norm_num))

/-- The analytic converse: holomorphic continuation to the unit disk
of this particular germ is sufficient for RH. -/
theorem rh_of_disk_extension (U : ℂ → ℂ)
    (hU : AnalyticOnNhd ℂ U (Metric.ball 0 1))
    (hmatch : diskGerm =ᶠ[𝓝 (0 : ℂ)] U) :
    RiemannHypothesis := by
  let D : Set ℂ := {s : ℂ | (1/2 : ℝ) < s.re}
  let Q : ℂ → ℂ := fun s => cayley (s-(1/2 : ℂ))
  let J : ℂ → ℂ := fun s => 4*(U (Q s)-rawMoment 0/2)
  have hQanalytic (s : ℂ) (hs : s ∈ D) : AnalyticAt ℂ Q s := by
    have hz : 0 < (s-(1/2 : ℂ)).re := by
      change (1/2 : ℝ) < s.re at hs
      simp [Complex.sub_re]
      linarith
    have h := cayley_analytic (one_add_ne_of_re_pos _ hz)
    exact h.comp (f := fun s : ℂ => s-(1/2 : ℂ)) (by fun_prop)
  have hQmem (s : ℂ) (hs : s ∈ D) : Q s ∈ Metric.ball 0 1 := by
    have hz : 0 < (s-(1/2 : ℂ)).re := by
      change (1/2 : ℝ) < s.re at hs
      simp [Complex.sub_re]
      linarith
    simpa [Metric.mem_ball, dist_eq_norm, Q] using cayley_norm_lt _ hz
  have hJ : AnalyticOnNhd ℂ J D := by
    intro s hs
    have h := (hU _ (hQmem s hs)).comp (f := Q) (hQanalytic s hs)
    exact analyticAt_const.mul (h.sub analyticAt_const)
  have hbase : (3/2 : ℂ) ∈ D := by norm_num [D]
  have hQ0 : Q (3/2 : ℂ) = 0 := by norm_num [Q,cayley]
  have hQt : Tendsto Q (𝓝 (3/2 : ℂ)) (𝓝 (0 : ℂ)) := by
    have h := (hQanalytic _ hbase).continuousAt.tendsto
    rwa [hQ0] at h
  have hright : ∀ᶠ s in 𝓝 (3/2 : ℂ), (1 : ℝ) < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hloc : deriv xi =ᶠ[𝓝 (3/2 : ℂ)] xi * J := by
    filter_upwards [hmatch.comp_tendsto hQt, hright] with s hm hs
    have hz : 0 < (s-(1/2 : ℂ)).re := by simp [Complex.sub_re]; linarith
    have hp : diskPoint (Q s) = s := by
      unfold diskPoint Q
      rw [cayley_involutive _ (one_add_ne_of_re_pos _ hz)]
      ring
    have hn := xi_right_ne_zero hs.le
    change diskGerm (Q s) = U (Q s) at hm
    unfold diskGerm at hm
    rw [hp] at hm
    change deriv xi s = xi s * (4*(U (Q s)-rawMoment 0/2))
    rw [← hm]
    have he : 4*(rawMoment 0/2 + deriv xi s / xi s / 4 - rawMoment 0/2) =
        deriv xi s / xi s := by ring
    rw [he, mul_comm, div_mul_cancel₀ _ hn]
  have hd : AnalyticOnNhd ℂ (deriv xi) D := fun s _ => (xi_analytic s).deriv
  have hp : AnalyticOnNhd ℂ (xi * J) D :=
    (show AnalyticOnNhd ℂ xi D from fun s _ => xi_analytic s).mul hJ
  have hconn : IsPreconnected D := (convex_halfSpace_re_gt (1/2)).isPreconnected
  have hopen : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hall := hd.eqOn_of_preconnected_of_eventuallyEq hp hconn hbase hloc
  have hnz : ∀ s ∈ D, xi s ≠ 0 := by
    intro s hs
    have h1 : xi 1 ≠ 0 := by rw [xi_one]; norm_num
    exact GrammyAndPrimes.AnalyticLogos.no_zero_of_logderivative_germ
      (xi_analytic s) (hJ s hs)
      (GrammyAndPrimes.AnalyticLogos.finite_order xi_analytic h1 s)
      (eventually_of_mem (hopen.mem_nhds hs) hall)
  intro s hz ht hpole
  have hx := xi_critical_zero s ⟨hz,ht,hpole⟩
  by_contra hre
  rcases lt_or_gt_of_ne hre with h | h
  · have hs : (1-s : ℂ) ∈ D := by
      change (1/2 : ℝ) < (1-s).re
      simp only [Complex.sub_re,Complex.one_re]
      linarith
    exact hnz _ hs (by rw [xi_symm,hx])
  · exact hnz s h hx

def diskSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  Classical.choose diskGerm_analytic

theorem diskSeries_valid : HasFPowerSeriesAt diskGerm diskSeries 0 :=
  Classical.choose_spec diskGerm_analytic

def diskMoment (n : ℕ) : ℂ := diskSeries n (fun _ => 1)

/-- A radius of convergence of at least one already forces RH. -/
theorem rh_of_diskSeries_radius (h : (1 : ℝ≥0∞) ≤ diskSeries.radius) :
    RiemannHypothesis := by
  apply rh_of_disk_extension diskSeries.sum
  · intro r hr
    apply diskSeries.analyticOnNhd r
    apply mem_eball_zero_iff.mpr
    have hn : ‖r‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hr
    have he : (‖r‖₊ : ℝ≥0∞) < 1 := by exact_mod_cast hn
    exact he.trans_le h
  · filter_upwards [diskSeries_valid.eventually_hasSum_sub] with r hr
    simpa [FormalMultilinearSeries.sum, sub_zero] using hr.tsum_eq.symm

theorem rh_of_diskMoment_bound (K : ℝ)
    (h : ∀ n, ‖diskMoment n‖ ≤ K) : RiemannHypothesis := by
  apply rh_of_diskSeries_radius
  have hb : ((1 : ℝ≥0) : ℝ≥0∞) ≤ diskSeries.radius := by
    apply diskSeries.le_radius_of_bound K
    intro n
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    change ‖diskMoment n‖ * ((1 : ℝ≥0) : ℝ)^n ≤ K
    rw [NNReal.coe_one, one_pow, mul_one]
    exact h n
  simpa using hb

#print axioms shifted_eval_two_roots
#print axioms two_root_generating_kernel
#print axioms cayley_involutive
#print axioms cayley_norm_lt
#print axioms warp_identity
#print axioms diskGerm_analytic
#print axioms rh_of_disk_extension
#print axioms rh_of_diskSeries_radius
#print axioms rh_of_diskMoment_bound

end GrammyAndPrimes.ChebyshevLogos


namespace GrammyAndPrimes.ChebyshevLogos
open Polynomial Complex Filter Set
open scoped Polynomial Topology NNReal ENNReal
open GrammyAndPrimes.ExactXiState

/-- Cayley roots of the centered-square spectral coordinate. -/
def centered (ρ : XiZero) : ℂ := ρ.1-(1/2 : ℂ)
def rootA (ρ : XiZero) : ℂ := cayley (centered ρ)
def rootB (ρ : XiZero) : ℂ := cayley (-centered ρ)

theorem centered_re_interval (ρ : XiZero) :
    -(1/2 : ℝ) < (centered ρ).re ∧ (centered ρ).re < 1/2 := by
  obtain ⟨hl,hu⟩ := xi_zero_strip ρ
  simp [centered, Complex.sub_re]
  constructor <;> linarith

private theorem one_add_ne_of_strip (z : ℂ) (hz : -(1/2 : ℝ) < z.re) :
    1+z ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith

theorem roots_product (ρ : XiZero) : rootA ρ * rootB ρ = 1 := by
  let z := centered ρ
  have ha := one_add_ne_of_strip z (centered_re_interval ρ).1
  have hb : 1-z ≠ 0 := by
    have h : -(1/2 : ℝ) < (-z).re := by
      rw [Complex.neg_re]
      linarith [(centered_re_interval ρ).2]
    simpa [sub_eq_add_neg] using one_add_ne_of_strip (-z) h
  change (1-z)/(1+z)*((1-(-z))/(1+(-z))) = 1
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp [ha,hb]

theorem roots_sum (ρ : XiZero) : rootA ρ + rootB ρ = 4*centeredNode ρ-2 := by
  let z := centered ρ
  have ha := one_add_ne_of_strip z (centered_re_interval ρ).1
  have hb : 1-z ≠ 0 := by
    have h : -(1/2 : ℝ) < (-z).re := by
      rw [Complex.neg_re]
      linarith [(centered_re_interval ρ).2]
    simpa [sub_eq_add_neg] using one_add_ne_of_strip (-z) h
  have hd : 1-z^2 ≠ 0 := centeredDen_ne_zero ρ
  change (1-z)/(1+z)+(1-(-z))/(1+(-z)) = 4*(1-z^2)⁻¹-2
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp [ha,hb,hd] <;> ring

theorem root_norm_le_three (z : ℂ) (hz : -(1/2 : ℝ) < z.re) :
    ‖cayley z‖ ≤ 3 := by
  have hn := one_add_ne_of_strip z hz
  unfold cayley
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im]
  have h := mul_nonneg (show 0 ≤ z.re+1/2 by linarith)
    (show 0 ≤ z.re+2 by linarith)
  nlinarith [sq_nonneg z.im]

theorem rootA_bound (ρ : XiZero) : ‖rootA ρ‖ ≤ 4 :=
  (root_norm_le_three _ (centered_re_interval ρ).1).trans (by norm_num)

theorem rootB_bound (ρ : XiZero) : ‖rootB ρ‖ ≤ 4 := by
  apply (root_norm_le_three _ ?_).trans (by norm_num)
  rw [Complex.neg_re]
  linarith [(centered_re_interval ρ).2]

theorem cayley_norm_one_of_re_zero (z : ℂ) (hz : z.re = 0) :
    ‖cayley z‖ = 1 := by
  have hn := one_add_ne_of_strip z (by rw [hz]; norm_num)
  have he : ‖1-z‖ = ‖1+z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, hz]
  unfold cayley
  rw [norm_div, he, div_self (norm_ne_zero_iff.mpr hn)]

theorem roots_norm_one_of_rh (hRH : RiemannHypothesis) (ρ : XiZero) :
    ‖rootA ρ‖ = 1 ∧ ‖rootB ρ‖ = 1 := by
  have h : (centered ρ).re = 0 := by
    simp [centered, Complex.sub_re, xi_zero_line_of_rh hRH ρ.2]
  exact ⟨cayley_norm_one_of_re_zero _ h,
    cayley_norm_one_of_re_zero _ (by simp [Complex.neg_re,h])⟩

/-- The finite polynomial transformation of the raw arithmetic data. -/
def traceMoment (n : ℕ) : ℂ :=
  GrammyAndPrimes.IntervalAlgebra.coefficientFunctional rawMoment
    (shifted n).toFinsupp.coeff

private theorem eval_family_summable {C : ℂ} (hh : HadamardContract C)
    (p : Polynomial ℂ) :
    Summable (fun ρ : XiZero => centeredWeight ρ * p.eval (centeredNode ρ)) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    p.continuous.continuousOn
  apply Summable.of_norm_bounded ((centeredWeight_norm_summable hh).mul_right K)
  intro ρ
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply hK
  simpa [Metric.mem_closedBall,dist_eq_norm] using centeredNode_norm_le ρ

theorem polynomial_from_centered_sum {C : ℂ} (hh : HadamardContract C)
    (p : Polynomial ℂ) :
    GrammyAndPrimes.IntervalAlgebra.coefficientFunctional rawMoment p.toFinsupp.coeff =
      ∑' ρ : XiZero, centeredWeight ρ * p.eval (centeredNode ρ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.toFinsupp_add, AddMonoidAlgebra.coeff_add, map_add, hp, hq]
    simp only [Polynomial.eval_add,mul_add]
    exact ((eval_family_summable hh p).tsum_add (eval_family_summable hh q)).symm
  | monomial n c =>
    rw [Polynomial.toFinsupp_monomial, AddMonoidAlgebra.coeff_single,
      GrammyAndPrimes.IntervalAlgebra.coefficientFunctional_single,
      rawMoment_centered_all hh n]
    unfold GrammyAndPrimes.AtomicSeries.powerCoeff
    rw [← tsum_mul_left]
    apply tsum_congr
    intro ρ
    rw [Polynomial.eval_monomial]
    ring

/-- Exact all-order equality of finite Chebyshev transforms and paired
Cayley powers, including complex off-line nodes. -/
theorem traceMoment_spectral {C : ℂ} (hh : HadamardContract C) (n : ℕ) :
    traceMoment n = ∑' ρ : XiZero, centeredWeight ρ *
      ((rootA ρ)^n+(rootB ρ)^n)/2 := by
  unfold traceMoment
  rw [polynomial_from_centered_sum hh]
  apply tsum_congr
  intro ρ
  rw [shifted_eval_two_roots _ _ _ (roots_product ρ) (roots_sum ρ)]
  ring

theorem traceMoment_bound {C : ℂ} (hh : HadamardContract C)
    (K : ℝ) (hK : 0 ≤ K)
    (ha : ∀ ρ : XiZero, ‖rootA ρ‖ ≤ K)
    (hb : ∀ ρ : XiZero, ‖rootB ρ‖ ≤ K) (n : ℕ) :
    ‖traceMoment n‖ ≤ (∑' ρ : XiZero, ‖centeredWeight ρ‖)*K^n := by
  rw [traceMoment_spectral hh]
  apply tsum_of_norm_bounded ((centeredWeight_norm_summable hh).hasSum.mul_right (K^n))
  intro ρ
  rw [norm_div,norm_mul]
  have he : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [he]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (ha ρ) n
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hb ρ) n
  have hc : ‖(rootA ρ)^n+(rootB ρ)^n‖ ≤ 2*K^n := by
    calc
      _ ≤ ‖(rootA ρ)^n‖+‖(rootB ρ)^n‖ := norm_add_le _ _
      _ ≤ 2*K^n := by rw [norm_pow,norm_pow]; linarith
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (centeredWeight ρ))]

theorem centered_mass_norm_of_rh {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) :
    (∑' ρ : XiZero, ‖centeredWeight ρ‖) = ‖rawMoment 0‖ := by
  have h : (fun ρ : XiZero => ‖centeredWeight ρ‖) = ordinateWeight := by
    funext ρ
    rw [centeredWeight_of_rh hRH, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ordinateWeight_pos ρ).le]
  rw [h]
  have he := (normalizer_atoms_of_rh hh hRH).tsum_eq
  rw [← Complex.ofReal_tsum] at he
  rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact tsum_nonneg (fun ρ => (ordinateWeight_pos ρ).le)

theorem traceMoment_sharp_of_rh {C : ℂ} (hh : HadamardContract C)
    (hRH : RiemannHypothesis) (n : ℕ) : ‖traceMoment n‖ ≤ ‖rawMoment 0‖ := by
  have h := traceMoment_bound hh 1 zero_le_one
    (fun ρ => (roots_norm_one_of_rh hRH ρ).1.le)
    (fun ρ => (roots_norm_one_of_rh hRH ρ).2.le) n
  simpa [centered_mass_norm_of_rh hh hRH] using h

/-- The formal finite-coefficient sequence has positive analytic
radius even before RH. The safe radius here is 1/4. -/
def traceSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (traceMoment n)

theorem traceSeries_radius {C : ℂ} (hh : HadamardContract C) :
    ((1/4 : ℝ≥0) : ℝ≥0∞) ≤ traceSeries.radius := by
  apply traceSeries.le_radius_of_bound (∑' ρ : XiZero, ‖centeredWeight ρ‖)
  intro n
  change ‖ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (traceMoment n)‖ *
    ((1/4 : ℝ≥0) : ℝ)^n ≤ _
  rw [ContinuousMultilinearMap.norm_mkPiRing]
  calc
    _ ≤ ((∑' ρ : XiZero, ‖centeredWeight ρ‖)*(4:ℝ)^n) *
        ((1/4 : ℝ≥0) : ℝ)^n :=
      mul_le_mul_of_nonneg_right (traceMoment_bound hh 4 (by norm_num)
        rootA_bound rootB_bound n) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

#print axioms roots_product
#print axioms roots_sum
#print axioms root_norm_le_three
#print axioms roots_norm_one_of_rh
#print axioms polynomial_from_centered_sum
#print axioms traceMoment_spectral
#print axioms traceMoment_bound
#print axioms traceMoment_sharp_of_rh
#print axioms traceSeries_radius

end GrammyAndPrimes.ChebyshevLogos


/-! The local analytic identification uses the already verified absolute
double-series theorem, at half-scaled Cayley nodes. -/
namespace GrammyAndPrimes.ChebyshevLogos
open Complex Filter Set
open scoped Topology NNReal ENNReal
open GrammyAndPrimes.ExactXiState
open GrammyAndPrimes.AtomicSeries

private theorem power_summable_four {ι : Type*} (a q : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (hq : ∀ i, ‖q i‖ ≤ 4)
    (n : ℕ) : Summable (fun i => a i * q i^n) := by
  apply Summable.of_norm_bounded (ha.mul_right ((4:ℝ)^n))
  intro i
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hq i) n) (norm_nonneg _)

private theorem double_series_four {ι : Type*} (a q : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (hq : ∀ i, ‖q i‖ ≤ 4)
    (r : ℂ) (hr : ‖r‖ < 1/4) :
    HasSum (fun n : ℕ => powerCoeff a q n * r^n) (GrammyAndPrimes.AtomicSeries.resolvent a q r) := by
  let q' : ι → ℂ := fun i => q i/2
  have hq' (i : ι) : ‖q' i‖ ≤ 2 := by
    dsimp [q']
    rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith [hq i]
  have hr' : ‖(2:ℂ)*r‖ < 1/2 := by
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith
  have h := double_series_identity a q' ha hq' (2*r) hr'
  have he : GrammyAndPrimes.AtomicSeries.resolvent a q' (2*r) = GrammyAndPrimes.AtomicSeries.resolvent a q r := by
    unfold GrammyAndPrimes.AtomicSeries.resolvent
    apply tsum_congr
    intro i
    dsimp [q']
    congr 2
    ring
  rw [he] at h
  apply h.congr_fun
  intro n
  unfold powerCoeff
  rw [← tsum_mul_right,← tsum_mul_right]
  apply tsum_congr
  intro i
  dsimp [q']
  calc
    a i * q i^n * r^n = a i*(q i*r)^n := by rw [mul_pow]; ring
    _ = a i*((q i/2)*(2*r))^n := by congr 2; ring
    _ = _ := by rw [mul_pow]; ring

private theorem resolvent_family_summable {ι : Type*} (a q : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (hq : ∀ i, ‖q i‖ ≤ 4)
    (r : ℂ) (hr : ‖r‖ < 1/4) :
    Summable (fun i => a i/(1-r*q i)) := by
  let d : ℝ := 1-‖r‖*4
  have hd : 0 < d := by dsimp [d]; linarith
  apply Summable.of_norm_bounded (ha.div_const d)
  intro i
  rw [norm_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) hd
  calc
    d ≤ 1-‖r*q i‖ := by
      rw [norm_mul]
      dsimp [d]
      linarith [mul_le_mul_of_nonneg_left (hq i) (norm_nonneg r)]
    _ ≤ ‖1-r*q i‖ := by
      simpa using norm_sub_norm_le (1:ℂ) (r*q i)

private theorem root_den_ne (q r : ℂ) (hq : ‖q‖ ≤ 4) (hr : ‖r‖ < 1/4) :
    1-r*q ≠ 0 := by
  intro he
  have h := congrArg norm (sub_eq_zero.mp he)
  rw [norm_mul,show ‖(1:ℂ)‖ = 1 by norm_num] at h
  have hc := mul_le_mul_of_nonneg_left hq (norm_nonneg r)
  linarith

private theorem traceMoment_pair_coeff {C : ℂ} (hh : HadamardContract C)
    (n : ℕ) :
    traceMoment n = (powerCoeff centeredWeight rootA n +
      powerCoeff centeredWeight rootB n)/2 := by
  rw [traceMoment_spectral hh]
  unfold powerCoeff
  rw [← (power_summable_four centeredWeight rootA
      (centeredWeight_norm_summable hh) rootA_bound n).tsum_add
    (power_summable_four centeredWeight rootB
      (centeredWeight_norm_summable hh) rootB_bound n), ← tsum_div_const]
  apply tsum_congr
  intro ρ
  ring

theorem trace_hasSum_pair {C : ℂ} (hh : HadamardContract C)
    (r : ℂ) (hr : ‖r‖ < 1/4) :
    HasSum (fun n : ℕ => traceMoment n*r^n)
      ((GrammyAndPrimes.AtomicSeries.resolvent centeredWeight rootA r+GrammyAndPrimes.AtomicSeries.resolvent centeredWeight rootB r)/2) := by
  have ha := centeredWeight_norm_summable hh
  have h := ((double_series_four centeredWeight rootA ha rootA_bound r hr).add
    (double_series_four centeredWeight rootB ha rootB_bound r hr)).div_const 2
  apply h.congr_fun
  intro n
  rw [traceMoment_pair_coeff hh]
  ring

/-- An actual convergent scalar generating identity, not merely the
formal recurrence, on a neighborhood of the arithmetic base point. -/
theorem trace_warp_germ {C : ℂ} (hh : HadamardContract C) :
    (fun r => traceSeries.sum r) =ᶠ[𝓝 (0:ℂ)]
      (fun r => (rawMoment 0+cayley r*germ (warp r))/2) := by
  have hw : ContinuousAt warp 0 := by
    unfold warp
    fun_prop (disch := norm_num)
  have hw0 : warp 0 = 0 := by norm_num [warp]
  have ht : Tendsto warp (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [hw0] using hw.tendsto
  have hn : ∀ᶠ r in 𝓝 (0:ℂ), ‖r‖ < 1/4 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/4)] with r hr
    simpa [Metric.mem_ball,dist_eq_norm] using hr
  filter_upwards [hn, ht.eventually (germ_hasSum_centered_near_zero hh)] with r hr hg
  have ha := centeredWeight_norm_summable hh
  have hsum := trace_hasSum_pair hh r hr
  have htrace : traceSeries.sum r =
      (GrammyAndPrimes.AtomicSeries.resolvent centeredWeight rootA r+GrammyAndPrimes.AtomicSeries.resolvent centeredWeight rootB r)/2 := by
    simpa [traceSeries,FormalMultilinearSeries.sum,smul_eq_mul,mul_comm] using hsum.tsum_eq
  have hA := resolvent_family_summable centeredWeight rootA ha rootA_bound r hr
  have hB := resolvent_family_summable centeredWeight rootB ha rootB_bound r hr
  have hleft := (hA.hasSum.add hB.hasSum).sub (centeredWeight_hasSum hh)
  have hright : HasSum (fun ρ : XiZero =>
      centeredWeight ρ/(1-warp r*centeredNode ρ)) (germ (warp r)) := by
    change HasSum (fun ρ : XiZero => (multiplicity ρ : ℂ) /
      (2*(1-warp r-(ρ.1-(1/2:ℂ))^2))) (germ (warp r)) at hg
    exact hg.congr_fun (fun ρ => centered_resolvent_term ρ (warp r))
  have hr1 : 1+r ≠ 0 := by
    intro h
    have he : r = -1 := by linear_combination h
    rw [he] at hr
    norm_num at hr
  have hmatch (ρ : XiZero) :
      centeredWeight ρ/(1-r*rootA ρ)+centeredWeight ρ/(1-r*rootB ρ)-centeredWeight ρ =
      cayley r*(centeredWeight ρ/(1-warp r*centeredNode ρ)) := by
    have he := two_root_generating_kernel r (centeredNode ρ) (rootA ρ) (rootB ρ)
      (roots_product ρ) (roots_sum ρ) hr1
      (root_den_ne _ _ (rootA_bound ρ) hr) (root_den_ne _ _ (rootB_bound ρ) hr)
    change centeredWeight ρ/(1-r*rootA ρ)+centeredWeight ρ/(1-r*rootB ρ)-centeredWeight ρ =
      ((1-r)/(1+r))*(centeredWeight ρ/(1-(4*r/(1+r)^2)*centeredNode ρ))
    calc
      _ = centeredWeight ρ*(1/(1-r*rootA ρ)+1/(1-r*rootB ρ)-1) := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [he]; simp only [div_eq_mul_inv]; ring
  have he := hleft.unique ((hright.mul_left (cayley r)).congr_fun hmatch)
  change GrammyAndPrimes.AtomicSeries.resolvent centeredWeight rootA r+GrammyAndPrimes.AtomicSeries.resolvent centeredWeight rootB r-rawMoment 0 =
    cayley r*germ (warp r) at he
  rw [htrace]
  linear_combination he/2

theorem diskGerm_warp_identity :
    diskGerm =ᶠ[𝓝 (0:ℂ)]
      (fun r => (rawMoment 0+cayley r*germ (warp r))/2) := by
  have ht : Tendsto diskPoint (𝓝 (0:ℂ)) (𝓝 (3/2:ℂ)) := by
    simpa only [diskPoint_zero] using diskPoint_analyticAt_zero.continuousAt.tendsto
  have hnear : ∀ᶠ r in 𝓝 (0:ℂ), (1:ℝ)<(diskPoint r).re :=
    ht.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  have hden : ∀ᶠ r in 𝓝 (0:ℂ), 1+r ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with r hr
    intro h
    have he : r = -1 := by linear_combination h
    simp [he] at hr
  filter_upwards [hnear,hden,germ_xi_identity.comp_tendsto ht] with r hr hd hs
  have he : diskPoint r-(1/2:ℂ) = cayley r := by unfold diskPoint; ring
  change deriv xi (diskPoint r) = xi (diskPoint r) *
    (2*(diskPoint r-(1/2:ℂ))*germ (1-(diskPoint r-(1/2:ℂ))^2)) at hs
  rw [← warp_identity r hd,he] at hs
  have hn := xi_right_ne_zero hr.le
  have hl : deriv xi (diskPoint r)/xi (diskPoint r) =
      2*cayley r*germ (warp r) := by
    apply (div_eq_iff hn).mpr
    rw [hs]
    ring
  unfold diskGerm
  rw [hl]
  ring

/-- Identifies the actual analytic germ with the finite polynomial
transform to every order. No RH hypothesis occurs. -/
theorem diskMoment_eq_traceMoment {C : ℂ} (hh : HadamardContract C) (n : ℕ) :
    diskMoment n = traceMoment n := by
  have hr : 0 < traceSeries.radius := by
    exact lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<((1/4:ℝ≥0):ℝ≥0∞))
      (traceSeries_radius hh)
  have ht := (traceSeries.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have he := diskSeries_valid.eq_formalMultilinearSeries_of_eventually ht
    (diskGerm_warp_identity.trans (trace_warp_germ hh).symm)
  rw [diskMoment,he]
  simp [traceSeries]

/-- The sharp bound on one scalar sequence is exactly RH. -/
theorem rh_iff_trace_bound {C : ℂ} (hh : HadamardContract C) :
    RiemannHypothesis ↔ ∀ n : ℕ, ‖traceMoment n‖ ≤ ‖rawMoment 0‖ := by
  constructor
  · exact traceMoment_sharp_of_rh hh
  · intro h
    apply rh_of_diskMoment_bound ‖rawMoment 0‖
    intro n
    rw [diskMoment_eq_traceMoment hh]
    exact h n

theorem rh_iff_bounded_trace {C : ℂ} (hh : HadamardContract C) :
    RiemannHypothesis ↔ ∃ K : ℝ, ∀ n : ℕ, ‖traceMoment n‖ ≤ K := by
  constructor
  · intro h
    exact ⟨‖rawMoment 0‖,traceMoment_sharp_of_rh hh h⟩
  · rintro ⟨K,h⟩
    apply rh_of_diskMoment_bound K
    intro n
    rw [diskMoment_eq_traceMoment hh]
    exact h n

theorem rh_iff_unit_radius {C : ℂ} (hh : HadamardContract C) :
    RiemannHypothesis ↔ (1:ℝ≥0∞) ≤ diskSeries.radius := by
  constructor
  · intro hRH
    have hb : ((1:ℝ≥0):ℝ≥0∞) ≤ diskSeries.radius := by
      apply diskSeries.le_radius_of_bound ‖rawMoment 0‖
      intro n
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
      change ‖diskMoment n‖ * ((1:ℝ≥0):ℝ)^n ≤ _
      rw [diskMoment_eq_traceMoment hh]
      simpa using traceMoment_sharp_of_rh hh hRH n
    simpa using hb
  · exact rh_of_diskSeries_radius

#print axioms trace_hasSum_pair
#print axioms trace_warp_germ
#print axioms diskGerm_warp_identity
#print axioms diskMoment_eq_traceMoment
#print axioms rh_iff_trace_bound
#print axioms rh_iff_bounded_trace
#print axioms rh_iff_unit_radius

end GrammyAndPrimes.ChebyshevLogos

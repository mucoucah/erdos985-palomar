module

public import Mathlib
public import Erdos985.ZeroSumBounds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

@[expose] public section

open Complex Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate LSeries.notation
open OAI.NumberTheory.HeckeWeil.E1
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

namespace Erdos985

/-!
# Contour-Shift Machinery for Explicit Formulas

Reusable analytic lemmas for shifting the Riesz–Cesàro Perron integral from `Re(s) = 2`
to `Re(s) = -1 / 2`:
1. `boundaryIntegral_inv_sq_eq_zero`: double-pole subtraction helper for even characters.
2. `norm_logDeriv_zero_sub_two_le`: `‖logDeriv f 0 - logDeriv f 2‖ ≤ 2 * ∑' r, 1 / ‖r*(r+1)‖`.
3. `gammaBase_norm_le` and `logDeriv_GammaR_add_two`: functional-equation `Gammaℝ` helpers.
4. `leftEdge_inv_integral_le` and `leftEdge_log_integral_le`: uniform left-edge integral bounds.
5. `exists_good_height_and_logDeriv_bound`: pigeonhole horizontal-edge height selection giving
   `‖logDeriv f (σ + T * I) - logDeriv f (2 + T * I)‖ ≤ O((log |T|)^2)`.
-/

/-! ### 1. Double-pole subtraction: `boundaryIntegral (fun z => (z ^ 2)⁻¹) a b c d = 0` -/

lemma boundaryIntegral_inv_sq_eq_zero {a b c d : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : c < 0) (hd : 0 < d) :
    boundaryIntegral (fun z : ℂ => (z ^ 2)⁻¹) a b c d = 0 := by
  have hne_v : ∀ (x : ℝ), x ≠ 0 → ∀ t : ℝ, xy x t ≠ 0 := by
    intro x hx t h0
    have := congrArg Complex.re h0
    simp [xy] at this; exact hx this
  have hne_h : ∀ (y : ℝ), y ≠ 0 → ∀ t : ℝ, xy t y ≠ 0 := by
    intro y hy t h0
    have := congrArg Complex.im h0
    simp [xy] at this; exact hy this
  have hv : ∀ (x : ℝ), x ≠ 0 →
      ∫ t in c..d, ((xy x t) ^ 2)⁻¹ = I * (xy x d)⁻¹ - I * (xy x c)⁻¹ := by
    intro x hx
    have hderiv : ∀ t ∈ uIcc c d,
        HasDerivAt (fun u : ℝ => I * (xy x u)⁻¹) (((xy x t) ^ 2)⁻¹) t := by
      intro t _
      have hxy : HasDerivAt (fun u : ℝ => xy x u) I t := by
        unfold xy
        simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const I).const_add (x : ℂ)
      have hinv := hxy.inv (hne_v x hx t)
      have hmul := hinv.const_mul I
      refine hmul.congr_deriv ?_
      have hne : xy x t ≠ 0 := hne_v x hx t
      field_simp [hne]
      simp [Complex.I_sq]
    have hcont : ContinuousOn (fun u : ℝ => ((xy x u) ^ 2)⁻¹) (uIcc c d) := by
      refine ContinuousOn.inv₀ (ContinuousOn.pow ?_ 2) (fun u _ => pow_ne_zero 2 (hne_v x hx u))
      unfold xy
      exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hh : ∀ (y : ℝ), y ≠ 0 →
      ∫ t in a..b, ((xy t y) ^ 2)⁻¹ = -(xy b y)⁻¹ - -(xy a y)⁻¹ := by
    intro y hy
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun u : ℝ => -(xy u y)⁻¹) (((xy t y) ^ 2)⁻¹) t := by
      intro t _
      have hxy : HasDerivAt (fun u : ℝ => xy u y) 1 t := by
        unfold xy
        simpa using (hasDerivAt_id' t).ofReal_comp.add_const (y * I)
      have hinv := hxy.inv (hne_h y hy t)
      have hneg := hinv.neg
      refine hneg.congr_deriv ?_
      have hne : xy t y ≠ 0 := hne_h y hy t
      field_simp [hne]
    have hcont : ContinuousOn (fun u : ℝ => ((xy u y) ^ 2)⁻¹) (uIcc a b) := by
      refine ContinuousOn.inv₀ (ContinuousOn.pow ?_ 2) (fun u _ => pow_ne_zero 2 (hne_h y hy u))
      unfold xy
      exact Complex.continuous_ofReal.continuousOn.add continuousOn_const
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  unfold boundaryIntegral verticalEdge horizontalEdge
  rw [hv b hb.ne', hv a ha.ne, hh c hc.ne, hh d hd.ne']
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hpi, hI]
  ring_nf
  simp [Complex.I_sq]
  ring

/-! ### 2. Pole-at-0 bound via `Entire.approx` -/

lemma norm_logDeriv_zero_sub_two_le {f : ℂ → ℂ} (hf : Entire f) (hs : SmallGrowth f)
    (hre : ∀ ρ, f ρ = 0 → ρ.re = 1 / 2)
    (hsum : Summable (fun r : Root f => 1 / ‖r.val * (r.val + 1)‖))
    (h0 : f 0 ≠ 0) (h2 : f 2 ≠ 0) :
    ‖logDeriv f 0 - logDeriv f 2‖ ≤ 2 * ∑' r : Root f, 1 / ‖r.val * (r.val + 1)‖ := by
  have happrox := hf.approx hs h0 h2
  refine le_of_tendsto happrox.norm (Eventually.of_forall fun R => ?_)
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r : Root f,
      ‖(0 - r.val)⁻¹ - (2 - r.val)⁻¹‖ = 2 * (1 / ‖r.val * (r.val + 1)‖) := by
    intro r
    have hrr : r.val.re = 1 / 2 := hre r.val r.zero
    have hr0 : r.val ≠ 0 := by intro h; rw [h] at hrr; norm_num at hrr
    have hr2 : 2 - r.val ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [hrr] at this; norm_num at this
    have hsub : (0 - r.val)⁻¹ - (2 - r.val)⁻¹ = -(2 : ℂ) / (r.val * (2 - r.val)) := by
      field_simp [hr0, hr2]; ring
    rw [hsub, norm_div, norm_neg, Complex.norm_ofNat, norm_mul, norm_mul]
    have hnorm_eq : ‖2 - r.val‖ = ‖r.val + 1‖ := by
      have hsq : ‖2 - r.val‖ ^ 2 = ‖r.val + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp [hrr]; ring
      nlinarith [norm_nonneg (2 - r.val), norm_nonneg (r.val + 1)]
    rw [hnorm_eq]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  gcongr
  exact hsum.sum_le_tsum (hf.disk 0 (4 * R)) (fun _ _ => by positivity)

/-! ### 3. `gammaBase` norm bound and `logDeriv Gammaℝ (s + 2)` shift identity -/

lemma logDeriv_Gamma_one_re_ge : -(1 : ℝ) ≤ (logDeriv Complex.Gamma 1).re := by
  -- By MVT on [1, 2], logDeriv Gamma 2 ≥ log(Gamma 2) - log(Gamma 1) = 0,
  -- and logDeriv Gamma 2 - logDeriv Gamma 1 = 1!
  have htel := logDeriv_Gamma_nat_sub_one 2 (by norm_num)
  simp only [show 2 - 1 = 1 by rfl, Finset.sum_range_one, Nat.cast_zero, zero_add, div_one] at htel
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => Real.log (Real.Gamma t))
        (logDeriv Complex.Gamma (x : ℂ)).re x := by
    intro x hx
    have hcd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) := by
      refine (Complex.differentiableAt_Gamma (x : ℂ) ?_).hasDerivAt
      intro m hm
      have hre := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hre : HasDerivAt (fun t : ℝ => Real.Gamma t) (deriv Complex.Gamma (x : ℂ)).re x := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcd.comp_ofReal
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [Complex.Gamma_ofReal]
    have hlog := hre.log (Real.Gamma_pos_of_pos hx).ne'
    refine hlog.congr_deriv ?_
    rw [logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re]
  have hcont : ContinuousOn (fun t : ℝ => Real.log (Real.Gamma t)) (Icc (1 : ℝ) 2) :=
    fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioo (1 : ℝ) 2,
      HasDerivAt (fun t : ℝ => Real.log (Real.Gamma t))
        (logDeriv Complex.Gamma (x : ℂ)).re x :=
    fun x hx => hderiv x (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => Real.log (Real.Gamma t)) (fun x => (logDeriv Complex.Gamma (x : ℂ)).re)
    (by norm_num : (1 : ℝ) < 2) hcont hdiff
  have hslope0 : (Real.log (Real.Gamma 2) - Real.log (Real.Gamma 1)) / (2 - 1) = 0 := by
    rw [Real.Gamma_two, Real.Gamma_one, Real.log_one]; ring
  rw [hslope0] at hslope
  have hmono := logDeriv_Gamma_re_mono (x := c) (y := 2) (by linarith [hc.1]) hc.2.le
  have h2cast : ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2cast] at htel
  linarith

lemma logDeriv_Gamma_one_im : (logDeriv Complex.Gamma 1).im = 0 := by
  have hcd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (1 : ℂ)) (1 : ℂ) := by
    refine (Complex.differentiableAt_Gamma (1 : ℂ) ?_).hasDerivAt
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have him : HasDerivAt (fun t : ℝ => (Complex.Gamma (t : ℂ)).im) (deriv Complex.Gamma (1 : ℂ)).im 1 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 1 hcd.comp_ofReal
  have hzero : (fun t : ℝ => (Complex.Gamma (t : ℂ)).im) = fun _ => 0 := by
    ext t; rw [Complex.Gamma_ofReal, Complex.ofReal_im]
  rw [hzero] at him
  have hd0 : (deriv Complex.Gamma (1 : ℂ)).im = 0 := (hasDerivAt_const (1 : ℝ) (0 : ℝ)).unique him |>.symm
  rw [logDeriv_apply, Complex.Gamma_one, div_one, hd0]

lemma gammaBase_norm_le : ‖gammaBase‖ ≤ (13 / 10 : ℝ) := by
  unfold gammaBase
  have him : (logDeriv Complex.Gamma 1 - Complex.log (Real.pi : ℂ)).im = 0 := by
    rw [Complex.sub_im, logDeriv_Gamma_one_im, ← Complex.ofReal_log Real.pi_pos.le,
      Complex.ofReal_im, sub_zero]
  have hre : (logDeriv Complex.Gamma 1 - Complex.log (Real.pi : ℂ)).re =
      (logDeriv Complex.Gamma 1).re - Real.log Real.pi := by
    rw [Complex.sub_re, ← Complex.ofReal_log Real.pi_pos.le, Complex.ofReal_re]
  have heq : logDeriv Complex.Gamma 1 - Complex.log (Real.pi : ℂ) =
      (((logDeriv Complex.Gamma 1).re - Real.log Real.pi : ℝ) : ℂ) :=
    Complex.ext (by rw [hre, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])
  rw [heq, norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
  have hpi_le : Real.log Real.pi ≤ 14 / 10 := by
    have h1 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
    have h2 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos h1
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlo := logDeriv_Gamma_one_re_ge
  have hhi := logDeriv_Gamma_one_re_le
  have hpi_lo := log_pi_gt
  rw [div_le_iff₀ (by norm_num)]
  rw [abs_le]
  constructor <;> linarith

/-- Shift identity: `logDeriv Gammaℝ (s + 2) = logDeriv Gammaℝ s + 1 / s` whenever
`s / 2` is not a non-positive integer (so `s ≠ 0` and `Gammaℝ s ≠ 0`). -/
lemma logDeriv_GammaR_add_two {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv Complex.Gammaℝ (s + 2) = logDeriv Complex.Gammaℝ s + 1 / s := by
  have hs0 : s ≠ 0 := by
    intro h; subst h; exact hs 0 (by simp)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrel : (fun z => Complex.Gammaℝ (z + 2)) =ᶠ[𝓝 s] (fun z => (2 * (Real.pi : ℂ))⁻¹ * z * Complex.Gammaℝ z) := by
    filter_upwards [isOpen_ne.mem_nhds hs0] with z hz
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    have hpow : (Real.pi : ℂ) ^ (-(z + 2) / 2) = (Real.pi : ℂ)⁻¹ * (Real.pi : ℂ) ^ (-z / 2) := by
      rw [show -(z + 2) / 2 = (-1 : ℂ) + (-z / 2) by ring, Complex.cpow_add _ _ hpi,
        Complex.cpow_neg_one]
    have hgam : Complex.Gamma ((z + 2) / 2) = (z / 2) * Complex.Gamma (z / 2) := by
      rw [show (z + 2) / 2 = z / 2 + 1 by ring, Complex.Gamma_add_one _ (div_ne_zero hz two_ne_zero)]
    rw [hpow, hgam]; ring
  have hld_eq : logDeriv Complex.Gammaℝ (s + 2) =
      logDeriv (fun z => (2 * (Real.pi : ℂ))⁻¹ * z * Complex.Gammaℝ z) s := by
    have hd : deriv (fun z => Complex.Gammaℝ (z + 2)) s = deriv Complex.Gammaℝ (s + 2) := by
      simpa using deriv_comp_add_const Complex.Gammaℝ (2 : ℂ) s
    rw [logDeriv_apply, ← hd, hrel.deriv_eq, hrel.eq_of_nhds, logDeriv_apply]
  rw [hld_eq]
  have hGne : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)) (Complex.Gamma_ne_zero hs)
  have hGd : DifferentiableAt ℂ Complex.Gammaℝ s := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
      (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
      (Complex.differentiableAt_Gamma (s / 2) hs).comp s (differentiableAt_id.div_const 2)
    exact h1.mul h2
  have hcz_ne : (2 * (Real.pi : ℂ))⁻¹ * s ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hpi)) hs0
  have hcz_d : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z) s :=
    differentiableAt_id.const_mul _
  have hmul : logDeriv (fun z => (2 * (Real.pi : ℂ))⁻¹ * z * Complex.Gammaℝ z) s =
      logDeriv (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z) s + logDeriv Complex.Gammaℝ s := by
    change logDeriv ((fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z) * Complex.Gammaℝ) s = _
    exact logDeriv_mul s hcz_ne hGne hcz_d hGd
  have hld_lin : logDeriv (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z) s = 1 / s := by
    have hd : HasDerivAt (fun z : ℂ => (2 * (Real.pi : ℂ))⁻¹ * z) ((2 * (Real.pi : ℂ))⁻¹ * 1) s :=
      (hasDerivAt_id' s).const_mul _
    rw [logDeriv_apply, hd.deriv, mul_one, div_mul_eq_div_div,
      div_self (inv_ne_zero (mul_ne_zero two_ne_zero hpi))]
  rw [hmul, hld_lin, add_comm]

/-! ### 4. Uniform left-edge integral bounds -/

lemma integral_inv_quarter_add_sq_le (a b : ℝ) (_hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (1 / 4 + t ^ 2) ≤ 2 * Real.pi := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun u : ℝ => 2 * Real.arctan (2 * u)) ((1 : ℝ) / (1 / 4 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    have h2 := (Real.hasDerivAt_arctan (2 * t)).comp t h1
    have h3 := h2.const_mul 2
    refine h3.congr_deriv ?_
    have hpos : (1 : ℝ) / 4 + t ^ 2 ≠ 0 := by positivity
    have hpos2 : (1 : ℝ) + (2 * t) ^ 2 ≠ 0 := by positivity
    field_simp [hpos, hpos2]; ring
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 / 4 + t ^ 2)) (uIcc a b) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_const.add (continuousOn_id.pow 2))
      (fun t _ => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1 := Real.arctan_lt_pi_div_two (2 * b)
  have h2 := Real.neg_pi_div_two_lt_arctan (2 * a)
  linarith

lemma log_one_add_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ 2 * Real.sqrt y := by
  have hpos : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log (1 + y) = 2 * Real.log (Real.sqrt (1 + y)) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
  have h2 : Real.log (Real.sqrt (1 + y)) ≤ Real.sqrt (1 + y) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have h3 : Real.sqrt (1 + y) - 1 ≤ Real.sqrt y := by
    have hsq : Real.sqrt (1 + y) ≤ 1 + Real.sqrt y := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg y]
    linarith
  linarith

lemma integral_rpow_neg_three_halves_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (t * Real.sqrt t) ≤ 2 / Real.sqrt a := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun u : ℝ => -2 / Real.sqrt u) ((1 : ℝ) / (t * Real.sqrt t)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      simpa [div_eq_mul_inv] using Real.hasDerivAt_sqrt ht_pos.ne'
    have hdiv := (hasDerivAt_const t (-2 : ℝ)).div hsq_d hsq_pos.ne'
    refine hdiv.congr_deriv ?_
    have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    field_simp [hsq_pos.ne', ht_pos.ne']
    nlinarith [hsq2]
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * Real.sqrt t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.div continuousOn_const (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
      (fun t ht => mul_ne_zero (lt_of_lt_of_le ha ht.1).ne' (Real.sqrt_pos.mpr (lt_of_lt_of_le ha ht.1)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (lt_of_lt_of_le ha hab)
  have hneg : -2 / Real.sqrt b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hb_pos.le
  have heq : -2 / Real.sqrt b - -2 / Real.sqrt a = 2 / Real.sqrt a + (-2 / Real.sqrt b) := by ring
  linarith

lemma integral_inv_sq_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (t ^ 2) ≤ 1 / a := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun u : ℝ => -(1 : ℝ) / u) ((1 : ℝ) / (t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hd := (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id' t) ht_pos.ne'
    refine hd.congr_deriv ?_
    field_simp [ht_pos.ne']; ring
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t ^ 2)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hneg : -(1 : ℝ) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hb_pos.le
  have heq : -(1 : ℝ) / b - -(1 : ℝ) / a = 1 / a + (-(1 : ℝ) / b) := by ring
  linarith

/-- Uniform left-edge bound for `log (4 + |t|)` on `[a, b]`:
`∫ t in a..b, log (4 + |t|) / (1/4 + t^2) ≤ 2 * π * (252 / 100)`. -/
lemma leftEdge_log4_integral_le (a b : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, Real.log (4 + |t|) / (1 / 4 + t ^ 2) ≤ 2 * Real.pi * (252 / 100 : ℝ) := by
  -- Use a symmetric box [-M, M] containing [a, b] with M = max 4 (max |a| |b|)!
  set M : ℝ := max 4 (max |a| |b|)
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMa : -M ≤ a := by
    have : |a| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    linarith [(abs_le.mp this).1]
  have hMb : b ≤ M := by
    have : |b| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    exact (abs_le.mp this).2
  have hcont : Continuous (fun t : ℝ => Real.log (4 + |t|) / (1 / 4 + t ^ 2)) := by
    refine Continuous.div (Continuous.log (continuous_const.add continuous_abs) (fun t => by positivity))
      (continuous_const.add (continuous_id.pow 2)) (fun t => by dsimp; positivity)
  have hnn : ∀ t : ℝ, 0 ≤ Real.log (4 + |t|) / (1 / 4 + t ^ 2) := fun t =>
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
  have hmono_box : ∫ t in a..b, Real.log (4 + |t|) / (1 / 4 + t ^ 2) ≤
      ∫ t in (-M)..M, Real.log (4 + |t|) / (1 / 4 + t ^ 2) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-M) a) (hcont.intervalIntegrable (μ := volume) a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-M) b) (hcont.intervalIntegrable (μ := volume) b M)
    have hnn1 : 0 ≤ ∫ t in (-M)..a, Real.log (4 + |t|) / (1 / 4 + t ^ 2) :=
      intervalIntegral.integral_nonneg hMa (fun t _ => hnn t)
    have hnn2 : 0 ≤ ∫ t in b..M, Real.log (4 + |t|) / (1 / 4 + t ^ 2) :=
      intervalIntegral.integral_nonneg hMb (fun t _ => hnn t)
    linarith
  refine hmono_box.trans ?_
  -- Split [-M, M] = [-M, -4] + [-4, 4] + [4, M]!
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-M) (-4)) (hcont.intervalIntegrable (μ := volume) (-4) 4)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-M) 4) (hcont.intervalIntegrable (μ := volume) 4 M)
  have hmid : ∫ t in (-4 : ℝ)..4, Real.log (4 + |t|) / (1 / 4 + t ^ 2) ≤
      (208 / 100 : ℝ) * (2 * Real.pi) := by
    have hle : ∫ t in (-4 : ℝ)..4, Real.log (4 + |t|) / (1 / 4 + t ^ 2) ≤
        ∫ t in (-4 : ℝ)..4, (208 / 100 : ℝ) * (1 / (1 / 4 + t ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable (μ := volume) _ _) ?_ (fun t ht => ?_)
      · exact (continuous_const.mul (continuous_const.div (continuous_const.add (continuous_id.pow 2))
          (fun t => by dsimp; positivity))).intervalIntegrable (μ := volume) _ _
      · have habs : |t| ≤ 4 := abs_le.mpr ⟨ht.1, ht.2⟩
        have hlog8 : Real.log (4 + |t|) ≤ 208 / 100 := by
          have h1 : Real.log (4 + |t|) ≤ Real.log 8 := Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
          have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith [Real.log_two_lt_d9]
        rw [show (208 / 100 : ℝ) * (1 / (1 / 4 + t ^ 2)) = (208 / 100 : ℝ) / (1 / 4 + t ^ 2) by ring]
        exact div_le_div_of_nonneg_right hlog8 (by positivity)
    refine hle.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_inv_quarter_add_sq_le (-4) 4 (by norm_num)) (by norm_num)
  have hright : ∫ t in (4 : ℝ)..M, Real.log (4 + |t|) / (1 / 4 + t ^ 2) ≤ (135 / 100 : ℝ) := by
    have hle : ∫ t in (4 : ℝ)..M, Real.log (4 + |t|) / (1 / 4 + t ^ 2) ≤
        ∫ t in (4 : ℝ)..M, ((14 / 10 : ℝ) * (1 / t ^ 2) + 1 / (t * Real.sqrt t)) := by
      refine intervalIntegral.integral_mono_on hM4 (hcont.intervalIntegrable (μ := volume) _ _) ?_ (fun t ht => ?_)
      · refine ContinuousOn.intervalIntegrable (μ := volume) ?_
        rw [uIcc_of_le hM4]
        refine ContinuousOn.add (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2)
          (fun t ht => pow_ne_zero 2 (by linarith [ht.1]))))
          (continuousOn_const.div (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
            (fun t ht => mul_ne_zero (by linarith [ht.1]) (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'))
      · have ht_pos : 0 < t := by linarith [ht.1]
        rw [abs_of_pos ht_pos]
        have hlog4 : Real.log (4 + t) ≤ (14 / 10 : ℝ) + Real.sqrt t := by
          have h1 : Real.log (4 + t) = Real.log 4 + Real.log (1 + t / 4) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          have h4 : Real.log (4 : ℝ) ≤ 14 / 10 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
            linarith [Real.log_two_lt_d9]
          have hsq : 2 * Real.sqrt (t / 4) = Real.sqrt t := by
            rw [Real.sqrt_div ht_pos.le, show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            ring
          linarith [log_one_add_le_two_sqrt (show 0 ≤ t / 4 by positivity)]
        have hden : t ^ 2 ≤ 1 / 4 + t ^ 2 := by linarith
        have hdiv : Real.log (4 + t) / (1 / 4 + t ^ 2) ≤ ((14 / 10 : ℝ) + Real.sqrt t) / t ^ 2 :=
          (div_le_div_of_nonneg_right hlog4 (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        refine hdiv.trans_eq ?_
        have hsq_pos : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        field_simp [ht_pos.ne', hsq_pos]
        nlinarith [hsq2]
    refine hle.trans ?_
    have hi1 : IntervalIntegrable (fun t : ℝ => (14 / 10 : ℝ) * (1 / t ^ 2)) volume 4 M := by
      refine ContinuousOn.intervalIntegrable (μ := volume) ?_
      rw [uIcc_of_le hM4]
      exact continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 (by linarith [ht.1])))
    have hi2 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.sqrt t)) volume 4 M := by
      refine ContinuousOn.intervalIntegrable (μ := volume) ?_
      rw [uIcc_of_le hM4]
      exact continuousOn_const.div (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
        (fun t ht => mul_ne_zero (by linarith [ht.1]) (Real.sqrt_pos.mpr (by linarith [ht.1])).ne')
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have hI1 := integral_inv_sq_le 4 M (by norm_num) hM4
    have hI2 := integral_rpow_neg_three_halves_le 4 M (by norm_num) hM4
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4] at hI2
    linarith
  have hleft : ∫ t in (-M)..(-4 : ℝ), Real.log (4 + |t|) / (1 / 4 + t ^ 2) =
      ∫ t in (4 : ℝ)..M, Real.log (4 + |t|) / (1 / 4 + t ^ 2) := by
    have := intervalIntegral.integral_comp_neg (f := fun t : ℝ => Real.log (4 + |t|) / (1 / 4 + t ^ 2))
      (a := -M) (b := -4)
    simpa [abs_neg, neg_sq] using this
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  linarith

/-- Uniform left-edge bound for `log (5 + |t|)` on `[a, b]`:
`∫ t in a..b, log (5 + |t|) / (1/4 + t^2) ≤ 2 * π * (277 / 100)`. -/
lemma leftEdge_log5_integral_le (a b : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, Real.log (5 + |t|) / (1 / 4 + t ^ 2) ≤ 2 * Real.pi * (277 / 100 : ℝ) := by
  have hcont5 : Continuous (fun t : ℝ => Real.log (5 + |t|) / (1 / 4 + t ^ 2)) :=
    Continuous.div (Continuous.log (continuous_const.add continuous_abs) (fun t => by positivity))
      (continuous_const.add (continuous_id.pow 2)) (fun t => by dsimp; positivity)
  have hcont4 : Continuous (fun t : ℝ => Real.log (4 + |t|) / (1 / 4 + t ^ 2)) :=
    Continuous.div (Continuous.log (continuous_const.add continuous_abs) (fun t => by positivity))
      (continuous_const.add (continuous_id.pow 2)) (fun t => by dsimp; positivity)
  have hcont1 : Continuous (fun t : ℝ => (1 / 4 : ℝ) * (1 / (1 / 4 + t ^ 2))) :=
    continuous_const.mul (continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => by dsimp; positivity))
  have hpt : ∀ t : ℝ, Real.log (5 + |t|) / (1 / 4 + t ^ 2) ≤
      (1 / 4 : ℝ) * (1 / (1 / 4 + t ^ 2)) + Real.log (4 + |t|) / (1 / 4 + t ^ 2) := by
    intro t
    have hlog : Real.log (5 + |t|) ≤ 1 / 4 + Real.log (4 + |t|) := by
      have hratio : Real.log (5 + |t|) - Real.log (4 + |t|) = Real.log (1 + 1 / (4 + |t|)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        have hpos : 4 + |t| ≠ 0 := by positivity
        rw [show 5 + |t| = (4 + |t|) + 1 by ring, add_div, div_self hpos]
      have hle1 : Real.log (1 + 1 / (4 + |t|)) ≤ 1 / (4 + |t|) := by
        have hpos : (0 : ℝ) < 1 + 1 / (4 + |t|) := by positivity
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hle2 : 1 / (4 + |t|) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg t])
      linarith
    rw [show (1 / 4 : ℝ) * (1 / (1 / 4 + t ^ 2)) + Real.log (4 + |t|) / (1 / 4 + t ^ 2) =
      (1 / 4 + Real.log (4 + |t|)) / (1 / 4 + t ^ 2) by ring]
    exact div_le_div_of_nonneg_right hlog (by positivity)
  have hmono := intervalIntegral.integral_mono_on hab (hcont5.intervalIntegrable (μ := volume) a b)
    ((hcont1.add hcont4).intervalIntegrable (μ := volume) a b) (fun t _ => hpt t)
  simp only [Pi.add_apply] at hmono
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable (μ := volume) a b)
    (hcont4.intervalIntegrable (μ := volume) a b), intervalIntegral.integral_const_mul] at hmono
  have h1 := integral_inv_quarter_add_sq_le a b hab
  have h4 := leftEdge_log4_integral_le a b hab
  linarith

/-! ### 5. Pigeonhole horizontal-edge height selection & `logDeriv` bound -/

/-- Pigeonhole lemma: given a finite set `S : Finset ℝ` of cardinality `M`, there exists
`T ∈ [a, a + 1]` whose distance to every `x ∈ S` (and to the endpoints `a, a + 1`) is
at least `1 / (2 * (M + 1))`. -/
lemma exists_height_avoiding_finset (a : ℝ) (S : Finset ℝ) :
    ∃ T : ℝ, a ≤ T ∧ T ≤ a + 1 ∧
      ∀ x ∈ S, (1 : ℝ) / (2 * ((S.card : ℝ) + 1)) ≤ |T - x| := by
  set M := S.card
  set eps : ℝ := 1 / ((M : ℝ) + 1)
  have heps : 0 < eps := by positivity
  -- Partition [a, a + 1) into M + 1 bins B_k = [a + k*δ, a + (k+1)*δ)
  -- At least one bin k ∈ range (M + 1) contains no element of S!
  have hex : ∃ k ∈ Finset.range (M + 1),
      ∀ x ∈ S, ¬ (a + (k : ℝ) * eps ≤ x ∧ x < a + ((k : ℝ) + 1) * eps) := by
    by_contra hall
    push Not at hall
    choose f hf using hall
    let g : ℕ → ℝ := fun k => if hk : k ∈ Finset.range (M + 1) then f k hk else 0
    have hmaps : ∀ k ∈ Finset.range (M + 1), g k ∈ S := fun k hk => by
      simp only [g, hk, ↓reduceDIte]; exact (hf k hk).1
    have hlt : S.card < (Finset.range (M + 1)).card := by simp [M]
    obtain ⟨k₁, hk₁, k₂, hk₂, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    have heq' : f k₁ hk₁ = f k₂ hk₂ := by simp only [g, hk₁, hk₂, ↓reduceDIte] at heq; exact heq
    have h1 := (hf k₁ hk₁).2
    have h2 := (hf k₂ hk₂).2
    rw [heq'] at h1
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have hk : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast hlt'
      nlinarith
    · have hk : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast hgt'
      nlinarith
  obtain ⟨k, hk, hfree⟩ := hex
  have hk_lt : k < M + 1 := Finset.mem_range.mp hk
  have hk_le : (k : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast hk_lt
  refine ⟨a + ((k : ℝ) + 1 / 2) * eps, ?_, ?_, fun x hx => ?_⟩
  · have : 0 ≤ ((k : ℝ) + 1 / 2) * eps := by positivity
    linarith
  · have : ((k : ℝ) + 1 / 2) * eps ≤ ((M : ℝ) + 1) * eps := by nlinarith
    have h1 : ((M : ℝ) + 1) * eps = 1 := by dsimp only [eps]; field_simp
    linarith
  · have hnot := hfree x hx
    have hhalf : (1 : ℝ) / (2 * ((M : ℝ) + 1)) = eps / 2 := by dsimp only [eps]; field_simp
    rw [hhalf]
    by_cases hlt_x : x < a + (k : ℝ) * eps
    · have : eps / 2 ≤ a + ((k : ℝ) + 1 / 2) * eps - x := by linarith
      exact this.trans (le_abs_self _)
    · push Not at hlt_x
      have hge_x : a + ((k : ℝ) + 1) * eps ≤ x := by
        by_contra hlt2; push Not at hlt2; exact hnot ⟨hlt_x, hlt2⟩
      have : eps / 2 ≤ -(a + ((k : ℝ) + 1 / 2) * eps - x) := by linarith
      exact this.trans (neg_le_abs _)

/-- General horizontal-edge `logDeriv` bound on `σ ∈ [-1/2, 2]` for any `Entire` +
`SmallGrowth` function `f` with all zeros on `Re(ρ) = 1/2`. -/
lemma norm_logDeriv_sub_two_le_of_dist {f : ℂ → ℂ} (hf : Entire f) (hs : SmallGrowth f)
    (hre : ∀ ρ, f ρ = 0 → ρ.re = 1 / 2)
    {T eps S : ℝ} (heps : 0 < eps) (_hS : 0 ≤ S)
    (hhad_le : (logDeriv f (2 + T * I) - logDeriv f (-1 + T * I)).re ≤ S)
    (hdist : ∀ r : Root f, eps ≤ |T - r.val.im|)
    {σ : ℝ} (hσ1 : -(1 / 2 : ℝ) ≤ σ) (hσ2 : σ ≤ 2)
    (hf2 : f (2 + T * I) ≠ 0) :
    ‖logDeriv f (σ + T * I) - logDeriv f (2 + T * I)‖ ≤
      (65 / 24 : ℝ) * S + (13 / 12 : ℝ) * S * (1 / eps + 2 / 3) := by
  have hstrip : ∀ ρ, f ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1 := fun ρ hρ => by
    rw [hre ρ hρ]; constructor <;> norm_num
  have hhad := hf.hadamard hs hstrip (s := 2 + T * I) (by simp)
  have href : reflect (2 + T * I) = -1 + T * I := by
    simp only [reflect, map_add, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [href] at hhad
  have hterm_had : ∀ r : Root f,
      (splitKernel (2 + T * I) r.val).re = 3 / (9 / 4 + (T - r.val.im) ^ 2) := by
    intro r
    have hrr : r.val.re = 1 / 2 := hre r.val r.zero
    simp only [splitKernel, href, Complex.sub_re, Complex.inv_re, Complex.normSq_apply,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat, hrr]
    ring
  simp_rw [hterm_had] at hhad
  have hfa : f (σ + T * I) ≠ 0 := by
    intro h0
    have h1 := hdist ⟨σ + T * I, ⟨0, (hf.pos_iff _).mpr h0⟩⟩
    simp at h1; linarith
  have happrox := hf.approx hs hfa hf2
  refine le_of_tendsto happrox.norm (Eventually.of_forall fun R => ?_)
  set D := hf.disk (σ + T * I) (4 * R)
  classical
  set D_near := D.filter (fun r => |T - r.val.im| < 1)
  set D_far := D.filter (fun r => ¬ |T - r.val.im| < 1)
  have hsplit : ∑ r ∈ D, (((σ : ℂ) + T * I - r.val)⁻¹ - ((2 : ℂ) + T * I - r.val)⁻¹) =
      (∑ r ∈ D_far, (((σ : ℂ) + T * I - r.val)⁻¹ - ((2 : ℂ) + T * I - r.val)⁻¹)) +
      (∑ r ∈ D_near, (((σ : ℂ) + T * I - r.val)⁻¹ - ((2 : ℂ) + T * I - r.val)⁻¹)) :=
    (Finset.sum_filter_add_sum_filter_not D (fun r => |T - r.val.im| < 1) _).symm.trans (add_comm _ _)
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Far zeros: |T - γ| ≥ 1
    refine (norm_sum_le _ _).trans ?_
    have hfar_term : ∀ r ∈ D_far,
        ‖((σ : ℂ) + T * I - r.val)⁻¹ - ((2 : ℂ) + T * I - r.val)⁻¹‖ ≤
          (65 / 24 : ℝ) * (3 / (9 / 4 + (T - r.val.im) ^ 2)) := by
      intro r hr
      have hge1 : 1 ≤ |T - r.val.im| := not_lt.mp (Finset.mem_filter.mp hr).2
      have hge1_sq : 1 ≤ (T - r.val.im) ^ 2 := by nlinarith [sq_abs (T - r.val.im)]
      have hne1 : (σ : ℂ) + T * I - r.val ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this; rw [this] at hge1; norm_num at hge1
      have hne2 : (2 : ℂ) + T * I - r.val ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this; rw [this] at hge1; norm_num at hge1
      have hsub : ((σ : ℂ) + T * I - r.val)⁻¹ - ((2 : ℂ) + T * I - r.val)⁻¹ =
          ((2 : ℂ) - σ) / (((σ : ℂ) + T * I - r.val) * ((2 : ℂ) + T * I - r.val)) := by
        field_simp [hne1, hne2]; ring
      rw [hsub, norm_div, norm_mul]
      have hnum : ‖(2 : ℂ) - σ‖ ≤ 5 / 2 := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        linarith
      have hden1 : |T - r.val.im| ≤ ‖(σ : ℂ) + T * I - r.val‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + T * I - r.val)
      have hden2 : |T - r.val.im| ≤ ‖(2 : ℂ) + T * I - r.val‖ := by
        simpa using Complex.abs_im_le_norm ((2 : ℂ) + T * I - r.val)
      have hden_prod : (T - r.val.im) ^ 2 ≤ ‖(σ : ℂ) + T * I - r.val‖ * ‖(2 : ℂ) + T * I - r.val‖ := by
        rw [← sq_abs, sq]; exact mul_le_mul hden1 hden2 (abs_nonneg _) (norm_nonneg _)
      calc
        ‖(2 : ℂ) - σ‖ / (‖(σ : ℂ) + T * I - r.val‖ * ‖(2 : ℂ) + T * I - r.val‖)
          ≤ (5 / 2 : ℝ) / (T - r.val.im) ^ 2 :=
            div_le_div₀ (by norm_num) hnum (by positivity) hden_prod
        _ ≤ (65 / 24 : ℝ) * (3 / (9 / 4 + (T - r.val.im) ^ 2)) := by
            rw [show (65 / 24 : ℝ) * (3 / (9 / 4 + (T - r.val.im) ^ 2)) =
              (65 / 8 : ℝ) / (9 / 4 + (T - r.val.im) ^ 2) by ring]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    calc
      ∑ r ∈ D_far, ‖((σ : ℂ) + T * I - r.val)⁻¹ - ((2 : ℂ) + T * I - r.val)⁻¹‖
        ≤ ∑ r ∈ D_far, (65 / 24 : ℝ) * (3 / (9 / 4 + (T - r.val.im) ^ 2)) :=
          Finset.sum_le_sum hfar_term
      _ = (65 / 24 : ℝ) * ∑ r ∈ D_far, 3 / (9 / 4 + (T - r.val.im) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ (65 / 24 : ℝ) * (logDeriv f (2 + T * I) - logDeriv f (-1 + T * I)).re := by
          gcongr
          rw [← hhad.tsum_eq]
          exact hhad.summable.sum_le_tsum D_far (fun _ _ => by positivity)
      _ ≤ (65 / 24 : ℝ) * S := by gcongr
  · -- Near zeros: |T - γ| < 1
    refine (norm_sum_le _ _).trans ?_
    have hcard : (D_near.card : ℝ) ≤ (13 / 12 : ℝ) * S := by
      have hlb : ∑ r ∈ D_near, (12 / 13 : ℝ) ≤ ∑ r ∈ D_near, 3 / (9 / 4 + (T - r.val.im) ^ 2) := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        have hlt1 : |T - r.val.im| < 1 := (Finset.mem_filter.mp hr).2
        have hsq1 : (T - r.val.im) ^ 2 ≤ 1 := by
          have : |T - r.val.im| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt1.le 2
          simpa [sq_abs] using this
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      simp only [Finset.sum_const, nsmul_eq_mul] at hlb
      have htsum : ∑ r ∈ D_near, 3 / (9 / 4 + (T - r.val.im) ^ 2) ≤ S := by
        refine le_trans ?_ hhad_le
        rw [← hhad.tsum_eq]
        exact hhad.summable.sum_le_tsum D_near (fun _ _ => by positivity)
      linarith
    have hnear_term : ∀ r ∈ D_near,
        ‖((σ : ℂ) + T * I - r.val)⁻¹ - ((2 : ℂ) + T * I - r.val)⁻¹‖ ≤ 1 / eps + 2 / 3 := by
      intro r _
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_inv, one_div]
        refine inv_anti₀ heps ?_
        exact (hdist r).trans (by simpa using Complex.abs_im_le_norm ((σ : ℂ) + T * I - r.val))
      · rw [norm_inv]
        have hre2 : (3 / 2 : ℝ) ≤ ‖(2 : ℂ) + T * I - r.val‖ := by
          have := Complex.abs_re_le_norm ((2 : ℂ) + T * I - r.val)
          simp [hre r.val r.zero] at this
          norm_num at this
          exact this
        calc
          ‖(2 : ℂ) + T * I - r.val‖⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hre2
          _ = 2 / 3 := by norm_num
    calc
      ∑ r ∈ D_near, ‖((σ : ℂ) + T * I - r.val)⁻¹ - ((2 : ℂ) + T * I - r.val)⁻¹‖
        ≤ ∑ _r ∈ D_near, (1 / eps + 2 / 3 : ℝ) := Finset.sum_le_sum hnear_term
      _ = (D_near.card : ℝ) * (1 / eps + 2 / 3) := by simp; ring
      _ ≤ (13 / 12 : ℝ) * S * (1 / eps + 2 / 3) := by gcongr

/-- Existence of a good height `T ∈ [a, a + 1]` avoiding all zeros of `f` by at least
`1 / (2 * ((13 / 12) * S₀ + 1))`, where `S₀ ≥ (logDeriv f (2 + (a + 1/2) * I) - logDeriv f (-1 + (a + 1/2) * I)).re`. -/
lemma exists_good_height {f : ℂ → ℂ} (hf : Entire f) (hs : SmallGrowth f)
    (hre : ∀ ρ, f ρ = 0 → ρ.re = 1 / 2)
    (a S₀ : ℝ) (_hS₀ : 0 ≤ S₀)
    (hhad_le : (logDeriv f (2 + (a + 1 / 2 : ℝ) * I) - logDeriv f (-1 + (a + 1 / 2 : ℝ) * I)).re ≤ S₀) :
    ∃ T : ℝ, a ≤ T ∧ T ≤ a + 1 ∧
      ∀ r : Root f, 1 / (2 * ((13 / 12 : ℝ) * S₀ + 3)) ≤ |T - r.val.im| := by
  have hstrip : ∀ ρ, f ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1 := fun ρ hρ => by
    rw [hre ρ hρ]; constructor <;> norm_num
  have hhad := hf.hadamard hs hstrip (s := 2 + (a + 1 / 2 : ℝ) * I) (by simp)
  have href : reflect (2 + (a + 1 / 2 : ℝ) * I) = -1 + (a + 1 / 2 : ℝ) * I := by
    simp only [reflect, map_add, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [href] at hhad
  have hterm_had : ∀ r : Root f,
      (splitKernel (2 + (a + 1 / 2 : ℝ) * I) r.val).re = 3 / (9 / 4 + (a + 1 / 2 - r.val.im) ^ 2) := by
    intro r
    have hrr : r.val.re = 1 / 2 := hre r.val r.zero
    simp only [splitKernel, href, Complex.sub_re, Complex.inv_re, Complex.normSq_apply,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat, hrr]
    ring
  simp_rw [hterm_had] at hhad
  -- Only finitely many roots have im in [a, a + 1]!
  have hfin : {r : Root f | r.val.im ∈ Icc a (a + 1)}.Finite := by
    have hsub : {r : Root f | r.val.im ∈ Icc a (a + 1)} ⊆
        {r : Root f | (12 / 13 : ℝ) ≤ 3 / (9 / 4 + (a + 1 / 2 - r.val.im) ^ 2)} := by
      intro r hr
      have hsq : (a + 1 / 2 - r.val.im) ^ 2 ≤ 1 := by
        have h1 : |a + 1 / 2 - r.val.im| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have h2 : |a + 1 / 2 - r.val.im| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2; linarith
      change (12 / 13 : ℝ) ≤ _
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hev : ∀ᶠ r : Root f in cofinite, 3 / (9 / 4 + (a + 1 / 2 - r.val.im) ^ 2) < 12 / 13 :=
      hhad.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 12 / 13))
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset (fun r hr => not_lt.mpr (hsub hr))
  classical
  set Z : Finset (Root f) := hfin.toFinset
  set S : Finset ℝ := Z.image (fun r => r.val.im)
  have hcard : (S.card : ℝ) ≤ (13 / 12 : ℝ) * S₀ := by
    have h1 : (S.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have h2 : (Z.card : ℝ) * (12 / 13 : ℝ) ≤ ∑ r ∈ Z, 3 / (9 / 4 + (a + 1 / 2 - r.val.im) ^ 2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun r hr => ?_)
      have hmem : r.val.im ∈ Icc a (a + 1) := hfin.mem_toFinset.mp hr
      have hsq : (a + 1 / 2 - r.val.im) ^ 2 ≤ 1 := by
        have h1' : |a + 1 / 2 - r.val.im| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        have h2' : |a + 1 / 2 - r.val.im| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
        rw [sq_abs] at h2'; linarith
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have h3 : ∑ r ∈ Z, 3 / (9 / 4 + (a + 1 / 2 - r.val.im) ^ 2) ≤ S₀ := by
      refine le_trans ?_ hhad_le
      rw [← hhad.tsum_eq]
      exact hhad.summable.sum_le_tsum Z (fun _ _ => by positivity)
    linarith
  set S' : Finset ℝ := insert a (insert (a + 1) S)
  have hcard' : (S'.card : ℝ) ≤ (13 / 12 : ℝ) * S₀ + 2 := by
    have h1 : S'.card ≤ S.card + 2 := by
      calc S'.card ≤ (insert (a + 1) S).card + 1 := Finset.card_insert_le a _
        _ ≤ S.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le (a + 1) S) 1
        _ = S.card + 2 := by ring
    have h1r : (S'.card : ℝ) ≤ (S.card : ℝ) + 2 := by exact_mod_cast h1
    linarith
  obtain ⟨T, hTa, hTb, hT⟩ := exists_height_avoiding_finset a S'
  have heps_le : 1 / (2 * ((13 / 12 : ℝ) * S₀ + 3)) ≤ 1 / (2 * ((S'.card : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨T, hTa, hTb, fun r => heps_le.trans ?_⟩
  by_cases hmem : r.val.im ∈ Icc a (a + 1)
  · exact hT r.val.im (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨r, hfin.mem_toFinset.mpr hmem, rfl⟩)))
  · rcases not_and_or.mp hmem with hlt | hgt
    · have hrlt : r.val.im < a := not_le.mp hlt
      have ha_d := hT a (Finset.mem_insert_self _ _)
      rw [abs_of_nonneg (by linarith)] at ha_d
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hrgt : a + 1 < r.val.im := not_le.mp hgt
      have hb_d := hT (a + 1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rw [abs_of_nonpos (by linarith)] at hb_d
      rw [abs_of_nonpos (by linarith)]
      linarith

end Erdos985

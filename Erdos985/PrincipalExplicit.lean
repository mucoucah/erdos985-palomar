module

public import Mathlib
public import Erdos985.RieszPerron
public import Erdos985.ContourShift

@[expose] public section

open Complex Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate LSeries.notation
open OAI.NumberTheory.HeckeWeil.E1
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

namespace Erdos985

/-!
# Principal Explicit Formula Bound (`ζ`)

Proves the principal part of `BachLemma1 p p` for all `2791 < p`:
`‖(∑ n ∈ Finset.Ico 1 p, (Λ n : ℂ) * (1 - n / p)) - p / 2‖ ≤ √p / 20 + 3`.
-/

/-! ### 1. Universal residue of `logDeriv f` at a zero of an `Entire` function -/

lemma tendsto_logDeriv_mul_sub {f : ℂ → ℂ} (hf : Entire f) (ρ : ℂ) :
    Tendsto (fun z => logDeriv f z * (z - ρ)) (𝓝[≠] ρ)
      (𝓝 ((analyticOrderNatAt f ρ : ℂ))) := by
  have hana : AnalyticAt ℂ f ρ := hf.ana ρ trivial
  have hord : analyticOrderAt f ρ = (analyticOrderNatAt f ρ : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (hf.finite_ord ρ)).symm
  obtain ⟨g, hg_ana, hg_ne, hfg⟩ := (hana.analyticOrderAt_eq_natCast).mp hord
  set m := analyticOrderNatAt f ρ
  have hopen : ∀ᶠ z in 𝓝[≠] ρ,
      logDeriv f z * (z - ρ) = (m : ℂ) + logDeriv g z * (z - ρ) := by
    have h1 : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg_ana.continuousAt.eventually_ne hg_ne
    have h2 : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ g z :=
      hg_ana.eventually_analyticAt.mono (fun z hz => hz.differentiableAt)
    have h3 : ∀ᶠ z in 𝓝 ρ, f =ᶠ[𝓝 z] fun w => (w - ρ) ^ m * g w :=
      Eventually.eventually_nhds hfg
    filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and h3)), self_mem_nhdsWithin] with z ⟨hgz, hgd, hfeq⟩ hz
    have hsub_ne : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    have hpow_ne : (z - ρ) ^ m ≠ 0 := pow_ne_zero m hsub_ne
    have hld_eq : logDeriv f z = logDeriv (fun w => (w - ρ) ^ m * g w) z := by
      simp only [logDeriv_apply, hfeq.deriv_eq, hfeq.eq_of_nhds]
    rw [hld_eq]
    have hpow_d : DifferentiableAt ℂ (fun w : ℂ => (w - ρ) ^ m) z :=
      (differentiableAt_id.sub_const ρ).pow m
    have hmul : logDeriv (fun w => (w - ρ) ^ m * g w) z =
        logDeriv (fun w => (w - ρ) ^ m) z + logDeriv g z := by
      change logDeriv ((fun w => (w - ρ) ^ m) * g) z = _
      exact logDeriv_mul z hpow_ne hgz hpow_d hgd
    have hld_pow : logDeriv (fun w : ℂ => (w - ρ) ^ m) z = (m : ℂ) / (z - ρ) := by
      have hd := ((hasDerivAt_id' z).sub_const ρ).pow m
      have hfn : (fun w : ℂ => (w - ρ) ^ m) = (fun w : ℂ => w - ρ) ^ m := rfl
      rw [logDeriv_apply, hfn, hd.deriv, mul_one]
      cases m with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel, pow_succ]
          have hk : (z - ρ) ^ k ≠ 0 := pow_ne_zero k hsub_ne
          field_simp [hk, hsub_ne]
    rw [hmul, hld_pow, add_mul, div_mul_cancel₀ _ hsub_ne]
  have htend_g : Tendsto (fun z => (m : ℂ) + logDeriv g z * (z - ρ)) (𝓝[≠] ρ) (𝓝 (m : ℂ)) := by
    have hgc : ContinuousAt (logDeriv g) ρ := by
      rw [show logDeriv g = fun z => deriv g z / g z from funext fun z => logDeriv_apply g z]
      exact (hg_ana.deriv.continuousAt).div hg_ana.continuousAt hg_ne
    have hsub : Tendsto (fun z : ℂ => z - ρ) (𝓝[≠] ρ) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 ρ)).mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := ρ))
    have hprod := (hgc.tendsto.mono_left nhdsWithin_le_nhds).mul hsub
    simpa using tendsto_const_nhds.add hprod
  exact htend_g.congr' (hopen.mono fun _ h => h.symm)

/-! ### 2. `logDeriv xiZeta` and `logDeriv riemannZeta` relations -/

lemma GammaR_ne_zero_of_not_nonpos_int {z : ℂ} (hz : ∀ m : ℕ, z / 2 ≠ -(m : ℂ)) :
    Complex.Gammaℝ z ≠ 0 := by
  rw [Complex.Gammaℝ_def]
  exact mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Complex.Gamma_ne_zero hz)

lemma differentiableAt_GammaR_of_not_nonpos_int {z : ℂ} (hz : ∀ m : ℕ, z / 2 ≠ -(m : ℂ)) :
    DifferentiableAt ℂ Complex.Gammaℝ z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) z :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) z :=
    (Complex.differentiableAt_Gamma (z / 2) hz).comp z (differentiableAt_id.div_const 2)
  exact h1.mul h2

/-- Relation `-logDeriv riemannZeta z = 1 / (z - 1) + logDeriv Gammaℝ (z + 2) - logDeriv xiZeta z`
for every `z` with `z.re > -1`, `z ≠ 0`, `z ≠ 1`, and `xiZeta z ≠ 0`. -/
lemma neg_logDeriv_riemannZeta_eq {z : ℂ} (hre : -1 < z.re) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hxi : xiZeta z ≠ 0) :
    -logDeriv riemannZeta z =
      1 / (z - 1) + logDeriv Complex.Gammaℝ (z + 2) - logDeriv xiZeta z := by
  have hnot_int : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
    intro m hm
    cases m with
    | zero => exact hz0 (by simpa using hm)
    | succ k =>
        have h := congrArg Complex.re hm
        simp at h
        linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGne : Complex.Gammaℝ z ≠ 0 := GammaR_ne_zero_of_not_nonpos_int hnot_int
  have hGd : DifferentiableAt ℂ Complex.Gammaℝ z := differentiableAt_GammaR_of_not_nonpos_int hnot_int
  have hζd : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz1
  have hζne : riemannZeta z ≠ 0 := by
    intro h0
    apply hxi
    rw [xiZeta_eq_mul_completed hz0 hz1, riemannZeta_def_of_ne_zero hz0] at *
    have hcomp : completedRiemannZeta z = 0 := by
      have := div_eq_zero_iff.mp h0
      exact this.resolve_right hGne
    rw [hcomp, mul_zero]
  have hxi_eq : xiZeta =ᶠ[𝓝 z] fun w => w * (w - 1) * (Complex.Gammaℝ w * riemannZeta w) := by
    have hopen : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w ≠ 0} ∩ {w : ℂ | w ≠ 1}) :=
      ((isOpen_lt continuous_const continuous_re).inter isOpen_ne).inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨⟨hre, hz0⟩, hz1⟩] with w ⟨⟨hw_re, hw0⟩, hw1⟩
    have hw_not : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := by
      intro m hm
      cases m with
      | zero => exact hw0 (by simpa using hm)
      | succ k =>
          have h := congrArg Complex.re hm
          simp [Complex.div_ofNat_re, Complex.neg_re, Nat.cast_succ] at h
          have hw_re' : (-1 : ℝ) < w.re := hw_re
          linarith [hw_re', Nat.cast_nonneg (α := ℝ) k]
    rw [xiZeta_eq_mul_completed hw0 hw1, riemannZeta_def_of_ne_zero hw0,
      mul_div_cancel₀ _ (GammaR_ne_zero_of_not_nonpos_int hw_not)]
  have hld_eq : logDeriv xiZeta z =
      logDeriv (fun w => w * (w - 1) * (Complex.Gammaℝ w * riemannZeta w)) z := by
    simp only [logDeriv_apply, hxi_eq.deriv_eq, hxi_eq.eq_of_nhds]
  have h1 : logDeriv (fun w => w * (w - 1) * (Complex.Gammaℝ w * riemannZeta w)) z =
      logDeriv (fun w : ℂ => w * (w - 1)) z + logDeriv (fun w : ℂ => Complex.Gammaℝ w * riemannZeta w) z := by
    change logDeriv ((fun w : ℂ => w * (w - 1)) * (fun w : ℂ => Complex.Gammaℝ w * riemannZeta w)) z = _
    exact logDeriv_mul z (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)) (mul_ne_zero hGne hζne)
      (differentiableAt_id.mul (differentiableAt_id.sub_const 1)) (hGd.mul hζd)
  have h2 : logDeriv (fun w : ℂ => w * (w - 1)) z = 1 / z + 1 / (z - 1) := by
    have hd : HasDerivAt (fun w : ℂ => w * (w - 1)) (1 * (z - 1) + z * 1) z :=
      (hasDerivAt_id' z).mul ((hasDerivAt_id' z).sub_const 1)
    rw [logDeriv_apply, hd.deriv]
    field_simp [hz0, sub_ne_zero.mpr hz1]
  have h3 : logDeriv (fun w : ℂ => Complex.Gammaℝ w * riemannZeta w) z =
      logDeriv Complex.Gammaℝ z + logDeriv riemannZeta z := by
    change logDeriv (Complex.Gammaℝ * riemannZeta) z = _
    exact logDeriv_mul z hGne hζne hGd hζd
  have hshift := logDeriv_GammaR_add_two hnot_int
  linear_combination hld_eq + h1 + h2 + h3 - hshift

/-- Explicit bound on `‖-logDeriv riemannZeta 0‖ ≤ 204 / 100`. -/
lemma norm_neg_logDeriv_riemannZeta_zero_le :
    ‖-logDeriv riemannZeta (0 : ℂ)‖ ≤ (204 / 100 : ℝ) := by
  -- Near 0: xiZeta w = (w - 1) * (2 * π * Gammaℝ (w + 2)) * riemannZeta w!
  -- Because w * Gammaℝ w = 2 * π * Gammaℝ (w + 2)!
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hxi_eq : xiZeta =ᶠ[𝓝 (0 : ℂ)]
      fun w => (w - 1) * ((2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2)) * riemannZeta w := by
    have hopen : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w ≠ 1}) :=
      (isOpen_lt continuous_const continuous_re).inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨by simp, by norm_num⟩] with w ⟨hw_re, hw1⟩
    by_cases hw0 : w = 0
    · subst hw0
      rw [xiZeta, zero_mul, zero_mul, zero_add, zero_sub, zero_add, riemannZeta_zero]
      rw [Complex.Gammaℝ_def, show -(2 : ℂ) / 2 = (-1 : ℂ) by norm_num, Complex.cpow_neg_one,
        show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one]
      field_simp [hpi]
    · have hw_not : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := by
        intro m hm
        cases m with
        | zero => exact hw0 (by simpa using hm)
        | succ k =>
            have h := congrArg Complex.re hm
            simp [Complex.div_ofNat_re, Complex.neg_re, Nat.cast_succ] at h
            have hw_re' : (-1 : ℝ) < w.re := hw_re
            linarith [hw_re', Nat.cast_nonneg (α := ℝ) k]
      have hGrel : (2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2) = w * Complex.Gammaℝ w := by
        rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
        have hpow : (Real.pi : ℂ) ^ (-(w + 2) / 2) = (Real.pi : ℂ)⁻¹ * (Real.pi : ℂ) ^ (-w / 2) := by
          rw [show -(w + 2) / 2 = (-1 : ℂ) + (-w / 2) by ring, Complex.cpow_add _ _ hpi,
            Complex.cpow_neg_one]
        have hgam : Complex.Gamma ((w + 2) / 2) = (w / 2) * Complex.Gamma (w / 2) := by
          rw [show (w + 2) / 2 = w / 2 + 1 by ring, Complex.Gamma_add_one _ (div_ne_zero hw0 two_ne_zero)]
        rw [hpow, hgam]; field_simp [hpi]
      rw [xiZeta_eq_mul_completed hw0 hw1, riemannZeta_def_of_ne_zero hw0, hGrel]
      have hGne := GammaR_ne_zero_of_not_nonpos_int hw_not
      field_simp [hGne]
  have hld0 : logDeriv xiZeta (0 : ℂ) = -1 + logDeriv Complex.Gammaℝ (2 : ℂ) + logDeriv riemannZeta (0 : ℂ) := by
    have h0 : logDeriv xiZeta (0 : ℂ) =
        logDeriv (fun w => (w - 1) * ((2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2)) * riemannZeta w) (0 : ℂ) := by
      simp only [logDeriv_apply, hxi_eq.deriv_eq, hxi_eq.eq_of_nhds]
    rw [h0]
    have h2_not : ∀ m : ℕ, (2 : ℂ) / 2 ≠ -(m : ℂ) := by
      intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hG2_ne : Complex.Gammaℝ (2 : ℂ) ≠ 0 := GammaR_ne_zero_of_not_nonpos_int h2_not
    have hG2_d : DifferentiableAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) (0 : ℂ) := by
      have hd2 : DifferentiableAt ℂ Complex.Gammaℝ ((0 : ℂ) + 2) := by
        rw [zero_add]; exact differentiableAt_GammaR_of_not_nonpos_int h2_not
      exact hd2.comp (0 : ℂ) (differentiableAt_id.add_const 2)
    have hζ0_ne : riemannZeta (0 : ℂ) ≠ 0 := by rw [riemannZeta_zero]; norm_num
    have hζ0_d : DifferentiableAt ℂ riemannZeta (0 : ℂ) := differentiableAt_riemannZeta (by norm_num)
    have hA_ne : ((0 : ℂ) - 1) * ((2 * (Real.pi : ℂ)) * Complex.Gammaℝ ((0 : ℂ) + 2)) ≠ 0 := by
      simp [hpi, hG2_ne]
    have hA_d : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * ((2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2))) (0 : ℂ) :=
      (differentiableAt_id.sub_const 1).mul (hG2_d.const_mul _)
    have hmul1 : logDeriv (fun w => (w - 1) * ((2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2)) * riemannZeta w) (0 : ℂ) =
        logDeriv (fun w => (w - 1) * ((2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2))) (0 : ℂ) +
        logDeriv riemannZeta (0 : ℂ) := by
      change logDeriv ((fun w => (w - 1) * ((2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2))) * riemannZeta) (0 : ℂ) = _
      exact logDeriv_mul (0 : ℂ) hA_ne hζ0_ne hA_d hζ0_d
    have hmul2 : logDeriv (fun w => (w - 1) * ((2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2))) (0 : ℂ) =
        logDeriv (fun w : ℂ => w - 1) (0 : ℂ) +
        logDeriv (fun w : ℂ => (2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2)) (0 : ℂ) := by
      change logDeriv ((fun w : ℂ => w - 1) * (fun w : ℂ => (2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2))) (0 : ℂ) = _
      exact logDeriv_mul (0 : ℂ) (by norm_num) (by simp [hpi, hG2_ne])
        (differentiableAt_id.sub_const 1) (hG2_d.const_mul _)
    have hlin : logDeriv (fun w : ℂ => w - 1) (0 : ℂ) = -1 := by
      have hd : HasDerivAt (fun w : ℂ => w - 1) 1 (0 : ℂ) := (hasDerivAt_id' (0 : ℂ)).sub_const 1
      rw [logDeriv_apply, hd.deriv]; norm_num
    have hGld : logDeriv (fun w : ℂ => (2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2)) (0 : ℂ) =
        logDeriv Complex.Gammaℝ (2 : ℂ) := by
      have hd : deriv (fun w : ℂ => (2 * (Real.pi : ℂ)) * Complex.Gammaℝ (w + 2)) (0 : ℂ) =
          (2 * (Real.pi : ℂ)) * deriv Complex.Gammaℝ (2 : ℂ) := by
        rw [deriv_const_mul _ hG2_d]
        have hshift : deriv (fun w : ℂ => Complex.Gammaℝ (w + 2)) (0 : ℂ) = deriv Complex.Gammaℝ ((0 : ℂ) + 2) := by
          simpa using deriv_comp_add_const Complex.Gammaℝ (2 : ℂ) (0 : ℂ)
        rw [hshift, zero_add]
      rw [logDeriv_apply, hd, zero_add, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hpi), logDeriv_apply]
    rw [hmul1, hmul2, hlin, hGld]
  have hld2 := logDeriv_xiZeta_eq (σ := 2) (by norm_num)
  have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  rw [h2c] at hld2
  have hdiff : -logDeriv riemannZeta (0 : ℂ) =
      (-(5 / 2 : ℂ) + LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)) -
        (logDeriv xiZeta (0 : ℂ) - logDeriv xiZeta (2 : ℂ)) := by
    have h2num : (1 : ℂ) / 2 + 1 / (2 - 1) = 3 / 2 := by norm_num
    linear_combination hld0 - hld2 + h2num
  rw [hdiff]
  -- Bound the two pieces!
  have hsum_xi : Summable (fun r : Root xiZeta => 1 / ‖r.val * (r.val + 1)‖) := by
    have hsum := hasSum_xiZeta_of_gt_one (σ := 2) (by norm_num)
    have h2sub : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    rw [h2c] at hsum; simp_rw [h2sub] at hsum
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) (hsum.summable.mul_left (2 : ℝ))
    have hre := xiZeta_zero_re r.zero
    have hsq := norm_rho_mul_rho_add_one_sq hre
    have hnorm_pos : 0 < ‖r.val * (r.val + 1)‖ := by
      have : 0 < ‖r.val * (r.val + 1)‖ ^ 2 := by rw [hsq]; positivity
      nlinarith [norm_nonneg (r.val * (r.val + 1))]
    rw [show (2 : ℝ) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + r.val.im ^ 2)) =
      3 / (9 / 4 + r.val.im ^ 2) by ring]
    rw [div_le_div_iff₀ hnorm_pos (by positivity), one_mul]
    have hsq_le : (9 / 4 + r.val.im ^ 2) ^ 2 ≤ (3 * ‖r.val * (r.val + 1)‖) ^ 2 := by
      rw [mul_pow, hsq]; nlinarith [sq_nonneg r.val.im]
    nlinarith [sq_nonneg (3 * ‖r.val * (r.val + 1)‖ - (9 / 4 + r.val.im ^ 2))]
  have hxi0 : xiZeta (0 : ℂ) ≠ 0 := by simp [xiZeta]
  have hxi2 : xiZeta (2 : ℂ) ≠ 0 := xiZeta_ne_zero_of_one_lt_re (by norm_num)
  have hzero_sub := norm_logDeriv_zero_sub_two_le entire_xiZeta smallGrowth_xiZeta
    (fun ρ hρ => xiZeta_zero_re hρ) hsum_xi hxi0 hxi2
  have hpart1 : ‖-(5 / 2 : ℂ) + LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)‖ ≤ (1932 / 1000 : ℝ) := by
    have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
    have him : (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).im = 0 := by
      have h := Complex.imCLM.hasSum hs.hasSum
      simp only [Complex.imCLM_apply] at h
      have hz : ∀ n : ℕ, (LSeries.term ↗ArithmeticFunction.vonMangoldt (2 : ℂ) n).im = 0 := by
        intro n; simp only [LSeries.term]; split_ifs
        · simp
        · rw [show ((n : ℂ) ^ (2 : ℂ)) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by
              rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl,
            ← Complex.ofReal_div, Complex.ofReal_im]
      simp_rw [hz] at h; exact h.unique hasSum_zero
    have heq : -(5 / 2 : ℂ) + LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ) =
        (((-(5 / 2 : ℝ) + (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re) : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hge := LSeries_vonMangoldt_two_ge
    have hle := LSeries_vonMangoldt_two_le
    constructor <;> linarith
  calc
    ‖(-(5 / 2 : ℂ) + LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)) -
        (logDeriv xiZeta (0 : ℂ) - logDeriv xiZeta (2 : ℂ))‖
      ≤ ‖-(5 / 2 : ℂ) + LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)‖ +
        ‖logDeriv xiZeta (0 : ℂ) - logDeriv xiZeta (2 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1932 / 1000 + 2 * (4999 / 100000) := by
        linarith [hpart1, hzero_sub, tsum_inv_rho_xiZeta_le]
    _ ≤ 204 / 100 := by norm_num

/-! ### 3. Left-edge bound on `Re(s) = -1/2` and `hadamard` bound on `Re(s) = 2` -/

lemma LSeries_vonMangoldt_norm_le_of_re_ge {s : ℂ} {σ : ℝ} (hσ : 1 < σ) (hs : σ ≤ s.re) :
    ‖LSeries ↗ArithmeticFunction.vonMangoldt s‖ ≤
      (LSeries ↗ArithmeticFunction.vonMangoldt (σ : ℂ)).re := by
  have h1 : LSeriesSummable ↗ArithmeticFunction.vonMangoldt s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by linarith)
  have h2 : LSeriesSummable ↗ArithmeticFunction.vonMangoldt (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  have hre := Complex.reCLM.hasSum h2.hasSum
  simp only [Complex.reCLM_apply] at hre
  rw [LSeries, LSeries, ← hre.tsum_eq]
  refine (norm_tsum_le_tsum_norm h1.norm).trans ?_
  refine h1.norm.tsum_le_tsum (fun n => ?_) hre.summable
  simp only [LSeries.term]
  split_ifs with hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    have hnorm_s : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hcpow_σ : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      hnorm_s, hcpow_σ, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_pos_of_pos hn_pos σ) (Real.rpow_le_rpow_of_exponent_le hn_ge1 hs)

lemma LSeries_vonMangoldt_three_halves_le :
    (LSeries ↗ArithmeticFunction.vonMangoldt (3 / 2 : ℂ)).re ≤ (2 : ℝ) := by
  have h := LSeries_vonMangoldt_le_of_gt_one (σ := 3 / 2) (by norm_num)
  have h32c : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
  rw [h32c] at h
  -- logDeriv GammaR (3/2) ≤ logDeriv GammaR 2 ≤ -0.86!
  have hG : (logDeriv Complex.Gammaℝ (3 / 2 : ℂ)).re ≤ -(8604 / 10000 : ℝ) := by
    have h1 := (gammaSeries (s := (3 / 2 : ℂ)) (by norm_num)).1
    have hre := Complex.reCLM.hasSum h1
    simp only [Complex.reCLM_apply] at hre
    have hle0 : (logDeriv Complex.Gammaℝ (3 / 2 : ℂ) - gammaBase).re ≤ 0 := by
      rw [← hre.tsum_eq]
      refine tsum_nonpos (fun n => ?_)
      simp only [gammaCoeff]
      rw [show (2 : ℂ) + 2 * (n : ℂ) = (((2 : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
        show (3 / 2 : ℂ) + 2 * (n : ℂ) = (((2 : ℝ) * ((n : ℝ) + 3 / 4) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.ofReal_re, sub_nonpos]
      exact inv_anti₀ (by positivity) (by linarith)
    rw [Complex.sub_re] at hle0
    have hbase : gammaBase.re ≤ -(8604 / 10000 : ℝ) := by
      rw [← logDeriv_GammaR_two_eq_gammaBase]; exact logDeriv_GammaR_two_re_le
    linarith
  norm_num at h
  linarith

/-- Pointwise bound on `-logDeriv riemannZeta (xy (-1/2) t)` via the functional equation. -/
lemma norm_neg_logDeriv_riemannZeta_left_le (t : ℝ) :
    ‖-logDeriv riemannZeta (xy (-1 / 2) t)‖ ≤ (66 / 10 : ℝ) + 16 * Real.log (4 + |t|) := by
  set s := xy (-1 / 2) t
  have hs_re : s.re = -1 / 2 := by simp [s, xy]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; norm_num at hs_re
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs_re; norm_num at hs_re
  have hxi_ne : xiZeta s ≠ 0 := by
    intro h0; have := xiZeta_zero_re h0; linarith
  have h1s_re : (1 - s).re = 3 / 2 := by simp [hs_re]; norm_num
  have h1s0 : 1 - s ≠ 0 := by intro h; rw [h] at h1s_re; norm_num at h1s_re
  have h1s1 : 1 - s ≠ 1 := by intro h; rw [h] at h1s_re; norm_num at h1s_re
  have hxi1_ne : xiZeta (1 - s) ≠ 0 := xiZeta_ne_zero_of_one_lt_re (by linarith)
  -- Functional equation: logDeriv xiZeta s = -logDeriv xiZeta (1 - s)
  have hfe : logDeriv xiZeta s = -logDeriv xiZeta (1 - s) := by
    have hcomp : xiZeta = fun z => xiZeta (1 - z) := funext fun z => (xiZeta_one_sub z).symm
    have hd : HasDerivAt (fun z : ℂ => xiZeta (1 - z)) (deriv xiZeta (1 - s) * (-1)) s :=
      (differentiable_xiZeta (1 - s)).hasDerivAt.comp s
        (((hasDerivAt_id' s).neg.const_add (1 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [sub_eq_add_neg]))
    have hdv : deriv xiZeta s = -deriv xiZeta (1 - s) := by
      have := hd.deriv; rw [← hcomp] at this; linear_combination this
    rw [logDeriv_apply, logDeriv_apply, hdv, xiZeta_one_sub s, neg_div]
  have hrel_s := neg_logDeriv_riemannZeta_eq (z := s) (by linarith) hs0 hs1 hxi_ne
  have hrel_1s := neg_logDeriv_riemannZeta_eq (z := 1 - s) (by linarith) h1s0 h1s1 hxi1_ne
  -- Also logDeriv GammaR (1 - s + 2) = logDeriv GammaR (1 - s) + 1 / (1 - s)
  have hnot1 : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := by
    intro m hm; have := congrArg Complex.re hm; simp [h1s_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hshift1 := logDeriv_GammaR_add_two hnot1
  have hcomb : -logDeriv riemannZeta s =
      logDeriv Complex.Gammaℝ (s + 2) - 1 / s + logDeriv Complex.Gammaℝ (1 - s) +
        logDeriv riemannZeta (1 - s) := by
    have halg : 1 / (s - 1) + 1 / (1 - s - 1) + 1 / (1 - s) = -(1 / s) := by
      have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h2 : 1 - s - 1 ≠ 0 := by rw [show 1 - s - 1 = -s by ring]; exact neg_ne_zero.mpr hs0
      field_simp [hs0, h1, h2, h1s0]; ring
    linear_combination hrel_s + hrel_1s + hshift1 - hfe + halg
  rw [hcomb]
  have hnorm_s2 : ‖s + 2‖ ≤ 2 + |t| := by
    have hre' : (s + 2).re = 3 / 2 := by simp [hs_re]; norm_num
    have him' : (s + 2).im = t := by simp [s, xy]
    have hsq : ‖s + 2‖ ^ 2 ≤ (2 + |t|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre', him']
      nlinarith [sq_abs t, abs_nonneg t]
    nlinarith [norm_nonneg (s + 2), abs_nonneg t]
  have hnorm_1s : ‖1 - s‖ ≤ 2 + |t| := by
    have hre' : (1 - s).re = 3 / 2 := h1s_re
    have him' : (1 - s).im = -t := by simp [s, xy]
    have hsq : ‖1 - s‖ ^ 2 ≤ (2 + |t|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre', him']
      nlinarith [sq_abs t, abs_nonneg t]
    nlinarith [norm_nonneg (1 - s), abs_nonneg t]
  have hG1 : ‖logDeriv Complex.Gammaℝ (s + 2)‖ ≤ 13 / 10 + 8 * Real.log (4 + |t|) := by
    have h1 := digamma_le (s := s + 2) (by simp [hs_re]; norm_num)
    have hlog : Real.log (2 + ‖s + 2‖) ≤ Real.log (4 + |t|) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [gammaBase_norm_le]
  have hG2 : ‖logDeriv Complex.Gammaℝ (1 - s)‖ ≤ 13 / 10 + 8 * Real.log (4 + |t|) := by
    have h1 := digamma_le (s := 1 - s) (by linarith)
    have hlog : Real.log (2 + ‖1 - s‖) ≤ Real.log (4 + |t|) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [gammaBase_norm_le]
  have hinv_s : ‖1 / s‖ ≤ 2 := by
    rw [norm_div, norm_one]
    have hge : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s; rw [hs_re] at this; norm_num at this; exact this
    calc 1 / ‖s‖ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hge
      _ = 2 := by norm_num
  have hζ1 : ‖logDeriv riemannZeta (1 - s)‖ ≤ 2 := by
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := 1 - s) (by linarith)
    have hld : logDeriv riemannZeta (1 - s) = -LSeries ↗ArithmeticFunction.vonMangoldt (1 - s) := by
      rw [logDeriv_apply, hL, neg_div, neg_neg]
    rw [hld, norm_neg]
    exact (LSeries_vonMangoldt_norm_le_of_re_ge (σ := 3 / 2) (by norm_num) (by linarith)).trans
      (by simpa [show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by norm_num] using LSeries_vonMangoldt_three_halves_le)
  calc
    ‖logDeriv Complex.Gammaℝ (s + 2) - 1 / s + logDeriv Complex.Gammaℝ (1 - s) +
        logDeriv riemannZeta (1 - s)‖
      ≤ ‖logDeriv Complex.Gammaℝ (s + 2)‖ + ‖1 / s‖ + ‖logDeriv Complex.Gammaℝ (1 - s)‖ +
        ‖logDeriv riemannZeta (1 - s)‖ := by
          have h1 := norm_add_le (logDeriv Complex.Gammaℝ (s + 2) - 1 / s + logDeriv Complex.Gammaℝ (1 - s))
            (logDeriv riemannZeta (1 - s))
          have h2 := norm_add_le (logDeriv Complex.Gammaℝ (s + 2) - 1 / s) (logDeriv Complex.Gammaℝ (1 - s))
          have h3 := norm_sub_le (logDeriv Complex.Gammaℝ (s + 2)) (1 / s)
          linarith
    _ ≤ 66 / 10 + 16 * Real.log (4 + |t|) := by linarith

/-- Bound on `‖logDeriv xiZeta (2 + T * I)‖` for any `T : ℝ`. -/
lemma norm_logDeriv_xiZeta_two_le (T : ℝ) :
    ‖logDeriv xiZeta (2 + T * I)‖ ≤ (7 / 2 : ℝ) + 8 * Real.log (4 + |T|) := by
  set s := (2 : ℂ) + T * I
  have hs_re : s.re = 2 := by simp [s]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; norm_num at hs_re
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs_re; norm_num at hs_re
  have hxi : xiZeta s ≠ 0 := xiZeta_ne_zero_of_one_lt_re (by linarith)
  have hrel := neg_logDeriv_riemannZeta_eq (z := s) (by linarith) hs0 hs1 hxi
  have hnot : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm; have := congrArg Complex.re hm; simp [hs_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hshift := logDeriv_GammaR_add_two hnot
  have hld_xi : logDeriv xiZeta s =
      1 / s + 1 / (s - 1) + logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s := by
    linear_combination hrel + hshift
  rw [hld_xi]
  have hnorm_s : ‖s‖ ≤ 2 + |T| := by
    have hsq : ‖s‖ ^ 2 ≤ (2 + |T|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]
      nlinarith [sq_abs T, abs_nonneg T]
    nlinarith [norm_nonneg s, abs_nonneg T]
  have h1s : ‖1 / s‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    have hge : (2 : ℝ) ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s; rw [hs_re] at this; norm_num at this; exact this
    exact one_div_le_one_div_of_le (by norm_num) hge
  have h1s1 : ‖1 / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have hge : (1 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1); simp [hs_re] at this; norm_num at this; exact this
    simpa using one_div_le_one_div_of_le (by norm_num) hge
  have hG : ‖logDeriv Complex.Gammaℝ s‖ ≤ 13 / 10 + 8 * Real.log (4 + |T|) := by
    have h1 := digamma_le (s := s) (by linarith)
    have hlog : Real.log (2 + ‖s‖) ≤ Real.log (4 + |T|) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [gammaBase_norm_le]
  have hζ : ‖logDeriv riemannZeta s‖ ≤ 65 / 100 := by
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) (by linarith)
    have hld : logDeriv riemannZeta s = -LSeries ↗ArithmeticFunction.vonMangoldt s := by
      rw [logDeriv_apply, hL, neg_div, neg_neg]
    rw [hld, norm_neg]
    exact (LSeries_vonMangoldt_norm_le_of_re_ge (σ := 2) (by norm_num) (by linarith)).trans
      (by simpa [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] using LSeries_vonMangoldt_two_le)
  have htri : ‖1 / s + 1 / (s - 1) + logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s‖ ≤
      ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖logDeriv Complex.Gammaℝ s‖ + ‖logDeriv riemannZeta s‖ := by
    have a := norm_add_le (1 / s + 1 / (s - 1) + logDeriv Complex.Gammaℝ s) (logDeriv riemannZeta s)
    have b := norm_add_le (1 / s + 1 / (s - 1)) (logDeriv Complex.Gammaℝ s)
    have c := norm_add_le (1 / s) (1 / (s - 1))
    linarith
  linarith

lemma hadamard_xiZeta_re_le (T : ℝ) :
    (logDeriv xiZeta (2 + T * I) - logDeriv xiZeta (-1 + T * I)).re ≤
      7 + 16 * Real.log (4 + |T|) := by
  have hfe : logDeriv xiZeta (-1 + T * I) = -logDeriv xiZeta (2 + -(T : ℂ) * I) := by
    have hcomp : xiZeta = fun z => xiZeta (1 - z) := funext fun z => (xiZeta_one_sub z).symm
    have h1m : (1 : ℂ) - (-1 + T * I) = 2 + -(T : ℂ) * I := by ring
    have hd : HasDerivAt (fun z : ℂ => xiZeta (1 - z)) (deriv xiZeta (1 - (-1 + T * I)) * (-1)) (-1 + T * I) :=
      (differentiable_xiZeta _).hasDerivAt.comp (-1 + T * I)
        (((hasDerivAt_id' (-1 + T * I)).neg.const_add (1 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [sub_eq_add_neg]))
    have hdv : deriv xiZeta (-1 + T * I) = -deriv xiZeta (2 + -(T : ℂ) * I) := by
      have := hd.deriv; rw [← hcomp, h1m] at this; linear_combination this
    have hv : xiZeta (-1 + T * I) = xiZeta (2 + -(T : ℂ) * I) := by
      rw [← h1m, xiZeta_one_sub]
    rw [logDeriv_apply, logDeriv_apply, hdv, hv, neg_div]
  rw [hfe, sub_neg_eq_add, Complex.add_re]
  have h1 := (Complex.re_le_norm _).trans (norm_logDeriv_xiZeta_two_le T)
  have h2 := (Complex.re_le_norm _).trans (norm_logDeriv_xiZeta_two_le (-T))
  rw [abs_neg] at h2
  have hcast : (2 : ℂ) + (-T : ℝ) * I = 2 + -(T : ℂ) * I := by push_cast; ring
  rw [hcast] at h2
  linarith

/-! ### 4. Main Principal Explicit Formula Theorem -/

set_option maxHeartbeats 800000 in
theorem principal_riesz_bound {p : ℕ} (hp : 2791 < p) :
    ‖(∑ n ∈ Finset.Ico 1 p,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) - (p : ℂ) / 2‖ ≤
      Real.sqrt p / 20 + 3 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge1 : 1 ≤ p := by omega
  have hsqp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqp_gt : (5282 / 100 : ℝ) < Real.sqrt p := by
    rw [Real.lt_sqrt (by norm_num)]
    have hp_r : (2792 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2792 ≤ p by omega)
    linarith
  set F : ℂ → ℂ := fun s =>
    (p : ℂ) ^ s * (-logDeriv riemannZeta s) / (s * (s + 1))
  -- 1. Perron identity at σ = 2
  have hperron : (∑ n ∈ Finset.Ico 1 p,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F (xy 2 t) := by
    rw [rieszSum_vonMangoldt_eq_integral (σ := 2) (by norm_num) hp_ge1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [F, xy, Complex.ofReal_ofNat, mul_div_assoc]
  -- Integrability of t ↦ F (xy 2 t) on ℝ
  have hF2_int : Integrable (fun t : ℝ => F (xy 2 t)) := by
    have hcont : Continuous (fun t : ℝ => F (xy 2 t)) := by
      refine Continuous.div (Continuous.mul ?_ ?_) ?_ (fun t => ?_)
      · refine Continuous.const_cpow (by unfold xy; fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hp_pos.ne'))
      · refine Continuous.neg ?_
        have hEq : (fun t : ℝ => logDeriv riemannZeta (xy 2 t)) =
            fun t : ℝ => deriv riemannZeta (xy 2 t) / riemannZeta (xy 2 t) :=
          funext fun t => logDeriv_apply _ _
        rw [hEq]
        have hdiff : DifferentiableOn ℂ riemannZeta {z : ℂ | 1 < z.re} :=
          fun z hz => (differentiableAt_riemannZeta (by intro h; rw [h] at hz; simp at hz)).differentiableWithinAt
        have hana : AnalyticOnNhd ℂ riemannZeta {z : ℂ | 1 < z.re} :=
          hdiff.analyticOnNhd (isOpen_lt continuous_const continuous_re)
        refine Continuous.div ?_ ?_ (fun t => riemannZeta_ne_zero_of_one_le_re (by simp [xy]))
        · exact (hana.deriv.continuousOn).comp_continuous (by unfold xy; fun_prop) (fun t => by simp [xy])
        · exact (hana.continuousOn).comp_continuous (by unfold xy; fun_prop) (fun t => by simp [xy])
      · unfold xy; fun_prop
      · refine mul_ne_zero ?_ ?_
        · intro h; have := congrArg Complex.re h; simp [xy] at this
        · intro h; have := congrArg Complex.re h; simp [xy] at this; norm_num at this
    have hdom : Integrable (fun t : ℝ => ((p : ℝ) ^ 2 * (65 / 100 : ℝ)) / (1 + t ^ 2)) :=
      (integrable_inv_one_add_sq.const_mul _).congr (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hpow : ‖(p : ℂ) ^ xy 2 t‖ = (p : ℝ) ^ 2 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, xy_re,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hζ : ‖-logDeriv riemannZeta (xy 2 t)‖ ≤ 65 / 100 := by
      rw [norm_neg]
      have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := xy 2 t) (by simp [xy])
      rw [logDeriv_apply, ← norm_neg, ← neg_div, ← hL]
      exact (LSeries_vonMangoldt_norm_le_of_re_ge (σ := 2) (by norm_num) (by simp [xy])).trans
        (by simpa [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] using LSeries_vonMangoldt_two_le)
    have hden : 1 + t ^ 2 ≤ ‖xy 2 t * (xy 2 t + 1)‖ := by
      have hsq : (1 + t ^ 2) ^ 2 ≤ ‖xy 2 t * (xy 2 t + 1)‖ ^ 2 := by
        rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp [xy]; nlinarith [sq_nonneg t]
      nlinarith [norm_nonneg (xy 2 t * (xy 2 t + 1)), sq_nonneg t]
    simp only [F, norm_div, norm_mul, hpow]
    rw [norm_mul] at hden
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hζ (sq_nonneg _)) (by positivity) hden
  -- 2. For each n ≥ 2, choose good heights d_n ∈ [n, n + 1] and c_n ∈ [-(n + 1), -n]
  have hgood_pos : ∀ n : ℕ, 2 ≤ n →
      ∃ d : ℝ, (n : ℝ) ≤ d ∧ d ≤ (n : ℝ) + 1 ∧
        ∀ r : Root xiZeta, 1 / (2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3)) ≤ |d - r.val.im| := by
    intro n hn
    have hle := hadamard_xiZeta_re_le ((n : ℝ) + 1 / 2)
    have hlog : Real.log (4 + |(n : ℝ) + 1 / 2|) ≤ Real.log (4 + ((n : ℝ) + 1)) := by
      rw [abs_of_nonneg (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log (4 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact exists_good_height entire_xiZeta smallGrowth_xiZeta (fun ρ hρ => xiZeta_zero_re hρ)
      (n : ℝ) (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) (by positivity) (by linarith)
  have hgood_neg : ∀ n : ℕ, 2 ≤ n →
      ∃ c : ℝ, -((n : ℝ) + 1) ≤ c ∧ c ≤ -(n : ℝ) ∧
        ∀ r : Root xiZeta, 1 / (2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3)) ≤ |c - r.val.im| := by
    intro n hn
    have hle := hadamard_xiZeta_re_le (-((n : ℝ) + 1) + 1 / 2)
    have hlog : Real.log (4 + |-((n : ℝ) + 1) + 1 / 2|) ≤ Real.log (4 + ((n : ℝ) + 1)) := by
      have habs : |-((n : ℝ) + 1) + 1 / 2| ≤ (n : ℝ) + 1 := by
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
      exact Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log (4 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa [show -((n : ℝ) + 1) + 1 = -(n : ℝ) by ring] using
      exists_good_height entire_xiZeta smallGrowth_xiZeta (fun ρ hρ => xiZeta_zero_re hρ)
        (-((n : ℝ) + 1)) (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) (by positivity) (by linarith)
  choose d_seq hd_lo hd_hi hd_dist using hgood_pos
  choose c_seq hc_lo hc_hi hc_dist using hgood_neg
  let dn : ℕ → ℝ := fun n => if h : 2 ≤ n then d_seq n h else 2
  let cn : ℕ → ℝ := fun n => if h : 2 ≤ n then c_seq n h else -2
  -- 3. Right edge verticalEdge F 2 (cn n) (dn n) → rieszSum as n → ∞!
  have hright_tend : Tendsto (fun n : ℕ => verticalEdge F 2 (cn n) (dn n) - (p : ℂ) / 2) atTop
      (𝓝 ((∑ n ∈ Finset.Ico 1 p,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) - (p : ℂ) / 2)) := by
    rw [hperron]
    refine Tendsto.sub ?_ tendsto_const_nhds
    have hcn_tend : Tendsto cn atTop atBot := by
      refine tendsto_atBot_mono' atTop (eventually_atTop.mpr ⟨2, fun n hn => by
        simp only [cn, hn, ↓reduceDIte]; exact hc_hi n hn⟩) ?_
      exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hdn_tend : Tendsto dn atTop atTop := by
      refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2, fun n hn => by
        simp only [dn, hn, ↓reduceDIte]; exact hd_lo n hn⟩) tendsto_natCast_atTop_atTop
    have hint' := MeasureTheory.intervalIntegral_tendsto_integral hF2_int hcn_tend hdn_tend
    have hdiv := hint'.div_const (2 * (Real.pi : ℂ))
    have heq : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F (xy 2 t) =
        (∫ t : ℝ, F (xy 2 t)) / (2 * (Real.pi : ℂ)) := by
      push_cast; ring
    rw [heq]; exact hdiv
  -- 4. Residue + left-edge + horizontal-edge bound for every n ≥ 2!
  -- Horizontal edges tend to 0 as n → ∞!
  have hhoriz_bound : ∀ n : ℕ, 2 ≤ n →
      ‖horizontalEdge F (cn n) (-1 / 2) 2 - horizontalEdge F (dn n) (-1 / 2) 2‖ ≤
        (5 * (p : ℝ) ^ 2 / (2 * Real.pi)) *
          ((60 + 200 * Real.log (7 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) := by
    intro n hn
    have hOneEdge : ∀ (T : ℝ), (n : ℝ) ≤ |T| → |T| ≤ (n : ℝ) + 1 →
        (∀ r : Root xiZeta, 1 / (2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3)) ≤ |T - r.val.im|) →
        ‖horizontalEdge F T (-1 / 2) 2‖ ≤
          (5 / 2 * (p : ℝ) ^ 2 / (2 * Real.pi)) *
            ((60 + 200 * Real.log (7 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) := by
      intro T hT_lo hT_hi hT_dist
      set Lg : ℝ := Real.log (7 + (n : ℝ))
      have hLg_nn : 0 ≤ Lg := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hS_val : (logDeriv xiZeta (2 + T * I) - logDeriv xiZeta (-1 + T * I)).re ≤ 7 + 16 * Lg := by
        have h1 := hadamard_xiZeta_re_le T
        have h2 : Real.log (4 + |T|) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
        linarith
      set eps : ℝ := 1 / (2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3))
      have heps : 0 < eps := by
        have : 0 ≤ Real.log (4 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
        positivity
      have hinv_eps : 1 / eps ≤ 22 + 36 * Lg := by
        have h1 : 1 / eps = 2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3) := by
          dsimp only [eps]; rw [one_div_one_div]
        have h2 : Real.log (4 + ((n : ℝ) + 1)) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
        linarith
      have hpt : ∀ σ ∈ uIcc (-1 / 2 : ℝ) 2,
          ‖F (xy σ T)‖ ≤ (p : ℝ) ^ 2 * ((60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2)) := by
        intro σ hσ
        rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 2)] at hσ
        set s := xy σ T
        have hs_re : s.re = σ := by simp [s, xy]
        have hs_im : s.im = T := by simp [s, xy]
        have hT_ne : T ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hT_lo
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.im h; simp [hs_im] at this; exact hT_ne this
        have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.im h; simp [hs_im] at this; exact hT_ne this
        have hxi_ne : xiZeta s ≠ 0 := by
          intro h0
          have hd := hT_dist ⟨s, ⟨0, (entire_xiZeta.pos_iff s).mpr h0⟩⟩
          simp [hs_im] at hd; linarith
        have hrel := neg_logDeriv_riemannZeta_eq (z := s) (by linarith [hσ.1]) hs0 hs1 hxi_ne
        have hxi_sub := norm_logDeriv_sub_two_le_of_dist entire_xiZeta smallGrowth_xiZeta
          (fun ρ hρ => xiZeta_zero_re hρ) heps (by positivity) hS_val hT_dist (by linarith [hσ.1]) hσ.2
          (xiZeta_ne_zero_of_one_lt_re (by simp))
        have hxi2 := norm_logDeriv_xiZeta_two_le T
        have hlogT : Real.log (4 + |T|) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
        have hxi_s : ‖logDeriv xiZeta s‖ ≤ (65 / 24 : ℝ) * (7 + 16 * Lg) +
            (13 / 12 : ℝ) * (7 + 16 * Lg) * (22 + 36 * Lg + 2 / 3) + (7 / 2 + 8 * Lg) := by
          have htri := norm_le_norm_sub_add (logDeriv xiZeta s) (logDeriv xiZeta (2 + T * I))
          have hmul : (13 / 12 : ℝ) * (7 + 16 * Lg) * (1 / eps + 2 / 3) ≤
              (13 / 12 : ℝ) * (7 + 16 * Lg) * (22 + 36 * Lg + 2 / 3) := by gcongr
          have hs_eq : s = (σ : ℂ) + T * I := rfl
          rw [hs_eq] at htri ⊢
          linarith
        have hG_s : ‖logDeriv Complex.Gammaℝ (s + 2)‖ ≤ 13 / 10 + 8 * Lg := by
          have h1 := digamma_le (s := s + 2) (by simp [hs_re]; linarith [hσ.1])
          have hns2 : ‖s + 2‖ ≤ 4 + |T| := by
            have hre2 : (s + 2).re = σ + 2 := by simp [hs_re]
            have him2 : (s + 2).im = T := by simp [hs_im]
            have hsq : ‖s + 2‖ ^ 2 ≤ (4 + |T|) ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hre2, him2]
              nlinarith [hσ.1, hσ.2, sq_abs T, abs_nonneg T]
            nlinarith [norm_nonneg (s + 2), abs_nonneg T]
          have hlog2 : Real.log (2 + ‖s + 2‖) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
          linarith [gammaBase_norm_le]
        have hinv1 : ‖1 / (s - 1)‖ ≤ 1 := by
          rw [norm_div, norm_one]
          have hge : (1 : ℝ) ≤ ‖s - 1‖ := by
            have h1 := Complex.abs_im_le_norm (s - 1); simp [hs_im] at h1
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          simpa using one_div_le_one_div_of_le (by norm_num) hge
        have hnum_L : ‖-logDeriv riemannZeta s‖ ≤ (60 + 200 * Lg) ^ 2 := by
          rw [hrel]
          have htri : ‖1 / (s - 1) + logDeriv Complex.Gammaℝ (s + 2) - logDeriv xiZeta s‖ ≤
              ‖1 / (s - 1)‖ + ‖logDeriv Complex.Gammaℝ (s + 2)‖ + ‖logDeriv xiZeta s‖ := by
            linarith [norm_sub_le (1 / (s - 1) + logDeriv Complex.Gammaℝ (s + 2)) (logDeriv xiZeta s),
              norm_add_le (1 / (s - 1)) (logDeriv Complex.Gammaℝ (s + 2))]
          nlinarith
        have hpow : ‖(p : ℂ) ^ s‖ ≤ (p : ℝ) ^ 2 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, hs_re]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge1
          calc (p : ℝ) ^ σ ≤ (p : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 hσ.2
            _ = (p : ℝ) ^ 2 := Real.rpow_two (p : ℝ)
        have hden : (n : ℝ) ^ 2 ≤ ‖s * (s + 1)‖ := by
          rw [norm_mul]
          have h1 : (n : ℝ) ≤ ‖s‖ := hT_lo.trans (by simpa [hs_im] using Complex.abs_im_le_norm s)
          have h2 : (n : ℝ) ≤ ‖s + 1‖ := hT_lo.trans (by simpa [hs_im] using Complex.abs_im_le_norm (s + 1))
          rw [sq]; exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [norm_mul] at hden
        simp only [F, norm_div, norm_mul]
        calc
          ‖(p : ℂ) ^ s‖ * ‖-logDeriv riemannZeta s‖ / (‖s‖ * ‖s + 1‖)
            ≤ ((p : ℝ) ^ 2 * (60 + 200 * Lg) ^ 2) / ((n : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) (mul_le_mul hpow hnum_L (norm_nonneg _) (by positivity))
                (by positivity) hden
          _ = (p : ℝ) ^ 2 * ((60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2)) := by ring
      unfold horizontalEdge
      have hden : ‖(2 : ℂ) * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      rw [norm_div, hden,
        show (5 / 2 : ℝ) * (p : ℝ) ^ 2 / (2 * Real.pi) * ((60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2)) =
          ((5 / 2 : ℝ) * (p : ℝ) ^ 2 * ((60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2))) / (2 * Real.pi) by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hlen : |(2 : ℝ) - (-1 / 2 : ℝ)| = 5 / 2 := by norm_num
      have hbi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := 2)
        (C := (p : ℝ) ^ 2 * ((60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2)))
        (fun σ hσ => hpt σ (by rw [uIoc_of_le (by norm_num)] at hσ; rw [uIcc_of_le (by norm_num)]; exact ⟨hσ.1.le, hσ.2⟩))
      rw [hlen] at hbi
      linarith
    have hc_ok := hOneEdge (cn n) (by
      simp only [cn, hn, ↓reduceDIte]
      rw [abs_of_nonpos (by linarith [hc_hi n hn, Nat.cast_nonneg (α := ℝ) n])]; linarith [hc_hi n hn])
      (by
        simp only [cn, hn, ↓reduceDIte]
        rw [abs_of_nonpos (by linarith [hc_hi n hn, Nat.cast_nonneg (α := ℝ) n])]; linarith [hc_lo n hn])
      (by simp only [cn, hn, ↓reduceDIte]; exact hc_dist n hn)
    have hd_ok := hOneEdge (dn n) (by
      simp only [dn, hn, ↓reduceDIte]
      rw [abs_of_nonneg (by linarith [hd_lo n hn, Nat.cast_nonneg (α := ℝ) n])]; exact hd_lo n hn)
      (by
        simp only [dn, hn, ↓reduceDIte]
        rw [abs_of_nonneg (by linarith [hd_lo n hn, Nat.cast_nonneg (α := ℝ) n])]; exact hd_hi n hn)
      (by simp only [dn, hn, ↓reduceDIte]; exact hd_dist n hn)
    calc
      ‖horizontalEdge F (cn n) (-1 / 2) 2 - horizontalEdge F (dn n) (-1 / 2) 2‖
        ≤ ‖horizontalEdge F (cn n) (-1 / 2) 2‖ + ‖horizontalEdge F (dn n) (-1 / 2) 2‖ := norm_sub_le _ _
      _ ≤ (5 / 2 : ℝ) * (p : ℝ) ^ 2 / (2 * Real.pi) * ((60 + 200 * Real.log (7 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) +
          (5 / 2 : ℝ) * (p : ℝ) ^ 2 / (2 * Real.pi) * ((60 + 200 * Real.log (7 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) :=
        add_le_add hc_ok hd_ok
      _ = _ := by ring
  -- 5. Residue theorem on closedRect (-1/2) 2 (cn n) (dn n) for every n ≥ 2!
  have hrect_bound : ∀ n : ℕ, 2 ≤ n →
      ‖verticalEdge F 2 (cn n) (dn n) - (p : ℂ) / 2‖ ≤
        (4999 / 100000 : ℝ) * Real.sqrt p + 204 / 100 + 89 / 100 +
          (5 * (p : ℝ) ^ 2 / (2 * Real.pi)) *
            ((60 + 200 * Real.log (7 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) := by
    intro n hn
    set c := cn n
    set d := dn n
    have hc_le : c ≤ -2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : c ≤ -(n : ℝ) := by simp only [c, cn, hn, ↓reduceDIte]; exact hc_hi n hn
      linarith
    have hd_ge : 2 ≤ d := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (n : ℝ) ≤ d := by simp only [d, dn, hn, ↓reduceDIte]; exact hd_lo n hn
      linarith
    have hcd : c ≤ d := by linarith
    have hc_dist' : ∀ r : Root xiZeta, c ≠ r.val.im := by
      intro r heq
      have h1 : 1 / (2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3)) ≤ |c - r.val.im| := by
        simp only [c, cn, hn, ↓reduceDIte]; exact hc_dist n hn r
      rw [heq, sub_self, abs_zero] at h1
      have hlog : 0 ≤ Real.log (4 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpos : (0 : ℝ) < 1 / (2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3)) := by positivity
      linarith
    have hd_dist' : ∀ r : Root xiZeta, d ≠ r.val.im := by
      intro r heq
      have h1 : 1 / (2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3)) ≤ |d - r.val.im| := by
        simp only [d, dn, hn, ↓reduceDIte]; exact hd_dist n hn r
      rw [heq, sub_self, abs_zero] at h1
      have hlog : 0 ≤ Real.log (4 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpos : (0 : ℝ) < 1 / (2 * ((13 / 12 : ℝ) * (7 + 16 * Real.log (4 + ((n : ℝ) + 1))) + 3)) := by positivity
      linarith
    -- Finite set of zeros of xiZeta in closedRect (-1/2) 2 c d
    have hfin_roots : {r : Root xiZeta | r.val.im ∈ Icc c d}.Finite := by
      have hsum := hasSum_xiZeta_of_gt_one (σ := 2) (by norm_num)
      set M := max |c| |d|
      have hlb : ∀ r : Root xiZeta, r.val.im ∈ Icc c d →
          (2 - 1 / 2 : ℝ) / ((2 - 1 / 2 : ℝ) ^ 2 + M ^ 2) ≤
            (2 - 1 / 2 : ℝ) / ((2 - 1 / 2 : ℝ) ^ 2 + r.val.im ^ 2) := by
        intro r hr
        have habs : |r.val.im| ≤ M := by
          rw [abs_le]; constructor
          · linarith [hr.1, (abs_le.mp (le_max_left |c| |d|)).1]
          · linarith [hr.2, (abs_le.mp (le_max_right |c| |d|)).2]
        have hsq : r.val.im ^ 2 ≤ M ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at this
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hev := hsum.summable.tendsto_cofinite_zero.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < (2 - 1 / 2) / ((2 - 1 / 2) ^ 2 + M ^ 2)))
      rw [Filter.eventually_cofinite] at hev
      exact hev.subset (fun r hr => not_lt.mpr (hlb r hr))
    classical
    set Rset : Finset (Root xiZeta) := hfin_roots.toFinset
    set Zvals : Finset ℂ := Rset.image (fun r => r.val)
    set poles : Finset ℂ := insert (0 : ℂ) (insert (1 : ℂ) Zvals)
    have h0_notin : (0 : ℂ) ∉ Zvals := by
      intro h; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
      have := xiZeta_zero_re r.zero; rw [hr] at this; norm_num at this
    have h1_notin : (1 : ℂ) ∉ Zvals := by
      intro h; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
      have := xiZeta_zero_re r.zero; rw [hr] at this; norm_num at this
    -- All poles lie in innerRect (-1/2) 2 c d!
    have hpoles_in : ∀ z ∈ poles, z ∈ innerRect (-1 / 2) 2 c d := by
      intro z hz
      simp only [poles, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · refine ⟨⟨by norm_num, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · refine ⟨⟨by norm_num, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
        have hmem := hfin_roots.mem_toFinset.mp hr
        have hre := xiZeta_zero_re r.zero
        refine ⟨⟨by linarith, by linarith⟩, ⟨lt_of_le_of_ne hmem.1 (hc_dist' r), lt_of_le_of_ne hmem.2 (hd_dist' r).symm⟩⟩
    -- F is differentiable on closedRect (-1/2) 2 c d  poles!
    have hF_diff : DifferentiableOn ℂ F (closedRect (-1 / 2) 2 c d \ poles) := by
      intro z ⟨hz_rect, hz_not⟩
      have hz_re : -1 / 2 ≤ z.re ∧ z.re ≤ 2 := by
        have := hz_rect.1; rwa [uIcc_of_le (by norm_num)] at this
      have hz_im : c ≤ z.im ∧ z.im ≤ d := by
        have := hz_rect.2; rwa [uIcc_of_le hcd] at this
      have hz0 : z ≠ 0 := fun h => hz_not (by simp [poles, h])
      have hz1 : z ≠ 1 := fun h => hz_not (by simp [poles, h])
      have hxi_ne : xiZeta z ≠ 0 := by
        intro h0
        apply hz_not
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
        exact ⟨⟨z, ⟨0, (entire_xiZeta.pos_iff z).mpr h0⟩⟩, hfin_roots.mem_toFinset.mpr hz_im, rfl⟩
      have hz_m1 : z + 1 ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [Complex.div_ofNat_re] at this; linarith
      have hnot_int : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
        intro m hm
        cases m with
        | zero => exact hz0 (by simpa using hm)
        | succ k =>
            have := congrArg Complex.re hm
            simp at this
            linarith [Nat.cast_nonneg (α := ℝ) k]
      have hζne : riemannZeta z ≠ 0 := by
        intro h0; apply hxi_ne
        rw [xiZeta_eq_mul_completed hz0 hz1, riemannZeta_def_of_ne_zero hz0] at *
        have hcomp : completedRiemannZeta z = 0 := (div_eq_zero_iff.mp h0).resolve_right
          (GammaR_ne_zero_of_not_nonpos_int hnot_int)
        rw [hcomp, mul_zero]
      have hζ_ana : AnalyticAt ℂ riemannZeta z := by
        have hd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
          fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
        exact (hd.analyticOnNhd isOpen_ne) z hz1
      have hld_d : DifferentiableAt ℂ (fun w => -logDeriv riemannZeta w) z := by
        have hEq : (fun w => -logDeriv riemannZeta w) = fun w => -(deriv riemannZeta w / riemannZeta w) :=
          funext fun w => by rw [logDeriv_apply]
        rw [hEq]
        exact (hζ_ana.deriv.differentiableAt.div hζ_ana.differentiableAt hζne).neg
      have hpow_d : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ w) z :=
        differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hp_pos.ne'))
      exact ((hpow_d.mul hld_d).div (differentiableAt_id.mul (differentiableAt_id.add_const 1))
        (mul_ne_zero hz0 hz_m1)).differentiableWithinAt
    -- Residue function r(z)
    let res : ℂ → ℂ := fun z =>
      if z = 0 then -logDeriv riemannZeta (0 : ℂ)
      else if z = 1 then (p : ℂ) / 2
      else -((analyticOrderNatAt xiZeta z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))
    have hres_lim : ∀ z ∈ poles, Tendsto (fun w => F w * (w - z)) (𝓝[≠] z) (𝓝 (res z)) := by
      intro z hz
      simp only [poles, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · -- Pole at z = 0
        simp only [res, ↓reduceIte, sub_zero]
        have hEq : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
            F w * w = (p : ℂ) ^ w * (-logDeriv riemannZeta w) / (w + 1) := by
          have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w + 1 ≠ 0 :=
            (isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds (by norm_num)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with w hw hw1
          have hw0 : w ≠ 0 := hw
          simp only [F]
          rw [mul_comm w (w + 1), div_mul_eq_mul_div, mul_div_mul_right _ _ hw0]
        have hζ_ana : AnalyticAt ℂ riemannZeta (0 : ℂ) := by
          have hd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
            fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
          exact (hd.analyticOnNhd isOpen_ne) (0 : ℂ) (by norm_num)
        have hζ0 : riemannZeta (0 : ℂ) ≠ 0 := by rw [riemannZeta_zero]; norm_num
        have hcont : ContinuousAt (fun w : ℂ => (p : ℂ) ^ w * (-logDeriv riemannZeta w) / (w + 1)) (0 : ℂ) := by
          refine ContinuousAt.div (ContinuousAt.mul ?_ ?_) (continuousAt_id.add continuousAt_const) (by norm_num)
          · exact (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hp_pos.ne'))).continuousAt
          · rw [show (fun w => -logDeriv riemannZeta w) = fun w => -(deriv riemannZeta w / riemannZeta w) from
              funext fun w => by rw [logDeriv_apply]]
            exact (hζ_ana.deriv.continuousAt.div hζ_ana.continuousAt hζ0).neg
        have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ)))
        simp only [Complex.cpow_zero, one_mul, zero_add, div_one] at ht
        exact ht.congr' (hEq.mono fun _ h => h.symm)
      · -- Pole at z = 1
        simp only [res, one_ne_zero, ↓reduceIte]
        have hEq : ∀ᶠ w in 𝓝[≠] (1 : ℂ),
            F w * (w - 1) = (p : ℂ) ^ w * (1 + (w - 1) * (logDeriv Complex.Gammaℝ (w + 2) - logDeriv xiZeta w)) /
              (w * (w + 1)) := by
          have h1 : ∀ᶠ w in 𝓝 (1 : ℂ), (0 : ℝ) < w.re :=
            (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
          have h2 : ∀ᶠ w in 𝓝 (1 : ℂ), xiZeta w ≠ 0 :=
            differentiable_xiZeta.continuous.continuousAt.eventually_ne (by simp [xiZeta])
          filter_upwards [nhdsWithin_le_nhds (h1.and h2), self_mem_nhdsWithin] with w ⟨hw_re, hw_xi⟩ hw1
          have hw0 : w ≠ 0 := by intro h; rw [h] at hw_re; norm_num at hw_re
          have hrel := neg_logDeriv_riemannZeta_eq (z := w) (by linarith) hw0 hw1 hw_xi
          have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
          have hwp1 : w + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
          simp only [F, hrel]; field_simp [hw0, hwp1, hsub]; ring
        have h3_not : ∀ m : ℕ, (3 : ℂ) / 2 ≠ -(m : ℂ) := by
          intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hG3 : ContinuousAt (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 2)) (1 : ℂ) := by
          have hana : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) (1 : ℂ) := by
            have ho : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const continuous_re
            have hd : DifferentiableOn ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) {w : ℂ | -1 < w.re} := by
              intro w hw
              have hwn : ∀ m : ℕ, (w + 2) / 2 ≠ -(m : ℂ) := by
                intro m hm
                have hw' : (-1 : ℝ) < w.re := hw
                have := congrArg Complex.re hm
                simp [Complex.div_ofNat_re] at this
                linarith [Nat.cast_nonneg (α := ℝ) m]
              exact ((differentiableAt_GammaR_of_not_nonpos_int hwn).comp w (differentiableAt_id.add_const 2)).differentiableWithinAt
            exact (hd.analyticOnNhd ho) 1 (by simp)
          have hne : Complex.Gammaℝ ((1 : ℂ) + 2) ≠ 0 := by
            rw [show (1 : ℂ) + 2 = 3 by norm_num]; exact GammaR_ne_zero_of_not_nonpos_int h3_not
          have hEqG : (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 2)) =
              fun w => deriv (fun u => Complex.Gammaℝ (u + 2)) w / Complex.Gammaℝ (w + 2) := by
            ext w; rw [logDeriv_apply]; congr 1
            simpa using (deriv_comp_add_const Complex.Gammaℝ (2 : ℂ) w).symm
          rw [hEqG]
          exact hana.deriv.continuousAt.div hana.continuousAt hne
        have hxi1 : ContinuousAt (logDeriv xiZeta) (1 : ℂ) := by
          rw [show logDeriv xiZeta = fun w => deriv xiZeta w / xiZeta w from funext fun w => logDeriv_apply _ _]
          exact (entire_xiZeta.ana 1 trivial).deriv.continuousAt.div
            (entire_xiZeta.ana 1 trivial).continuousAt (by simp [xiZeta])
        have hcont : ContinuousAt (fun w : ℂ =>
            (p : ℂ) ^ w * (1 + (w - 1) * (logDeriv Complex.Gammaℝ (w + 2) - logDeriv xiZeta w)) / (w * (w + 1))) (1 : ℂ) := by
          refine ContinuousAt.div (ContinuousAt.mul ?_ ?_) (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (by norm_num)
          · exact (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hp_pos.ne'))).continuousAt
          · exact continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul (hG3.sub hxi1))
        have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(1 : ℂ)}ᶜ)))
        simp only [Complex.cpow_one, sub_self, zero_mul, add_zero, mul_one, one_mul,
          show (1 : ℂ) + 1 = 2 by norm_num] at ht
        exact ht.congr' (hEq.mono fun _ h => h.symm)
      · -- Pole at a zero ρ = z of xiZeta
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
        set ρ := r.val
        have hρ_re : ρ.re = 1 / 2 := xiZeta_zero_re r.zero
        have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hρ_re; norm_num at hρ_re
        have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hρ_re; norm_num at hρ_re
        have hρm1 : ρ + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hρ_re] at this; norm_num at this
        simp only [res, hρ0, hρ1, ↓reduceIte]
        have hEq : ∀ᶠ w in 𝓝[≠] ρ,
            F w * (w - ρ) =
              ((p : ℂ) ^ w / (w * (w + 1))) *
                ((1 / (w - 1) + logDeriv Complex.Gammaℝ (w + 2)) * (w - ρ) - logDeriv xiZeta w * (w - ρ)) := by
          have h1 : ∀ᶠ w in 𝓝 ρ, (0 : ℝ) < w.re ∧ w ≠ 1 :=
            ((isOpen_lt continuous_const continuous_re).inter isOpen_ne).mem_nhds ⟨by simp [hρ_re], hρ1⟩
          have h2 : ∀ᶠ w in 𝓝[≠] ρ, xiZeta w ≠ 0 := by
            have hana := entire_xiZeta.ana ρ trivial
            exact (hana.eventually_eq_zero_or_eventually_ne_zero).resolve_left (fun h => by
              have htop : analyticOrderAt xiZeta ρ = ⊤ :=
                (analyticOrderAt_eq_top.mpr h)
              exact entire_xiZeta.finite_ord ρ htop)
          filter_upwards [nhdsWithin_le_nhds h1, h2] with w ⟨hw_re, hw1⟩ hw_xi
          have hw0 : w ≠ 0 := by intro h; rw [h] at hw_re; norm_num at hw_re
          have hrel := neg_logDeriv_riemannZeta_eq (z := w) (by linarith) hw0 hw1 hw_xi
          simp only [F, hrel]; ring
        have hG_cont : ContinuousAt (fun w : ℂ => 1 / (w - 1) + logDeriv Complex.Gammaℝ (w + 2)) ρ := by
          refine ContinuousAt.add (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hρ1)) ?_
          have hana : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) ρ := by
            have ho : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const continuous_re
            have hd : DifferentiableOn ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) {w : ℂ | -1 < w.re} := by
              intro w hw
              have hwn : ∀ m : ℕ, (w + 2) / 2 ≠ -(m : ℂ) := by
                intro m hm
                have hw' : (-1 : ℝ) < w.re := hw
                have := congrArg Complex.re hm
                simp [Complex.div_ofNat_re] at this
                linarith [Nat.cast_nonneg (α := ℝ) m]
              exact ((differentiableAt_GammaR_of_not_nonpos_int hwn).comp w (differentiableAt_id.add_const 2)).differentiableWithinAt
            exact (hd.analyticOnNhd ho) ρ (by simp; linarith)
          have hne : Complex.Gammaℝ (ρ + 2) ≠ 0 := GammaR_ne_zero_of_not_nonpos_int (by
            intro m hm; have := congrArg Complex.re hm; simp [hρ_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m])
          have hEqG : (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 2)) =
              fun w => deriv (fun u => Complex.Gammaℝ (u + 2)) w / Complex.Gammaℝ (w + 2) := by
            ext w; rw [logDeriv_apply]; congr 1
            simpa using (deriv_comp_add_const Complex.Gammaℝ (2 : ℂ) w).symm
          rw [hEqG]
          exact hana.deriv.continuousAt.div hana.continuousAt hne
        have hpref : ContinuousAt (fun w : ℂ => (p : ℂ) ^ w / (w * (w + 1))) ρ :=
          (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hp_pos.ne'))).continuousAt.div
            (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (mul_ne_zero hρ0 hρm1)
        have hsub0 : Tendsto (fun w : ℂ => w - ρ) (𝓝[≠] ρ) (𝓝 0) := by
          simpa using ((tendsto_id (x := 𝓝 ρ)).mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := ρ))
        have hterm1 : Tendsto (fun w => (1 / (w - 1) + logDeriv Complex.Gammaℝ (w + 2)) * (w - ρ))
            (𝓝[≠] ρ) (𝓝 0) := by
          simpa using (hG_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ}ᶜ)))).mul hsub0
        have hterm2 := tendsto_logDeriv_mul_sub entire_xiZeta ρ
        have hprod := (hpref.tendsto.mono_left nhdsWithin_le_nhds).mul (hterm1.sub hterm2)
        have hlim_eq : ((p : ℂ) ^ ρ / (ρ * (ρ + 1))) * (0 - (analyticOrderNatAt xiZeta ρ : ℂ)) =
            -(analyticOrderNatAt xiZeta ρ : ℂ) * (p : ℂ) ^ ρ / (ρ * (ρ + 1)) := by ring
        rw [hlim_eq] at hprod
        exact hprod.congr' (hEq.mono fun _ h => h.symm)
    -- Apply Rectangle.residues!
    have hresidues := residues hpoles_in hF_diff hres_lim
    -- Split the sum of residues: 0, 1, and Zvals!
    have hsum_poles : ∑ z ∈ poles, res z =
        -logDeriv riemannZeta (0 : ℂ) + (p : ℂ) / 2 +
        ∑ z ∈ Zvals, -((analyticOrderNatAt xiZeta z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1)) := by
      rw [Finset.sum_insert (by simp [h0_notin]), Finset.sum_insert h1_notin]
      have hr0 : res 0 = -logDeriv riemannZeta (0 : ℂ) := by simp [res]
      have hr1 : res 1 = (p : ℂ) / 2 := by simp [res]
      rw [hr0, hr1, add_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl (fun z hz => ?_)
      have hz0 : z ≠ 0 := fun h => h0_notin (h ▸ hz)
      have hz1 : z ≠ 1 := fun h => h1_notin (h ▸ hz)
      simp [res, hz0, hz1]
    -- Bound the zero-residue sum by (4999/100000) * √p!
    have hzero_res_le :
        ‖∑ z ∈ Zvals, -((analyticOrderNatAt xiZeta z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))‖ ≤
          (4999 / 100000 : ℝ) * Real.sqrt p := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_eq : ∀ z ∈ Zvals,
          ‖-((analyticOrderNatAt xiZeta z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))‖ =
            ∑ r ∈ Root.atVal xiZeta z, Real.sqrt p * (1 / ‖r.val * (r.val + 1)‖) := by
        intro z hz
        obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hz
        have hre : r0.val.re = 1 / 2 := xiZeta_zero_re r0.zero
        have hpow : ‖(p : ℂ) ^ r0.val‖ = Real.sqrt p := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, hre, Real.sqrt_eq_rpow]
        have hcard : (Root.atVal xiZeta r0.val).card = analyticOrderNatAt xiZeta r0.val := by
          simp [Root.atVal]
        have hsum_const : ∑ r ∈ Root.atVal xiZeta r0.val, Real.sqrt p * (1 / ‖r.val * (r.val + 1)‖) =
            (analyticOrderNatAt xiZeta r0.val : ℝ) * (Real.sqrt p * (1 / ‖r0.val * (r0.val + 1)‖)) := by
          rw [Finset.sum_congr rfl (fun r hr => by
            have hval : r.val = r0.val := by obtain ⟨a, ha⟩ := (by simpa [Root.atVal] using hr : ∃ a, { val := r0.val, idx := a } = r); exact (congrArg Root.val ha).symm
            rw [hval]), Finset.sum_const, nsmul_eq_mul, hcard]
        rw [hsum_const, norm_div, norm_mul, norm_neg, Complex.norm_natCast, hpow]
        ring
      rw [Finset.sum_congr rfl hterm_eq]
      have hdisj : (Zvals : Set ℂ).PairwiseDisjoint (fun z => Root.atVal xiZeta z) := by
        intro z1 _ z2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        have h1 : r.val = z1 := by obtain ⟨a, ha⟩ := (by simpa [Root.atVal] using hr1 : ∃ a, { val := z1, idx := a } = r); exact (congrArg Root.val ha).symm
        have h2 : r.val = z2 := by obtain ⟨a, ha⟩ := (by simpa [Root.atVal] using hr2 : ∃ a, { val := z2, idx := a } = r); exact (congrArg Root.val ha).symm
        exact hne (h1.symm.trans h2)
      rw [← Finset.sum_biUnion hdisj]
      have hsum_xi : Summable (fun r : Root xiZeta => 1 / ‖r.val * (r.val + 1)‖) := by
        have hsum := hasSum_xiZeta_of_gt_one (σ := 2) (by norm_num)
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_) (hsum.summable.mul_left (2 : ℝ))
        have hre := xiZeta_zero_re r.zero
        have hsq := norm_rho_mul_rho_add_one_sq hre
        have hnorm_pos : 0 < ‖r.val * (r.val + 1)‖ := by
          have : 0 < ‖r.val * (r.val + 1)‖ ^ 2 := by rw [hsq]; positivity
          nlinarith [norm_nonneg (r.val * (r.val + 1))]
        rw [show (2 : ℝ) * ((2 - 1 / 2 : ℝ) / ((2 - 1 / 2 : ℝ) ^ 2 + r.val.im ^ 2)) =
          3 / (9 / 4 + r.val.im ^ 2) by ring]
        rw [div_le_div_iff₀ hnorm_pos (by positivity), one_mul]
        have hsq_le : (9 / 4 + r.val.im ^ 2) ^ 2 ≤ (3 * ‖r.val * (r.val + 1)‖) ^ 2 := by
          rw [mul_pow, hsq]; nlinarith [sq_nonneg r.val.im]
        nlinarith [sq_nonneg (3 * ‖r.val * (r.val + 1)‖ - (9 / 4 + r.val.im ^ 2))]
      calc
        ∑ r ∈ Zvals.biUnion (Root.atVal xiZeta), Real.sqrt p * (1 / ‖r.val * (r.val + 1)‖)
          = Real.sqrt p * ∑ r ∈ Zvals.biUnion (Root.atVal xiZeta), (1 / ‖r.val * (r.val + 1)‖) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.sqrt p * ∑' r : Root xiZeta, (1 / ‖r.val * (r.val + 1)‖) :=
            mul_le_mul_of_nonneg_left (hsum_xi.sum_le_tsum _ (fun _ _ => by positivity)) hsqp_pos.le
        _ ≤ Real.sqrt p * (4999 / 100000) :=
            mul_le_mul_of_nonneg_left tsum_inv_rho_xiZeta_le hsqp_pos.le
        _ = (4999 / 100000 : ℝ) * Real.sqrt p := by ring
    -- Left vertical edge bound on Re(s) = -1/2
    have hleft_le : ‖verticalEdge F (-1 / 2) c d‖ ≤ (89 / 100 : ℝ) := by
      rw [verticalEdge]
      have hden_v : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      rw [norm_div, hden_v, ← one_div_mul_eq_div]
      have hpt_left : ∀ t : ℝ, ‖F (xy (-1 / 2) t)‖ ≤
          (1 / Real.sqrt p) * ((66 / 10 : ℝ) * (1 / (1 / 4 + t ^ 2)) + 16 * (Real.log (4 + |t|) / (1 / 4 + t ^ 2))) := by
        intro t
        have hpow : ‖(p : ℂ) ^ xy (-1 / 2) t‖ = 1 / Real.sqrt p := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, xy_re,
            show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
        have hden : 1 / 4 + t ^ 2 ≤ ‖xy (-1 / 2) t * (xy (-1 / 2) t + 1)‖ := by
          rw [norm_mul]
          have h1 : ‖xy (-1 / 2) t‖ ^ 2 = 1 / 4 + t ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, xy_re, xy_im]; ring
          have h2 : ‖xy (-1 / 2) t + 1‖ ^ 2 = 1 / 4 + t ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [xy]; ring
          have heq : ‖xy (-1 / 2) t‖ = ‖xy (-1 / 2) t + 1‖ := by
            nlinarith [norm_nonneg (xy (-1 / 2) t), norm_nonneg (xy (-1 / 2) t + 1)]
          rw [← heq, ← sq, h1]
        have hld := norm_neg_logDeriv_riemannZeta_left_le t
        simp only [F, norm_div, norm_mul, hpow]
        rw [norm_mul] at hden
        have hlog4_nn : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
        have h1 : 1 / Real.sqrt p * ‖-logDeriv riemannZeta (xy (-1 / 2) t)‖ /
            (‖xy (-1 / 2) t‖ * ‖xy (-1 / 2) t + 1‖) ≤
            1 / Real.sqrt p * ((66 / 10 : ℝ) + 16 * Real.log (4 + |t|)) / (1 / 4 + t ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hld (by positivity)) (by positivity) hden
        calc
          _ ≤ 1 / Real.sqrt p * ((66 / 10 : ℝ) + 16 * Real.log (4 + |t|)) / (1 / 4 + t ^ 2) := h1
          _ = (1 / Real.sqrt p) * ((66 / 10 : ℝ) * (1 / (1 / 4 + t ^ 2)) +
                16 * (Real.log (4 + |t|) / (1 / 4 + t ^ 2))) := by ring
      have hc_le_d : c ≤ d := by linarith
      have hF_cont : Continuous (fun t : ℝ => F (xy (-1 / 2) t)) := by
        refine Continuous.div (Continuous.mul ?_ ?_) ?_ (fun t => ?_)
        · exact Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
            (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        · rw [continuous_iff_continuousAt]
          intro t
          have hs_re : (xy (-1 / 2) t).re = -1 / 2 := xy_re _ _
          have hs1 : xy (-1 / 2) t ≠ 1 := by intro h; rw [h] at hs_re; norm_num at hs_re
          have hs0 : xy (-1 / 2) t ≠ 0 := by intro h; rw [h] at hs_re; norm_num at hs_re
          have hxi_ne : xiZeta (xy (-1 / 2) t) ≠ 0 := by
            intro h; have := xiZeta_zero_re h; linarith
          have hζ_ne : riemannZeta (xy (-1 / 2) t) ≠ 0 := by
            intro h
            have hcomp := xiZeta_eq_mul_completed hs0 hs1
            rw [riemannZeta_def_of_ne_zero hs0] at h
            have hGne : Complex.Gammaℝ (xy (-1 / 2) t) ≠ 0 := GammaR_ne_zero_of_not_nonpos_int (by
              intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re, hs_re] at this
              cases m with
              | zero => norm_num at this
              | succ k => simp at this; linarith [Nat.cast_nonneg (α := ℝ) k])
            have hcz : completedRiemannZeta (xy (-1 / 2) t) = 0 := (div_eq_zero_iff.mp h).resolve_right hGne
            rw [hcz, mul_zero] at hcomp
            exact hxi_ne hcomp
          have hζ_ana : AnalyticAt ℂ riemannZeta (xy (-1 / 2) t) := by
            have hd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
              fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
            exact (hd.analyticOnNhd isOpen_ne) (xy (-1 / 2) t) hs1
          have hld_cont : ContinuousAt (fun w => -logDeriv riemannZeta w) (xy (-1 / 2) t) := by
            have hEq : (fun w => -logDeriv riemannZeta w) = fun w => -(deriv riemannZeta w / riemannZeta w) :=
              funext fun w => by rw [logDeriv_apply]
            rw [hEq]
            exact (hζ_ana.deriv.continuousAt.div hζ_ana.continuousAt hζ_ne).neg
          exact hld_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
        · refine mul_ne_zero ?_ ?_
          · intro h; have := congrArg Complex.re h; simp [xy] at this
          · intro h; have := congrArg Complex.re h; simp [xy] at this; norm_num at this
      have hcont_1 : Continuous (fun t : ℝ => (1 : ℝ) / (1 / 4 + t ^ 2)) :=
        continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
      have hcont_2 : Continuous (fun t : ℝ => Real.log (4 + |t|) / (1 / 4 + t ^ 2)) := by
        rw [continuous_iff_continuousAt]
        intro t
        refine ContinuousAt.div ?_ (continuousAt_const.add (continuousAt_id.pow 2)) (by positivity)
        exact (Real.continuousAt_log (by positivity)).comp (continuousAt_const.add continuousAt_id.abs)
      have hint1 : IntervalIntegrable _ volume c d := hcont_1.intervalIntegrable c d
      have hint2 : IntervalIntegrable _ volume c d := hcont_2.intervalIntegrable c d
      have hdom_int : IntervalIntegrable (fun t : ℝ =>
          (1 / Real.sqrt p) * ((66 / 10 : ℝ) * (1 / (1 / 4 + t ^ 2)) + 16 * (Real.log (4 + |t|) / (1 / 4 + t ^ 2))))
          volume c d :=
        ((hint1.const_mul _).add (hint2.const_mul _)).const_mul _
      have hint_norm : ‖∫ t in c..d, F (xy (-1 / 2) t)‖ ≤
          ∫ t in c..d, (1 / Real.sqrt p) * ((66 / 10 : ℝ) * (1 / (1 / 4 + t ^ 2)) +
            16 * (Real.log (4 + |t|) / (1 / 4 + t ^ 2))) :=
        (intervalIntegral.norm_integral_le_integral_norm hc_le_d).trans
          (intervalIntegral.integral_mono_on hc_le_d ((hF_cont.norm.intervalIntegrable (μ := volume) c d)) hdom_int
            (fun t _ => hpt_left t))
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_norm
      have hb1 := integral_inv_quarter_add_sq_le c d hc_le_d
      have hb2 := leftEdge_log4_integral_le c d hc_le_d
      have hprod : (1 / (2 * Real.pi)) * ‖∫ t in c..d, F (xy (-1 / 2) t)‖ ≤
          (1 / Real.sqrt p) * (66 / 10 + 16 * (252 / 100)) := by
        calc
          (1 / (2 * Real.pi)) * ‖∫ t in c..d, F (xy (-1 / 2) t)‖
            ≤ (1 / (2 * Real.pi)) * ((1 / Real.sqrt p) *
                ((66 / 10 : ℝ) * (2 * Real.pi) + 16 * (2 * Real.pi * (252 / 100)))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine hint_norm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              linarith
          _ = (1 / Real.sqrt p) * (66 / 10 + 16 * (252 / 100)) := by
              have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
              field_simp [hpi_ne]
      refine hprod.trans ?_
      rw [show (1 / Real.sqrt p) * (66 / 10 + 16 * (252 / 100)) = (4692 / 100 : ℝ) / Real.sqrt p by ring]
      rw [div_le_iff₀ hsqp_pos]
      linarith [hsqp_gt]
    -- Combine contour identity:
    -- verticalEdge F 2 c d - p / 2 =
    --   (-logDeriv riemannZeta 0) + (∑ z ∈ Zvals, ...) + verticalEdge F (-1/2) c d - (horizontalEdge c - horizontalEdge d)
    have hsplit : verticalEdge F 2 c d - (p : ℂ) / 2 =
        (-logDeriv riemannZeta (0 : ℂ)) +
          (∑ z ∈ Zvals, -((analyticOrderNatAt xiZeta z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))) +
          verticalEdge F (-1 / 2) c d -
          (horizontalEdge F c (-1 / 2) 2 - horizontalEdge F d (-1 / 2) 2) := by
      have hbi : boundaryIntegral F (-1 / 2) 2 c d =
          verticalEdge F 2 c d - verticalEdge F (-1 / 2) c d +
          (horizontalEdge F c (-1 / 2) 2 - horizontalEdge F d (-1 / 2) 2) := by
        unfold boundaryIntegral; ring
      linear_combination hresidues - hbi + hsum_poles
    rw [hsplit]
    have htri := norm_sub_le
      ((-logDeriv riemannZeta (0 : ℂ)) +
        (∑ z ∈ Zvals, -((analyticOrderNatAt xiZeta z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))) +
        verticalEdge F (-1 / 2) c d)
      (horizontalEdge F c (-1 / 2) 2 - horizontalEdge F d (-1 / 2) 2)
    have htri2 := norm_add_le
      ((-logDeriv riemannZeta (0 : ℂ)) +
        (∑ z ∈ Zvals, -((analyticOrderNatAt xiZeta z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))))
      (verticalEdge F (-1 / 2) c d)
    have htri3 := norm_add_le
      (-logDeriv riemannZeta (0 : ℂ))
      (∑ z ∈ Zvals, -((analyticOrderNatAt xiZeta z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1)))
    have hhh := hhoriz_bound n hn
    linarith [norm_neg_logDeriv_riemannZeta_zero_le, hzero_res_le, hleft_le]
  -- 6. Take n → ∞!
  have htail_tend : Tendsto (fun n : ℕ =>
      (5 * (p : ℝ) ^ 2 / (2 * Real.pi)) * ((60 + 200 * Real.log (7 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (60 + 200 * Real.log (7 + (n : ℝ))) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun n : ℕ => Real.log (7 + (n : ℝ)) / (7 + (n : ℝ))) atTop (𝓝 0) := by
        have h_at : Tendsto (fun n : ℕ => (7 : ℝ) + (n : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_left _ 7 tendsto_natCast_atTop_atTop
        have h_lr := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp h_at
        simpa [Function.comp_def] using h_lr
      have hratio : Tendsto (fun n : ℕ => (7 + (n : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (7 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1' : Tendsto (fun n : ℕ => (7 : ℝ) / (n : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
          h0.add tendsto_const_nhds
        rw [zero_add] at h1'
        refine h1'.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      have hlog_n : Tendsto (fun n : ℕ => Real.log (7 + (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
        have hm := hlog_div.mul hratio
        rw [zero_mul] at hm
        refine hm.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have h7 : (7 : ℝ) + (n : ℝ) ≠ 0 := by positivity
        field_simp [h7]
      have h60 : Tendsto (fun n : ℕ => (60 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsum := h60.add (hlog_n.const_mul 200)
      rw [mul_zero, add_zero] at hsum
      refine hsum.congr (fun n => by ring)
    have hsq : Tendsto (fun n : ℕ => ((60 + 200 * Real.log (7 + (n : ℝ))) / (n : ℝ)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
      h1.pow 2
    rw [zero_pow two_ne_zero] at hsq
    have hmul := hsq.const_mul (5 * (p : ℝ) ^ 2 / (2 * Real.pi))
    rw [mul_zero] at hmul
    refine hmul.congr (fun n => by ring)
  have hrhs_tend : Tendsto (fun n : ℕ =>
      (4999 / 100000 : ℝ) * Real.sqrt p + 204 / 100 + 89 / 100 +
        (5 * (p : ℝ) ^ 2 / (2 * Real.pi)) * ((60 + 200 * Real.log (7 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)))
      atTop (𝓝 ((4999 / 100000 : ℝ) * Real.sqrt p + 204 / 100 + 89 / 100)) := by
    simpa using tendsto_const_nhds.add htail_tend
  have hlim_le : ‖(∑ n ∈ Finset.Ico 1 p,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) - (p : ℂ) / 2‖ ≤
      (4999 / 100000 : ℝ) * Real.sqrt p + 204 / 100 + 89 / 100 :=
    le_of_tendsto_of_tendsto hright_tend.norm hrhs_tend
      (eventually_ge_atTop 2 |>.mono fun n hn => hrect_bound n hn)
  have hfin : (4999 / 100000 : ℝ) * Real.sqrt p + 204 / 100 + 89 / 100 ≤ Real.sqrt p / 20 + 3 := by
    linarith [hsqp_pos]
  exact hlim_le.trans hfin

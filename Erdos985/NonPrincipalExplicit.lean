module

public import Erdos985.PrincipalExplicit

@[expose] public section

/-!
# Non-Principal Explicit Formula Bound for Bach's Lemma 1

For any prime `p > 2791` and any non-principal Dirichlet character `χ : DirichletCharacter ℂ p`
(`χ ≠ 1`), we prove:
`‖cesaroCharSum χ p‖ ≤ bachC p p * Real.sqrt p * Real.log p`.

This completes the non-principal half of `BachLemma1 p p`, using OpenAI's kernel-checked
Dirichlet GRH (`symmCompletedL_zero_re`), the Riesz-Cesàro Perron formula
(`cesaroCharSum_eq_integral`), the explicit zero-sum bound (`tsum_inv_rho_symmCompletedL_le`),
and the reusable contour-shift machinery (`ContourShift.lean`, `PrincipalExplicit.lean`).
-/

open scoped ComplexOrder LSeries.notation
open Complex Real MeasureTheory Filter Topology Set
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
open OAI.NumberTheory.HeckeWeil.E1

namespace Erdos985

/-! ### 1. Basic helpers for `symmCompletedL χ` and `χ.LFunction` -/

/-- For `1 < s.re`, `‖L(↗χ * ↗Λ, s)‖ ≤ (LSeries ↗Λ s.re).re`. -/
lemma norm_LSeries_twist_vonMangoldt_le {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p)
    {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s‖ ≤
      (LSeries ↗ArithmeticFunction.vonMangoldt (s.re : ℂ)).re := by
  have hsum_χ : LSeriesSummable (↗χ * ↗ArithmeticFunction.vonMangoldt) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hsum_Λ : LSeriesSummable ↗ArithmeticFunction.vonMangoldt (s.re : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs)
  have hre_sum : HasSum (fun n : ℕ => (LSeries.term ↗ArithmeticFunction.vonMangoldt (s.re : ℂ) n).re)
      (LSeries ↗ArithmeticFunction.vonMangoldt (s.re : ℂ)).re :=
    Complex.reCLM.hasSum hsum_Λ.hasSum
  rw [← hre_sum.tsum_eq]
  have hnorm_le : ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s‖ ≤
      ∑' n : ℕ, ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n‖ :=
    norm_tsum_le_tsum_norm hsum_χ.norm
  refine hnorm_le.trans (hsum_χ.norm.tsum_le_tsum (fun n => ?_) hre_sum.summable)
  cases n with
  | zero => simp [LSeries.term]
  | succ k =>
      set n := k + 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hn0 : n ≠ 0 := Nat.succ_ne_zero k
      have hterm_χ : ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n‖ =
          ‖χ n‖ * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        simp only [LSeries.term, hn0, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hterm_Λ : (LSeries.term ↗ArithmeticFunction.vonMangoldt (s.re : ℂ) n).re =
          ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        simp only [LSeries.term, hn0, ↓reduceIte]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le,
          ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hterm_χ, hterm_Λ]
      have hχ_le : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
      have hpow_pos : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn_pos _
      have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      exact div_le_div_of_nonneg_right (by nlinarith) hpow_pos.le

/-- Functional equation for `logDeriv (symmCompletedL χ)`:
`logDeriv (symmCompletedL χ) s = -logDeriv (symmCompletedL χ⁻¹) (1 - s)`. -/
lemma logDeriv_symmCompletedL_one_sub {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) (s : ℂ) :
    logDeriv (symmCompletedL χ) s = -logDeriv (symmCompletedL χ⁻¹) (1 - s) := by
  have hprim : χ.IsPrimitive := isPrimitive_of_prime_ne_one hχ
  have hχ_inv : χ⁻¹ ≠ 1 := by intro h; exact hχ (inv_eq_one.mp h)
  have hfe_fun : symmCompletedL χ = fun w : ℂ => χ.rootNumber * symmCompletedL χ⁻¹ (1 - w) := by
    ext w
    have h1 := symmCompletedL_one_sub hprim (1 - w)
    simpa [sub_sub_cancel] using h1
  have hroot_ne : χ.rootNumber ≠ 0 := by
    intro h0
    have h2 : symmCompletedL χ 2 = 0 := by
      rw [hfe_fun]; simp [h0]
    exact symmCompletedL_ne_zero_of_one_lt_re hχ (by norm_num : (1 : ℝ) < (2 : ℂ).re) h2
  have hd : HasDerivAt (fun w : ℂ => χ.rootNumber * symmCompletedL χ⁻¹ (1 - w))
      (χ.rootNumber * (deriv (symmCompletedL χ⁻¹) (1 - s) * (-1))) s := by
    refine ((differentiable_symmCompletedL hχ_inv (1 - s)).hasDerivAt.comp s ?_).const_mul χ.rootNumber
    exact ((hasDerivAt_id' s).neg.const_add (1 : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [sub_eq_add_neg])
  have hdv : deriv (symmCompletedL χ) s = -(χ.rootNumber * deriv (symmCompletedL χ⁻¹) (1 - s)) := by
    rw [hfe_fun, hd.deriv]; ring
  have hv : symmCompletedL χ s = χ.rootNumber * symmCompletedL χ⁻¹ (1 - s) := by
    rw [hfe_fun]
  rw [logDeriv_apply, logDeriv_apply, hdv, hv, neg_div, mul_div_mul_left _ _ hroot_ne]

/-- Exact `logDeriv` relation between `χ.LFunction` and `symmCompletedL χ` on `-1 < z.re`
(away from `z = 0` when `χ` is even, and away from zeros of `symmCompletedL χ`). -/
lemma neg_logDeriv_LFunction_eq_even {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) (he : χ.Even) {z : ℂ} (hre : -1 < z.re) (hz0 : z ≠ 0)
    (hL : symmCompletedL χ z ≠ 0) :
    -logDeriv χ.LFunction z =
      Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (z + 2) - 1 / z -
        logDeriv (symmCompletedL χ) z := by
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnot_int : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
    intro m hm
    cases m with
    | zero => simp at hm; exact hz0 hm
    | succ k =>
        have h := congrArg Complex.re hm
        simp [Complex.div_ofNat_re, Complex.neg_re, Nat.cast_succ] at h
        linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG_ne : Complex.Gammaℝ z ≠ 0 := GammaR_ne_zero_of_not_nonpos_int hnot_int
  have hG_d : DifferentiableAt ℂ Complex.Gammaℝ z := differentiableAt_GammaR_of_not_nonpos_int hnot_int
  have hpow_ne : (p : ℂ) ^ (z / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp0)
  have hpow_d : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (w / 2)) z :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl hp0)
  have hL_d : DifferentiableAt ℂ χ.LFunction z := DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)
  have hL_ne : χ.LFunction z ≠ 0 := by
    intro h0
    apply hL
    unfold symmCompletedL
    have hEq := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hp1)
    rw [he.gammaFactor_def] at hEq
    rw [h0] at hEq
    have hcz : χ.completedLFunction z = 0 := (div_eq_zero_iff.mp hEq.symm).resolve_right hG_ne
    rw [hcz, mul_zero]
  have heq : symmCompletedL χ =ᶠ[𝓝 z] fun w => (p : ℂ) ^ (w / 2) * (Complex.Gammaℝ w * χ.LFunction w) := by
    have hopen : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
      (isOpen_lt continuous_const continuous_re).inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨hre, hz0⟩] with w ⟨hw_re, hw0⟩
    have hw_not : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := by
      intro m hm
      cases m with
      | zero => simp at hm; exact hw0 hm
      | succ k =>
          have h := congrArg Complex.re hm
          simp [Complex.div_ofNat_re, Complex.neg_re, Nat.cast_succ] at h
          have hw_re' : (-1 : ℝ) < w.re := hw_re
          linarith [hw_re', Nat.cast_nonneg (α := ℝ) k]
    unfold symmCompletedL
    have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w (Or.inr hp1)
    rw [he.gammaFactor_def] at hrel
    rw [hrel, mul_div_cancel₀ _ (GammaR_ne_zero_of_not_nonpos_int hw_not)]
  have hld_eq : logDeriv (symmCompletedL χ) z =
      logDeriv (fun w => (p : ℂ) ^ (w / 2) * (Complex.Gammaℝ w * χ.LFunction w)) z := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have h1 : logDeriv (fun w => (p : ℂ) ^ (w / 2) * (Complex.Gammaℝ w * χ.LFunction w)) z =
      logDeriv (fun w => (p : ℂ) ^ (w / 2)) z + logDeriv (fun w => Complex.Gammaℝ w * χ.LFunction w) z :=
    logDeriv_mul z hpow_ne (mul_ne_zero hG_ne hL_ne) hpow_d (hG_d.mul hL_d)
  have h2 : logDeriv (fun w : ℂ => (p : ℂ) ^ (w / 2)) z = Complex.log (p : ℂ) / 2 := by
    have hd : HasDerivAt (fun w : ℂ => (p : ℂ) ^ (w / 2))
        ((p : ℂ) ^ (z / 2) * Complex.log (p : ℂ) * (1 / 2)) z := by
      simpa using ((hasDerivAt_id' z).div_const 2).const_cpow (Or.inl hp0)
    rw [logDeriv_apply, hd.deriv, mul_assoc, mul_div_cancel_left₀ _ hpow_ne]; ring
  have h3 : logDeriv (fun w => Complex.Gammaℝ w * χ.LFunction w) z =
      logDeriv Complex.Gammaℝ z + logDeriv χ.LFunction z := by
    change logDeriv (Complex.Gammaℝ * χ.LFunction) z = _
    exact logDeriv_mul z hG_ne hL_ne hG_d hL_d
  have hshift := logDeriv_GammaR_add_two hnot_int
  linear_combination hld_eq + h1 + h2 + h3 - hshift

lemma neg_logDeriv_LFunction_eq_odd {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) (ho : χ.Odd) {z : ℂ} (hre : -1 < z.re)
    (hL : symmCompletedL χ z ≠ 0) :
    -logDeriv χ.LFunction z =
      Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (z + 1) -
        logDeriv (symmCompletedL χ) z := by
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnot_int : ∀ m : ℕ, (z + 1) / 2 ≠ -(m : ℂ) := by
    intro m hm
    have h := congrArg Complex.re hm
    simp [Complex.div_ofNat_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_ne : Complex.Gammaℝ (z + 1) ≠ 0 := GammaR_ne_zero_of_not_nonpos_int hnot_int
  have hG_d : DifferentiableAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 1)) z :=
    (differentiableAt_GammaR_of_not_nonpos_int hnot_int).comp z (differentiableAt_id.add_const 1)
  have hpow_ne : (p : ℂ) ^ (z / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp0)
  have hpow_d : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (w / 2)) z :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl hp0)
  have hL_d : DifferentiableAt ℂ χ.LFunction z := DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)
  have hL_ne : χ.LFunction z ≠ 0 := by
    intro h0
    apply hL
    unfold symmCompletedL
    have hEq := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hp1)
    rw [ho.gammaFactor_def] at hEq
    rw [h0] at hEq
    have hcz : χ.completedLFunction z = 0 := (div_eq_zero_iff.mp hEq.symm).resolve_right hG_ne
    rw [hcz, mul_zero]
  have heq : symmCompletedL χ =ᶠ[𝓝 z] fun w => (p : ℂ) ^ (w / 2) * (Complex.Gammaℝ (w + 1) * χ.LFunction w) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hre] with w hw_re
    have hw_not : ∀ m : ℕ, (w + 1) / 2 ≠ -(m : ℂ) := by
      intro m hm
      have h := congrArg Complex.re hm
      simp [Complex.div_ofNat_re] at h
      have hw_re' : (-1 : ℝ) < w.re := hw_re
      linarith [hw_re', Nat.cast_nonneg (α := ℝ) m]
    unfold symmCompletedL
    have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w (Or.inr hp1)
    rw [ho.gammaFactor_def] at hrel
    rw [hrel, mul_div_cancel₀ _ (GammaR_ne_zero_of_not_nonpos_int hw_not)]
  have hld_eq : logDeriv (symmCompletedL χ) z =
      logDeriv (fun w => (p : ℂ) ^ (w / 2) * (Complex.Gammaℝ (w + 1) * χ.LFunction w)) z := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have h1 : logDeriv (fun w => (p : ℂ) ^ (w / 2) * (Complex.Gammaℝ (w + 1) * χ.LFunction w)) z =
      logDeriv (fun w => (p : ℂ) ^ (w / 2)) z + logDeriv (fun w => Complex.Gammaℝ (w + 1) * χ.LFunction w) z :=
    logDeriv_mul z hpow_ne (mul_ne_zero hG_ne hL_ne) hpow_d (hG_d.mul hL_d)
  have h2 : logDeriv (fun w : ℂ => (p : ℂ) ^ (w / 2)) z = Complex.log (p : ℂ) / 2 := by
    have hd : HasDerivAt (fun w : ℂ => (p : ℂ) ^ (w / 2))
        ((p : ℂ) ^ (z / 2) * Complex.log (p : ℂ) * (1 / 2)) z := by
      simpa using ((hasDerivAt_id' z).div_const 2).const_cpow (Or.inl hp0)
    rw [logDeriv_apply, hd.deriv, mul_assoc, mul_div_cancel_left₀ _ hpow_ne]; ring
  have h3 : logDeriv (fun w => Complex.Gammaℝ (w + 1) * χ.LFunction w) z =
      logDeriv (fun w => Complex.Gammaℝ (w + 1)) z + logDeriv χ.LFunction z :=
    logDeriv_mul z hG_ne hL_ne hG_d hL_d
  have h4 : logDeriv (fun w : ℂ => Complex.Gammaℝ (w + 1)) z = logDeriv Complex.Gammaℝ (z + 1) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  linear_combination hld_eq + h1 + h2 + h3 + h4

/-! ### 2. Gammaℝ bound on `Re(z) ∈ [3/2, 5]` and `symmCompletedL` vertical/Hadamard bounds -/

/-- For `1 ≤ z.re ≤ 3`, `‖logDeriv Gammaℝ z‖ ≤ 13/10 + 8 * log (5 + |z.im|)`. -/
lemma norm_logDeriv_GammaR_strip_le {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 3) :
    ‖logDeriv Complex.Gammaℝ z‖ ≤ 13 / 10 + 8 * Real.log (5 + |z.im|) := by
  have h1 := digamma_le (s := z) (by linarith)
  have hnorm : ‖z‖ ≤ 3 + |z.im| := by
    have hle : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (by linarith)] at hle; linarith
  have hlog : Real.log (2 + ‖z‖) ≤ Real.log (5 + |z.im|) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith [gammaBase_norm_le]

/-- For `1 ≤ z.re ≤ 5`, `‖logDeriv Gammaℝ z‖ ≤ 13/10 + 8 * log (7 + |z.im|)`. -/
lemma norm_logDeriv_GammaR_strip5_le {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 5) :
    ‖logDeriv Complex.Gammaℝ z‖ ≤ 13 / 10 + 8 * Real.log (7 + |z.im|) := by
  have h1 := digamma_le (s := z) (by linarith)
  have hnorm : ‖z‖ ≤ 5 + |z.im| := by
    have hle : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (by linarith)] at hle; linarith
  have hlog : Real.log (2 + ‖z‖) ≤ Real.log (7 + |z.im|) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith [gammaBase_norm_le]

/-- Bound on `‖logDeriv (symmCompletedL χ) (2 + T * I)‖`. -/
lemma norm_logDeriv_symmCompletedL_two_le {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) (T : ℝ) :
    ‖logDeriv (symmCompletedL χ) (2 + (T : ℂ) * I)‖ ≤
      Real.log p / 2 + 2 + 8 * Real.log (5 + |T|) := by
  set s : ℂ := 2 + (T : ℂ) * I
  have hs_re : s.re = 2 := by simp [s]
  have hs_im : s.im = T := by simp [s]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; norm_num at hs_re
  have hxi_ne : symmCompletedL χ s ≠ 0 := symmCompletedL_ne_zero_of_one_lt_re hχ (by linarith)
  have hL_le : ‖logDeriv χ.LFunction s‖ ≤ 65 / 100 := by
    have hre1 : 1 < s.re := by linarith
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre1
    have hEq : χ.LFunction =ᶠ[𝓝 s] LSeries ↗χ := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hre1] with w hw
      exact DirichletCharacter.LFunction_eq_LSeries χ hw
    have hld : logDeriv χ.LFunction s = -LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s := by
      rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, hL, neg_div, neg_neg]
    rw [hld, norm_neg]
    have h1 := norm_LSeries_twist_vonMangoldt_le χ hre1
    rw [hs_re] at h1
    have h2 : (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re ≤ 65 / 100 := LSeries_vonMangoldt_two_le
    simpa using h1.trans h2
  have hlogp : ‖Complex.log (p : ℂ) / 2‖ = Real.log p / 2 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [norm_div, Complex.norm_ofNat, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]
  rcases χ.even_or_odd with he | ho
  · have hrel := neg_logDeriv_LFunction_eq_even hχ he (by linarith) hs0 hxi_ne
    have hnot : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
      intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re, hs_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hshift := logDeriv_GammaR_add_two hnot
    have hld : logDeriv (symmCompletedL χ) s =
        Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ s + logDeriv χ.LFunction s := by
      linear_combination hrel + hshift
    rw [hld]
    have hG := norm_logDeriv_GammaR_strip_le (z := s) (by linarith) (by linarith)
    rw [hs_im] at hG
    have htri : ‖Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ s + logDeriv χ.LFunction s‖ ≤
        ‖Complex.log (p : ℂ) / 2‖ + ‖logDeriv Complex.Gammaℝ s‖ + ‖logDeriv χ.LFunction s‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  · have hrel := neg_logDeriv_LFunction_eq_odd hχ ho (by linarith) hxi_ne
    have hld : logDeriv (symmCompletedL χ) s =
        Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (s + 1) + logDeriv χ.LFunction s := by
      linear_combination hrel
    rw [hld]
    have hG := norm_logDeriv_GammaR_strip_le (z := s + 1) (by rw [Complex.add_re, hs_re]; norm_num) (by rw [Complex.add_re, hs_re]; norm_num)
    simp [hs_im] at hG
    have htri : ‖Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (s + 1) + logDeriv χ.LFunction s‖ ≤
        ‖Complex.log (p : ℂ) / 2‖ + ‖logDeriv Complex.Gammaℝ (s + 1)‖ + ‖logDeriv χ.LFunction s‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith

/-- Hadamard real-part bound for `symmCompletedL χ` at height `T`. -/
lemma hadamard_symmCompletedL_re_le {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) (T : ℝ) :
    (logDeriv (symmCompletedL χ) (2 + (T : ℂ) * I) -
      logDeriv (symmCompletedL χ) (-1 + (T : ℂ) * I)).re ≤
      Real.log p + 4 + 16 * Real.log (5 + |T|) := by
  have hχ_inv : χ⁻¹ ≠ 1 := by intro h; exact hχ (inv_eq_one.mp h)
  have hfe := logDeriv_symmCompletedL_one_sub hχ (-1 + (T : ℂ) * I)
  have h1m : (1 : ℂ) - (-1 + (T : ℂ) * I) = 2 + ((-T : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1m] at hfe
  rw [hfe, sub_neg_eq_add, Complex.add_re]
  have h1 := (Complex.re_le_norm _).trans (norm_logDeriv_symmCompletedL_two_le hχ T)
  have h2 := (Complex.re_le_norm _).trans (norm_logDeriv_symmCompletedL_two_le hχ_inv (-T))
  rw [abs_neg] at h2
  linarith

/-! ### 3. Left vertical edge bound on `Re(s) = -1/2` -/

lemma norm_neg_logDeriv_LFunction_left_le {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖-logDeriv χ.LFunction (xy (-1 / 2) t)‖ ≤
      Real.log p + 66 / 10 + 16 * Real.log (5 + |t|) := by
  set s : ℂ := xy (-1 / 2) t
  have hs_re : s.re = -1 / 2 := xy_re _ _
  have hs_im : s.im = t := xy_im _ _
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; norm_num at hs_re
  have h1s_re : (1 - s).re = 3 / 2 := by simp [hs_re]; norm_num
  have h1s_im : (1 - s).im = -t := by simp [hs_im]
  have hχ_inv : χ⁻¹ ≠ 1 := by intro h; exact hχ (inv_eq_one.mp h)
  have hxi_ne : symmCompletedL χ s ≠ 0 := by
    intro h; have := symmCompletedL_zero_re hχ h; linarith
  have hxi_inv_ne : symmCompletedL χ⁻¹ (1 - s) ≠ 0 :=
    symmCompletedL_ne_zero_of_one_lt_re hχ_inv (by linarith)
  have hfe := logDeriv_symmCompletedL_one_sub hχ s
  have hlogp : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]
  have hL_inv : ‖logDeriv χ⁻¹.LFunction (1 - s)‖ ≤ 2 := by
    have hre1 : 1 < (1 - s).re := by linarith
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ⁻¹ hre1
    have hEq : χ⁻¹.LFunction =ᶠ[𝓝 (1 - s)] LSeries ↗χ⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hre1] with w hw
      exact DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hw
    have hld : logDeriv χ⁻¹.LFunction (1 - s) = -LSeries (↗χ⁻¹ * ↗ArithmeticFunction.vonMangoldt) (1 - s) := by
      rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, hL, neg_div, neg_neg]
    rw [hld, norm_neg]
    have h1 := norm_LSeries_twist_vonMangoldt_le χ⁻¹ hre1
    rw [h1s_re, show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by norm_num] at h1
    exact h1.trans LSeries_vonMangoldt_three_halves_le
  rcases χ.even_or_odd with he | ho
  · have he_inv : χ⁻¹.Even := by
      change χ⁻¹ (-1) = 1
      rw [MulChar.inv_apply', inv_neg, inv_one, he]
    have hrel_s := neg_logDeriv_LFunction_eq_even hχ he (by linarith) hs0 hxi_ne
    have h1s0 : 1 - s ≠ 0 := by intro h; rw [h] at h1s_re; norm_num at h1s_re
    have hrel_1s := neg_logDeriv_LFunction_eq_even hχ_inv he_inv (by linarith) h1s0 hxi_inv_ne
    have hnot1 : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := by
      intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re, h1s_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hshift1 := logDeriv_GammaR_add_two hnot1
    have hcomb : -logDeriv χ.LFunction s =
        Complex.log (p : ℂ) + logDeriv Complex.Gammaℝ (s + 2) + logDeriv Complex.Gammaℝ (1 - s) -
          1 / s + logDeriv χ⁻¹.LFunction (1 - s) := by
      linear_combination hrel_s + hrel_1s + hshift1 - hfe
    rw [hcomb]
    have hG1 := norm_logDeriv_GammaR_strip_le (z := s + 2) (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
    simp [hs_im] at hG1
    have hG2 := norm_logDeriv_GammaR_strip_le (z := 1 - s) (by linarith) (by linarith)
    rw [h1s_im, abs_neg] at hG2
    have hinv_s : ‖(1 : ℂ) / s‖ ≤ 2 := by
      rw [norm_div, norm_one]
      have hns : (1 / 2 : ℝ) ≤ ‖s‖ := by
        have := Complex.abs_re_le_norm s; rw [hs_re] at this; norm_num at this; exact this
      rw [div_le_iff₀ (by linarith)]; linarith
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
    linarith
  · have ho_inv : χ⁻¹.Odd := by
      change χ⁻¹ (-1) = -1
      rw [MulChar.inv_apply', inv_neg, inv_one, ho]
    have hrel_s := neg_logDeriv_LFunction_eq_odd hχ ho (by linarith) hxi_ne
    have hrel_1s := neg_logDeriv_LFunction_eq_odd hχ_inv ho_inv (by linarith) hxi_inv_ne
    have hnot_s1 : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ) := by
      intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re, hs_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hshift_s := logDeriv_GammaR_add_two hnot_s1
    have hcomb : -logDeriv χ.LFunction s =
        Complex.log (p : ℂ) + logDeriv Complex.Gammaℝ (s + 1 + 2) + logDeriv Complex.Gammaℝ (1 - s + 1) -
          1 / (s + 1) + logDeriv χ⁻¹.LFunction (1 - s) := by
      linear_combination hrel_s + hrel_1s - hshift_s - hfe
    rw [hcomb]
    have hG1 := norm_logDeriv_GammaR_strip_le (z := s + 1 + 2)
      (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
    simp [hs_im] at hG1
    have hG2 := norm_logDeriv_GammaR_strip_le (z := 1 - s + 1)
      (by simp [hs_re]; norm_num) (by simp [hs_re]; norm_num)
    simp [hs_im] at hG2
    have hinv_s1 : ‖(1 : ℂ) / (s + 1)‖ ≤ 2 := by
      rw [norm_div, norm_one]
      have hns : (1 / 2 : ℝ) ≤ ‖s + 1‖ := by
        have := Complex.abs_re_le_norm (s + 1); simp [hs_re] at this; norm_num at this; exact this
      rw [div_le_iff₀ (by linarith)]; linarith
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
    linarith

/-! ### 4. Residue at `s = 0` (even and odd cases unified) -/

/-- Summability of `1 / ‖r.val * (r.val + 1)‖` for `symmCompletedL χ`. -/
lemma summable_inv_rho_symmCompletedL {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    Summable (fun r : Root (symmCompletedL χ) => 1 / ‖r.val * (r.val + 1)‖) := by
  have hsum := hasSum_symmCompletedL_of_gt_one hχ (σ := 7 / 5) (by norm_num)
  have hsum' : Summable (fun r : Root (symmCompletedL χ) => (9 / 10 : ℝ) / ((9 / 10 : ℝ) ^ 2 + r.val.im ^ 2)) := by
    convert hsum.summable using 1; ext r; norm_num
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun r => inv_norm_rho_le_seven_fifths (symmCompletedL_zero_re hχ r.zero))
    (hsum'.mul_left (6 / 5 : ℝ))

/-- Bound on `‖logDeriv (symmCompletedL χ) 0 - logDeriv (symmCompletedL χ) 2‖`. -/
lemma norm_logDeriv_symmCompletedL_zero_sub_two_le {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    ‖logDeriv (symmCompletedL χ) 0 - logDeriv (symmCompletedL χ) 2‖ ≤
      2 * ((3 / 5 : ℝ) * Real.log p + 159 / 100) := by
  have h0_ne : symmCompletedL χ 0 ≠ 0 := by
    intro h; have := symmCompletedL_zero_re hχ h; norm_num at this
  have h2_ne : symmCompletedL χ 2 ≠ 0 := symmCompletedL_ne_zero_of_one_lt_re hχ (by norm_num)
  have h1 := norm_logDeriv_zero_sub_two_le (entire_symmCompletedL hχ) (smallGrowth_symmCompletedL hχ)
    (fun ρ hρ => symmCompletedL_zero_re hχ hρ) (summable_inv_rho_symmCompletedL hχ) h0_ne h2_ne
  exact h1.trans (mul_le_mul_of_nonneg_left (tsum_inv_rho_symmCompletedL_le hχ) (by norm_num))

/-- Residue at `s = 0` for odd `χ` has norm `≤ Real.log p + 2 * ((3/5) * Real.log p + 159/100)`. -/
lemma norm_res_zero_odd_le {p : ℕ} [Fact p.Prime] (hp : 2791 < p)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (ho : χ.Odd) :
    ‖-logDeriv χ.LFunction 0‖ ≤
      Real.log p + 2 * ((3 / 5 : ℝ) * Real.log p + 159 / 100) := by
  have h0_ne : symmCompletedL χ 0 ≠ 0 := by
    intro h; have := symmCompletedL_zero_re hχ h; norm_num at this
  have hrel0 := neg_logDeriv_LFunction_eq_odd hχ ho (z := 0) (by norm_num) h0_ne
  rw [zero_add] at hrel0
  have hld2 := logDeriv_symmCompletedL_eq hχ (σ := 2) (by norm_num)
  have hgam_eq : χ.gammaFactor = fun w => Complex.Gammaℝ (w + 1) := funext ho.gammaFactor_def
  rw [hgam_eq, Complex.ofReal_ofNat] at hld2
  have hgam_shift : logDeriv (fun w : ℂ => Complex.Gammaℝ (w + 1)) (2 : ℂ) = logDeriv Complex.Gammaℝ 3 := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]; norm_num
  rw [hgam_shift] at hld2
  have hshift1 : logDeriv Complex.Gammaℝ (1 + 2 : ℂ) = logDeriv Complex.Gammaℝ 1 + 1 / 1 :=
    logDeriv_GammaR_add_two (s := (1 : ℂ)) (fun m hm => by
      have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m])
  have h3 : (1 + 2 : ℂ) = 3 := by norm_num
  rw [h3, div_one] at hshift1
  have hdiff : -logDeriv χ.LFunction 0 =
      (-1 + LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (2 : ℂ)) -
        (logDeriv (symmCompletedL χ) 0 - logDeriv (symmCompletedL χ) 2) := by
    linear_combination hrel0 - hld2 - hshift1
  rw [hdiff]
  have hL2 : ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (2 : ℂ)‖ ≤ 65 / 100 := by
    have h1 := norm_LSeries_twist_vonMangoldt_le χ (s := (2 : ℂ)) (by norm_num)
    simpa using h1.trans LSeries_vonMangoldt_two_le
  have hlogp_gt : (7 : ℝ) ≤ Real.log p := by
    have hexp : Real.exp 7 ≤ (p : ℝ) := by
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp 1) ^ 7 ≤ (272 / 100 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 7
      have hnum : (272 / 100 : ℝ) ^ 7 ≤ (2791 : ℝ) := by norm_num
      have hp_r : (2791 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      linarith
    have := Real.log_le_log (Real.exp_pos 7) hexp
    rwa [Real.log_exp] at this
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_neg, norm_one]
  linarith [norm_logDeriv_symmCompletedL_zero_sub_two_le hχ]

/-- Residue at `s = 0` for even `χ` (after adding `(s ^ 2)⁻¹`):
`res₀ = 1 - Complex.log p / 2 + logDeriv Gammaℝ 2 - logDeriv (symmCompletedL χ) 0`,
with norm `≤ Real.log p + 2 * ((3/5) * Real.log p + 159/100)`. -/
lemma norm_res_zero_even_le {p : ℕ} [Fact p.Prime] (hp : 2791 < p)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (he : χ.Even) :
    ‖(1 : ℂ) - Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ 2 -
      logDeriv (symmCompletedL χ) 0‖ ≤
      Real.log p + 2 * ((3 / 5 : ℝ) * Real.log p + 159 / 100) := by
  have hld2 := logDeriv_symmCompletedL_eq hχ (σ := 2) (by norm_num)
  have hgam_eq : χ.gammaFactor = Complex.Gammaℝ := funext he.gammaFactor_def
  rw [hgam_eq, Complex.ofReal_ofNat] at hld2
  have hdiff : (1 : ℂ) - Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ 2 -
      logDeriv (symmCompletedL χ) 0 =
      ((1 - Complex.log (p : ℂ)) + LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (2 : ℂ)) -
        (logDeriv (symmCompletedL χ) 0 - logDeriv (symmCompletedL χ) 2) := by
    linear_combination -hld2
  rw [hdiff]
  have hL2 : ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (2 : ℂ)‖ ≤ 65 / 100 := by
    have h1 := norm_LSeries_twist_vonMangoldt_le χ (s := (2 : ℂ)) (by norm_num)
    simpa using h1.trans LSeries_vonMangoldt_two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlogp_gt : (1 : ℝ) ≤ Real.log p := by
    have hexp : Real.exp 1 ≤ (p : ℝ) := by
      have hp_r : (2791 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at this
  have h1mlog : ‖(1 : ℂ) - Complex.log (p : ℂ)‖ = Real.log p - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [h1mlog]
  linarith [norm_logDeriv_symmCompletedL_zero_sub_two_le hχ]

/-! ### 5. Main Theorem: Non-Principal Riesz-Cesàro Bound for `p > 2791` -/

set_option maxHeartbeats 1200000 in
/-- Non-principal half of `BachLemma1 p p` for all primes `p > 2791`. -/
theorem nonprincipal_riesz_bound {p : ℕ} [Fact p.Prime] (hp : 2791 < p)
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ‖cesaroCharSum χ p‖ ≤ bachC p p * Real.sqrt p * Real.log p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ge1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hsqp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqp_gt : (5282 / 100 : ℝ) < Real.sqrt p := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (2792 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2792 ≤ p by omega)
    linarith
  have hlogp_gt : (793 / 100 : ℝ) < Real.log p := by
    -- e^(7.93) = (e^(1/100))^793, simpler: log 2792 > 7.93 since e^7.93 = e^8 / e^0.07 < 2792
    -- Use 2792 > 2.7182818285^7.93? Even simpler: e^1 < 2.7182818286 (exp_one_lt_d9),
    -- so e^(793/100) = (e^1)^(793/100) ≤ ... Use integer power: e^793 < 2792^100? Wait:
    -- e^8 = (e^1)^8 < 2.718282^8 = 2980.96, and e^0.07 > 1 + 0.07 = 1.07, so e^7.93 = e^8 / e^0.07 < 2980.96 / 1.07 = 2785.94 < 2792!!
    have h8 : Real.exp 8 ≤ 2981 := by
      have h8eq : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 ≤ 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp 1) ^ 8 ≤ (2718281829 / 1000000000 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1 8
      have hnum : (2718281829 / 1000000000 : ℝ) ^ 8 ≤ 2981 := by norm_num
      linarith
    have h07 : (107 / 100 : ℝ) ≤ Real.exp (7 / 100) := by
      linarith [Real.add_one_le_exp (7 / 100 : ℝ)]
    have hexp : Real.exp (793 / 100) < (p : ℝ) := by
      have hmul : Real.exp (793 / 100) * Real.exp (7 / 100) = Real.exp 8 := by
        rw [← Real.exp_add]; norm_num
      have hp_r : (2792 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2792 ≤ p by omega)
      nlinarith [Real.exp_pos (793 / 100)]
    have := Real.log_lt_log (Real.exp_pos (793 / 100)) hexp
    rwa [Real.log_exp] at this
  have hlogp_pos : 0 < Real.log p := by linarith
  -- Define integrand F(s) = p^s * (-logDeriv χ.LFunction s) / (s * (s + 1))
  set F : ℂ → ℂ := fun s => (p : ℂ) ^ s * (-logDeriv χ.LFunction s) / (s * (s + 1))
  -- 1. Perron identity on Re(s) = 2
  have hperron : cesaroCharSum χ p = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F (xy 2 t) := by
    rw [cesaroCharSum_eq_integral χ (σ := 2) (by norm_num) hp_ge1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [F, xy, Complex.ofReal_ofNat, mul_div_assoc]
  -- 2. Integrability on Re(s) = 2
  have hF2_int : Integrable (fun t : ℝ => F (xy 2 t)) := by
    have hcont : Continuous (fun t : ℝ => F (xy 2 t)) := by
      refine Continuous.div (Continuous.mul ?_ ?_) ?_ (fun t => ?_)
      · exact Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          (Or.inl hp_ne)
      · rw [continuous_iff_continuousAt]
        intro t
        have hre : 1 < (xy 2 t).re := by simp [xy]
        have hdiff : DifferentiableOn ℂ χ.LFunction {z : ℂ | 1 < z.re} :=
          fun z _ => (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)).differentiableWithinAt
        have hana : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 1 < z.re} :=
          hdiff.analyticOnNhd (isOpen_lt continuous_const continuous_re)
        have hne : χ.LFunction (xy 2 t) ≠ 0 :=
          χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hre.le
        have hld : ContinuousAt (fun z => -logDeriv χ.LFunction z) (xy 2 t) := by
          have hEq : (fun z => -logDeriv χ.LFunction z) = fun z => -(deriv χ.LFunction z / χ.LFunction z) :=
            funext fun z => by rw [logDeriv_apply]
          rw [hEq]
          exact ((hana _ hre).deriv.continuousAt.div (hana _ hre).continuousAt hne).neg
        exact hld.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
      · refine mul_ne_zero ?_ ?_
        · intro h; have := congrArg Complex.re h; simp [xy] at this
        · intro h; have := congrArg Complex.re h; simp [xy] at this; norm_num at this
    have hdom : Integrable (fun t : ℝ => ((p : ℝ) ^ 2 * (65 / 100 : ℝ)) / (1 + t ^ 2)) :=
      (integrable_inv_one_add_sq.const_mul _).congr (Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hpow : ‖(p : ℂ) ^ xy 2 t‖ = (p : ℝ) ^ 2 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, xy_re,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hL : ‖-logDeriv χ.LFunction (xy 2 t)‖ ≤ 65 / 100 := by
      have hre : 1 < (xy 2 t).re := by simp [xy]
      have hEq : χ.LFunction =ᶠ[𝓝 (xy 2 t)] LSeries ↗χ := by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hre] with w hw
        exact DirichletCharacter.LFunction_eq_LSeries χ hw
      have hlt := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
      have hld : -logDeriv χ.LFunction (xy 2 t) = LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (xy 2 t) := by
        rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, ← neg_div, ← hlt]
      rw [hld]
      have h1 := norm_LSeries_twist_vonMangoldt_le χ hre
      simp only [xy_re] at h1
      simpa using h1.trans LSeries_vonMangoldt_two_le
    have hden : 1 + t ^ 2 ≤ ‖xy 2 t * (xy 2 t + 1)‖ := by
      rw [norm_mul]
      have h1 : 1 + t ^ 2 ≤ ‖xy 2 t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, xy_re, xy_im]; nlinarith
      have h2 : 1 + t ^ 2 ≤ ‖xy 2 t + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [xy]; nlinarith
      have hsq : (1 + t ^ 2) ^ 2 ≤ (‖xy 2 t‖ * ‖xy 2 t + 1‖) ^ 2 := by
        rw [sq, mul_pow]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hprod_nn : 0 ≤ ‖xy 2 t‖ * ‖xy 2 t + 1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith [hsq, sq_nonneg t]
    simp only [F, norm_div, norm_mul, hpow]
    rw [norm_mul] at hden
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL (sq_nonneg _)) (by positivity) hden
  -- 3. Good heights dn ∈ [n, n+1], cn ∈ [-(n+1), -n] avoiding zeros of symmCompletedL χ
  have hexists_d : ∀ n : ℕ, 2 ≤ n →
      ∃ T : ℝ, (n : ℝ) ≤ T ∧ T ≤ (n : ℝ) + 1 ∧
        ∀ r : Root (symmCompletedL χ),
          1 / (2 * ((13 / 12 : ℝ) * (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) + 3)) ≤
            |T - r.val.im| := by
    intro n _
    have hlog_nn : 0 ≤ Real.log (5 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact exists_good_height (entire_symmCompletedL hχ) (smallGrowth_symmCompletedL hχ)
      (fun ρ hρ => symmCompletedL_zero_re hχ hρ)
      (n : ℝ) (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) (by positivity) (by
        have h1 := hadamard_symmCompletedL_re_le hχ ((n : ℝ) + 1 / 2)
        have hT_abs : |(n : ℝ) + 1 / 2| ≤ (n : ℝ) + 1 := by
          rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])]; linarith
        have hlog : Real.log (5 + |(n : ℝ) + 1 / 2|) ≤ Real.log (5 + ((n : ℝ) + 1)) :=
          Real.log_le_log (by positivity) (by linarith)
        linarith)
  have hexists_c : ∀ n : ℕ, 2 ≤ n →
      ∃ T : ℝ, -((n : ℝ) + 1) ≤ T ∧ T ≤ -(n : ℝ) ∧
        ∀ r : Root (symmCompletedL χ),
          1 / (2 * ((13 / 12 : ℝ) * (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) + 3)) ≤
            |T - r.val.im| := by
    intro n _
    have hlog_nn : 0 ≤ Real.log (5 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa [show -((n : ℝ) + 1) + 1 = -(n : ℝ) by ring] using
      exists_good_height (entire_symmCompletedL hχ) (smallGrowth_symmCompletedL hχ)
        (fun ρ hρ => symmCompletedL_zero_re hχ hρ)
        (-((n : ℝ) + 1)) (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) (by positivity) (by
          have h1 := hadamard_symmCompletedL_re_le hχ (-((n : ℝ) + 1) + 1 / 2)
          have hT_abs : |-((n : ℝ) + 1) + 1 / 2| ≤ (n : ℝ) + 1 := by
            rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]; linarith
          have hlog : Real.log (5 + |-((n : ℝ) + 1) + 1 / 2|) ≤ Real.log (5 + ((n : ℝ) + 1)) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith)
  choose d_seq hd_lo hd_hi hd_dist using hexists_d
  choose c_seq hc_lo hc_hi hc_dist using hexists_c
  set dn : ℕ → ℝ := fun n => if h : 2 ≤ n then d_seq n h else 2
  set cn : ℕ → ℝ := fun n => if h : 2 ≤ n then c_seq n h else -2
  have hright_tend : Tendsto (fun n : ℕ => verticalEdge F 2 (cn n) (dn n)) atTop
      (𝓝 (cesaroCharSum χ p)) := by
    have hdn_tend : Tendsto dn atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop 2 |>.mono fun n hn => by
        simp only [dn, hn, ↓reduceDIte]; exact hd_lo n hn) tendsto_natCast_atTop_atTop
    have hcn_tend : Tendsto cn atTop atBot := by
      refine tendsto_atBot_mono' atTop (eventually_ge_atTop 2 |>.mono fun n hn => ?_)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simp only [cn, hn, ↓reduceDIte, Function.comp_apply]; exact hc_hi n hn
    have hint' := MeasureTheory.intervalIntegral_tendsto_integral hF2_int hcn_tend hdn_tend
    rw [hperron]
    have hmul := hint'.const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)
    refine hmul.congr (fun n => ?_)
    unfold verticalEdge
    rw [div_eq_mul_inv, mul_comm]; push_cast; ring
  -- 4. Horizontal edge bound O((log p + log n)^2 / n^2) → 0
  have hhoriz_bound : ∀ n : ℕ, 2 ≤ n →
      ‖horizontalEdge F (cn n) (-1 / 2) 2 - horizontalEdge F (dn n) (-1 / 2) 2‖ ≤
        (5 * (p : ℝ) ^ 2 / (2 * Real.pi)) *
          ((4 * Real.log p + 60 + 200 * Real.log (8 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) := by
    intro n hn
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hOneEdge : ∀ T : ℝ, (n : ℝ) ≤ |T| → |T| ≤ (n : ℝ) + 1 →
        (∀ r : Root (symmCompletedL χ),
          1 / (2 * ((13 / 12 : ℝ) * (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) + 3)) ≤
            |T - r.val.im|) →
        ‖horizontalEdge F T (-1 / 2) 2‖ ≤
          (5 / 2 : ℝ) * (p : ℝ) ^ 2 / (2 * Real.pi) *
            ((4 * Real.log p + 60 + 200 * Real.log (8 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) := by
      intro T hT_lo hT_hi hT_dist
      set Lg : ℝ := Real.log (8 + (n : ℝ))
      have hLg_nn : 0 ≤ Lg := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      set S : ℝ := Real.log p + 4 + 16 * Lg
      have hS_nn : 0 ≤ S := by positivity
      have hS_val : (logDeriv (symmCompletedL χ) (2 + (T : ℂ) * I) -
          logDeriv (symmCompletedL χ) (-1 + (T : ℂ) * I)).re ≤ S := by
        have h1 := hadamard_symmCompletedL_re_le hχ T
        have h2 : Real.log (5 + |T|) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
        linarith
      set eps : ℝ := 1 / (2 * ((13 / 12 : ℝ) * (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) + 3))
      have heps : 0 < eps := by
        have : 0 ≤ Real.log (5 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
        positivity
      have hinv_eps : 1 / eps ≤ 3 * Real.log p + 20 + 36 * Lg := by
        have h1 : 1 / eps = 2 * ((13 / 12 : ℝ) * (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) + 3) := by
          dsimp only [eps]; rw [one_div_one_div]
        have h2 : Real.log (5 + ((n : ℝ) + 1)) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
        linarith
      have hpt : ∀ σ ∈ uIcc (-1 / 2 : ℝ) 2,
          ‖F (xy σ T)‖ ≤ (p : ℝ) ^ 2 * ((4 * Real.log p + 60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2)) := by
        intro σ hσ
        rw [uIcc_of_le (by norm_num)] at hσ
        set s : ℂ := xy σ T
        have hs_re : s.re = σ := xy_re _ _
        have hs_im : s.im = T := xy_im _ _
        have hT_ne : T ≠ 0 := by
          intro h; rw [h, abs_zero] at hT_lo; linarith
        have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.im h; simp [hs_im] at this; exact hT_ne this
        have hxi_ne : symmCompletedL χ s ≠ 0 := by
          intro h0
          have hd := hT_dist ⟨s, ⟨0, ((entire_symmCompletedL hχ).pos_iff s).mpr h0⟩⟩
          simp [hs_im] at hd; linarith
        have hxi_sub := norm_logDeriv_sub_two_le_of_dist (entire_symmCompletedL hχ)
          (smallGrowth_symmCompletedL hχ) (fun ρ hρ => symmCompletedL_zero_re hχ hρ)
          heps hS_nn hS_val hT_dist (by linarith [hσ.1]) hσ.2
          (symmCompletedL_ne_zero_of_one_lt_re hχ (by simp))
        have hxi2 := norm_logDeriv_symmCompletedL_two_le hχ T
        have hlogT : Real.log (5 + |T|) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
        have hxi_s : ‖logDeriv (symmCompletedL χ) s‖ ≤
            (65 / 24 : ℝ) * S + (13 / 12 : ℝ) * S * (3 * Real.log p + 20 + 36 * Lg + 2 / 3) +
              (Real.log p / 2 + 2 + 8 * Lg) := by
          have htri := norm_le_norm_sub_add (logDeriv (symmCompletedL χ) s)
            (logDeriv (symmCompletedL χ) (2 + (T : ℂ) * I))
          have hs_eq : s = (σ : ℂ) + (T : ℂ) * I := rfl
          rw [← hs_eq] at hxi_sub
          have hmul_le : (13 / 12 : ℝ) * S * (1 / eps + 2 / 3) ≤
              (13 / 12 : ℝ) * S * (3 * Real.log p + 20 + 36 * Lg + 2 / 3) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hlogp_n : ‖Complex.log (p : ℂ) / 2‖ = Real.log p / 2 := by
          rw [norm_div, Complex.norm_ofNat, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
            Complex.norm_real, Real.norm_of_nonneg hlogp_pos.le]
        have hnum_L : ‖-logDeriv χ.LFunction s‖ ≤ (4 * Real.log p + 60 + 200 * Lg) ^ 2 := by
          have hlin : ‖-logDeriv χ.LFunction s‖ ≤
              Real.log p / 2 + 13 / 10 + 8 * Lg + 2 +
                ((65 / 24 : ℝ) * S + (13 / 12 : ℝ) * S * (3 * Real.log p + 20 + 36 * Lg + 2 / 3) +
                  (Real.log p / 2 + 2 + 8 * Lg)) := by
            rcases χ.even_or_odd with he | ho
            · have hrel := neg_logDeriv_LFunction_eq_even hχ he (by linarith [hσ.1]) hs0 hxi_ne
              rw [hrel]
              have hG := norm_logDeriv_GammaR_strip5_le (z := s + 2)
                (by simp [hs_re]; linarith [hσ.1]) (by simp [hs_re]; linarith [hσ.2])
              have hlog7 : Real.log (7 + |T|) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
              simp [hs_im] at hG
              have hinv : ‖(1 : ℂ) / s‖ ≤ 2 := by
                rw [norm_div, norm_one]
                have hns : (2 : ℝ) ≤ ‖s‖ := hT_lo.trans' hn_ge2 |>.trans (by simpa [hs_im] using Complex.abs_im_le_norm s)
                rw [div_le_iff₀ (by linarith)]; linarith
              refine ((norm_sub_le _ _).trans (add_le_add
                ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
              linarith
            · have hrel := neg_logDeriv_LFunction_eq_odd hχ ho (by linarith [hσ.1]) hxi_ne
              have hnot : ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ) := by
                intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re, hs_re] at this
                linarith [hσ.1, Nat.cast_nonneg (α := ℝ) m]
              have hshift := logDeriv_GammaR_add_two hnot
              have hrel' : -logDeriv χ.LFunction s =
                  Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (s + 1 + 2) - 1 / (s + 1) -
                    logDeriv (symmCompletedL χ) s := by linear_combination hrel - hshift
              rw [hrel']
              have hG := norm_logDeriv_GammaR_strip5_le (z := s + 1 + 2)
                (by simp [hs_re]; linarith [hσ.1]) (by simp [hs_re]; linarith [hσ.2])
              have hlog7 : Real.log (7 + |T|) ≤ Lg := Real.log_le_log (by positivity) (by linarith)
              simp [hs_im] at hG
              have hinv : ‖(1 : ℂ) / (s + 1)‖ ≤ 2 := by
                rw [norm_div, norm_one]
                have hns : (2 : ℝ) ≤ ‖s + 1‖ := hT_lo.trans' hn_ge2 |>.trans (by simpa [hs_im] using Complex.abs_im_le_norm (s + 1))
                rw [div_le_iff₀ (by linarith)]; linarith
              refine ((norm_sub_le _ _).trans (add_le_add
                ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
              linarith
          dsimp only [S] at hlin
          nlinarith [hlogp_pos, hLg_nn]
        have hpow : ‖(p : ℂ) ^ s‖ ≤ (p : ℝ) ^ 2 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, hs_re]
          have hp1' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge1
          calc (p : ℝ) ^ σ ≤ (p : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1' hσ.2
            _ = (p : ℝ) ^ 2 := Real.rpow_two (p : ℝ)
        have hden : (n : ℝ) ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
          have h1 : (n : ℝ) ≤ ‖s‖ := hT_lo.trans (by simpa [hs_im] using Complex.abs_im_le_norm s)
          have h2 : (n : ℝ) ≤ ‖s + 1‖ := hT_lo.trans (by simpa [hs_im] using Complex.abs_im_le_norm (s + 1))
          rw [sq]; exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        have h60_nn : 0 ≤ 4 * Real.log p + 60 + 200 * Lg := by linarith
        simp only [F, norm_div, norm_mul]
        calc
          ‖(p : ℂ) ^ s‖ * ‖-logDeriv χ.LFunction s‖ / (‖s‖ * ‖s + 1‖)
            ≤ ((p : ℝ) ^ 2 * (4 * Real.log p + 60 + 200 * Lg) ^ 2) / ((n : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) (mul_le_mul hpow hnum_L (norm_nonneg _) (by positivity))
                (by positivity) hden
          _ = (p : ℝ) ^ 2 * ((4 * Real.log p + 60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2)) := by ring
      unfold horizontalEdge
      have hden : ‖(2 : ℂ) * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      rw [norm_div, hden,
        show (5 / 2 : ℝ) * (p : ℝ) ^ 2 / (2 * Real.pi) *
            ((4 * Real.log p + 60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2)) =
          ((5 / 2 : ℝ) * (p : ℝ) ^ 2 * ((4 * Real.log p + 60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2))) /
            (2 * Real.pi) by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hlen : |(2 : ℝ) - (-1 / 2 : ℝ)| = 5 / 2 := by norm_num
      have hbi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := 2)
        (C := (p : ℝ) ^ 2 * ((4 * Real.log p + 60 + 200 * Lg) ^ 2 / ((n : ℝ) ^ 2)))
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
      _ ≤ (5 / 2 : ℝ) * (p : ℝ) ^ 2 / (2 * Real.pi) *
            ((4 * Real.log p + 60 + 200 * Real.log (8 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) +
          (5 / 2 : ℝ) * (p : ℝ) ^ 2 / (2 * Real.pi) *
            ((4 * Real.log p + 60 + 200 * Real.log (8 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) :=
        add_le_add hc_ok hd_ok
      _ = _ := by ring
  -- 5. Residue theorem on closedRect (-1/2) 2 (cn n) (dn n) for every n ≥ 2
  have hrect_bound : ∀ n : ℕ, 2 ≤ n →
      ‖verticalEdge F 2 (cn n) (dn n)‖ ≤
        (Real.sqrt p + 2) * ((3 / 5 : ℝ) * Real.log p + 159 / 100) +
          Real.log p + (Real.log p + 5092 / 100) / Real.sqrt p +
          (5 * (p : ℝ) ^ 2 / (2 * Real.pi)) *
            ((4 * Real.log p + 60 + 200 * Real.log (8 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)) := by
    intro n hn
    set c := cn n
    set d := dn n
    have hc_le : c ≤ -2 := by
      simp only [c, cn, hn, ↓reduceDIte]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hc_hi n hn]
    have hd_ge : 2 ≤ d := by
      simp only [d, dn, hn, ↓reduceDIte]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hd_lo n hn]
    have hcd : c ≤ d := by linarith
    have hc_dist' : ∀ r : Root (symmCompletedL χ), c ≠ r.val.im := by
      intro r heq
      have h := hc_dist n hn r
      have hlog_nn : 0 ≤ Real.log (5 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpos : (0 : ℝ) < 1 / (2 * ((13 / 12 : ℝ) * (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) + 3)) := by
        positivity
      simp only [c, cn, hn, ↓reduceDIte] at heq
      rw [heq, sub_self, abs_zero] at h; linarith
    have hd_dist' : ∀ r : Root (symmCompletedL χ), d ≠ r.val.im := by
      intro r heq
      have h := hd_dist n hn r
      have hlog_nn : 0 ≤ Real.log (5 + ((n : ℝ) + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hpos : (0 : ℝ) < 1 / (2 * ((13 / 12 : ℝ) * (Real.log p + 4 + 16 * Real.log (5 + ((n : ℝ) + 1))) + 3)) := by
        positivity
      simp only [d, dn, hn, ↓reduceDIte] at heq
      rw [heq, sub_self, abs_zero] at h; linarith
    have hfin_roots : {r : Root (symmCompletedL χ) | r.val.im ∈ Set.Icc c d}.Finite := by
      have hsum := hasSum_symmCompletedL_of_gt_one hχ (σ := 2) (by norm_num)
      set M := max |c| |d|
      have hlb : ∀ r : Root (symmCompletedL χ), r.val.im ∈ Set.Icc c d →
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
    set Rset : Finset (Root (symmCompletedL χ)) := hfin_roots.toFinset
    set Zvals : Finset ℂ := Rset.image (fun r => r.val)
    set poles : Finset ℂ := insert (0 : ℂ) Zvals
    have h0_notin : (0 : ℂ) ∉ Zvals := by
      intro h; obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
      have := symmCompletedL_zero_re hχ r.zero; rw [hr] at this; norm_num at this
    have hpoles_in : ∀ z ∈ poles, z ∈ innerRect (-1 / 2) 2 c d := by
      intro z hz
      simp only [poles, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
        have hmem : r.val.im ∈ Set.Icc c d := hfin_roots.mem_toFinset.mp hr
        have hre := symmCompletedL_zero_re hχ r.zero
        exact ⟨⟨by linarith, by linarith⟩,
          ⟨lt_of_le_of_ne hmem.1 (hc_dist' r), lt_of_le_of_ne hmem.2 (hd_dist' r).symm⟩⟩
    -- Define G(z) = F(z) + (if χ.Even then (z^2)⁻¹ else 0), which has ONLY simple poles!
    set G : ℂ → ℂ := fun z => F z + if χ.Even then (z ^ 2)⁻¹ else 0
    have hbi_eq : boundaryIntegral G (-1 / 2) 2 c d = boundaryIntegral F (-1 / 2) 2 c d := by
      by_cases he : χ.Even
      · have hG_eq : G = fun z => F z + (z ^ 2)⁻¹ := by ext z; simp [G, he]
        rw [hG_eq]
        -- boundaryIntegral is linear in f!
        have hinv0 : boundaryIntegral (fun z : ℂ => (z ^ 2)⁻¹) (-1 / 2) 2 c d = 0 :=
          boundaryIntegral_inv_sq_eq_zero (by norm_num) (by norm_num) (by linarith) (by linarith)
        -- Use intervalIntegral.integral_add on each of the 4 edges!
        have hcont_inv_h : ∀ T : ℝ, T ≠ 0 → Continuous (fun σ : ℝ => ((xy σ T) ^ 2)⁻¹) := fun T hT => by
          have hxy : Continuous (fun σ : ℝ => xy σ T) := Complex.continuous_ofReal.add continuous_const
          refine (hxy.pow 2).inv₀ (fun σ => ?_)
          exact pow_ne_zero 2 (fun h => hT (by have := congrArg Complex.im h; simp [xy] at this; exact this))
        have hcont_inv_v : ∀ σ : ℝ, σ ≠ 0 → Continuous (fun t : ℝ => ((xy σ t) ^ 2)⁻¹) := fun σ hσ => by
          refine ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2).inv₀ (fun t => ?_)
          exact pow_ne_zero 2 (fun h => hσ (by have := congrArg Complex.re h; simp [xy] at this; exact this))
        have hF_cont_edge : ∀ z ∈ closedRect (-1 / 2) 2 c d \ (poles : Set ℂ), ContinuousAt F z := by
          intro z ⟨hz_rect, hz_not⟩
          have hz_re : -1 / 2 ≤ z.re ∧ z.re ≤ 2 := by
            have := hz_rect.1; rwa [uIcc_of_le (by norm_num)] at this
          have hz_im : c ≤ z.im ∧ z.im ≤ d := by
            have := hz_rect.2; rwa [uIcc_of_le hcd] at this
          have hz0 : z ≠ 0 := fun h => hz_not (by rw [h]; exact Finset.mem_insert_self _ _)
          have hzm1 : z + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
          have hxi_ne : symmCompletedL χ z ≠ 0 := by
            intro h0
            have hr : (⟨z, ⟨0, ((entire_symmCompletedL hχ).pos_iff z).mpr h0⟩⟩ : Root (symmCompletedL χ)) ∈ Rset :=
              hfin_roots.mem_toFinset.mpr hz_im
            exact hz_not (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))
          have hL_ne : χ.LFunction z ≠ 0 := by
            intro h0; apply hxi_ne; unfold symmCompletedL
            have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hp1)
            rw [he.gammaFactor_def, h0] at hrel
            have hGne : Complex.Gammaℝ z ≠ 0 := GammaR_ne_zero_of_not_nonpos_int (fun m hm => by
              cases m with
              | zero => simp at hm; exact hz0 hm
              | succ k => have := congrArg Complex.re hm; simp [Complex.div_ofNat_re, Complex.neg_re, Nat.cast_succ] at this; linarith [Nat.cast_nonneg (α := ℝ) k])
            rw [(div_eq_zero_iff.mp hrel.symm).resolve_right hGne, mul_zero]
          have hL_ana : AnalyticAt ℂ χ.LFunction z := by
            have hd : DifferentiableOn ℂ χ.LFunction Set.univ :=
              fun w _ => (DirichletCharacter.differentiableAt_LFunction χ w (Or.inr hχ)).differentiableWithinAt
            exact (hd.analyticOnNhd isOpen_univ) z trivial
          refine ContinuousAt.div (ContinuousAt.mul ?_ ?_)
            (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (mul_ne_zero hz0 hzm1)
          · exact (differentiableAt_id.const_cpow (Or.inl hp_ne)).continuousAt
          · rw [show (fun w => -logDeriv χ.LFunction w) = fun w => -(deriv χ.LFunction w / χ.LFunction w) from
              funext fun w => by rw [logDeriv_apply]]
            exact (hL_ana.deriv.continuousAt.div hL_ana.continuousAt hL_ne).neg
        have hF_h : ∀ T ∈ ({c, d} : Set ℝ), IntervalIntegrable (fun σ => F (xy σ T)) volume (-1 / 2) 2 := by
          intro T hT
          have hcont : ContinuousOn (fun σ : ℝ => F (xy σ T)) (uIcc (-1 / 2) 2) := by
            intro σ hσ
            have hmem : xy σ T ∈ closedRect (-1 / 2) 2 c d \ (poles : Set ℂ) := by
              refine ⟨⟨by simpa [xy] using hσ, ?_⟩, ?_⟩
              · rw [uIcc_of_le hcd]; rcases hT with rfl | rfl <;> simp [xy, hcd]
              · intro hp_mem
                have hin := hpoles_in (xy σ T) hp_mem
                rcases hT with rfl | rfl
                · have := hin.2.1; simp [xy] at this
                · have := hin.2.2; simp [xy] at this
            have hxy : Continuous (fun u : ℝ => xy u T) := Complex.continuous_ofReal.add continuous_const
            exact (ContinuousAt.comp (g := F) (f := fun u : ℝ => xy u T) (hF_cont_edge (xy σ T) hmem) hxy.continuousAt).continuousWithinAt
          exact hcont.intervalIntegrable
        have hF_v : ∀ σ ∈ ({(-1 / 2 : ℝ), 2} : Set ℝ), IntervalIntegrable (fun t => F (xy σ t)) volume c d := by
          intro σ hσ
          have hcont : ContinuousOn (fun t : ℝ => F (xy σ t)) (uIcc c d) := by
            intro t ht
            have hmem : xy σ t ∈ closedRect (-1 / 2) 2 c d \ (poles : Set ℂ) := by
              refine ⟨⟨?_, by simpa [xy] using ht⟩, ?_⟩
              · rw [uIcc_of_le (by norm_num)]; rcases hσ with rfl | rfl <;> simp [xy] <;> norm_num
              · intro hp_mem
                have hin := hpoles_in (xy σ t) hp_mem
                rcases hσ with rfl | rfl
                · have := hin.1.1; simp [xy] at this
                · have := hin.1.2; simp [xy] at this
            have hxy : Continuous (fun u : ℝ => xy σ u) := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
            exact (ContinuousAt.comp (g := F) (f := fun u : ℝ => xy σ u) (hF_cont_edge (xy σ t) hmem) hxy.continuousAt).continuousWithinAt
          exact hcont.intervalIntegrable
        have hadd_h : ∀ T : ℝ, T ≠ 0 → IntervalIntegrable (fun σ => F (xy σ T)) volume (-1 / 2) 2 →
            horizontalEdge (fun z => F z + (z ^ 2)⁻¹) T (-1 / 2) 2 =
              horizontalEdge F T (-1 / 2) 2 + horizontalEdge (fun z => (z ^ 2)⁻¹) T (-1 / 2) 2 := by
          intro T hT hFi
          unfold horizontalEdge
          rw [intervalIntegral.integral_add hFi ((hcont_inv_h T hT).intervalIntegrable (μ := volume) _ _), add_div]
        have hadd_v : ∀ σ : ℝ, σ ≠ 0 → IntervalIntegrable (fun t => F (xy σ t)) volume c d →
            verticalEdge (fun z => F z + (z ^ 2)⁻¹) σ c d =
              verticalEdge F σ c d + verticalEdge (fun z => (z ^ 2)⁻¹) σ c d := by
          intro σ hσ hFi
          unfold verticalEdge
          rw [intervalIntegral.integral_add hFi ((hcont_inv_v σ hσ).intervalIntegrable (μ := volume) _ _), add_div]
        unfold boundaryIntegral at hinv0 ⊢
        rw [hadd_h c (by linarith) (hF_h c (Or.inl rfl)),
            hadd_h d (by linarith) (hF_h d (Or.inr rfl)),
            hadd_v (-1 / 2) (by norm_num) (hF_v (-1 / 2) (Or.inl rfl)),
            hadd_v 2 (by norm_num) (hF_v 2 (Or.inr rfl))]
        linear_combination hinv0
      · have hG_eq : G = F := by ext z; simp [G, he]
        rw [hG_eq]
    -- G is differentiable on closedRect (-1/2) 2 c d  poles
    have hG_diff : DifferentiableOn ℂ G (closedRect (-1 / 2) 2 c d \ poles) := by
      intro z ⟨hz_rect, hz_not⟩
      have hz_re : -1 / 2 ≤ z.re ∧ z.re ≤ 2 := by
        have := hz_rect.1; rwa [uIcc_of_le (by norm_num)] at this
      have hz_im : c ≤ z.im ∧ z.im ≤ d := by
        have := hz_rect.2; rwa [uIcc_of_le hcd] at this
      have hz0 : z ≠ 0 := fun h => hz_not (by rw [h]; exact Finset.mem_insert_self _ _)
      have hzm1 : z + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hxi_ne : symmCompletedL χ z ≠ 0 := by
        intro h0
        have hr : (⟨z, ⟨0, ((entire_symmCompletedL hχ).pos_iff z).mpr h0⟩⟩ : Root (symmCompletedL χ)) ∈ Rset :=
          hfin_roots.mem_toFinset.mpr hz_im
        exact hz_not (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr))
      have hL_ne : χ.LFunction z ≠ 0 := by
        intro h0; apply hxi_ne; unfold symmCompletedL
        have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hp1)
        rw [h0] at hrel
        have hGne : χ.gammaFactor z ≠ 0 := by
          rcases χ.even_or_odd with he | ho
          · rw [he.gammaFactor_def]
            exact GammaR_ne_zero_of_not_nonpos_int (fun m hm => by
              cases m with
              | zero => simp at hm; exact hz0 hm
              | succ k => have := congrArg Complex.re hm; simp [Complex.div_ofNat_re, Complex.neg_re, Nat.cast_succ] at this; linarith [Nat.cast_nonneg (α := ℝ) k])
          · rw [ho.gammaFactor_def]
            exact GammaR_ne_zero_of_not_nonpos_int (fun m hm => by
              have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m])
        rw [(div_eq_zero_iff.mp hrel.symm).resolve_right hGne, mul_zero]
      have hL_ana : AnalyticAt ℂ χ.LFunction z := by
        have hd : DifferentiableOn ℂ χ.LFunction Set.univ :=
          fun w _ => (DirichletCharacter.differentiableAt_LFunction χ w (Or.inr hχ)).differentiableWithinAt
        exact (hd.analyticOnNhd isOpen_univ) z trivial
      have hF_d : DifferentiableAt ℂ F z := by
        refine DifferentiableAt.div (DifferentiableAt.mul ?_ ?_)
          (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hz0 hzm1)
        · exact differentiableAt_id.const_cpow (Or.inl hp_ne)
        · rw [show (fun w => -logDeriv χ.LFunction w) = fun w => -(deriv χ.LFunction w / χ.LFunction w) from
            funext fun w => by rw [logDeriv_apply]]
          exact (hL_ana.deriv.differentiableAt.div hL_ana.differentiableAt hL_ne).neg
      have hadd_d : DifferentiableAt ℂ (fun w : ℂ => if χ.Even then (w ^ 2)⁻¹ else 0) z := by
        by_cases he : χ.Even
        · simp only [he, ↓reduceIte]; exact (differentiableAt_id.pow 2).inv (pow_ne_zero 2 hz0)
        · simp only [he, ↓reduceIte]; exact differentiableAt_const 0
      exact (hF_d.add hadd_d).differentiableWithinAt
    -- Residues of G at every pole in poles!
    set res0 : ℂ :=
      if χ.Even then
        (1 : ℂ) - Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ 2 - logDeriv (symmCompletedL χ) 0
      else -logDeriv χ.LFunction 0
    set res : ℂ → ℂ := fun z =>
      if z = 0 then res0
      else -((analyticOrderNatAt (symmCompletedL χ) z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))
    have hres_lim : ∀ z ∈ poles, Tendsto (fun w => G w * (w - z)) (𝓝[≠] z) (𝓝 (res z)) := by
      intro z hz
      simp only [poles, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · -- Pole at z = 0
        simp only [res, ↓reduceIte, sub_zero]
        by_cases he : χ.Even
        · simp only [res0, he, ↓reduceIte]
          have h0_ne : symmCompletedL χ 0 ≠ 0 := by
            intro h; have := symmCompletedL_zero_re hχ h; norm_num at this
          have hEq : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
              G w * w =
                ((p : ℂ) ^ w / (w + 1)) *
                  (Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 2) - logDeriv (symmCompletedL χ) w) -
                (((p : ℂ) ^ w / (w + 1) - (1 : ℂ)) / w) := by
            have h1a : ∀ᶠ w in 𝓝 (0 : ℂ), (-1 : ℝ) < w.re :=
              (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
            have h1b : ∀ᶠ w in 𝓝 (0 : ℂ), symmCompletedL χ w ≠ 0 :=
              (differentiable_symmCompletedL hχ).continuous.continuousAt.eventually_ne h0_ne
            have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), (-1 : ℝ) < w.re ∧ symmCompletedL χ w ≠ 0 := h1a.and h1b
            filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w ⟨hw_re, hw_xi⟩ hw0
            have hw0' : w ≠ 0 := hw0
            have hwp1 : w + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
            have hrel := neg_logDeriv_LFunction_eq_even hχ he hw_re hw0' hw_xi
            simp only [G, F, he, ↓reduceIte, hrel]
            field_simp [hw0', hwp1]; ring
          -- Limit of first term at 0
          have hG2_cont : ContinuousAt (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 2)) (0 : ℂ) := by
            have hana : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) (0 : ℂ) := by
              have ho : IsOpen {w : ℂ | (-1 : ℝ) < w.re} := isOpen_lt continuous_const continuous_re
              have hd : DifferentiableOn ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) {w : ℂ | (-1 : ℝ) < w.re} := by
                intro w hw
                have hw' : (-1 : ℝ) < w.re := hw
                have hwn : ∀ m : ℕ, (w + 2) / 2 ≠ -(m : ℂ) := by
                  intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this
                  linarith [Nat.cast_nonneg (α := ℝ) m]
                exact ((differentiableAt_GammaR_of_not_nonpos_int hwn).comp w (differentiableAt_id.add_const 2)).differentiableWithinAt
              exact (hd.analyticOnNhd ho) 0 (by simp)
            have hne : Complex.Gammaℝ ((0 : ℂ) + 2) ≠ 0 := GammaR_ne_zero_of_not_nonpos_int (by
              intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this
              linarith [Nat.cast_nonneg (α := ℝ) m])
            have hEqG : (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 2)) =
                fun w => deriv (fun u => Complex.Gammaℝ (u + 2)) w / Complex.Gammaℝ (w + 2) := by
              funext w; rw [logDeriv_apply, deriv_comp_add_const]
            rw [hEqG]; exact hana.deriv.continuousAt.div hana.continuousAt hne
          have hxi0_cont : ContinuousAt (logDeriv (symmCompletedL χ)) (0 : ℂ) := by
            have hana := (entire_symmCompletedL hχ).ana (0 : ℂ) trivial
            rw [show logDeriv (symmCompletedL χ) = fun w => deriv (symmCompletedL χ) w / symmCompletedL χ w from
              funext fun w => logDeriv_apply _ _]
            exact hana.deriv.continuousAt.div hana.continuousAt h0_ne
          have hterm1 : Tendsto (fun w : ℂ => ((p : ℂ) ^ w / (w + 1)) *
              (Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 2) - logDeriv (symmCompletedL χ) w))
              (𝓝[≠] (0 : ℂ))
              (𝓝 (Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ 2 - logDeriv (symmCompletedL χ) 0)) := by
            have hc1 : ContinuousAt (fun w : ℂ => (p : ℂ) ^ w / (w + 1)) (0 : ℂ) :=
              ((differentiableAt_id.const_cpow (Or.inl hp_ne)).continuousAt).div
                (continuousAt_id.add continuousAt_const) (by norm_num)
            have hc2 : ContinuousAt (fun w : ℂ =>
                Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 2) - logDeriv (symmCompletedL χ) w) (0 : ℂ) :=
              (continuousAt_const.add hG2_cont).sub hxi0_cont
            have ht := (hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ)))).mul
              (hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ))))
            simpa [Complex.cpow_zero, zero_add, div_one, one_mul] using ht
          -- Limit of second term ((p^w / (w + 1) - 1) / w) → log p - 1 by HasDerivAt!
          have hterm2 : Tendsto (fun w : ℂ => ((p : ℂ) ^ w / (w + 1) - (1 : ℂ)) / w)
              (𝓝[≠] (0 : ℂ)) (𝓝 (Complex.log (p : ℂ) - 1)) := by
            have hd_pow : HasDerivAt (fun w : ℂ => (p : ℂ) ^ w) ((p : ℂ) ^ (0 : ℂ) * Complex.log (p : ℂ) * 1) (0 : ℂ) :=
              (hasDerivAt_id' (0 : ℂ)).const_cpow (Or.inl hp_ne)
            have hd_div : HasDerivAt (fun w : ℂ => (p : ℂ) ^ w / (w + 1))
                (Complex.log (p : ℂ) - 1) (0 : ℂ) := by
              have h := hd_pow.div ((hasDerivAt_id' (0 : ℂ)).add_const 1) (by norm_num)
              convert h using 1; simp [Complex.cpow_zero]
            have hslope := hd_div.tendsto_slope_zero
            have hEq_s : (fun w : ℂ => w⁻¹ • ((p : ℂ) ^ (0 + w) / (0 + w + 1) - (p : ℂ) ^ (0 : ℂ) / (0 + 1))) =
                fun w : ℂ => ((p : ℂ) ^ w / (w + 1) - (1 : ℂ)) / w := by
              funext w; simp [smul_eq_mul, div_eq_inv_mul]
            rwa [hEq_s] at hslope
          have hsub := hterm1.sub hterm2
          rw [show (Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ 2 - logDeriv (symmCompletedL χ) 0) -
              (Complex.log (p : ℂ) - 1) =
              (1 : ℂ) - Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ 2 - logDeriv (symmCompletedL χ) 0 by ring] at hsub
          exact hsub.congr' (hEq.mono fun _ h => h.symm)
        · -- Odd χ: simple pole at 0
          simp only [res0, he, ↓reduceIte]
          have ho : χ.Odd := χ.even_or_odd.resolve_left he
          have h0_ne : symmCompletedL χ 0 ≠ 0 := by
            intro h; have := symmCompletedL_zero_re hχ h; norm_num at this
          have hL0_ne : χ.LFunction 0 ≠ 0 := by
            intro h0; apply h0_ne; unfold symmCompletedL
            have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 0 (Or.inr hp1)
            rw [ho.gammaFactor_def, zero_add, h0] at hrel
            have hGne : Complex.Gammaℝ 1 ≠ 0 := GammaR_ne_zero_of_not_nonpos_int (by
              intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m])
            rw [(div_eq_zero_iff.mp hrel.symm).resolve_right hGne, mul_zero]
          have hEq : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
              G w * w = (p : ℂ) ^ w * (-logDeriv χ.LFunction w) / (w + 1) := by
            have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w + 1 ≠ 0 :=
              (isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds (by norm_num)
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with w hw hw1
            have hw0 : w ≠ 0 := hw
            simp only [G, F, he, ↓reduceIte, add_zero]
            rw [mul_comm w (w + 1), div_mul_eq_mul_div, mul_div_mul_right _ _ hw0]
          have hL_ana : AnalyticAt ℂ χ.LFunction (0 : ℂ) := by
            have hd : DifferentiableOn ℂ χ.LFunction Set.univ :=
              fun w _ => (DirichletCharacter.differentiableAt_LFunction χ w (Or.inr hχ)).differentiableWithinAt
            exact (hd.analyticOnNhd isOpen_univ) 0 trivial
          have hcont : ContinuousAt (fun w : ℂ => (p : ℂ) ^ w * (-logDeriv χ.LFunction w) / (w + 1)) (0 : ℂ) := by
            refine ContinuousAt.div (ContinuousAt.mul ?_ ?_) (continuousAt_id.add continuousAt_const) (by norm_num)
            · exact (differentiableAt_id.const_cpow (Or.inl hp_ne)).continuousAt
            · rw [show (fun w => -logDeriv χ.LFunction w) = fun w => -(deriv χ.LFunction w / χ.LFunction w) from
                funext fun w => by rw [logDeriv_apply]]
              exact (hL_ana.deriv.continuousAt.div hL_ana.continuousAt hL0_ne).neg
          have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℂ)}ᶜ)))
          simp only [Complex.cpow_zero, one_mul, zero_add, div_one] at ht
          exact ht.congr' (hEq.mono fun _ h => h.symm)
      · -- Pole at a nontrivial zero ρ ∈ Zvals of symmCompletedL χ
        obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hz
        set ρ := r0.val
        have hρ_re : ρ.re = 1 / 2 := symmCompletedL_zero_re hχ r0.zero
        have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hρ_re; norm_num at hρ_re
        have hρm1 : ρ + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hρ_re] at this; norm_num at this
        simp only [res, hρ0, ↓reduceIte]
        have hterm_extra : Tendsto (fun w : ℂ => (if χ.Even then (w ^ 2)⁻¹ else 0) * (w - ρ))
            (𝓝[≠] ρ) (𝓝 0) := by
          by_cases he : χ.Even
          · simp only [he, ↓reduceIte]
            have hc : ContinuousAt (fun w : ℂ => (w ^ 2)⁻¹ * (w - ρ)) ρ :=
              ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hρ0)).mul (continuousAt_id.sub continuousAt_const)
            simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ}ᶜ)))
          · simp only [he, ↓reduceIte, zero_mul]; exact tendsto_const_nhds
        -- Show F w * (w - ρ) → -m * p^ρ / (ρ * (ρ + 1))
        have hF_lim : Tendsto (fun w : ℂ => F w * (w - ρ)) (𝓝[≠] ρ)
            (𝓝 (-((analyticOrderNatAt (symmCompletedL χ) ρ : ℂ)) * (p : ℂ) ^ ρ / (ρ * (ρ + 1)))) := by
          have h1 : ∀ᶠ w in 𝓝 ρ, (0 : ℝ) < w.re :=
            (isOpen_lt continuous_const continuous_re).mem_nhds (by simp [hρ_re])
          have h2 : ∀ᶠ w in 𝓝[≠] ρ, symmCompletedL χ w ≠ 0 := by
            have hana := (entire_symmCompletedL hχ).ana ρ trivial
            exact (hana.eventually_eq_zero_or_eventually_ne_zero).resolve_left (fun h =>
              (entire_symmCompletedL hχ).finite_ord ρ (analyticOrderAt_eq_top.mpr h))
          have hbase_cont : ContinuousAt (fun w : ℂ => (p : ℂ) ^ w / (w * (w + 1))) ρ :=
            ((differentiableAt_id.const_cpow (Or.inl hp_ne)).continuousAt).div
              (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (mul_ne_zero hρ0 hρm1)
          have hsub0 : Tendsto (fun w : ℂ => w - ρ) (𝓝[≠] ρ) (𝓝 0) := by
            simpa using ((tendsto_id (x := 𝓝 ρ)).mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := ρ))
          have hterm2 := tendsto_logDeriv_mul_sub (entire_symmCompletedL hχ) ρ
          rcases χ.even_or_odd with he | ho
          · have hEq : ∀ᶠ w in 𝓝[≠] ρ,
                F w * (w - ρ) = ((p : ℂ) ^ w / (w * (w + 1))) *
                  ((Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 2) - 1 / w) * (w - ρ) -
                    logDeriv (symmCompletedL χ) w * (w - ρ)) := by
              filter_upwards [nhdsWithin_le_nhds h1, h2] with w hw_re hw_xi
              have hw0 : w ≠ 0 := by intro h; rw [h] at hw_re; norm_num at hw_re
              have hrel := neg_logDeriv_LFunction_eq_even hχ he (by linarith) hw0 hw_xi
              simp only [F, hrel]; ring
            have hG_cont : ContinuousAt (fun w : ℂ =>
                Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 2) - 1 / w) ρ := by
              have hana : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) ρ := by
                have ho_s : IsOpen {w : ℂ | (-1 : ℝ) < w.re} := isOpen_lt continuous_const continuous_re
                have hd : DifferentiableOn ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) {w : ℂ | (-1 : ℝ) < w.re} := by
                  intro w hw
                  have hw' : (-1 : ℝ) < w.re := hw
                  have hwn : ∀ m : ℕ, (w + 2) / 2 ≠ -(m : ℂ) := by
                    intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this
                    linarith [Nat.cast_nonneg (α := ℝ) m]
                  exact ((differentiableAt_GammaR_of_not_nonpos_int hwn).comp w (differentiableAt_id.add_const 2)).differentiableWithinAt
                exact (hd.analyticOnNhd ho_s) ρ (by simp; linarith)
              have hne : Complex.Gammaℝ (ρ + 2) ≠ 0 := GammaR_ne_zero_of_not_nonpos_int (by
                intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this
                linarith [hρ_re, Nat.cast_nonneg (α := ℝ) m])
              have hldG : ContinuousAt (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 2)) ρ := by
                rw [show (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 2)) =
                  fun w => deriv (fun u => Complex.Gammaℝ (u + 2)) w / Complex.Gammaℝ (w + 2) from
                  funext fun w => by rw [logDeriv_apply, deriv_comp_add_const]]
                exact hana.deriv.continuousAt.div hana.continuousAt hne
              exact (continuousAt_const.add hldG).sub (continuousAt_const.div continuousAt_id hρ0)
            have ht1 : Tendsto (fun w => (Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 2) - 1 / w) * (w - ρ))
                (𝓝[≠] ρ) (𝓝 0) := by
              simpa using (hG_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ}ᶜ)))).mul hsub0
            have hprod := (hbase_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ}ᶜ)))).mul (ht1.sub hterm2)
            rw [zero_sub, show ((p : ℂ) ^ ρ / (ρ * (ρ + 1))) * -((analyticOrderNatAt (symmCompletedL χ) ρ : ℂ)) =
              -((analyticOrderNatAt (symmCompletedL χ) ρ : ℂ)) * (p : ℂ) ^ ρ / (ρ * (ρ + 1)) by ring] at hprod
            exact hprod.congr' (hEq.mono fun _ h => h.symm)
          · have hEq : ∀ᶠ w in 𝓝[≠] ρ,
                F w * (w - ρ) = ((p : ℂ) ^ w / (w * (w + 1))) *
                  ((Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 1)) * (w - ρ) -
                    logDeriv (symmCompletedL χ) w * (w - ρ)) := by
              filter_upwards [nhdsWithin_le_nhds h1, h2] with w hw_re hw_xi
              have hrel := neg_logDeriv_LFunction_eq_odd hχ ho (by linarith) hw_xi
              simp only [F, hrel]; ring
            have hG_cont : ContinuousAt (fun w : ℂ =>
                Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 1)) ρ := by
              have hana : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 1)) ρ := by
                have ho_s : IsOpen {w : ℂ | (-1 : ℝ) < w.re} := isOpen_lt continuous_const continuous_re
                have hd : DifferentiableOn ℂ (fun w : ℂ => Complex.Gammaℝ (w + 1)) {w : ℂ | (-1 : ℝ) < w.re} := by
                  intro w hw
                  have hw' : (-1 : ℝ) < w.re := hw
                  have hwn : ∀ m : ℕ, (w + 1) / 2 ≠ -(m : ℂ) := by
                    intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this
                    linarith [Nat.cast_nonneg (α := ℝ) m]
                  exact ((differentiableAt_GammaR_of_not_nonpos_int hwn).comp w (differentiableAt_id.add_const 1)).differentiableWithinAt
                exact (hd.analyticOnNhd ho_s) ρ (by simp; linarith)
              have hne : Complex.Gammaℝ (ρ + 1) ≠ 0 := GammaR_ne_zero_of_not_nonpos_int (by
                intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this
                linarith [hρ_re, Nat.cast_nonneg (α := ℝ) m])
              have hldG : ContinuousAt (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 1)) ρ := by
                rw [show (fun w : ℂ => logDeriv Complex.Gammaℝ (w + 1)) =
                  fun w => deriv (fun u => Complex.Gammaℝ (u + 1)) w / Complex.Gammaℝ (w + 1) from
                  funext fun w => by rw [logDeriv_apply, deriv_comp_add_const]]
                exact hana.deriv.continuousAt.div hana.continuousAt hne
              exact continuousAt_const.add hldG
            have ht1 : Tendsto (fun w => (Complex.log (p : ℂ) / 2 + logDeriv Complex.Gammaℝ (w + 1)) * (w - ρ))
                (𝓝[≠] ρ) (𝓝 0) := by
              simpa using (hG_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ}ᶜ)))).mul hsub0
            have hprod := (hbase_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({ρ}ᶜ)))).mul (ht1.sub hterm2)
            rw [zero_sub, show ((p : ℂ) ^ ρ / (ρ * (ρ + 1))) * -((analyticOrderNatAt (symmCompletedL χ) ρ : ℂ)) =
              -((analyticOrderNatAt (symmCompletedL χ) ρ : ℂ)) * (p : ℂ) ^ ρ / (ρ * (ρ + 1)) by ring] at hprod
            exact hprod.congr' (hEq.mono fun _ h => h.symm)
        have hsum_lim := hF_lim.add hterm_extra
        rw [add_zero] at hsum_lim
        exact hsum_lim.congr (fun w => by simp only [G, add_mul])
    -- Apply residue theorem to G and transfer to F via hbi_eq!
    have hresidues : boundaryIntegral F (-1 / 2) 2 c d = ∑ z ∈ poles, res z := by
      rw [← hbi_eq]
      exact residues hpoles_in hG_diff hres_lim
    have hsum_poles : ∑ z ∈ poles, res z =
        res0 + ∑ z ∈ Zvals, -((analyticOrderNatAt (symmCompletedL χ) z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1)) := by
      simp only [poles]
      rw [Finset.sum_insert h0_notin]
      congr 1
      · simp [res]
      · refine Finset.sum_congr rfl (fun z hz => ?_)
        have hz0 : z ≠ 0 := fun h => h0_notin (h ▸ hz)
        simp [res, hz0]
    -- Bound res0
    have hres0_le : ‖res0‖ ≤ Real.log p + 2 * ((3 / 5 : ℝ) * Real.log p + 159 / 100) := by
      by_cases he : χ.Even
      · simp only [res0, he, ↓reduceIte]; exact norm_res_zero_even_le hp hχ he
      · simp only [res0, he, ↓reduceIte]; exact norm_res_zero_odd_le hp hχ (χ.even_or_odd.resolve_left he)
    -- Bound zero residues
    have hzero_res_le :
        ‖∑ z ∈ Zvals, -((analyticOrderNatAt (symmCompletedL χ) z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))‖ ≤
          Real.sqrt p * ((3 / 5 : ℝ) * Real.log p + 159 / 100) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_eq : ∀ z ∈ Zvals,
          ‖-((analyticOrderNatAt (symmCompletedL χ) z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))‖ =
            ∑ r ∈ Root.atVal (symmCompletedL χ) z, Real.sqrt p * (1 / ‖r.val * (r.val + 1)‖) := by
        intro z hz
        obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hz
        have hre : r0.val.re = 1 / 2 := symmCompletedL_zero_re hχ r0.zero
        have hpow : ‖(p : ℂ) ^ r0.val‖ = Real.sqrt p := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, hre, Real.sqrt_eq_rpow]
        have hcard : (Root.atVal (symmCompletedL χ) r0.val).card = analyticOrderNatAt (symmCompletedL χ) r0.val := by
          simp [Root.atVal]
        have hsum_const : ∑ r ∈ Root.atVal (symmCompletedL χ) r0.val, Real.sqrt p * (1 / ‖r.val * (r.val + 1)‖) =
            (analyticOrderNatAt (symmCompletedL χ) r0.val : ℝ) * (Real.sqrt p * (1 / ‖r0.val * (r0.val + 1)‖)) := by
          rw [Finset.sum_congr rfl (fun r hr => by
            have hval : r.val = r0.val := by
              obtain ⟨a, ha⟩ := (by simpa [Root.atVal] using hr : ∃ a, { val := r0.val, idx := a } = r)
              exact (congrArg Root.val ha).symm
            rw [hval]), Finset.sum_const, nsmul_eq_mul, hcard]
        rw [hsum_const, norm_div, norm_mul, norm_neg, Complex.norm_natCast, hpow]; ring
      rw [Finset.sum_congr rfl hterm_eq]
      have hdisj : (Zvals : Set ℂ).PairwiseDisjoint (fun z => Root.atVal (symmCompletedL χ) z) := by
        intro z1 _ z2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro r hr1 hr2
        have h1 : r.val = z1 := by
          obtain ⟨a, ha⟩ := (by simpa [Root.atVal] using hr1 : ∃ a, { val := z1, idx := a } = r)
          exact (congrArg Root.val ha).symm
        have h2 : r.val = z2 := by
          obtain ⟨a, ha⟩ := (by simpa [Root.atVal] using hr2 : ∃ a, { val := z2, idx := a } = r)
          exact (congrArg Root.val ha).symm
        exact hne (h1.symm.trans h2)
      rw [← Finset.sum_biUnion hdisj]
      calc
        ∑ r ∈ Zvals.biUnion (Root.atVal (symmCompletedL χ)), Real.sqrt p * (1 / ‖r.val * (r.val + 1)‖)
          = Real.sqrt p * ∑ r ∈ Zvals.biUnion (Root.atVal (symmCompletedL χ)), (1 / ‖r.val * (r.val + 1)‖) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.sqrt p * ∑' r : Root (symmCompletedL χ), (1 / ‖r.val * (r.val + 1)‖) :=
            mul_le_mul_of_nonneg_left ((summable_inv_rho_symmCompletedL hχ).sum_le_tsum _ (fun _ _ => by positivity)) hsqp_pos.le
        _ ≤ Real.sqrt p * ((3 / 5 : ℝ) * Real.log p + 159 / 100) :=
            mul_le_mul_of_nonneg_left (tsum_inv_rho_symmCompletedL_le hχ) hsqp_pos.le
    -- Left vertical edge bound on Re(s) = -1/2
    have hleft_le : ‖verticalEdge F (-1 / 2) c d‖ ≤ (Real.log p + 5092 / 100) / Real.sqrt p := by
      rw [verticalEdge]
      have hden_v : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [norm_div, hden_v, ← one_div_mul_eq_div]
      have hpt_left : ∀ t : ℝ, ‖F (xy (-1 / 2) t)‖ ≤
          (1 / Real.sqrt p) * ((Real.log p + 66 / 10) * (1 / (1 / 4 + t ^ 2)) +
            16 * (Real.log (5 + |t|) / (1 / 4 + t ^ 2))) := by
        intro t
        have hpow : ‖(p : ℂ) ^ xy (-1 / 2) t‖ = 1 / Real.sqrt p := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, xy_re,
            show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
        have hden : 1 / 4 + t ^ 2 ≤ ‖xy (-1 / 2) t‖ * ‖xy (-1 / 2) t + 1‖ := by
          have h1 : ‖xy (-1 / 2) t‖ ^ 2 = 1 / 4 + t ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, xy_re, xy_im]; ring
          have h2 : ‖xy (-1 / 2) t + 1‖ ^ 2 = 1 / 4 + t ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [xy]; ring
          have heq : ‖xy (-1 / 2) t‖ = ‖xy (-1 / 2) t + 1‖ := by
            nlinarith [norm_nonneg (xy (-1 / 2) t), norm_nonneg (xy (-1 / 2) t + 1)]
          rw [← heq, ← sq, h1]
        have hld := norm_neg_logDeriv_LFunction_left_le hχ t
        have hlog5_nn : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
        simp only [F, norm_div, norm_mul, hpow]
        have h1 : 1 / Real.sqrt p * ‖-logDeriv χ.LFunction (xy (-1 / 2) t)‖ /
            (‖xy (-1 / 2) t‖ * ‖xy (-1 / 2) t + 1‖) ≤
            1 / Real.sqrt p * (Real.log p + 66 / 10 + 16 * Real.log (5 + |t|)) / (1 / 4 + t ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hld (by positivity)) (by positivity) hden
        calc
          _ ≤ 1 / Real.sqrt p * (Real.log p + 66 / 10 + 16 * Real.log (5 + |t|)) / (1 / 4 + t ^ 2) := h1
          _ = (1 / Real.sqrt p) * ((Real.log p + 66 / 10) * (1 / (1 / 4 + t ^ 2)) +
                16 * (Real.log (5 + |t|) / (1 / 4 + t ^ 2))) := by ring
      have hF_cont : Continuous (fun t : ℝ => F (xy (-1 / 2) t)) := by
        refine Continuous.div (Continuous.mul ?_ ?_) ?_ (fun t => ?_)
        · exact Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
            (Or.inl hp_ne)
        · rw [continuous_iff_continuousAt]
          intro t
          have hs_re : (xy (-1 / 2) t).re = -1 / 2 := xy_re _ _
          have hs0 : xy (-1 / 2) t ≠ 0 := by intro h; rw [h] at hs_re; norm_num at hs_re
          have hxi_ne : symmCompletedL χ (xy (-1 / 2) t) ≠ 0 := by
            intro h; have := symmCompletedL_zero_re hχ h; linarith
          have hL_ne : χ.LFunction (xy (-1 / 2) t) ≠ 0 := by
            intro h0; apply hxi_ne; unfold symmCompletedL
            have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (xy (-1 / 2) t) (Or.inr hp1)
            rw [h0] at hrel
            have hGne : χ.gammaFactor (xy (-1 / 2) t) ≠ 0 := by
              rcases χ.even_or_odd with he | ho
              · rw [he.gammaFactor_def]
                exact GammaR_ne_zero_of_not_nonpos_int (fun m hm => by
                  cases m with
                  | zero => simp at hm; exact hs0 hm
                  | succ k => have := congrArg Complex.re hm; simp [Complex.div_ofNat_re, Complex.neg_re, Nat.cast_succ] at this; linarith [Nat.cast_nonneg (α := ℝ) k])
              · rw [ho.gammaFactor_def]
                exact GammaR_ne_zero_of_not_nonpos_int (fun m hm => by
                  have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m])
            rw [(div_eq_zero_iff.mp hrel.symm).resolve_right hGne, mul_zero]
          have hL_ana : AnalyticAt ℂ χ.LFunction (xy (-1 / 2) t) := by
            have hd : DifferentiableOn ℂ χ.LFunction Set.univ :=
              fun w _ => (DirichletCharacter.differentiableAt_LFunction χ w (Or.inr hχ)).differentiableWithinAt
            exact (hd.analyticOnNhd isOpen_univ) (xy (-1 / 2) t) trivial
          have hld_cont : ContinuousAt (fun w => -logDeriv χ.LFunction w) (xy (-1 / 2) t) := by
            rw [show (fun w => -logDeriv χ.LFunction w) = fun w => -(deriv χ.LFunction w / χ.LFunction w) from
              funext fun w => by rw [logDeriv_apply]]
            exact (hL_ana.deriv.continuousAt.div hL_ana.continuousAt hL_ne).neg
          exact hld_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const)
        · refine mul_ne_zero ?_ ?_
          · intro h; have := congrArg Complex.re h; simp [xy] at this
          · intro h; have := congrArg Complex.re h; simp [xy] at this; norm_num at this
      have hcont_1 : Continuous (fun t : ℝ => (1 : ℝ) / (1 / 4 + t ^ 2)) :=
        continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
      have hcont_2 : Continuous (fun t : ℝ => Real.log (5 + |t|) / (1 / 4 + t ^ 2)) := by
        rw [continuous_iff_continuousAt]
        intro t
        refine ContinuousAt.div ?_ (continuousAt_const.add (continuousAt_id.pow 2)) (by positivity)
        exact (Real.continuousAt_log (by positivity)).comp (continuousAt_const.add continuousAt_id.abs)
      have hint1 : IntervalIntegrable _ volume c d := hcont_1.intervalIntegrable c d
      have hint2 : IntervalIntegrable _ volume c d := hcont_2.intervalIntegrable c d
      have hdom_int : IntervalIntegrable (fun t : ℝ =>
          (1 / Real.sqrt p) * ((Real.log p + 66 / 10) * (1 / (1 / 4 + t ^ 2)) +
            16 * (Real.log (5 + |t|) / (1 / 4 + t ^ 2)))) volume c d :=
        ((hint1.const_mul _).add (hint2.const_mul _)).const_mul _
      have hint_norm : ‖∫ t in c..d, F (xy (-1 / 2) t)‖ ≤
          ∫ t in c..d, (1 / Real.sqrt p) * ((Real.log p + 66 / 10) * (1 / (1 / 4 + t ^ 2)) +
            16 * (Real.log (5 + |t|) / (1 / 4 + t ^ 2))) :=
        (intervalIntegral.norm_integral_le_integral_norm hcd).trans
          (intervalIntegral.integral_mono_on hcd (hF_cont.norm.intervalIntegrable (μ := volume) c d) hdom_int
            (fun t _ => hpt_left t))
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_norm
      have hb1 := integral_inv_quarter_add_sq_le c d hcd
      have hb2 := leftEdge_log5_integral_le c d hcd
      calc
        (1 / (2 * Real.pi)) * ‖∫ t in c..d, F (xy (-1 / 2) t)‖
          ≤ (1 / (2 * Real.pi)) * ((1 / Real.sqrt p) *
              ((Real.log p + 66 / 10) * (2 * Real.pi) + 16 * (2 * Real.pi * (277 / 100)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine hint_norm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have hnn : 0 ≤ Real.log p + 66 / 10 := by linarith
            nlinarith
        _ = (Real.log p + 5092 / 100) / Real.sqrt p := by
            have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi_ne]; ring
    -- Combine contour identity
    have hsplit : verticalEdge F 2 c d =
        res0 +
          (∑ z ∈ Zvals, -((analyticOrderNatAt (symmCompletedL χ) z : ℂ)) * (p : ℂ) ^ z / (z * (z + 1))) +
          verticalEdge F (-1 / 2) c d -
          (horizontalEdge F c (-1 / 2) 2 - horizontalEdge F d (-1 / 2) 2) := by
      have hbi : boundaryIntegral F (-1 / 2) 2 c d =
          verticalEdge F 2 c d - verticalEdge F (-1 / 2) c d +
          (horizontalEdge F c (-1 / 2) 2 - horizontalEdge F d (-1 / 2) 2) := by
        unfold boundaryIntegral; ring
      linear_combination hresidues - hbi + hsum_poles
    rw [hsplit]
    refine ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
    have hhh := hhoriz_bound n hn
    linarith
  -- 6. Take n → ∞!
  have htail_tend : Tendsto (fun n : ℕ =>
      (5 * (p : ℝ) ^ 2 / (2 * Real.pi)) *
        ((4 * Real.log p + 60 + 200 * Real.log (8 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (4 * Real.log p + 60 + 200 * Real.log (8 + (n : ℝ))) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun n : ℕ => Real.log (8 + (n : ℝ)) / (8 + (n : ℝ))) atTop (𝓝 0) := by
        have h_at : Tendsto (fun n : ℕ => (8 : ℝ) + (n : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_left _ 8 tendsto_natCast_atTop_atTop
        simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp h_at
      have hratio : Tendsto (fun n : ℕ => (8 + (n : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => (8 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1' : Tendsto (fun n : ℕ => (8 : ℝ) / (n : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
          h0.add tendsto_const_nhds
        rw [zero_add] at h1'
        refine h1'.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      have hlog_n : Tendsto (fun n : ℕ => Real.log (8 + (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
        have hm := hlog_div.mul hratio
        rw [zero_mul] at hm
        refine hm.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have h7 : (8 : ℝ) + (n : ℝ) ≠ 0 := by positivity
        field_simp [h7]
      have hc0 : Tendsto (fun n : ℕ => (4 * Real.log p + 60) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsum := hc0.add (hlog_n.const_mul 200)
      rw [mul_zero, add_zero] at hsum
      refine hsum.congr (fun n => by ring)
    have hsq := h1.pow 2
    rw [zero_pow two_ne_zero] at hsq
    have hmul := hsq.const_mul (5 * (p : ℝ) ^ 2 / (2 * Real.pi))
    rw [mul_zero] at hmul
    refine hmul.congr (fun n => by ring)
  have hrhs_tend : Tendsto (fun n : ℕ =>
      (Real.sqrt p + 2) * ((3 / 5 : ℝ) * Real.log p + 159 / 100) +
        Real.log p + (Real.log p + 5092 / 100) / Real.sqrt p +
        (5 * (p : ℝ) ^ 2 / (2 * Real.pi)) *
          ((4 * Real.log p + 60 + 200 * Real.log (8 + (n : ℝ))) ^ 2 / ((n : ℝ) ^ 2)))
      atTop (𝓝 ((Real.sqrt p + 2) * ((3 / 5 : ℝ) * Real.log p + 159 / 100) +
        Real.log p + (Real.log p + 5092 / 100) / Real.sqrt p)) := by
    simpa using tendsto_const_nhds.add htail_tend
  have hlim_le : ‖cesaroCharSum χ p‖ ≤
      (Real.sqrt p + 2) * ((3 / 5 : ℝ) * Real.log p + 159 / 100) +
        Real.log p + (Real.log p + 5092 / 100) / Real.sqrt p :=
    le_of_tendsto_of_tendsto hright_tend.norm hrhs_tend
      (eventually_ge_atTop 2 |>.mono fun n hn => hrect_bound n hn)
  -- 7. Final numeric comparison against bachC p p * √p * log p!
  refine hlim_le.trans ?_
  have hbach_eq : bachC p p * Real.sqrt p * Real.log p =
      (2 / 3 : ℝ) * (Real.sqrt p + 2 + 3 / (p : ℝ)) * (Real.log p + 5 / 3) + (Real.log p + 2) := by
    unfold bachC
    have hsq_ne : Real.sqrt p ≠ 0 := hsqp_pos.ne'
    have hlog_ne : Real.log p ≠ 0 := hlogp_pos.ne'
    have hp_ne_r : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hp32 : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt p := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hp32]
    field_simp [hsq_ne, hlog_ne, hp_ne_r]
  rw [hbach_eq]
  have hleft_num : (Real.log p + 5092 / 100) / Real.sqrt p ≤ Real.log p / 52 + 1 := by
    rw [div_le_iff₀ hsqp_pos]
    nlinarith [hsqp_gt, hlogp_pos]
  have h3p_pos : (0 : ℝ) < 3 / (p : ℝ) := by positivity
  have hterm_log : Real.log p / 52 ≤ (Real.sqrt p + 2) * (Real.log p / 2800) := by
    nlinarith [hsqp_gt, hlogp_pos]
  nlinarith [hsqp_gt, hlogp_gt, h3p_pos, hleft_num, hterm_log]

end Erdos985

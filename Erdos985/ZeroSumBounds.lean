module

public import Mathlib
public import Erdos985.CompletedGrowth
public import HeckeWeil.E1.Digamma

@[expose] public section

open Complex Real Filter Topology MeasureTheory Set
open scoped ComplexConjugate LSeries.notation
open OAI.NumberTheory.HeckeWeil.E1

namespace Erdos985

/-!
# Zero-Sum Bounds for `xiZeta` and `symmCompletedL`

We prove explicit upper bounds on `∑' r : Root f, 1 / ‖r.val * (r.val + 1)‖` for:
1. `xiZeta` (evaluated at `σ = 2`): `≤ 4999 / 100000`.
2. `symmCompletedL χ` for prime `p` and `χ ≠ 1` (evaluated at `σ = 7 / 5`):
   `≤ (3 / 5) * Real.log p + 159 / 100`.
3. Bounds on `(LSeries ↗Λ 2).re`: `5684 / 10000 ≤ (LSeries ↗Λ 2).re ≤ 65 / 100`.
-/

/-! ### 0. Structurally recursive binary-split Nat summation (O(log N) depth for kernel `decide`) -/

def sumBinFuel (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => if n = 0 then 0 else f a
  | d + 1, a, n =>
      if n ≤ 1 then (if n = 0 then 0 else f a)
      else
        let h := n / 2
        sumBinFuel f d a h + sumBinFuel f d (a + h) (n - h)

lemma sumBinFuel_eq_sum_Ico (f : ℕ → ℕ) : ∀ (d a n : ℕ), n ≤ 2 ^ d →
    sumBinFuel f d a n = ∑ k ∈ Finset.Ico a (a + n), f k := by
  intro d
  induction d with
  | zero =>
      intro a n hn
      have h01 : n = 0 ∨ n = 1 := by simp at hn; omega
      rcases h01 with rfl | rfl <;> simp [sumBinFuel]
  | succ d ih =>
      intro a n hn
      simp only [sumBinFuel]
      split_ifs with hle1 h0
      · subst h0; simp
      · have h1 : n = 1 := by omega
        subst h1; simp
      · set h := n / 2
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        have hh1 : h ≤ 2 ^ d := by omega
        have hh2 : n - h ≤ 2 ^ d := by omega
        rw [ih a h hh1, ih (a + h) (n - h) hh2]
        have hle1' : a ≤ a + h := Nat.le_add_right a h
        have hle2' : a + h ≤ a + h + (n - h) := Nat.le_add_right _ _
        rw [Finset.sum_Ico_consecutive f hle1' hle2']
        congr 1
        rw [add_assoc, Nat.add_sub_of_le (Nat.div_le_self n 2)]

lemma sumBinFuel_zero_eq_range (f : ℕ → ℕ) (d n : ℕ) (hn : n ≤ 2 ^ d) :
    sumBinFuel f d 0 n = ∑ k ∈ Finset.range n, f k := by
  rw [sumBinFuel_eq_sum_Ico f d 0 n hn, zero_add, Nat.Ico_zero_eq_range]

/-! ### 1. Elementary algebraic bounds on `1 / ‖ρ * (ρ + 1)‖` -/

lemma norm_rho_mul_rho_add_one_sq {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖ρ * (ρ + 1)‖ ^ 2 = (1 / 4 + ρ.im ^ 2) * (9 / 4 + ρ.im ^ 2) := by
  rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hre]
  ring

/-- At `σ = 7 / 5` (`a = 9 / 10`), for every `ρ` with `ρ.re = 1 / 2`,
`1 / ‖ρ * (ρ + 1)‖ ≤ (6 / 5) * ((9 / 10) / ((9 / 10) ^ 2 + ρ.im ^ 2))`. -/
lemma inv_norm_rho_le_seven_fifths {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    1 / ‖ρ * (ρ + 1)‖ ≤ (6 / 5 : ℝ) * ((9 / 10 : ℝ) / ((9 / 10 : ℝ) ^ 2 + ρ.im ^ 2)) := by
  have hsq : ‖ρ * (ρ + 1)‖ ^ 2 = (1 / 4 + ρ.im ^ 2) * (9 / 4 + ρ.im ^ 2) :=
    norm_rho_mul_rho_add_one_sq hre
  have hnorm_pos : 0 < ‖ρ * (ρ + 1)‖ := by
    have h2 : 0 < ‖ρ * (ρ + 1)‖ ^ 2 := by rw [hsq]; positivity
    nlinarith [norm_nonneg (ρ * (ρ + 1))]
  have hden_pos : 0 < (9 / 10 : ℝ) ^ 2 + ρ.im ^ 2 := by positivity
  rw [show (6 / 5 : ℝ) * ((9 / 10 : ℝ) / ((9 / 10 : ℝ) ^ 2 + ρ.im ^ 2)) =
    (27 / 25 : ℝ) / ((9 / 10 : ℝ) ^ 2 + ρ.im ^ 2) by ring]
  rw [div_le_div_iff₀ hnorm_pos hden_pos, one_mul]
  have hsq_le : ((9 / 10 : ℝ) ^ 2 + ρ.im ^ 2) ^ 2 ≤ ((27 / 25 : ℝ) * ‖ρ * (ρ + 1)‖) ^ 2 := by
    rw [mul_pow, hsq]
    nlinarith [sq_nonneg ρ.im]
  nlinarith [sq_nonneg ((27 / 25 : ℝ) * ‖ρ * (ρ + 1)‖ - ((9 / 10 : ℝ) ^ 2 + ρ.im ^ 2))]

/-- At `σ = 2` (`a = 3 / 2`), if `18 ≤ ρ.im ^ 2` and `ρ.re = 1 / 2`, then
`1 / ‖ρ * (ρ + 1)‖ ≤ (702 / 1000) * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2))`. -/
lemma inv_norm_rho_le_two_of_ge {ρ : ℂ} (hre : ρ.re = 1 / 2) (hg : 37 / 2 ≤ ρ.im ^ 2) :
    1 / ‖ρ * (ρ + 1)‖ ≤ (702 / 1000 : ℝ) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + ρ.im ^ 2)) := by
  have hsq : ‖ρ * (ρ + 1)‖ ^ 2 = (1 / 4 + ρ.im ^ 2) * (9 / 4 + ρ.im ^ 2) :=
    norm_rho_mul_rho_add_one_sq hre
  have hnorm_pos : 0 < ‖ρ * (ρ + 1)‖ := by
    have h2 : 0 < ‖ρ * (ρ + 1)‖ ^ 2 := by rw [hsq]; positivity
    nlinarith [norm_nonneg (ρ * (ρ + 1))]
  have hden_pos : 0 < (3 / 2 : ℝ) ^ 2 + ρ.im ^ 2 := by positivity
  rw [show (702 / 1000 : ℝ) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + ρ.im ^ 2)) =
    (1053 / 1000 : ℝ) / ((3 / 2 : ℝ) ^ 2 + ρ.im ^ 2) by ring]
  rw [div_le_div_iff₀ hnorm_pos hden_pos, one_mul]
  have hsq_le : ((3 / 2 : ℝ) ^ 2 + ρ.im ^ 2) ^ 2 ≤ ((1053 / 1000 : ℝ) * ‖ρ * (ρ + 1)‖) ^ 2 := by
    rw [mul_pow, hsq]
    have h1053 : (1053 / 1000 : ℝ) ^ 2 = 1108809 / 1000000 := by norm_num
    rw [h1053]
    have hfac1 : (0 : ℝ) ≤ 9 / 4 + ρ.im ^ 2 := by linarith
    have hfac2 : (0 : ℝ) ≤ (1108809 / 1000000 : ℝ) * (1 / 4 + ρ.im ^ 2) - (9 / 4 + ρ.im ^ 2) := by
      linarith
    nlinarith [mul_nonneg hfac1 hfac2]
  nlinarith [sq_nonneg ((1053 / 1000 : ℝ) * ‖ρ * (ρ + 1)‖ - ((3 / 2 : ℝ) ^ 2 + ρ.im ^ 2))]

/-! ### 2. Hadamard zero-sum and logDeriv decompositions at any real `σ > 1` -/

lemma hasSum_xiZeta_of_gt_one {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun r : Root xiZeta => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + r.val.im ^ 2))
      (logDeriv xiZeta (σ : ℂ)).re := by
  have hstrip : ∀ ρ, xiZeta ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1 := fun ρ hρ => by
    rw [xiZeta_zero_re hρ]; constructor <;> norm_num
  have hhad := entire_xiZeta.hadamard smallGrowth_xiZeta hstrip
    (s := (σ : ℂ)) (by simpa using hσ)
  have href : reflect (σ : ℂ) = ((1 - σ : ℝ) : ℂ) := by
    simp only [reflect, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
  have hld : logDeriv xiZeta ((1 - σ : ℝ) : ℂ) = -logDeriv xiZeta (σ : ℂ) := by
    have hcomp : xiZeta = fun s => xiZeta (1 - s) := funext (fun s => (xiZeta_one_sub s).symm)
    have h1 : deriv xiZeta (σ : ℂ) = -deriv xiZeta ((1 - σ : ℝ) : ℂ) := by
      have hd : HasDerivAt (fun s : ℂ => xiZeta (1 - s))
          (deriv xiZeta (1 - (σ : ℂ)) * (-1)) (σ : ℂ) :=
        (differentiable_xiZeta (1 - (σ : ℂ))).hasDerivAt.comp (σ : ℂ)
          (((hasDerivAt_const (σ : ℂ) (1 : ℂ)).sub (hasDerivAt_id (σ : ℂ))).congr_deriv (by ring))
      have hd2 : deriv (fun s : ℂ => xiZeta (1 - s)) (σ : ℂ) =
          deriv xiZeta ((1 - σ : ℝ) : ℂ) * (-1) := by
        simpa [Complex.ofReal_sub, Complex.ofReal_one] using hd.deriv
      rw [← hcomp] at hd2
      linear_combination hd2
    have hv : xiZeta ((1 - σ : ℝ) : ℂ) = xiZeta (σ : ℂ) := by
      simpa [Complex.ofReal_sub, Complex.ofReal_one] using xiZeta_one_sub (σ : ℂ)
    simp only [logDeriv_apply, hv]
    rw [show deriv xiZeta ((1 - σ : ℝ) : ℂ) = -deriv xiZeta (σ : ℂ) by linear_combination h1, neg_div]
  rw [href, hld, sub_neg_eq_add, Complex.add_re] at hhad
  have hterm : ∀ r : Root xiZeta,
      (splitKernel (σ : ℂ) r.val).re =
        2 * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + r.val.im ^ 2)) := by
    intro r
    have hre : r.val.re = 1 / 2 := xiZeta_zero_re r.zero
    simp only [splitKernel, href, Complex.sub_re, Complex.inv_re, Complex.normSq_apply,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hre]
    ring
  simp_rw [hterm] at hhad
  have h2 := hhad.mul_left (1 / 2 : ℝ)
  have hfn : (fun r : Root xiZeta => (1 / 2 : ℝ) * (2 * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + r.val.im ^ 2)))) =
      (fun r : Root xiZeta => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + r.val.im ^ 2)) := by ext r; ring
  have hsum : (1 / 2 : ℝ) * ((logDeriv xiZeta (σ : ℂ)).re + (logDeriv xiZeta (σ : ℂ)).re) =
      (logDeriv xiZeta (σ : ℂ)).re := by ring
  rwa [hfn, hsum] at h2

lemma logDeriv_xiZeta_eq {σ : ℝ} (hσ : 1 < σ) :
    logDeriv xiZeta (σ : ℂ) =
      1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) + logDeriv Complex.Gammaℝ (σ : ℂ) -
        LSeries ↗ArithmeticFunction.vonMangoldt (σ : ℂ) := by
  have hs_re : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hs0 : (σ : ℂ) ≠ 0 := by intro h; rw [h] at hs_re; norm_num at hs_re
  have hs1 : (σ : ℂ) ≠ 1 := by intro h; rw [h] at hs_re; norm_num at hs_re
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGammaR_ne : ∀ z : ℂ, 0 < z.re → Complex.Gammaℝ z ≠ 0 := by
    intro z hz
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using half_pos hz))
  have hGammaR_diff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Complex.Gammaℝ z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) z :=
      (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) z := by
      refine (Complex.differentiableAt_Gamma (z / 2) ?_).comp z (differentiableAt_id.div_const 2)
      intro m hm
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact h1.mul h2
  have hxi_eq : xiZeta =ᶠ[𝓝 (σ : ℂ)]
      fun z => z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs_re] with z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    have hgne : Complex.Gammaℝ z ≠ 0 := hGammaR_ne z (by linarith)
    rw [xiZeta_eq_mul_completed hz0 hz1, riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hgne]
  have hld_eq : logDeriv xiZeta (σ : ℂ) =
      logDeriv (fun z => z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z)) (σ : ℂ) := by
    simp only [logDeriv_apply, hxi_eq.deriv_eq, hxi_eq.eq_of_nhds]
  rw [hld_eq]
  have hgne : Complex.Gammaℝ (σ : ℂ) ≠ 0 := hGammaR_ne (σ : ℂ) (by linarith)
  have hζne : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
  have hgd : DifferentiableAt ℂ Complex.Gammaℝ (σ : ℂ) := hGammaR_diff (σ : ℂ) (by linarith)
  have hζd : DifferentiableAt ℂ riemannZeta (σ : ℂ) := differentiableAt_riemannZeta hs1
  have h1 : logDeriv (fun z => z * (z - 1) * (Complex.Gammaℝ z * riemannZeta z)) (σ : ℂ) =
      logDeriv (fun z : ℂ => z * (z - 1)) (σ : ℂ) +
      logDeriv (fun z : ℂ => Complex.Gammaℝ z * riemannZeta z) (σ : ℂ) := by
    change logDeriv ((fun z : ℂ => z * (z - 1)) * (fun z : ℂ => Complex.Gammaℝ z * riemannZeta z)) (σ : ℂ) = _
    exact logDeriv_mul (σ : ℂ) (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hgne hζne)
      (differentiableAt_id.mul (differentiableAt_id.sub_const 1)) (hgd.mul hζd)
  have h2 : logDeriv (fun z : ℂ => z * (z - 1)) (σ : ℂ) = 1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) := by
    have hd : HasDerivAt (fun z : ℂ => z * (z - 1)) (1 * ((σ : ℂ) - 1) + (σ : ℂ) * 1) (σ : ℂ) :=
      (hasDerivAt_id (σ : ℂ)).mul ((hasDerivAt_id (σ : ℂ)).sub_const 1)
    rw [logDeriv_apply, hd.deriv]
    have hs1' : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hs0, hs1']
  have h3 : logDeriv (fun z : ℂ => Complex.Gammaℝ z * riemannZeta z) (σ : ℂ) =
      logDeriv Complex.Gammaℝ (σ : ℂ) + logDeriv riemannZeta (σ : ℂ) := by
    change logDeriv (Complex.Gammaℝ * riemannZeta) (σ : ℂ) = _
    exact logDeriv_mul (σ : ℂ) hgne hζne hgd hζd
  have h4 : logDeriv riemannZeta (σ : ℂ) = -LSeries ↗ArithmeticFunction.vonMangoldt (σ : ℂ) := by
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
    rw [logDeriv_apply, hL, neg_div, neg_neg]
  rw [h1, h2, h3, h4]; ring

/-- Free upper bound on `(LSeries ↗Λ σ).re` for any `σ > 1`, directly from `(logDeriv xiZeta σ).re ≥ 0`. -/
lemma LSeries_vonMangoldt_le_of_gt_one {σ : ℝ} (hσ : 1 < σ) :
    (LSeries ↗ArithmeticFunction.vonMangoldt (σ : ℂ)).re ≤
      1 / σ + 1 / (σ - 1) + (logDeriv Complex.Gammaℝ (σ : ℂ)).re := by
  have h12 : 0 < σ - 1 / 2 := by linarith
  have hnn : 0 ≤ (logDeriv xiZeta (σ : ℂ)).re := by
    rw [← (hasSum_xiZeta_of_gt_one hσ).tsum_eq]
    exact tsum_nonneg (fun r => by positivity)
  rw [logDeriv_xiZeta_eq hσ] at hnn
  have hre : (1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) + logDeriv Complex.Gammaℝ (σ : ℂ) -
      LSeries ↗ArithmeticFunction.vonMangoldt (σ : ℂ)).re =
      1 / σ + 1 / (σ - 1) + (logDeriv Complex.Gammaℝ (σ : ℂ)).re -
      (LSeries ↗ArithmeticFunction.vonMangoldt (σ : ℂ)).re := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.sub_re, Complex.add_re]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.ofReal_re]
  linarith

lemma logDeriv_symmCompletedL_eq {p : ℕ} [NeZero p] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    logDeriv (symmCompletedL χ) (σ : ℂ) =
      Complex.log (p : ℂ) / 2 + logDeriv χ.gammaFactor (σ : ℂ) -
        LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (σ : ℂ) := by
  have hp1 : p ≠ 1 := by intro h; subst h; exact hχ (Subsingleton.elim χ 1)
  have hs_re : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hN0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGammaR_ne : ∀ z : ℂ, 0 < z.re → Complex.Gammaℝ z ≠ 0 := by
    intro z hz
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using half_pos hz))
  have hGammaR_diff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Complex.Gammaℝ z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) z :=
      (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) z := by
      refine (Complex.differentiableAt_Gamma (z / 2) ?_).comp z (differentiableAt_id.div_const 2)
      intro m hm
      have hre := congrArg Complex.re hm
      simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact h1.mul h2
  have hgam_ne : ∀ z : ℂ, 0 < z.re → χ.gammaFactor z ≠ 0 := by
    intro z hz
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact hGammaR_ne z hz
    · rw [ho.gammaFactor_def]; exact hGammaR_ne (z + 1) (by simpa using by linarith)
  have hgne : χ.gammaFactor (σ : ℂ) ≠ 0 := hgam_ne (σ : ℂ) (by linarith)
  have hLne : χ.LFunction (σ : ℂ) ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs_re.le
  have hcomp_eq : χ.completedLFunction =ᶠ[𝓝 (σ : ℂ)]
      fun s => χ.gammaFactor s * χ.LFunction s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by linarith : (0 : ℝ) < (σ : ℂ).re)]
      with s hs
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hp1),
      mul_div_cancel₀ _ (hgam_ne s hs)]
  have hpow_d : DifferentiableAt ℂ (fun s : ℂ => (p : ℂ) ^ (s / 2)) (σ : ℂ) :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl hN0)
  have hcomp_d : DifferentiableAt ℂ χ.completedLFunction (σ : ℂ) :=
    DirichletCharacter.differentiable_completedLFunction hχ _
  have hpow_ne : (p : ℂ) ^ ((σ : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
  have hcomp_ne : χ.completedLFunction (σ : ℂ) ≠ 0 := by
    rw [hcomp_eq.eq_of_nhds]; exact mul_ne_zero hgne hLne
  have h1 : logDeriv (symmCompletedL χ) (σ : ℂ) =
      logDeriv (fun s : ℂ => (p : ℂ) ^ (s / 2)) (σ : ℂ) +
      logDeriv χ.completedLFunction (σ : ℂ) := by
    have hfun : symmCompletedL χ = (fun s : ℂ => (p : ℂ) ^ (s / 2)) * χ.completedLFunction := by
      ext s; rfl
    rw [hfun]; exact logDeriv_mul (σ : ℂ) hpow_ne hcomp_ne hpow_d hcomp_d
  have hld_pow : logDeriv (fun s : ℂ => (p : ℂ) ^ (s / 2)) (σ : ℂ) = Complex.log (p : ℂ) / 2 := by
    have hd : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (s / 2))
        ((p : ℂ) ^ ((σ : ℂ) / 2) * Complex.log (p : ℂ) * (1 / 2)) (σ : ℂ) := by
      simpa using (hasDerivAt_id (σ : ℂ) |>.div_const 2).const_cpow (Or.inl hN0)
    rw [logDeriv_apply, hd.deriv, mul_assoc, mul_div_cancel_left₀ _ hpow_ne]; ring
  have hld_comp : logDeriv χ.completedLFunction (σ : ℂ) =
      logDeriv χ.gammaFactor (σ : ℂ) + logDeriv χ.LFunction (σ : ℂ) := by
    have hld_eq : logDeriv χ.completedLFunction (σ : ℂ) =
        logDeriv (fun s => χ.gammaFactor s * χ.LFunction s) (σ : ℂ) := by
      simp only [logDeriv_apply, hcomp_eq.deriv_eq, hcomp_eq.eq_of_nhds]
    rw [hld_eq]
    have hgd : DifferentiableAt ℂ χ.gammaFactor (σ : ℂ) := by
      rcases χ.even_or_odd with he | ho
      · rw [show χ.gammaFactor = Complex.Gammaℝ from funext he.gammaFactor_def]
        exact hGammaR_diff (σ : ℂ) (by linarith)
      · rw [show χ.gammaFactor = fun s => Complex.Gammaℝ (s + 1) from funext ho.gammaFactor_def]
        exact (hGammaR_diff ((σ : ℂ) + 1) (by simp; linarith)).comp (σ : ℂ)
          (differentiableAt_id.add_const 1)
    have hLd : DifferentiableAt ℂ χ.LFunction (σ : ℂ) :=
      χ.differentiableAt_LFunction (σ : ℂ) (Or.inr hχ)
    change logDeriv (χ.gammaFactor * χ.LFunction) (σ : ℂ) = _
    exact logDeriv_mul (σ : ℂ) hgne hLne hgd hLd
  have hld_L : logDeriv χ.LFunction (σ : ℂ) =
      -LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (σ : ℂ) := by
    have hEq : χ.LFunction =ᶠ[𝓝 (σ : ℂ)] LSeries ↗χ :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hs_re,
          fun z hz => DirichletCharacter.LFunction_eq_LSeries χ hz⟩
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs_re
    rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, hL, neg_div, neg_neg]
  rw [h1, hld_pow, hld_comp, hld_L]; ring

lemma logDeriv_symmCompletedL_inv_re_eq_of_gt_one {p : ℕ} [NeZero p]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    (logDeriv (symmCompletedL χ⁻¹) (σ : ℂ)).re = (logDeriv (symmCompletedL χ) (σ : ℂ)).re := by
  rw [logDeriv_symmCompletedL_eq (inv_ne_one.mpr hχ) hσ, logDeriv_symmCompletedL_eq hχ hσ]
  have hgam_eq : χ⁻¹.gammaFactor = χ.gammaFactor := by
    rcases χ.even_or_odd with he | ho <;> rcases χ⁻¹.even_or_odd with he' | ho'
    · ext s; rw [he'.gammaFactor_def, he.gammaFactor_def]
    · exfalso
      have hmul : χ (-1) * χ⁻¹ (-1) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_one.neg]
      have h1 : χ (-1) = 1 := he
      have h2 : χ⁻¹ (-1) = -1 := ho'
      rw [h1, h2] at hmul; norm_num at hmul
    · exfalso
      have hmul : χ (-1) * χ⁻¹ (-1) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_one.neg]
      have h1 : χ (-1) = -1 := ho
      have h2 : χ⁻¹ (-1) = 1 := he'
      rw [h1, h2] at hmul; norm_num at hmul
    · ext s; rw [ho'.gammaFactor_def, ho.gammaFactor_def]
  rw [hgam_eq]
  have hinv_conj : ∀ a : ZMod p, χ⁻¹ a = conj (χ a) := by
    intro a
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      have hmul : χ (u : ZMod p) * χ⁻¹ (u : ZMod p) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (Units.isUnit u)]
      have hnorm : ‖χ (u : ZMod p)‖ = 1 := by
        have hpow : χ (u : ZMod p) ^ Fintype.card (ZMod p)ˣ = 1 := by
          rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        have hnp : ‖χ (u : ZMod p)‖ ^ Fintype.card (ZMod p)ˣ = 1 := by
          rw [← norm_pow, hpow, norm_one]
        have hpos : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
        nlinarith [pow_eq_one_iff_of_nonneg (norm_nonneg (χ (u : ZMod p))) hpos.ne' |>.mp hnp]
      have hconj : χ (u : ZMod p) * conj (χ (u : ZMod p)) = 1 := by
        rw [Complex.mul_conj, ← Complex.sq_norm, hnorm]; norm_num
      have hne : χ (u : ZMod p) ≠ 0 := by intro h; rw [h, zero_mul] at hmul; norm_num at hmul
      exact mul_left_cancel₀ hne (hmul.trans hconj.symm)
    · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, map_zero]
  have hL_conj : LSeries (↗(χ⁻¹) * ↗ArithmeticFunction.vonMangoldt) (σ : ℂ) =
      conj (LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (σ : ℂ)) := by
    unfold LSeries
    rw [Complex.conj_tsum]
    congr 1; ext n
    simp only [LSeries.term]
    split_ifs with hn
    · simp
    · simp only [Pi.mul_apply, map_div₀, map_mul, hinv_conj]
      congr 1
      · rw [Complex.conj_ofReal]
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.conj_ofReal]
  rw [hL_conj]
  simp only [Complex.sub_re, Complex.conj_re]

lemma hasSum_symmCompletedL_of_gt_one {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun r : Root (symmCompletedL χ) => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + r.val.im ^ 2))
      (logDeriv (symmCompletedL χ) (σ : ℂ)).re := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hprim : χ.IsPrimitive := isPrimitive_of_prime_ne_one hχ
  have hstrip : ∀ ρ, symmCompletedL χ ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1 := fun ρ hρ => by
    rw [symmCompletedL_zero_re hχ hρ]; constructor <;> norm_num
  have hhad := (entire_symmCompletedL hχ).hadamard (smallGrowth_symmCompletedL hχ) hstrip
    (s := (σ : ℂ)) (by simpa using hσ)
  have href : reflect (σ : ℂ) = ((1 - σ : ℝ) : ℂ) := by
    simp only [reflect, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
  have hld : logDeriv (symmCompletedL χ) ((1 - σ : ℝ) : ℂ) =
      -logDeriv (symmCompletedL χ⁻¹) (σ : ℂ) := by
    have hcomp : (fun s => symmCompletedL χ (1 - s)) =
        fun s => χ.rootNumber * symmCompletedL χ⁻¹ s :=
      funext (fun s => symmCompletedL_one_sub hprim s)
    have h1 : deriv (symmCompletedL χ) ((1 - σ : ℝ) : ℂ) * (-1) =
        χ.rootNumber * deriv (symmCompletedL χ⁻¹) (σ : ℂ) := by
      have hd1 : HasDerivAt (fun s => symmCompletedL χ (1 - s))
          (deriv (symmCompletedL χ) (1 - (σ : ℂ)) * (-1)) (σ : ℂ) :=
        (differentiable_symmCompletedL hχ _).hasDerivAt.comp (σ : ℂ)
          (((hasDerivAt_const (σ : ℂ) (1 : ℂ)).sub (hasDerivAt_id (σ : ℂ))).congr_deriv (by ring))
      have hd2 : HasDerivAt (fun s => χ.rootNumber * symmCompletedL χ⁻¹ s)
          (χ.rootNumber * deriv (symmCompletedL χ⁻¹) (σ : ℂ)) (σ : ℂ) :=
        ((differentiable_symmCompletedL (inv_ne_one.mpr hχ) _).hasDerivAt).const_mul _
      have heq := hd1.deriv
      rw [hcomp, hd2.deriv] at heq
      simpa [Complex.ofReal_sub, Complex.ofReal_one] using heq.symm
    have hv : symmCompletedL χ ((1 - σ : ℝ) : ℂ) =
        χ.rootNumber * symmCompletedL χ⁻¹ (σ : ℂ) := by
      simpa [Complex.ofReal_sub, Complex.ofReal_one] using symmCompletedL_one_sub hprim (σ : ℂ)
    have hrn : χ.rootNumber ≠ 0 := by
      intro h0
      have hne : symmCompletedL χ (σ : ℂ) ≠ 0 :=
        symmCompletedL_ne_zero_of_one_lt_re hχ (by simpa using hσ)
      have h12 : symmCompletedL χ ((1 - (1 - (σ : ℂ)))) =
          χ.rootNumber * symmCompletedL χ⁻¹ (1 - (σ : ℂ)) :=
        symmCompletedL_one_sub hprim (1 - (σ : ℂ))
      rw [sub_sub_cancel, h0, zero_mul] at h12
      exact hne h12
    simp only [logDeriv_apply, hv]
    rw [show deriv (symmCompletedL χ) ((1 - σ : ℝ) : ℂ) =
        -(χ.rootNumber * deriv (symmCompletedL χ⁻¹) (σ : ℂ)) by linear_combination -h1,
      neg_div, mul_div_mul_left _ _ hrn]
  rw [href, hld, sub_neg_eq_add, Complex.add_re, logDeriv_symmCompletedL_inv_re_eq_of_gt_one hχ hσ] at hhad
  have hterm : ∀ r : Root (symmCompletedL χ),
      (splitKernel (σ : ℂ) r.val).re =
        2 * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + r.val.im ^ 2)) := by
    intro r
    have hre : r.val.re = 1 / 2 := symmCompletedL_zero_re hχ r.zero
    simp only [splitKernel, href, Complex.sub_re, Complex.inv_re, Complex.normSq_apply,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hre]
    ring
  simp_rw [hterm] at hhad
  have h2 := hhad.mul_left (1 / 2 : ℝ)
  have hfn : (fun r : Root (symmCompletedL χ) => (1 / 2 : ℝ) * (2 * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + r.val.im ^ 2)))) =
      (fun r : Root (symmCompletedL χ) => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + r.val.im ^ 2)) := by ext r; ring
  have hsum : (1 / 2 : ℝ) * ((logDeriv (symmCompletedL χ) (σ : ℂ)).re + (logDeriv (symmCompletedL χ) (σ : ℂ)).re) =
      (logDeriv (symmCompletedL χ) (σ : ℂ)).re := by ring
  rwa [hfn, hsum] at h2

/-! ### 3. Elementary log and digamma numerical bounds -/

/-- `2 * (u + u ^ 3 / 3) ≤ Real.log ((1 + u) / (1 - u))` for `0 ≤ u < 1`. -/
lemma log_one_add_div_one_sub_ge_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3) ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ t : ℝ, 0 < t → t < 1 →
      HasDerivAt f (2 / (1 - t ^ 2) - 2 * (1 + t ^ 2)) t := by
    intro t ht0 ht1
    have h1t : 1 - t ≠ 0 := by linarith
    have h1pt : 1 + t ≠ 0 := by linarith
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
        (2 / (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        ((hasDerivAt_id' t).neg.const_add 1).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp [sub_eq_add_neg])
      have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
          ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
        h1.div h2 h1t
      have hlog := hq.log (div_pos (by linarith) (by linarith)).ne'
      refine hlog.congr_deriv ?_
      field_simp [h1t, h1pt, h1t2]; ring
    have hd2 : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3)) (2 * (1 + t ^ 2)) t := by
      have hx3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
        simpa [show (3 : ℝ) * t ^ 2 / 3 = t ^ 2 by ring] using (hasDerivAt_pow 3 t).div_const 3
      exact ((hasDerivAt_id' t).add hx3).const_mul 2
    exact hd1.sub hd2
  have hmono : MonotoneOn f (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.log ?_ (fun t ht => ?_)
      · exact (continuousOn_const.add continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) (fun t ht => by linarith [ht.2])
      · exact (div_pos (by linarith [ht.1]) (by linarith [ht.2])).ne'
    · intro t ht
      rw [interior_Icc] at ht
      exact (hf_deriv t ht.1 (lt_trans ht.2 hu1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t ht.1 (lt_trans ht.2 hu1)).deriv]
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_trans ht.2 hu1]
      rw [sub_nonneg, le_div_iff₀ hpos]
      nlinarith [sq_nonneg (t ^ 2)]
  have hle : f 0 ≤ f u := hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  dsimp only [f] at hle hf0
  linarith

lemma log_pi_gt : (11447 / 10000 : ℝ) ≤ Real.log Real.pi := by
  have hpi : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have h1 : Real.log (314159 / 100000 : ℝ) ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) hpi.le
  have h2 : Real.log (314159 / 100000 : ℝ) =
      Real.log 2 + Real.log ((1 + 1 / 9) / (1 - 1 / 9)) +
      Real.log ((1 + 64159 / 564159) / (1 - 64159 / 564159)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h3 := log_one_add_div_one_sub_ge_cubic (u := 1 / 9) (by norm_num) (by norm_num)
  have h4 := log_one_add_div_one_sub_ge_cubic (u := 64159 / 564159) (by norm_num) (by norm_num)
  have h3' : (22313 / 100000 : ℝ) ≤ Real.log ((1 + 1 / 9) / (1 - 1 / 9)) := by
    have : (22313 / 100000 : ℝ) ≤ 2 * (1 / 9 + (1 / 9) ^ 3 / 3) := by norm_num
    linarith
  have h4' : (22843 / 100000 : ℝ) ≤ Real.log ((1 + 64159 / 564159) / (1 - 64159 / 564159)) := by
    have : (22843 / 100000 : ℝ) ≤ 2 * (64159 / 564159 + (64159 / 564159) ^ 3 / 3) := by norm_num
    linarith
  have hlog2 := Real.log_two_gt_d9
  linarith

/-- Monotonicity of `(logDeriv Complex.Gamma (x : ℂ)).re` on `[1/2, ∞)`. -/
lemma logDeriv_Gamma_re_mono {x y : ℝ} (hx : 1 / 2 ≤ x) (hxy : x ≤ y) :
    (logDeriv Complex.Gamma (x : ℂ)).re ≤ (logDeriv Complex.Gamma (y : ℂ)).re := by
  have hy : 1 / 2 ≤ y := le_trans hx hxy
  have hx_s := (digamma_series (z := (x : ℂ)) (by simpa using hx)).1
  have hy_s := (digamma_series (z := (y : ℂ)) (by simpa using hy)).1
  have hsub := hy_s.sub hx_s
  have hre : HasSum (fun n : ℕ => (((1 + (n : ℂ))⁻¹ - ((y : ℂ) + n)⁻¹) -
      ((1 + (n : ℂ))⁻¹ - ((x : ℂ) + n)⁻¹)).re)
      ((logDeriv Complex.Gamma (y : ℂ) - logDeriv Complex.Gamma 1) -
       (logDeriv Complex.Gamma (x : ℂ) - logDeriv Complex.Gamma 1)).re :=
    Complex.reCLM.hasSum hsub
  have hnn : 0 ≤ ((logDeriv Complex.Gamma (y : ℂ) - logDeriv Complex.Gamma 1) -
      (logDeriv Complex.Gamma (x : ℂ) - logDeriv Complex.Gamma 1)).re := by
    rw [← hre.tsum_eq]
    refine tsum_nonneg (fun n => ?_)
    have hterm : (((1 + (n : ℂ))⁻¹ - ((y : ℂ) + n)⁻¹) -
        ((1 + (n : ℂ))⁻¹ - ((x : ℂ) + n)⁻¹)).re = (x + n)⁻¹ - (y + n)⁻¹ := by
      simp only [sub_sub_sub_cancel_left]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_add,
        ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.ofReal_re]
    rw [hterm, sub_nonneg]
    exact inv_anti₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  simp only [Complex.sub_re] at hnn
  linarith

/-- Telescoping identity: `(logDeriv Complex.Gamma (N : ℂ) - logDeriv Complex.Gamma 1).re = ∑ k ∈ range (N - 1), 1 / (k + 1)`. -/
lemma logDeriv_Gamma_nat_sub_one (N : ℕ) (hN : 1 ≤ N) :
    (logDeriv Complex.Gamma (N : ℂ)).re - (logDeriv Complex.Gamma 1).re =
      ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k : ℝ) + 1) := by
  have hN12 : (1 / 2 : ℝ) ≤ ((N : ℂ)).re := by
    simp only [Complex.natCast_re]
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith
  have hs := Complex.reCLM.hasSum (digamma_series (z := (N : ℂ)) hN12).1
  simp only [Complex.reCLM_apply] at hs
  have hterm : ∀ n : ℕ, (((1 + (n : ℂ))⁻¹ - ((N : ℂ) + n)⁻¹)).re =
      (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + (N : ℝ)) := by
    intro n
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      ← Complex.ofReal_sub, Complex.ofReal_re]
    ring
  simp_rw [hterm] at hs
  rw [Complex.sub_re] at hs
  have hpart : ∀ M : ℕ, N - 1 ≤ M →
      ∑ n ∈ Finset.range M, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + (N : ℝ))) =
        (∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k : ℝ) + 1)) -
        (∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((M : ℝ) + (k : ℝ) + 1)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
        rw [Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub hN, Nat.cast_one]; ring
        congr 1; linarith
    | succ m hm ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1) =
            (∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) -
            (1 : ℝ) / ((m : ℝ) + 1) + (1 : ℝ) / ((m : ℝ) + (N : ℝ)) := by
          have h1 := Finset.sum_range_succ (f := fun k => (1 : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) (N - 1)
          have h2 := Finset.sum_range_succ' (f := fun k => (1 : ℝ) / ((m : ℝ) + (k : ℝ) + 1)) (N - 1)
          have hshift : ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1) =
              ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((m : ℝ) + (((k + 1 : ℕ) : ℝ)) + 1) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            push_cast; ring
          have hlast : (1 : ℝ) / ((m : ℝ) + ((N - 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / ((m : ℝ) + (N : ℝ)) := by
            have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by rw [Nat.cast_sub hN, Nat.cast_one]; ring
            congr 1; linarith
          simp only [Nat.cast_zero, add_zero] at h2
          linarith
        linarith
  have htend_tail : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((M : ℝ) + (k : ℝ) + 1))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range (N - 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ (fun k _ => ?_)
    have h1 : Tendsto (fun M : ℕ => (M : ℝ) + (k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp h1
  have htend_lhs : Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.range M, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + (N : ℝ))))
      atTop (𝓝 ((logDeriv Complex.Gamma (N : ℂ)).re - (logDeriv Complex.Gamma 1).re)) :=
    hs.tendsto_sum_nat
  have htend_rhs : Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.range M, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + (N : ℝ))))
      atTop (𝓝 (∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k : ℝ) + 1))) := by
    have hsub := (tendsto_const_nhds (x := ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k : ℝ) + 1))).sub htend_tail
    rw [sub_zero] at hsub
    exact hsub.congr' (eventually_atTop.mpr ⟨N - 1, fun M hM => (hpart M hM).symm⟩)
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- `(logDeriv Complex.Gamma (N : ℂ)).re ≤ Real.log N` for any `N ≥ 1`, by MVT on `[N, N + 1]`. -/
lemma logDeriv_Gamma_nat_re_le_log (N : ℕ) (hN : 1 ≤ N) :
    (logDeriv Complex.Gamma (N : ℂ)).re ≤ Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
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
  have hcont : ContinuousOn (fun t : ℝ => Real.log (Real.Gamma t)) (Icc (N : ℝ) ((N : ℝ) + 1)) :=
    fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioo (N : ℝ) ((N : ℝ) + 1),
      HasDerivAt (fun t : ℝ => Real.log (Real.Gamma t))
        (logDeriv Complex.Gamma (x : ℂ)).re x :=
    fun x hx => hderiv x (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => Real.log (Real.Gamma t)) (fun x => (logDeriv Complex.Gamma (x : ℂ)).re)
    (by linarith : (N : ℝ) < (N : ℝ) + 1) hcont hdiff
  have hslope_eq : (Real.log (Real.Gamma ((N : ℝ) + 1)) - Real.log (Real.Gamma (N : ℝ))) /
      (((N : ℝ) + 1) - (N : ℝ)) = Real.log (N : ℝ) := by
    rw [Real.Gamma_add_one hNpos.ne', Real.log_mul hNpos.ne' (Real.Gamma_pos_of_pos hNpos).ne']
    ring
  rw [hslope_eq] at hslope
  have hmono := logDeriv_Gamma_re_mono (x := (N : ℝ)) (y := c)
    (by linarith [show (1 : ℝ) ≤ (N : ℝ) from Nat.one_le_cast.mpr hN]) hc.1.le
  rw [Complex.ofReal_natCast] at hmono
  linarith

lemma harmonicBin_le (d N : ℕ) (hN : N ≤ 2 ^ d) :
    (sumBinFuel (fun k => 1000000 / (k + 1)) d 0 N : ℝ) / 1000000 ≤
      ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
  rw [sumBinFuel_zero_eq_range _ d N hN, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos, one_mul]
  have hnat : 1000000 / (k + 1) * (k + 1) ≤ 1000000 := Nat.div_mul_le_self 1000000 (k + 1)
  have hreal : ((1000000 / (k + 1) * (k + 1) : ℕ) : ℝ) ≤ (1000000 : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

set_option maxRecDepth 4096 in
lemma logDeriv_Gamma_one_re_le : (logDeriv Complex.Gamma 1).re ≤ -(5762 / 10000 : ℝ) := by
  have htel := logDeriv_Gamma_nat_sub_one 1024 (by norm_num)
  have hmvt := logDeriv_Gamma_nat_re_le_log 1024 (by norm_num)
  have hH : (7507741 : ℝ) / 1000000 ≤ ∑ k ∈ Finset.range 1023, (1 : ℝ) / ((k : ℝ) + 1) := by
    have hcert : sumBinFuel (fun k => 1000000 / (k + 1)) 10 0 1023 = 7507741 := by decide
    have := harmonicBin_le 10 1023 (by norm_num)
    rw [hcert] at this
    simpa using this
  have hlog1024 : Real.log ((1024 : ℕ) : ℝ) = 10 * Real.log 2 := by
    rw [show ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_lt_d9
  have h1023 : (1024 - 1 : ℕ) = 1023 := rfl
  rw [h1023] at htel
  rw [← htel] at hH
  rw [hlog1024] at hmvt
  have hlog2' : Real.log 2 ≤ 693148 / 1000000 := by linarith [hlog2]
  calc
    (logDeriv Complex.Gamma 1).re
      ≤ (logDeriv Complex.Gamma ((1024 : ℕ) : ℂ)).re - 7507741 / 1000000 := by linarith [hH]
    _ ≤ 10 * Real.log 2 - 7507741 / 1000000 := sub_le_sub_right hmvt _
    _ ≤ 10 * (693148 / 1000000) - 7507741 / 1000000 := by linarith [hlog2']
    _ ≤ -(5762 / 10000) := by norm_num

lemma logDeriv_GammaR_two_eq_gammaBase : logDeriv Complex.Gammaℝ (2 : ℂ) = gammaBase := by
  have hg := (gammaSeries (s := (2 : ℂ)) (by norm_num)).1
  have hfn : gammaCoeff (2 : ℂ) = 0 := funext fun n => by unfold gammaCoeff; simp
  rw [hfn] at hg
  exact sub_eq_zero.mp (hg.unique hasSum_zero)

lemma logDeriv_GammaR_two_re_le :
    (logDeriv Complex.Gammaℝ (2 : ℂ)).re ≤ -(8604 / 10000 : ℝ) := by
  rw [logDeriv_GammaR_two_eq_gammaBase, gammaBase]
  have hre : ((logDeriv Complex.Gamma 1 - Complex.log (Real.pi : ℂ)) / 2).re =
      ((logDeriv Complex.Gamma 1).re - Real.log Real.pi) / 2 := by
    rw [Complex.div_ofNat_re, Complex.sub_re, ← Complex.ofReal_log Real.pi_pos.le, Complex.ofReal_re]
  rw [hre]
  linarith [logDeriv_Gamma_one_re_le, log_pi_gt]

lemma digamma710Bin_le (d N : ℕ) (hN : N ≤ 2 ^ d) :
    (sumBinFuel (fun n => 3000000 / ((n + 1) * (10 * n + 7))) d 0 N : ℝ) / 1000000 ≤
      ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 7 / 10) - (1 : ℝ) / ((n : ℝ) + 1)) := by
  rw [sumBinFuel_zero_eq_range _ d N hN, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun n _ => ?_)
  have hdiff : (1 : ℝ) / ((n : ℝ) + 7 / 10) - (1 : ℝ) / ((n : ℝ) + 1) =
      3 / (((n : ℝ) + 1) * (10 * (n : ℝ) + 7)) := by
    have h1 : (n : ℝ) + 7 / 10 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 10 * (n : ℝ) + 7 ≠ 0 := by positivity
    field_simp [h1, h2, h3]; ring
  rw [hdiff]
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * (10 * (n : ℝ) + 7) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  have hnat : 3000000 / ((n + 1) * (10 * n + 7)) * ((n + 1) * (10 * n + 7)) ≤ 3000000 :=
    Nat.div_mul_le_self _ _
  have hreal : ((3000000 / ((n + 1) * (10 * n + 7)) * ((n + 1) * (10 * n + 7)) : ℕ) : ℝ) ≤ 3000000 := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

lemma logDeriv_GammaR_seven_fifths_re_le :
    (logDeriv Complex.Gammaℝ (7 / 5 : ℂ)).re ≤ -(1174 / 1000 : ℝ) := by
  have hs := Complex.reCLM.hasSum (gammaSeries (s := (7 / 5 : ℂ)) (by norm_num)).1
  simp only [Complex.reCLM_apply] at hs
  have hterm : ∀ n : ℕ, (gammaCoeff (7 / 5 : ℂ) n).re =
      (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 7 / 10)) := by
    intro n
    simp only [gammaCoeff]
    rw [show (2 : ℂ) + 2 * (n : ℂ) = (((2 : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      show (7 / 5 : ℂ) + 2 * (n : ℂ) = (((2 : ℝ) * ((n : ℝ) + 7 / 10) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.ofReal_re]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 7 / 10 ≠ 0 := by positivity
    field_simp [h1, h2]
  simp_rw [hterm] at hs
  have hneg := hs.neg
  have hnn_term : ∀ n : ℕ, 0 ≤ -((1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 7 / 10))) := by
    intro n
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((n : ℝ) + 7 / 10) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hpart_le : ∑ n ∈ Finset.range 20, -((1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 7 / 10))) ≤
      -(logDeriv Complex.Gammaℝ (7 / 5 : ℂ) - gammaBase).re := by
    rw [← hneg.tsum_eq]
    exact hneg.summable.sum_le_tsum (Finset.range 20) (fun n _ => hnn_term n)
  have hrewrite : ∑ n ∈ Finset.range 20, -((1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 7 / 10))) =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range 20, ((1 : ℝ) / ((n : ℝ) + 7 / 10) - (1 : ℝ) / ((n : ℝ) + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [hrewrite] at hpart_le
  have hcert : sumBinFuel (fun n => 3000000 / ((n + 1) * (10 * n + 7))) 5 0 20 = 628059 := by decide
  have hsum_ge := digamma710Bin_le 5 20 (by norm_num)
  rw [hcert] at hsum_ge
  have hbase : gammaBase.re ≤ -(8604 / 10000 : ℝ) := by
    rw [← logDeriv_GammaR_two_eq_gammaBase]; exact logDeriv_GammaR_two_re_le
  rw [Complex.sub_re] at hpart_le
  linarith

lemma digamma65Bin_ge (d N : ℕ) (hN : N ≤ 2 ^ d) :
    ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 6 / 5)) ≤
      (sumBinFuel (fun n => let den := (n + 1) * (5 * n + 6); (1000000 + den - 1) / den) d 0 N : ℝ) / 1000000 := by
  rw [sumBinFuel_zero_eq_range _ d N hN, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum (fun n _ => ?_)
  have hdiff : (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 6 / 5) =
      1 / (((n : ℝ) + 1) * (5 * (n : ℝ) + 6)) := by
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 6 / 5 ≠ 0 := by positivity
    have h3 : 5 * (n : ℝ) + 6 ≠ 0 := by positivity
    field_simp [h1, h2, h3]; ring
  rw [hdiff]
  set den : ℕ := (n + 1) * (5 * n + 6)
  have hden_pos : 0 < den := by positivity
  have hden_r : (den : ℝ) = ((n : ℝ) + 1) * (5 * (n : ℝ) + 6) := by push_cast [den]; ring
  rw [← hden_r, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  have hnat : 1000000 ≤ (1000000 + den - 1) / den * den := by
    have h1 : (1000000 + den - 1) / den * den + (1000000 + den - 1) % den = 1000000 + den - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have h2 := Nat.mod_lt (1000000 + den - 1) hden_pos
    omega
  have hreal : (1000000 : ℝ) ≤ (((1000000 + den - 1) / den * den : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

lemma logDeriv_GammaR_twelve_fifths_re_le :
    (logDeriv Complex.Gammaℝ (12 / 5 : ℂ)).re ≤ -(716 / 1000 : ℝ) := by
  have hs := Complex.reCLM.hasSum (gammaSeries (s := (12 / 5 : ℂ)) (by norm_num)).1
  simp only [Complex.reCLM_apply] at hs
  have hterm : ∀ n : ℕ, (gammaCoeff (12 / 5 : ℂ) n).re =
      (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 6 / 5)) := by
    intro n
    simp only [gammaCoeff]
    rw [show (2 : ℂ) + 2 * (n : ℂ) = (((2 : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      show (12 / 5 : ℂ) + 2 * (n : ℂ) = (((2 : ℝ) * ((n : ℝ) + 6 / 5) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.ofReal_re]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 6 / 5 ≠ 0 := by positivity
    field_simp [h1, h2]
  simp_rw [hterm] at hs
  have hsplit := hs.summable.sum_add_tsum_nat_add 20
  rw [hs.tsum_eq] at hsplit
  have htail_le : ∑' k : ℕ, (1 / 2 : ℝ) * ((1 : ℝ) / (((k + 20 : ℕ) : ℝ) + 1) -
      (1 : ℝ) / (((k + 20 : ℕ) : ℝ) + 6 / 5)) ≤ 1 / 200 := by
    have htele : HasSum (fun k : ℕ => (1 / 10 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 20) - (1 : ℝ) / ((k : ℝ) + 21)))
        ((1 / 10 : ℝ) * (1 / 20)) := by
      have h1 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M,
          ((1 : ℝ) / ((k : ℝ) + 20) - (1 : ℝ) / ((k : ℝ) + 21))) atTop (𝓝 (1 / 20 : ℝ)) := by
        have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M,
            ((1 : ℝ) / ((k : ℝ) + 20) - (1 : ℝ) / ((k : ℝ) + 21)) =
            (1 / 20 : ℝ) - (1 : ℝ) / ((M : ℝ) + 20) := by
          intro M; induction M with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart]
        have h0 : Tendsto (fun M : ℕ => (1 : ℝ) / ((M : ℝ) + 20)) atTop (𝓝 0) := by
          have ha : Tendsto (fun M : ℕ => (M : ℝ) + 20) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simp only [one_div]; exact tendsto_inv_atTop_zero.comp ha
        simpa using (tendsto_const_nhds (x := (1 / 20 : ℝ))).sub h0
      have hpos_t : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((k : ℝ) + 20) - (1 : ℝ) / ((k : ℝ) + 21) := fun k => by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      exact (hasSum_iff_tendsto_nat_of_nonneg hpos_t _).mpr h1 |>.mul_left (1 / 10 : ℝ)
    rw [show (1 / 200 : ℝ) = (1 / 10 : ℝ) * (1 / 20) by norm_num, ← htele.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 20).mpr hs.summable) htele.summable
    have hk : ((k + 20 : ℕ) : ℝ) = (k : ℝ) + 20 := by push_cast; ring
    rw [hk]
    have h1 : (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 20 + 1) - (1 : ℝ) / ((k : ℝ) + 20 + 6 / 5)) =
        (1 / 10 : ℝ) / (((k : ℝ) + 21) * ((k : ℝ) + 20 + 6 / 5)) := by
      have ha : (k : ℝ) + 20 + 1 ≠ 0 := by positivity
      have hb : (k : ℝ) + 20 + 6 / 5 ≠ 0 := by positivity
      have hc : (k : ℝ) + 21 ≠ 0 := by positivity
      field_simp [ha, hb, hc]; ring
    have h2 : (1 / 10 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 20) - (1 : ℝ) / ((k : ℝ) + 21)) =
        (1 / 10 : ℝ) / (((k : ℝ) + 20) * ((k : ℝ) + 21)) := by
      have ha : (k : ℝ) + 20 ≠ 0 := by positivity
      have hb : (k : ℝ) + 21 ≠ 0 := by positivity
      field_simp [ha, hb]; ring
    rw [h1, h2]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hcert : sumBinFuel (fun n => let d := (n + 1) * (5 * n + 6); (1000000 + d - 1) / d) 5 0 20 = 278480 := by decide
  have hsum_le := digamma65Bin_ge 5 20 (by norm_num)
  rw [hcert] at hsum_le
  have hpart_eq : ∑ n ∈ Finset.range 20, (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 6 / 5)) =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range 20, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 6 / 5)) := by
    rw [Finset.mul_sum]
  have hbase : gammaBase.re ≤ -(8604 / 10000 : ℝ) := by
    rw [← logDeriv_GammaR_two_eq_gammaBase]; exact logDeriv_GammaR_two_re_le
  rw [Complex.sub_re] at hsplit
  linarith

/-! ### 4. Lower and upper bounds on `(LSeries ↗Λ 2).re` -/

def stripFactor (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => if p ∣ m then stripFactor p k (m / p) else m

lemma stripFactor_eq_one_imp {p : ℕ} :
    ∀ k m : ℕ, stripFactor p k m = 1 → ∃ e : ℕ, m = p ^ e := by
  intro k
  induction k with
  | zero => intro m hm; exact ⟨0, by simpa [stripFactor] using hm⟩
  | succ k ih =>
      intro m hm
      unfold stripFactor at hm
      split_ifs at hm with hd
      · obtain ⟨e, he⟩ := ih (m / p) hm
        refine ⟨e + 1, ?_⟩
        rw [pow_succ', ← he, Nat.mul_div_cancel' hd]
      · exact ⟨0, by simpa using hm⟩

def minDivFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel + 1, d, n =>
      if d * d > n then n
      else if d ∣ n then d
      else minDivFuel fuel (d + 1) n

lemma minDivFuel_prime : ∀ (fuel d n : ℕ), 2 ≤ d → d ≤ n →
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
    (minDivFuel fuel d n = n → d + fuel > n ∨ (d + fuel) * (d + fuel) > n) →
    Nat.Prime (minDivFuel fuel d n) := by
  intro fuel
  induction fuel with
  | zero =>
      intro d n hd hdn hno hbig
      simp only [minDivFuel, add_zero] at hbig ⊢
      refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hmn hmd => ?_⟩
      by_cases hmd' : m < d
      · exact hno m hm2 hmd' hmd
      · have hq : n / m ∣ n := Nat.div_dvd_of_dvd hmd
        have hq2 : 2 ≤ n / m := by
          have : m * (n / m) = n := Nat.mul_div_cancel' hmd
          by_contra hlt; push Not at hlt
          interval_cases (n / m) <;> omega
        have hqd : n / m < d := by
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmd
          rcases hbig trivial with h1 | h2
          · omega
          · nlinarith
        exact hno (n / m) hq2 hqd hq
  | succ fuel ih =>
      intro d n hd hdn hno hbig
      unfold minDivFuel
      split_ifs with hgt hdvd
      · refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hmn hmd => ?_⟩
        by_cases hmd' : m < d
        · exact hno m hm2 hmd' hmd
        · have hq : n / m ∣ n := Nat.div_dvd_of_dvd hmd
          have hq2 : 2 ≤ n / m := by
            have : m * (n / m) = n := Nat.mul_div_cancel' hmd
            by_contra hlt; push Not at hlt
            interval_cases (n / m) <;> omega
          have hqd : n / m < d := by
            have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmd
            nlinarith
          exact hno (n / m) hq2 hqd hq
      · refine Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hmd hmd' => ?_⟩
        exact hno m hm2 hmd (dvd_trans hmd' hdvd)
      · have hd1 : d + 1 ≤ n := by
          by_contra hlt; push Not at hlt
          have : d = n := by omega
          subst this; exact hdvd dvd_rfl
        refine ih (d + 1) n (by omega) hd1 (fun k hk2 hkd => ?_) (fun heq => ?_)
        · by_cases hkd' : k < d
          · exact hno k hk2 hkd'
          · have : k = d := by omega
            subst this; exact hdvd
        · have heq' : minDivFuel (fuel + 1) d n = n := by
            unfold minDivFuel; simp [hgt, hdvd, heq]
          rcases hbig heq' with h1 | h2
          · left; omega
          · right; have : d + 1 + fuel = d + (fuel + 1) := by omega
            rw [this]; exact h2

def log2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => if m < 2 then 0 else 1 + log2Fuel k (m / 2)

lemma pow_log2Fuel_le : ∀ (k m : ℕ), 1 ≤ m → 2 ^ log2Fuel k m ≤ m := by
  intro k
  induction k with
  | zero => intro m hm; simpa [log2Fuel] using hm
  | succ k ih =>
      intro m hm
      unfold log2Fuel
      split_ifs with hlt
      · simpa using hm
      · have hm2 : 1 ≤ m / 2 := by omega
        have h1 := ih (m / 2) hm2
        rw [add_comm, pow_succ']
        omega

def ppBase (n : ℕ) : ℕ :=
  if n < 2 then 0
  else if 701 < n then 0
  else
    let p := minDivFuel 28 2 n
    if stripFactor p 10 n = 1 then p else 0

lemma ppBase_vonMangoldt (n : ℕ) (h : ppBase n ≠ 0) :
    ArithmeticFunction.vonMangoldt n = Real.log (ppBase n : ℝ) ∧ Nat.Prime (ppBase n) ∧ 2 ≤ n := by
  unfold ppBase at h ⊢
  have hn2 : ¬ n < 2 := by intro hlt; simp [hlt] at h
  have hn701 : ¬ 701 < n := by intro hgt; simp [hn2, hgt] at h
  simp only [hn2, hn701, ↓reduceIte] at h ⊢
  set p := minDivFuel 28 2 n
  have hst : stripFactor p 10 n = 1 := by
    by_contra hne; simp [hne] at h
  simp only [hst, ↓reduceIte]
  have hp : p.Prime := minDivFuel_prime 28 2 n (by norm_num) (by omega)
    (fun k hk2 hlt => by omega) (fun _ => Or.inr (by omega))
  obtain ⟨e, he⟩ := stripFactor_eq_one_imp 10 n hst
  have he_pos : e ≠ 0 := by
    intro h0; subst h0; simp at he; omega
  rw [he, ArithmeticFunction.vonMangoldt_apply_pow he_pos, ArithmeticFunction.vonMangoldt_apply_prime hp]
  exact ⟨rfl, hp, by omega⟩

def termNatS2 (n : ℕ) : ℕ :=
  let p := ppBase n
  if p = 0 then 0
  else
    let b := log2Fuel 10 p
    let pow2 := 2 ^ b
    let d := p - pow2
    let s := p + pow2
    let logLoScaled :=
      b * 693147 + (2000000 * d) / s + (2000000 * d * d * d) / (3 * s * s * s)
    logLoScaled / (n * n)

lemma termNatS2_le (n : ℕ) :
    (termNatS2 n : ℝ) / 1000000 ≤ ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2) := by
  unfold termNatS2
  dsimp only
  split_ifs with hp0
  · simp only [Nat.cast_zero, zero_div]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  · obtain ⟨hvm, hp_prime, hn2⟩ := ppBase_vonMangoldt n hp0
    set p := ppBase n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [hvm]
    set b := log2Fuel 10 p
    set pow2 := 2 ^ b
    have hpow2_pos : 0 < pow2 := by positivity
    have hpow2_le : pow2 ≤ p := pow_log2Fuel_le 10 p hp_prime.one_le
    set d := p - pow2
    set s := p + pow2
    have hd_r : (d : ℝ) = (p : ℝ) - (pow2 : ℝ) := Nat.cast_sub hpow2_le
    have hs_r : (s : ℝ) = (p : ℝ) + (pow2 : ℝ) := by push_cast [s]; rfl
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    set u : ℝ := (d : ℝ) / (s : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by
      rw [div_lt_one hs_pos, hd_r, hs_r]; linarith [show (0 : ℝ) < (pow2 : ℝ) by positivity]
    have hlog_p : Real.log (p : ℝ) = (b : ℝ) * Real.log 2 + Real.log ((1 + u) / (1 - u)) := by
      have hratio : (1 + u) / (1 - u) = (p : ℝ) / (pow2 : ℝ) := by
        dsimp only [u]; rw [hd_r, hs_r]
        have hp2 : (pow2 : ℝ) ≠ 0 := by positivity
        have hs0 : (p : ℝ) + (pow2 : ℝ) ≠ 0 := by positivity
        field_simp [hp2, hs0]; ring
      rw [hratio, Real.log_div (by positivity) (by positivity)]
      have hlp2 : Real.log (pow2 : ℝ) = (b : ℝ) * Real.log 2 := by
        have : (pow2 : ℝ) = (2 : ℝ) ^ b := by push_cast [pow2]; rfl
        rw [this, Real.log_pow]
      linarith
    have hlog_ge : ((b * 693147 + (2000000 * d) / s + (2000000 * d * d * d) / (3 * s * s * s) : ℕ) : ℝ) / 1000000 ≤
        Real.log (p : ℝ) := by
      have h1 : (b : ℝ) * (693147 / 1000000) ≤ (b : ℝ) * Real.log 2 := by
        have h2 := Real.log_two_gt_d9
        nlinarith [Nat.cast_nonneg (α := ℝ) b]
      have h2 : (((2000000 * d) / s : ℕ) : ℝ) / 1000000 ≤ 2 * u := by
        dsimp only [u]
        rw [show 2 * ((d : ℝ) / (s : ℝ)) = (2 * (d : ℝ)) / (s : ℝ) by ring]
        rw [div_le_div_iff₀ (by norm_num) hs_pos]
        have hnat := Nat.div_mul_le_self (2000000 * d) s
        have hreal : ((((2000000 * d) / s * s : ℕ) : ℝ)) ≤ ((2000000 * d : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hreal
        linarith
      have h3 : (((2000000 * d * d * d) / (3 * s * s * s) : ℕ) : ℝ) / 1000000 ≤ 2 * (u ^ 3 / 3) := by
        dsimp only [u]
        have hden_pos : (0 : ℝ) < 3 * (s : ℝ) ^ 3 := by positivity
        rw [show 2 * (((d : ℝ) / (s : ℝ)) ^ 3 / 3) = (2 * (d : ℝ) ^ 3) / (3 * (s : ℝ) ^ 3) by ring]
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        have hnat := Nat.div_mul_le_self (2000000 * d * d * d) (3 * s * s * s)
        have hreal : ((((2000000 * d * d * d) / (3 * s * s * s) * (3 * s * s * s) : ℕ) : ℝ)) ≤
            ((2000000 * d * d * d : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hreal
        nlinarith
      have hcub := log_one_add_div_one_sub_ge_cubic hu0 hu1
      push_cast
      linarith
    set Lval := b * 693147 + (2000000 * d) / s + (2000000 * d * d * d) / (3 * s * s * s)
    have hdiv_n2 : ((Lval / (n * n) : ℕ) : ℝ) ≤ (Lval : ℝ) / ((n : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hnat := Nat.div_mul_le_self Lval (n * n)
      have hreal : (((Lval / (n * n) * (n * n) : ℕ) : ℝ)) ≤ (Lval : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      nlinarith
    calc
      ((Lval / (n * n) : ℕ) : ℝ) / 1000000
        ≤ ((Lval : ℝ) / ((n : ℝ) ^ 2)) / 1000000 := div_le_div_of_nonneg_right hdiv_n2 (by norm_num)
      _ = ((Lval : ℝ) / 1000000) / ((n : ℝ) ^ 2) := by ring
      _ ≤ Real.log (p : ℝ) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right hlog_ge (sq_nonneg _)

set_option maxRecDepth 4096 in
lemma LSeries_vonMangoldt_two_ge :
    (5684 / 10000 : ℝ) ≤ (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re := by
  have hs : LSeriesSummable ↗ArithmeticFunction.vonMangoldt (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hre := Complex.reCLM.hasSum hs.hasSum
  simp only [Complex.reCLM_apply] at hre
  have hterm : ∀ n : ℕ, (LSeries.term ↗ArithmeticFunction.vonMangoldt (2 : ℂ) n).re =
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2) := by
    intro n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn; simp
    · rw [show ((n : ℂ) ^ (2 : ℂ)) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by
          rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl,
        ← Complex.ofReal_div, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hpart : ∑ n ∈ Finset.range 701, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2) ≤
      (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re := by
    rw [LSeries, ← hre.tsum_eq]
    exact hre.summable.sum_le_tsum (Finset.range 701)
      (fun n _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))
  have hsum_ge : (sumBinFuel termNatS2 10 0 701 : ℝ) / 1000000 ≤
      ∑ n ∈ Finset.range 701, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ 2) := by
    rw [sumBinFuel_zero_eq_range _ 10 701 (by norm_num), Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun n _ => termNatS2_le n)
  have hcert : sumBinFuel termNatS2 10 0 701 = 568429 := by decide
  rw [hcert] at hsum_ge
  linarith

lemma LSeries_vonMangoldt_two_le :
    (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re ≤ (65 / 100 : ℝ) := by
  have h := LSeries_vonMangoldt_le_of_gt_one (σ := 2) (by norm_num)
  have hg := logDeriv_GammaR_two_re_le
  norm_num at h
  linarith

lemma LSeries_vonMangoldt_two_norm_le :
    ‖LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)‖ ≤ (65 / 100 : ℝ) := by
  have hs : LSeriesSummable ↗ArithmeticFunction.vonMangoldt (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have him : (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).im = 0 := by
    have h := Complex.imCLM.hasSum hs.hasSum
    simp only [Complex.imCLM_apply] at h
    have hz : ∀ n : ℕ, (LSeries.term ↗ArithmeticFunction.vonMangoldt (2 : ℂ) n).im = 0 := by
      intro n; simp only [LSeries.term]; split_ifs
      · simp
      · rw [show ((n : ℂ) ^ (2 : ℂ)) = (((n : ℝ) ^ 2 : ℝ) : ℂ) by
            rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl,
          ← Complex.ofReal_div, Complex.ofReal_im]
    simp_rw [hz] at h
    exact h.unique hasSum_zero
  have hnn : 0 ≤ (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re := by
    linarith [LSeries_vonMangoldt_two_ge]
  have hnorm : ‖LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)‖ =
      (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re := by
    have heq : LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ) =
        (((LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (by simpa using him)
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hnorm]
  exact LSeries_vonMangoldt_two_le

/-! ### 5. Main zero-sum bounds for `xiZeta` and `symmCompletedL` -/

lemma tsum_inv_rho_xiZeta_le :
    (∑' r : Root xiZeta, 1 / ‖r.val * (r.val + 1)‖) ≤ (4999 / 100000 : ℝ) := by
  have hsum := hasSum_xiZeta_of_gt_one (σ := 2) (by norm_num)
  have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have h2sub : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [h2c] at hsum
  simp_rw [h2sub] at hsum
  have hxi2 : (logDeriv xiZeta (2 : ℂ)).re ≤ (712 / 10000 : ℝ) := by
    have hld := logDeriv_xiZeta_eq (σ := 2) (by norm_num)
    rw [h2c] at hld
    rw [hld]
    have hre : (1 / (2 : ℂ) + 1 / ((2 : ℂ) - 1) + logDeriv Complex.Gammaℝ (2 : ℂ) -
        LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re =
        3 / 2 + (logDeriv Complex.Gammaℝ (2 : ℂ)).re -
        (LSeries ↗ArithmeticFunction.vonMangoldt (2 : ℂ)).re := by
      simp [Complex.sub_re, Complex.add_re]; norm_num
    rw [hre]
    linarith [logDeriv_GammaR_two_re_le, LSeries_vonMangoldt_two_ge]
  have hterm_le : ∀ r : Root xiZeta,
      1 / ‖r.val * (r.val + 1)‖ ≤
        (702 / 1000 : ℝ) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + r.val.im ^ 2)) := by
    intro r
    have hre : r.val.re = 1 / 2 := xiZeta_zero_re r.zero
    have hsingle : (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + r.val.im ^ 2) ≤
        (logDeriv xiZeta (2 : ℂ)).re := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.le_tsum r (fun j _ => by positivity)
    have h18 : 37 / 2 ≤ r.val.im ^ 2 := by
      have hle : (3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + r.val.im ^ 2) ≤ 712 / 10000 :=
        hsingle.trans hxi2
      rw [div_le_iff₀ (by positivity)] at hle
      nlinarith
    exact inv_norm_rho_le_two_of_ge hre h18
  have hsummable : Summable (fun r : Root xiZeta => 1 / ‖r.val * (r.val + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le (hsum.summable.mul_left _)
  calc
    (∑' r : Root xiZeta, 1 / ‖r.val * (r.val + 1)‖)
      ≤ ∑' r : Root xiZeta, (702 / 1000 : ℝ) * ((3 / 2 : ℝ) / ((3 / 2 : ℝ) ^ 2 + r.val.im ^ 2)) :=
        hsummable.tsum_le_tsum hterm_le (hsum.summable.mul_left _)
    _ = (702 / 1000 : ℝ) * (logDeriv xiZeta (2 : ℂ)).re := by
        rw [tsum_mul_left, hsum.tsum_eq]
    _ ≤ (702 / 1000 : ℝ) * (712 / 10000) := by nlinarith
    _ ≤ 4999 / 100000 := by norm_num

lemma tsum_inv_rho_symmCompletedL_le {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    (∑' r : Root (symmCompletedL χ), 1 / ‖r.val * (r.val + 1)‖) ≤
      (3 / 5 : ℝ) * Real.log (p : ℝ) + 159 / 100 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsum := hasSum_symmCompletedL_of_gt_one hχ (σ := 7 / 5) (by norm_num)
  have h75c : ((7 / 5 : ℝ) : ℂ) = (7 / 5 : ℂ) := by norm_num
  have h75sub : (7 / 5 : ℝ) - 1 / 2 = 9 / 10 := by norm_num
  rw [h75c] at hsum
  simp_rw [h75sub] at hsum
  have hre_le : (logDeriv (symmCompletedL χ) (7 / 5 : ℂ)).re ≤
      (1 / 2 : ℝ) * Real.log (p : ℝ) + 1325 / 1000 := by
    have hld := logDeriv_symmCompletedL_eq hχ (σ := 7 / 5) (by norm_num)
    rw [h75c] at hld
    rw [hld]
    have hlogp : (Complex.log (p : ℂ) / 2).re = (1 / 2 : ℝ) * Real.log (p : ℝ) := by
      rw [Complex.div_ofNat_re, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.ofReal_re]; ring
    have hgam_le : (logDeriv χ.gammaFactor (7 / 5 : ℂ)).re ≤ -(716 / 1000 : ℝ) := by
      rcases χ.even_or_odd with he | ho
      · rw [show χ.gammaFactor = Complex.Gammaℝ from funext he.gammaFactor_def]
        linarith [logDeriv_GammaR_seven_fifths_re_le]
      · rw [show χ.gammaFactor = fun s => Complex.Gammaℝ (s + 1) from funext ho.gammaFactor_def]
        have hld' : logDeriv (fun s : ℂ => Complex.Gammaℝ (s + 1)) (7 / 5 : ℂ) =
            logDeriv Complex.Gammaℝ (12 / 5 : ℂ) := by
          have hd : deriv (fun s : ℂ => Complex.Gammaℝ (s + 1)) (7 / 5 : ℂ) =
              deriv Complex.Gammaℝ ((7 / 5 : ℂ) + 1) := by
            simpa using deriv_comp_add_const Complex.Gammaℝ (1 : ℂ) (7 / 5 : ℂ)
          simp only [logDeriv_apply, hd, show (7 / 5 : ℂ) + 1 = 12 / 5 by norm_num]
        rw [hld']
        exact logDeriv_GammaR_twelve_fifths_re_le
    have hL_le : -(LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (7 / 5 : ℂ)).re ≤
        (LSeries ↗ArithmeticFunction.vonMangoldt (7 / 5 : ℂ)).re := by
      have hs2 : LSeriesSummable ↗ArithmeticFunction.vonMangoldt (7 / 5 : ℂ) :=
        ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
      have hs1 : LSeriesSummable (↗χ * ↗ArithmeticFunction.vonMangoldt) (7 / 5 : ℂ) := by
        refine Summable.of_norm_bounded hs2.norm (fun n => ?_)
        by_cases hn : n = 0
        · simp [hn]
        · simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul]
          have hχ1 : ‖χ n‖ ≤ 1 := by
            by_cases hu : IsUnit (n : ZMod p)
            · obtain ⟨u, hu'⟩ := hu
              have hpow : χ (u : ZMod p) ^ Fintype.card (ZMod p)ˣ = 1 := by
                rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
              have hnp : ‖χ (u : ZMod p)‖ ^ Fintype.card (ZMod p)ˣ = 1 := by
                rw [← norm_pow, hpow, norm_one]
              have h1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnp
              rw [← hu', h1]
            · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
          gcongr
          simpa using mul_le_of_le_one_left (norm_nonneg (ArithmeticFunction.vonMangoldt n : ℂ)) hχ1
      have h1 := (Complex.reCLM.hasSum hs1.hasSum).neg
      have h2 := Complex.reCLM.hasSum hs2.hasSum
      simp only [Complex.reCLM_apply] at h1 h2
      rw [LSeries, LSeries, ← h1.tsum_eq, ← h2.tsum_eq]
      refine h1.summable.tsum_le_tsum (fun n => ?_) h2.summable
      simp only [LSeries.term]
      split_ifs with hn
      · simp
      · have hχ1 : ‖χ n‖ ≤ 1 := by
          by_cases hu : IsUnit (n : ZMod p)
          · obtain ⟨u, hu'⟩ := hu
            have hpow : χ (u : ZMod p) ^ Fintype.card (ZMod p)ˣ = 1 := by
              rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
            have hnp : ‖χ (u : ZMod p)‖ ^ Fintype.card (ZMod p)ˣ = 1 := by
              rw [← norm_pow, hpow, norm_one]
            have h1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnp
            rw [← hu', h1]
          · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
        have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (7 / 5 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
        have hcpow : ((n : ℂ) ^ (7 / 5 : ℂ)) = (((n : ℝ) ^ (7 / 5 : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, show (7 / 5 : ℂ) = ((7 / 5 : ℝ) : ℂ) by norm_num,
            ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
        have hre2 : ((((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ (7 / 5 : ℂ))).re =
            ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (7 / 5 : ℝ) := by
          rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]
        rw [hre2]
        calc
          -(↑(χ ↑n) * ↑(ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (7 / 5 : ℂ)).re
            ≤ ‖(χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) / (n : ℂ) ^ (7 / 5 : ℂ)‖ := by
                have := neg_le_abs (χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (7 / 5 : ℂ)).re
                exact this.trans (Complex.abs_re_le_norm _)
          _ = ‖χ n‖ * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (7 / 5 : ℝ) := by
                rw [norm_div, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
                  hcpow, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]
          _ ≤ 1 * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (7 / 5 : ℝ) := by
                gcongr
          _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (7 / 5 : ℝ) := by ring
    have hzeta75 : (LSeries ↗ArithmeticFunction.vonMangoldt (7 / 5 : ℂ)).re ≤ 2041 / 1000 := by
      have h := LSeries_vonMangoldt_le_of_gt_one (σ := 7 / 5) (by norm_num)
      rw [h75c] at h
      have hg := logDeriv_GammaR_seven_fifths_re_le
      norm_num at h
      linarith
    simp only [Complex.sub_re, Complex.add_re, hlogp]
    linarith
  have hterm_le : ∀ r : Root (symmCompletedL χ),
      1 / ‖r.val * (r.val + 1)‖ ≤
        (6 / 5 : ℝ) * ((9 / 10 : ℝ) / ((9 / 10 : ℝ) ^ 2 + r.val.im ^ 2)) :=
    fun r => inv_norm_rho_le_seven_fifths (symmCompletedL_zero_re hχ r.zero)
  have hsummable : Summable (fun r : Root (symmCompletedL χ) => 1 / ‖r.val * (r.val + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le (hsum.summable.mul_left _)
  calc
    (∑' r : Root (symmCompletedL χ), 1 / ‖r.val * (r.val + 1)‖)
      ≤ ∑' r : Root (symmCompletedL χ), (6 / 5 : ℝ) * ((9 / 10 : ℝ) / ((9 / 10 : ℝ) ^ 2 + r.val.im ^ 2)) :=
        hsummable.tsum_le_tsum hterm_le (hsum.summable.mul_left _)
    _ = (6 / 5 : ℝ) * (logDeriv (symmCompletedL χ) (7 / 5 : ℂ)).re := by
        rw [tsum_mul_left, hsum.tsum_eq]
    _ ≤ (6 / 5 : ℝ) * ((1 / 2 : ℝ) * Real.log (p : ℝ) + 1325 / 1000) := by nlinarith
    _ = (3 / 5 : ℝ) * Real.log (p : ℝ) + 159 / 100 := by ring

end Erdos985

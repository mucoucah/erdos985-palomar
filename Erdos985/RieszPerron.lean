module

public import Mathlib
public import Erdos985.SieveReduction

@[expose] public section

/-!
# Riesz–Cesàro Mellin Inversion (Perron Formula)

Self-contained Mellin inversion for the Cesàro-1 weighted sum
`∑_{1 ≤ n < x} a(n) (1 - n / x)` along any vertical line `Re(s) = σ > 1`,
specialized to `Λ(n)` (via `-logDeriv riemannZeta`) and `χ(n) Λ(n)`
(via `-logDeriv χ.LFunction`).

Adapted from OpenAI's `OAI.NumberTheory.PrimeGaps.MellinSmoothing`.
-/

open Complex Real Set MeasureTheory Filter Topology
open scoped LSeries.notation

namespace Erdos985

/-- The Riesz–Cesàro kernel `(1 - t)_+` on `(0, ∞)`. -/
noncomputable def rieszKernel : ℝ → ℂ := (Ioc 0 1).indicator (fun t => 1 - (t : ℂ))

/-- The Cesàro-1 weighted sum `∑_{1 ≤ n ≤ ⌊x⌋} a(n) (1 - n / x)`. -/
noncomputable def rieszSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n * (1 - (n : ℂ) / (x : ℂ))

lemma hasMellin_rieszKernel {s : ℂ} (hs : 0 < s.re) :
    HasMellin rieszKernel s (1 / (s * (s + 1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0 < s.re + (1 : ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2, h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1 : ℂ)) t -
      (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) = rieszKernel := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [rieszKernel, ht]
  rw [he] at hh
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rwa [heval] at hh

lemma rieszKernel_eq_max {x : ℝ} (hx : 0 < x) :
    rieszKernel x = (max (1 - x) 0 : ℝ) := by
  by_cases hx1 : x ≤ 1
  · simp [rieszKernel, Set.mem_Ioc, hx, hx1]
  · simp [rieszKernel, Set.mem_Ioc, hx, hx1, max_eq_right (by linarith : 1 - x ≤ (0 : ℝ))]

lemma rieszKernel_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun x : ℝ => ((max (1 - x) 0 : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1 - x) 0 : ℝ) : ℂ)) x by fun_prop).congr he.symm

lemma rieszDenominator_bound {s : ℂ} (hs : 1 ≤ s.re) :
    ‖1 / (s * (s + 1))‖ ≤ 2 / (1 + s.im ^ 2) := by
  have ha : 1 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1 ≤ ‖s + 1‖ := by have h := Complex.re_le_norm (s + 1); simp at h; linarith
  have hai : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hp : 1 ≤ ‖s‖ * ‖s + 1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [← sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div, norm_one, norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (by positivity : 0 < 1 + s.im ^ 2)).mpr
  nlinarith

lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1 ≤ σ) :
    VerticalIntegrable (fun s : ℂ => 1 / (s * (s + 1))) σ := by
  have hne (t : ℝ) : (σ : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne1 (t : ℝ) : (σ : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hm : Continuous (fun t : ℝ => 1 / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro t; exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := rieszDenominator_bound (s := (σ : ℂ) + t * I) (by simpa using hσ)
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add, div_eq_mul_inv] using hb

lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ (fun s : ℂ => 1 / (s * (s + 1))) x = rieszKernel x := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ + t * I) = 1 / ((σ + t * I) * (σ + t * I + 1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [← mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv, hm]

lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n / (s * (s + 1))) y =
      if n = 0 then 0 else a n * rieszKernel ((n : ℝ) * y) := by
  by_cases hn : n = 0
  · simp [hn, mellinInv]
  rw [ite_eq_right hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [← hi]
  simp only [mellinInv, LSeries.term_of_ne_zero hn, smul_eq_mul, Complex.real_smul]
  rw [mul_left_comm (a n) ((1 / (2 * π) : ℝ) : ℂ)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast, Complex.cpow_neg]
  ring

lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0 < y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) * (LSeries.term a ((σ : ℂ) + t * I) n /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖ =
      (y ^ (-σ) * ‖LSeries.term a (σ : ℂ) n‖) * ‖1 / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))‖ := by
  simp only [norm_mul, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, LSeries.norm_term_eq]
  ring

lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
      (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))) := by
    have hz (t : ℝ) : (σ : ℂ) + t * I ≠ 0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ : ℂ) + t * I + 1 ≠ 0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ : ℂ) + t * I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n = 0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0 : ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ : ℂ) + t * I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
      (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy, integral_const_mul]
  exact (ha.norm.mul_left (y ^ (-σ))).mul_right _

lemma rieszSum_mellinInv {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / (s * (s + 1))) (1 / x) = rieszSum a x := by
  have hy : 0 < (1 / x : ℝ) := one_div_pos.mpr hx
  obtain ⟨hi, hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  have h1 : mellinInv σ (fun s => LSeries a s / (s * (s + 1))) (1 / x) =
      ∑' n : ℕ, if n = 0 then 0 else a n * rieszKernel ((n : ℝ) * (1 / x)) := by
    simp only [mellinInv, smul_eq_mul, Complex.real_smul, LSeries, ← tsum_div_const,
      ← tsum_mul_left]
    rw [← he, ← tsum_mul_left]
    exact tsum_congr (fun n => mellinInv_term_riesz hσ hy a n)
  rw [h1]
  classical
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0, hnx⟩ := Finset.mem_Ioc.mp hn
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0 < (n : ℝ) * (1 / x) := mul_pos hn0' hy
    have hm1 : (n : ℝ) * (1 / x) ≤ 1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [ite_eq_right (by omega : n ≠ 0), rieszKernel,
      Set.indicator_of_mem (show (n : ℝ) * (1 / x) ∈ Ioc (0 : ℝ) 1 from ⟨hm0, hm1⟩)]
    push_cast; ring
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hnx : x < (n : ℝ) := by
      have hnot : ¬ n ≤ ⌊x⌋₊ := by
        intro h; exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬ (n : ℝ) * (1 / x) ≤ 1 := by
      rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [ite_eq_right hn0, rieszKernel,
      Set.indicator_of_notMem (show (n : ℝ) * (1 / x) ∉ Ioc (0 : ℝ) 1 from fun h => hm1 h.2),
      mul_zero]

/-- For a natural number `N ≥ 1`, `rieszSum a N` equals the `Ico 1 N` sum
(since the `n = N` term has weight `1 - N/N = 0`). -/
lemma rieszSum_nat_eq_Ico (a : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    rieszSum a (N : ℝ) = ∑ n ∈ Finset.Ico 1 N, a n * (1 - (n : ℂ) / (N : ℂ)) := by
  unfold rieszSum
  rw [Nat.floor_natCast]
  have hsub : Finset.Ioc 0 N = insert N (Finset.Ico 1 N) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsub, Finset.sum_insert (by simp)]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Complex.ofReal_natCast, div_self hN0]

/-- `mellinInv σ F (1/x)` rewritten with `(x : ℂ) ^ (σ + t * I)` instead of `(1/x)^(-s)`. -/
lemma mellinInv_one_div_eq {σ x : ℝ} (hx : 0 < x) (F : ℂ → ℂ) :
    mellinInv σ F (1 / x) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ, (x : ℂ) ^ ((σ : ℂ) + t * I) * F ((σ : ℂ) + t * I) := by
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  congr 1
  rw [one_div, Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
  have harg : (x : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  rw [ite_eq_right harg, Complex.cpow_neg, inv_inv]

/-- Explicit Perron formula for the Cesàro-1 von Mangoldt sum on `Re(s) = σ > 1`. -/
lemma rieszSum_vonMangoldt_eq_integral {σ : ℝ} (hσ : 1 < σ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (N : ℂ)) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ,
        (N : ℂ) ^ ((σ : ℂ) + t * I) *
          (-logDeriv riemannZeta ((σ : ℂ) + t * I) /
            (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← rieszSum_nat_eq_Ico (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) hN,
    ← rieszSum_mellinInv hσ.le hNpos _ (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa)),
    mellinInv_one_div_eq hNpos]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  congr 1
  have hre : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  change LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ : ℂ) + t * I) / _ = _
  rw [show (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) = ↗ArithmeticFunction.vonMangoldt from rfl,
    hL, logDeriv_apply, neg_div]

/-- Explicit Perron formula for `cesaroCharSum χ N` on `Re(s) = σ > 1`. -/
lemma cesaroCharSum_eq_integral {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p)
    {σ : ℝ} (hσ : 1 < σ) {N : ℕ} (hN : 1 ≤ N) :
    cesaroCharSum χ N =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ t : ℝ,
        (N : ℂ) ^ ((σ : ℂ) + t * I) *
          (-logDeriv χ.LFunction ((σ : ℂ) + t * I) /
            (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hces : cesaroCharSum χ N = rieszSum (↗χ * ↗ArithmeticFunction.vonMangoldt) (N : ℝ) := by
    rw [rieszSum_nat_eq_Ico _ hN]
    unfold cesaroCharSum
    rw [Nat.ceil_natCast]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [Pi.mul_apply, Complex.ofReal_natCast]
    ring
  rw [hces, ← rieszSum_mellinInv hσ.le hNpos _
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa)),
    mellinInv_one_div_eq hNpos]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  congr 1
  have hre : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre
  have hEq : χ.LFunction =ᶠ[𝓝 ((σ : ℂ) + t * I)] L ↗χ := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hre,
        fun z hz => DirichletCharacter.LFunction_eq_LSeries χ hz⟩
  have hval : χ.LFunction ((σ : ℂ) + t * I) = L ↗χ ((σ : ℂ) + t * I) := hEq.eq_of_nhds
  have hder : deriv χ.LFunction ((σ : ℂ) + t * I) = deriv (L ↗χ) ((σ : ℂ) + t * I) :=
    hEq.deriv_eq
  rw [hL, logDeriv_apply, hder, hval, neg_div]

end Erdos985


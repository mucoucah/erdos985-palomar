module

public import Erdos985.CharacterExpansion
public import Erdos985.CutoffTable

@[expose] public section

namespace Erdos985

open scoped BigOperators
open Finset

/-- Elementary calculus-free proof that log p / sqrt p is decreasing for p >= p0 >= 8. -/
theorem log_div_sqrt_le_of_le {p0 p : ℝ} (hp0 : 8 ≤ p0) (hle : p0 ≤ p) :
    Real.log p / Real.sqrt p ≤ Real.log p0 / Real.sqrt p0 := by
  have hp0_pos : 0 < p0 := by linarith
  have hp_pos : 0 < p := by linarith
  have hsq0_pos : 0 < Real.sqrt p0 := Real.sqrt_pos.mpr hp0_pos
  have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hlog0_ge2 : 2 ≤ Real.log p0 := by
    have he2 : Real.exp 2 ≤ p0 := by
      have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have h3 : (Real.exp 1) ^ 2 ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 2
      linarith [show (2.72 : ℝ) ^ 2 ≤ 8 by norm_num]
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  let u : ℝ := Real.sqrt (Real.sqrt (p / p0))
  have hdiv_ge1 : 1 ≤ p / p0 := (one_le_div hp0_pos).mpr hle
  have hu2 : u ^ 2 = Real.sqrt (p / p0) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = p / p0 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (p / p0)) ^ 2 := by rw [hu2]
      _ = p / p0 := Real.sq_sqrt (by positivity)
  have hu_ge1 : 1 ≤ u := by
    have h1 : 1 ≤ Real.sqrt (p / p0) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
  have hu_pos : 0 < u := by linarith
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_diff : Real.log p - Real.log p0 ≤ 4 * (u - 1) := by
    rw [← Real.log_div hp_pos.ne' hp0_pos.ne', ← hu4, Real.log_pow]
    push_cast; linarith
  have hquad : 4 * (u - 1) ≤ Real.log p0 * (u ^ 2 - 1) := by
    have h1 : 4 ≤ Real.log p0 * (u + 1) := by nlinarith
    have h2 : 4 * (u - 1) ≤ Real.log p0 * (u + 1) * (u - 1) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith [show Real.log p0 * (u + 1) * (u - 1) = Real.log p0 * (u ^ 2 - 1) by ring]
  have hlog_le : Real.log p ≤ Real.log p0 * u ^ 2 := by linarith
  have hsq_eq : Real.sqrt p = Real.sqrt p0 * u ^ 2 := by
    rw [hu2, Real.sqrt_div hp_pos.le, mul_div_cancel₀ _ hsq0_pos.ne']
  rw [div_le_div_iff₀ hsq_pos hsq0_pos, hsq_eq]
  nlinarith [hlog_le, hsq0_pos]

/-- bachC p p is decreasing in p for p >= p0 >= 8. -/
theorem bachC_diag_le_of_le {p0 p : ℝ} (hp0 : 8 ≤ p0) (hle : p0 ≤ p) :
    bachC p p ≤ bachC p0 p0 := by
  have hp0_pos : 0 < p0 := by linarith
  have hp_pos : 0 < p := by linarith
  have hsq0_pos : 0 < Real.sqrt p0 := Real.sqrt_pos.mpr hp0_pos
  have hsq_le : Real.sqrt p0 ≤ Real.sqrt p := Real.sqrt_le_sqrt hle
  have hlog0_pos : 0 < Real.log p0 := Real.log_pos (by linarith)
  have hlog_le : Real.log p0 ≤ Real.log p := Real.log_le_log hp0_pos hle
  have hrpow_le : p0 ^ (3 / 2 : ℝ) ≤ p ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hp0_pos.le hle (by norm_num)
  have hrpow0_pos : 0 < p0 ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp0_pos _
  unfold bachC
  have h1 : 2 / Real.sqrt p ≤ 2 / Real.sqrt p0 := div_le_div_of_nonneg_left (by norm_num) hsq0_pos hsq_le
  have h2 : 3 / p ^ (3 / 2 : ℝ) ≤ 3 / p0 ^ (3 / 2 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hrpow0_pos hrpow_le
  have h3 : (5 / 3 : ℝ) / Real.log p ≤ (5 / 3 : ℝ) / Real.log p0 :=
    div_le_div_of_nonneg_left (by norm_num) hlog0_pos hlog_le
  have h4 : (Real.log p + 2) / (Real.sqrt p * Real.log p) ≤
      (Real.log p0 + 2) / (Real.sqrt p0 * Real.log p0) := by
    have ha : (Real.log p + 2) / (Real.sqrt p * Real.log p) =
        1 / Real.sqrt p + 2 / (Real.sqrt p * Real.log p) := by
      have hlp : Real.log p ≠ 0 := (lt_of_lt_of_le hlog0_pos hlog_le).ne'
      have hsp : Real.sqrt p ≠ 0 := (lt_of_lt_of_le hsq0_pos hsq_le).ne'
      field_simp
    have hb : (Real.log p0 + 2) / (Real.sqrt p0 * Real.log p0) =
        1 / Real.sqrt p0 + 2 / (Real.sqrt p0 * Real.log p0) := by
      field_simp [hlog0_pos.ne', hsq0_pos.ne']
    rw [ha, hb]
    have h4a : 1 / Real.sqrt p ≤ 1 / Real.sqrt p0 := one_div_le_one_div_of_le hsq0_pos hsq_le
    have h4b : 2 / (Real.sqrt p * Real.log p) ≤ 2 / (Real.sqrt p0 * Real.log p0) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hsq0_pos hlog0_pos)
        (mul_le_mul hsq_le hlog_le hlog0_pos.le (Real.sqrt_nonneg _))
    linarith
  have hposA : 0 ≤ 1 + 2 / Real.sqrt p + 3 / p ^ (3 / 2 : ℝ) := by positivity
  have hposB : 0 ≤ 1 + (5 / 3 : ℝ) / Real.log p0 := by positivity
  have hmul : (1 + 2 / Real.sqrt p + 3 / p ^ (3 / 2 : ℝ)) * (1 + (5 / 3 : ℝ) / Real.log p) ≤
      (1 + 2 / Real.sqrt p0 + 3 / p0 ^ (3 / 2 : ℝ)) * (1 + (5 / 3 : ℝ) / Real.log p0) :=
    mul_le_mul (by linarith) (by linarith) (by have : 0 < Real.log p := lt_of_lt_of_le hlog0_pos hlog_le; positivity) (by linarith)
  linarith

/-- Direct (s = 0, no sieve) criterion from BachLemma1 p p. -/
theorem exists_primRoot_of_bach_direct {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hbach : BachLemma1 p p)
    (hineq : ((2 : ℝ) ^ (p - 1).primeFactors.card - 1) * (bachC p p * Real.sqrt p * Real.log p) <
      (p : ℝ) / 2 - (Real.sqrt p / 20 + 3)) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  have hp : p.Prime := Fact.out
  have hm0 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have happrox := cesaro_fInd_approx (p := p) hm0 dvd_rfl hbach
  have hsum_re : (∑ n ∈ Finset.Ico 1 p, (fInd p (p - 1) n : ℂ) *
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))).re =
      ∑ n ∈ Finset.Ico 1 p, fInd p (p - 1) n * ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (p : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hc : (fInd p (p - 1) n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ)) =
        ((fInd p (p - 1) n * ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  have hmain_re : ((thetaDensity (p - 1) : ℂ) * ((p : ℂ) / 2)).re = thetaDensity (p - 1) * ((p : ℝ) / 2) := by
    have hc : (thetaDensity (p - 1) : ℂ) * ((p : ℂ) / 2) = ((thetaDensity (p - 1) * ((p : ℝ) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  have habs := le_trans (Complex.abs_re_le_norm _) happrox
  rw [Complex.sub_re, hsum_re, hmain_re] at habs
  have hlb := (abs_le.mp habs).1
  have hθ := thetaDensity_pos (e := p - 1)
  have hpos : 0 < ∑ n ∈ Finset.Ico 1 p, fInd p (p - 1) n *
      ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (p : ℝ)) := by
    nlinarith
  exact exists_primRoot_of_cesaro_pos hp2 hpos

/-- Sieved criterion (S nonempty) from BachLemma1 p p and mtt_sieve_delta. -/
theorem exists_primRoot_of_bach_sieve {p e : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {S : Finset ℕ} (hS_ne : S.Nonempty)
    (he0 : e ≠ 0) (hedvd : e ∣ p - 1)
    (hS_prime : ∀ r ∈ S, r.Prime)
    (hS_dvd : ∀ r ∈ S, r * e ∣ p - 1)
    (hS_disj : ∀ r ∈ S, ¬ r ∣ e)
    (hcover : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ e ∨ q ∈ S)
    (hbach : BachLemma1 p p)
    (hδ_pos : 0 < 1 - ∑ r ∈ S, (1 / (r : ℝ)))
    (hineq : ((((S.card : ℝ) - 1) / (1 - ∑ r ∈ S, (1 / (r : ℝ))) + 2) *
        (2 : ℝ) ^ e.primeFactors.card - 1) * (bachC p p * Real.sqrt p * Real.log p) <
      (p : ℝ) / 2 - (Real.sqrt p / 20 + 3)) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  have hp : p.Prime := Fact.out
  set δ : ℝ := 1 - ∑ r ∈ S, (1 / (r : ℝ))
  let w : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (p : ℝ))
  have hw_nn : ∀ n ∈ Finset.Ico 1 p, 0 ≤ w n := fun n hn => by
    have hnp : n < p := (Finset.mem_Ico.mp hn).2
    have h1 : (n : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hnp.le)
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
  -- Pointwise sieve weighted by w n >= 0
  have hsieve_sum : (∑ r ∈ S, ∑ n ∈ Finset.Ico 1 p, (fInd p (r * e) n - (1 - 1 / (r : ℝ)) * fInd p e n) * w n) +
      δ * (∑ n ∈ Finset.Ico 1 p, fInd p e n * w n) ≤
      ∑ n ∈ Finset.Ico 1 p, fInd p (p - 1) n * w n := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hpt := mtt_sieve_delta (n := n) hedvd hS_dvd hcover hS_ne
    have hmul := mul_le_mul_of_nonneg_right hpt (hw_nn n hn)
    rw [add_mul, Finset.sum_mul] at hmul
    simpa only [δ, mul_assoc] using hmul
  -- Lower bound on main term ∑ fInd p e n * w n
  have hmain_lb : thetaDensity e * ((p : ℝ) / 2 - (Real.sqrt p / 20 + 3) -
      ((2 : ℝ) ^ e.primeFactors.card - 1) * (bachC p p * Real.sqrt p * Real.log p)) ≤
      ∑ n ∈ Finset.Ico 1 p, fInd p e n * w n := by
    have happrox := cesaro_fInd_approx (p := p) he0 hedvd hbach
    have hsum_re : (∑ n ∈ Finset.Ico 1 p, (fInd p e n : ℂ) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))).re =
        ∑ n ∈ Finset.Ico 1 p, fInd p e n * w n := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      have hc : (fInd p e n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ)) =
          ((fInd p e n * w n : ℝ) : ℂ) := by simp only [w]; push_cast; ring
      rw [hc, Complex.ofReal_re]
    have hθ_re : ((thetaDensity e : ℂ) * ((p : ℂ) / 2)).re = thetaDensity e * ((p : ℝ) / 2) := by
      have hc : (thetaDensity e : ℂ) * ((p : ℂ) / 2) = ((thetaDensity e * ((p : ℝ) / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    have habs := le_trans (Complex.abs_re_le_norm _) happrox
    rw [Complex.sub_re, hsum_re, hθ_re] at habs
    linarith [(abs_le.mp habs).1]
  -- Lower bound on each sieve difference term
  have hdiff_lb : ∀ r ∈ S,
      -(thetaDensity e * (1 - 1 / (r : ℝ)) * (2 : ℝ) ^ e.primeFactors.card *
        (bachC p p * Real.sqrt p * Real.log p)) ≤
      ∑ n ∈ Finset.Ico 1 p, (fInd p (r * e) n - (1 - 1 / (r : ℝ)) * fInd p e n) * w n := by
    intro r hr
    have hbd := cesaro_sieve_diff_le (p := p) he0 hedvd (hS_prime r hr) (hS_dvd r hr) (hS_disj r hr) hbach
    have hre : (∑ n ∈ Finset.Ico 1 p, ((fInd p (r * e) n : ℂ) - (1 - 1 / (r : ℂ)) * (fInd p e n : ℂ)) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))).re =
        ∑ n ∈ Finset.Ico 1 p, (fInd p (r * e) n - (1 - 1 / (r : ℝ)) * fInd p e n) * w n := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      have hc : ((fInd p (r * e) n : ℂ) - (1 - 1 / (r : ℂ)) * (fInd p e n : ℂ)) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ)) =
          (((fInd p (r * e) n - (1 - 1 / (r : ℝ)) * fInd p e n) * w n : ℝ) : ℂ) := by
        simp only [w]; push_cast; ring
      rw [hc, Complex.ofReal_re]
    have habs := le_trans (Complex.abs_re_le_norm _) hbd
    rw [hre] at habs
    exact (abs_le.mp habs).1
  have hsum_diff_lb : -(thetaDensity e * ((S.card : ℝ) - 1 + δ) * (2 : ℝ) ^ e.primeFactors.card *
      (bachC p p * Real.sqrt p * Real.log p)) ≤
      ∑ r ∈ S, ∑ n ∈ Finset.Ico 1 p, (fInd p (r * e) n - (1 - 1 / (r : ℝ)) * fInd p e n) * w n := by
    have hsum1 := Finset.sum_le_sum hdiff_lb
    have hsum_1r : ∑ r ∈ S, (1 - 1 / (r : ℝ)) = (S.card : ℝ) - 1 + δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp only [δ]; ring
    have hfac : ∑ r ∈ S, -(thetaDensity e * (1 - 1 / (r : ℝ)) * (2 : ℝ) ^ e.primeFactors.card *
        (bachC p p * Real.sqrt p * Real.log p)) =
        -(thetaDensity e * ((S.card : ℝ) - 1 + δ) * (2 : ℝ) ^ e.primeFactors.card *
          (bachC p p * Real.sqrt p * Real.log p)) := by
      rw [Finset.sum_neg_distrib, ← hsum_1r]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    linarith
  have hθ := thetaDensity_pos (e := e)
  have hcomb : 0 < ∑ n ∈ Finset.Ico 1 p, fInd p (p - 1) n * w n := by
    have h1 := mul_le_mul_of_nonneg_left hmain_lb hδ_pos.le
    have hmul_ineq : (((S.card : ℝ) - 1 + 2 * δ) * (2 : ℝ) ^ e.primeFactors.card - δ) *
        (bachC p p * Real.sqrt p * Real.log p) < δ * ((p : ℝ) / 2 - (Real.sqrt p / 20 + 3)) := by
      have h2 := mul_lt_mul_of_pos_left hineq hδ_pos
      have heq : δ * (((((S.card : ℝ) - 1) / δ + 2) * (2 : ℝ) ^ e.primeFactors.card - 1) *
          (bachC p p * Real.sqrt p * Real.log p)) =
          (((S.card : ℝ) - 1 + 2 * δ) * (2 : ℝ) ^ e.primeFactors.card - δ) *
          (bachC p p * Real.sqrt p * Real.log p) := by
        field_simp [hδ_pos.ne']
      linarith
    have hpos_scaled : 0 < thetaDensity e * (δ * ((p : ℝ) / 2 - (Real.sqrt p / 20 + 3)) -
        (((S.card : ℝ) - 1 + 2 * δ) * (2 : ℝ) ^ e.primeFactors.card - δ) *
          (bachC p p * Real.sqrt p * Real.log p)) := by
      exact mul_pos hθ (by linarith)
    have halg : -(thetaDensity e * ((S.card : ℝ) - 1 + δ) * (2 : ℝ) ^ e.primeFactors.card *
          (bachC p p * Real.sqrt p * Real.log p)) +
        δ * (thetaDensity e * ((p : ℝ) / 2 - (Real.sqrt p / 20 + 3) -
          ((2 : ℝ) ^ e.primeFactors.card - 1) * (bachC p p * Real.sqrt p * Real.log p))) =
        thetaDensity e * (δ * ((p : ℝ) / 2 - (Real.sqrt p / 20 + 3)) -
          (((S.card : ℝ) - 1 + 2 * δ) * (2 : ℝ) ^ e.primeFactors.card - δ) *
            (bachC p p * Real.sqrt p * Real.log p)) := by ring
    linarith
  exact exists_primRoot_of_cesaro_pos hp2 (by simpa only [w, mul_assoc] using hcomb)

end Erdos985
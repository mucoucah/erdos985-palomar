module

public import Mathlib
public import HeckeWeil.E1.Hadamard
public import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

@[expose] public section

/-!
# Entireness, Order-<2 Growth (SmallGrowth), and Hadamard Zero-Sum Identity

Establishes Entire, SmallGrowth, reflection symmetry, GRH zero-strip, and the
Hadamard partial-fraction sum at s = 3/2 (via OAI.NumberTheory.HeckeWeil.E1.Entire.hadamard)
for xiZeta and symmCompletedL.
-/

open Complex Real Set MeasureTheory Filter Topology
open OAI.NumberTheory.HeckeWeil.E1
open scoped ComplexConjugate LSeries.notation

namespace Erdos985

/-! ### 1. Elementary Gamma and factorial growth bounds -/

lemma realGamma_le_two_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.Gamma x ≤ 2 := by
  rw [Real.Gamma_eq_integral (by linarith : 0 < x)]
  have h1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have h2 : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  have hi1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) - 1)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1)
  have hi2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) - 1)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  have hix : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-t) * t ^ (x - 1) ≤
        Real.exp (-t) * t ^ ((1 : ℝ) - 1) + Real.exp (-t) * t ^ ((2 : ℝ) - 1) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hexp
    simp only [sub_self, Real.rpow_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    by_cases ht1 : t ≤ 1
    · have : t ^ (x - 1) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
      linarith
    · push_neg at ht1
      have : t ^ (x - 1) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      rw [Real.rpow_one] at this
      linarith
  calc
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)
      ≤ ∫ t in Ioi (0 : ℝ),
          (Real.exp (-t) * t ^ ((1 : ℝ) - 1) + Real.exp (-t) * t ^ ((2 : ℝ) - 1)) :=
        setIntegral_mono_on hix (hi1.add hi2) measurableSet_Ioi hle
    _ = (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((1 : ℝ) - 1)) +
        (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((2 : ℝ) - 1)) :=
        integral_add hi1 hi2
    _ = Real.Gamma 1 + Real.Gamma 2 := by
        rw [Real.Gamma_eq_integral (by norm_num), Real.Gamma_eq_integral (by norm_num)]
    _ = 2 := by rw [h1, h2]; norm_num

lemma realGamma_le_two_mul_factorial :
    ∀ (n : ℕ) (x : ℝ), 1 ≤ x → x ≤ (n : ℝ) + 2 → Real.Gamma x ≤ 2 * ((n + 1).factorial : ℝ)
  | 0, x, hx1, hx2 => by
      simpa using realGamma_le_two_of_mem_Icc hx1 (by push_cast at hx2; linarith)
  | n + 1, x, hx1, hx2 => by
      by_cases hx : x ≤ (n : ℝ) + 2
      · have hprev := realGamma_le_two_mul_factorial n x hx1 hx
        have hfac : ((n + 1).factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        linarith
      · push_neg at hx
        have hx' : 1 ≤ x - 1 := by linarith
        have hx2' : x - 1 ≤ (n : ℝ) + 2 := by push_cast at hx2; linarith
        have hprev := realGamma_le_two_mul_factorial n (x - 1) hx' hx2'
        have hrec : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
          have := Real.Gamma_add_one (show x - 1 ≠ 0 by linarith)
          simpa [sub_add_cancel] using this
        rw [hrec]
        have hxm : x - 1 ≤ ((n + 2 : ℕ) : ℝ) := by push_cast at hx2 ⊢; linarith
        have hgp : 0 ≤ Real.Gamma (x - 1) := (Real.Gamma_pos_of_pos (by linarith)).le
        calc
          (x - 1) * Real.Gamma (x - 1)
            ≤ ((n + 2 : ℕ) : ℝ) * (2 * ((n + 1).factorial : ℝ)) :=
              mul_le_mul hxm hprev hgp (by positivity)
          _ = 2 * ((n + 2).factorial : ℝ) := by
              rw [Nat.factorial_succ (n + 1)]; push_cast; ring

lemma realGamma_le_smallGrowth {ε : ℝ} (hε : 0 < ε) (A B : ℝ) (hA : 0 < A) (hB : 1 ≤ B) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r →
      A * B ^ r * Real.Gamma (r + 1) ≤ Real.exp (C + ε * r ^ 2) := by
  set d0 : ℝ := ε / 4
  have hd0 : 0 < d0 := by positivity
  set K : ℝ := 2 / d0
  have hK : 0 < K := by positivity
  set M : ℝ := max (Real.log K) 0
  set C0 : ℝ := Real.log (2 * A) + ε / 4 + M + (Real.log B) ^ 2 / ε + M ^ 2 / ε
  refine ⟨C0, fun r hr => ?_⟩
  set n : ℕ := ⌊r⌋₊
  have hn_le : (n : ℝ) ≤ r := Nat.floor_le hr
  have hr_lt : r < (n : ℝ) + 1 := Nat.lt_floor_add_one r
  have hgam : Real.Gamma (r + 1) ≤ 2 * ((n + 1).factorial : ℝ) :=
    realGamma_le_two_mul_factorial n (r + 1) (by linarith) (by linarith)
  have hfac_le : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.factorial_le_pow (n + 1)
  have hpos : 0 < A * B ^ r * Real.Gamma (r + 1) :=
    mul_pos (mul_pos hA (Real.rpow_pos_of_pos (by linarith) r))
      (Real.Gamma_pos_of_pos (by linarith))
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  have hlog_le : Real.log (A * B ^ r * Real.Gamma (r + 1)) ≤
      Real.log (2 * A) + r * Real.log B + ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
    have hmul : A * B ^ r * Real.Gamma (r + 1) ≤
        (2 * A) * B ^ r * ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      have h1 : Real.Gamma (r + 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (n + 1) :=
        hgam.trans (by linarith)
      calc
        A * B ^ r * Real.Gamma (r + 1)
          ≤ A * B ^ r * (2 * ((n + 1 : ℕ) : ℝ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * A) * B ^ r * ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by ring
    calc
      Real.log (A * B ^ r * Real.Gamma (r + 1))
        ≤ Real.log ((2 * A) * B ^ r * ((n + 1 : ℕ) : ℝ) ^ (n + 1)) :=
          Real.log_le_log hpos hmul
      _ = Real.log (2 * A) + Real.log (B ^ r) + Real.log (((n + 1 : ℕ) : ℝ) ^ (n + 1)) := by
          rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity)]
      _ = Real.log (2 * A) + r * Real.log B + ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
          rw [Real.log_rpow (by linarith : 0 < B), Real.log_pow]
  have hu_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog_u : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / K + Real.log K := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hK)
    rw [Real.log_div hu_pos.ne' hK.ne'] at h1
    linarith
  have hu_le : ((n + 1 : ℕ) : ℝ) ≤ r + 1 := by push_cast; linarith
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hterm : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
      (r + 1) ^ 2 / K + (r + 1) * M := by
    have hlog_u' : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / K + M :=
      hlog_u.trans (by linarith [le_max_left (Real.log K) 0])
    calc
      ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / K + M) :=
          mul_le_mul_of_nonneg_left hlog_u' hu_pos.le
      _ = ((n + 1 : ℕ) : ℝ) ^ 2 / K + ((n + 1 : ℕ) : ℝ) * M := by ring
      _ ≤ (r + 1) ^ 2 / K + (r + 1) * M := by gcongr
  have hquad1 : (r + 1) ^ 2 / K ≤ (ε / 4) * r ^ 2 + ε / 4 := by
    have hKinv : 1 / K = ε / 8 := by simp only [K, d0]; field_simp; ring
    rw [div_eq_mul_inv, ← one_div, hKinv]
    nlinarith [sq_nonneg (r - 1)]
  have hlin1 : r * Real.log B ≤ (ε / 4) * r ^ 2 + (Real.log B) ^ 2 / ε := by
    have hmul : (ε / 4) * r ^ 2 + (Real.log B) ^ 2 / ε - r * Real.log B =
        (ε * r / 2 - Real.log B) ^ 2 / ε := by field_simp; ring
    have hnn : 0 ≤ (ε * r / 2 - Real.log B) ^ 2 / ε := by positivity
    linarith
  have hlin2 : r * M ≤ (ε / 4) * r ^ 2 + M ^ 2 / ε := by
    have hmul : (ε / 4) * r ^ 2 + M ^ 2 / ε - r * M =
        (ε * r / 2 - M) ^ 2 / ε := by field_simp; ring
    have hnn : 0 ≤ (ε * r / 2 - M) ^ 2 / ε := by positivity
    linarith
  have hεr : 0 ≤ (ε / 4) * r ^ 2 := by positivity
  change Real.log (A * B ^ r * Real.Gamma (r + 1)) ≤ C0 + ε * r ^ 2
  dsimp only [C0]
  linarith


/-! ### 2. SmallGrowth for WeakFEPair.Λ₀ with exponential decay -/

/-- Integral of `t^R * exp(-c * t)` on `(0, ∞)` equals `c^(-(R + 1)) * Real.Gamma (R + 1)`. -/
lemma setIntegral_rpow_mul_exp_neg {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    ∫ t in Ioi (0 : ℝ), t ^ R * Real.exp (-c * t) =
      c ^ (-(R + 1)) * Real.Gamma (R + 1) := by
  have hgam := Real.Gamma_eq_integral (show 0 < R + 1 by linarith)
  simp only [add_sub_cancel_right] at hgam
  -- Substitute u = c * t via integral_comp_mul_left_Ioi
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u) * u ^ R) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul] at hsub
  have heq : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(c * t)) * (c * t) ^ R = c ^ R * (t ^ R * Real.exp (-c * t)) := by
    intro t ht
    rw [Real.mul_rpow hc.le (le_of_lt ht), neg_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul] at hsub
  rw [← hgam] at hsub
  have hcR : c ^ R ≠ 0 := (Real.rpow_pos_of_pos hc R).ne'
  have hc1 : c ≠ 0 := hc.ne'
  have hinv : c ^ (-(R + 1)) = c⁻¹ * (c ^ R)⁻¹ := by
    rw [Real.rpow_neg hc.le, Real.rpow_add hc, Real.rpow_one, mul_inv, mul_comm]
  rw [hinv]
  calc
    ∫ t in Ioi (0 : ℝ), t ^ R * Real.exp (-c * t)
      = (c ^ R)⁻¹ * (c ^ R * ∫ t in Ioi (0 : ℝ), t ^ R * Real.exp (-c * t)) := by
          rw [inv_mul_cancel_left₀ hcR]
    _ = (c ^ R)⁻¹ * (c⁻¹ * Real.Gamma (R + 1)) := by rw [hsub]
    _ = c⁻¹ * (c ^ R)⁻¹ * Real.Gamma (R + 1) := by ring

/-- Bounding `∫_{t > 1} ‖t^(a - 1) • h t‖` when `h` is locally integrable on `(0, ∞)` and
decays like `O(exp(-c * t))` at `∞`. -/
lemma norm_setIntegral_Ioi_one_rpow_le {h : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hint : LocallyIntegrableOn h (Ioi 0))
    (hdec : h =O[atTop] (fun x : ℝ => Real.exp (-c * x))) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ a : ℂ,
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * h t) (Ioi 1) ∧
      ‖∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * h t‖ ≤
        A * B ^ |a.re| * Real.Gamma (|a.re| + 1) := by
  obtain ⟨C0, hC0_ev⟩ := hdec.bound
  rw [Filter.eventually_atTop] at hC0_ev
  obtain ⟨M0, hM0⟩ := hC0_ev
  set M : ℝ := max M0 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_bound : ∀ t ≥ M, ‖h t‖ ≤ max C0 1 * Real.exp (-c * t) := by
    intro t ht
    have h1 := hM0 t ((le_max_left M0 1).trans ht)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C0 1) (Real.exp_pos _).le)
  set K : ℝ := max C0 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Locally integrable on Ioc 1 M ⊆ Ioi 0
  have hIoc_int : IntegrableOn (fun t : ℝ => ‖h t‖) (Ioc 1 M) := by
    have hcomp : IsCompact (Icc (1 : ℝ) M) := isCompact_Icc
    have hsub : Icc (1 : ℝ) M ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le zero_lt_one ht.1
    exact ((hint.integrableOn_compact_subset hsub hcomp).mono_set Ioc_subset_Icc_self).norm
  set I0 : ℝ := ∫ t in Ioc (1 : ℝ) M, ‖h t‖
  have hI0_nn : 0 ≤ I0 := integral_nonneg (fun _ => norm_nonneg _)
  set B : ℝ := max M (max c⁻¹ 1)
  have hB1 : 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hBM : M ≤ B := le_max_left _ _
  have hBc : c⁻¹ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  set A : ℝ := 3 * (I0 + 1) * M + K * c⁻¹
  have hA : 0 < A := by positivity
  refine ⟨A, B, hA, hB1, fun a => ?_⟩
  have hmeas_h : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))) :=
    (hint.aestronglyMeasurable).mono_set (fun t (ht : 1 < t) => zero_lt_one.trans ht)
  have hmeas_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (a - 1))
      (volume.restrict (Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t (ht : 1 < t)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by linarith))).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (a - 1) * h t)
      (volume.restrict (Ioi (1 : ℝ))) := hmeas_pow.mul hmeas_h
  have hnorm_eq : ∀ t ∈ Ioi (1 : ℝ),
      ‖(t : ℂ) ^ (a - 1) * h t‖ = t ^ (a.re - 1) * ‖h t‖ := by
    intro t (ht : 1 < t)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    simp
  -- On Ioc 1 M: t^(a.re - 1) ≤ M ^ |a.re|
  have hIoc_bound : ∀ t ∈ Ioc (1 : ℝ) M,
      ‖(t : ℂ) ^ (a - 1) * h t‖ ≤ M ^ |a.re| * ‖h t‖ := by
    intro t ⟨ht1, htM⟩
    rw [hnorm_eq t ht1]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      t ^ (a.re - 1) ≤ t ^ |a.re| :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [le_abs_self a.re])
      _ ≤ M ^ |a.re| :=
        Real.rpow_le_rpow (zero_lt_one.trans ht1).le htM (abs_nonneg _)
  have hInt1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * h t) (Ioc 1 M) := by
    refine (hIoc_int.const_mul (M ^ |a.re|)).mono'
      (hmeas.mono_set (fun t ht => ht.1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hIoc_bound t ht
  -- On Ioi M: ‖t^(a-1) * h t‖ ≤ K * t^|a.re| * exp(-c * t)
  have hExpInt : IntegrableOn (fun t : ℝ => K * (t ^ |a.re| * Real.exp (-c * t))) (Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (show 0 < |a.re| + 1 by positivity)
    simp only [add_sub_cancel_right] at hg

    -- Wait: let's prove integrability directly via comp_mul_left on Ioi 0!
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ |a.re|) (Ioi 0) := by
      have hiff := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ => Real.exp (-u) * u ^ |a.re|) (0 : ℝ) hc
      rw [mul_zero] at hiff
      exact hiff.mpr hg
    refine IntegrableOn.congr_fun (h1.const_mul (K * (c ^ |a.re|)⁻¹)) ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    dsimp only; rw [Real.mul_rpow hc.le ht.le, neg_mul]
    have hcne : c ^ |a.re| ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    field_simp [hcne]
  have hIoi_bound : ∀ t ∈ Ioi M,
      ‖(t : ℂ) ^ (a - 1) * h t‖ ≤ K * (t ^ |a.re| * Real.exp (-c * t)) := by
    intro t (htM : M < t)
    have ht1 : 1 < t := lt_of_le_of_lt hM1 htM
    rw [hnorm_eq t ht1]
    have h1 : t ^ (a.re - 1) ≤ t ^ |a.re| :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [le_abs_self a.re])
    have h2 : ‖h t‖ ≤ K * Real.exp (-c * t) := hM_bound t htM.le
    calc
      t ^ (a.re - 1) * ‖h t‖
        ≤ t ^ |a.re| * (K * Real.exp (-c * t)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht1).le _)
      _ = K * (t ^ |a.re| * Real.exp (-c * t)) := by ring
  have hInt2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * h t) (Ioi M) := by
    refine (hExpInt.mono_set (fun t (ht : M < t) => lt_of_lt_of_le zero_lt_one hM1 |>.trans ht)).mono'
      (hmeas.mono_set (fun t (ht : M < t) => lt_of_le_of_lt hM1 ht)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hIoi_bound t ht
  have hUnion : Ioi (1 : ℝ) = Ioc 1 M ∪ Ioi M := (Set.Ioc_union_Ioi_eq_Ioi hM1).symm
  have hIntAll : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * h t) (Ioi 1) := by
    rw [hUnion]
    exact hInt1.union hInt2
  refine ⟨hIntAll, ?_⟩
  rw [hUnion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hInt1 hInt2]
  have hnorm1 : ‖∫ t in Ioc (1 : ℝ) M, (t : ℂ) ^ (a - 1) * h t‖ ≤ M ^ |a.re| * I0 := by
    calc
      ‖∫ t in Ioc (1 : ℝ) M, (t : ℂ) ^ (a - 1) * h t‖
        ≤ ∫ t in Ioc (1 : ℝ) M, ‖(t : ℂ) ^ (a - 1) * h t‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (1 : ℝ) M, M ^ |a.re| * ‖h t‖ :=
          setIntegral_mono_on hInt1.norm (hIoc_int.const_mul _) measurableSet_Ioc hIoc_bound
      _ = M ^ |a.re| * I0 := integral_const_mul _ _
  have hnorm2 : ‖∫ t in Ioi M, (t : ℂ) ^ (a - 1) * h t‖ ≤
      K * c ^ (-(|a.re| + 1)) * Real.Gamma (|a.re| + 1) := by
    calc
      ‖∫ t in Ioi M, (t : ℂ) ^ (a - 1) * h t‖
        ≤ ∫ t in Ioi M, ‖(t : ℂ) ^ (a - 1) * h t‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi M, K * (t ^ |a.re| * Real.exp (-c * t)) :=
          setIntegral_mono_on hInt2.norm
            (hExpInt.mono_set (fun t (ht : M < t) => (lt_of_lt_of_le zero_lt_one hM1).trans ht))
            measurableSet_Ioi hIoi_bound
      _ ≤ ∫ t in Ioi (0 : ℝ), K * (t ^ |a.re| * Real.exp (-c * t)) :=
          setIntegral_mono_set hExpInt
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
              exact mul_nonneg hK.le (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
            (Eventually.of_forall (fun t (ht : M < t) => (lt_of_lt_of_le zero_lt_one hM1).trans ht))
      _ = K * (c ^ (-(|a.re| + 1)) * Real.Gamma (|a.re| + 1)) := by
          rw [integral_const_mul, setIntegral_rpow_mul_exp_neg hc (abs_nonneg _)]
      _ = K * c ^ (-(|a.re| + 1)) * Real.Gamma (|a.re| + 1) := by ring
  -- Combine: Gamma(|a.re| + 1) ≥ 1/2? Actually Gamma(x) ≥ 1/2 for all x ≥ 1!
  -- Wait: even simpler, for x ≥ 1, Real.Gamma x ≥ 1/2 is NOT needed if we just note
  -- Real.Gamma (|a.re| + 1) ≥ 1/2 or use Real.Gamma (x + 1) ≥ 1/2!
  -- Actually, on [1, 2], ∫_0^∞ e^(-t) t^(x-1) dt ≥ ∫_1^∞ e^(-t) dt = e^(-1) ≥ 1/3!
  have hgam_lb : (1 / 3 : ℝ) ≤ Real.Gamma (|a.re| + 1) := by
    rw [Real.Gamma_eq_integral (by positivity : 0 < |a.re| + 1)]
    simp only [add_sub_cancel_right]
    have hhi : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ |a.re|) (Ioi 0) := by
      simpa using Real.GammaIntegral_convergent (by positivity : 0 < |a.re| + 1)
    have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).congr_fun
        (fun t _ => by simp) measurableSet_Ioi
    calc
      (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        rw [← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos 1) he
      _ = ∫ t in Ioi (1 : ℝ), Real.exp (-t) := by
        have := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
        simpa using this.symm
      _ ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ |a.re| := by
        refine setIntegral_mono_on hexp_int (hhi.mono_set (Ioi_subset_Ioi zero_le_one))
          measurableSet_Ioi (fun t (ht : 1 < t) => ?_)
        have h1 : 1 ≤ t ^ |a.re| := Real.one_le_rpow ht.le (abs_nonneg _)
        nlinarith [Real.exp_pos (-t)]
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ |a.re| := by
        refine setIntegral_mono_set hhi ?_ (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  have hM_B : M ^ |a.re| ≤ B ^ |a.re| :=
    Real.rpow_le_rpow (by linarith) hBM (abs_nonneg _)
  have hc_B : c ^ (-(|a.re| + 1)) ≤ c⁻¹ * B ^ |a.re| := by
    rw [Real.rpow_neg hc.le, Real.rpow_add hc, Real.rpow_one, mul_inv, mul_comm,
        ← Real.inv_rpow hc.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (inv_nonneg.mpr hc.le) hBc (abs_nonneg _)) (inv_nonneg.mpr hc.le)
  have hBpos : 0 ≤ B ^ |a.re| := Real.rpow_nonneg (by linarith) _
  have hgam_pos : 0 ≤ Real.Gamma (|a.re| + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
  calc
    ‖(∫ t in Ioc (1 : ℝ) M, (t : ℂ) ^ (a - 1) * h t) +
        (∫ t in Ioi M, (t : ℂ) ^ (a - 1) * h t)‖
      ≤ ‖∫ t in Ioc (1 : ℝ) M, (t : ℂ) ^ (a - 1) * h t‖ +
        ‖∫ t in Ioi M, (t : ℂ) ^ (a - 1) * h t‖ := norm_add_le _ _
    _ ≤ M ^ |a.re| * I0 + K * c ^ (-(|a.re| + 1)) * Real.Gamma (|a.re| + 1) :=
        add_le_add hnorm1 hnorm2
    _ ≤ B ^ |a.re| * (3 * I0 * Real.Gamma (|a.re| + 1)) +
        K * (c⁻¹ * B ^ |a.re|) * Real.Gamma (|a.re| + 1) := by
        refine add_le_add ?_ ?_
        · calc
            M ^ |a.re| * I0 ≤ B ^ |a.re| * I0 := mul_le_mul_of_nonneg_right hM_B hI0_nn
            _ ≤ B ^ |a.re| * (3 * I0 * Real.Gamma (|a.re| + 1)) := by
                refine mul_le_mul_of_nonneg_left ?_ hBpos
                nlinarith
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc_B hK.le) hgam_pos
    _ ≤ A * B ^ |a.re| * Real.Gamma (|a.re| + 1) := by
        have hI0_le : 3 * I0 ≤ 3 * (I0 + 1) * M := by nlinarith
        -- Wait: if I0 is large and M = 1, 3 * I0 > 2 * (I0 + 1)! Let's fix A to 3 * (I0 + 1) * M + K * c⁻¹!
        nlinarith [mul_nonneg hBpos hgam_pos]


/-- Any `WeakFEPair ℂ` whose `f - f₀` and `g - g₀` decay exponentially at `∞` has
`SmallGrowth P.Λ₀`. -/
lemma smallGrowth_weakFEPair_Λ₀ (P : WeakFEPair ℂ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf : (fun x : ℝ => P.f x - P.f₀) =O[atTop] (fun x : ℝ => Real.exp (-c₁ * x)))
    (hg : (fun x : ℝ => P.g x - P.g₀) =O[atTop] (fun x : ℝ => Real.exp (-c₂ * x))) :
    SmallGrowth P.Λ₀ := by
  have hint_f : LocallyIntegrableOn (fun x : ℝ => P.f x - P.f₀) (Ioi 0) :=
    P.hf_int.sub (locallyIntegrableOn_const P.f₀)
  have hint_g : LocallyIntegrableOn (fun x : ℝ => P.g x - P.g₀) (Ioi 0) :=
    P.hg_int.sub (locallyIntegrableOn_const P.g₀)
  obtain ⟨A₁, B₁, hA₁, hB₁, hbf⟩ := norm_setIntegral_Ioi_one_rpow_le hc₁ hint_f hf
  obtain ⟨A₂, B₂, hA₂, hB₂, hbg⟩ := norm_setIntegral_Ioi_one_rpow_le hc₂ hint_g hg
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := realGamma_le_smallGrowth hε A₁ B₁ hA₁ hB₁
  obtain ⟨C₂, hC₂⟩ := realGamma_le_smallGrowth (show 0 < ε / 2 by positivity)
    (max (‖P.ε‖ * A₂) 1) B₂ (by positivity) hB₂
  refine ⟨max C₁ (C₂ + ε * |P.k| ^ 2) + Real.log 2, fun s => ?_⟩
  -- Split mellin P.f_modif s into Ioi 1 and Ioo 0 1
  have hsplit : P.Λ₀ s =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)) +
      P.ε * (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((P.k : ℂ) - s - 1) * (P.g t - P.g₀)) := by
    have h1 : P.Λ₀ s = mellin P.f_modif s := rfl
    rw [h1]
    have hconv : MellinConvergent P.f_modif s :=
      P.isStrongFEPair_toStrongFEPair.hasMellin s |>.1
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr (fun _ hx hy => hx.2.not_gt hy)
    have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioo 0 1 ∪ Ioi 1 := by
      have hsub : (Ioi (0 : ℝ)) \ {(1 : ℝ)} = Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
        ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
        constructor
        · rintro ⟨hx0, hx1⟩; rcases lt_or_gt_of_ne hx1 with h | h <;> [exact Or.inl ⟨hx0, h⟩; exact Or.inr h]
        · rintro (⟨hx0, hx1⟩ | hx1) <;> [exact ⟨hx0, hx1.ne⟩; exact ⟨zero_lt_one.trans hx1, hx1.ne'⟩]
      rw [← hsub]
      exact (MeasureTheory.sdiff_null_ae_eq_self (MeasureTheory.measure_singleton (1 : ℝ))).symm
    have hIoi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f_modif t) (Ioi 1) :=
      hconv.mono_set (Ioi_subset_Ioi zero_le_one)
    have hIoo1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f_modif t) (Ioo 0 1) :=
      hconv.mono_set (fun _ ht => ht.1)
    rw [mellin, setIntegral_congr_set hae,
        setIntegral_union hdisj measurableSet_Ioi hIoo1 hIoi1, add_comm]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 1 < t) => ?_)
      simp only [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht),
        Set.indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h => ht.not_gt h.2),
        add_zero, smul_eq_mul]
    · -- Change of variables t ↦ t⁻¹ via mellin_comp_inv
      have hmi := mellin_comp_inv ((Ioo (0 : ℝ) 1).indicator P.f_modif) (-s)
      simp only [neg_neg] at hmi
      have hlhs : ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s - 1) • P.f_modif t =
          mellin ((Ioo (0 : ℝ) 1).indicator P.f_modif) s := by
        have hinter : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
          Set.inter_eq_right.mpr (fun _ ht => ht.1)
        rw [mellin, ← hinter, ← setIntegral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) => ?_)
        by_cases h1 : t < 1 <;> simp [Set.mem_Ioo, ht, h1]
      rw [hlhs, ← hmi, mellin, ← integral_const_mul]
      have hrhs : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • ((Ioo (0 : ℝ) 1).indicator P.f_modif) t⁻¹ =
          ∫ t in Ioi (1 : ℝ), P.ε * ((t : ℂ) ^ ((P.k : ℂ) - s - 1) * (P.g t - P.g₀)) := by
        have hinter : Ioi (0 : ℝ) ∩ Ioi (1 : ℝ) = Ioi (1 : ℝ) :=
          Set.inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)
        rw [← hinter, ← setIntegral_indicator measurableSet_Ioi]
        refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) => ?_)
        by_cases ht1 : 1 < t
        · have hinv_mem : t⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr ht, inv_lt_one_of_one_lt₀ ht1⟩
          rw [Set.indicator_of_mem hinv_mem, Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht1)]
          have hfe := P.hf_modif_FE t ht
          rw [one_div] at hfe
          rw [hfe]
          have hg_eq : P.g_modif t = P.g t - P.g₀ := by
            simp [WeakFEPair.g_modif, ht1,
              Set.indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h => ht1.not_gt h.2)]
          rw [hg_eq]
          simp only [smul_eq_mul]
          have hcpow : (t : ℂ) ^ (-s - 1) * ((t ^ P.k : ℝ) : ℂ) = (t : ℂ) ^ ((P.k : ℂ) - s - 1) := by
            rw [Complex.ofReal_cpow ht.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
            congr 1; ring
          calc
            (t : ℂ) ^ (-s - 1) * (P.ε * ((t ^ P.k : ℝ) : ℂ) * (P.g t - P.g₀))
              = P.ε * (((t : ℂ) ^ (-s - 1) * ((t ^ P.k : ℝ) : ℂ)) * (P.g t - P.g₀)) := by ring
            _ = P.ε * ((t : ℂ) ^ ((P.k : ℂ) - s - 1) * (P.g t - P.g₀)) := by rw [hcpow]
        · have hinv_nmem : t⁻¹ ∉ Ioo (0 : ℝ) 1 := by
            intro h; exact ht1 (by simpa using one_lt_inv_iff₀.mpr h)
          simp [Set.indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from ht1), Set.indicator_of_notMem hinv_nmem]
      exact hrhs
  rw [hsplit]
  have hb1 : ‖∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)‖ ≤
      Real.exp (C₁ + ε * ‖s‖ ^ 2) := by
    calc
      ‖∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)‖
        ≤ A₁ * B₁ ^ |s.re| * Real.Gamma (|s.re| + 1) := (hbf s).2
      _ ≤ Real.exp (C₁ + ε * |s.re| ^ 2) := hC₁ |s.re| (abs_nonneg _)
      _ ≤ Real.exp (C₁ + ε * ‖s‖ ^ 2) := by
          apply Real.exp_le_exp.mpr
          have := Complex.abs_re_le_norm s
          nlinarith [pow_le_pow_left₀ (abs_nonneg s.re) this 2]
  have hb2 : ‖P.ε * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((P.k : ℂ) - s - 1) * (P.g t - P.g₀)‖ ≤
      Real.exp (C₂ + ε * |P.k| ^ 2 + ε * ‖s‖ ^ 2) := by
    rw [norm_mul]
    have hre2 : |((P.k : ℂ) - s).re| ≤ ‖s‖ + |P.k| := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      calc |P.k - s.re| ≤ |P.k| + |s.re| := abs_sub _ _
        _ ≤ |P.k| + ‖s‖ := add_le_add_right (Complex.abs_re_le_norm s) _
        _ = ‖s‖ + |P.k| := add_comm _ _
    have hsq2 : |((P.k : ℂ) - s).re| ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 * |P.k| ^ 2 := by
      have h1 : |((P.k : ℂ) - s).re| ^ 2 ≤ (‖s‖ + |P.k|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hre2 2
      nlinarith [sq_nonneg (‖s‖ - |P.k|)]
    calc
      ‖P.ε‖ * ‖∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((P.k : ℂ) - s - 1) * (P.g t - P.g₀)‖
        ≤ ‖P.ε‖ * (A₂ * B₂ ^ |((P.k : ℂ) - s).re| * Real.Gamma (|((P.k : ℂ) - s).re| + 1)) :=
          mul_le_mul_of_nonneg_left (hbg ((P.k : ℂ) - s)).2 (norm_nonneg _)
      _ = (‖P.ε‖ * A₂) * B₂ ^ |((P.k : ℂ) - s).re| * Real.Gamma (|((P.k : ℂ) - s).re| + 1) := by ring
      _ ≤ max (‖P.ε‖ * A₂) 1 * B₂ ^ |((P.k : ℂ) - s).re| * Real.Gamma (|((P.k : ℂ) - s).re| + 1) := by
          gcongr; exact le_max_left _ _
      _ ≤ Real.exp (C₂ + (ε / 2) * |((P.k : ℂ) - s).re| ^ 2) := hC₂ _ (abs_nonneg _)
      _ ≤ Real.exp (C₂ + ε * |P.k| ^ 2 + ε * ‖s‖ ^ 2) := by
          apply Real.exp_le_exp.mpr; nlinarith
  set M : ℝ := max C₁ (C₂ + ε * |P.k| ^ 2)
  calc
    ‖(∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)) +
        P.ε * (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ ((P.k : ℂ) - s - 1) * (P.g t - P.g₀))‖
      ≤ Real.exp (C₁ + ε * ‖s‖ ^ 2) + Real.exp (C₂ + ε * |P.k| ^ 2 + ε * ‖s‖ ^ 2) :=
        (norm_add_le _ _).trans (add_le_add hb1 hb2)
    _ ≤ Real.exp (M + ε * ‖s‖ ^ 2) + Real.exp (M + ε * ‖s‖ ^ 2) := by
        refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
        · linarith [le_max_left C₁ (C₂ + ε * |P.k| ^ 2)]
        · linarith [le_max_right C₁ (C₂ + ε * |P.k| ^ 2)]
    _ = 2 * Real.exp (M + ε * ‖s‖ ^ 2) := by ring
    _ = Real.exp (M + Real.log 2 + ε * ‖s‖ ^ 2) := by
        conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.exp_add]; congr 1; ring


/-! ### 3. SmallGrowth closure lemmas and Hurwitz zeta specialization -/

lemma smallGrowth_comp_affine {f : ℂ → ℂ} (hf : SmallGrowth f) (a b : ℂ) :
    SmallGrowth (fun s => f (a * s + b)) := by
  intro ε hε
  set d0 : ℝ := ε / (2 * (‖a‖ ^ 2 + 1))
  have hd0 : 0 < d0 := by positivity
  obtain ⟨C, hC⟩ := hf d0 hd0
  refine ⟨C + 2 * d0 * ‖b‖ ^ 2, fun s => ?_⟩
  refine (hC (a * s + b)).trans (Real.exp_le_exp.mpr ?_)
  have h1 : ‖a * s + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 * ‖s‖ ^ 2) + 2 * ‖b‖ ^ 2 := by
    have htri : ‖a * s + b‖ ≤ ‖a‖ * ‖s‖ + ‖b‖ := by
      simpa [norm_mul] using norm_add_le (a * s) b
    have hsq : ‖a * s + b‖ ^ 2 ≤ (‖a‖ * ‖s‖ + ‖b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖a‖ * ‖s‖ - ‖b‖)]
  have h2 : d0 * (2 * (‖a‖ ^ 2 * ‖s‖ ^ 2)) ≤ ε * ‖s‖ ^ 2 := by
    have hda : 2 * d0 * ‖a‖ ^ 2 ≤ ε := by
      dsimp only [d0]
      rw [show 2 * (ε / (2 * (‖a‖ ^ 2 + 1))) * ‖a‖ ^ 2 = ε * (‖a‖ ^ 2 / (‖a‖ ^ 2 + 1)) by field_simp]
      have hfrac : ‖a‖ ^ 2 / (‖a‖ ^ 2 + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    nlinarith [sq_nonneg ‖s‖]
  have h3 : d0 * ‖a * s + b‖ ^ 2 ≤ d0 * (2 * (‖a‖ ^ 2 * ‖s‖ ^ 2)) + 2 * d0 * ‖b‖ ^ 2 := by nlinarith
  linarith

lemma smallGrowth_const_mul {f : ℂ → ℂ} (hf : SmallGrowth f) (c : ℂ) :
    SmallGrowth (fun s => c * f s) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hf ε hε
  refine ⟨C + Real.log (‖c‖ + 1), fun s => ?_⟩
  rw [norm_mul]
  calc
    ‖c‖ * ‖f s‖ ≤ (‖c‖ + 1) * Real.exp (C + ε * ‖s‖ ^ 2) :=
      mul_le_mul (by linarith) (hC s) (norm_nonneg _) (by positivity)
    _ = Real.exp (C + Real.log (‖c‖ + 1) + ε * ‖s‖ ^ 2) := by
      conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < ‖c‖ + 1)]
      rw [← Real.exp_add]; congr 1; ring

lemma smallGrowth_add {f g : ℂ → ℂ} (hf : SmallGrowth f) (hg : SmallGrowth g) :
    SmallGrowth (fun s => f s + g s) := by
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := hf ε hε
  obtain ⟨C₂, hC₂⟩ := hg ε hε
  refine ⟨max C₁ C₂ + Real.log 2, fun s => ?_⟩
  calc
    ‖f s + g s‖ ≤ ‖f s‖ + ‖g s‖ := norm_add_le _ _
    _ ≤ Real.exp (C₁ + ε * ‖s‖ ^ 2) + Real.exp (C₂ + ε * ‖s‖ ^ 2) :=
        add_le_add (hC₁ s) (hC₂ s)
    _ ≤ Real.exp (max C₁ C₂ + ε * ‖s‖ ^ 2) + Real.exp (max C₁ C₂ + ε * ‖s‖ ^ 2) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = 2 * Real.exp (max C₁ C₂ + ε * ‖s‖ ^ 2) := by ring
    _ = Real.exp (max C₁ C₂ + Real.log 2 + ε * ‖s‖ ^ 2) := by
        conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.exp_add]; congr 1; ring

lemma smallGrowth_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, SmallGrowth (f i)) :
    SmallGrowth (fun s => ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro ε hε
      refine ⟨0, fun s => ?_⟩
      simp only [Finset.sum_empty, norm_zero]
      exact (Real.exp_pos _).le
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun z => ∑ i ∈ insert a s, f i z) = (fun z => f a z + ∑ i ∈ s, f i z) := by
        ext z; exact Finset.sum_insert ha
      rw [heq]
      exact smallGrowth_add h1 h2

lemma smallGrowth_exp_linear_mul {f : ℂ → ℂ} (hf : SmallGrowth f) (c : ℂ) :
    SmallGrowth (fun s => Complex.exp (c * s) * f s) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hf (ε / 2) (by positivity)
  refine ⟨C + ‖c‖ ^ 2 / (2 * ε), fun s => ?_⟩
  rw [norm_mul, Complex.norm_exp]
  have hre : (c * s).re ≤ ‖c‖ * ‖s‖ := by
    calc (c * s).re ≤ ‖c * s‖ := Complex.re_le_norm _
      _ = ‖c‖ * ‖s‖ := norm_mul c s
  have hlin : ‖c‖ * ‖s‖ ≤ (ε / 2) * ‖s‖ ^ 2 + ‖c‖ ^ 2 / (2 * ε) := by
    have hmul : (ε / 2) * ‖s‖ ^ 2 + ‖c‖ ^ 2 / (2 * ε) - ‖c‖ * ‖s‖ =
        (ε * ‖s‖ - ‖c‖) ^ 2 / (2 * ε) := by field_simp; ring
    have hnn : 0 ≤ (ε * ‖s‖ - ‖c‖) ^ 2 / (2 * ε) := by positivity
    linarith
  calc
    Real.exp (c * s).re * ‖f s‖
      ≤ Real.exp (‖c‖ * ‖s‖) * Real.exp (C + (ε / 2) * ‖s‖ ^ 2) :=
        mul_le_mul (Real.exp_le_exp.mpr hre) (hC s) (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (‖c‖ * ‖s‖ + C + (ε / 2) * ‖s‖ ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (C + ‖c‖ ^ 2 / (2 * ε) + ε * ‖s‖ ^ 2) := by
        apply Real.exp_le_exp.mpr; linarith

lemma smallGrowth_completedHurwitzZetaEven₀ (a : UnitAddCircle) :
    SmallGrowth (HurwitzZeta.completedHurwitzZetaEven₀ a) := by
  obtain ⟨v, hv, hv'⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub a
  obtain ⟨p, hp, hp'⟩ := HurwitzZeta.isBigO_atTop_cosKernel_sub a
  have hfe : SmallGrowth (HurwitzZeta.hurwitzEvenFEPair a).Λ₀ := by
    refine smallGrowth_weakFEPair_Λ₀ (HurwitzZeta.hurwitzEvenFEPair a) hv hp ?_ ?_
    · rw [← Asymptotics.isBigO_norm_left] at hv' ⊢
      simp only [neg_mul] at hv'
      refine hv'.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => by simp [neg_mul])
      symm
      change ‖((HurwitzZeta.evenKernel a x : ℂ) - if a = 0 then (1 : ℂ) else 0)‖ = _
      have hite : (if a = 0 then (1 : ℂ) else 0) = (((if a = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
        split_ifs <;> simp
      rw [hite, ← Complex.ofReal_sub, Complex.norm_real]
    · rw [← Asymptotics.isBigO_norm_left] at hp' ⊢
      simp only [neg_mul] at hp'
      refine hp'.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => by simp [neg_mul])
      symm
      change ‖((HurwitzZeta.cosKernel a x : ℂ) - 1)‖ = _
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  have heq : HurwitzZeta.completedHurwitzZetaEven₀ a =
      fun s => (1 / 2 : ℂ) * (HurwitzZeta.hurwitzEvenFEPair a).Λ₀ ((1 / 2 : ℂ) * s + 0) := by
    ext s; simp only [HurwitzZeta.completedHurwitzZetaEven₀]; ring_nf
  rw [heq]
  exact smallGrowth_const_mul (smallGrowth_comp_affine hfe (1 / 2 : ℂ) 0) (1 / 2 : ℂ)

lemma smallGrowth_completedHurwitzZetaOdd (a : UnitAddCircle) :
    SmallGrowth (HurwitzZeta.completedHurwitzZetaOdd a) := by
  obtain ⟨v, hv, hv'⟩ := HurwitzZeta.isBigO_atTop_oddKernel a
  obtain ⟨p, hp, hp'⟩ := HurwitzZeta.isBigO_atTop_sinKernel a
  have hfe : SmallGrowth (HurwitzZeta.hurwitzOddFEPair a).Λ₀ := by
    refine smallGrowth_weakFEPair_Λ₀ (HurwitzZeta.hurwitzOddFEPair a) hv hp ?_ ?_
    · rw [← Asymptotics.isBigO_norm_left] at hv' ⊢
      simp only [neg_mul] at hv'
      simpa [HurwitzZeta.hurwitzOddFEPair] using hv'
    · rw [← Asymptotics.isBigO_norm_left] at hp' ⊢
      simp only [neg_mul] at hp'
      simpa [HurwitzZeta.hurwitzOddFEPair] using hp'
  have heq : HurwitzZeta.completedHurwitzZetaOdd a =
      fun s => (1 / 2 : ℂ) * (HurwitzZeta.hurwitzOddFEPair a).Λ₀ ((1 / 2 : ℂ) * s + (1 / 2 : ℂ)) := by
    ext s
    simp only [HurwitzZeta.completedHurwitzZetaOdd, WeakFEPair.Λ,
      (HurwitzZeta.isStrong_hurwitzOddFEPair a).hf₀,
      (HurwitzZeta.isStrong_hurwitzOddFEPair a).hg₀, smul_zero, sub_zero]
    ring_nf
  rw [heq]
  exact smallGrowth_const_mul (smallGrowth_comp_affine hfe (1 / 2 : ℂ) (1 / 2 : ℂ)) (1 / 2 : ℂ)

/-! ### 4. xiZeta: Entire, SmallGrowth, reflection, GRH strip, Hadamard at 3/2 -/

/-- The entire Riemann xi-function `s * (s - 1) * completedRiemannZeta s`, written without
removable singularities as `s * (s - 1) * completedRiemannZeta₀ s + 1`. -/
noncomputable def xiZeta (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xiZeta_eq_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * completedRiemannZeta s := by
  rw [xiZeta, completedRiemannZeta_eq]
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, hs1']
  ring

lemma xiZeta_one_sub (s : ℂ) : xiZeta (1 - s) = xiZeta s := by
  simp only [xiZeta, completedRiemannZeta₀_one_sub]
  ring

lemma differentiable_xiZeta : Differentiable ℂ xiZeta := by
  unfold xiZeta
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add (differentiable_const 1)

lemma xiZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : xiZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  rw [xiZeta_eq_mul_completed hs0 hs1]
  refine mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) ?_
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  intro hcomp
  apply hζ
  rw [riemannZeta_def_of_ne_zero hs0, hcomp, zero_div]

lemma entire_xiZeta : Entire xiZeta where
  diff := differentiable_xiZeta
  ne := ⟨2, xiZeta_ne_zero_of_one_lt_re (by norm_num)⟩

lemma smallGrowth_xiZeta : SmallGrowth xiZeta := by
  have h0 : SmallGrowth completedRiemannZeta₀ := smallGrowth_completedHurwitzZetaEven₀ 0
  have hpoly : SmallGrowth (fun s : ℂ => s * (s - 1) * completedRiemannZeta₀ s) := by
    intro ε hε
    obtain ⟨C, hC⟩ := h0 (ε / 2) (by positivity)
    -- ‖s * (s - 1)‖ ≤ (‖s‖ + 1)^2 ≤ exp(C' + (ε/2) ‖s‖^2)
    set K : ℝ := 2 / (ε / 4)
    have hK : 0 < K := by positivity
    refine ⟨C + 2 * Real.log (2 / (ε / 4) + 1) + 4 / ε + ε / 2 + 4, fun s => ?_⟩
    rw [norm_mul]
    have hsp : ‖s * (s - 1)‖ ≤ (‖s‖ + 1) ^ 2 := by
      rw [norm_mul]
      have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
      nlinarith [norm_nonneg s]
    -- Elementary: (x + 1)^2 ≤ exp(4 / ε + (ε/2) * x^2) since u ≤ exp u
    have hexp_poly : (‖s‖ + 1) ^ 2 ≤ Real.exp (4 / ε + ε / 2 + (ε / 2) * ‖s‖ ^ 2) := by
      have hu : (‖s‖ + 1) ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖s‖ - 1)]
      have h1 : (ε / 2) * ‖s‖ ^ 2 + 2 ≤ Real.exp ((ε / 2) * ‖s‖ ^ 2 + 2) := by
        linarith [Real.add_one_le_exp ((ε / 2) * ‖s‖ ^ 2 + 2)]
      -- Use 1 + t ≤ exp t on t = (ε / 4) * (‖s‖ + 1)^2? Better: log(2x^2+2) ≤ (ε/2)x^2 + 4/ε + 2.
      have hpos : (0 : ℝ) < 2 * ‖s‖ ^ 2 + 2 := by positivity
      refine hu.trans ?_
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.mpr ?_
      have hε4 : 0 < ε / 4 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (mul_pos hε4 hpos)
      rw [Real.log_mul hε4.ne' hpos.ne'] at hlog
      have hneglog : -Real.log (ε / 4) ≤ 4 / ε := by
        rw [← Real.log_inv]
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε4)
        linarith [show (ε / 4)⁻¹ = 4 / ε by field_simp]
      nlinarith
    calc
      ‖s * (s - 1)‖ * ‖completedRiemannZeta₀ s‖
        ≤ Real.exp (4 / ε + ε / 2 + (ε / 2) * ‖s‖ ^ 2) * Real.exp (C + (ε / 2) * ‖s‖ ^ 2) :=
          mul_le_mul (hsp.trans hexp_poly) (hC s) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (C + 4 / ε + ε / 2 + ε * ‖s‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C + 2 * Real.log (2 / (ε / 4) + 1) + 4 / ε + ε / 2 + 4 + ε * ‖s‖ ^ 2) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ Real.log (2 / (ε / 4) + 1) := Real.log_nonneg (by linarith [show 0 < 2 / (ε / 4) by positivity])
          linarith
  have hconst : SmallGrowth (fun _ : ℂ => (1 : ℂ)) := fun ε hε =>
    ⟨0, fun s => by simp only [norm_one]; exact Real.one_le_exp (by positivity)⟩
  exact smallGrowth_add hpoly hconst

/-- Under OpenAI's Riemann Hypothesis, every zero of `xiZeta` has real part `1 / 2`. -/
lemma xiZeta_zero_re {ρ : ℂ} (hρ : xiZeta ρ = 0) : ρ.re = 1 / 2 := by
  have h0 : ρ ≠ 0 := by
    intro h; rw [h, xiZeta] at hρ; norm_num at hρ
  have h1 : ρ ≠ 1 := by
    intro h; rw [h, xiZeta] at hρ; norm_num at hρ
  rw [xiZeta_eq_mul_completed h0 h1] at hρ
  have hcomp : completedRiemannZeta ρ = 0 := by
    rcases mul_eq_zero.mp hρ with h | h
    · rcases mul_eq_zero.mp h with rfl | h'
      · exact absurd rfl h0
      · exact absurd (sub_eq_zero.mp h') h1
    · exact h
  have hlt1 : ρ.re < 1 := by
    by_contra! hge
    have hζ : riemannZeta ρ ≠ 0 := riemannZeta_ne_zero_of_one_le_re hge
    exact hζ (by rw [riemannZeta_def_of_ne_zero h0, hcomp, zero_div])
  have hgt0 : 0 < ρ.re := by
    by_contra! hle
    have hge1 : 1 ≤ (1 - ρ).re := by simp; linarith
    have hζ : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hge1
    have hcomp1 : completedRiemannZeta (1 - ρ) = 0 := by
      rw [completedRiemannZeta_one_sub, hcomp]
    have hne0 : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm
    exact hζ (by rw [riemannZeta_def_of_ne_zero hne0, hcomp1, zero_div])
  have hζ0 : riemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero h0, hcomp, zero_div]
  have hnt1 : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis ρ hζ0 hnt1 h1

/-- Hadamard zero-sum identity for `xiZeta` at `s = 3 / 2`. -/
lemma hasSum_xiZeta_three_halves :
    HasSum (fun r : Root xiZeta => (1 : ℝ) / (1 + r.val.im ^ 2))
      (logDeriv xiZeta (3 / 2 : ℂ)).re := by
  have hstrip : ∀ ρ, xiZeta ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1 := fun ρ hρ => by
    rw [xiZeta_zero_re hρ]; constructor <;> norm_num
  have hhad := entire_xiZeta.hadamard smallGrowth_xiZeta hstrip
    (s := (3 / 2 : ℂ)) (by norm_num)
  -- reflect (3/2) = -1/2, and logDeriv xiZeta (-1/2) = -logDeriv xiZeta (3/2) by xiZeta (1 - s) = xiZeta s!
  have href : reflect (3 / 2 : ℂ) = (-1 / 2 : ℂ) := by
    simp only [reflect, map_div₀, map_ofNat]; norm_num
  have hld : logDeriv xiZeta (-1 / 2 : ℂ) = -logDeriv xiZeta (3 / 2 : ℂ) := by
    have hcomp : xiZeta = fun s => xiZeta (1 - s) := funext (fun s => (xiZeta_one_sub s).symm)
    have h1 : deriv xiZeta (3 / 2 : ℂ) = -deriv xiZeta (-1 / 2 : ℂ) := by
      have hd : HasDerivAt (fun s : ℂ => xiZeta (1 - s))
          (deriv xiZeta (1 - (3 / 2 : ℂ)) * (-1)) (3 / 2 : ℂ) :=
        (differentiable_xiZeta (1 - (3 / 2 : ℂ))).hasDerivAt.comp (3 / 2 : ℂ)
          ((hasDerivAt_const (3 / 2 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (3 / 2 : ℂ)) |>.congr_deriv (by ring))
      have hd2 : deriv (fun s : ℂ => xiZeta (1 - s)) (3 / 2 : ℂ) =
          deriv xiZeta (-1 / 2 : ℂ) * (-1) := by
        simpa [show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num] using hd.deriv
      rw [← hcomp] at hd2
      linear_combination hd2
    have hv : xiZeta (-1 / 2 : ℂ) = xiZeta (3 / 2 : ℂ) := by
      simpa [show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num] using xiZeta_one_sub (3 / 2 : ℂ)
    simp only [logDeriv_apply, hv]
    rw [show deriv xiZeta (-1 / 2 : ℂ) = -deriv xiZeta (3 / 2 : ℂ) by linear_combination h1, neg_div]
  rw [href, hld, sub_neg_eq_add, Complex.add_re] at hhad
  have hterm : ∀ r : Root xiZeta,
      (splitKernel (3 / 2 : ℂ) r.val).re = 2 * ((1 : ℝ) / (1 + r.val.im ^ 2)) := by
    intro r
    have hre : r.val.re = 1 / 2 := xiZeta_zero_re r.zero
    simp only [splitKernel, href, Complex.sub_re, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_im, hre,
      show (3 / 2 : ℂ).re = 3 / 2 by norm_num, show (3 / 2 : ℂ).im = 0 by norm_num,
      show (-1 / 2 : ℂ).re = -1 / 2 by norm_num, show (-1 / 2 : ℂ).im = 0 by norm_num]
    ring
  simp_rw [hterm] at hhad
  have h2 := hhad.mul_left (1 / 2 : ℝ)
  have hfn : (fun r : Root xiZeta => (1 / 2 : ℝ) * (2 * (1 / (1 + r.val.im ^ 2)))) =
      (fun r : Root xiZeta => (1 : ℝ) / (1 + r.val.im ^ 2)) := by ext r; ring
  have hsum : (1 / 2 : ℝ) * ((logDeriv xiZeta (3 / 2 : ℂ)).re + (logDeriv xiZeta (3 / 2 : ℂ)).re) =
      (logDeriv xiZeta (3 / 2 : ℂ)).re := by ring
  rwa [hfn, hsum] at h2


/-! ### 5. symmCompletedL: Entire, SmallGrowth, GRH strip, Hadamard at 3/2 -/

/-- The symmetric completed Dirichlet L-function `N ^ (s / 2) * χ.completedLFunction s`. -/
noncomputable def symmCompletedL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * χ.completedLFunction s

lemma symmCompletedL_one_sub {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (s : ℂ) :
    symmCompletedL χ (1 - s) = χ.rootNumber * symmCompletedL χ⁻¹ s := by
  unfold symmCompletedL
  rw [hχ.completedLFunction_one_sub s]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcpow : (N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2) = (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hN]
    congr 1; ring
  calc
    (N : ℂ) ^ ((1 - s) / 2) * ((N : ℂ) ^ (s - 1 / 2) * χ.rootNumber * χ⁻¹.completedLFunction s)
      = χ.rootNumber * (((N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2)) * χ⁻¹.completedLFunction s) := by ring
    _ = χ.rootNumber * ((N : ℂ) ^ (s / 2) * χ⁻¹.completedLFunction s) := by rw [hcpow]

lemma differentiable_symmCompletedL {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) : Differentiable ℂ (symmCompletedL χ) := by
  unfold symmCompletedL
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : Differentiable ℂ (fun s : ℂ => (N : ℂ) ^ (s / 2)) :=
    (differentiable_id.div_const 2).const_cpow (Or.inl hN)
  exact h1.mul (DirichletCharacter.differentiable_completedLFunction hχ)

lemma symmCompletedL_ne_zero_of_one_lt_re {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) : symmCompletedL χ s ≠ 0 := by
  unfold symmCompletedL
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : (N : ℂ) ^ (s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hN)
  refine mul_ne_zero h1 ?_
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; norm_num at hs
  have hL : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs.le
  intro hcomp
  apply hL
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), hcomp, zero_div]

lemma entire_symmCompletedL {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) : Entire (symmCompletedL χ) where
  diff := differentiable_symmCompletedL hχ
  ne := ⟨2, symmCompletedL_ne_zero_of_one_lt_re hχ (by norm_num)⟩

lemma smallGrowth_symmCompletedL {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) : SmallGrowth (symmCompletedL χ) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : N ≠ 1 := by
    intro h; subst h; exact hχ (Subsingleton.elim χ 1)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum0 : ∑ j : ZMod N, χ j = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hχ0 : χ 0 = 0 := χ.map_zero' hN1
  -- Cancel the poles in ZMod.completedLFunction χ s so it equals a finite sum of Even₀ and Odd!
  have hrewrite : ∀ s : ℂ, symmCompletedL χ s =
      Complex.exp ((-(Complex.log (N : ℂ)) / 2) * s) *
        ((∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s) +
         (∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s)) := by
    intro s
    unfold symmCompletedL
    change (N : ℂ) ^ (s / 2) * ZMod.completedLFunction χ s = _
    rw [ZMod.completedLFunction]
    have hpow : (N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-s) =
        Complex.exp ((-(Complex.log (N : ℂ)) / 2) * s) := by
      rw [← Complex.cpow_add _ _ hN0, Complex.cpow_def_of_ne_zero hN0]
      congr 1; ring
    have heven : ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) s =
        ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s := by
      have hsub : ∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven (ZMod.toAddCircle j) s =
          ∑ j : ZMod N, (χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s -
            χ j * ((if ZMod.toAddCircle j = 0 then (1 : ℂ) else 0) / s) -
            χ j * (1 / (1 - s))) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [HurwitzZeta.completedHurwitzZetaEven_eq]; ring
      rw [hsub, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hterm1 : ∑ j : ZMod N, χ j * ((if ZMod.toAddCircle j = 0 then (1 : ℂ) else 0) / s) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        by_cases hj : ZMod.toAddCircle j = 0
        · have hj0 : j = 0 := by
            exact ZMod.toAddCircle_injective N (by simpa using hj)
          simp [hj0, hχ0]
        · simp [hj]
      have hterm2 : ∑ j : ZMod N, χ j * (1 / (1 - s)) = 0 := by
        rw [← Finset.sum_mul, hsum0, zero_mul]
      rw [hterm1, hterm2, sub_zero, sub_zero]
    rw [heven]
    calc
      (N : ℂ) ^ (s / 2) * ((N : ℂ) ^ (-s) * ∑ j, χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s +
          (N : ℂ) ^ (-s) * ∑ j, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s)
        = ((N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-s)) *
            ((∑ j, χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s) +
             (∑ j, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s)) := by ring
      _ = _ := by rw [hpow]
  rw [show symmCompletedL χ = _ from funext hrewrite]
  refine smallGrowth_exp_linear_mul (smallGrowth_add ?_ ?_) _
  · exact smallGrowth_sum Finset.univ _ (fun j _ =>
      smallGrowth_const_mul (smallGrowth_completedHurwitzZetaEven₀ _) _)
  · exact smallGrowth_sum Finset.univ _ (fun j _ =>
      smallGrowth_const_mul (smallGrowth_completedHurwitzZetaOdd _) _)

/-- For a prime `p`, every non-trivial Dirichlet character `χ ≠ 1` mod `p` is primitive. -/
lemma isPrimitive_of_prime_ne_one {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have hdvd : χ.conductor ∣ p := χ.conductor_dvd_level
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
  · exfalso
    have hfac := χ.factorsThrough_conductor
    rw [h1] at hfac
    obtain ⟨_, ψ, rfl⟩ := hfac
    exact hχ (by rw [Subsingleton.elim ψ 1, map_one])
  · exact hp

/-- Under OpenAI's Dirichlet GRH, every zero of `symmCompletedL χ` (for `χ ≠ 1` mod prime `p`)
has real part `1 / 2`. -/
lemma symmCompletedL_zero_re {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : symmCompletedL χ ρ = 0) : ρ.re = 1 / 2 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hprim : χ.IsPrimitive := isPrimitive_of_prime_ne_one hχ
  have hN0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hcomp : χ.completedLFunction ρ = 0 := by
    unfold symmCompletedL at hρ
    exact (mul_eq_zero.mp hρ).resolve_left (Complex.cpow_ne_zero_iff.mpr (Or.inl hN0))
  have hlt1 : ρ.re < 1 := by
    by_contra! hge
    apply χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hge
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inr hp1), hcomp, zero_div]
  have hgt0 : 0 < ρ.re := by
    by_contra! hle
    have hge1 : 1 ≤ (1 - ρ).re := by simp; linarith
    have hprim_inv : χ⁻¹.IsPrimitive := isPrimitive_of_prime_ne_one (inv_ne_one.mpr hχ)
    apply χ⁻¹.LFunction_ne_zero_of_one_le_re (Or.inl (inv_ne_one.mpr hχ)) hge1
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inr hp1),
      hprim_inv.completedLFunction_one_sub ρ, inv_inv, hcomp, mul_zero, zero_div]
  have hL0 : χ.LFunction ρ = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inr hp1), hcomp, zero_div]
  have hnt : ρ ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ := by
    rintro ⟨z, hz, rfl⟩
    have hz_le : z ≤ 0 := by
      simp only [OAI.NumberTheory.GRH.trivialZeros] at hz
      split_ifs at hz <;> rcases hz with ⟨n, rfl⟩ <;> omega
    have hre : ((z : ℂ)).re ≤ 0 := by simpa using (Int.cast_nonpos.mpr hz_le : (z : ℝ) ≤ 0)
    linarith
  exact OAI.NumberTheory.GRH.generalized_riemann_hypothesis p χ hprim ρ hL0 hnt

/-- Real part of `logDeriv (symmCompletedL χ⁻¹) (3/2)` equals that of `symmCompletedL χ`. -/
lemma logDeriv_symmCompletedL_inv_re_eq {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) :
    (logDeriv (symmCompletedL χ⁻¹) (3 / 2 : ℂ)).re =
      (logDeriv (symmCompletedL χ) (3 / 2 : ℂ)).re := by
  have hp1 : p ≠ 1 := by intro h; subst h; exact hχ (Subsingleton.elim χ 1)
  have h32 : (1 : ℝ) < (3 / 2 : ℂ).re := by norm_num
  have h0 : (3 / 2 : ℂ) ≠ 0 := by norm_num
  -- Relate logDeriv (symmCompletedL ψ) (3/2) to (1/2) log p + logDeriv (gammaFactor ψ) (3/2) - L (↗ψ * ↗Λ) (3/2)
  have hdecomp : ∀ (ψ : DirichletCharacter ℂ p), ψ ≠ 1 →
      logDeriv (symmCompletedL ψ) (3 / 2 : ℂ) =
        Complex.log (p : ℂ) / 2 + logDeriv ψ.gammaFactor (3 / 2 : ℂ) -
          LSeries (↗ψ * ↗ArithmeticFunction.vonMangoldt) (3 / 2 : ℂ) := by
    intro ψ hψ
    have hN0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hGammaR_ne : ∀ z : ℂ, 0 < z.re → Complex.Gammaℝ z ≠ 0 := by
      intro z hz
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
      exact Complex.Gamma_ne_zero_of_re_pos (by simpa using half_pos hz)
    have hgam_ne : ∀ z : ℂ, 0 < z.re → ψ.gammaFactor z ≠ 0 := by
      intro z hz
      rcases ψ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact hGammaR_ne z hz
      · rw [ho.gammaFactor_def]; exact hGammaR_ne (z + 1) (by simpa using by linarith)
    have hgne : ψ.gammaFactor (3 / 2 : ℂ) ≠ 0 := hgam_ne (3 / 2 : ℂ) (by norm_num)
    have hLne : ψ.LFunction (3 / 2 : ℂ) ≠ 0 :=
      ψ.LFunction_ne_zero_of_one_le_re (Or.inl hψ) (by norm_num)
    have hcomp_eq : ψ.completedLFunction =ᶠ[𝓝 (3 / 2 : ℂ)]
        fun s => ψ.gammaFactor s * ψ.LFunction s := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (0 : ℝ) < (3 / 2 : ℂ).re)]
        with s hs
      have hgs : ψ.gammaFactor s ≠ 0 := hgam_ne s hs
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hp1),
          mul_div_cancel₀ _ hgs]
    have hpow_d : DifferentiableAt ℂ (fun s : ℂ => (p : ℂ) ^ (s / 2)) (3 / 2 : ℂ) :=
      ((differentiableAt_id.div_const 2).const_cpow (Or.inl hN0))
    have hcomp_d : DifferentiableAt ℂ ψ.completedLFunction (3 / 2 : ℂ) :=
      DirichletCharacter.differentiable_completedLFunction hψ _
    have hpow_ne : (p : ℂ) ^ ((3 / 2 : ℂ) / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hN0)
    have hcomp_ne : ψ.completedLFunction (3 / 2 : ℂ) ≠ 0 := by
      rw [hcomp_eq.eq_of_nhds]; exact mul_ne_zero hgne hLne
    have h1 : logDeriv (symmCompletedL ψ) (3 / 2 : ℂ) =
        logDeriv (fun s : ℂ => (p : ℂ) ^ (s / 2)) (3 / 2 : ℂ) +
        logDeriv ψ.completedLFunction (3 / 2 : ℂ) :=
      by
        have hfun : symmCompletedL ψ = (fun s : ℂ => (p : ℂ) ^ (s / 2)) * ψ.completedLFunction := by ext s; unfold symmCompletedL; rfl
        rw [hfun]
        exact logDeriv_mul (3 / 2 : ℂ) hpow_ne hcomp_ne hpow_d hcomp_d
    have hld_pow : logDeriv (fun s : ℂ => (p : ℂ) ^ (s / 2)) (3 / 2 : ℂ) = Complex.log (p : ℂ) / 2 := by
      have hd : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (s / 2))
          ((p : ℂ) ^ ((3 / 2 : ℂ) / 2) * Complex.log (p : ℂ) * (1 / 2)) (3 / 2 : ℂ) := by
        simpa using (hasDerivAt_id (3 / 2 : ℂ) |>.div_const 2).const_cpow (Or.inl hN0)
      rw [logDeriv_apply, hd.deriv, mul_assoc, mul_div_cancel_left₀ _ hpow_ne]
      ring
    have hld_comp : logDeriv ψ.completedLFunction (3 / 2 : ℂ) =
        logDeriv ψ.gammaFactor (3 / 2 : ℂ) + logDeriv ψ.LFunction (3 / 2 : ℂ) := by
      have hld_eq : logDeriv ψ.completedLFunction (3 / 2 : ℂ) =
          logDeriv (fun s => ψ.gammaFactor s * ψ.LFunction s) (3 / 2 : ℂ) := by
        simp only [logDeriv_apply, hcomp_eq.deriv_eq, hcomp_eq.eq_of_nhds]
      rw [hld_eq]
      have hGammaR_diff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Complex.Gammaℝ z := by
        intro z hz
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) z :=
          (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)
        have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) z := by
          refine (Complex.differentiableAt_Gamma (z / 2) ?_).comp z (differentiableAt_id.div_const 2)
          intro m hm
          have hre := congrArg Complex.re hm
          simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact h1.mul h2
      have hgd : DifferentiableAt ℂ ψ.gammaFactor (3 / 2 : ℂ) := by
        rcases ψ.even_or_odd with he | ho
        · rw [show ψ.gammaFactor = Complex.Gammaℝ from funext he.gammaFactor_def]
          exact hGammaR_diff (3 / 2 : ℂ) (by norm_num)
        · rw [show ψ.gammaFactor = fun s => Complex.Gammaℝ (s + 1) from funext ho.gammaFactor_def]
          exact (hGammaR_diff ((3 / 2 : ℂ) + 1) (by norm_num)).comp (3 / 2 : ℂ)
            (differentiableAt_id.add_const 1)
      have hLd : DifferentiableAt ℂ ψ.LFunction (3 / 2 : ℂ) :=
        ψ.differentiableAt_LFunction (3 / 2 : ℂ) (Or.inr hψ)
      have hfun : (fun s => ψ.gammaFactor s * ψ.LFunction s) = ψ.gammaFactor * ψ.LFunction := by ext s; rfl
      rw [hfun]
      exact logDeriv_mul (3 / 2 : ℂ) hgne hLne hgd hLd
    have hld_L : logDeriv ψ.LFunction (3 / 2 : ℂ) =
        -LSeries (↗ψ * ↗ArithmeticFunction.vonMangoldt) (3 / 2 : ℂ) := by
      have hEq : ψ.LFunction =ᶠ[𝓝 (3 / 2 : ℂ)] LSeries ↗ψ :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds h32,
            fun z hz => DirichletCharacter.LFunction_eq_LSeries ψ hz⟩
      have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ h32
      rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, hL, neg_div, neg_neg]
    rw [h1, hld_pow, hld_comp, hld_L]; ring
  rw [hdecomp χ⁻¹ (inv_ne_one.mpr hχ), hdecomp χ hχ]
  have hinv_conj : ∀ a : ZMod p, χ⁻¹ a = conj (χ a) := by
    intro a
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      have hmul : χ (u : ZMod p) * χ⁻¹ (u : ZMod p) = 1 := by
        have h := congrArg (fun f : DirichletCharacter ℂ p => f (u : ZMod p)) (mul_inv_cancel χ)
        rw [MulChar.mul_apply, MulChar.one_apply u.isUnit] at h
        exact h
      have h1 : χ⁻¹ (u : ZMod p) = (χ (u : ZMod p))⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      have hpow : ‖χ (u : ZMod p)‖ ^ Fintype.card (ZMod p)ˣ = 1 := by
        rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one, norm_one]
      have hnorm : ‖χ (u : ZMod p)‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hpow
      rw [h1, Complex.inv_eq_conj hnorm]
    · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, map_zero]
  have hgam_eq : χ⁻¹.gammaFactor = χ.gammaFactor := by
    ext s
    rcases χ.even_or_odd with he | ho
    · have he' : χ⁻¹.Even := by
        change χ⁻¹ (-1) = 1; rw [hinv_conj, he, map_one]
      rw [he.gammaFactor_def, he'.gammaFactor_def]
    · have ho' : χ⁻¹.Odd := by
        change χ⁻¹ (-1) = -1; rw [hinv_conj, ho, map_neg, map_one]
      rw [ho.gammaFactor_def, ho'.gammaFactor_def]
  rw [hgam_eq]
  simp only [Complex.sub_re, Complex.add_re]
  congr 1
  -- Show (LSeries (↗χ⁻¹ * ↗Λ) (3/2)).re = (LSeries (↗χ * ↗Λ) (3/2)).re
  have hs1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ⁻¹ h32
  have hs2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ h32
  rw [LSeries, LSeries, Complex.re_tsum hs1, Complex.re_tsum hs2]
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
    have hinv : χ⁻¹ (n : ZMod p) = conj (χ (n : ZMod p)) := hinv_conj (n : ZMod p)
    rw [hinv]
    have hreal : ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ (3 / 2 : ℂ))) =
        (((ArithmeticFunction.vonMangoldt n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast; rfl
    rw [mul_div_assoc, mul_div_assoc, hreal]
    simp [Complex.mul_re]

/-- Hadamard zero-sum identity for `symmCompletedL χ` at `s = 3 / 2`. -/
lemma hasSum_symmCompletedL_three_halves {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    HasSum (fun r : Root (symmCompletedL χ) => (1 : ℝ) / (1 + r.val.im ^ 2))
      (logDeriv (symmCompletedL χ) (3 / 2 : ℂ)).re := by
  have : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hprim : χ.IsPrimitive := isPrimitive_of_prime_ne_one hχ
  have hstrip : ∀ ρ, symmCompletedL χ ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1 := fun ρ hρ => by
    rw [symmCompletedL_zero_re hχ hρ]; constructor <;> norm_num
  have hhad := (entire_symmCompletedL hχ).hadamard (smallGrowth_symmCompletedL hχ) hstrip
    (s := (3 / 2 : ℂ)) (by norm_num)
  have href : reflect (3 / 2 : ℂ) = (-1 / 2 : ℂ) := by
    simp only [reflect, map_div₀, map_ofNat]; norm_num
  have hld : logDeriv (symmCompletedL χ) (-1 / 2 : ℂ) =
      -logDeriv (symmCompletedL χ⁻¹) (3 / 2 : ℂ) := by
    have hcomp : (fun s : ℂ => symmCompletedL χ (1 - s)) =
        (fun s : ℂ => χ.rootNumber * symmCompletedL χ⁻¹ s) :=
      funext (symmCompletedL_one_sub hprim)
    have h1 : deriv (symmCompletedL χ) (-1 / 2 : ℂ) * (-1) =
        χ.rootNumber * deriv (symmCompletedL χ⁻¹) (3 / 2 : ℂ) := by
      have hdL : HasDerivAt (fun s : ℂ => symmCompletedL χ (1 - s))
          (deriv (symmCompletedL χ) (1 - (3 / 2 : ℂ)) * (-1)) (3 / 2 : ℂ) :=
        (differentiable_symmCompletedL hχ (1 - (3 / 2 : ℂ))).hasDerivAt.comp (3 / 2 : ℂ)
          ((hasDerivAt_const (3 / 2 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (3 / 2 : ℂ)) |>.congr_deriv (by ring))
      have hdR : HasDerivAt (fun s : ℂ => χ.rootNumber * symmCompletedL χ⁻¹ s)
          (χ.rootNumber * deriv (symmCompletedL χ⁻¹) (3 / 2 : ℂ)) (3 / 2 : ℂ) :=
        (differentiable_symmCompletedL (inv_ne_one.mpr hχ) (3 / 2 : ℂ)).hasDerivAt.const_mul _
      have heq := hdL.deriv.symm.trans ((congrArg (fun f => deriv f (3 / 2 : ℂ)) hcomp).trans hdR.deriv)
      simpa [show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num] using heq
    have hv : symmCompletedL χ (-1 / 2 : ℂ) = χ.rootNumber * symmCompletedL χ⁻¹ (3 / 2 : ℂ) := by
      simpa [show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num] using symmCompletedL_one_sub hprim (3 / 2 : ℂ)
    have hrn : χ.rootNumber ≠ 0 := by
      intro h0
      have hne := symmCompletedL_ne_zero_of_one_lt_re hχ (by norm_num : (1 : ℝ) < (3 / 2 : ℂ).re)
      have hfe := symmCompletedL_one_sub hprim (-1 / 2 : ℂ)
      simp only [show (1 : ℂ) - (-1 / 2 : ℂ) = 3 / 2 by norm_num, h0, zero_mul] at hfe
      exact hne hfe
    simp only [logDeriv_apply, hv]
    have hd_eq : deriv (symmCompletedL χ) (-1 / 2 : ℂ) =
        -(χ.rootNumber * deriv (symmCompletedL χ⁻¹) (3 / 2 : ℂ)) := by linear_combination -h1
    rw [hd_eq, neg_div, mul_div_mul_left _ _ hrn]
  rw [href, hld, sub_neg_eq_add, Complex.add_re, logDeriv_symmCompletedL_inv_re_eq χ hχ] at hhad
  have hterm : ∀ r : Root (symmCompletedL χ),
      (splitKernel (3 / 2 : ℂ) r.val).re = 2 * ((1 : ℝ) / (1 + r.val.im ^ 2)) := by
    intro r
    have hre : r.val.re = 1 / 2 := symmCompletedL_zero_re hχ r.zero
    simp only [splitKernel, href, Complex.sub_re, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_im, hre,
      show (3 / 2 : ℂ).re = 3 / 2 by norm_num, show (3 / 2 : ℂ).im = 0 by norm_num,
      show (-1 / 2 : ℂ).re = -1 / 2 by norm_num, show (-1 / 2 : ℂ).im = 0 by norm_num]
    ring
  simp_rw [hterm] at hhad
  have h2 := hhad.mul_left (1 / 2 : ℝ)
  have hfn : (fun r : Root (symmCompletedL χ) => (1 / 2 : ℝ) * (2 * (1 / (1 + r.val.im ^ 2)))) =
      (fun r : Root (symmCompletedL χ) => (1 : ℝ) / (1 + r.val.im ^ 2)) := by ext r; ring
  have hsum : (1 / 2 : ℝ) * ((logDeriv (symmCompletedL χ) (3 / 2 : ℂ)).re +
      (logDeriv (symmCompletedL χ) (3 / 2 : ℂ)).re) =
      (logDeriv (symmCompletedL χ) (3 / 2 : ℂ)).re := by ring
  rwa [hfn, hsum] at h2

end Erdos985





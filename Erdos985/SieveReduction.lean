module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem #985 — Algebraic & Sieve Reduction (McGown–Treviño–Trudgian 2016)

Formalizes the elementary and combinatorial-sieve core of:
- K. McGown, E. Treviño, T. Trudgian, *Resolving Grosswald's conjecture on GRH*,
  Funct. Approx. Comment. Math. 55 (2016), 215–225 (arXiv:1508.05182).

Every theorem in this file is proved unconditionally with zero sorry, zero native_decide,
and standard Lean axioms only. The analytic input from GRH (Bach 1997, Lemma 2.1) is
formulated explicitly as the proposition BachLemma1.
-/

namespace Erdos985

/-- An integer n is e-free modulo p if p does not divide n and n is not a d-th power mod p
for any divisor d | e with d > 1. -/
def IsEFree (p e n : ℕ) : Prop :=
  (n : ZMod p) ≠ 0 ∧ ∀ d : ℕ, d ∣ e → 1 < d → ¬ ∃ y : ZMod p, y ^ d = (n : ZMod p)

/-- Indicator function f_e(n) ∈ {0, 1} for e-freeness modulo p. -/
noncomputable def fInd (p e n : ℕ) : ℝ :=
  by classical exact if IsEFree p e n then 1 else 0

theorem fInd_nonneg (p e n : ℕ) : 0 ≤ fInd p e n := by
  unfold fInd; split_ifs <;> norm_num

theorem fInd_le_one (p e n : ℕ) : fInd p e n ≤ 1 := by
  unfold fInd; split_ifs <;> norm_num

/-- If e₁ ∣ e₂, then e₂-freeness implies e₁-freeness. -/
theorem IsEFree.of_dvd {p e₁ e₂ n : ℕ} (hd : e₁ ∣ e₂) (h : IsEFree p e₂ n) : IsEFree p e₁ n :=
  ⟨h.1, fun d hde hd1 => h.2 d (dvd_trans hde hd) hd1⟩

/-- For a prime p and (n : ZMod p) ≠ 0, n is a primitive root mod p if and only if
n is (p - 1)-free modulo p. -/
theorem orderOf_eq_sub_one_iff_isEFree {p n : ℕ} (hp : p.Prime) (hn : (n : ZMod p) ≠ 0) :
    orderOf (n : ZMod p) = p - 1 ↔ IsEFree p (p - 1) n := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hord
    refine ⟨hn, fun d hd hd1 ⟨y, hy⟩ => ?_⟩
    have hy0 : y ≠ 0 := by
      intro h0; subst h0
      have : (0 : ZMod p) ^ d = 0 := zero_pow (by omega)
      rw [this] at hy; exact hn hy.symm
    have hpow : (n : ZMod p) ^ ((p - 1) / d) = 1 := by
      rw [← hy, ← pow_mul, Nat.mul_div_cancel' hd]
      exact ZMod.pow_card_sub_one_eq_one hy0
    have hdvd : orderOf (n : ZMod p) ∣ (p - 1) / d := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hdiv_pos : 0 < (p - 1) / d := Nat.div_pos (Nat.le_of_dvd hp1 hd) (by omega)
    have hle : p - 1 ≤ (p - 1) / d := Nat.le_of_dvd hdiv_pos hdvd
    have hlt : (p - 1) / d < p - 1 := Nat.div_lt_self hp1 hd1
    omega
  · intro ⟨_, hfree⟩
    have hpow_one : (n : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hn
    have hord_dvd : orderOf (n : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow_one
    by_contra hne
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hlt : orderOf (n : ZMod p) < p - 1 :=
      lt_of_le_of_ne (Nat.le_of_dvd hp1 hord_dvd) hne
    obtain ⟨d, hd_eq⟩ := hord_dvd
    have hd1 : 1 < d := by
      by_contra hle
      have : d ≤ 1 := by omega
      interval_cases d
      · simp at hd_eq; omega
      · simp at hd_eq; omega
    have hd_dvd : d ∣ p - 1 := ⟨orderOf (n : ZMod p), by linarith⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    let u : (ZMod p)ˣ := Units.mk0 (n : ZMod p) hn
    obtain ⟨k, hk⟩ := hg u
    dsimp only at hk
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hg_ord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    have hu_pow : u ^ orderOf (n : ZMod p) = 1 := by
      ext
      simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact pow_orderOf_eq_one (n : ZMod p)
    have hgk_pow : g ^ (k * (orderOf (n : ZMod p) : ℤ)) = 1 := by
      rw [zpow_mul, hk, zpow_natCast, hu_pow]
    have hdvd_z : ((p - 1 : ℕ) : ℤ) ∣ k * (orderOf (n : ZMod p) : ℤ) := by
      rw [← hg_ord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hgk_pow
    have hd_dvd_k : (d : ℤ) ∣ k := by
      rw [hd_eq] at hdvd_z
      push_cast at hdvd_z
      obtain ⟨m, hm⟩ := hdvd_z
      have hord_pos : (0 : ℤ) < (orderOf (n : ZMod p) : ℤ) := by
        have : 0 < orderOf (n : ZMod p) :=
          orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, hp1, hpow_one⟩)
        exact_mod_cast this
      refine ⟨m, ?_⟩
      nlinarith
    obtain ⟨m, hm⟩ := hd_dvd_k
    apply hfree d hd_dvd hd1
    refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    have : (g ^ m) ^ d = u := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, ← hm, hk]
    simpa [u] using congrArg Units.val this

/-- If no prime q < x is a primitive root mod p, then no prime power q^k is a primitive root
mod p. -/
theorem not_primRoot_prime_pow_of_not_prime {p q k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hno : orderOf (q : ZMod p) ≠ p - 1) :
    orderOf ((q ^ k : ℕ) : ZMod p) ≠ p - 1 := by
  intro heq
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((q ^ k : ℕ) : ZMod p) = (q : ZMod p) ^ k := by push_cast; rfl
  rw [hcast] at heq
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at heq
    cases k with
    | zero =>
      simp at heq
      have h2 := hp.two_le; omega
    | succ k =>
      rw [zero_pow (Nat.succ_ne_zero k)] at heq
      have h0ord : orderOf (0 : ZMod p) = 0 := orderOf_eq_zero_iff.mpr fun hfin => by
        obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
        rw [zero_pow hm.ne'] at h1; exact zero_ne_one h1
      rw [h0ord] at heq; have := hp.two_le; omega
  have hord_dvd_p : orderOf (q : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq0)
  have hpow_dvd : orderOf ((q : ZMod p) ^ k) ∣ orderOf (q : ZMod p) :=
    orderOf_pow_dvd (x := (q : ZMod p)) k
  rw [heq] at hpow_dvd
  exact hno (Nat.dvd_antisymm hord_dvd_p hpow_dvd)

/-- MTT 2016 Sieve Inequality (eq. 9): pointwise indicator bound. -/
theorem mtt_sieve_pointwise {p e n : ℕ} {S : Finset ℕ}
    (he : e ∣ p - 1)
    (hS_dvd : ∀ r ∈ S, r * e ∣ p - 1)
    (hcover : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ e ∨ q ∈ S)
    (hS_ne : S.Nonempty) :
    (∑ r ∈ S, fInd p (r * e) n) - ((S.card : ℝ) - 1) * fInd p e n ≤ fInd p (p - 1) n := by
  by_cases hfull : IsEFree p (p - 1) n
  · have hfe : fInd p e n = 1 := by
      unfold fInd; rw [if_pos (hfull.of_dvd he)]
    have hfre : ∀ r ∈ S, fInd p (r * e) n = 1 := fun r hr => by
      unfold fInd; rw [if_pos (hfull.of_dvd (hS_dvd r hr))]
    have hfp : fInd p (p - 1) n = 1 := by unfold fInd; rw [if_pos hfull]
    rw [Finset.sum_congr rfl hfre, Finset.sum_const, nsmul_eq_mul, mul_one, hfe, hfp]
    ring_nf; linarith
  · have hfp : fInd p (p - 1) n = 0 := by unfold fInd; rw [if_neg hfull]
    rw [hfp]
    by_cases hfe_prop : IsEFree p e n
    · have hfe : fInd p e n = 1 := by unfold fInd; rw [if_pos hfe_prop]
      rw [hfe, mul_one]
      have hbad : ∃ r ∈ S, ¬ IsEFree p (r * e) n := by
        unfold IsEFree at hfull
        push Not at hfull
        obtain ⟨d, hd_dvd, hd1, y, hy⟩ := hfull hfe_prop.1
        obtain ⟨q, hq_prime, hq_dvd_d⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
        have hq_dvd_p : q ∣ p - 1 := dvd_trans hq_dvd_d hd_dvd
        have hq_pow : ∃ z : ZMod p, z ^ q = (n : ZMod p) := by
          obtain ⟨m, hm⟩ := hq_dvd_d
          exact ⟨y ^ m, by rw [← pow_mul, mul_comm, ← hm, hy]⟩
        rcases hcover q hq_prime hq_dvd_p with hqe | hqS
        · exact absurd hq_pow (hfe_prop.2 q hqe hq_prime.one_lt)
        · refine ⟨q, hqS, fun hfree => hfree.2 q (dvd_mul_right q e) hq_prime.one_lt hq_pow⟩
      obtain ⟨r₀, hr₀S, hr₀_bad⟩ := hbad
      have hfr₀ : fInd p (r₀ * e) n = 0 := by unfold fInd; rw [if_neg hr₀_bad]
      have hsum_le : ∑ r ∈ S, fInd p (r * e) n ≤ (S.card : ℝ) - 1 := by
        have hsplit := Finset.add_sum_erase S (fun r => fInd p (r * e) n) hr₀S
        rw [hfr₀, zero_add] at hsplit
        rw [← hsplit]
        calc ∑ r ∈ S.erase r₀, fInd p (r * e) n
            ≤ ∑ _r ∈ S.erase r₀, (1 : ℝ) := Finset.sum_le_sum (fun r _ => fInd_le_one p (r * e) n)
          _ = ((S.erase r₀).card : ℝ) := by simp
          _ = (S.card : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem hr₀S, Nat.cast_sub (Finset.card_pos.mpr hS_ne)]
              simp
      linarith
    · have hfe : fInd p e n = 0 := by unfold fInd; rw [if_neg hfe_prop]
      have hfre : ∀ r ∈ S, fInd p (r * e) n = 0 := fun r _ => by
        unfold fInd
        rw [if_neg (fun h => hfe_prop (h.of_dvd (dvd_mul_left e r)))]
      rw [Finset.sum_congr rfl hfre, Finset.sum_const_zero, hfe, mul_zero, sub_zero]

/-- MTT 2016 Sieve Identity (eq. 9, delta-form). -/
theorem mtt_sieve_delta {p e n : ℕ} {S : Finset ℕ}
    (he : e ∣ p - 1)
    (hS_dvd : ∀ r ∈ S, r * e ∣ p - 1)
    (hcover : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ e ∨ q ∈ S)
    (hS_ne : S.Nonempty) :
    (∑ r ∈ S, (fInd p (r * e) n - (1 - 1 / (r : ℝ)) * fInd p e n)) +
      (1 - ∑ r ∈ S, (1 / (r : ℝ))) * fInd p e n ≤ fInd p (p - 1) n := by
  have h := mtt_sieve_pointwise (n := n) he hS_dvd hcover hS_ne
  have halg : (∑ r ∈ S, (fInd p (r * e) n - (1 - 1 / (r : ℝ)) * fInd p e n)) +
      (1 - ∑ r ∈ S, (1 / (r : ℝ))) * fInd p e n =
      (∑ r ∈ S, fInd p (r * e) n) - ((S.card : ℝ) - 1) * fInd p e n := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    ring
  rw [halg]
  exact h

/-- Explicit constant c(p, x) from McGown–Treviño–Trudgian (2016), Lemma 1 (after Bach 1997). -/
noncomputable def bachC (p x : ℝ) : ℝ :=
  (2 / 3) * (1 + 2 / Real.sqrt x + 3 / x ^ (3 / 2 : ℝ)) * (1 + (5 / 3) / Real.log p) +
    (Real.log x + 2) / (Real.sqrt x * Real.log p)

/-- Weighted Cesàro character sum ∑_{1 ≤ n < x} Λ(n) χ(n) (1 - n/x). -/
noncomputable def cesaroCharSum {p : ℕ} (χ : DirichletCharacter ℂ p) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 (Nat.ceil x),
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * (1 - (n : ℂ) / (x : ℂ))

/-- Bach (1997), Lemma 2.1 / MTT (2016), Lemma 1: the explicit analytic input from GRH. -/
def BachLemma1 (p : ℕ) (x : ℝ) : Prop :=
  ‖(∑ n ∈ Finset.Ico 1 (Nat.ceil x),
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (x : ℂ))) - (x : ℂ) / 2‖ ≤
    Real.sqrt x / 20 + 3 ∧
  ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
    ‖cesaroCharSum χ x‖ ≤ bachC p x * Real.sqrt x * Real.log p

/-- MTT 2016 Theorem 2 (algebraic conclusion step). -/
theorem mtt_theorem2_algebra {p x : ℝ} {ω : ℕ}
    (hp : (10 : ℝ) ^ 9 ≤ p) (hx : 1099 ≤ x) (hω : 1 ≤ ω)
    (hineq : x / 2 ≤ Real.sqrt x / 20 + 3 + (7 / 9 : ℝ) * ((2 : ℝ) ^ ω - 1) * Real.sqrt x * Real.log p) :
    Real.sqrt x ≤ (8 / 5 : ℝ) * ((2 : ℝ) ^ ω - 1) * Real.log p := by
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsq_ge : (33 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num; linarith
  have hlogp : (20 : ℝ) ≤ Real.log p := by
    have h1 : Real.exp 20 ≤ p := by
      have h20 : Real.exp 20 = (Real.exp 1) ^ 20 := by
        rw [← Real.exp_nat_mul]; norm_num
      have htight : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hpow2 : (Real.exp 1) ^ 20 ≤ (2.72 : ℝ) ^ 20 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le htight 20
      have hnum : (2.72 : ℝ) ^ 20 ≤ (10 : ℝ) ^ 9 := by norm_num
      linarith
    have := Real.log_le_log (Real.exp_pos 20) h1
    rwa [Real.log_exp] at this
  have h2ω : (1 : ℝ) ≤ (2 : ℝ) ^ ω - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ ω := pow_le_pow_right₀ (by norm_num) hω
    linarith
  have hmul : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx_pos.le).symm
  have h1 : Real.sqrt x * Real.sqrt x ≤
      (1 / 10 : ℝ) * Real.sqrt x + 6 + (14 / 9 : ℝ) * ((2 : ℝ) ^ ω - 1) * Real.sqrt x * Real.log p := by
    linarith
  have h2 : Real.sqrt x ≤
      1 / 10 + 6 / Real.sqrt x + (14 / 9 : ℝ) * ((2 : ℝ) ^ ω - 1) * Real.log p := by
    have hdiv := (div_le_div_iff_of_pos_right hsq_pos).mpr h1
    have hlhs : Real.sqrt x * Real.sqrt x / Real.sqrt x = Real.sqrt x := by field_simp
    have hrhs : ((1 / 10 : ℝ) * Real.sqrt x + 6 +
        (14 / 9 : ℝ) * ((2 : ℝ) ^ ω - 1) * Real.sqrt x * Real.log p) / Real.sqrt x =
        1 / 10 + 6 / Real.sqrt x + (14 / 9 : ℝ) * ((2 : ℝ) ^ ω - 1) * Real.log p := by
      field_simp
    linarith
  have h6 : 6 / Real.sqrt x ≤ 6 / 33 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_ge
  have hslack : (1 / 10 : ℝ) + 6 / 33 ≤ (2 / 45 : ℝ) * ((2 : ℝ) ^ ω - 1) * Real.log p := by
    nlinarith
  linarith

end Erdos985

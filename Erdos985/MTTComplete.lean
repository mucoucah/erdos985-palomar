module

public import Erdos985.MTTAssembly

@[expose] public section

namespace Erdos985

open scoped BigOperators
open Finset

/-- Lower bound on Real.log x from (2.7182819)^a <= x^d. -/
theorem div_le_log_of_pow {x : ℝ} {a d : ℕ} (hx : 0 < x) (hd : 0 < d)
    (h : (2.7182819 : ℝ) ^ a ≤ x ^ d) : (a : ℝ) / (d : ℝ) ≤ Real.log x := by
  have he : Real.exp 1 ≤ 2.7182819 := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp a ≤ x ^ d := by
    rw [show (a : ℝ) = (a : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le he a) h
  have h2 := Real.log_le_log (Real.exp_pos a) h1
  rw [Real.log_exp, Real.log_pow] at h2
  exact (div_le_iff₀ (by exact_mod_cast hd)).mpr (by linarith)

/-- Upper bound on Real.log x from x^d <= (2.7182818)^a. -/
theorem log_le_div_of_pow {x : ℝ} {a d : ℕ} (hx : 0 < x) (hd : 0 < d)
    (h : x ^ d ≤ (2.7182818 : ℝ) ^ a) : Real.log x ≤ (a : ℝ) / (d : ℝ) := by
  have he : (2.7182818 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : x ^ d ≤ Real.exp a := by
    rw [show (a : ℝ) = (a : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact le_trans h (pow_le_pow_left₀ (by norm_num) he a)
  have h2 := Real.log_le_log (pow_pos hx d) h1
  rw [Real.log_exp, Real.log_pow] at h2
  exact (le_div_iff₀ (by exact_mod_cast hd)).mpr (by linarith)

/-- Master inequality reduction: if p >= p0 >= 8 and the normalized ratio holds at p0,
then K * (bachC p p * sqrt p * log p) < p / 2 - (sqrt p / 20 + 3). -/
theorem main_ineq_of_threshold {p0 p K sqLb logLb logUb : ℝ}
    (hp0 : 8 ≤ p0) (hle : p0 ≤ p) (hK : 0 ≤ K)
    (hsq_pos : 0 < sqLb) (hsq : sqLb ≤ Real.sqrt p0)
    (hlog_pos : 0 < logLb) (hlog1 : logLb ≤ Real.log p0) (hlog2 : Real.log p0 ≤ logUb)
    (hnum : K * ((2 / 3) * (1 + 2 / sqLb + 3 / (p0 * sqLb)) * (1 + (5 / 3) / logLb) +
        (1 / sqLb + 2 / (sqLb * logLb))) * (logUb / sqLb) <
      1 / 2 - 1 / (20 * sqLb) - 3 / p0) :
    K * (bachC p p * Real.sqrt p * Real.log p) < p / 2 - (Real.sqrt p / 20 + 3) := by
  have hp0_pos : 0 < p0 := by linarith
  have hp_pos : 0 < p := by linarith
  have hsqp0_pos : 0 < Real.sqrt p0 := Real.sqrt_pos.mpr hp0_pos
  have hsqp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqp_ge : sqLb ≤ Real.sqrt p := le_trans hsq (Real.sqrt_le_sqrt hle)
  -- Bound bachC p p <= bachC p0 p0 <= bcUb
  have hbc_mono := bachC_diag_le_of_le hp0 hle
  have hbc_ub : bachC p0 p0 ≤
      (2 / 3) * (1 + 2 / sqLb + 3 / (p0 * sqLb)) * (1 + (5 / 3) / logLb) +
        (1 / sqLb + 2 / (sqLb * logLb)) := by
    unfold bachC
    have hrpow : p0 ^ (3 / 2 : ℝ) = p0 * Real.sqrt p0 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hrpow]
    have h1 : 2 / Real.sqrt p0 ≤ 2 / sqLb := div_le_div_of_nonneg_left (by norm_num) hsq_pos hsq
    have h2 : 3 / (p0 * Real.sqrt p0) ≤ 3 / (p0 * sqLb) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hp0_pos hsq_pos) (mul_le_mul_of_nonneg_left hsq hp0_pos.le)
    have h3 : (5 / 3 : ℝ) / Real.log p0 ≤ (5 / 3 : ℝ) / logLb :=
      div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog1
    have h4 : (Real.log p0 + 2) / (Real.sqrt p0 * Real.log p0) ≤ 1 / sqLb + 2 / (sqLb * logLb) := by
      have hlp : 0 < Real.log p0 := lt_of_lt_of_le hlog_pos hlog1
      have hsplit : (Real.log p0 + 2) / (Real.sqrt p0 * Real.log p0) =
          1 / Real.sqrt p0 + 2 / (Real.sqrt p0 * Real.log p0) := by field_simp
      rw [hsplit]
      have h4a : 1 / Real.sqrt p0 ≤ 1 / sqLb := one_div_le_one_div_of_le hsq_pos hsq
      have h4b : 2 / (Real.sqrt p0 * Real.log p0) ≤ 2 / (sqLb * logLb) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hsq_pos hlog_pos)
          (mul_le_mul hsq hlog1 hlog_pos.le hsqp0_pos.le)
      linarith
    have hmul := mul_le_mul (show 1 + 2 / Real.sqrt p0 + 3 / (p0 * Real.sqrt p0) ≤ 1 + 2 / sqLb + 3 / (p0 * sqLb) by linarith)
      (show 1 + (5 / 3 : ℝ) / Real.log p0 ≤ 1 + (5 / 3 : ℝ) / logLb by linarith)
      (by have : 0 < Real.log p0 := lt_of_lt_of_le hlog_pos hlog1; positivity) (by positivity)
    linarith
  -- Bound log p / sqrt p <= log p0 / sqrt p0 <= logUb / sqLb
  have hls_le : Real.log p / Real.sqrt p ≤ logUb / sqLb := by
    refine le_trans (log_div_sqrt_le_of_le hp0 hle) ?_
    exact div_le_div₀ (by linarith) hlog2 hsq_pos hsq
  have hbc_nn : 0 ≤ bachC p p := by
    unfold bachC; have : 0 < Real.log p := Real.log_pos (by linarith); positivity
  have hls_nn : 0 ≤ Real.log p / Real.sqrt p := div_nonneg (Real.log_nonneg (by linarith)) hsqp_pos.le
  have hrhs_div : K * bachC p p * (Real.log p / Real.sqrt p) < 1 / 2 - 1 / (20 * Real.sqrt p) - 3 / p := by
    have hprod : bachC p p * (Real.log p / Real.sqrt p) ≤
        ((2 / 3) * (1 + 2 / sqLb + 3 / (p0 * sqLb)) * (1 + (5 / 3) / logLb) +
          (1 / sqLb + 2 / (sqLb * logLb))) * (logUb / sqLb) :=
      mul_le_mul (le_trans hbc_mono hbc_ub) hls_le hls_nn (by positivity)
    have hKprod := mul_le_mul_of_nonneg_left hprod hK
    have h20 : 1 / (20 * Real.sqrt p) ≤ 1 / (20 * sqLb) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3p : 3 / p ≤ 3 / p0 := div_le_div_of_nonneg_left (by norm_num) hp0_pos hle
    linarith
  -- Multiply both sides by p > 0
  have hmul_p := mul_lt_mul_of_pos_right hrhs_div hp_pos
  have hlhs_eq : K * bachC p p * (Real.log p / Real.sqrt p) * p =
      K * (bachC p p * Real.sqrt p * Real.log p) := by
    have hsq_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
    have h1 : Real.log p / Real.sqrt p * p = Real.sqrt p * Real.log p := by
      rw [div_mul_eq_mul_div, div_eq_iff hsqp_pos.ne']
      calc Real.log p * p = Real.log p * (Real.sqrt p * Real.sqrt p) := by rw [hsq_sq]
        _ = Real.sqrt p * Real.log p * Real.sqrt p := by ring
    calc K * bachC p p * (Real.log p / Real.sqrt p) * p = K * bachC p p * (Real.log p / Real.sqrt p * p) := by ring
      _ = K * bachC p p * (Real.sqrt p * Real.log p) := by rw [h1]
      _ = K * (bachC p p * Real.sqrt p * Real.log p) := by ring
  have hrhs_eq : (1 / 2 - 1 / (20 * Real.sqrt p) - 3 / p) * p = p / 2 - (Real.sqrt p / 20 + 3) := by
    have hsq_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
    have h1 : 1 / (20 * Real.sqrt p) * p = Real.sqrt p / 20 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; linarith [hsq_sq]
    have h2 : 3 / p * p = 3 := div_mul_cancel₀ 3 hp_pos.ne'
    have h3 : (1 / 2 - 1 / (20 * Real.sqrt p) - 3 / p) * p = p / 2 - 1 / (20 * Real.sqrt p) * p - 3 / p * p := by ring
    rw [h3, h1, h2]; ring
  linarith

/-- Helper: next prime lower bounds for strictly increasing prime lists. -/
private theorem prime_ge_of_gt {a b : ℕ} (hb : b.Prime) (h : a < b) :
    (a = 2 → 3 ≤ b) ∧ (a = 3 → 5 ≤ b) ∧ (a = 5 → 7 ≤ b) ∧ (a = 7 → 11 ≤ b) ∧
    (a = 11 → 13 ≤ b) ∧ (a = 13 → 17 ≤ b) ∧ (a = 17 → 19 ≤ b) ∧ (a = 19 → 23 ≤ b) ∧
    (a = 23 → 29 ≤ b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro ha <;> subst ha <;> by_contra hlt
  · omega
  · have : b = 4 := by omega
    subst this; exact absurd hb (by decide)
  · have : b = 6 := by omega
    subst this; exact absurd hb (by decide)
  · have : b = 8 ∨ b = 9 ∨ b = 10 := by omega
    rcases this with rfl | rfl | rfl <;> exact absurd hb (by decide)
  · have : b = 12 := by omega
    subst this; exact absurd hb (by decide)
  · have : b = 14 ∨ b = 15 ∨ b = 16 := by omega
    rcases this with rfl | rfl | rfl <;> exact absurd hb (by decide)
  · have : b = 18 := by omega
    subst this; exact absurd hb (by decide)
  · have : b = 20 ∨ b = 21 ∨ b = 22 := by omega
    rcases this with rfl | rfl | rfl <;> exact absurd hb (by decide)
  · have : b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨ b = 28 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> exact absurd hb (by decide)

private theorem prime_ge_of_ge_gt {a b c : ℕ} (hc : c.Prime) (hab : a ≤ b) (hbc : b < c) :
    (a = 2 → 3 ≤ c) ∧ (a = 3 → 5 ≤ c) ∧ (a = 5 → 7 ≤ c) ∧ (a = 7 → 11 ≤ c) ∧
    (a = 11 → 13 ≤ c) ∧ (a = 13 → 17 ≤ c) ∧ (a = 17 → 19 ≤ c) ∧ (a = 19 → 23 ≤ c) ∧
    (a = 23 → 29 ≤ c) := prime_ge_of_gt hc (lt_of_le_of_lt hab hbc)

/-- Split a sorted list l of prime factors of m = p - 1 into e = (l.take k).prod and S = (l.drop k).toFinset. -/
private theorem split_primeFactors_spec {m k : ℕ} (hm : m ≠ 0) (hk1 : 1 ≤ k) (hkl : k < (m.primeFactors.sort (· ≤ ·)).length) :
    let l := m.primeFactors.sort (· ≤ ·)
    let e := (l.take k).prod
    let S := (l.drop k).toFinset
    e ≠ 0 ∧ e ∣ m ∧ e.primeFactors.card = k ∧ S.Nonempty ∧ S.card = l.length - k ∧
    (∀ r ∈ S, r.Prime) ∧ (∀ r ∈ S, r * e ∣ m) ∧ (∀ r ∈ S, ¬ r ∣ e) ∧
    (∀ q : ℕ, q.Prime → q ∣ m → q ∣ e ∨ q ∈ S) := by
  classical
  intro l e S
  have hnd : l.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hmem_l : ∀ x, x ∈ l ↔ x ∈ m.primeFactors := fun x => m.primeFactors.mem_sort (· ≤ ·)
  have hl_prime : ∀ x ∈ l, x.Prime := fun x hx => (Nat.mem_primeFactors.mp ((hmem_l x).mp hx)).1
  have hsplit : l.take k ++ l.drop k = l := List.take_append_drop k l
  have hnd_take : (l.take k).Nodup := (hsplit ▸ hnd).of_append_left
  have hnd_drop : (l.drop k).Nodup := (hsplit ▸ hnd).of_append_right
  have hdisj_list : ∀ x ∈ l.take k, x ∉ l.drop k := by
    have hd := (List.nodup_append.mp (hsplit ▸ hnd)).2.2
    intro x hx hxd; exact hd x hx x hxd rfl
  have he_pos : 0 < e := List.prod_pos (fun x hx => (hl_prime x (List.mem_of_mem_take hx)).pos)
  have he0 : e ≠ 0 := he_pos.ne'
  have he_toFinset : (l.take k).toFinset ⊆ m.primeFactors := fun x hx =>
    (hmem_l x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have he_eq_prod : e = ∏ q ∈ (l.take k).toFinset, q := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id', List.toFinset_val, hnd_take.dedup]
    rfl
  have he_dvd : e ∣ m := by
    rw [he_eq_prod]
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ he_toFinset) (Nat.prod_primeFactors_dvd m)
  have he_pf : e.primeFactors = (l.take k).toFinset := by
    ext q; simp only [Nat.mem_primeFactors, List.mem_toFinset]
    constructor
    · rintro ⟨hqp, hqdvd, _⟩
      rw [he_eq_prod] at hqdvd
      obtain ⟨r, hr, hqr⟩ := hqp.prime.exists_mem_finset_dvd hqdvd
      have hrp := hl_prime r (List.mem_of_mem_take (List.mem_toFinset.mp hr))
      have : q = r := (hrp.eq_one_or_self_of_dvd q hqr).resolve_left hqp.ne_one
      subst this; exact List.mem_toFinset.mp hr
    · intro hq
      refine ⟨hl_prime q (List.mem_of_mem_take hq), ?_, he0⟩
      rw [he_eq_prod]; exact Finset.dvd_prod_of_mem _ (List.mem_toFinset.mpr hq)
  have he_card : e.primeFactors.card = k := by
    rw [he_pf, List.toFinset_card_of_nodup hnd_take, List.length_take, Nat.min_eq_left hkl.le]
  have hS_card : S.card = l.length - k := by
    rw [List.toFinset_card_of_nodup hnd_drop, List.length_drop]
  have hkl' : k < l.length := hkl
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; omega)
  have hS_prime : ∀ r ∈ S, r.Prime := fun r hr => hl_prime r (List.mem_of_mem_drop (List.mem_toFinset.mp hr))
  have hS_disj : ∀ r ∈ S, ¬ r ∣ e := by
    intro r hr hdvd
    have hrp := hS_prime r hr
    have hrmem : r ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hdvd, he0⟩
    rw [he_pf, List.mem_toFinset] at hrmem
    exact hdisj_list r hrmem (List.mem_toFinset.mp hr)
  have hS_dvd : ∀ r ∈ S, r * e ∣ m := by
    intro r hr
    have hr_not : r ∉ (l.take k).toFinset := fun h => hdisj_list r (List.mem_toFinset.mp h) (List.mem_toFinset.mp hr)
    have hsub : insert r (l.take k).toFinset ⊆ m.primeFactors := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (hmem_l x).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hr))
      · exact he_toFinset hx'
    have h1 := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd m)
    rwa [Finset.prod_insert hr_not, ← he_eq_prod] at h1
  have hcover : ∀ q : ℕ, q.Prime → q ∣ m → q ∣ e ∨ q ∈ S := by
    intro q hqp hqdvd
    have hqm : q ∈ l := (hmem_l q).mpr (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hm⟩)
    rw [← hsplit, List.mem_append] at hqm
    rcases hqm with h1 | h2
    · left; rw [he_eq_prod]; exact Finset.dvd_prod_of_mem _ (List.mem_toFinset.mpr h1)
    · right; exact List.mem_toFinset.mpr h2
  exact ⟨he0, he_dvd, he_card, hS_ne, hS_card, hS_prime, hS_dvd, hS_disj, hcover⟩

/-- Helper: for a sorted prime list l of length >= 9, l.prod >= 223092870 * 29 ^ (l.length - 9). -/
private theorem sorted_primes_prod_ge_n9 : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ q ∈ l, q.Prime) →
    (l.length = 8 → 9699690 ≤ l.prod) ∧ (9 ≤ l.length → 223092870 * 29 ^ (l.length - 9) ≤ l.prod) := by
  intro l hlt hpr
  have htail_ge : ∀ (tl : List ℕ), (∀ q ∈ tl, 29 ≤ q) → 29 ^ tl.length ≤ tl.prod := by
    intro tl; induction tl with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h; simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h x (by simp)) (ih fun q hq => h q (by simp [hq]))
  constructor
  · intro h8
    match hl : l with
    | [a0, a1, a2, a3, a4, a5, a6, a7] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      have p0 := hpr a0 (by simp); have p1 := hpr a1 (by simp); have p2 := hpr a2 (by simp)
      have p3 := hpr a3 (by simp); have p4 := hpr a4 (by simp); have p5 := hpr a5 (by simp)
      have p6 := hpr a6 (by simp); have p7 := hpr a7 (by simp)
      have g0 : 2 ≤ a0 := p0.two_le
      have g1 : 3 ≤ a1 := (prime_ge_of_ge_gt p1 g0 hlt.1.1).1 rfl
      have g2 : 5 ≤ a2 := (prime_ge_of_ge_gt p2 g1 hlt.2.1.1).2.1 rfl
      have g3 : 7 ≤ a3 := (prime_ge_of_ge_gt p3 g2 hlt.2.2.1.1).2.2.1 rfl
      have g4 : 11 ≤ a4 := (prime_ge_of_ge_gt p4 g3 hlt.2.2.2.1.1).2.2.2.1 rfl
      have g5 : 13 ≤ a5 := (prime_ge_of_ge_gt p5 g4 hlt.2.2.2.2.1.1).2.2.2.2.1 rfl
      have g6 : 17 ≤ a6 := (prime_ge_of_ge_gt p6 g5 hlt.2.2.2.2.2.1.1).2.2.2.2.2.1 rfl
      have g7 : 19 ≤ a7 := (prime_ge_of_ge_gt p7 g6 hlt.2.2.2.2.2.2.1).2.2.2.2.2.2.1 rfl
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact le_trans (by norm_num : 9699690 ≤ 2 * (3 * (5 * (7 * (11 * (13 * (17 * 19)))))))
        (Nat.mul_le_mul g0 (Nat.mul_le_mul g1 (Nat.mul_le_mul g2 (Nat.mul_le_mul g3
          (Nat.mul_le_mul g4 (Nat.mul_le_mul g5 (Nat.mul_le_mul g6 g7)))))))
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h8
  · intro h9
    match hl : l with
    | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: rest =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hlt
      have p0 := hpr a0 (by simp); have p1 := hpr a1 (by simp); have p2 := hpr a2 (by simp)
      have p3 := hpr a3 (by simp); have p4 := hpr a4 (by simp); have p5 := hpr a5 (by simp)
      have p6 := hpr a6 (by simp); have p7 := hpr a7 (by simp); have p8 := hpr a8 (by simp)
      have g0 : 2 ≤ a0 := p0.two_le
      have g1 : 3 ≤ a1 := (prime_ge_of_ge_gt p1 g0 hlt.1.1).1 rfl
      have g2 : 5 ≤ a2 := (prime_ge_of_ge_gt p2 g1 hlt.2.1.1).2.1 rfl
      have g3 : 7 ≤ a3 := (prime_ge_of_ge_gt p3 g2 hlt.2.2.1.1).2.2.1 rfl
      have g4 : 11 ≤ a4 := (prime_ge_of_ge_gt p4 g3 hlt.2.2.2.1.1).2.2.2.1 rfl
      have g5 : 13 ≤ a5 := (prime_ge_of_ge_gt p5 g4 hlt.2.2.2.2.1.1).2.2.2.2.1 rfl
      have g6 : 17 ≤ a6 := (prime_ge_of_ge_gt p6 g5 hlt.2.2.2.2.2.1.1).2.2.2.2.2.1 rfl
      have g7 : 19 ≤ a7 := (prime_ge_of_ge_gt p7 g6 hlt.2.2.2.2.2.2.1.1).2.2.2.2.2.2.1 rfl
      have g8 : 23 ≤ a8 := (prime_ge_of_ge_gt p8 g7 hlt.2.2.2.2.2.2.2.1.1).2.2.2.2.2.2.2.1 rfl
      have grest : ∀ q ∈ rest, 29 ≤ q := fun q hq =>
        (prime_ge_of_ge_gt (hpr q (by simp [hq])) g8 (hlt.2.2.2.2.2.2.2.2.1 q hq)).2.2.2.2.2.2.2.2 rfl
      have hrest := htail_ge rest grest
      have hlen_sub : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: rest).length - 9 = rest.length := by simp
      rw [hlen_sub]
      simp only [List.prod_cons]
      have hfront : 223092870 ≤ a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * a8))))))) :=
        le_trans (by norm_num : 223092870 ≤ 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * 23))))))))
          (Nat.mul_le_mul g0 (Nat.mul_le_mul g1 (Nat.mul_le_mul g2 (Nat.mul_le_mul g3
            (Nat.mul_le_mul g4 (Nat.mul_le_mul g5 (Nat.mul_le_mul g6 (Nat.mul_le_mul g7 g8))))))))
      calc 223092870 * 29 ^ rest.length
          ≤ (a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * a8)))))))) * rest.prod :=
            Nat.mul_le_mul hfront hrest
        _ = a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * (a8 * rest.prod)))))))) := by ring
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] => simp at h9

/-- For n >= 9, if p >= 223092870 * 29^(n - 9) then the direct (s = 0) Bach inequality holds. -/
theorem direct_ineq_ge9 {p : ℕ} {n : ℕ} (hn : 9 ≤ n)
    (hp_ge : (223092870 : ℝ) * (29 : ℝ) ^ (n - 9) ≤ (p : ℝ)) :
    ((2 : ℝ) ^ n - 1) * (bachC p p * Real.sqrt p * Real.log p) <
      (p : ℝ) / 2 - (Real.sqrt p / 20 + 3) := by
  set k := n - 9 with hk
  have hn_eq : n = k + 9 := by omega
  -- Apply main_ineq_of_threshold at p0 = 223092870 * 29^k with K = 2^n - 1
  -- Wait: even simpler! Show (2^n - 1) * log p / sqrt p <= 511 * (19.5 / 14936) * (2^k * (1 + 3.4*k/19.5) / 5.38^k) <= 511 * 19.5 / 14936!
  have hp0_ge : (223092870 : ℝ) ≤ (p : ℝ) := by
    have h1 : (1 : ℝ) ≤ (29 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  let p0 : ℝ := 223092870 * (29 : ℝ) ^ k
  have hp0_pos : 0 < p0 := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqp0 : (14936 : ℝ) * (5.38 : ℝ) ^ k ≤ Real.sqrt p0 := by
    rw [Real.le_sqrt (by positivity) hp0_pos.le]
    have h29 : ((5.38 : ℝ) ^ k) ^ 2 ≤ (29 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (5.38 : ℝ) ^ 2 ≤ 29) k
    have h1 : (14936 : ℝ) ^ 2 ≤ 223092870 := by norm_num
    nlinarith [show ((14936 : ℝ) * (5.38 : ℝ) ^ k) ^ 2 = (14936 : ℝ) ^ 2 * ((5.38 : ℝ) ^ k) ^ 2 by ring,
               mul_le_mul h1 h29 (by positivity) (by norm_num)]
  have hlog_p0_ub : Real.log p0 ≤ 19.25 + 3.4 * (k : ℝ) := by
    have hlog_223 : Real.log (223092870 : ℝ) ≤ (77 : ℝ) / 4 := by
      have := log_le_div_of_pow (x := (223092870 : ℝ)) (a := 77) (d := 4) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this; exact this
    have hlog_29 : Real.log (29 : ℝ) ≤ (17 : ℝ) / 5 := by
      have := log_le_div_of_pow (x := (29 : ℝ)) (a := 17) (d := 5) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this; exact this
    have hmul : Real.log p0 = Real.log 223092870 + (k : ℝ) * Real.log 29 := by
      show Real.log (223092870 * (29 : ℝ) ^ k) = _; rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rw [hmul]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hlog_p0_lb : (19 : ℝ) ≤ Real.log p0 := by
    have h223_le : (223092870 : ℝ) ≤ p0 := by
      have : (1 : ℝ) ≤ (29 : ℝ) ^ k := one_le_pow₀ (by norm_num); simp only [p0]; nlinarith
    have h1 : (19 : ℝ) ≤ Real.log (223092870 : ℝ) := by
      have := div_le_log_of_pow (x := (223092870 : ℝ)) (a := 19) (d := 1) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this; exact this
    linarith [Real.log_le_log (by norm_num) h223_le]
  -- Key exponential decay: (2^k) * (19.25 + 3.4 * k) <= 19.25 * (5.38^k) for all k : ℕ
  have hdecay : (2 : ℝ) ^ k * (19.25 + 3.4 * (k : ℝ)) ≤ 19.25 * (5.38 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ m ihm =>
      rw [pow_succ, pow_succ, Nat.cast_succ]
      have h1 : (2 : ℝ) ^ m * 2 * (19.25 + 3.4 * ((m : ℝ) + 1)) ≤
          2.5 * ((2 : ℝ) ^ m * (19.25 + 3.4 * (m : ℝ))) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        nlinarith
      nlinarith [show (0 : ℝ) < (5.38 : ℝ) ^ m by positivity]
  -- Now apply main_ineq_of_threshold at p0 with K = 2^n - 1, or directly bound K * (log p / sqrt p)
  have hK_le : (2 : ℝ) ^ n - 1 ≤ 512 * (2 : ℝ) ^ k := by
    rw [hn_eq, pow_add]; norm_num; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  have hls_p : Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ Real.log p0 / Real.sqrt p0 :=
    log_div_sqrt_le_of_le (by simp only [p0]; have : (1 : ℝ) ≤ (29 : ℝ) ^ k := one_le_pow₀ (by norm_num); nlinarith) hp_ge
  have hKls : ((2 : ℝ) ^ n - 1) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ 512 * (19.25 / 14936) := by
    have h1 : Real.log p0 / Real.sqrt p0 ≤ (19.25 + 3.4 * (k : ℝ)) / ((14936 : ℝ) * (5.38 : ℝ) ^ k) :=
      div_le_div₀ (by positivity) hlog_p0_ub (by positivity) hsqp0
    have h2 : ((2 : ℝ) ^ n - 1) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤
        (512 * (2 : ℝ) ^ k) * ((19.25 + 3.4 * (k : ℝ)) / ((14936 : ℝ) * (5.38 : ℝ) ^ k)) :=
      mul_le_mul hK_le (le_trans hls_p h1) (div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)) (by positivity)
    have h3 : (512 * (2 : ℝ) ^ k) * ((19.25 + 3.4 * (k : ℝ)) / ((14936 : ℝ) * (5.38 : ℝ) ^ k)) ≤
        512 * (19.25 / 14936) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h4 : 512 * (2 : ℝ) ^ k * (19.25 + 3.4 * (k : ℝ)) ≤ 512 * (19.25 * (5.38 : ℝ) ^ k) := by nlinarith
      linarith [show 512 * (19.25 / 14936) * (14936 * (5.38 : ℝ) ^ k) = 512 * (19.25 * (5.38 : ℝ) ^ k) by ring]
    linarith
  -- Bound bachC p p <= bachC 223092870 223092870 <= 0.726
  have hbc_p : bachC (p : ℝ) (p : ℝ) ≤ 0.726 := by
    have h1 := bachC_diag_le_of_le (by norm_num : (8 : ℝ) ≤ 223092870) hp0_ge
    have hsq223 : (14936 : ℝ) ≤ Real.sqrt 223092870 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hlog223 : (19 : ℝ) ≤ Real.log 223092870 := by
      have := div_le_log_of_pow (x := (223092870 : ℝ)) (a := 19) (d := 1) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this; exact this
    have h2 : bachC (223092870 : ℝ) 223092870 ≤ 0.726 := by
      unfold bachC
      have hrpow : (223092870 : ℝ) ^ (3 / 2 : ℝ) = 223092870 * Real.sqrt 223092870 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hrpow]
      have ha : 2 / Real.sqrt 223092870 ≤ 2 / 14936 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq223
      have hb : 3 / (223092870 * Real.sqrt 223092870) ≤ 3 / (223092870 * 14936) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hc : (5 / 3 : ℝ) / Real.log 223092870 ≤ (5 / 3 : ℝ) / 19 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog223
      have hd : (Real.log 223092870 + 2) / (Real.sqrt 223092870 * Real.log 223092870) ≤ 1 / 14936 + 2 / (14936 * 19) := by
        have hlp : (0 : ℝ) < Real.log 223092870 := by linarith
        have hsp : (0 : ℝ) < Real.sqrt 223092870 := by linarith
        have hsplit : (Real.log 223092870 + 2) / (Real.sqrt 223092870 * Real.log 223092870) =
            1 / Real.sqrt 223092870 + 2 / (Real.sqrt 223092870 * Real.log 223092870) := by field_simp
        rw [hsplit]
        have hd1 : 1 / Real.sqrt 223092870 ≤ 1 / 14936 := one_div_le_one_div_of_le (by norm_num) hsq223
        have hd2 : 2 / (Real.sqrt 223092870 * Real.log 223092870) ≤ 2 / (14936 * 19) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul hsq223 hlog223 (by norm_num) hsp.le)
        linarith
      have hmul := mul_le_mul (show 1 + 2 / Real.sqrt 223092870 + 3 / (223092870 * Real.sqrt 223092870) ≤ 1 + 2 / 14936 + 3 / (223092870 * 14936) by linarith)
        (show 1 + (5 / 3 : ℝ) / Real.log 223092870 ≤ 1 + (5 / 3 : ℝ) / 19 by linarith)
        (add_nonneg (by norm_num) (div_nonneg (by norm_num) (by linarith))) (by positivity)
      linarith [show (2 / 3 : ℝ) * ((1 + 2 / 14936 + 3 / (223092870 * 14936)) * (1 + (5 / 3) / 19)) + (1 / 14936 + 2 / (14936 * 19)) ≤ 0.726 by norm_num]
    linarith
  have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqp_ge : (14936 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hp_pos.le]; linarith [show (14936 : ℝ) ^ 2 ≤ 223092870 by norm_num]
  have hbc_nn : 0 ≤ bachC (p : ℝ) (p : ℝ) := by
    unfold bachC; have : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith); positivity
  have hdiv_ineq : ((2 : ℝ) ^ n - 1) * bachC (p : ℝ) (p : ℝ) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) <
      1 / 2 - 1 / (20 * Real.sqrt (p : ℝ)) - 3 / (p : ℝ) := by
    have h1 : bachC (p : ℝ) (p : ℝ) * (((2 : ℝ) ^ n - 1) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ))) ≤
        0.726 * (512 * (19.25 / 14936)) :=
      mul_le_mul hbc_p hKls (mul_nonneg (by have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith)
        (div_nonneg (Real.log_nonneg (by linarith)) hsqp_pos.le)) (by norm_num)
    have h2 : 1 / (20 * Real.sqrt (p : ℝ)) ≤ 1 / (20 * 14936) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 : 3 / (p : ℝ) ≤ 3 / 223092870 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp0_ge
    have h4 : (0.726 : ℝ) * (512 * (19.25 / 14936)) < 1 / 2 - 1 / (20 * 14936) - 3 / 223092870 := by norm_num
    linarith [show ((2 : ℝ) ^ n - 1) * bachC (p : ℝ) (p : ℝ) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) =
      bachC (p : ℝ) (p : ℝ) * (((2 : ℝ) ^ n - 1) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ))) by ring]
  have hmul_p := mul_lt_mul_of_pos_right hdiv_ineq hp_pos
  have hsq_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  have hlhs_eq : ((2 : ℝ) ^ n - 1) * bachC (p : ℝ) (p : ℝ) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (p : ℝ) =
      ((2 : ℝ) ^ n - 1) * (bachC (p : ℝ) (p : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) := by
    have h1 : Real.log (p : ℝ) / Real.sqrt (p : ℝ) * (p : ℝ) = Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hsqp_pos.ne']
      calc Real.log (p : ℝ) * (p : ℝ) = Real.log (p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by rw [hsq_sq]
        _ = Real.sqrt (p : ℝ) * Real.log (p : ℝ) * Real.sqrt (p : ℝ) := by ring
    calc ((2 : ℝ) ^ n - 1) * bachC (p : ℝ) (p : ℝ) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (p : ℝ) = ((2 : ℝ) ^ n - 1) * bachC (p : ℝ) (p : ℝ) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ) * (p : ℝ)) := by ring
      _ = ((2 : ℝ) ^ n - 1) * bachC (p : ℝ) (p : ℝ) * (Real.sqrt (p : ℝ) * Real.log (p : ℝ)) := by rw [h1]
      _ = ((2 : ℝ) ^ n - 1) * (bachC (p : ℝ) (p : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ)) := by ring
  have hrhs_eq : (1 / 2 - 1 / (20 * Real.sqrt (p : ℝ)) - 3 / (p : ℝ)) * (p : ℝ) =
      (p : ℝ) / 2 - (Real.sqrt (p : ℝ) / 20 + 3) := by
    have h1 : 1 / (20 * Real.sqrt (p : ℝ)) * (p : ℝ) = Real.sqrt (p : ℝ) / 20 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; linarith [hsq_sq]
    have h2 : 3 / (p : ℝ) * (p : ℝ) = 3 := div_mul_cancel₀ 3 hp_pos.ne'
    have h3 : (1 / 2 - 1 / (20 * Real.sqrt (p : ℝ)) - 3 / (p : ℝ)) * (p : ℝ) = (p : ℝ) / 2 - 1 / (20 * Real.sqrt (p : ℝ)) * (p : ℝ) - 3 / (p : ℝ) * (p : ℝ) := by ring
    rw [h3, h1, h2]; ring
  linarith


/-- Helper: for a sorted prime list l of length n (4 <= n <= 8) with k = 2 (for n=4..7) or k = 4 (for n=8),
bound ∑_{r ∈ (l.drop k).toFinset} (1 / r). -/
private theorem sum_inv_drop_le (l : List ℕ) (hlt : l.Pairwise (· < ·)) (hpr : ∀ q ∈ l, q.Prime) :
    (l.length = 4 → ∑ r ∈ (l.drop 2).toFinset, (1 / (r : ℝ)) ≤ 1 / 5 + 1 / 7) ∧
    (l.length = 5 → ∑ r ∈ (l.drop 2).toFinset, (1 / (r : ℝ)) ≤ 1 / 5 + 1 / 7 + 1 / 11) ∧
    (l.length = 6 → ∑ r ∈ (l.drop 2).toFinset, (1 / (r : ℝ)) ≤ 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13) ∧
    (l.length = 7 → ∑ r ∈ (l.drop 2).toFinset, (1 / (r : ℝ)) ≤ 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + 1 / 17) ∧
    (l.length = 8 → ∑ r ∈ (l.drop 4).toFinset, (1 / (r : ℝ)) ≤ 1 / 11 + 1 / 13 + 1 / 17 + 1 / 19) := by
  classical
  have hnd : l.Nodup := hlt.imp (fun h => ne_of_lt h)
  have hinv : ∀ {a b : ℕ}, 0 < a → a ≤ b → (1 / (b : ℝ)) ≤ 1 / (a : ℝ) := fun ha hab =>
    one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h4
    match hl : l with
    | [a0, a1, a2, a3] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      have g0 : 2 ≤ a0 := (hpr a0 (by simp)).two_le
      have g1 : 3 ≤ a1 := (prime_ge_of_ge_gt (hpr a1 (by simp)) g0 hlt.1.1).1 rfl
      have g2 : 5 ≤ a2 := (prime_ge_of_ge_gt (hpr a2 (by simp)) g1 hlt.2.1.1).2.1 rfl
      have g3 : 7 ≤ a3 := (prime_ge_of_ge_gt (hpr a3 (by simp)) g2 hlt.2.2.1).2.2.1 rfl
      have hnd2 : [a2, a3].Nodup := (show ([a0, a1] ++ [a2, a3]).Nodup from hnd).of_append_right
      have hsum : ∑ r ∈ ([a2, a3] : List ℕ).toFinset, (1 / (r : ℝ)) = 1 / (a2 : ℝ) + (1 / (a3 : ℝ) + 0) := by
        rw [List.sum_toFinset _ hnd2]; simp [List.map_cons, List.sum_cons]
      simp only [List.drop_succ_cons, List.drop_zero]; rw [hsum]
      have i2 := hinv (by omega) g2; have i3 := hinv (by omega) g3; norm_num at i2 i3; simp only [one_div] at *; linarith
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h4
  · intro h5
    match hl : l with
    | [a0, a1, a2, a3, a4] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      have g0 : 2 ≤ a0 := (hpr a0 (by simp)).two_le
      have g1 : 3 ≤ a1 := (prime_ge_of_ge_gt (hpr a1 (by simp)) g0 hlt.1.1).1 rfl
      have g2 : 5 ≤ a2 := (prime_ge_of_ge_gt (hpr a2 (by simp)) g1 hlt.2.1.1).2.1 rfl
      have g3 : 7 ≤ a3 := (prime_ge_of_ge_gt (hpr a3 (by simp)) g2 hlt.2.2.1.1).2.2.1 rfl
      have g4 : 11 ≤ a4 := (prime_ge_of_ge_gt (hpr a4 (by simp)) g3 hlt.2.2.2.1).2.2.2.1 rfl
      have hnd3 : [a2, a3, a4].Nodup := (show ([a0, a1] ++ [a2, a3, a4]).Nodup from hnd).of_append_right
      have hsum : ∑ r ∈ ([a2, a3, a4] : List ℕ).toFinset, (1 / (r : ℝ)) = 1 / (a2 : ℝ) + (1 / (a3 : ℝ) + (1 / (a4 : ℝ) + 0)) := by
        rw [List.sum_toFinset _ hnd3]; simp [List.map_cons, List.sum_cons]
      simp only [List.drop_succ_cons, List.drop_zero]; rw [hsum]
      have i2 := hinv (by omega) g2; have i3 := hinv (by omega) g3; have i4 := hinv (by omega) g4; norm_num at i2 i3 i4; simp only [one_div] at *; linarith
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5
  · intro h6
    match hl : l with
    | [a0, a1, a2, a3, a4, a5] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      have g0 : 2 ≤ a0 := (hpr a0 (by simp)).two_le
      have g1 : 3 ≤ a1 := (prime_ge_of_ge_gt (hpr a1 (by simp)) g0 hlt.1.1).1 rfl
      have g2 : 5 ≤ a2 := (prime_ge_of_ge_gt (hpr a2 (by simp)) g1 hlt.2.1.1).2.1 rfl
      have g3 : 7 ≤ a3 := (prime_ge_of_ge_gt (hpr a3 (by simp)) g2 hlt.2.2.1.1).2.2.1 rfl
      have g4 : 11 ≤ a4 := (prime_ge_of_ge_gt (hpr a4 (by simp)) g3 hlt.2.2.2.1.1).2.2.2.1 rfl
      have g5 : 13 ≤ a5 := (prime_ge_of_ge_gt (hpr a5 (by simp)) g4 hlt.2.2.2.2.1).2.2.2.2.1 rfl
      have hnd4 : [a2, a3, a4, a5].Nodup := by
        have : ([a0, a1] ++ [a2, a3, a4, a5]).Nodup := hnd
        exact this.of_append_right
      have hsum : ∑ r ∈ ([a2, a3, a4, a5] : List ℕ).toFinset, (1 / (r : ℝ)) =
          1 / (a2 : ℝ) + (1 / (a3 : ℝ) + (1 / (a4 : ℝ) + (1 / (a5 : ℝ) + 0))) := by
        rw [List.sum_toFinset _ hnd4]; simp [List.map_cons, List.sum_cons]
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [hsum]
      have i2 := hinv (by omega) g2; have i3 := hinv (by omega) g3; have i4 := hinv (by omega) g4; have i5 := hinv (by omega) g5; norm_num at i2 i3 i4 i5; simp only [one_div] at *; linarith
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h6
  · intro h7
    match hl : l with
    | [a0, a1, a2, a3, a4, a5, a6] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      have g0 : 2 ≤ a0 := (hpr a0 (by simp)).two_le
      have g1 : 3 ≤ a1 := (prime_ge_of_ge_gt (hpr a1 (by simp)) g0 hlt.1.1).1 rfl
      have g2 : 5 ≤ a2 := (prime_ge_of_ge_gt (hpr a2 (by simp)) g1 hlt.2.1.1).2.1 rfl
      have g3 : 7 ≤ a3 := (prime_ge_of_ge_gt (hpr a3 (by simp)) g2 hlt.2.2.1.1).2.2.1 rfl
      have g4 : 11 ≤ a4 := (prime_ge_of_ge_gt (hpr a4 (by simp)) g3 hlt.2.2.2.1.1).2.2.2.1 rfl
      have g5 : 13 ≤ a5 := (prime_ge_of_ge_gt (hpr a5 (by simp)) g4 hlt.2.2.2.2.1.1).2.2.2.2.1 rfl
      have g6 : 17 ≤ a6 := (prime_ge_of_ge_gt (hpr a6 (by simp)) g5 hlt.2.2.2.2.2.1).2.2.2.2.2.1 rfl
      have hnd5 : [a2, a3, a4, a5, a6].Nodup := by
        have : ([a0, a1] ++ [a2, a3, a4, a5, a6]).Nodup := hnd
        exact this.of_append_right
      have hsum : ∑ r ∈ ([a2, a3, a4, a5, a6] : List ℕ).toFinset, (1 / (r : ℝ)) =
          1 / (a2 : ℝ) + (1 / (a3 : ℝ) + (1 / (a4 : ℝ) + (1 / (a5 : ℝ) + (1 / (a6 : ℝ) + 0)))) := by
        rw [List.sum_toFinset _ hnd5]; simp [List.map_cons, List.sum_cons]
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [hsum]
      have i2 := hinv (by omega) g2; have i3 := hinv (by omega) g3; have i4 := hinv (by omega) g4; have i5 := hinv (by omega) g5; have i6 := hinv (by omega) g6; norm_num at i2 i3 i4 i5 i6; simp only [one_div] at *; linarith
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h7
  · intro h8
    match hl : l with
    | [a0, a1, a2, a3, a4, a5, a6, a7] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      have g0 : 2 ≤ a0 := (hpr a0 (by simp)).two_le
      have g1 : 3 ≤ a1 := (prime_ge_of_ge_gt (hpr a1 (by simp)) g0 hlt.1.1).1 rfl
      have g2 : 5 ≤ a2 := (prime_ge_of_ge_gt (hpr a2 (by simp)) g1 hlt.2.1.1).2.1 rfl
      have g3 : 7 ≤ a3 := (prime_ge_of_ge_gt (hpr a3 (by simp)) g2 hlt.2.2.1.1).2.2.1 rfl
      have g4 : 11 ≤ a4 := (prime_ge_of_ge_gt (hpr a4 (by simp)) g3 hlt.2.2.2.1.1).2.2.2.1 rfl
      have g5 : 13 ≤ a5 := (prime_ge_of_ge_gt (hpr a5 (by simp)) g4 hlt.2.2.2.2.1.1).2.2.2.2.1 rfl
      have g6 : 17 ≤ a6 := (prime_ge_of_ge_gt (hpr a6 (by simp)) g5 hlt.2.2.2.2.2.1.1).2.2.2.2.2.1 rfl
      have g7 : 19 ≤ a7 := (prime_ge_of_ge_gt (hpr a7 (by simp)) g6 hlt.2.2.2.2.2.2.1).2.2.2.2.2.2.1 rfl
      have hnd4 : [a4, a5, a6, a7].Nodup := by
        have : ([a0, a1, a2, a3] ++ [a4, a5, a6, a7]).Nodup := hnd
        exact this.of_append_right
      have hsum : ∑ r ∈ ([a4, a5, a6, a7] : List ℕ).toFinset, (1 / (r : ℝ)) =
          1 / (a4 : ℝ) + (1 / (a5 : ℝ) + (1 / (a6 : ℝ) + (1 / (a7 : ℝ) + 0))) := by
        rw [List.sum_toFinset _ hnd4]; simp [List.map_cons, List.sum_cons]
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [hsum]
      have i4 := hinv (by omega) g4; have i5 := hinv (by omega) g5; have i6 := hinv (by omega) g6; have i7 := hinv (by omega) g7; norm_num at i4 i5 i6 i7; simp only [one_div] at *; linarith
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h8

/-- Helper: monotonicity of the sieve factor K(delta) when delta >= delta_lb > 0. -/
private theorem sieve_K_le {s k : ℕ} {δ δ0 : ℝ} (hs1 : 1 ≤ s) (hδ0 : 0 < δ0) (hδ : δ0 ≤ δ) :
    ((((s : ℝ) - 1) / δ + 2) * (2 : ℝ) ^ k - 1) ≤ ((((s : ℝ) - 1) / δ0 + 2) * (2 : ℝ) ^ k - 1) := by
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) - 1 := by have h1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1; linarith
  have hdiv : ((s : ℝ) - 1) / δ ≤ ((s : ℝ) - 1) / δ0 := div_le_div_of_nonneg_left hs_nn hδ0 hδ
  have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  nlinarith

/-- Main Conditional Reduction (MTT 2016 + kernel-checked cutoff table):
Assuming BachLemma1 p p for all primes p > 2791, every odd prime p has a prime primitive root q < p. -/
theorem erdos_985_of_bach
    (hbach : ∀ p : ℕ, p.Prime → 2791 < p → BachLemma1 p p) :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  intro p hp hp2
  by_cases hsmall : p ≤ 2791
  · exact erdos_985_le_2791 p hp hp2 hsmall
  have hgt : 2791 < p := by omega
  haveI : Fact p.Prime := ⟨hp⟩
  have hbach_p : BachLemma1 p p := hbach p hp hgt
  set n := (p - 1).primeFactors.card with hn
  have hm0 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hl_lt : ((p - 1).primeFactors.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_lt _
  have hl_pr : ∀ q ∈ (p - 1).primeFactors.sort (· ≤ ·), q.Prime := fun q hq =>
    (Nat.mem_primeFactors.mp (((p - 1).primeFactors.mem_sort (· ≤ ·)).mp hq)).1
  have hl_len : ((p - 1).primeFactors.sort (· ≤ ·)).length = n := by simp [hn]
  have hl_prod_le : ((p - 1).primeFactors.sort (· ≤ ·)).prod ≤ p - 1 := by
    rw [finset_sort_prod]
    exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (p - 1))
  by_cases hn7 : n ≤ 7
  · by_cases hcut : p ≤ cutoff n
    · exact erdos_985_cutoff_table p hp hp2 hn7 hcut
    · have hgt_cut : cutoff n < p := by omega
      interval_cases n
      · -- n = 0 impossible since p - 1 >= 2791 has a prime factor
        exfalso
        have h2 : ¬ 2 ∣ p := fun h => hp2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)).symm
        have h2dvd : 2 ∣ p - 1 := by omega
        have : 2 ∈ (p - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hm0⟩
        have := Finset.card_pos.mpr ⟨2, this⟩; omega
      · -- n = 1, p >= 2792
        refine exists_primRoot_of_bach_direct hp2 hbach_p ?_
        rw [← hn]
        refine main_ineq_of_threshold (p0 := 2792) (sqLb := 52.8) (logLb := 7.5) (logUb := 8)
          (by norm_num) (by exact_mod_cast (by omega : 2792 ≤ p)) (by norm_num) (by norm_num)
          (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
          (by have := div_le_log_of_pow (x := (2792 : ℝ)) (a := 15) (d := 2) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by have := log_le_div_of_pow (x := (2792 : ℝ)) (a := 8) (d := 1) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by norm_num)
      · -- n = 2, p >= 3023
        refine exists_primRoot_of_bach_direct hp2 hbach_p ?_
        rw [← hn]; simp only [cutoff] at hgt_cut
        refine main_ineq_of_threshold (p0 := 3023) (sqLb := 54.9) (logLb := 8) (logUb := 8.5)
          (by norm_num) (by exact_mod_cast (by omega : 3023 ≤ p)) (by norm_num) (by norm_num)
          (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
          (by have := div_le_log_of_pow (x := (3023 : ℝ)) (a := 8) (d := 1) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by have := log_le_div_of_pow (x := (3023 : ℝ)) (a := 17) (d := 2) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by norm_num)
      · -- n = 3, p >= 15394
        refine exists_primRoot_of_bach_direct hp2 hbach_p ?_
        rw [← hn]; simp only [cutoff] at hgt_cut
        refine main_ineq_of_threshold (p0 := 15394) (sqLb := 124) (logLb := 9.5) (logUb := 10)
          (by norm_num) (by exact_mod_cast (by omega : 15394 ≤ p)) (by norm_num) (by norm_num)
          (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
          (by have := div_le_log_of_pow (x := (15394 : ℝ)) (a := 19) (d := 2) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by have := log_le_div_of_pow (x := (15394 : ℝ)) (a := 10) (d := 1) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by norm_num)
      · -- n = 4, p >= 57986, s = 2 (k = 2)
        simp only [cutoff] at hgt_cut
        obtain ⟨he0, hedvd, hecard, hSne, hScard, hSpr, hSdvd, hSdisj, hcov⟩ :=
          split_primeFactors_spec hm0 (by omega : 1 ≤ 2) (by rw [hl_len]; omega)
        have hsum_le := (sum_inv_drop_le _ hl_lt hl_pr).1 hl_len
        have hδ_ge : (23 / 35 : ℝ) ≤ 1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset, (1 / (r : ℝ)) := by linarith
        refine exists_primRoot_of_bach_sieve hp2 hSne he0 hedvd hSpr hSdvd hSdisj hcov hbach_p (by linarith) ?_
        have hK_le : (((( ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset.card : ℝ) - 1) /
            (1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset, (1 / (r : ℝ))) + 2) *
            (2 : ℝ) ^ (((p - 1).primeFactors.sort (· ≤ ·) |>.take 2).prod).primeFactors.card - 1) ≤
            ((((2 : ℝ) - 1) / (23 / 35) + 2) * (2 : ℝ) ^ 2 - 1) := by
          rw [hScard, hl_len, hecard]; exact sieve_K_le (by omega) (by norm_num) hδ_ge
        have hEp_nn : 0 ≤ bachC (p : ℝ) (p : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
          unfold bachC; positivity
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK_le hEp_nn) ?_
        refine main_ineq_of_threshold (p0 := 57986) (sqLb := 240.8) (logLb := 10.5) (logUb := 11)
          (by norm_num) (by exact_mod_cast (by omega : 57986 ≤ p)) (by norm_num) (by norm_num)
          (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
          (by have := div_le_log_of_pow (x := (57986 : ℝ)) (a := 21) (d := 2) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by have := log_le_div_of_pow (x := (57986 : ℝ)) (a := 11) (d := 1) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by norm_num)
      · -- n = 5, p >= 165894, s = 3 (k = 2)
        simp only [cutoff] at hgt_cut
        obtain ⟨he0, hedvd, hecard, hSne, hScard, hSpr, hSdvd, hSdisj, hcov⟩ :=
          split_primeFactors_spec hm0 (by omega : 1 ≤ 2) (by rw [hl_len]; omega)
        have hsum_le := (sum_inv_drop_le _ hl_lt hl_pr).2.1 hl_len
        have hδ_ge : (218 / 385 : ℝ) ≤ 1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset, (1 / (r : ℝ)) := by linarith
        refine exists_primRoot_of_bach_sieve hp2 hSne he0 hedvd hSpr hSdvd hSdisj hcov hbach_p (by linarith) ?_
        have hK_le : (((( ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset.card : ℝ) - 1) /
            (1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset, (1 / (r : ℝ))) + 2) *
            (2 : ℝ) ^ (((p - 1).primeFactors.sort (· ≤ ·) |>.take 2).prod).primeFactors.card - 1) ≤
            ((((3 : ℝ) - 1) / (218 / 385) + 2) * (2 : ℝ) ^ 2 - 1) := by
          rw [hScard, hl_len, hecard]; exact sieve_K_le (by omega) (by norm_num) hδ_ge
        have hEp_nn : 0 ≤ bachC (p : ℝ) (p : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
          unfold bachC; positivity
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK_le hEp_nn) ?_
        refine main_ineq_of_threshold (p0 := 165894) (sqLb := 407.3) (logLb := 12) (logUb := 12.25)
          (by norm_num) (by exact_mod_cast (by omega : 165894 ≤ p)) (by norm_num) (by norm_num)
          (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
          (by have := div_le_log_of_pow (x := (165894 : ℝ)) (a := 12) (d := 1) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by have := log_le_div_of_pow (x := (165894 : ℝ)) (a := 49) (d := 4) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by norm_num)
      · -- n = 6, p >= 403996, s = 4 (k = 2)
        simp only [cutoff] at hgt_cut
        obtain ⟨he0, hedvd, hecard, hSne, hScard, hSpr, hSdvd, hSdisj, hcov⟩ :=
          split_primeFactors_spec hm0 (by omega : 1 ≤ 2) (by rw [hl_len]; omega)
        have hsum_le := (sum_inv_drop_le _ hl_lt hl_pr).2.2.1 hl_len
        have hδ_ge : (2449 / 5005 : ℝ) ≤ 1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset, (1 / (r : ℝ)) := by linarith
        refine exists_primRoot_of_bach_sieve hp2 hSne he0 hedvd hSpr hSdvd hSdisj hcov hbach_p (by linarith) ?_
        have hK_le : (((( ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset.card : ℝ) - 1) /
            (1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset, (1 / (r : ℝ))) + 2) *
            (2 : ℝ) ^ (((p - 1).primeFactors.sort (· ≤ ·) |>.take 2).prod).primeFactors.card - 1) ≤
            ((((4 : ℝ) - 1) / (2449 / 5005) + 2) * (2 : ℝ) ^ 2 - 1) := by
          rw [hScard, hl_len, hecard]; exact sieve_K_le (by omega) (by norm_num) hδ_ge
        have hEp_nn : 0 ≤ bachC (p : ℝ) (p : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
          unfold bachC; positivity
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK_le hEp_nn) ?_
        refine main_ineq_of_threshold (p0 := 403996) (sqLb := 635.6) (logLb := 12.75) (logUb := 13)
          (by norm_num) (by exact_mod_cast (by omega : 403996 ≤ p)) (by norm_num) (by norm_num)
          (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
          (by have := div_le_log_of_pow (x := (403996 : ℝ)) (a := 51) (d := 4) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by have := log_le_div_of_pow (x := (403996 : ℝ)) (a := 13) (d := 1) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by norm_num)
      · -- n = 7, p >= 858843, s = 5 (k = 2)
        simp only [cutoff] at hgt_cut
        obtain ⟨he0, hedvd, hecard, hSne, hScard, hSpr, hSdvd, hSdisj, hcov⟩ :=
          split_primeFactors_spec hm0 (by omega : 1 ≤ 2) (by rw [hl_len]; omega)
        have hsum_le := (sum_inv_drop_le _ hl_lt hl_pr).2.2.2.1 hl_len
        have hδ_ge : (36628 / 85085 : ℝ) ≤ 1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset, (1 / (r : ℝ)) := by linarith
        refine exists_primRoot_of_bach_sieve hp2 hSne he0 hedvd hSpr hSdvd hSdisj hcov hbach_p (by linarith) ?_
        have hK_le : (((( ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset.card : ℝ) - 1) /
            (1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 2).toFinset, (1 / (r : ℝ))) + 2) *
            (2 : ℝ) ^ (((p - 1).primeFactors.sort (· ≤ ·) |>.take 2).prod).primeFactors.card - 1) ≤
            ((((5 : ℝ) - 1) / (36628 / 85085) + 2) * (2 : ℝ) ^ 2 - 1) := by
          rw [hScard, hl_len, hecard]; exact sieve_K_le (by omega) (by norm_num) hδ_ge
        have hEp_nn : 0 ≤ bachC (p : ℝ) (p : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
          unfold bachC; positivity
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK_le hEp_nn) ?_
        refine main_ineq_of_threshold (p0 := 858843) (sqLb := 926.73) (logLb := 13.5) (logUb := 13.75)
          (by norm_num) (by exact_mod_cast (by omega : 858843 ≤ p)) (by norm_num) (by norm_num)
          (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
          (by have := div_le_log_of_pow (x := (858843 : ℝ)) (a := 27) (d := 2) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by have := log_le_div_of_pow (x := (858843 : ℝ)) (a := 55) (d := 4) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
          (by norm_num)
  · by_cases hn8 : n = 8
    · -- n = 8, p >= 9699691, s = 4 (k = 4)
      have hl8 : ((p - 1).primeFactors.sort (· ≤ ·)).length = 8 := by rw [hl_len, hn8]
      have hp_ge8 : 9699691 ≤ p := by
        have h1 := (sorted_primes_prod_ge_n9 _ hl_lt hl_pr).1 hl8
        omega
      obtain ⟨he0, hedvd, hecard, hSne, hScard, hSpr, hSdvd, hSdisj, hcov⟩ :=
        split_primeFactors_spec hm0 (by omega : 1 ≤ 4) (by rw [hl8]; omega)
      have hsum_le := (sum_inv_drop_le _ hl_lt hl_pr).2.2.2.2 hl8
      have hδ_ge : (72 / 100 : ℝ) ≤ 1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 4).toFinset, (1 / (r : ℝ)) := by linarith
      refine exists_primRoot_of_bach_sieve hp2 hSne he0 hedvd hSpr hSdvd hSdisj hcov hbach_p (by linarith) ?_
      have hK_le : (((( ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 4).toFinset.card : ℝ) - 1) /
          (1 - ∑ r ∈ ((p - 1).primeFactors.sort (· ≤ ·) |>.drop 4).toFinset, (1 / (r : ℝ))) + 2) *
          (2 : ℝ) ^ (((p - 1).primeFactors.sort (· ≤ ·) |>.take 4).prod).primeFactors.card - 1) ≤
          ((((4 : ℝ) - 1) / (72 / 100) + 2) * (2 : ℝ) ^ 4 - 1) := by
        rw [hScard, hl8, hecard]; exact sieve_K_le (by omega) (by norm_num) hδ_ge
      have hEp_nn : 0 ≤ bachC (p : ℝ) (p : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
        unfold bachC; positivity
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK_le hEp_nn) ?_
      refine main_ineq_of_threshold (p0 := 9699691) (sqLb := 3114.4) (logLb := 16) (logUb := 16.5)
        (by norm_num) (by exact_mod_cast hp_ge8) (by norm_num) (by norm_num)
        (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
        (by have := div_le_log_of_pow (x := (9699691 : ℝ)) (a := 16) (d := 1) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
        (by have := log_le_div_of_pow (x := (9699691 : ℝ)) (a := 33) (d := 2) (by norm_num) (by norm_num) (by norm_num); norm_num at this; linarith)
        (by norm_num)
    · -- n >= 9, direct (s = 0)
      have hn9 : 9 ≤ n := by omega
      have hl9 : 9 ≤ ((p - 1).primeFactors.sort (· ≤ ·)).length := by rw [hl_len]; exact hn9
      have hprod9 := (sorted_primes_prod_ge_n9 _ hl_lt hl_pr).2 hl9
      rw [hl_len] at hprod9
      have hp_ge9 : (223092870 : ℝ) * (29 : ℝ) ^ (n - 9) ≤ (p : ℝ) := by
        have hnat : 223092870 * 29 ^ (n - 9) ≤ p := by omega
        exact_mod_cast hnat
      refine exists_primRoot_of_bach_direct hp2 hbach_p ?_
      rw [← hn]
      exact direct_ineq_ge9 hn9 hp_ge9

end Erdos985

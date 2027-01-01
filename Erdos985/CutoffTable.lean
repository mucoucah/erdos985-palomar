module

public import Erdos985.CutoffN267
public import Erdos985.CutoffN3
public import Erdos985.CutoffN4
public import Erdos985.CutoffN5

@[expose] public section

namespace Erdos985

private theorem odd_prime_factor_le_of_bound {m n r maxR : ℕ}
    (heven : 2 ∣ m) (hm_pos : 0 < m)
    (hcard : m.primeFactors.card = n)
    (hm_le : m ≤ cutoff n - 1)
    (hr : r ∈ m.primeFactors) (hr2 : r ≠ 2)
    (hprim : 2 * r * (∏ q ∈ (m.primeFactors.erase 2).erase r, q) ≤ m → r ≤ maxR) :
    r ≤ maxR := by
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hm_pos.ne'⟩
  let S := (m.primeFactors.erase 2).erase r
  have hS_sub : S ⊆ m.primeFactors := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have h2_not_S : 2 ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hr_not_S : r ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  have hprod_dvd : 2 * r * (∏ q ∈ S, q) ∣ m := by
    have hdisj : Disjoint ({2, r} : Finset ℕ) S := by
      rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsub : ({2, r} : Finset ℕ) ∪ S ⊆ m.primeFactors := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact h2mem
        · exact hr
      · exact hS_sub h2
    have hdvd_all : ∏ q ∈ ({2, r} : Finset ℕ) ∪ S, q ∣ m :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd m)
    rw [Finset.prod_union hdisj, Finset.prod_pair hr2.symm] at hdvd_all
    simpa [mul_assoc] using hdvd_all
  exact hprim (Nat.le_of_dvd hm_pos hprod_dvd)

private theorem erdos_985_of_n_checked (n maxR : ℕ) (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    (ps : List ℕ) (hpw : ps.Pairwise (· < ·)) (hge2 : ∀ r ∈ ps, 2 ≤ r)
    (hcomp : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ maxR → r ∈ ps)
    (hbound : ∀ {m r : ℕ}, 2 ∣ m → 0 < m → m.primeFactors.card = n → m ≤ cutoff n - 1 →
      r ∈ m.primeFactors → r ≠ 2 → r ≤ maxR)
    (cs : List (List LeafCert))
    (hcheck : checkAllChunks (enumEvenOmega (cutoff n - 1) n ps) cs = true)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hcard : (p - 1).primeFactors.card = n)
    (hle : p ≤ cutoff n) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  by_cases hsmall : p ≤ 2791
  · exact erdos_985_le_2791 p hp hp2 hsmall
  · have hgt : 2791 < p := by omega
    let m := p - 1
    have hp_eq : m + 1 = p := by have := hp.two_le; omega
    have hm_pos : 0 < m := by have := hp.two_le; omega
    have heven : 2 ∣ m := by
      have h2 : ¬ 2 ∣ p := fun h => hp2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)).symm
      omega
    have hm_le : m ≤ cutoff n - 1 := by omega
    have hm_lt20 : m < 2 ^ 20 := by
      have hcut : cutoff n ≤ 858842 := by interval_cases n <;> decide
      omega
    have hodd_mem : ∀ r ∈ m.primeFactors, r ≠ 2 → r ∈ ps := by
      intro r hr hr2
      have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
      exact hcomp r hrp hr2 (hbound heven hm_pos hcard hm_le hr hr2)
    obtain ⟨fs, hfs, hmem⟩ := mem_enumEvenOmega hpw hge2
      heven hm_pos hm_le hm_lt20 hcard hodd_mem
    obtain ⟨c, hc⟩ := checkAllChunks_sound cs _ hcheck m fs hmem
    have hp_m1 : (m + 1).Prime := by rwa [hp_eq]
    obtain ⟨q, hqp, hqlt, hqord⟩ := checkLeaf_sound hm_lt20 hfs hc (by omega) hp_m1
    rw [hp_eq] at hqlt hqord
    exact ⟨q, hqp, hqlt, by simpa [m] using hqord⟩


private theorem erdos_985_of_n_checked_fast (n maxR : ℕ) (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    (ps : List ℕ) (hpw : ps.Pairwise (· < ·)) (hge2 : ∀ r ∈ ps, 2 ≤ r)
    (hcomp : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ maxR → r ∈ ps)
    (hbound : ∀ {m r : ℕ}, 2 ∣ m → 0 < m → m.primeFactors.card = n → m ≤ cutoff n - 1 →
      r ∈ m.primeFactors → r ≠ 2 → r ≤ maxR)
    (cs : List (List LeafCert))
    (hcheck : checkAllChunks (enumEvenOmegaFast (cutoff n - 1) n ps) cs = true)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hcard : (p - 1).primeFactors.card = n)
    (hle : p ≤ cutoff n) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  by_cases hsmall : p ≤ 2791
  · exact erdos_985_le_2791 p hp hp2 hsmall
  · have hgt : 2791 < p := by omega
    let m := p - 1
    have hp_eq : m + 1 = p := by have := hp.two_le; omega
    have hm_pos : 0 < m := by have := hp.two_le; omega
    have heven : 2 ∣ m := by
      have h2 : ¬ 2 ∣ p := fun h => hp2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)).symm
      omega
    have hm_le : m ≤ cutoff n - 1 := by omega
    have hm_lt20 : m < 2 ^ 20 := by
      have hcut : cutoff n ≤ 858842 := by interval_cases n <;> decide
      omega
    have hodd_mem : ∀ r ∈ m.primeFactors, r ≠ 2 → r ∈ ps := by
      intro r hr hr2
      have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
      exact hcomp r hrp hr2 (hbound heven hm_pos hcard hm_le hr hr2)
    obtain ⟨fs, hfs, hmem⟩ := mem_enumEvenOmegaFastFast hpw hge2
      heven hm_pos hm_le hm_lt20 hcard hodd_mem
    obtain ⟨c, hc⟩ := checkAllChunks_sound cs _ hcheck m fs hmem
    have hp_m1 : (m + 1).Prime := by rwa [hp_eq]
    obtain ⟨q, hqp, hqlt, hqord⟩ := checkLeaf_sound hm_lt20 hfs hc (by omega) hp_m1
    rw [hp_eq] at hqlt hqord
    exact ⟨q, hqp, hqlt, by simpa [m] using hqord⟩

private theorem filter_pw (b : ℕ) : (oddPrimes2565.filter (· ≤ b)).Pairwise (· < ·) :=
  oddPrimes2565_pw.filter _

private theorem filter_ge2 (b : ℕ) : ∀ r ∈ oddPrimes2565.filter (· ≤ b), 2 ≤ r := fun r hr =>
  oddPrimes2565_ge2 r (List.mem_of_mem_filter hr)

private theorem filter_comp (b : ℕ) (hb : b ≤ 2565) :
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ b → r ∈ oddPrimes2565.filter (· ≤ b) := fun r hrp hr2 hle =>
  List.mem_filter.mpr ⟨oddPrimes2565_complete hrp hr2 (le_trans hle hb), decide_eq_true hle⟩

private theorem bound_n6 {m r : ℕ} (heven : 2 ∣ m) (hm_pos : 0 < m)
    (hcard : m.primeFactors.card = 6) (hm_le : m ≤ cutoff 6 - 1)
    (hr : r ∈ m.primeFactors) (hr2 : r ≠ 2) : r ≤ 174 := by
  refine odd_prime_factor_le_of_bound heven hm_pos hcard hm_le hr hr2 (fun hmul => ?_)
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hm_pos.ne'⟩
  let S := (m.primeFactors.erase 2).erase r
  have hScard : S.card = 4 := by
    have hr_e : r ∈ m.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hr2, hr⟩
    rw [Finset.card_erase_of_mem hr_e, Finset.card_erase_of_mem h2mem, hcard]
  have hSpr : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq => by
    have h1 := Finset.mem_erase.mp (Finset.mem_erase.mp hq).2
    exact ⟨(Nat.mem_primeFactors.mp h1.2).1, h1.1⟩
  have hge := (prod_ge_primorial_odd S hSpr).2.2.2.2.1 hScard
  simp only [cutoff] at hm_le
  have : 2 * r * 1155 ≤ 403994 := le_trans (Nat.mul_le_mul_left (2 * r) hge) (le_trans hmul hm_le)
  omega

private theorem bound_n7 {m r : ℕ} (heven : 2 ∣ m) (hm_pos : 0 < m)
    (hcard : m.primeFactors.card = 7) (hm_le : m ≤ cutoff 7 - 1)
    (hr : r ∈ m.primeFactors) (hr2 : r ≠ 2) : r ≤ 28 := by
  refine odd_prime_factor_le_of_bound heven hm_pos hcard hm_le hr hr2 (fun hmul => ?_)
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hm_pos.ne'⟩
  let S := (m.primeFactors.erase 2).erase r
  have hScard : S.card = 5 := by
    have hr_e : r ∈ m.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hr2, hr⟩
    rw [Finset.card_erase_of_mem hr_e, Finset.card_erase_of_mem h2mem, hcard]
  have hSpr : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq => by
    have h1 := Finset.mem_erase.mp (Finset.mem_erase.mp hq).2
    exact ⟨(Nat.mem_primeFactors.mp h1.2).1, h1.1⟩
  have hge := (prod_ge_primorial_odd S hSpr).2.2.2.2.2 hScard
  simp only [cutoff] at hm_le
  have : 2 * r * 15015 ≤ 858841 := le_trans (Nat.mul_le_mul_left (2 * r) hge) (le_trans hmul hm_le)
  omega

/-- Unconditional kernel-checked proof of Erdos Problem #985 for every odd prime p
with omega(p - 1) <= 7 and p <= cutoff (omega(p - 1)) (MTT 2016, Theorem 3 finite table,
covering up to p <= 858,842). Pure kernel decide -- zero sorry, zero native_decide. -/
theorem erdos_985_cutoff_table (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hω : (p - 1).primeFactors.card ≤ 7)
    (hle : p ≤ cutoff (p - 1).primeFactors.card) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  set n := (p - 1).primeFactors.card with hn
  interval_cases n
  · simp [cutoff] at hle; have := hp.two_le; omega
  · have : p ≤ 2791 := by simp [cutoff] at hle; omega
    exact erdos_985_le_2791 p hp hp2 this
  · exact erdos_985_of_n_checked_fast 2 2565 (by omega) (by omega) oddPrimes2565
      oddPrimes2565_pw oddPrimes2565_ge2 (fun r hp hr hle => oddPrimes2565_complete hp hr hle)
      (fun h1 h2 h3 h4 h5 h6 => odd_prime_factor_le_2565 h1 h2 (by omega) (by omega) h3 h4 h5 h6)
      _ check_n2_ok p hp hp2 hn.symm hle
  · exact erdos_985_of_n_checked 3 2565 (by omega) (by omega) oddPrimes2565
      oddPrimes2565_pw oddPrimes2565_ge2 (fun r hp hr hle => oddPrimes2565_complete hp hr hle)
      (fun h1 h2 h3 h4 h5 h6 => odd_prime_factor_le_2565 h1 h2 (by omega) (by omega) h3 h4 h5 h6)
      _ check_n3_ok p hp hp2 hn.symm hle
  · exact erdos_985_of_n_checked 4 2565 (by omega) (by omega) oddPrimes2565
      oddPrimes2565_pw oddPrimes2565_ge2 (fun r hp hr hle => oddPrimes2565_complete hp hr hle)
      (fun h1 h2 h3 h4 h5 h6 => odd_prime_factor_le_2565 h1 h2 (by omega) (by omega) h3 h4 h5 h6)
      _ check_n4_ok p hp hp2 hn.symm hle
  · exact erdos_985_of_n_checked 5 2565 (by omega) (by omega) oddPrimes2565
      oddPrimes2565_pw oddPrimes2565_ge2 (fun r hp hr hle => oddPrimes2565_complete hp hr hle)
      (fun h1 h2 h3 h4 h5 h6 => odd_prime_factor_le_2565 h1 h2 (by omega) (by omega) h3 h4 h5 h6)
      _ check_n5_ok p hp hp2 hn.symm hle
  · exact erdos_985_of_n_checked_fast 6 174 (by omega) (by omega) (oddPrimes2565.filter (· ≤ 174))
      (filter_pw 174) (filter_ge2 174) (filter_comp 174 (by omega)) bound_n6
      _ check_n6_ok p hp hp2 hn.symm hle
  · exact erdos_985_of_n_checked_fast 7 28 (by omega) (by omega) (oddPrimes2565.filter (· ≤ 28))
      (filter_pw 28) (filter_ge2 28) (filter_comp 28 (by omega)) bound_n7
      _ check_n7_ok p hp hp2 hn.symm hle

end Erdos985

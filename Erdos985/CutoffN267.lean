module

public import Erdos985.CutoffChunks

@[expose] public section

namespace Erdos985

/-- Pruned product enumerator: since ps is strictly increasing, any rem+1 elements
from r :: rs have product >= r^(rem+1), so acc * r^(rem+1) > bound implies empty. -/
def enumProductsFast (bound : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List (ℕ × List ℕ)
  | 0, acc, fs, _ => [(acc, fs)]
  | _ + 1, _, _, [] => []
  | rem + 1, acc, fs, r :: rs =>
    if acc * r ^ (rem + 1) > bound then []
    else
      ((enumPow 20 bound r (acc * r)).flatMap fun acc' =>
        enumProductsFast bound rem acc' (r :: fs) rs) ++
      enumProductsFast bound (rem + 1) acc fs rs

theorem mem_enumProductsFastFast (bound : ℕ) :
    ∀ (rem : ℕ) (ps : List ℕ) (qs : List (ℕ × ℕ)) (acc : ℕ) (fs : List ℕ),
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, 2 ≤ p) →
    qs.length = rem →
    (qs.map Prod.fst).Sublist ps →
    (∀ re ∈ qs, 1 ≤ re.2 ∧ re.2 ≤ 20) →
    0 < acc →
    acc * facProd qs ≤ bound →
    (acc * facProd qs, (qs.map Prod.fst).reverse ++ fs) ∈ enumProductsFast bound rem acc fs ps := by
  intro rem
  induction rem with
  | zero =>
    intro ps qs acc fs _ _ hlen _ _ _ _
    cases qs with
    | nil => simp [enumProductsFast, facProd]
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro ps
    induction ps with
    | nil =>
      intro qs acc fs _ _ hlen hsub _ _ _
      cases qs with
      | nil => simp at hlen
      | cons _ _ => simp at hsub
    | cons r rs ihrs =>
      intro qs acc fs hpw hge2 hlen hsub hexp hacc hle
      have hr2 : 2 ≤ r := hge2 r (by simp)
      have hrs_pw : rs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hrs_ge2 : ∀ p ∈ rs, 2 ≤ p := fun p hp => hge2 p (by simp [hp])
      cases qs with
      | nil => simp at hlen
      | cons hd tl =>
        have hhd_ge1 : 1 ≤ hd.2 := (hexp hd (by simp)).1
        have hhd_le20 : hd.2 ≤ 20 := (hexp hd (by simp)).2
        have hfp : facProd (hd :: tl) = hd.1 ^ hd.2 * facProd tl := by
          simp [facProd_eq_prod]
        have hhd_mem : hd.1 ∈ r :: rs := hsub.subset (by simp)
        have hr_le_hd : r ≤ hd.1 := by
          rcases List.mem_cons.mp hhd_mem with rfl | hmem
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw).1 hd.1 hmem)
        have htl_pos : 1 ≤ facProd tl := by
          rw [facProd_eq_prod]
          apply List.one_le_prod
          intro x hx
          rcases List.mem_map.mp hx with ⟨re, hre, rfl⟩
          have hre_mem : re.1 ∈ r :: rs := hsub.subset (by simp [List.mem_map_of_mem hre])
          exact Nat.one_le_pow _ _ (by have := hge2 re.1 hre_mem; omega)
        have hhd_pow_ge : hd.1 ≤ hd.1 ^ hd.2 :=
          le_trans (by simp) (Nat.pow_le_pow_right (by omega) hhd_ge1)
        have hacc_r : acc * r ≤ bound := by
          have : acc * r ≤ acc * hd.1 := Nat.mul_le_mul_left acc hr_le_hd
          have : acc * hd.1 ≤ acc * (hd.1 ^ hd.2 * facProd tl) := by
            have : hd.1 ≤ hd.1 ^ hd.2 * facProd tl := le_trans hhd_pow_ge (Nat.le_mul_of_pos_right _ htl_pos)
            exact Nat.mul_le_mul_left acc this
          rw [hfp] at hle; omega
        unfold enumProductsFast
        have hpow_ge : r ^ (rem + 1) ≤ facProd (hd :: tl) := by
          rw [facProd_eq_prod]
          have hq_ge : ∀ re ∈ hd :: tl, r ≤ re.1 ^ re.2 := fun re hre => by
            have hmem : re.1 ∈ r :: rs := hsub.subset (List.mem_map_of_mem hre)
            have hrq : r ≤ re.1 := by
              rcases List.mem_cons.mp hmem with rfl | h2
              · exact le_rfl
              · exact le_of_lt ((List.pairwise_cons.mp hpw).1 re.1 h2)
            exact le_trans hrq (Nat.le_self_pow (by have := (hexp re hre).1; omega) re.1)
          have h1 : ∀ l : List (ℕ × ℕ), (∀ re ∈ l, r ≤ re.1 ^ re.2) →
              (l.map (fun _ => r)).prod ≤ (l.map (fun re => re.1 ^ re.2)).prod := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a l ihl =>
              intro h; simp only [List.map_cons, List.prod_cons]
              exact Nat.mul_le_mul (h a (by simp)) (ihl fun re hre => h re (by simp [hre]))
          have h2 := h1 (hd :: tl) hq_ge
          rw [List.map_const', List.prod_replicate, hlen] at h2
          exact h2
        have hnotgt : ¬ acc * r ^ (rem + 1) > bound := by
          have := le_trans (Nat.mul_le_mul_left acc hpow_ge) hle
          omega
        simp only [hnotgt, ↓reduceIte, List.mem_append]
        cases hsub with
        | cons _ hsub' =>
          right
          exact ihrs (hd :: tl) acc fs hrs_pw hrs_ge2 hlen hsub' hexp hacc hle
        | cons_cons _ hsub' =>
          left
          rw [List.mem_flatMap]
          refine ⟨acc * hd.1 ^ hd.2, ?_, ?_⟩
          · have hpow_eq : acc * hd.1 ^ hd.2 = (acc * hd.1) * hd.1 ^ (hd.2 - 1) := by
              cases he : hd.2 with
              | zero => omega
              | succ e' => simp [pow_succ', mul_assoc]
            rw [hpow_eq]
            apply mem_enumPow 20 bound hd.1 (acc * hd.1) (hd.2 - 1) hr2 (by positivity)
            · rw [← hpow_eq]
              rw [hfp] at hle
              exact le_trans (Nat.mul_le_mul_left acc (Nat.le_mul_of_pos_right _ htl_pos)) hle
            · omega
          · have hlen' : tl.length = rem := by simp at hlen; omega
            have hexp' : ∀ re ∈ tl, 1 ≤ re.2 ∧ re.2 ≤ 20 := fun re hre => hexp re (by simp [hre])
            have hacc' : 0 < acc * hd.1 ^ hd.2 := by positivity
            have hle' : (acc * hd.1 ^ hd.2) * facProd tl ≤ bound := by
              rw [mul_assoc, ← hfp]; exact hle
            have hrec := ih rs tl (acc * hd.1 ^ hd.2) (hd.1 :: fs) hrs_pw hrs_ge2 hlen' hsub' hexp' hacc' hle'
            have heq1 : (acc * hd.1 ^ hd.2) * facProd tl = acc * facProd (hd :: tl) := by
              rw [hfp, mul_assoc]
            have heq2 : (tl.map Prod.fst).reverse ++ (hd.1 :: fs) =
                ((hd :: tl).map Prod.fst).reverse ++ fs := by simp
            rw [← heq1, ← heq2]
            exact hrec

/-- Every even `m > 0` with `m < 2^20` and all odd prime factors in `ps` (strictly increasing,
all ≥ 2) and `m.primeFactors.card = n` (`n ≥ 1`) appears in
`(enumPow 20 bound 2 2).flatMap fun a => enumProductsFast bound (n - 1) a [2] ps`! -/
def enumEvenOmegaFast (bound n : ℕ) (ps : List ℕ) : List (ℕ × List ℕ) :=
  (enumPow 20 bound 2 2).flatMap fun a => enumProductsFast bound (n - 1) a [2] ps

theorem mem_enumEvenOmegaFastFast {bound n m : ℕ} {ps : List ℕ}
    (hpw : ps.Pairwise (· < ·))
    (hge2 : ∀ r ∈ ps, 2 ≤ r)
    (heven : 2 ∣ m) (hm_pos : 0 < m) (hm_le : m ≤ bound) (hm_lt20 : m < 2 ^ 20)
    (hcard : m.primeFactors.card = n)
    (hodd_mem : ∀ r ∈ m.primeFactors, r ≠ 2 → r ∈ ps) :
    ∃ fs, (∀ r : ℕ, r.Prime → r ∣ m → r ∈ fs) ∧ (m, fs) ∈ enumEvenOmegaFast bound n ps := by
  classical
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hm_pos.ne'⟩
  have hn1 : 1 ≤ n := by
    rw [← hcard]; exact Finset.card_pos.mpr ⟨2, h2mem⟩
  let e2 := m.factorization 2
  have he2_pos : 1 ≤ e2 := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm_pos.ne' heven
  have he2_lt20 : e2 < 20 := by
    have hpow_le : 2 ^ e2 ≤ m := Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m 2)
    by_contra hge
    have h20 : 2 ^ 20 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let oddSet : Finset ℕ := m.primeFactors.erase 2
  let qsList : List ℕ := ps.filter (fun r => r ∈ oddSet)
  have hqs_sub : qsList.Sublist ps := List.filter_sublist
  have hqs_nodup : qsList.Nodup := (hpw.imp (fun h => ne_of_lt h)).sublist hqs_sub
  have hqs_mem : ∀ r, r ∈ qsList ↔ r ∈ oddSet := by
    intro r
    simp only [qsList, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hr
    have hr' := Finset.mem_erase.mp hr
    exact hodd_mem r hr'.2 hr'.1
  have hqs_toFinset : qsList.toFinset = oddSet := by
    ext r; simp [hqs_mem]
  have hqs_len : qsList.length = n - 1 := by
    have := List.toFinset_card_of_nodup hqs_nodup
    rw [hqs_toFinset] at this
    have hcard_er : oddSet.card = n - 1 := by
      simp [oddSet, Finset.card_erase_of_mem h2mem, hcard]
    omega
  let qs : List (ℕ × ℕ) := qsList.map (fun r => (r, m.factorization r))
  have hqs_fst : qs.map Prod.fst = qsList := by simp [qs, Function.comp_def]
  have hqs_fac : 2 ^ e2 * facProd qs = m := by
    rw [facProd_eq_prod]
    have hmap : qs.map (fun re => re.1 ^ re.2) = qsList.map (fun r => r ^ m.factorization r) := by
      simp [qs, Function.comp_def]
    rw [hmap]
    have hprod_fin : (qsList.map (fun r => r ^ m.factorization r)).prod =
        ∏ r ∈ oddSet, r ^ m.factorization r := by
      rw [← hqs_toFinset, List.prod_toFinset _ hqs_nodup]
    rw [hprod_fin]
    have hfull := Nat.prod_factorization_pow_eq_self hm_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hfull
    have hsplit := Finset.mul_prod_erase m.primeFactors (fun r => r ^ m.factorization r) h2mem
    simpa [e2, oddSet, hfull] using hsplit
  have hqs_exp : ∀ re ∈ qs, 1 ≤ re.2 ∧ re.2 ≤ 20 := by
    intro re hre
    rcases List.mem_map.mp hre with ⟨r, hr, rfl⟩
    have hrm : r ∈ m.primeFactors := (Finset.mem_erase.mp ((hqs_mem r).mp hr)).2
    have hrp : r.Prime := (Nat.mem_primeFactors.mp hrm).1
    have hrd : r ∣ m := (Nat.mem_primeFactors.mp hrm).2.1
    refine ⟨Nat.Prime.factorization_pos_of_dvd hrp hm_pos.ne' hrd, ?_⟩
    have hpow_le : r ^ m.factorization r ≤ m := Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m r)
    have h2pow : 2 ^ m.factorization r ≤ r ^ m.factorization r :=
      Nat.pow_le_pow_left hrp.two_le _
    by_contra hgt
    have h20 : 2 ^ 20 ≤ 2 ^ m.factorization r := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨(qs.map Prod.fst).reverse ++ [2], ?_, ?_⟩
  · intro r hrp hrd
    by_cases hr2 : r = 2
    · subst hr2; simp
    · simp only [List.mem_append, List.mem_reverse, hqs_fst, hqs_mem, oddSet, Finset.mem_erase,
        Nat.mem_primeFactors, List.mem_singleton]
      left; exact ⟨hr2, hrp, hrd, hm_pos.ne'⟩
  · unfold enumEvenOmegaFast
    rw [List.mem_flatMap]
    refine ⟨2 ^ e2, ?_, ?_⟩
    · have hpow_eq : 2 ^ e2 = 2 * 2 ^ (e2 - 1) := by
        cases he : e2 with
        | zero => omega
        | succ e' => simp [pow_succ']
      rw [hpow_eq]
      apply mem_enumPow 20 bound 2 2 (e2 - 1) (by norm_num) (by norm_num)
      · rw [← hpow_eq]
        exact le_trans (Nat.le_of_dvd hm_pos (Nat.ordProj_dvd m 2)) hm_le
      · omega
    · have hmem := mem_enumProductsFastFast bound (n - 1) ps qs (2 ^ e2) [2] hpw hge2
        (by simp [qs, hqs_len]) (by rwa [hqs_fst]) hqs_exp (by positivity)
        (by rw [hqs_fac]; exact hm_le)
      rwa [hqs_fac] at hmem



private def c2_0 : List LeafCert := [.skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip]
private def c2_1 : List LeafCert := [.skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .comp 3, .prim 2, .comp 3, .comp 5, .comp 3, .comp 47, .prim 7, .comp 3, .prim 5, .comp 3, .comp 3, .comp 3, .prim 2, .comp 3, .comp 5, .comp 3, .comp 29, .prim 17, .skip, .skip, .skip, .skip, .skip, .prim 5, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .comp 3, .prim 2, .comp 3, .prim 2]
private def c2_2 : List LeafCert := [.comp 7, .prim 2, .comp 3, .comp 5, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .comp 3, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .comp 3, .comp 5, .comp 13, .comp 3, .comp 3, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .comp 3, .prim 3, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .comp 7, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .comp 3, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .skip, .comp 5, .skip, .skip, .skip, .skip, .comp 3, .skip, .skip]
def certs_n2 : List (List LeafCert) := [c2_0, c2_1, c2_2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem check_n2_ok : checkAllChunks (enumEvenOmegaFast 3021 2 oddPrimes2565) certs_n2 = true := by
  decide

private def c6_0 : List LeafCert := [.comp 59, .prim 11, .comp 173, .prim 3, .comp 13, .comp 31, .comp 19, .comp 127, .comp 53, .comp 17, .prim 3, .comp 191, .comp 73, .comp 29, .comp 37, .prim 7, .prim 7, .comp 41, .comp 109, .comp 83, .prim 29, .comp 13, .comp 229, .comp 19, .prim 3, .prim 11, .comp 13, .comp 23, .prim 3, .prim 2, .comp 491, .prim 11, .comp 67, .prim 41, .prim 7, .comp 167, .prim 29, .prim 3, .prim 7, .prim 3, .comp 41, .prim 17, .comp 83, .comp 173, .comp 89, .prim 7, .comp 257, .prim 11, .comp 241, .comp 101, .comp 11, .comp 17, .comp 23, .comp 347, .prim 3, .prim 3, .comp 103, .prim 7, .comp 17, .comp 337, .prim 19, .prim 23, .comp 43, .comp 11, .comp 31, .comp 29, .comp 157, .comp 19, .comp 11, .comp 31, .comp 197, .prim 7, .comp 13, .comp 11, .prim 13, .prim 2, .comp 19, .comp 47, .comp 13, .comp 139, .comp 199, .prim 2, .comp 11, .comp 23, .prim 3, .prim 3, .comp 41, .comp 37, .prim 2, .comp 251, .comp 37, .comp 11, .comp 17, .prim 11, .prim 3, .comp 13, .comp 11, .prim 3, .comp 43, .comp 23, .prim 41, .comp 13, .prim 11, .prim 3, .prim 3, .prim 3, .prim 59, .prim 19, .comp 13, .prim 7, .comp 11, .prim 3, .comp 281, .comp 17, .comp 37, .comp 29, .comp 19, .comp 101, .comp 73, .comp 503, .prim 7, .comp 23, .comp 13, .comp 307, .comp 11, .prim 2, .prim 7, .prim 2, .comp 79, .comp 89, .comp 157, .prim 2, .comp 83, .comp 53, .comp 11, .comp 11, .comp 229, .comp 107, .comp 23, .comp 31, .comp 29, .comp 79, .comp 41, .prim 3, .comp 191, .prim 47, .comp 37, .comp 79, .comp 7, .comp 17, .prim 11, .prim 3, .comp 7, .comp 163, .prim 11, .comp 127, .comp 101, .comp 23, .comp 7, .comp 29, .comp 227, .comp 103, .comp 173, .prim 3, .comp 7, .prim 7, .comp 61, .comp 7, .comp 67, .comp 149, .comp 41, .comp 19, .comp 89, .prim 3, .comp 409, .prim 3, .comp 17, .comp 13, .prim 2, .comp 139, .comp 23, .comp 53, .comp 61, .comp 7, .comp 83, .comp 97, .comp 103, .comp 7, .comp 73, .comp 43, .comp 389, .prim 3, .comp 17, .comp 241, .prim 2, .comp 7, .comp 7, .comp 23, .comp 109, .prim 3]
private def c6_1 : List LeafCert := [.comp 47, .comp 11, .comp 7, .prim 3, .comp 317, .prim 19, .comp 11, .comp 131, .prim 19, .prim 19, .prim 7, .comp 149, .comp 17, .comp 7, .comp 433, .comp 59, .prim 3, .comp 7, .prim 3, .comp 181, .comp 67, .comp 11, .comp 151, .comp 7, .prim 3, .comp 47, .comp 13, .comp 29, .comp 7, .prim 37, .comp 23, .prim 2, .comp 421, .comp 17, .prim 3, .prim 3, .comp 167, .comp 11, .prim 3, .prim 3, .comp 7, .prim 5, .comp 5, .prim 19, .comp 5, .prim 2, .comp 61, .prim 3, .comp 41, .comp 19, .prim 3, .comp 5, .comp 17, .prim 2, .comp 13, .comp 43, .comp 239, .comp 5, .comp 53, .comp 5, .comp 457, .comp 419, .comp 5, .comp 277, .comp 17, .comp 31, .comp 37, .comp 5, .comp 5, .comp 13, .comp 109, .comp 31, .comp 41, .prim 3, .comp 59, .comp 5, .prim 2, .comp 29, .comp 269, .comp 37, .comp 5, .prim 11, .prim 3, .prim 2, .comp 67, .comp 5, .comp 5, .comp 37, .comp 211, .comp 23, .prim 2, .prim 3, .comp 19, .prim 2, .prim 19, .comp 17, .prim 11, .prim 83, .comp 37, .comp 311, .comp 37, .comp 61, .comp 113, .comp 109, .comp 11, .comp 19, .comp 29, .comp 47, .comp 17, .comp 59, .comp 313, .prim 3, .prim 7, .comp 223, .comp 31, .prim 11, .prim 23, .comp 331, .comp 7, .prim 2, .prim 11, .comp 37, .comp 131, .comp 269, .prim 3, .comp 157, .prim 3, .prim 7, .comp 13, .comp 101, .comp 379, .comp 3, .comp 17, .comp 107, .comp 3, .comp 3, .comp 73, .comp 3, .comp 3, .prim 11, .comp 3, .prim 2, .comp 3, .comp 17, .prim 2, .comp 41, .prim 2, .prim 31, .comp 13, .comp 199, .prim 19, .comp 257, .comp 17, .prim 17, .prim 29, .comp 31, .prim 23, .comp 331, .prim 2, .comp 179, .comp 13, .prim 47, .comp 11, .comp 31, .prim 2, .comp 193, .prim 2, .comp 11, .prim 17, .comp 29, .prim 17, .comp 61, .comp 71, .comp 359, .comp 107, .prim 2, .prim 13, .comp 97, .prim 2, .comp 389, .comp 67, .comp 83, .comp 11, .comp 73, .comp 29, .comp 29, .comp 17, .prim 41, .comp 503, .comp 97, .prim 13, .comp 23, .comp 457, .comp 347, .prim 19, .prim 17, .prim 11, .prim 2, .prim 23, .prim 2]
private def c6_2 : List LeafCert := [.prim 23, .comp 19, .comp 523, .comp 17, .comp 137, .prim 7, .prim 13, .prim 2, .comp 7, .prim 2, .comp 7, .comp 31, .comp 149, .prim 11, .prim 2, .comp 19, .comp 43, .prim 2, .comp 71, .comp 5, .comp 23, .prim 2, .comp 101, .comp 73, .comp 163, .comp 5, .comp 233, .comp 521, .prim 23, .prim 31, .comp 13, .prim 41, .comp 113, .comp 23, .comp 139, .comp 67, .comp 3, .comp 53, .prim 29, .prim 29, .comp 419, .comp 461, .prim 17, .comp 97, .comp 29, .comp 19, .comp 83, .prim 41, .prim 31, .comp 19, .prim 37, .comp 17, .comp 37, .comp 53, .comp 11, .prim 29, .comp 571, .comp 7, .comp 89, .comp 37, .prim 37, .prim 29, .prim 19]
def certs_n6 : List (List LeafCert) := [c6_0, c6_1, c6_2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem check_n6_ok : checkAllChunks (enumEvenOmegaFast 403994 6 (oddPrimes2565.filter (· ≤ 174))) certs_n6 = true := by
  decide

private def c7_0 : List LeafCert := [.comp 19, .comp 17, .comp 139, .comp 263]
def certs_n7 : List (List LeafCert) := [c7_0]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem check_n7_ok : checkAllChunks (enumEvenOmegaFast 858841 7 (oddPrimes2565.filter (· ≤ 28))) certs_n7 = true := by
  decide

end Erdos985

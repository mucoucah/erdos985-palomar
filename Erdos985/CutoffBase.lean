module

public import Mathlib
public import Erdos985.SmallPrimes

@[expose] public section

/-!
# Erdős Problem #985 — Reflection Engine for Cutoff Primes (ω(p-1) ≤ 7, p ≤ 858,842)

Pure-kernel (no native_decide, no sorry) reflection engine for certifying every odd prime
p with 2791 < p ≤ cutoff (ω(p-1)) and ω(p-1) ≤ 7.
-/

namespace Erdos985

/-- MTT 2016 Theorem 3 cutoff for g_hat(p) < p as a function of n = ω(p - 1). -/
def cutoff (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 608
  | 2 => 3022
  | 3 => 15393
  | 4 => 57985
  | 5 => 165893
  | 6 => 403995
  | 7 => 858842
  | _ => 0

/-- 20-bit modular exponentiation (sufficient for all exponents < 2^20 = 1,048,576). -/
def powMod20 (b e m : ℕ) : ℕ := powModAux 20 b e m

/-- Fast primality test for small witnesses q ≤ 120. -/
def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux 12 n 2

theorem isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  by_cases hlt : n < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hdvd => ?_⟩
    by_cases hk2n : k * k ≤ n
    · exact isPrimeAux_sound 12 n 2 (by omega) h k hk2 hk2n hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hm2 : 2 ≤ m := by
        by_contra hmlt
        have : m ≤ 1 := by omega
        interval_cases m <;> omega
      have hm2n : m * m ≤ n := by nlinarith
      exact isPrimeAux_sound 12 n 2 (by omega) h m hm2 hm2n ⟨k, by linarith⟩

/-- Leaf certificate for an even m = p - 1 with known prime-factor list fs. -/
inductive LeafCert where
  | skip
  | comp (d : ℕ)
  | prim (q : ℕ)
  deriving Repr

def checkLeaf (m : ℕ) (fs : List ℕ) : LeafCert → Bool
  | .skip => m < 2791
  | .comp d => (1 < d) && (d < m + 1) && ((m + 1) % d == 0)
  | .prim q =>
    (q < m + 1) && isPrimeSmall q &&
    fs.all (fun r => powMod20 q (m / r) (m + 1) != 1)

theorem checkLeaf_sound {m : ℕ} {fs : List ℕ} {c : LeafCert}
    (hbound : m < 2 ^ 20)
    (hfs : ∀ r : ℕ, r.Prime → r ∣ m → r ∈ fs)
    (hc : checkLeaf m fs c = true)
    (hgt : 2791 < m + 1)
    (hp : (m + 1).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < m + 1 ∧ orderOf (q : ZMod (m + 1)) = m := by
  cases c with
  | skip =>
    have hm : m < 2791 := of_decide_eq_true hc
    omega
  | comp d =>
    simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hd1, hdn⟩, hmod⟩ := hc
    have hdvd : d ∣ m + 1 := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  | prim q =>
    simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨hqn, hqp⟩, hall⟩ := hc
    have hqPrime : q.Prime := isPrimeSmall_sound hqp
    have : Fact (m + 1).Prime := ⟨hp⟩
    have hq_ne_zero : (q : ZMod (m + 1)) ≠ 0 := by
      intro h0
      have hdvd : m + 1 ∣ q := (ZMod.natCast_eq_zero_iff q (m + 1)).mp h0
      have hle' : m + 1 ≤ q := Nat.le_of_dvd hqPrime.pos hdvd
      omega
    have hpow_one : (q : ZMod (m + 1)) ^ m = 1 := by
      simpa using ZMod.pow_card_sub_one_eq_one hq_ne_zero
    have hord_dvd : orderOf (q : ZMod (m + 1)) ∣ m := orderOf_dvd_of_pow_eq_one hpow_one
    refine ⟨q, hqPrime, hqn, ?_⟩
    by_contra hne
    have hm_pos : 0 < m := by omega
    have hlt : orderOf (q : ZMod (m + 1)) < m :=
      lt_of_le_of_ne (Nat.le_of_dvd hm_pos hord_dvd) hne
    obtain ⟨k, hk⟩ := hord_dvd
    have hk_gt1 : 1 < k := by
      by_contra hk1
      have : k ≤ 1 := by omega
      interval_cases k <;> simp_all <;> omega
    obtain ⟨r, hr_prime, hr_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hr_dvd_m : r ∣ m := dvd_trans hr_dvd_k ⟨orderOf (q : ZMod (m + 1)), by linarith⟩
    have hmem : r ∈ fs := hfs r hr_prime hr_dvd_m
    have hne1 : powMod20 q (m / r) (m + 1) ≠ 1 := hall r hmem
    obtain ⟨t, ht⟩ := hr_dvd_k
    have hdiv_eq : m / r = orderOf (q : ZMod (m + 1)) * t :=
      Nat.div_eq_of_eq_mul_right hr_prime.pos (by nlinarith)
    have hfuel : m / r < 2 ^ 20 := lt_of_le_of_lt (Nat.div_le_self m r) hbound
    have hcast1 : ((powMod20 q (m / r) (m + 1) : ℕ) : ZMod (m + 1)) = 1 := by
      rw [powMod20, powModAux_cast 20 q (m / r) (m + 1) hfuel, hdiv_eq, pow_mul,
        pow_orderOf_eq_one, one_pow]
    have hlt_n : powMod20 q (m / r) (m + 1) < m + 1 :=
      powModAux_lt 20 q (m / r) (m + 1) hp.pos
    have hval1 : powMod20 q (m / r) (m + 1) = 1 := by
      have h1 : (powMod20 q (m / r) (m + 1) : ZMod (m + 1)).val = (1 : ZMod (m + 1)).val := by
        rw [hcast1]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_n, ZMod.val_one] at h1
      exact h1
    exact hne1 hval1

/-- Enumerate all powers acc * r^e ≤ bound for e ≥ 1 (structurally recursive in fuel). -/
def enumPow : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, bound, r, cur =>
    if cur ≤ bound then cur :: enumPow fuel bound r (cur * r) else []

theorem mem_enumPow : ∀ (fuel bound r cur e : ℕ), 2 ≤ r → 0 < cur →
    cur * r ^ e ≤ bound → e < fuel → cur * r ^ e ∈ enumPow fuel bound r cur := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro bound r cur e hr hcur hle he
    unfold enumPow
    have hcur_le : cur ≤ bound := by
      have h1 : 1 ≤ r ^ e := Nat.one_le_pow e r (by omega)
      nlinarith
    simp only [hcur_le, ↓reduceIte]
    cases e with
    | zero => simp
    | succ e =>
      right
      have heq : cur * r ^ (e + 1) = (cur * r) * r ^ e := by ring
      rw [heq] at hle ⊢
      exact ih bound r (cur * r) e hr (by positivity) hle (by omega)

/-- Given a list of `(m, fs)` pairs and a matching list of `LeafCert`s, verify every pair. -/
def checkLeafList : List (ℕ × List ℕ) → List LeafCert → Bool
  | [], [] => true
  | (m, fs) :: ps, c :: cs => checkLeaf m fs c && checkLeafList ps cs
  | _, _ => false

theorem checkLeafList_sound : ∀ (ps : List (ℕ × List ℕ)) (cs : List LeafCert),
    checkLeafList ps cs = true →
    ∀ m fs, (m, fs) ∈ ps → ∃ c, checkLeaf m fs c = true := by
  intro ps
  induction ps with
  | nil => intro cs _ m fs h; simp at h
  | cons hd tl ih =>
    intro cs h m fs hmem
    cases cs with
    | nil => simp [checkLeafList] at h
    | cons c cs =>
      simp only [checkLeafList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact ⟨c, h.1⟩
      · exact ih cs h.2 m fs htl

/-- Enumerate all products `acc * r_1^e_1 * ... * r_rem^e_rem ≤ bound` using primes from `ps`
in strictly increasing order (with `e_i ≥ 1`). -/
def enumProducts (bound : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List (ℕ × List ℕ)
  | 0, acc, fs, _ => [(acc, fs)]
  | _ + 1, _, _, [] => []
  | rem + 1, acc, fs, r :: rs =>
    if acc * r > bound then []
    else
      ((enumPow 20 bound r (acc * r)).flatMap fun acc' =>
        enumProducts bound rem acc' (r :: fs) rs) ++
      enumProducts bound (rem + 1) acc fs rs

/-- Key completeness lemma for `enumProducts`: if `qs` is a strictly-increasing sublist of `ps`
of length `rem` with all elements ≥ 2, and `acc * ∏ (q^e_q) ≤ bound` with `1 ≤ e_q` and `e_q ≤ 20`,
then `(acc * prod, qs.reverse ++ fs)` is emitted by `enumProducts`. -/
theorem mem_enumProducts (bound : ℕ) :
    ∀ (rem : ℕ) (ps : List ℕ) (qs : List (ℕ × ℕ)) (acc : ℕ) (fs : List ℕ),
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, 2 ≤ p) →
    qs.length = rem →
    (qs.map Prod.fst).Sublist ps →
    (∀ re ∈ qs, 1 ≤ re.2 ∧ re.2 ≤ 20) →
    0 < acc →
    acc * facProd qs ≤ bound →
    (acc * facProd qs, (qs.map Prod.fst).reverse ++ fs) ∈ enumProducts bound rem acc fs ps := by
  intro rem
  induction rem with
  | zero =>
    intro ps qs acc fs _ _ hlen _ _ _ _
    cases qs with
    | nil => simp [enumProducts, facProd]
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
        unfold enumProducts
        have hnotgt : ¬ acc * r > bound := by omega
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
`(enumPow 20 bound 2 2).flatMap fun a => enumProducts bound (n - 1) a [2] ps`! -/
def enumEvenOmega (bound n : ℕ) (ps : List ℕ) : List (ℕ × List ℕ) :=
  (enumPow 20 bound 2 2).flatMap fun a => enumProducts bound (n - 1) a [2] ps

theorem mem_enumEvenOmega {bound n m : ℕ} {ps : List ℕ}
    (hpw : ps.Pairwise (· < ·))
    (hge2 : ∀ r ∈ ps, 2 ≤ r)
    (heven : 2 ∣ m) (hm_pos : 0 < m) (hm_le : m ≤ bound) (hm_lt20 : m < 2 ^ 20)
    (hcard : m.primeFactors.card = n)
    (hodd_mem : ∀ r ∈ m.primeFactors, r ≠ 2 → r ∈ ps) :
    ∃ fs, (∀ r : ℕ, r.Prime → r ∣ m → r ∈ fs) ∧ (m, fs) ∈ enumEvenOmega bound n ps := by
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
  · unfold enumEvenOmega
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
    · have hmem := mem_enumProducts bound (n - 1) ps qs (2 ^ e2) [2] hpw hge2
        (by simp [qs, hqs_len]) (by rwa [hqs_fst]) hqs_exp (by positivity)
        (by rw [hqs_fac]; exact hm_le)
      rwa [hqs_fac] at hmem

end Erdos985

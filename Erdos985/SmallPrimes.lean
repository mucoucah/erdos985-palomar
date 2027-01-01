module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem #985 — Small Primes ($3 \le p \le 2791$) and Reduction from MTT 2016

Proves unconditionally (with pure kernel-checked `decide`, zero `native_decide`, zero `sorry`):
1. `erdos_985_le_2791`: every odd prime $p \le 2791$ admits a prime primitive root $q < p$.
2. `erdos_985_of_sqrt_bound`: the verbatim `formal-conjectures` statement `erdos_985`
   follows directly from `erdos_985.variants.sqrt_bound` (McGown–Treviño–Trudgian 2016, Thm 1).
-/

namespace Erdos985

/-- Structurally-recursive binary modular exponentiation on `ℕ` (fast in Lean's kernel). -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModAux fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (b * sq) % m

def powMod (b e m : ℕ) : ℕ := powModAux 13 b e m

theorem powModAux_lt (fuel b e m : ℕ) (hm : 0 < m) : powModAux fuel b e m < m := by
  induction fuel generalizing e with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel ih =>
    unfold powModAux
    split_ifs <;> exact Nat.mod_lt _ hm

theorem powModAux_cast (fuel b e m : ℕ) (hfuel : e < 2 ^ fuel) :
    ((powModAux fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simp at hfuel; omega
    subst he
    simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih' := ih (e / 2) hlt
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        have heq : e / 2 + e / 2 = e := by omega
        rw [ZMod.natCast_mod, Nat.cast_mul, ih', ← pow_add, heq]
      · simp only [hev, ↓reduceIte]
        have heq : 1 + (e / 2 + e / 2) = e := by omega
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih',
          ← pow_add, ← pow_succ', show e / 2 + e / 2 + 1 = e by omega]

/-- Structurally-recursive trial-division primality check (sufficient for $n < 60^2 = 3600$). -/
def isPrimeAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux fuel n (d + 1)

def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux 60 n 2

theorem isPrimeAux_sound : ∀ (fuel n d : ℕ), 2 ≤ d → isPrimeAux fuel n d = true →
    ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d _ h
    simp [isPrimeAux] at h
  | succ fuel ih =>
    intro n d hd h k hdk hk2 hdvd
    unfold isPrimeAux at h
    by_cases h1 : d * d > n
    · have : k * k ≥ d * d := Nat.mul_le_mul hdk hdk
      omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : n % d = 0
      · simp [h2] at h
      · simp only [beq_iff_eq, h2, ↓reduceIte] at h
        by_cases hkd : k = d
        · subst hkd
          exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih n (d + 1) (by omega) h k (by omega) hk2 hdvd

theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases hlt : n < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hdvd => ?_⟩
    by_cases hk2n : k * k ≤ n
    · exact isPrimeAux_sound 60 n 2 (by omega) h k hk2 hk2n hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hm2 : 2 ≤ m := by
        by_contra hmlt
        have : m ≤ 1 := by omega
        interval_cases m <;> omega
      have hm2n : m * m ≤ n := by nlinarith
      exact isPrimeAux_sound 60 n 2 (by omega) h m hm2 hm2n ⟨k, by linarith⟩

/-- Certificate for an odd integer `n ≥ 3`. -/
inductive Cert where
  | comp (d : ℕ)
  | prim (q : ℕ) (fac : List (ℕ × ℕ))
  deriving Repr

def facProd (fac : List (ℕ × ℕ)) : ℕ :=
  fac.foldl (fun acc re => acc * re.1 ^ re.2) 1

theorem facProd_eq_prod (fac : List (ℕ × ℕ)) :
    facProd fac = (fac.map (fun re => re.1 ^ re.2)).prod := by
  suffices ∀ init, fac.foldl (fun acc re => acc * re.1 ^ re.2) init =
      init * (fac.map (fun re => re.1 ^ re.2)).prod by
    simpa [facProd] using this 1
  induction fac with
  | nil => intro init; simp
  | cons hd tl ih =>
    intro init
    simp [List.foldl_cons, ih, mul_assoc]

theorem prime_dvd_facProd_mem {r : ℕ} (hr : r.Prime) {fac : List (ℕ × ℕ)}
    (hpr : ∀ re ∈ fac, re.1.Prime) (hdvd : r ∣ facProd fac) :
    ∃ e, (r, e) ∈ fac := by
  rw [facProd_eq_prod] at hdvd
  induction fac with
  | nil =>
    simp at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have h1' : r ∣ hd.1 := hr.dvd_of_dvd_pow h1
      have hhd : hd.1.Prime := hpr hd (by simp)
      have heq : r = hd.1 := (hhd.eq_one_or_self_of_dvd r h1').resolve_left hr.ne_one
      exact ⟨hd.2, by cases hd; simp [heq]⟩
    · obtain ⟨e, he⟩ := ih (fun re hre => hpr re (by simp [hre])) h2
      exact ⟨e, by simp [he]⟩

def checkCert (n : ℕ) : Cert → Bool
  | .comp d => (1 < d) && (d < n) && (n % d == 0)
  | .prim q fac =>
    (q < n) && isPrimeBool q &&
    (facProd fac == n - 1) &&
    fac.all (fun re => isPrimeBool re.1 && (powMod q ((n - 1) / re.1) n != 1))

theorem checkCert_sound {n : ℕ} {c : Cert} (hle : n ≤ 2791) (hc : checkCert n c = true)
    (hp : n.Prime) :
    ∃ q : ℕ, q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = n - 1 := by
  cases c with
  | comp d =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hd1, hdn⟩, hmod⟩ := hc
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  | prim q fac =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨hqn, hqp⟩, hprod⟩, hall⟩ := hc
    have hqPrime : q.Prime := isPrimeBool_sound hqp
    have : Fact n.Prime := ⟨hp⟩
    have hq_ne_zero : (q : ZMod n) ≠ 0 := by
      intro h0
      have hdvd : n ∣ q := (ZMod.natCast_eq_zero_iff q n).mp h0
      have hle' : n ≤ q := Nat.le_of_dvd hqPrime.pos hdvd
      omega
    have hpow_one : (q : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne_zero
    have hord_dvd : orderOf (q : ZMod n) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hpow_one
    refine ⟨q, hqPrime, hqn, ?_⟩
    by_contra hne
    have hlt : orderOf (q : ZMod n) < n - 1 :=
      lt_of_le_of_ne (Nat.le_of_dvd (by have := hp.two_le; omega) hord_dvd) hne
    obtain ⟨k, hk⟩ := hord_dvd
    have hk_gt1 : 1 < k := by
      by_contra hk1
      have : k ≤ 1 := by omega
      interval_cases k
      · have := hp.two_le; omega
      · simp at hk; omega
    obtain ⟨r, hr_prime, hr_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hr_dvd_sub : r ∣ n - 1 := dvd_trans hr_dvd_k ⟨orderOf (q : ZMod n), by linarith⟩
    have hfac_pr : ∀ re ∈ fac, re.1.Prime := fun re hre => isPrimeBool_sound (hall re hre).1
    obtain ⟨e, hmem⟩ := prime_dvd_facProd_mem hr_prime hfac_pr (hprod.symm ▸ hr_dvd_sub)
    have hne1 : powMod q ((n - 1) / r) n ≠ 1 := (hall (r, e) hmem).2
    obtain ⟨m, hm⟩ := hr_dvd_k
    have hdiv_eq : (n - 1) / r = orderOf (q : ZMod n) * m := by
      have : n - 1 = r * (orderOf (q : ZMod n) * m) := by nlinarith
      rw [this, Nat.mul_div_cancel_left _ hr_prime.pos]
    have hfuel : (n - 1) / r < 2 ^ 13 := by
      have : (n - 1) / r ≤ n - 1 := Nat.div_le_self _ _
      omega
    have hcast1 : ((powMod q ((n - 1) / r) n : ℕ) : ZMod n) = 1 := by
      rw [powMod, powModAux_cast 13 q ((n - 1) / r) n hfuel, hdiv_eq, pow_mul,
        pow_orderOf_eq_one, one_pow]
    have hlt_n : powMod q ((n - 1) / r) n < n := powModAux_lt 13 q ((n - 1) / r) n hp.pos
    have hval1 : powMod q ((n - 1) / r) n = 1 := by
      have h1 : (powMod q ((n - 1) / r) n : ZMod n).val = (1 : ZMod n).val := by rw [hcast1]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_n, ZMod.val_one] at h1
      exact h1
    exact hne1 hval1

def checkAllFrom (n : ℕ) : List Cert → Bool
  | [] => true
  | c :: cs => checkCert n c && checkAllFrom (n + 2) cs

theorem checkAllFrom_sound (n : ℕ) (cs : List Cert)
    (hbound : ∀ k < cs.length, n + 2 * k ≤ 2791)
    (h : checkAllFrom n cs = true) :
    ∀ k < cs.length, (n + 2 * k).Prime →
      ∃ q : ℕ, q.Prime ∧ q < n + 2 * k ∧ orderOf (q : ZMod (n + 2 * k)) = n + 2 * k - 1 := by
  induction cs generalizing n with
  | nil => intro k hk; simp at hk
  | cons c tl ih =>
    simp only [checkAllFrom, Bool.and_eq_true] at h
    intro k hk hp
    cases k with
    | zero =>
      have h0 : n ≤ 2791 := by simpa using hbound 0 (by simp)
      simpa using checkCert_sound h0 h.1 (by simpa using hp)
    | succ k =>
      have hk' : k < tl.length := by simp at hk; omega
      have hbound' : ∀ j < tl.length, n + 2 + 2 * j ≤ 2791 := by
        intro j hj
        have := hbound (j + 1) (by simp; omega)
        omega
      have heq : n + 2 + 2 * k = n + 2 * (k + 1) := by omega
      rw [← heq] at hp ⊢
      exact ih (n + 2) hbound' h.2 k hk' hp

def certs_0 : List Cert := [
  Cert.prim 2 [(2, 1)], Cert.prim 2 [(2, 2)], Cert.prim 3 [(2, 1), (3, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (5, 1)], Cert.prim 2 [(2, 2), (3, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 4)], Cert.prim 2 [(2, 1), (3, 2)], Cert.comp 3, Cert.prim 5 [(2, 1), (11, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 2), (7, 1)], Cert.prim 3 [(2, 1), (3, 1), (5, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 2), (3, 2)],
  Cert.comp 3, Cert.prim 7 [(2, 3), (5, 1)], Cert.prim 3 [(2, 1), (3, 1), (7, 1)], Cert.comp 3, Cert.prim 5 [(2, 1), (23, 1)], Cert.comp 7,
  Cert.comp 3, Cert.prim 2 [(2, 2), (13, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 1), (29, 1)], Cert.prim 2 [(2, 2), (3, 1), (5, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 1), (11, 1)], Cert.comp 3, Cert.prim 7 [(2, 1), (5, 1), (7, 1)], Cert.prim 5 [(2, 3), (3, 2)],
  Cert.comp 3, Cert.comp 7, Cert.prim 3 [(2, 1), (3, 1), (13, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (41, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 3 [(2, 3), (11, 1)], Cert.comp 7, Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 5), (3, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 2), (5, 2)], Cert.prim 5 [(2, 1), (3, 1), (17, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (53, 1)], Cert.prim 11 [(2, 2), (3, 3)],
  Cert.comp 3, Cert.prim 3 [(2, 4), (7, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 7, Cert.comp 11,
  Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 2), (7, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (5, 1), (13, 1)], Cert.comp 7,
  Cert.comp 3, Cert.prim 3 [(2, 3), (17, 1)], Cert.prim 2 [(2, 1), (3, 1), (23, 1)], Cert.comp 3, Cert.comp 11, Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 2), (37, 1)], Cert.prim 7 [(2, 1), (3, 1), (5, 2)]
]

theorem certs_0_len : certs_0.length = 75 := by rfl

theorem certs_0_ok : checkAllFrom 3 certs_0 = true := by rfl

def certs_1 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 2), (3, 1), (13, 1)], Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 1), (3, 4)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (83, 1)], Cert.comp 13, Cert.comp 3, Cert.prim 2 [(2, 2), (43, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 1), (89, 1)], Cert.prim 2 [(2, 2), (3, 2), (5, 1)], Cert.comp 3, Cert.comp 5, Cert.comp 11,
  Cert.comp 3, Cert.prim 19 [(2, 1), (5, 1), (19, 1)], Cert.prim 5 [(2, 6), (3, 1)], Cert.comp 3, Cert.prim 2 [(2, 2), (7, 2)], Cert.prim 3 [(2, 1), (3, 2), (11, 1)],
  Cert.comp 3, Cert.comp 7, Cert.comp 5, Cert.comp 3, Cert.comp 11, Cert.prim 2 [(2, 1), (3, 1), (5, 1), (7, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 7, Cert.comp 3, Cert.comp 13, Cert.prim 3 [(2, 1), (3, 1), (37, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (113, 1)], Cert.prim 7 [(2, 2), (3, 1), (19, 1)], Cert.comp 3, Cert.prim 3 [(2, 3), (29, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 7 [(2, 1), (7, 1), (17, 1)], Cert.prim 7 [(2, 4), (3, 1), (5, 1)], Cert.comp 3, Cert.comp 5, Cert.comp 13,
  Cert.comp 3, Cert.prim 11 [(2, 1), (5, 3)], Cert.comp 11, Cert.comp 3, Cert.prim 3 [(2, 8)], Cert.comp 7,
  Cert.comp 3, Cert.prim 5 [(2, 1), (131, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 2), (67, 1)], Cert.prim 43 [(2, 1), (3, 3), (5, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 2), (3, 1), (23, 1)], Cert.comp 3, Cert.prim 3 [(2, 3), (5, 1), (7, 1)], Cert.prim 3 [(2, 1), (3, 1), (47, 1)],
  Cert.comp 3, Cert.comp 7, Cert.comp 17, Cert.comp 3, Cert.prim 2 [(2, 2), (73, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 13, Cert.comp 7
]

theorem certs_1_len : certs_1.length = 75 := by rfl

theorem certs_1_ok : checkAllFrom 153 certs_1 = true := by rfl

def certs_2 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 1), (3, 2), (17, 1)], Cert.comp 3, Cert.prim 17 [(2, 1), (5, 1), (31, 1)], Cert.prim 17 [(2, 3), (3, 1), (13, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 2), (79, 1)], Cert.comp 11, Cert.comp 3, Cert.comp 17, Cert.comp 5,
  Cert.comp 3, Cert.comp 7, Cert.prim 3 [(2, 1), (3, 1), (5, 1), (11, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 19 [(2, 4), (3, 1), (7, 1)],
  Cert.comp 3, Cert.comp 11, Cert.comp 7, Cert.comp 3, Cert.prim 2 [(2, 1), (173, 1)], Cert.prim 2 [(2, 2), (3, 1), (29, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 5), (11, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 7 [(2, 1), (179, 1)], Cert.comp 19,
  Cert.comp 3, Cert.comp 5, Cert.prim 11 [(2, 1), (3, 1), (61, 1)], Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 1), (31, 1)],
  Cert.comp 3, Cert.comp 13, Cert.prim 2 [(2, 1), (3, 3), (7, 1)], Cert.comp 3, Cert.prim 5 [(2, 1), (191, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 2), (97, 1)], Cert.comp 17, Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 2), (3, 2), (11, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 4), (5, 2)], Cert.comp 13, Cert.comp 3, Cert.comp 11, Cert.prim 29 [(2, 3), (3, 1), (17, 1)],
  Cert.comp 3, Cert.comp 7, Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 1), (11, 1), (19, 1)], Cert.prim 2 [(2, 2), (3, 1), (5, 1), (7, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 7, Cert.comp 3, Cert.prim 7 [(2, 1), (5, 1), (43, 1)], Cert.prim 5 [(2, 4), (3, 3)],
  Cert.comp 3, Cert.comp 19, Cert.prim 17 [(2, 1), (3, 1), (73, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (13, 1), (17, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 3 [(2, 6), (7, 1)], Cert.comp 11
]

theorem certs_2_len : certs_2.length = 75 := by rfl

theorem certs_2_ok : checkAllFrom 303 certs_2 = true := by rfl

def certs_3 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 13 [(2, 3), (3, 1), (19, 1)], Cert.comp 3, Cert.prim 2 [(2, 2), (5, 1), (23, 1)], Cert.prim 3 [(2, 1), (3, 1), (7, 1), (11, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (233, 1)], Cert.comp 7, Cert.comp 3, Cert.comp 11, Cert.comp 5,
  Cert.comp 3, Cert.prim 13 [(2, 1), (239, 1)], Cert.comp 13, Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 5)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (5, 1), (7, 2)], Cert.comp 17, Cert.comp 3, Cert.comp 7, Cert.prim 7 [(2, 1), (3, 1), (83, 1)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (251, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 2), (127, 1)], Cert.comp 7,
  Cert.comp 3, Cert.comp 5, Cert.comp 11, Cert.comp 3, Cert.prim 3 [(2, 3), (5, 1), (13, 1)], Cert.prim 2 [(2, 1), (3, 2), (29, 1)],
  Cert.comp 3, Cert.comp 17, Cert.comp 23, Cert.comp 3, Cert.comp 13, Cert.comp 5,
  Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 3), (5, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 1), (7, 1), (13, 1)],
  Cert.comp 3, Cert.comp 19, Cert.comp 7, Cert.comp 3, Cert.prim 2 [(2, 2), (139, 1)], Cert.comp 13,
  Cert.comp 3, Cert.prim 2 [(2, 1), (281, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 3 [(2, 3), (71, 1)], Cert.prim 3 [(2, 1), (3, 1), (5, 1), (19, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 6), (3, 2)], Cert.comp 3, Cert.comp 7, Cert.comp 11,
  Cert.comp 3, Cert.prim 2 [(2, 1), (293, 1)], Cert.comp 19, Cert.comp 3, Cert.prim 3 [(2, 4), (37, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 7 [(2, 1), (13, 1), (23, 1)], Cert.prim 7 [(2, 3), (3, 1), (5, 2)]
]

theorem certs_3_len : certs_3.length = 75 := by rfl

theorem certs_3_ok : checkAllFrom 453 certs_3 = true := by rfl

def certs_4 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 1), (101, 1)], Cert.comp 3, Cert.comp 13, Cert.prim 2 [(2, 2), (3, 2), (17, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 3), (7, 1), (11, 1)], Cert.prim 2 [(2, 1), (3, 1), (103, 1)], Cert.comp 3, Cert.comp 7, Cert.comp 5,
  Cert.comp 3, Cert.comp 17, Cert.prim 3 [(2, 1), (3, 2), (5, 1), (7, 1)], Cert.comp 3, Cert.comp 5, Cert.comp 7,
  Cert.comp 3, Cert.prim 3 [(2, 7), (5, 1)], Cert.prim 11 [(2, 1), (3, 1), (107, 1)], Cert.comp 3, Cert.prim 5 [(2, 1), (17, 1), (19, 1)], Cert.comp 11,
  Cert.comp 3, Cert.prim 2 [(2, 2), (163, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 1), (7, 1), (47, 1)], Cert.prim 2 [(2, 2), (3, 1), (5, 1), (11, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 23, Cert.comp 3, Cert.comp 11, Cert.prim 5 [(2, 5), (3, 1), (7, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 2), (13, 2)], Cert.comp 7, Cert.comp 3, Cert.prim 5 [(2, 1), (11, 1), (31, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 13, Cert.prim 3 [(2, 1), (3, 1), (5, 1), (23, 1)], Cert.comp 3, Cert.comp 5, Cert.comp 17,
  Cert.comp 3, Cert.prim 2 [(2, 2), (5, 2), (7, 1)], Cert.comp 19, Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 1), (59, 1)],
  Cert.comp 3, Cert.comp 23, Cert.comp 5, Cert.comp 3, Cert.prim 11 [(2, 1), (359, 1)], Cert.comp 7,
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 1), (3, 1), (11, 2)], Cert.comp 3, Cert.comp 17, Cert.prim 7 [(2, 2), (3, 1), (61, 1)],
  Cert.comp 3, Cert.comp 11, Cert.prim 3 [(2, 1), (3, 2), (41, 1)], Cert.comp 3, Cert.prim 5 [(2, 1), (7, 1), (53, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 7, Cert.prim 3 [(2, 1), (3, 1), (5, 3)]
]

theorem certs_4_len : certs_4.length = 75 := by rfl

theorem certs_4_ok : checkAllFrom 603 certs_4 = true := by rfl

def certs_5 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 2), (3, 3), (7, 1)], Cert.comp 3, Cert.prim 7 [(2, 3), (5, 1), (19, 1)], Cert.comp 7,
  Cert.comp 3, Cert.comp 13, Cert.prim 11 [(2, 8), (3, 1)], Cert.comp 3, Cert.prim 2 [(2, 2), (193, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 19, Cert.comp 11, Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 1), (131, 1)],
  Cert.comp 3, Cert.comp 7, Cert.comp 13, Cert.comp 3, Cert.prim 2 [(2, 2), (199, 1)], Cert.comp 17,
  Cert.comp 3, Cert.comp 11, Cert.comp 5, Cert.comp 3, Cert.prim 3 [(2, 3), (101, 1)], Cert.prim 3 [(2, 1), (3, 4), (5, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 19, Cert.comp 3, Cert.prim 2 [(2, 2), (5, 1), (41, 1)], Cert.prim 3 [(2, 1), (3, 1), (137, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (7, 1), (59, 1)], Cert.prim 2 [(2, 2), (3, 2), (23, 1)], Cert.comp 3, Cert.comp 7, Cert.comp 5,
  Cert.comp 3, Cert.prim 11 [(2, 1), (419, 1)], Cert.comp 29, Cert.comp 3, Cert.comp 5, Cert.comp 7,
  Cert.comp 3, Cert.comp 23, Cert.prim 2 [(2, 2), (3, 1), (71, 1)], Cert.comp 3, Cert.prim 3 [(2, 3), (107, 1)], Cert.prim 2 [(2, 1), (3, 1), (11, 1), (13, 1)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (431, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 11, Cert.comp 13,
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 2), (3, 1), (73, 1)], Cert.comp 3, Cert.prim 3 [(2, 4), (5, 1), (11, 1)], Cert.prim 2 [(2, 1), (3, 2), (7, 2)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (443, 1)], Cert.comp 7, Cert.comp 3, Cert.comp 19, Cert.comp 5,
  Cert.comp 3, Cert.comp 29, Cert.comp 17
]

theorem certs_5_len : certs_5.length = 75 := by rfl

theorem certs_5_ok : checkAllFrom 753 certs_5 = true := by rfl

def certs_6 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 1), (151, 1)], Cert.comp 3, Cert.prim 17 [(2, 1), (5, 1), (7, 1), (13, 1)], Cert.comp 11,
  Cert.comp 3, Cert.comp 7, Cert.prim 7 [(2, 1), (3, 3), (17, 1)], Cert.comp 3, Cert.comp 13, Cert.comp 5,
  Cert.comp 3, Cert.prim 3 [(2, 5), (29, 1)], Cert.comp 7, Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 3), (3, 2), (13, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 2), (5, 1), (47, 1)], Cert.comp 23, Cert.comp 3, Cert.prim 2 [(2, 1), (11, 1), (43, 1)], Cert.comp 13,
  Cert.comp 3, Cert.prim 3 [(2, 3), (7, 1), (17, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 7, Cert.comp 31,
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 1), (3, 1), (7, 1), (23, 1)], Cert.comp 3, Cert.prim 11 [(2, 1), (5, 1), (97, 1)], Cert.comp 7,
  Cert.comp 3, Cert.prim 3 [(2, 4), (61, 1)], Cert.comp 11, Cert.comp 3, Cert.prim 5 [(2, 1), (491, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 23, Cert.prim 7 [(2, 1), (3, 2), (5, 1), (11, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 7 [(2, 2), (3, 1), (83, 1)],
  Cert.comp 3, Cert.comp 7, Cert.comp 17, Cert.comp 3, Cert.comp 19, Cert.prim 11 [(2, 4), (3, 2), (7, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 2), (11, 1), (23, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 1), (509, 1)], Cert.prim 31 [(2, 2), (3, 1), (5, 1), (17, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 13, Cert.comp 3, Cert.prim 37 [(2, 1), (5, 1), (103, 1)], Cert.prim 5 [(2, 3), (3, 1), (43, 1)],
  Cert.comp 3, Cert.comp 17, Cert.prim 3 [(2, 1), (3, 1), (173, 1)], Cert.comp 3, Cert.comp 7, Cert.comp 5,
  Cert.comp 3, Cert.prim 3 [(2, 3), (131, 1)], Cert.prim 7 [(2, 1), (3, 1), (5, 2), (7, 1)]
]

theorem certs_6_len : certs_6.length = 75 := by rfl

theorem certs_6_ok : checkAllFrom 903 certs_6 = true := by rfl

def certs_7 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 7, Cert.comp 3, Cert.prim 2 [(2, 2), (5, 1), (53, 1)], Cert.prim 3 [(2, 1), (3, 2), (59, 1)],
  Cert.comp 3, Cert.comp 11, Cert.prim 7 [(2, 2), (3, 1), (89, 1)], Cert.comp 3, Cert.comp 29, Cert.comp 5,
  Cert.comp 3, Cert.comp 13, Cert.comp 23, Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 1), (181, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (5, 1), (109, 1)], Cert.prim 5 [(2, 2), (3, 1), (7, 1), (13, 1)], Cert.comp 3, Cert.prim 3 [(2, 3), (137, 1)], Cert.comp 7,
  Cert.comp 3, Cert.prim 5 [(2, 1), (19, 1), (29, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 2), (277, 1)], Cert.comp 11,
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 2), (3, 2), (31, 1)], Cert.comp 3, Cert.comp 19, Cert.prim 2 [(2, 1), (3, 1), (11, 1), (17, 1)],
  Cert.comp 3, Cert.comp 7, Cert.prim 11 [(2, 3), (3, 1), (47, 1)], Cert.comp 3, Cert.comp 11, Cert.comp 5,
  Cert.comp 3, Cert.comp 17, Cert.comp 7, Cert.comp 3, Cert.comp 5, Cert.comp 31,
  Cert.comp 3, Cert.prim 17 [(2, 1), (5, 2), (23, 1)], Cert.prim 5 [(2, 7), (3, 2)], Cert.comp 3, Cert.comp 13, Cert.comp 19,
  Cert.comp 3, Cert.prim 5 [(2, 1), (7, 1), (83, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 1), (3, 2), (5, 1), (13, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 11, Cert.comp 3, Cert.prim 7 [(2, 2), (5, 1), (59, 1)], Cert.comp 7,
  Cert.comp 3, Cert.prim 2 [(2, 1), (593, 1)], Cert.comp 29, Cert.comp 3, Cert.prim 3 [(2, 3), (149, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 11, Cert.prim 11 [(2, 4), (3, 1), (5, 2)]
]

theorem certs_7_len : certs_7.length = 75 := by rfl

theorem certs_7_ok : checkAllFrom 1053 certs_7 = true := by rfl

def certs_8 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 17, Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 1), (101, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 6), (19, 1)], Cert.comp 23, Cert.comp 3, Cert.prim 5 [(2, 1), (13, 1), (47, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 2), (307, 1)], Cert.prim 3 [(2, 1), (3, 1), (5, 1), (41, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 2), (3, 1), (103, 1)],
  Cert.comp 3, Cert.comp 17, Cert.comp 11, Cert.comp 3, Cert.comp 29, Cert.prim 7 [(2, 5), (3, 1), (13, 1)],
  Cert.comp 3, Cert.comp 7, Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 1), (17, 1), (37, 1)], Cert.comp 13,
  Cert.comp 3, Cert.comp 5, Cert.comp 7, Cert.comp 3, Cert.comp 31, Cert.comp 19,
  Cert.comp 3, Cert.prim 2 [(2, 2), (11, 1), (29, 1)], Cert.prim 3 [(2, 1), (3, 2), (71, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (641, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 11 [(2, 3), (7, 1), (23, 1)], Cert.prim 2 [(2, 1), (3, 1), (5, 1), (43, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 17 [(2, 4), (3, 4)],
  Cert.comp 3, Cert.prim 2 [(2, 2), (5, 2), (13, 1)], Cert.prim 7 [(2, 1), (3, 1), (7, 1), (31, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (653, 1)], Cert.comp 7,
  Cert.comp 3, Cert.comp 13, Cert.comp 5, Cert.comp 3, Cert.prim 13 [(2, 1), (659, 1)], Cert.prim 13 [(2, 3), (3, 1), (5, 1), (11, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 1), (13, 1), (17, 1)], Cert.comp 3, Cert.comp 11, Cert.comp 31,
  Cert.comp 3, Cert.comp 7, Cert.comp 13, Cert.comp 3, Cert.comp 17, Cert.comp 5,
  Cert.comp 3, Cert.comp 19, Cert.comp 7
]

theorem certs_8_len : certs_8.length = 75 := by rfl

theorem certs_8_ok : checkAllFrom 1203 certs_8 = true := by rfl

def certs_9 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 23, Cert.comp 3, Cert.prim 3 [(2, 4), (5, 1), (17, 1)], Cert.comp 29,
  Cert.comp 3, Cert.prim 5 [(2, 1), (683, 1)], Cert.comp 37, Cert.comp 3, Cert.prim 2 [(2, 2), (7, 3)], Cert.comp 5,
  Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 1), (5, 1), (23, 1)], Cert.comp 3, Cert.comp 5, Cert.comp 19,
  Cert.comp 3, Cert.comp 13, Cert.comp 7, Cert.comp 3, Cert.comp 11, Cert.prim 13 [(2, 1), (3, 1), (233, 1)],
  Cert.comp 3, Cert.comp 23, Cert.comp 5, Cert.comp 3, Cert.prim 3 [(2, 7), (11, 1)], Cert.comp 17,
  Cert.comp 3, Cert.comp 5, Cert.comp 13, Cert.comp 3, Cert.comp 7, Cert.prim 3 [(2, 1), (3, 2), (79, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (23, 1), (31, 1)], Cert.prim 11 [(2, 2), (3, 1), (7, 1), (17, 1)], Cert.comp 3, Cert.prim 3 [(2, 3), (179, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 7 [(2, 1), (719, 1)], Cert.comp 11, Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 1), (241, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (5, 2), (29, 1)], Cert.prim 2 [(2, 2), (3, 1), (11, 2)], Cert.comp 3, Cert.comp 31, Cert.prim 3 [(2, 1), (3, 6)],
  Cert.comp 3, Cert.comp 7, Cert.comp 5, Cert.comp 3, Cert.comp 13, Cert.prim 7 [(2, 1), (3, 1), (5, 1), (7, 2)],
  Cert.comp 3, Cert.comp 5, Cert.comp 7, Cert.comp 3, Cert.prim 3 [(2, 3), (5, 1), (37, 1)], Cert.prim 2 [(2, 1), (3, 1), (13, 1), (19, 1)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (743, 1)], Cert.prim 29 [(2, 4), (3, 1), (31, 1)], Cert.comp 3, Cert.prim 2 [(2, 2), (373, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 1), (7, 1), (107, 1)], Cert.comp 19
]

theorem certs_9_len : certs_9.length = 75 := by rfl

theorem certs_9_ok : checkAllFrom 1353 certs_9 = true := by rfl

def certs_10 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 11, Cert.comp 3, Cert.prim 11 [(2, 1), (5, 1), (151, 1)], Cert.comp 17,
  Cert.comp 3, Cert.comp 37, Cert.comp 7, Cert.comp 3, Cert.prim 2 [(2, 1), (761, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 11, Cert.prim 2 [(2, 1), (3, 2), (5, 1), (17, 1)], Cert.comp 3, Cert.comp 5, Cert.comp 29,
  Cert.comp 3, Cert.comp 23, Cert.prim 5 [(2, 1), (3, 1), (257, 1)], Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 2), (43, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 4), (97, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 19 [(2, 1), (19, 1), (41, 1)], Cert.comp 7,
  Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 3), (29, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (5, 1), (157, 1)], Cert.comp 11,
  Cert.comp 3, Cert.comp 19, Cert.prim 3 [(2, 1), (3, 1), (263, 1)], Cert.comp 3, Cert.prim 5 [(2, 1), (7, 1), (113, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 7, Cert.comp 37, Cert.comp 3, Cert.comp 5, Cert.prim 11 [(2, 2), (3, 1), (7, 1), (19, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 6), (5, 2)], Cert.comp 7, Cert.comp 3, Cert.prim 5 [(2, 1), (11, 1), (73, 1)], Cert.prim 7 [(2, 3), (3, 1), (67, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 2), (13, 1), (31, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 1), (809, 1)], Cert.prim 2 [(2, 2), (3, 4), (5, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 1), (271, 1)], Cert.comp 3, Cert.comp 7, Cert.comp 23,
  Cert.comp 3, Cert.prim 2 [(2, 2), (409, 1)], Cert.comp 11, Cert.comp 3, Cert.comp 31, Cert.comp 5,
  Cert.comp 3, Cert.comp 17, Cert.comp 13
]

theorem certs_10_len : certs_10.length = 75 := by rfl

theorem certs_10_ok : checkAllFrom 1503 certs_10 = true := by rfl

def certs_11 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 11 [(2, 3), (3, 2), (23, 1)], Cert.comp 3, Cert.comp 11, Cert.prim 3 [(2, 1), (3, 1), (277, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (7, 2), (17, 1)], Cert.prim 2 [(2, 2), (3, 1), (139, 1)], Cert.comp 3, Cert.comp 7, Cert.comp 5,
  Cert.comp 3, Cert.comp 23, Cert.comp 41, Cert.comp 3, Cert.comp 5, Cert.comp 7,
  Cert.comp 3, Cert.comp 19, Cert.prim 2 [(2, 2), (3, 2), (47, 1)], Cert.comp 3, Cert.prim 3 [(2, 5), (53, 1)], Cert.prim 3 [(2, 1), (3, 1), (283, 1)],
  Cert.comp 3, Cert.comp 13, Cert.comp 5, Cert.comp 3, Cert.prim 3 [(2, 2), (7, 1), (61, 1)], Cert.comp 29,
  Cert.comp 3, Cert.comp 5, Cert.comp 17, Cert.comp 3, Cert.prim 3 [(2, 3), (5, 1), (43, 1)], Cert.prim 3 [(2, 1), (3, 1), (7, 1), (41, 1)],
  Cert.comp 3, Cert.comp 11, Cert.comp 7, Cert.comp 3, Cert.prim 2 [(2, 2), (433, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 37, Cert.prim 2 [(2, 2), (3, 1), (5, 1), (29, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 2), (97, 1)],
  Cert.comp 3, Cert.comp 17, Cert.prim 7 [(2, 3), (3, 1), (73, 1)], Cert.comp 3, Cert.comp 7, Cert.prim 7 [(2, 1), (3, 1), (293, 1)],
  Cert.comp 3, Cert.comp 41, Cert.comp 5, Cert.comp 3, Cert.comp 29, Cert.comp 7,
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 4), (3, 1), (37, 1)], Cert.comp 3, Cert.comp 13, Cert.prim 11 [(2, 1), (3, 4), (11, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 1), (19, 1), (47, 1)], Cert.prim 19 [(2, 2), (3, 1), (149, 1)], Cert.comp 3, Cert.comp 11, Cert.comp 5,
  Cert.comp 3, Cert.comp 7, Cert.prim 11 [(2, 3), (3, 2), (5, 2)]
]

theorem certs_11_len : certs_11.length = 75 := by rfl

theorem certs_11_ok : checkAllFrom 1653 certs_11 = true := by rfl

def certs_12 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 13, Cert.comp 3, Cert.prim 41 [(2, 1), (5, 1), (181, 1)], Cert.comp 7,
  Cert.comp 3, Cert.comp 23, Cert.comp 17, Cert.comp 3, Cert.prim 5 [(2, 1), (911, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 31, Cert.prim 3 [(2, 1), (3, 1), (5, 1), (61, 1)], Cert.comp 3, Cert.comp 5, Cert.comp 11,
  Cert.comp 3, Cert.comp 7, Cert.comp 19, Cert.comp 3, Cert.prim 5 [(2, 1), (13, 1), (71, 1)], Cert.comp 43,
  Cert.comp 3, Cert.comp 17, Cert.comp 5, Cert.comp 3, Cert.comp 11, Cert.prim 2 [(2, 2), (3, 1), (5, 1), (31, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 1), (311, 1)], Cert.comp 3, Cert.prim 19 [(2, 1), (5, 1), (11, 1), (17, 1)], Cert.prim 37 [(2, 4), (3, 2), (13, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 2), (7, 1), (67, 1)], Cert.prim 11 [(2, 1), (3, 1), (313, 1)], Cert.comp 3, Cert.comp 7, Cert.comp 5,
  Cert.comp 3, Cert.prim 3 [(2, 5), (59, 1)], Cert.comp 31, Cert.comp 3, Cert.comp 5, Cert.comp 7,
  Cert.comp 3, Cert.prim 2 [(2, 2), (5, 2), (19, 1)], Cert.comp 11, Cert.comp 3, Cert.prim 2 [(2, 1), (953, 1)], Cert.comp 23,
  Cert.comp 3, Cert.prim 3 [(2, 3), (239, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 19, Cert.comp 17,
  Cert.comp 3, Cert.comp 5, Cert.comp 41, Cert.comp 3, Cert.prim 2 [(2, 1), (5, 1), (193, 1)], Cert.prim 5 [(2, 2), (3, 1), (7, 1), (23, 1)],
  Cert.comp 3, Cert.comp 13, Cert.comp 7, Cert.comp 3, Cert.comp 29, Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 2), (487, 1)], Cert.prim 3 [(2, 1), (3, 1), (5, 2), (13, 1)]
]

theorem certs_12_len : certs_12.length = 75 := by rfl

theorem certs_12_ok : checkAllFrom 1803 certs_12 = true := by rfl

def certs_13 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 19, Cert.comp 3, Cert.comp 37, Cert.comp 13,
  Cert.comp 3, Cert.comp 7, Cert.comp 11, Cert.comp 3, Cert.prim 2 [(2, 2), (17, 1), (29, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 1), (23, 1), (43, 1)], Cert.comp 7, Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 1), (331, 1)],
  Cert.comp 3, Cert.comp 11, Cert.prim 5 [(2, 3), (3, 1), (83, 1)], Cert.comp 3, Cert.prim 2 [(2, 2), (499, 1)], Cert.prim 3 [(2, 1), (3, 3), (37, 1)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (7, 1), (11, 1), (13, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 7, Cert.prim 3 [(2, 1), (3, 1), (5, 1), (67, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 5), (3, 2), (7, 1)], Cert.comp 3, Cert.comp 43, Cert.comp 7,
  Cert.comp 3, Cert.prim 2 [(2, 1), (1013, 1)], Cert.prim 2 [(2, 2), (3, 1), (13, 2)], Cert.comp 3, Cert.comp 19, Cert.comp 5,
  Cert.comp 3, Cert.prim 7 [(2, 1), (1019, 1)], Cert.comp 13, Cert.comp 3, Cert.comp 5, Cert.comp 23,
  Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 3), (19, 1)], Cert.comp 3, Cert.comp 11, Cert.comp 29,
  Cert.comp 3, Cert.prim 5 [(2, 1), (1031, 1)], Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 2), (11, 1), (47, 1)], Cert.comp 19,
  Cert.comp 3, Cert.comp 5, Cert.comp 31, Cert.comp 3, Cert.prim 3 [(2, 5), (5, 1), (13, 1)], Cert.prim 2 [(2, 1), (3, 1), (347, 1)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (7, 1), (149, 1)], Cert.prim 7 [(2, 3), (3, 2), (29, 1)], Cert.comp 3, Cert.comp 7, Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 1), (1049, 1)], Cert.comp 11
]

theorem certs_13_len : certs_13.length = 75 := by rfl

theorem certs_13_ok : checkAllFrom 1953 certs_13 = true := by rfl

def certs_14 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 7, Cert.comp 3, Cert.prim 7 [(2, 1), (5, 1), (211, 1)], Cert.prim 5 [(2, 6), (3, 1), (11, 1)],
  Cert.comp 3, Cert.comp 29, Cert.comp 13, Cert.comp 3, Cert.comp 11, Cert.comp 5,
  Cert.comp 3, Cert.prim 3 [(2, 4), (7, 1), (19, 1)], Cert.prim 2 [(2, 1), (3, 1), (5, 1), (71, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 23 [(2, 3), (3, 1), (89, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 2), (5, 1), (107, 1)], Cert.prim 3 [(2, 1), (3, 2), (7, 1), (17, 1)], Cert.comp 3, Cert.comp 19, Cert.comp 7,
  Cert.comp 3, Cert.prim 3 [(2, 3), (269, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 17, Cert.prim 23 [(2, 4), (3, 3), (5, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 11, Cert.comp 3, Cert.comp 13, Cert.comp 41,
  Cert.comp 3, Cert.comp 7, Cert.prim 7 [(2, 1), (3, 2), (11, 2)], Cert.comp 3, Cert.comp 37, Cert.comp 5,
  Cert.comp 3, Cert.comp 11, Cert.comp 7, Cert.comp 3, Cert.comp 5, Cert.comp 13,
  Cert.comp 3, Cert.comp 31, Cert.prim 5 [(2, 1), (3, 1), (367, 1)], Cert.comp 3, Cert.prim 5 [(2, 1), (1103, 1)], Cert.comp 47,
  Cert.comp 3, Cert.prim 2 [(2, 2), (7, 1), (79, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 1), (5, 1), (37, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 17, Cert.comp 3, Cert.comp 23, Cert.comp 7,
  Cert.comp 3, Cert.prim 2 [(2, 2), (13, 1), (43, 1)], Cert.prim 3 [(2, 1), (3, 1), (373, 1)], Cert.comp 3, Cert.prim 2 [(2, 1), (19, 1), (59, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 13, Cert.prim 7 [(2, 1), (3, 2), (5, 3)]
]

theorem certs_14_len : certs_14.length = 75 := by rfl

theorem certs_14_ok : checkAllFrom 2103 certs_14 = true := by rfl

def certs_15 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 37, Cert.comp 3, Cert.comp 7, Cert.comp 31,
  Cert.comp 3, Cert.prim 2 [(2, 1), (11, 1), (103, 1)], Cert.prim 2 [(2, 2), (3, 4), (7, 1)], Cert.comp 3, Cert.prim 3 [(2, 5), (71, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 43, Cert.prim 7 [(2, 3), (3, 1), (5, 1), (19, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 19 [(2, 1), (3, 2), (127, 1)],
  Cert.comp 3, Cert.comp 29, Cert.prim 2 [(2, 2), (3, 1), (191, 1)], Cert.comp 3, Cert.prim 5 [(2, 3), (7, 1), (41, 1)], Cert.comp 11,
  Cert.comp 3, Cert.comp 7, Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 2), (577, 1)], Cert.prim 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 7, Cert.comp 3, Cert.comp 11, Cert.comp 23,
  Cert.comp 3, Cert.comp 13, Cert.comp 17, Cert.comp 3, Cert.prim 2 [(2, 2), (11, 1), (53, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 1), (7, 1), (167, 1)], Cert.prim 7 [(2, 2), (3, 2), (5, 1), (13, 1)], Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 1), (17, 1), (23, 1)],
  Cert.comp 3, Cert.prim 13 [(2, 1), (5, 2), (47, 1)], Cert.comp 13, Cert.comp 3, Cert.prim 2 [(2, 2), (19, 1), (31, 1)], Cert.comp 7,
  Cert.comp 3, Cert.comp 17, Cert.comp 5, Cert.comp 3, Cert.comp 23, Cert.prim 2 [(2, 1), (3, 1), (5, 1), (79, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 3), (3, 3), (11, 1)], Cert.comp 3, Cert.prim 3 [(2, 2), (5, 1), (7, 1), (17, 1)], Cert.prim 5 [(2, 1), (3, 1), (397, 1)],
  Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 2), (3, 1), (199, 1)], Cert.comp 3, Cert.prim 3 [(2, 3), (13, 1), (23, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 11 [(2, 1), (11, 1), (109, 1)], Cert.comp 7
]

theorem certs_15_len : certs_15.length = 75 := by rfl

theorem certs_15_ok : checkAllFrom 2253 certs_15 = true := by rfl

def certs_16 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.comp 29, Cert.comp 3, Cert.prim 17 [(2, 1), (5, 1), (241, 1)], Cert.comp 19,
  Cert.comp 3, Cert.prim 3 [(2, 4), (151, 1)], Cert.comp 41, Cert.comp 3, Cert.prim 5 [(2, 1), (7, 1), (173, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 7, Cert.comp 11, Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 2), (3, 1), (7, 1), (29, 1)],
  Cert.comp 3, Cert.prim 11 [(2, 3), (5, 1), (61, 1)], Cert.comp 7, Cert.comp 3, Cert.prim 5 [(2, 1), (1223, 1)], Cert.comp 31,
  Cert.comp 3, Cert.comp 11, Cert.comp 5, Cert.comp 3, Cert.prim 2 [(2, 1), (1229, 1)], Cert.comp 23,
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 2), (137, 1)], Cert.comp 3, Cert.comp 7, Cert.prim 5 [(2, 3), (3, 1), (103, 1)],
  Cert.comp 3, Cert.prim 2 [(2, 2), (619, 1)], Cert.comp 37, Cert.comp 3, Cert.comp 13, Cert.comp 5,
  Cert.comp 3, Cert.comp 19, Cert.comp 47, Cert.comp 3, Cert.comp 5, Cert.comp 11,
  Cert.comp 3, Cert.comp 41, Cert.prim 3 [(2, 1), (3, 2), (139, 1)], Cert.comp 3, Cert.comp 23, Cert.comp 13,
  Cert.comp 3, Cert.comp 7, Cert.comp 5, Cert.comp 3, Cert.comp 11, Cert.prim 17 [(2, 3), (3, 2), (5, 1), (7, 1)],
  Cert.comp 3, Cert.comp 5, Cert.comp 7, Cert.comp 3, Cert.prim 2 [(2, 1), (5, 1), (11, 1), (23, 1)], Cert.comp 17,
  Cert.comp 3, Cert.comp 43, Cert.prim 2 [(2, 1), (3, 3), (47, 1)], Cert.comp 3, Cert.prim 5 [(2, 1), (31, 1), (41, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 2), (7, 2), (13, 1)], Cert.prim 19 [(2, 1), (3, 1), (5, 2), (17, 1)]
]

theorem certs_16_len : certs_16.length = 75 := by rfl

theorem certs_16_ok : checkAllFrom 2403 certs_16 = true := by rfl

def certs_17 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 2), (3, 2), (71, 1)], Cert.comp 3, Cert.comp 13, Cert.comp 11,
  Cert.comp 3, Cert.comp 17, Cert.comp 7, Cert.comp 3, Cert.comp 31, Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 1), (1289, 1)], Cert.comp 29, Cert.comp 3, Cert.comp 5, Cert.comp 13,
  Cert.comp 3, Cert.prim 7 [(2, 1), (5, 1), (7, 1), (37, 1)], Cert.prim 7 [(2, 5), (3, 4)], Cert.comp 3, Cert.comp 7, Cert.comp 23,
  Cert.comp 3, Cert.comp 19, Cert.comp 5, Cert.comp 3, Cert.prim 3 [(2, 4), (163, 1)], Cert.comp 7,
  Cert.comp 3, Cert.comp 5, Cert.prim 5 [(2, 3), (3, 1), (109, 1)], Cert.comp 3, Cert.prim 2 [(2, 2), (5, 1), (131, 1)], Cert.comp 43,
  Cert.comp 3, Cert.comp 37, Cert.comp 11, Cert.comp 3, Cert.prim 3 [(2, 3), (7, 1), (47, 1)], Cert.comp 5,
  Cert.comp 3, Cert.comp 7, Cert.comp 19, Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 3), (7, 2)],
  Cert.comp 3, Cert.comp 11, Cert.comp 7, Cert.comp 3, Cert.prim 3 [(2, 5), (83, 1)], Cert.prim 2 [(2, 1), (3, 1), (443, 1)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (11, 3)], Cert.comp 5, Cert.comp 3, Cert.comp 17, Cert.prim 7 [(2, 1), (3, 1), (5, 1), (89, 1)],
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 2), (3, 1), (223, 1)], Cert.comp 3, Cert.comp 7, Cert.prim 2 [(2, 1), (3, 2), (149, 1)],
  Cert.comp 3, Cert.prim 5 [(2, 1), (17, 1), (79, 1)], Cert.prim 19 [(2, 7), (3, 1), (7, 1)], Cert.comp 3, Cert.prim 2 [(2, 2), (673, 1)], Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 1), (19, 1), (71, 1)], Cert.comp 37
]

theorem certs_17_len : certs_17.length = 75 := by rfl

theorem certs_17_ok : checkAllFrom 2553 certs_17 = true := by rfl

def certs_18 : List Cert := [
  Cert.comp 3, Cert.comp 5, Cert.prim 2 [(2, 1), (3, 1), (11, 1), (41, 1)], Cert.comp 3, Cert.prim 7 [(2, 1), (5, 1), (271, 1)], Cert.prim 5 [(2, 3), (3, 1), (113, 1)],
  Cert.comp 3, Cert.comp 11, Cert.prim 3 [(2, 1), (3, 2), (151, 1)], Cert.comp 3, Cert.comp 7, Cert.comp 5,
  Cert.comp 3, Cert.prim 3 [(2, 3), (11, 1), (31, 1)], Cert.prim 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)], Cert.comp 3, Cert.comp 5, Cert.comp 7,
  Cert.comp 3, Cert.prim 2 [(2, 2), (5, 1), (137, 1)], Cert.comp 13, Cert.comp 3, Cert.comp 41, Cert.prim 13 [(2, 2), (3, 1), (229, 1)],
  Cert.comp 3, Cert.prim 3 [(2, 6), (43, 1)], Cert.comp 5, Cert.comp 3, Cert.comp 31, Cert.comp 11,
  Cert.comp 3, Cert.comp 5, Cert.prim 3 [(2, 1), (3, 1), (461, 1)], Cert.comp 3, Cert.comp 17, Cert.comp 47,
  Cert.comp 3, Cert.prim 3 [(2, 3), (347, 1)], Cert.comp 7, Cert.comp 3, Cert.comp 11, Cert.comp 5,
  Cert.comp 3, Cert.prim 2 [(2, 2), (17, 1), (41, 1)], Cert.prim 53 [(2, 1), (3, 2), (5, 1), (31, 1)]
]

theorem certs_18_len : certs_18.length = 45 := by rfl

theorem certs_18_ok : checkAllFrom 2703 certs_18 = true := by rfl

/-- Unconditional kernel-checked proof of Erdős Problem #985 for all odd primes $p \le 2791$.
Uses pure kernel `decide` (zero `native_decide`, zero `sorry`). -/
theorem erdos_985_le_2791 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hle : p ≤ 2791) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  have hodd : p % 2 = 1 := by
    have h2 : ¬ 2 ∣ p := fun h => hp2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)).symm
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  if h0 : p ≤ 151 then
    have hk : (p - 3) / 2 < certs_0.length := by rw [certs_0_len]; omega
    have heq : 3 + 2 * ((p - 3) / 2) = p := by omega
    have hres := checkAllFrom_sound 3 certs_0 (by intro k hk'; rw [certs_0_len] at hk'; omega) certs_0_ok ((p - 3) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h1 : p ≤ 301 then
    have hk : (p - 153) / 2 < certs_1.length := by rw [certs_1_len]; omega
    have heq : 153 + 2 * ((p - 153) / 2) = p := by omega
    have hres := checkAllFrom_sound 153 certs_1 (by intro k hk'; rw [certs_1_len] at hk'; omega) certs_1_ok ((p - 153) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h2 : p ≤ 451 then
    have hk : (p - 303) / 2 < certs_2.length := by rw [certs_2_len]; omega
    have heq : 303 + 2 * ((p - 303) / 2) = p := by omega
    have hres := checkAllFrom_sound 303 certs_2 (by intro k hk'; rw [certs_2_len] at hk'; omega) certs_2_ok ((p - 303) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h3 : p ≤ 601 then
    have hk : (p - 453) / 2 < certs_3.length := by rw [certs_3_len]; omega
    have heq : 453 + 2 * ((p - 453) / 2) = p := by omega
    have hres := checkAllFrom_sound 453 certs_3 (by intro k hk'; rw [certs_3_len] at hk'; omega) certs_3_ok ((p - 453) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h4 : p ≤ 751 then
    have hk : (p - 603) / 2 < certs_4.length := by rw [certs_4_len]; omega
    have heq : 603 + 2 * ((p - 603) / 2) = p := by omega
    have hres := checkAllFrom_sound 603 certs_4 (by intro k hk'; rw [certs_4_len] at hk'; omega) certs_4_ok ((p - 603) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h5 : p ≤ 901 then
    have hk : (p - 753) / 2 < certs_5.length := by rw [certs_5_len]; omega
    have heq : 753 + 2 * ((p - 753) / 2) = p := by omega
    have hres := checkAllFrom_sound 753 certs_5 (by intro k hk'; rw [certs_5_len] at hk'; omega) certs_5_ok ((p - 753) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h6 : p ≤ 1051 then
    have hk : (p - 903) / 2 < certs_6.length := by rw [certs_6_len]; omega
    have heq : 903 + 2 * ((p - 903) / 2) = p := by omega
    have hres := checkAllFrom_sound 903 certs_6 (by intro k hk'; rw [certs_6_len] at hk'; omega) certs_6_ok ((p - 903) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h7 : p ≤ 1201 then
    have hk : (p - 1053) / 2 < certs_7.length := by rw [certs_7_len]; omega
    have heq : 1053 + 2 * ((p - 1053) / 2) = p := by omega
    have hres := checkAllFrom_sound 1053 certs_7 (by intro k hk'; rw [certs_7_len] at hk'; omega) certs_7_ok ((p - 1053) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h8 : p ≤ 1351 then
    have hk : (p - 1203) / 2 < certs_8.length := by rw [certs_8_len]; omega
    have heq : 1203 + 2 * ((p - 1203) / 2) = p := by omega
    have hres := checkAllFrom_sound 1203 certs_8 (by intro k hk'; rw [certs_8_len] at hk'; omega) certs_8_ok ((p - 1203) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h9 : p ≤ 1501 then
    have hk : (p - 1353) / 2 < certs_9.length := by rw [certs_9_len]; omega
    have heq : 1353 + 2 * ((p - 1353) / 2) = p := by omega
    have hres := checkAllFrom_sound 1353 certs_9 (by intro k hk'; rw [certs_9_len] at hk'; omega) certs_9_ok ((p - 1353) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h10 : p ≤ 1651 then
    have hk : (p - 1503) / 2 < certs_10.length := by rw [certs_10_len]; omega
    have heq : 1503 + 2 * ((p - 1503) / 2) = p := by omega
    have hres := checkAllFrom_sound 1503 certs_10 (by intro k hk'; rw [certs_10_len] at hk'; omega) certs_10_ok ((p - 1503) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h11 : p ≤ 1801 then
    have hk : (p - 1653) / 2 < certs_11.length := by rw [certs_11_len]; omega
    have heq : 1653 + 2 * ((p - 1653) / 2) = p := by omega
    have hres := checkAllFrom_sound 1653 certs_11 (by intro k hk'; rw [certs_11_len] at hk'; omega) certs_11_ok ((p - 1653) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h12 : p ≤ 1951 then
    have hk : (p - 1803) / 2 < certs_12.length := by rw [certs_12_len]; omega
    have heq : 1803 + 2 * ((p - 1803) / 2) = p := by omega
    have hres := checkAllFrom_sound 1803 certs_12 (by intro k hk'; rw [certs_12_len] at hk'; omega) certs_12_ok ((p - 1803) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h13 : p ≤ 2101 then
    have hk : (p - 1953) / 2 < certs_13.length := by rw [certs_13_len]; omega
    have heq : 1953 + 2 * ((p - 1953) / 2) = p := by omega
    have hres := checkAllFrom_sound 1953 certs_13 (by intro k hk'; rw [certs_13_len] at hk'; omega) certs_13_ok ((p - 1953) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h14 : p ≤ 2251 then
    have hk : (p - 2103) / 2 < certs_14.length := by rw [certs_14_len]; omega
    have heq : 2103 + 2 * ((p - 2103) / 2) = p := by omega
    have hres := checkAllFrom_sound 2103 certs_14 (by intro k hk'; rw [certs_14_len] at hk'; omega) certs_14_ok ((p - 2103) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h15 : p ≤ 2401 then
    have hk : (p - 2253) / 2 < certs_15.length := by rw [certs_15_len]; omega
    have heq : 2253 + 2 * ((p - 2253) / 2) = p := by omega
    have hres := checkAllFrom_sound 2253 certs_15 (by intro k hk'; rw [certs_15_len] at hk'; omega) certs_15_ok ((p - 2253) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h16 : p ≤ 2551 then
    have hk : (p - 2403) / 2 < certs_16.length := by rw [certs_16_len]; omega
    have heq : 2403 + 2 * ((p - 2403) / 2) = p := by omega
    have hres := checkAllFrom_sound 2403 certs_16 (by intro k hk'; rw [certs_16_len] at hk'; omega) certs_16_ok ((p - 2403) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h17 : p ≤ 2701 then
    have hk : (p - 2553) / 2 < certs_17.length := by rw [certs_17_len]; omega
    have heq : 2553 + 2 * ((p - 2553) / 2) = p := by omega
    have hres := checkAllFrom_sound 2553 certs_17 (by intro k hk'; rw [certs_17_len] at hk'; omega) certs_17_ok ((p - 2553) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h18 : p ≤ 2791 then
    have hk : (p - 2703) / 2 < certs_18.length := by rw [certs_18_len]; omega
    have heq : 2703 + 2 * ((p - 2703) / 2) = p := by omega
    have hres := checkAllFrom_sound 2703 certs_18 (by intro k hk'; rw [certs_18_len] at hk'; omega) certs_18_ok ((p - 2703) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
    omega

/-- Verbatim `google-deepmind/formal-conjectures` reduction: if every prime $p > 2791$ has a
prime primitive root $q < \sqrt{p} - 2$ (McGown–Treviño–Trudgian 2016, Theorem 1), then
Erdős Problem #985 holds for every odd prime $p$. -/
theorem erdos_985_of_sqrt_bound
    (h_large : ∀ p : ℕ, p.Prime → 2791 < p →
      ∃ q : ℕ, q.Prime ∧ (q : ℝ) < Real.sqrt p - 2 ∧ orderOf (q : ZMod p) = p - 1) :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  intro p hp hp2
  by_cases hle : p ≤ 2791
  · exact erdos_985_le_2791 p hp hp2 hle
  · have hgt : 2791 < p := by omega
    obtain ⟨q, hq_prime, hq_lt, hq_ord⟩ := h_large p hp hgt
    refine ⟨q, hq_prime, ?_, hq_ord⟩
    have hsqrt_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨Nat.cast_nonneg p, by nlinarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp.one_le]⟩
    have hq_real : (q : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast hq_real

end Erdos985

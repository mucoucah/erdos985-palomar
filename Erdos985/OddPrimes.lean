module

public import Mathlib
public import Erdos985.CutoffBase

@[expose] public section

namespace Erdos985

def op_0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419]
def op_1 : List ℕ := [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947]
def op_2 : List ℕ := [953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523]
def op_3 : List ℕ := [1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131]
def op_4 : List ℕ := [2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]

def oddPrimes2565 : List ℕ := op_0 ++ op_1 ++ op_2 ++ op_3 ++ op_4

def isSortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => (a < b) && isSortedLt (b :: tl)

theorem isSortedLt_sound : ∀ l : List ℕ, isSortedLt l = true → l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => intro _; exact List.pairwise_singleton _ _
    | cons b tl' =>
      intro h
      simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp hpw).1 x hmem)

set_option maxRecDepth 4000 in
theorem oddPrimes2565_sorted : isSortedLt oddPrimes2565 = true := by rfl

theorem oddPrimes2565_pw : oddPrimes2565.Pairwise (· < ·) :=
  isSortedLt_sound oddPrimes2565 oddPrimes2565_sorted

set_option maxRecDepth 4000 in
theorem oddPrimes2565_ge2_bool : oddPrimes2565.all (fun r => 2 ≤ r) = true := by rfl

theorem oddPrimes2565_ge2 : ∀ r ∈ oddPrimes2565, 2 ≤ r := by
  intro r hr
  have := List.all_eq_true.mp oddPrimes2565_ge2_bool r hr
  exact of_decide_eq_true this

def checkOddCover (n : ℕ) (cs : List ℕ) (ps : List ℕ) : Bool :=
  match cs with
  | [] => true
  | d :: tl =>
    (if d == 0 then ps.contains n else (1 < d) && (d < n) && (n % d == 0)) &&
    checkOddCover (n + 2) tl ps

theorem checkOddCover_sound (n : ℕ) (cs ps : List ℕ)
    (h : checkOddCover n cs ps = true) :
    ∀ k < cs.length, (n + 2 * k).Prime → n + 2 * k ∈ ps := by
  induction cs generalizing n with
  | nil => intro k hk; simp at hk
  | cons d tl ih =>
    simp only [checkOddCover, Bool.and_eq_true] at h
    intro k hk hp
    cases k with
    | zero =>
      simp only [mul_zero, add_zero] at hp ⊢
      by_cases hd0 : d = 0
      · simp only [hd0, beq_self_eq_true, ↓reduceIte] at h
        exact List.contains_iff_mem.mp h.1
      · simp only [beq_iff_eq, hd0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h.1.2
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    | succ k =>
      have hk' : k < tl.length := by simp at hk; omega
      have heq : n + 2 + 2 * k = n + 2 * (k + 1) := by omega
      rw [← heq] at hp ⊢
      exact ih (n + 2) h.2 k hk' hp

def cov_0 : List ℕ := [0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 7, 11, 3, 5, 0, 3, 0, 7, 3, 0, 0, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 7]
def cov_1 : List ℕ := [0, 3, 0, 13, 3, 0, 5, 3, 0, 0, 3, 5, 11, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 13, 0, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 0, 11, 3, 0, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 7, 17, 3, 0, 5, 3, 13, 7, 3, 5, 0, 3, 0, 0, 3, 0, 11, 3]
def cov_2 : List ℕ := [17, 5, 3, 7, 0, 3, 5, 0, 3, 11, 7, 3, 0, 0, 3, 0, 5, 3, 0, 19, 3, 5, 0, 3, 7, 0, 3, 13, 0, 3, 0, 5, 3, 0, 17, 3, 5, 0, 3, 0, 13, 3, 11, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 19, 0, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 11, 5, 3, 0, 13]
def cov_3 : List ℕ := [3, 5, 0, 3, 0, 17, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 11, 3, 0, 0, 3, 17, 23, 3, 13, 5, 3, 7, 0, 3, 5, 0, 3, 19, 7, 3, 0, 13, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 11, 3, 0, 19, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 13, 0, 3, 0, 0, 3, 7, 5, 3, 17, 0, 3, 5, 7, 3, 0]
def cov_4 : List ℕ := [0, 3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 23, 3, 11, 0, 3, 0, 7, 3, 0, 5, 3, 13, 0, 3, 5, 17, 3, 0, 19, 3, 7, 0, 3, 23, 5, 3, 0, 7, 3, 5, 0, 3, 17, 0, 3, 11, 0, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 0, 7, 3, 13, 0, 3, 0, 5, 3, 19, 11, 3, 5, 0, 3, 7, 13, 3, 0, 17, 3]
def cov_5 : List ℕ := [11, 5, 3, 0, 0, 3, 5, 19, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 0, 29, 3, 5, 7, 3, 23, 0, 3, 0, 0, 3, 0, 5, 3, 11, 13, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 19, 5, 3, 29, 17, 3, 5, 0, 3, 0, 11, 3, 7, 0, 3, 13, 5, 3, 0, 7, 3, 5, 0, 3, 0, 23, 3, 0, 13, 3, 0, 5, 3, 7, 31]
def cov_6 : List ℕ := [3, 5, 0, 3, 0, 7, 3, 0, 11, 3, 0, 5, 3, 23, 0, 3, 5, 0, 3, 7, 17, 3, 19, 0, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 0, 0, 3, 17, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 11, 0, 3, 29, 5, 3, 13, 23, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 0, 5, 3, 0, 11, 3, 5, 0, 3, 19]
def cov_7 : List ℕ := [0, 3, 7, 0, 3, 11, 5, 3, 17, 7, 3, 5, 31, 3, 0, 0, 3, 13, 19, 3, 0, 5, 3, 7, 0, 3, 5, 11, 3, 0, 7, 3, 0, 29, 3, 0, 5, 3, 11, 0, 3, 5, 17, 3, 7, 0, 3, 0, 23, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 17, 11, 3, 29, 0, 3, 7, 5, 3, 0, 13, 3, 5, 7, 3, 31, 19, 3, 0, 0, 3]
def cov_8 : List ℕ := [0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 13, 5, 3, 0, 0, 3, 5, 0, 3, 11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3, 0, 29, 3, 0, 37, 3, 0, 5, 3, 7, 0, 3, 5, 19, 3, 13, 7, 3, 11, 0, 3, 23, 5, 3, 0, 17, 3, 5, 13, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 0, 11]
def cov_9 : List ℕ := [3, 5, 0, 3, 0, 0, 3, 31, 0, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 0, 19, 3, 5, 11, 3, 0, 17, 3, 37, 7, 3, 0, 5, 3, 11, 0, 3, 5, 29, 3, 23, 0, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 0, 11, 3, 19, 0, 3, 0, 5, 3, 7, 37, 3, 5, 0, 3, 0]
def cov_10 : List ℕ := [7, 3, 0, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 23, 3, 0, 11, 3, 31, 5, 3, 17, 13, 3, 5, 0, 3, 11, 0, 3, 0, 0, 3, 7, 5, 3, 23, 41, 3, 5, 7, 3, 19, 0, 3, 0, 0, 3, 13, 5, 3, 0, 29, 3, 5, 17, 3, 0, 0, 3, 11, 7, 3, 0, 5, 3, 37, 0, 3, 5, 0, 3, 17, 0, 3, 7, 0, 3]
def cov_11 : List ℕ := [41, 5, 3, 29, 7, 3, 5, 0, 3, 13, 0, 3, 0, 0, 3, 11, 5, 3, 7, 0, 3, 5, 13, 3, 0, 7, 3, 23, 17, 3, 0, 5, 3, 31, 0, 3, 5, 11, 3, 7, 19, 3, 0, 43, 3, 17, 5, 3, 11, 0, 3, 5, 0, 3, 0, 0, 3, 0, 0, 3, 7, 5, 3, 0, 31, 3, 5, 7, 3, 0, 11, 3, 0, 23, 3, 0, 5, 3, 19, 17]
def cov_12 : List ℕ := [3, 5, 41, 3, 0, 0, 3, 13, 7, 3, 29, 5, 3, 0, 0, 3, 5, 19, 3, 37, 13, 3, 7, 11, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 11, 0, 3, 0, 0, 3, 0, 5, 3, 7, 0, 3, 5, 0, 3, 43, 7, 3, 0, 0, 3, 19, 5, 3, 0, 13, 3, 5, 23, 3, 7, 0, 3, 11, 29, 3, 0, 5, 3, 0, 19, 3, 5, 31, 3, 0]
def cov_13 : List ℕ := [0, 3, 0, 0, 3, 7, 5, 3, 0, 11, 3, 5, 7, 3, 0, 0, 3, 29, 13, 3, 11, 5, 3, 0, 0, 3, 5, 0, 3, 0, 0, 3, 19, 7, 3, 0, 5, 3, 17, 0, 3, 5, 11, 3, 13, 41, 3, 7, 0, 3, 37, 5, 3, 11, 7, 3, 5, 13, 3, 31, 0, 3, 0, 47, 3, 0, 5, 3, 7, 0, 3, 5, 17, 3, 23, 7, 3, 0, 0, 3]
def cov_14 : List ℕ := [0, 5, 3, 13, 0, 3, 5, 37, 3, 7, 31, 3, 0, 0, 3, 0, 5, 3, 43, 0, 3, 5, 0, 3, 29, 0, 3, 0, 11, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 11, 23, 3, 13, 17, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 13, 3, 0, 7, 3, 17, 5, 3, 23, 0, 3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 0, 5, 3, 0, 7]
def cov_15 : List ℕ := [3, 5, 29, 3, 0, 19, 3, 0, 41, 3, 0, 5, 3, 7, 11, 3, 5, 0, 3, 0, 7, 3, 0, 31, 3, 11, 5, 3, 0, 23, 3, 5, 0, 3, 7, 0, 3, 0, 37, 3, 13, 5, 3, 19, 47, 3, 5, 11, 3, 41, 0, 3, 23, 13, 3, 7, 5, 3, 11, 0, 3, 5, 7, 3, 0, 17, 3, 43, 0, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 13]
def cov_16 : List ℕ := [11, 3]

theorem cov_0_len : cov_0.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_0_ok : checkOddCover 3 cov_0 oddPrimes2565 = true := by rfl
theorem cov_1_len : cov_1.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_1_ok : checkOddCover 163 cov_1 oddPrimes2565 = true := by rfl
theorem cov_2_len : cov_2.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_2_ok : checkOddCover 323 cov_2 oddPrimes2565 = true := by rfl
theorem cov_3_len : cov_3.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_3_ok : checkOddCover 483 cov_3 oddPrimes2565 = true := by rfl
theorem cov_4_len : cov_4.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_4_ok : checkOddCover 643 cov_4 oddPrimes2565 = true := by rfl
theorem cov_5_len : cov_5.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_5_ok : checkOddCover 803 cov_5 oddPrimes2565 = true := by rfl
theorem cov_6_len : cov_6.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_6_ok : checkOddCover 963 cov_6 oddPrimes2565 = true := by rfl
theorem cov_7_len : cov_7.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_7_ok : checkOddCover 1123 cov_7 oddPrimes2565 = true := by rfl
theorem cov_8_len : cov_8.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_8_ok : checkOddCover 1283 cov_8 oddPrimes2565 = true := by rfl
theorem cov_9_len : cov_9.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_9_ok : checkOddCover 1443 cov_9 oddPrimes2565 = true := by rfl
theorem cov_10_len : cov_10.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_10_ok : checkOddCover 1603 cov_10 oddPrimes2565 = true := by rfl
theorem cov_11_len : cov_11.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_11_ok : checkOddCover 1763 cov_11 oddPrimes2565 = true := by rfl
theorem cov_12_len : cov_12.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_12_ok : checkOddCover 1923 cov_12 oddPrimes2565 = true := by rfl
theorem cov_13_len : cov_13.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_13_ok : checkOddCover 2083 cov_13 oddPrimes2565 = true := by rfl
theorem cov_14_len : cov_14.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_14_ok : checkOddCover 2243 cov_14 oddPrimes2565 = true := by rfl
theorem cov_15_len : cov_15.length = 80 := by rfl
set_option maxRecDepth 4000 in
theorem cov_15_ok : checkOddCover 2403 cov_15 oddPrimes2565 = true := by rfl
theorem cov_16_len : cov_16.length = 2 := by rfl
set_option maxRecDepth 4000 in
theorem cov_16_ok : checkOddCover 2563 cov_16 oddPrimes2565 = true := by rfl

theorem oddPrimes2565_complete {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hle : r ≤ 2565) :
    r ∈ oddPrimes2565 := by
  have hodd : r % 2 = 1 := by
    have h2 : ¬ 2 ∣ r := fun h => hr2 ((hr.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)).symm
    omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  if h0 : r ≤ 161 then
    have hk : (r - 3) / 2 < cov_0.length := by rw [cov_0_len]; omega
    have heq : 3 + 2 * ((r - 3) / 2) = r := by omega
    have hres := checkOddCover_sound 3 cov_0 oddPrimes2565 cov_0_ok ((r - 3) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h1 : r ≤ 321 then
    have hk : (r - 163) / 2 < cov_1.length := by rw [cov_1_len]; omega
    have heq : 163 + 2 * ((r - 163) / 2) = r := by omega
    have hres := checkOddCover_sound 163 cov_1 oddPrimes2565 cov_1_ok ((r - 163) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h2 : r ≤ 481 then
    have hk : (r - 323) / 2 < cov_2.length := by rw [cov_2_len]; omega
    have heq : 323 + 2 * ((r - 323) / 2) = r := by omega
    have hres := checkOddCover_sound 323 cov_2 oddPrimes2565 cov_2_ok ((r - 323) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h3 : r ≤ 641 then
    have hk : (r - 483) / 2 < cov_3.length := by rw [cov_3_len]; omega
    have heq : 483 + 2 * ((r - 483) / 2) = r := by omega
    have hres := checkOddCover_sound 483 cov_3 oddPrimes2565 cov_3_ok ((r - 483) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h4 : r ≤ 801 then
    have hk : (r - 643) / 2 < cov_4.length := by rw [cov_4_len]; omega
    have heq : 643 + 2 * ((r - 643) / 2) = r := by omega
    have hres := checkOddCover_sound 643 cov_4 oddPrimes2565 cov_4_ok ((r - 643) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h5 : r ≤ 961 then
    have hk : (r - 803) / 2 < cov_5.length := by rw [cov_5_len]; omega
    have heq : 803 + 2 * ((r - 803) / 2) = r := by omega
    have hres := checkOddCover_sound 803 cov_5 oddPrimes2565 cov_5_ok ((r - 803) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h6 : r ≤ 1121 then
    have hk : (r - 963) / 2 < cov_6.length := by rw [cov_6_len]; omega
    have heq : 963 + 2 * ((r - 963) / 2) = r := by omega
    have hres := checkOddCover_sound 963 cov_6 oddPrimes2565 cov_6_ok ((r - 963) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h7 : r ≤ 1281 then
    have hk : (r - 1123) / 2 < cov_7.length := by rw [cov_7_len]; omega
    have heq : 1123 + 2 * ((r - 1123) / 2) = r := by omega
    have hres := checkOddCover_sound 1123 cov_7 oddPrimes2565 cov_7_ok ((r - 1123) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h8 : r ≤ 1441 then
    have hk : (r - 1283) / 2 < cov_8.length := by rw [cov_8_len]; omega
    have heq : 1283 + 2 * ((r - 1283) / 2) = r := by omega
    have hres := checkOddCover_sound 1283 cov_8 oddPrimes2565 cov_8_ok ((r - 1283) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h9 : r ≤ 1601 then
    have hk : (r - 1443) / 2 < cov_9.length := by rw [cov_9_len]; omega
    have heq : 1443 + 2 * ((r - 1443) / 2) = r := by omega
    have hres := checkOddCover_sound 1443 cov_9 oddPrimes2565 cov_9_ok ((r - 1443) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h10 : r ≤ 1761 then
    have hk : (r - 1603) / 2 < cov_10.length := by rw [cov_10_len]; omega
    have heq : 1603 + 2 * ((r - 1603) / 2) = r := by omega
    have hres := checkOddCover_sound 1603 cov_10 oddPrimes2565 cov_10_ok ((r - 1603) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h11 : r ≤ 1921 then
    have hk : (r - 1763) / 2 < cov_11.length := by rw [cov_11_len]; omega
    have heq : 1763 + 2 * ((r - 1763) / 2) = r := by omega
    have hres := checkOddCover_sound 1763 cov_11 oddPrimes2565 cov_11_ok ((r - 1763) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h12 : r ≤ 2081 then
    have hk : (r - 1923) / 2 < cov_12.length := by rw [cov_12_len]; omega
    have heq : 1923 + 2 * ((r - 1923) / 2) = r := by omega
    have hres := checkOddCover_sound 1923 cov_12 oddPrimes2565 cov_12_ok ((r - 1923) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h13 : r ≤ 2241 then
    have hk : (r - 2083) / 2 < cov_13.length := by rw [cov_13_len]; omega
    have heq : 2083 + 2 * ((r - 2083) / 2) = r := by omega
    have hres := checkOddCover_sound 2083 cov_13 oddPrimes2565 cov_13_ok ((r - 2083) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h14 : r ≤ 2401 then
    have hk : (r - 2243) / 2 < cov_14.length := by rw [cov_14_len]; omega
    have heq : 2243 + 2 * ((r - 2243) / 2) = r := by omega
    have hres := checkOddCover_sound 2243 cov_14 oddPrimes2565 cov_14_ok ((r - 2243) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h15 : r ≤ 2561 then
    have hk : (r - 2403) / 2 < cov_15.length := by rw [cov_15_len]; omega
    have heq : 2403 + 2 * ((r - 2403) / 2) = r := by omega
    have hres := checkOddCover_sound 2403 cov_15 oddPrimes2565 cov_15_ok ((r - 2403) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
  if h16 : r ≤ 2565 then
    have hk : (r - 2563) / 2 < cov_16.length := by rw [cov_16_len]; omega
    have heq : 2563 + 2 * ((r - 2563) / 2) = r := by omega
    have hres := checkOddCover_sound 2563 cov_16 oddPrimes2565 cov_16_ok ((r - 2563) / 2) hk (by rwa [heq])
    rwa [heq] at hres
  else
    omega

theorem finset_sort_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have h2 : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  exact (h1.and h2).imp (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)

theorem finset_sort_prod (S : Finset ℕ) : (S.sort (· ≤ ·)).prod = ∏ q ∈ S, q := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id', ← S.sort_eq (· ≤ ·)]
  rfl

theorem prod_ge_primorial_odd (S : Finset ℕ) (hpr : ∀ q ∈ S, q.Prime ∧ q ≠ 2) :
    (S.card = 0 → 1 ≤ ∏ q ∈ S, q) ∧
    (S.card = 1 → 3 ≤ ∏ q ∈ S, q) ∧
    (S.card = 2 → 15 ≤ ∏ q ∈ S, q) ∧
    (S.card = 3 → 105 ≤ ∏ q ∈ S, q) ∧
    (S.card = 4 → 1155 ≤ ∏ q ∈ S, q) ∧
    (S.card = 5 → 15015 ≤ ∏ q ∈ S, q) := by
  have hge3 : ∀ q ∈ S, 3 ≤ q := fun q hq => by
    have := (hpr q hq).1.two_le
    have := (hpr q hq).2
    omega
  have hodd : ∀ q ∈ S, q % 2 = 1 := fun q hq => by
    have h2 : ¬ 2 ∣ q := fun h => (hpr q hq).2 (((hpr q hq).1.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)).symm
    omega
  refine ⟨fun h0 => by simp [Finset.card_eq_zero.mp h0], ?_, ?_, ?_, ?_, ?_⟩
  · intro h1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simpa using hge3 a (by simp)
  · intro h2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have ha := hge3 a (by simp); have hb := hge3 b (by simp)
    have hao := hodd a (by simp); have hbo := hodd b (by simp)
    rw [Finset.prod_pair hab]
    rcases lt_trichotomy a b with h1 | rfl | h1
    · have hb5 : 5 ≤ b := by omega
      exact le_trans (by norm_num : 15 ≤ 3 * 5) (Nat.mul_le_mul ha hb5)
    · exact absurd rfl hab
    · have ha5 : 5 ≤ a := by omega
      exact le_trans (by norm_num : 15 ≤ 5 * 3) (Nat.mul_le_mul ha5 hb)
  · intro h3
    let l := S.sort (· ≤ ·)
    have hlen : l.length = 3 := by simp [l, h3]
    have hlt : l.Pairwise (· < ·) := finset_sort_lt S
    have hprod : l.prod = ∏ q ∈ S, q := finset_sort_prod S
    match hl : l with
    | [a, b, c] =>
      have hmem : ∀ x ∈ [a, b, c], x ∈ S := fun x hx => (S.mem_sort (· ≤ ·)).mp (by change x ∈ l; rw [hl]; exact hx)
      have ha3 := hge3 a (hmem a (by simp))
      have hao := hodd a (hmem a (by simp)); have hbo := hodd b (hmem b (by simp))
      have hco := hodd c (hmem c (by simp))
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hlt
      have hab : a < b := hlt.1.1
      have hbc : b < c := hlt.2.1
      have hb5 : 5 ≤ b := by omega
      have hc7 : 7 ≤ c := by omega
      rw [← hprod]; simp only [List.prod_cons, List.prod_nil, mul_one]
      exact le_trans (by norm_num : 105 ≤ 3 * (5 * 7)) (Nat.mul_le_mul ha3 (Nat.mul_le_mul hb5 hc7))
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
  · intro h4
    let l := S.sort (· ≤ ·)
    have hlen : l.length = 4 := by simp [l, h4]
    have hlt : l.Pairwise (· < ·) := finset_sort_lt S
    have hprod : l.prod = ∏ q ∈ S, q := finset_sort_prod S
    match hl : l with
    | [a, b, c, d] =>
      have hmem : ∀ x ∈ [a, b, c, d], x ∈ S := fun x hx => (S.mem_sort (· ≤ ·)).mp (by change x ∈ l; rw [hl]; exact hx)
      have ha3 := hge3 a (hmem a (by simp))
      have hao := hodd a (hmem a (by simp)); have hbo := hodd b (hmem b (by simp))
      have hco := hodd c (hmem c (by simp)); have hdo := hodd d (hmem d (by simp))
      have hdp : d.Prime := (hpr d (hmem d (by simp))).1
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hlt
      have hab : a < b := hlt.1.1
      have hbc : b < c := hlt.2.1.1
      have hcd : c < d := hlt.2.2.1
      have hb5 : 5 ≤ b := by omega
      have hc7 : 7 ≤ c := by omega
      have hd11 : 11 ≤ d := by
        by_contra hlt11
        have : d = 9 := by omega
        subst this; exact absurd hdp (by decide)
      rw [← hprod]; simp only [List.prod_cons, List.prod_nil, mul_one]
      exact le_trans (by norm_num : 1155 ≤ 3 * (5 * (7 * 11)))
        (Nat.mul_le_mul ha3 (Nat.mul_le_mul hb5 (Nat.mul_le_mul hc7 hd11)))
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  · intro h5
    let l := S.sort (· ≤ ·)
    have hlen : l.length = 5 := by simp [l, h5]
    have hlt : l.Pairwise (· < ·) := finset_sort_lt S
    have hprod : l.prod = ∏ q ∈ S, q := finset_sort_prod S
    match hl : l with
    | [a, b, c, d, e] =>
      have hmem : ∀ x ∈ [a, b, c, d, e], x ∈ S := fun x hx => (S.mem_sort (· ≤ ·)).mp (by change x ∈ l; rw [hl]; exact hx)
      have ha3 := hge3 a (hmem a (by simp))
      have hao := hodd a (hmem a (by simp)); have hbo := hodd b (hmem b (by simp))
      have hco := hodd c (hmem c (by simp)); have hdo := hodd d (hmem d (by simp))
      have heo := hodd e (hmem e (by simp))
      have hdp : d.Prime := (hpr d (hmem d (by simp))).1
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hlt
      have hab : a < b := hlt.1.1
      have hbc : b < c := hlt.2.1.1
      have hcd : c < d := hlt.2.2.1.1
      have hde : d < e := hlt.2.2.2.1
      have hb5 : 5 ≤ b := by omega
      have hc7 : 7 ≤ c := by omega
      have hd11 : 11 ≤ d := by
        by_contra hlt11
        have : d = 9 := by omega
        subst this; exact absurd hdp (by decide)
      have he13 : 13 ≤ e := by omega
      rw [← hprod]; simp only [List.prod_cons, List.prod_nil, mul_one]
      exact le_trans (by norm_num : 15015 ≤ 3 * (5 * (7 * (11 * 13))))
        (Nat.mul_le_mul ha3 (Nat.mul_le_mul hb5 (Nat.mul_le_mul hc7 (Nat.mul_le_mul hd11 he13))))
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

theorem odd_prime_factor_le_2565 {m n r : ℕ}
    (heven : 2 ∣ m) (hm_pos : 0 < m)
    (hn2 : 2 ≤ n) (hn7 : n ≤ 7)
    (hcard : m.primeFactors.card = n)
    (hm_le : m ≤ cutoff n - 1)
    (hr : r ∈ m.primeFactors) (hr2 : r ≠ 2) :
    r ≤ 2565 := by
  have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hm_pos.ne'⟩
  let S := (m.primeFactors.erase 2).erase r
  have hr_in_er2 : r ∈ m.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hr2, hr⟩
  have hS_card : S.card = n - 2 := by
    simp [S, Finset.card_erase_of_mem hr_in_er2, Finset.card_erase_of_mem h2mem, hcard]
    omega
  have hS_pr : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq => by
    have h1 := Finset.mem_erase.mp hq
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨(Nat.mem_primeFactors.mp h2.2).1, h2.1⟩
  have hprod_dvd : (∏ q ∈ m.primeFactors, q) ∣ m := Nat.prod_primeFactors_dvd m
  have hsplit1 : 2 * ∏ q ∈ m.primeFactors.erase 2, q = ∏ q ∈ m.primeFactors, q :=
    Finset.mul_prod_erase m.primeFactors id h2mem
  have hsplit2 : r * ∏ q ∈ S, q = ∏ q ∈ m.primeFactors.erase 2, q :=
    Finset.mul_prod_erase (m.primeFactors.erase 2) id hr_in_er2
  have hle_m : 2 * r * ∏ q ∈ S, q ≤ m := by
    have hle' := Nat.le_of_dvd hm_pos hprod_dvd
    rw [← hsplit1, ← hsplit2] at hle'
    linarith
  have hP := prod_ge_primorial_odd S hS_pr
  interval_cases n
  · simp [cutoff] at hm_le; have := hP.1 hS_card; nlinarith
  · simp [cutoff] at hm_le; have := hP.2.1 hS_card; nlinarith
  · simp [cutoff] at hm_le; have := hP.2.2.1 hS_card; nlinarith
  · simp [cutoff] at hm_le; have := hP.2.2.2.1 hS_card; nlinarith
  · simp [cutoff] at hm_le; have := hP.2.2.2.2.1 hS_card; nlinarith
  · simp [cutoff] at hm_le; have := hP.2.2.2.2.2 hS_card; nlinarith

end Erdos985

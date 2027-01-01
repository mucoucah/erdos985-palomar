module

public import Erdos985.SieveReduction
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace Erdos985

open scoped BigOperators
open Finset

section CyclicChars

variable {p : ℕ} [Fact p.Prime]

noncomputable def rTorsionChars (p r : ℕ) : Finset (DirichletCharacter ℂ p) :=
  by classical exact Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ ^ r = 1)

noncomputable def rPrimChars (p r : ℕ) : Finset (DirichletCharacter ℂ p) :=
  by classical exact (rTorsionChars p r).erase 1

theorem rTorsionChars_spec {r : ℕ} (hr : r.Prime) (hdvd : r ∣ p - 1) :
    (rTorsionChars p r).card = r ∧
    ∀ u : (ZMod p)ˣ,
      (∑ χ ∈ rTorsionChars p r, χ (u : ZMod p)) =
        if (∃ y : ZMod p, y ^ r = (u : ZMod p)) then (r : ℂ) else 0 := by
  classical
  haveI : NeZero r := ⟨hr.ne_zero⟩
  have hp : p.Prime := Fact.out
  have hcardU : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [← hcardU, orderOf_eq_card_of_forall_mem_zpowers hg]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have hζ_prim : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr.ne_zero
  have hex_pow : ∀ x : (ZMod p)ˣ, ∃ m : ℕ, g ^ m = x := fun x => by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hpos : (0 : ℤ) < (orderOf g : ℤ) := by rw [hord_g]; have := hp.two_le; omega
    refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne'), zpow_mod_orderOf, hz]
  have hmk_hom : ∀ k : ℕ, ∃ f : (ZMod p)ˣ →* ℂˣ, ∀ m : ℕ, (f (g ^ m) : ℂ) = ζ ^ (k * m) := by
    intro k
    have hζk_pow : (ζ ^ k) ^ (orderOf g) = 1 := by
      rw [hord_g, ← pow_mul, mul_comm k (p - 1)]
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, mul_assoc, pow_mul, hζ_prim.pow_eq_one, one_pow]
    have hζk_ne : ζ ^ k ≠ 0 := pow_ne_zero k (hζ_prim.ne_zero hr.ne_zero)
    let uζ : ℂˣ := Units.mk0 (ζ ^ k) hζk_ne
    have hord_dvd : orderOf uζ ∣ orderOf g := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext; simp [uζ, hζk_pow]
    let dlog : (ZMod p)ˣ → ℕ := fun x => Classical.choose (hex_pow x)
    have hdlog : ∀ x, g ^ dlog x = x := fun x => Classical.choose_spec (hex_pow x)
    have hwell : ∀ a b : ℕ, g ^ a = g ^ b → uζ ^ a = uζ ^ b := fun a b hab => by
      have hmod : a ≡ b [MOD orderOf g] := by rwa [pow_eq_pow_iff_modEq] at hab
      have hmod2 : a ≡ b [MOD orderOf uζ] := hmod.of_dvd hord_dvd
      rwa [pow_eq_pow_iff_modEq]
    refine ⟨{
      toFun := fun x => uζ ^ dlog x
      map_one' := by
        have : g ^ dlog 1 = g ^ 0 := by rw [hdlog, pow_zero]
        rw [hwell _ 0 this, pow_zero]
      map_mul' := fun x y => by
        have : g ^ dlog (x * y) = g ^ (dlog x + dlog y) := by rw [hdlog, pow_add, hdlog, hdlog]
        rw [hwell _ _ this, pow_add]
    }, fun m => by
      have h := hwell _ m (hdlog (g ^ m))
      have hc := congrArg Units.val h
      simpa [uζ, pow_mul] using hc⟩
  let charOf : Fin r → DirichletCharacter ℂ p :=
    fun k => MulChar.ofUnitHom (Classical.choose (hmk_hom k.1))
  have hcharOf_g : ∀ (k : Fin r) (m : ℕ), charOf k ((g ^ m : (ZMod p)ˣ) : ZMod p) = ζ ^ (k.1 * m) := by
    intro k m
    simpa [charOf, MulChar.ofUnitHom_eq] using Classical.choose_spec (hmk_hom k.1) m
  have hcharOf_mem : ∀ k : Fin r, charOf k ∈ rTorsionChars p r := by
    intro k
    simp only [rTorsionChars, mem_filter, mem_univ, true_and]
    ext u
    obtain ⟨m, hm⟩ := hex_pow u
    rw [← hm, MulChar.pow_apply' _ hr.ne_zero, MulChar.one_apply (Units.isUnit _), hcharOf_g]
    rw [← pow_mul, mul_comm (k.1 * m) r, pow_mul, hζ_prim.pow_eq_one, one_pow]
  have hcharOf_inj : Function.Injective charOf := by
    intro a b hab
    have h1 := congrFun (congrArg DFunLike.coe hab) (g : ZMod p)
    have ha := hcharOf_g a 1
    have hb := hcharOf_g b 1
    simp only [pow_one, mul_one] at ha hb
    rw [ha, hb] at h1
    ext
    exact hζ_prim.pow_inj a.2 b.2 h1
  have hcharOf_surj : ∀ χ ∈ rTorsionChars p r, ∃ k : Fin r, charOf k = χ := by
    intro χ hχ
    simp only [rTorsionChars, mem_filter, mem_univ, true_and] at hχ
    have hχg_pow : (χ (g : ZMod p)) ^ r = 1 := by
      have h1 := congrFun (congrArg DFunLike.coe hχ) (g : ZMod p)
      rw [MulChar.pow_apply' _ hr.ne_zero, MulChar.one_apply (Units.isUnit g)] at h1
      exact h1
    obtain ⟨k, hk_lt, hk_eq⟩ := hζ_prim.eq_pow_of_pow_eq_one hχg_pow
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    ext u
    obtain ⟨m, hm⟩ := hex_pow u
    rw [← hm, hcharOf_g, Units.val_pow_eq_pow_val, map_pow, ← hk_eq, ← pow_mul]
  have himage : (Finset.univ.image charOf) = rTorsionChars p r := by
    ext χ
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ hcharOf_mem k, hcharOf_surj χ⟩
  constructor
  · rw [← himage, Finset.card_image_of_injective _ hcharOf_inj, Finset.card_fin]
  · intro u
    rw [← himage, Finset.sum_image (fun a _ b _ h => hcharOf_inj h)]
    obtain ⟨m, hm⟩ := hex_pow u
    rw [← hm]
    simp_rw [hcharOf_g]
    have hpow_iff : (∃ y : ZMod p, y ^ r = ((g ^ m : (ZMod p)ˣ) : ZMod p)) ↔ r ∣ m := by
      constructor
      · rintro ⟨y, hy⟩
        have hy_ne : y ≠ 0 := by
          intro h0; rw [h0, zero_pow hr.ne_zero] at hy
          exact Units.ne_zero (g ^ m) hy.symm
        let yu : (ZMod p)ˣ := Units.mk0 y hy_ne
        have hyu : yu ^ r = g ^ m := by ext; simpa [yu] using hy
        obtain ⟨l, hl⟩ := hex_pow yu
        rw [← hl, ← pow_mul] at hyu
        have hmod : l * r ≡ m [MOD p - 1] := by
          rw [← hord_g]; exact pow_eq_pow_iff_modEq.mp hyu
        have hmodr : l * r ≡ m [MOD r] := hmod.of_dvd hdvd
        exact Nat.dvd_of_mod_eq_zero (by rw [← hmodr, Nat.mul_mod_left])
      · rintro ⟨l, rfl⟩
        exact ⟨((g ^ l : (ZMod p)ˣ) : ZMod p), by
          rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]⟩
    split_ifs with h
    · obtain ⟨l, rfl⟩ := hpow_iff.mp h
      have h1 : ∀ k : Fin r, ζ ^ (k.1 * (r * l)) = 1 := fun k => by
        rw [show k.1 * (r * l) = r * (k.1 * l) by ring, pow_mul, hζ_prim.pow_eq_one, one_pow]
      simp [h1]
    · have hndvd : ¬ r ∣ m := fun hd => h (hpow_iff.mpr hd)
      have hζm_ne : ζ ^ m ≠ 1 := fun h1 => hndvd (hζ_prim.dvd_of_pow_eq_one m h1)
      have hsum : ∑ k : Fin r, ζ ^ (k.1 * m) = ∑ k ∈ Finset.range r, (ζ ^ m) ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ (k * m))]
        refine Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
      rw [hsum, geom_sum_eq hζm_ne, ← pow_mul, mul_comm m r, pow_mul, hζ_prim.pow_eq_one,
        one_pow, sub_self, zero_div]

theorem rPrimChars_card {r : ℕ} (hr : r.Prime) (hdvd : r ∣ p - 1) :
    (rPrimChars p r).card = r - 1 := by
  classical
  have h1 : (1 : DirichletCharacter ℂ p) ∈ rTorsionChars p r := by
    simp [rTorsionChars]
  have heq : rPrimChars p r = (rTorsionChars p r).erase 1 := by ext χ; simp [rPrimChars]
  rw [heq, Finset.card_erase_of_mem h1, (rTorsionChars_spec hr hdvd).1]

theorem orderOf_mem_rPrimChars {r : ℕ} (hr : r.Prime) {χ : DirichletCharacter ℂ p}
    (hχ : χ ∈ rPrimChars p r) : orderOf χ = r := by
  classical
  simp only [rPrimChars, mem_erase, rTorsionChars, mem_filter, mem_univ, true_and] at hχ
  have hdvd : orderOf χ ∣ r := orderOf_dvd_of_pow_eq_one hχ.2
  rcases hr.eq_one_or_self_of_dvd _ hdvd with h1 | hr'
  · exact absurd (orderOf_eq_one_iff.mp h1) hχ.1
  · exact hr'

noncomputable def gChar (p r n : ℕ) : ℂ :=
  ∑ χ ∈ rPrimChars p r, (-1 / ((r : ℂ) - 1)) * χ (n : ZMod p)

theorem fInd_prime_eq {r n : ℕ} (hr : r.Prime) (hdvd : r ∣ p - 1) (hn : (n : ZMod p) ≠ 0) :
    (fInd p r n : ℂ) = (1 - 1 / (r : ℂ)) * (1 + gChar p r n) := by
  classical
  have h1mem : (1 : DirichletCharacter ℂ p) ∈ rTorsionChars p r := by simp [rTorsionChars]
  let u : (ZMod p)ˣ := Units.mk0 (n : ZMod p) hn
  have hu : (u : ZMod p) = (n : ZMod p) := rfl
  have hsum := (rTorsionChars_spec hr hdvd).2 u
  rw [hu] at hsum
  have hsplit : ∑ χ ∈ rTorsionChars p r, χ (n : ZMod p) =
      1 + ∑ χ ∈ rPrimChars p r, χ (n : ZMod p) := by
    have h1eq : (1 : DirichletCharacter ℂ p) (n : ZMod p) = 1 := by
      rw [← hu]; exact MulChar.one_apply (Units.isUnit u)
    have herase := Finset.add_sum_erase (rTorsionChars p r) (fun χ => χ (n : ZMod p)) h1mem
    rw [← herase, h1eq]; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext χ; simp [rPrimChars]
  have hprime_free : IsEFree p r n ↔ ¬ ∃ y : ZMod p, y ^ r = (n : ZMod p) := by
    constructor
    · intro h; exact h.2 r dvd_rfl hr.one_lt
    · intro h; refine ⟨hn, fun d hd hd1 => ?_⟩
      rcases hr.eq_one_or_self_of_dvd d hd with rfl | rfl
      · omega
      · exact h
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have hrm1_ne : (r : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.one_lt
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hg : gChar p r n = (-1 / ((r : ℂ) - 1)) * ∑ χ ∈ rPrimChars p r, χ (n : ZMod p) := by
    rw [gChar, ← Finset.mul_sum]
  rw [fInd, hg]
  have hprim_sum : ∑ χ ∈ rPrimChars p r, χ (n : ZMod p) =
      (if (∃ y : ZMod p, y ^ r = (n : ZMod p)) then (r : ℂ) else 0) - 1 := by
    rw [← hsum, hsplit]; ring
  rw [hprim_sum]
  by_cases hex : ∃ y : ZMod p, y ^ r = (n : ZMod p)
  · have hnf : ¬ IsEFree p r n := fun h => hprime_free.mp h hex
    simp only [hnf, ite_false, hex, ite_true, Complex.ofReal_zero]
    field_simp; ring
  · have hf : IsEFree p r n := hprime_free.mpr hex
    simp only [hf, ite_true, hex, ite_false, Complex.ofReal_one]
    field_simp; ring

theorem fInd_eq_prod_primeFactors {e n : ℕ} (he : e ≠ 0) (hn : (n : ZMod p) ≠ 0) :
    (fInd p e n : ℂ) = ∏ r ∈ e.primeFactors, (fInd p r n : ℂ) := by
  classical
  have hiff : IsEFree p e n ↔ ∀ r ∈ e.primeFactors, IsEFree p r n := by
    constructor
    · intro h r hr
      exact h.of_dvd (Nat.dvd_of_mem_primeFactors hr)
    · intro hall
      refine ⟨hn, fun d hd hd1 ⟨y, hy⟩ => ?_⟩
      obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hrmem : r ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrd hd, he⟩
      obtain ⟨k, rfl⟩ := hrd
      exact (hall r hrmem).2 r dvd_rfl hrp.one_lt ⟨y ^ k, by rw [← pow_mul, mul_comm, hy]⟩
  by_cases h : IsEFree p e n
  · have hall := hiff.mp h
    simp only [fInd, h, ite_true, Complex.ofReal_one]
    symm; apply Finset.prod_eq_one
    intro r hr; simp [hall r hr]
  · simp only [fInd, h, ite_false, Complex.ofReal_zero]
    have hnotall : ¬ ∀ r ∈ e.primeFactors, IsEFree p r n := fun ha => h (hiff.mpr ha)
    push_neg at hnotall
    obtain ⟨r, hrmem, hnr⟩ := hnotall
    symm; exact Finset.prod_eq_zero hrmem (by simp [hnr])

noncomputable def thetaDensity (e : ℕ) : ℝ :=
  ∏ r ∈ e.primeFactors, (1 - 1 / (r : ℝ))

theorem thetaDensity_pos {e : ℕ} : 0 < thetaDensity e := by
  apply Finset.prod_pos
  intro r hr
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hr).1.two_le
  have h1 : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2
  linarith

theorem prod_rPrimChars_ne_one {T : Finset ℕ} (hT : T.Nonempty)
    (hTp : ∀ r ∈ T, r.Prime)
    (f : ℕ → DirichletCharacter ℂ p)
    (hf : ∀ r ∈ T, f r ∈ rPrimChars p r) :
    (∏ r ∈ T, f r) ≠ 1 := by
  classical
  obtain ⟨r₀, hr₀⟩ := hT
  let M := ∏ r ∈ T.erase r₀, r
  intro heq
  have hpow : (∏ r ∈ T, f r) ^ M = 1 := by rw [heq, one_pow]
  rw [← Finset.mul_prod_erase T f hr₀, mul_pow, ← Finset.prod_pow] at hpow
  have hrest : ∏ r ∈ T.erase r₀, f r ^ M = 1 := by
    apply Finset.prod_eq_one
    intro r hr
    have hrdvd : r ∣ M := Finset.dvd_prod_of_mem _ hr
    have hfr : f r ^ r = 1 := by
      have h := hf r (Finset.mem_of_mem_erase hr)
      simp [rPrimChars, rTorsionChars] at h; exact h.2
    obtain ⟨k, hk⟩ := hrdvd
    rw [hk, pow_mul, hfr, one_pow]
  rw [hrest, mul_one] at hpow
  have hord : orderOf (f r₀) = r₀ := orderOf_mem_rPrimChars (hTp r₀ hr₀) (hf r₀ hr₀)
  have hdvd : r₀ ∣ M := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow
  have hpr₀ := hTp r₀ hr₀
  obtain ⟨r₁, hr₁, hr₀_dvd⟩ := hpr₀.prime.exists_mem_finset_dvd hdvd
  have hr₁p := hTp r₁ (Finset.mem_of_mem_erase hr₁)
  have heq_r : r₀ = r₁ := (hr₁p.eq_one_or_self_of_dvd r₀ hr₀_dvd).resolve_left hpr₀.ne_one
  exact (Finset.mem_erase.mp hr₁).1 heq_r.symm

theorem mulChar_finset_prod_apply {ι : Type*} (s : Finset ι) (f : ι → DirichletCharacter ℂ p) (x : ZMod p) :
    (∏ i ∈ s, f i) x = if s.Nonempty then ∏ i ∈ s, f i x else (1 : DirichletCharacter ℂ p) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MulChar.mul_apply, ih]
    simp only [Finset.insert_nonempty, ite_true, Finset.prod_insert ha]
    by_cases hs : s.Nonempty
    · simp [hs]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp only [Finset.not_nonempty_empty, ite_false, Finset.prod_empty, mul_one]
      by_cases hx : IsUnit x
      · rw [MulChar.one_apply hx, mul_one]
      · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx, mul_zero]

theorem norm_cesaro_prod_gChar_le {T : Finset ℕ} (hT : T.Nonempty)
    (hTp : ∀ r ∈ T, r.Prime ∧ r ∣ p - 1)
    {E : ℝ} (hE : 0 ≤ E)
    (hbound : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ‖cesaroCharSum χ p‖ ≤ E) :
    ‖∑ n ∈ Finset.Ico 1 p, (∏ r ∈ T, gChar p r n) *
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))‖ ≤ E := by
  classical
  let S := T.pi (fun r => rPrimChars p r)
  have hprod_eq : ∀ n : ℕ, ∏ r ∈ T, gChar p r n =
      ∑ f ∈ S, (∏ r ∈ T, (-1 / ((r : ℂ) - 1))) *
        (∏ r ∈ T.attach, f r.1 r.2) (n : ZMod p) := by
    intro n
    simp_rw [gChar]
    rw [Finset.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, mulChar_finset_prod_apply]
    have hTa : T.attach.Nonempty := by
      obtain ⟨r₀, hr₀⟩ := hT; exact ⟨⟨r₀, hr₀⟩, Finset.mem_attach T _⟩
    simp only [hTa, ite_true]
    congr 1
    exact Finset.prod_attach T (fun r => (-1 / ((r : ℂ) - 1)))
  simp_rw [hprod_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ f ∈ S,
      ‖∑ n ∈ Finset.Ico 1 p, (∏ r ∈ T, (-1 / ((r : ℂ) - 1))) *
        (∏ r ∈ T.attach, f r.1 r.2) (n : ZMod p) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))‖ ≤
      (∏ r ∈ T, (1 / ((r : ℝ) - 1))) * E := by
    intro f hf
    have hfactor : ∑ n ∈ Finset.Ico 1 p, (∏ r ∈ T, (-1 / ((r : ℂ) - 1))) *
        (∏ r ∈ T.attach, f r.1 r.2) (n : ZMod p) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ)) =
        (∏ r ∈ T, (-1 / ((r : ℂ) - 1))) * cesaroCharSum (∏ r ∈ T.attach, f r.1 r.2) p := by
      have hceil : Nat.ceil (p : ℝ) = p := Nat.ceil_natCast p
      rw [cesaroCharSum, hceil, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by simp only [Complex.ofReal_natCast]; ring
    rw [hfactor, norm_mul, norm_prod]
    have hnorm_c : ∏ r ∈ T, ‖(-1 : ℂ) / ((r : ℂ) - 1)‖ =
        ∏ r ∈ T, (1 / ((r : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (hTp r hr).1.one_lt
        linarith
      rw [norm_div, norm_neg, norm_one]
      have hsub : ((r : ℂ) - 1) = (((r : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hr1.le]
    rw [hnorm_c]
    have hchi_ne : (∏ r ∈ T.attach, f r.1 r.2) ≠ 1 := by
      have hprod_T : (∏ r ∈ T.attach, f r.1 r.2) = ∏ r ∈ T, (if hr : r ∈ T then f r hr else 1) := by
        rw [← Finset.prod_attach T]; refine Finset.prod_congr rfl fun r _ => by simp [r.2]
      rw [hprod_T]
      exact prod_rPrimChars_ne_one hT (fun r hr => (hTp r hr).1) _ (fun r hr => by
        simp only [hr, dite_true]; exact Finset.mem_pi.mp hf r hr)
    exact mul_le_mul_of_nonneg_left (hbound _ hchi_ne) (Finset.prod_nonneg fun r hr => by
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (hTp r hr).1.one_lt
      positivity)
  have hle_sum := le_trans (norm_sum_le S _) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul] at hle_sum
  have hcardS : (S.card : ℝ) * (∏ r ∈ T, (1 / ((r : ℝ) - 1))) = 1 := by
    rw [Finset.card_pi, Nat.cast_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro r hr
    have hc := rPrimChars_card (p := p) (hTp r hr).1 (hTp r hr).2
    rw [hc]
    have hr1 : 1 ≤ r := (hTp r hr).1.one_le
    have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
    have hne : (r : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (hTp r hr).1.one_lt
      linarith
    rw [hsub]; field_simp
  linarith [show (S.card : ℝ) * ((∏ r ∈ T, (1 / ((r : ℝ) - 1))) * E) = E by
    rw [← mul_assoc, hcardS, one_mul]]


/-- Main approximation for the Cesàro-weighted e-free indicator sum under BachLemma1 p p. -/
theorem cesaro_fInd_approx {e : ℕ} (he0 : e ≠ 0) (hedvd : e ∣ p - 1)
    (hbach : BachLemma1 p p) :
    ‖(∑ n ∈ Finset.Ico 1 p, (fInd p e n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) *
        (1 - (n : ℂ) / (p : ℂ))) - (thetaDensity e : ℂ) * ((p : ℂ) / 2)‖ ≤
      thetaDensity e * ((Real.sqrt p / 20 + 3) +
        ((2 : ℝ) ^ e.primeFactors.card - 1) * (bachC p p * Real.sqrt p * Real.log p)) := by
  classical
  have hp : p.Prime := Fact.out
  have hEp : 0 ≤ bachC p p * Real.sqrt p * Real.log p := by
    have h1 := hbach.1
    -- Actually bachC p p * sqrt p * log p >= 0 since p >= 2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hbachC_nn : 0 ≤ bachC (p : ℝ) (p : ℝ) := by
      unfold bachC; positivity
    positivity
  have hterm_eq : ∀ n ∈ Finset.Ico 1 p, (fInd p e n : ℂ) =
      (thetaDensity e : ℂ) * ∑ T ∈ e.primeFactors.powerset, ∏ r ∈ T, gChar p r n := by
    intro n hn
    have hn_ne : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      have hlt : n < p := (Finset.mem_Ico.mp hn).2
      have hpos : 0 < n := (Finset.mem_Ico.mp hn).1
      exact Nat.not_dvd_of_pos_of_lt hpos hlt
    rw [fInd_eq_prod_primeFactors he0 hn_ne]
    have hprod_each : ∏ r ∈ e.primeFactors, (fInd p r n : ℂ) =
        ∏ r ∈ e.primeFactors, ((1 - 1 / (r : ℂ)) * (1 + gChar p r n)) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrp := (Nat.mem_primeFactors.mp hr).1
      have hrdvd := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hedvd
      exact fInd_prime_eq hrp hrdvd hn_ne
    rw [hprod_each, Finset.prod_mul_distrib, Finset.prod_one_add]
    congr 1
    simp only [thetaDensity, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_natCast]
  have hsum_eq : ∑ n ∈ Finset.Ico 1 p, (fInd p e n : ℂ) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ)) =
      (thetaDensity e : ℂ) * ∑ T ∈ e.primeFactors.powerset,
        ∑ n ∈ Finset.Ico 1 p, (∏ r ∈ T, gChar p r n) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hterm_eq n hn, mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hsum_eq]
  have hempty : (∅ : Finset ℕ) ∈ e.primeFactors.powerset := Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase _ _ hempty, mul_add]
  have hmain : (thetaDensity e : ℂ) * (∑ n ∈ Finset.Ico 1 p, (∏ r ∈ (∅ : Finset ℕ), gChar p r n) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) -
      (thetaDensity e : ℂ) * ((p : ℂ) / 2) =
      (thetaDensity e : ℂ) * ((∑ n ∈ Finset.Ico 1 p,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) - (p : ℂ) / 2) := by
    simp only [Finset.prod_empty, one_mul]; ring
  have hdiff : (thetaDensity e : ℂ) * (∑ n ∈ Finset.Ico 1 p, (∏ r ∈ (∅ : Finset ℕ), gChar p r n) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) +
      (thetaDensity e : ℂ) * (∑ T ∈ e.primeFactors.powerset.erase ∅,
        ∑ n ∈ Finset.Ico 1 p, (∏ r ∈ T, gChar p r n) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) -
      (thetaDensity e : ℂ) * ((p : ℂ) / 2) =
      (thetaDensity e : ℂ) * (((∑ n ∈ Finset.Ico 1 p,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) - (p : ℂ) / 2) +
        ∑ T ∈ e.primeFactors.powerset.erase ∅,
          ∑ n ∈ Finset.Ico 1 p, (∏ r ∈ T, gChar p r n) *
            (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))) := by
    simp only [Finset.prod_empty, one_mul]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (thetaDensity_pos (e := e)).le]
  refine mul_le_mul_of_nonneg_left ?_ (thetaDensity_pos (e := e)).le
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · have h1 := hbach.1; simp only [Nat.ceil_natCast] at h1; exact h1
  · have hnonempty : ∀ T ∈ e.primeFactors.powerset.erase ∅,
        ‖∑ n ∈ Finset.Ico 1 p, (∏ r ∈ T, gChar p r n) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))‖ ≤
        bachC p p * Real.sqrt p * Real.log p := by
      intro T hT
      have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1
      have hTsub : T ⊆ e.primeFactors := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
      exact norm_cesaro_prod_gChar_le hTne (fun r hr =>
        ⟨(Nat.mem_primeFactors.mp (hTsub hr)).1, dvd_trans (Nat.dvd_of_mem_primeFactors (hTsub hr)) hedvd⟩)
        hEp hbach.2
    have hle := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hnonempty)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hempty, Finset.card_powerset] at hle
    have hcast : ((2 ^ e.primeFactors.card - 1 : ℕ) : ℝ) = (2 : ℝ) ^ e.primeFactors.card - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; ring
    rwa [hcast] at hle

/-- Sieve difference bound: for prime r | p - 1 with r ∤ e, the weighted sum of
(fInd p (r * e) n - (1 - 1/r) * fInd p e n) has norm <= thetaDensity e * (1 - 1/r) * 2^omega(e) * E. -/
theorem cesaro_sieve_diff_le {e r : ℕ} (he0 : e ≠ 0) (hedvd : e ∣ p - 1)
    (hr : r.Prime) (hrdvd : r * e ∣ p - 1) (hr_not_dvd : ¬ r ∣ e)
    (hbach : BachLemma1 p p) :
    ‖∑ n ∈ Finset.Ico 1 p, ((fInd p (r * e) n : ℂ) - (1 - 1 / (r : ℂ)) * (fInd p e n : ℂ)) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))‖ ≤
      thetaDensity e * (1 - 1 / (r : ℝ)) * (2 : ℝ) ^ e.primeFactors.card *
        (bachC p p * Real.sqrt p * Real.log p) := by
  classical
  have hp : p.Prime := Fact.out
  have hEp : 0 ≤ bachC p p * Real.sqrt p * Real.log p := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hbachC_nn : 0 ≤ bachC (p : ℝ) (p : ℝ) := by unfold bachC; positivity
    positivity
  have hr_not_mem : r ∉ e.primeFactors := fun h => hr_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hpf_mul : (r * e).primeFactors = insert r e.primeFactors := by
    rw [Nat.primeFactors_mul hr.ne_zero he0, hr.primeFactors, Finset.singleton_union]
  have hterm_eq : ∀ n ∈ Finset.Ico 1 p,
      (fInd p (r * e) n : ℂ) - (1 - 1 / (r : ℂ)) * (fInd p e n : ℂ) =
      (thetaDensity e : ℂ) * (1 - 1 / (r : ℂ)) *
        ∑ T ∈ e.primeFactors.powerset, ∏ q ∈ insert r T, gChar p q n := by
    intro n hn
    have hn_ne : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2
    have hre0 : r * e ≠ 0 := mul_ne_zero hr.ne_zero he0
    rw [fInd_eq_prod_primeFactors hre0 hn_ne, hpf_mul, Finset.prod_insert hr_not_mem,
        ← fInd_eq_prod_primeFactors he0 hn_ne]
    rw [fInd_prime_eq hr (dvd_trans (dvd_mul_right r e) hrdvd) hn_ne]
    have hfe : (fInd p e n : ℂ) = (thetaDensity e : ℂ) * ∑ T ∈ e.primeFactors.powerset, ∏ q ∈ T, gChar p q n := by
      rw [fInd_eq_prod_primeFactors he0 hn_ne]
      have hprod_each : ∏ q ∈ e.primeFactors, (fInd p q n : ℂ) =
          ∏ q ∈ e.primeFactors, ((1 - 1 / (q : ℂ)) * (1 + gChar p q n)) := by
        refine Finset.prod_congr rfl fun q hq => fInd_prime_eq (Nat.mem_primeFactors.mp hq).1
          (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hedvd) hn_ne
      rw [hprod_each, Finset.prod_mul_distrib, Finset.prod_one_add]
      congr 1; simp only [thetaDensity, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_div, Complex.ofReal_natCast]
    have hsub : (1 - 1 / (r : ℂ)) * (1 + gChar p r n) * (fInd p e n : ℂ) -
        (1 - 1 / (r : ℂ)) * (fInd p e n : ℂ) =
        (1 - 1 / (r : ℂ)) * (fInd p e n : ℂ) * gChar p r n := by ring
    rw [hsub, hfe]
    have hre : (1 - 1 / (r : ℂ)) * ((thetaDensity e : ℂ) * (∑ T ∈ e.primeFactors.powerset, ∏ q ∈ T, gChar p q n)) * gChar p r n =
        (thetaDensity e : ℂ) * (1 - 1 / (r : ℂ)) * ((∑ T ∈ e.primeFactors.powerset, ∏ q ∈ T, gChar p q n) * gChar p r n) := by ring
    rw [hre]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hrT : r ∉ T := fun h => hr_not_mem (Finset.mem_powerset.mp hT h)
    rw [Finset.prod_insert hrT, mul_comm]
  have hsum_eq : ∑ n ∈ Finset.Ico 1 p, ((fInd p (r * e) n : ℂ) - (1 - 1 / (r : ℂ)) * (fInd p e n : ℂ)) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ)) =
      ((thetaDensity e : ℂ) * (1 - 1 / (r : ℂ))) * ∑ T ∈ e.primeFactors.powerset,
        ∑ n ∈ Finset.Ico 1 p, (∏ q ∈ insert r T, gChar p q n) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hterm_eq n hn, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hsum_eq, norm_mul]
  have h1r_pos : 0 < 1 - 1 / (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.two_le
    have : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hcoeff_norm : ‖(thetaDensity e : ℂ) * (1 - 1 / (r : ℂ))‖ = thetaDensity e * (1 - 1 / (r : ℝ)) := by
    have hcast : (thetaDensity e : ℂ) * (1 - 1 / (r : ℂ)) = ((thetaDensity e * (1 - 1 / (r : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (mul_pos (thetaDensity_pos (e := e)) h1r_pos).le]
  rw [hcoeff_norm, show thetaDensity e * (1 - 1 / (r : ℝ)) * (2 : ℝ) ^ e.primeFactors.card * (bachC p p * Real.sqrt p * Real.log p) = (thetaDensity e * (1 - 1 / (r : ℝ))) * ((2 : ℝ) ^ e.primeFactors.card * (bachC p p * Real.sqrt p * Real.log p)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos (thetaDensity_pos (e := e)) h1r_pos).le
  have hterm_le : ∀ T ∈ e.primeFactors.powerset,
      ‖∑ n ∈ Finset.Ico 1 p, (∏ q ∈ insert r T, gChar p q n) *
        (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (p : ℂ))‖ ≤
      bachC p p * Real.sqrt p * Real.log p := by
    intro T hT
    refine norm_cesaro_prod_gChar_le (Finset.insert_nonempty r T) (fun q hq => ?_) hEp hbach.2
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · exact ⟨hr, dvd_trans (dvd_mul_right q e) hrdvd⟩
    · have hqe := Finset.mem_powerset.mp hT hqT
      exact ⟨(Nat.mem_primeFactors.mp hqe).1, dvd_trans (Nat.dvd_of_mem_primeFactors hqe) hedvd⟩
  have hle := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm_le)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset] at hle
  simpa using hle

/-- If the weighted Cesàro sum of fInd p (p - 1) n over 1 <= n < p is strictly positive,
then there exists a prime primitive root q < p. -/
theorem exists_primRoot_of_cesaro_pos (hp2 : p ≠ 2)
    (hpos : 0 < ∑ n ∈ Finset.Ico 1 p, fInd p (p - 1) n *
      ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (p : ℝ))) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  classical
  have hp : p.Prime := Fact.out
  have hex : ∃ n ∈ Finset.Ico 1 p, 0 < fInd p (p - 1) n *
      ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (p : ℝ)) := by
    by_contra hall; push_neg at hall
    have hle := Finset.sum_nonpos hall
    linarith
  obtain ⟨n, hn, hterm_pos⟩ := hex
  have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hnp : n < p := (Finset.mem_Ico.mp hn).2
  have hw_pos : 0 < 1 - (n : ℝ) / (p : ℝ) := by
    have : (n : ℝ) / (p : ℝ) < 1 := (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hnp)
    linarith
  have hf_pos : 0 < fInd p (p - 1) n := by
    by_contra hle; push_neg at hle
    have h0 : fInd p (p - 1) n = 0 := le_antisymm hle (fInd_nonneg _ _ _)
    rw [h0, zero_mul, zero_mul] at hterm_pos; exact lt_irrefl 0 hterm_pos
  have hΛ_pos : 0 < ArithmeticFunction.vonMangoldt n := by
    by_contra hle; push_neg at hle
    have h0 : ArithmeticFunction.vonMangoldt n = 0 := le_antisymm hle ArithmeticFunction.vonMangoldt_nonneg
    rw [h0, mul_zero, zero_mul] at hterm_pos; exact lt_irrefl 0 hterm_pos
  have hfree : IsEFree p (p - 1) n := by
    by_contra hnf; simp only [fInd, hnf, ite_false] at hf_pos; exact lt_irrefl 0 hf_pos
  have hn_ne : (n : ZMod p) ≠ 0 := hfree.1
  have hord : orderOf (n : ZMod p) = p - 1 := (orderOf_eq_sub_one_iff_isEFree hp hn_ne).mpr hfree
  have hpp : IsPrimePow n := by
    by_contra hnpow
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpow] at hΛ_pos
    exact lt_irrefl 0 hΛ_pos
  obtain ⟨q, k, hqp_nat, hk_pos, rfl⟩ := hpp
  have hqp : q.Prime := hqp_nat.nat_prime
  have hqord : orderOf (q : ZMod p) = p - 1 := by
    by_contra hno
    exact not_primRoot_prime_pow_of_not_prime hp hp2 hno hord
  have hqle : q ≤ q ^ k := Nat.le_self_pow hk_pos.ne' q
  exact ⟨q, hqp, lt_of_le_of_lt hqle hnp, hqord⟩

end CyclicChars

end Erdos985
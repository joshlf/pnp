/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BKLS16CatalyticNondetAndHierarchyCore
import PNP.KMPS25CollapsingCatalyticClassesTheorem
import PNP.BinaryMachine
import PNP.HeytingFPBinaryBridgeCore

/-!
# Unconditional `BKLS '16` `GoodPairPRGHypothesis` Discharge & `KMPS '25` Uniform Bridge

This module unconditionally discharges `PNP.BKLS16CatalyticNondetAndHierarchyCore.GoodPairPRGHypothesis`,
bridges catalytic logspace closure and collapses to Koucký–Mertz–Pyne–Sami (`FOCS 2025`,
`doi:10.1109/FOCS63196.2025.00025`), and formalizes the `BinaryMachine`-uniform catalytic
model separating uniform `UniformInCNL` from non-uniform `InCNL`:

1. **Carter–Wegman Hash Family (`Section 1`):**
   - For any `B = 4 * 2 ^ s`, `H = 8 * B ^ 2`, and prime `p > max (2 ^ (s + c)) (32 * B ^ 2)`
     (`S = p * (p - 1)`), defines the linear hash `((a + 1) * x + b mod p) mod H` over `ZMod p`
     and proves exact pairwise collision density `(4 * B ^ 2) * coll ≤ S`.
2. **Exact `(7, 9)` Finite-Product Chernoff Bound & `GoodPairPRGHypothesis` (`Section 2`):**
   - Combines `exists_good_pair_majority_bound` (`9 * |Cat| * S ≤ 16 * goodPairs.card`) with an
     exact `(7, 9)` multiplicative-weights union bound over `K = 100 * (n + c + 1)` seeds
     (`64 ^ 50 > 2 * 63 ^ 50`) to prove `goodPairPRGHypothesis_uncond : GoodPairPRGHypothesis`
     with exponent `4 * K_M + 12`.
3. **Unconditional `KMPS '25` + `BKLS '16` Bridge (`Section 3`):**
   - Unites `bkls16_conditional_cnl_eq_cocnl goodPairPRGHypothesis_uncond` with
     `kmps25_unconditional_catalytic_collapse`, `kmps25_unconditional_cnl_eq_cocnl`, and
     `cprl_subset_zpp` (`L ⊆ CL = CUL = CNL = CPrL = co-CNL ⊆ ZPP`).
4. **Uniform `BinaryMachine` Catalytic Logspace & `CNL/poly` Separation (`Section 4`):**
   - Defines `UniformBitCatNDMachine`, `UniformInCNL`, and `UniformGoodPairPRGHypothesis`, and
     constructs a unary diagonal language separating uniform `UniformInCNL` from non-uniform
     `InCNL`.
-/

set_option autoImplicit false

namespace PNP.GoodPairPRGBKLSDischarge

open scoped BigOperators
open PNP.BKLS16CatalyticNondetAndHierarchyCore
open PNP.KMPS25CollapsingCatalyticClassesTheorem

/-! ## Section 1: Carter–Wegman Pairwise-Independent Hash Family Over `ZMod p` -/

section CarterWegmanPrime

private noncomputable def cwPairEnc (s c p : Nat) (hp : 2 ^ (s + c) < p) :
    Fin (2 ^ s) × (Fin c → Bool) → Fin p :=
  let e := Fintype.equivFinOfCardEq
    (α := Fin (2 ^ s) × (Fin c → Bool)) (n := 2 ^ (s + c)) (by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_add])
  fun u => ⟨(e u).1, lt_trans (e u).isLt hp⟩

private theorem cwPairEnc_inj (s c p : Nat) (hp : 2 ^ (s + c) < p) :
    Function.Injective (cwPairEnc s c p hp) := by
  dsimp only [cwPairEnc]
  intro u v h
  have hv := congrArg Fin.val h
  exact (Fintype.equivFinOfCardEq _).injective (Fin.ext hv)

private theorem zmod_prime_mul_eq_zero {p a b : Nat} (hp : Nat.Prime p) (ha : a < p) (hb : b < p)
    (hm : ((a : ZMod p) * (b : ZMod p)) = 0) : a = 0 ∨ b = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval : ((a * b : Nat) : ZMod p).val = 0 := by
    rw [Nat.cast_mul, hm, ZMod.val_zero]
  rw [ZMod.val_natCast] at hval
  have hdvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero hval
  rcases hp.dvd_mul.mp hdvd with hpa | hpb
  · exact Or.inl (Nat.eq_zero_of_dvd_of_lt hpa ha)
  · exact Or.inr (Nat.eq_zero_of_dvd_of_lt hpb hb)

private noncomputable def cwHashFam (s c B p : Nat) (_hp_pos : 1 ≤ p) (_hB : 1 ≤ B)
    (hp_card : 2 ^ (s + c) < p) (idx : Fin (p * (p - 1)))
    (u : Fin (2 ^ s) × (Fin c → Bool)) : Fin (8 * B ^ 2) :=
  let a := idx.val / p
  let b := idx.val % p
  let z : ZMod p := ((a + 1 : Nat) : ZMod p) * ((cwPairEnc s c p hp_card u).1 : ZMod p) +
    (b : ZMod p)
  ⟨z.val % (8 * B ^ 2), Nat.mod_lt _ (by positivity)⟩

private theorem cwHashFam_hUniv (s c B p : Nat) (hp : Nat.Prime p) (hB : 1 ≤ B)
    (hp_card : 2 ^ (s + c) < p) (hp_B : 32 * B ^ 2 < p) :
    ∀ u v : Fin (2 ^ s) × (Fin c → Bool), u ≠ v →
      (4 * B ^ 2) *
        (Finset.univ.filter fun idx : Fin (p * (p - 1)) =>
          cwHashFam s c B p hp.one_lt.le hB hp_card idx u =
            cwHashFam s c B p hp.one_lt.le hB hp_card idx v).card ≤ p * (p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : 1 ≤ p := hp.one_lt.le
  have hp2 : 2 ≤ p := hp.two_le
  set H := 8 * B ^ 2
  have hH_pos : 1 ≤ H := Nat.mul_pos (by omega) (Nat.pow_pos hB)
  intro u v huv
  let xu := (cwPairEnc s c p hp_card u).1
  let yv := (cwPairEnc s c p hp_card v).1
  have hxu_lt : xu < p := (cwPairEnc s c p hp_card u).isLt
  have hyv_lt : yv < p := (cwPairEnc s c p hp_card v).isLt
  have hxuyv_ne : xu ≠ yv := fun h => huv (cwPairEnc_inj s c p hp_card (Fin.ext h))
  let x0 : ZMod p := (xu : ZMod p)
  let y0 : ZMod p := (yv : ZMod p)
  have hz_cancel : ∀ d1 d2 : Nat, d1 < p → d2 < p →
      ((d1 : ZMod p) - (d2 : ZMod p)) * (x0 - y0) = 0 → d1 = d2 := by
    intro d1 d2 hd1 hd2 hmul
    let da := if d1 ≤ d2 then d2 - d1 else d1 - d2
    let dx := if xu ≤ yv then yv - xu else xu - yv
    have hda_lt : da < p := by dsimp only [da]; split_ifs <;> omega
    have hdx_lt : dx < p := by dsimp only [dx]; split_ifs <;> omega
    have hprod0 : (da : ZMod p) * (dx : ZMod p) = 0 := by
      rcases le_total d1 d2 with hd | hd <;> rcases le_total xu yv with hxy | hxy
      · have hda_eq : (da : ZMod p) = (d2 : ZMod p) - (d1 : ZMod p) := by
          dsimp only [da]
          split_ifs with h
          · exact Nat.cast_sub h
          · exact absurd hd h
        have hdx_eq : (dx : ZMod p) = y0 - x0 := by
          dsimp only [dx, x0, y0]
          split_ifs with h
          · exact Nat.cast_sub h
          · exact absurd hxy h
        rw [hda_eq, hdx_eq]
        linear_combination hmul
      · have hda_eq : (da : ZMod p) = (d2 : ZMod p) - (d1 : ZMod p) := by
          dsimp only [da]
          split_ifs with h
          · exact Nat.cast_sub h
          · exact absurd hd h
        have hdx_eq : (dx : ZMod p) = x0 - y0 := by
          dsimp only [dx, x0, y0]
          split_ifs with h
          · exact absurd (le_antisymm h hxy) hxuyv_ne
          · exact Nat.cast_sub hxy
        rw [hda_eq, hdx_eq]
        linear_combination -hmul
      · have hda_eq : (da : ZMod p) = (d1 : ZMod p) - (d2 : ZMod p) := by
          dsimp only [da]
          split_ifs with h
          · have hdeq : d1 = d2 := le_antisymm h hd
            subst hdeq
            simp
          · exact Nat.cast_sub hd
        have hdx_eq : (dx : ZMod p) = y0 - x0 := by
          dsimp only [dx, x0, y0]
          split_ifs with h
          · exact Nat.cast_sub h
          · exact absurd hxy h
        rw [hda_eq, hdx_eq]
        linear_combination -hmul
      · have hda_eq : (da : ZMod p) = (d1 : ZMod p) - (d2 : ZMod p) := by
          dsimp only [da]
          split_ifs with h
          · have hdeq : d1 = d2 := le_antisymm h hd
            subst hdeq
            simp
          · exact Nat.cast_sub hd
        have hdx_eq : (dx : ZMod p) = x0 - y0 := by
          dsimp only [dx, x0, y0]
          split_ifs with h
          · exact absurd (le_antisymm h hxy) hxuyv_ne
          · exact Nat.cast_sub hxy
        rw [hda_eq, hdx_eq]
        linear_combination hmul
    rcases zmod_prime_mul_eq_zero hp hda_lt hdx_lt hprod0 with h0 | h0
    · dsimp only [da] at h0; split_ifs at h0 <;> omega
    · dsimp only [dx] at h0; split_ifs at h0 <;> exact absurd (by omega) hxuyv_ne
  let evalPair : Fin (p * (p - 1)) → Fin p × Fin p := fun idx =>
    let a := idx.val / p
    let b := idx.val % p
    (⟨(((a + 1 : Nat) : ZMod p) * x0 + (b : ZMod p)).val, ZMod.val_lt _⟩,
     ⟨(((a + 1 : Nat) : ZMod p) * y0 + (b : ZMod p)).val, ZMod.val_lt _⟩)
  have heval_inj : Function.Injective evalPair := by
    intro i1 i2 heq
    have ha1_lt : i1.val / p < p - 1 := Nat.div_lt_of_lt_mul i1.isLt
    have ha2_lt : i2.val / p < p - 1 := Nat.div_lt_of_lt_mul i2.isLt
    have ha1_p : i1.val / p + 1 < p := by omega
    have ha2_p : i2.val / p + 1 < p := by omega
    have h1 := congrArg (fun pr : Fin p × Fin p => (pr.1.1 : ZMod p)) heq
    have h2 := congrArg (fun pr : Fin p × Fin p => (pr.2.1 : ZMod p)) heq
    dsimp only [evalPair] at h1 h2
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1 h2
    have hdiff : (((i1.val / p + 1 : Nat) : ZMod p) - ((i2.val / p + 1 : Nat) : ZMod p)) *
        (x0 - y0) = 0 := by
      linear_combination h1 - h2
    have ha12 := hz_cancel (i1.val / p + 1) (i2.val / p + 1) ha1_p ha2_p hdiff
    have ha_eq : i1.val / p = i2.val / p := by omega
    have hb_eqZ : ((i1.val % p : Nat) : ZMod p) = ((i2.val % p : Nat) : ZMod p) := by
      have hh := h1
      rw [ha_eq] at hh
      exact add_left_cancel hh
    have hb_val := congrArg ZMod.val hb_eqZ
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at hb_val
    exact Fin.ext (by
      rw [← Nat.div_add_mod i1.val p, ← Nat.div_add_mod i2.val p, ha_eq, hb_val])
  let collSet := Finset.univ.filter fun idx : Fin (p * (p - 1)) =>
    cwHashFam s c B p hp_pos hB hp_card idx u = cwHashFam s c B p hp_pos hB hp_card idx v
  let targetSet := Finset.univ.filter fun pr : Fin p × Fin p =>
    pr.1 ≠ pr.2 ∧ pr.1.1 % H = pr.2.1 % H
  have hmaps : ∀ idx ∈ collSet, evalPair idx ∈ targetSet := by
    intro idx hidx
    rw [Finset.mem_filter] at hidx
    have hmod : (evalPair idx).1.1 % H = (evalPair idx).2.1 % H := by
      have hc := congrArg Fin.val hidx.2
      simpa [evalPair, cwHashFam, H, x0, y0] using hc
    have hne : (evalPair idx).1 ≠ (evalPair idx).2 := by
      intro heq
      have h1 := congrArg (fun x : Fin p => (x.1 : ZMod p)) heq
      dsimp only [evalPair] at h1
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
      have hmul : (((idx.val / p + 1 : Nat) : ZMod p) - ((0 : Nat) : ZMod p)) * (x0 - y0) = 0 := by
        simp only [Nat.cast_zero, sub_zero]
        linear_combination h1
      have ha_lt : idx.val / p < p - 1 := Nat.div_lt_of_lt_mul idx.isLt
      have ha_p : idx.val / p + 1 < p := by omega
      have h0 := hz_cancel (idx.val / p + 1) 0 ha_p (by omega) hmul
      exact Nat.succ_ne_zero (idx.val / p) h0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hmod⟩
  have hle_target : collSet.card ≤ targetSet.card :=
    Finset.card_le_card_of_injOn evalPair hmaps fun i1 _ i2 _ heq => heval_inj heq
  have hfiber : ∀ r1 : Fin p,
      (Finset.univ.filter fun r2 : Fin p => r1 ≠ r2 ∧ r1.1 % H = r2.1 % H).card ≤ p / H := by
    intro r1
    have hpH : 1 ≤ p / H := Nat.div_pos (by dsimp only [H]; omega) hH_pos
    let S2 := Finset.univ.filter fun r2 : Fin p => r1 ≠ r2 ∧ r1.1 % H = r2.1 % H
    let qMap : Fin p → Fin (p / H) := fun r2 =>
      if hlt : r2.1 / H < r1.1 / H then
        ⟨r2.1 / H, by
          have hr1_lt : r1.1 / H ≤ p / H := Nat.div_le_div_right (Nat.le_of_lt r1.isLt)
          omega⟩
      else
        ⟨r2.1 / H - 1, by
          by_contra hge
          have hge' : p / H + 1 ≤ r2.1 / H := by omega
          have hmul1 : (p / H + 1) * H ≤ (r2.1 / H) * H := Nat.mul_le_mul_right H hge'
          have hr2_div : (r2.1 / H) * H ≤ r2.1 :=
            Nat.mul_comm (r2.1 / H) H ▸ Nat.mul_div_le r2.1 H
          have hp_lt : p < H * (p / H) + H := by
            have := Nat.div_add_mod p H
            have := Nat.mod_lt p hH_pos
            omega
          have hmul3 : H * (p / H) + H = (p / H + 1) * H := by ring
          have hr2_lt : r2.1 < p := r2.isLt
          omega⟩
    have hq_inj : Set.InjOn qMap S2 := by
      intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hj1 hj2
      have hv1 := hj1.2
      have hv2 := hj2.2
      have hdiv_ne1 : j1.1 / H ≠ r1.1 / H := fun hd => hv1.1 (Fin.ext (by
        rw [← Nat.div_add_mod r1.1 H, ← Nat.div_add_mod j1.1 H, hd, hv1.2]))
      have hdiv_ne2 : j2.1 / H ≠ r1.1 / H := fun hd => hv2.1 (Fin.ext (by
        rw [← Nat.div_add_mod r1.1 H, ← Nat.div_add_mod j2.1 H, hd, hv2.2]))
      have hval := congrArg Fin.val heq
      dsimp only [qMap] at hval
      by_cases hlt1 : j1.1 / H < r1.1 / H <;> by_cases hlt2 : j2.1 / H < r1.1 / H
      · simp only [hlt1, hlt2, ↓reduceDIte] at hval
        have hdiv_eq : j1.1 / H = j2.1 / H := hval
        exact Fin.ext (by
          rw [← Nat.div_add_mod j1.1 H, ← Nat.div_add_mod j2.1 H, hdiv_eq, ← hv1.2, ← hv2.2])
      · simp only [hlt1, hlt2, ↓reduceDIte] at hval
        have hgt2 : r1.1 / H < j2.1 / H := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt2) hdiv_ne2.symm
        exfalso; omega
      · simp only [hlt1, hlt2, ↓reduceDIte] at hval
        have hgt1 : r1.1 / H < j1.1 / H := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt1) hdiv_ne1.symm
        exfalso; omega
      · simp only [hlt1, hlt2, ↓reduceDIte] at hval
        have hj1_pos : 0 < j1.1 / H :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt1) hdiv_ne1.symm)
        have hj2_pos : 0 < j2.1 / H :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt2) hdiv_ne2.symm)
        have hdiv_eq : j1.1 / H = j2.1 / H := by omega
        exact Fin.ext (by
          rw [← Nat.div_add_mod j1.1 H, ← Nat.div_add_mod j2.1 H, hdiv_eq, ← hv1.2, ← hv2.2])
    have hcard := Finset.card_le_card_of_injOn qMap (fun j _ => Finset.mem_univ _) hq_inj
    simpa [Finset.card_univ, Fintype.card_fin] using hcard
  have htarget_le : targetSet.card ≤ p * (p / H) := by
    have hpart : targetSet =
        (Finset.univ : Finset (Fin p)).biUnion fun r1 =>
          (Finset.univ.filter fun r2 : Fin p => r1 ≠ r2 ∧ r1.1 % H = r2.1 % H).map
            ⟨fun r2 => (r1, r2), fun a b hab => (Prod.mk.injEq _ _ _ _).mp hab |>.2⟩ := by
      ext ⟨r1, r2⟩
      simp only [targetSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h; exact ⟨r1, r2, h, rfl⟩
      · rintro ⟨a, b, hab, heq⟩
        rcases heq with ⟨rfl, rfl⟩
        exact hab
    rw [hpart]
    refine le_trans Finset.card_biUnion_le ?_
    calc
      ∑ r1 : Fin p,
          ((Finset.univ.filter fun r2 : Fin p => r1 ≠ r2 ∧ r1.1 % H = r2.1 % H).map _).card
          = ∑ r1 : Fin p,
              (Finset.univ.filter fun r2 : Fin p => r1 ≠ r2 ∧ r1.1 % H = r2.1 % H).card := by
            refine Finset.sum_congr rfl fun r1 _ => Finset.card_map _
      _ ≤ ∑ _r1 : Fin p, (p / H) := Finset.sum_le_sum fun r1 _ => hfiber r1
      _ = p * (p / H) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hdiv_bound : 4 * B ^ 2 * (p / H) ≤ p - 1 := by
    have hH_eq : H = 2 * (4 * B ^ 2) := by dsimp only [H]; ring
    have hm : 2 * (4 * B ^ 2 * (p / H)) ≤ p := by
      calc 2 * (4 * B ^ 2 * (p / H)) = H * (p / H) := by rw [hH_eq]; ring
        _ ≤ p := Nat.mul_div_le p H
    omega
  calc
    (4 * B ^ 2) * collSet.card
        ≤ (4 * B ^ 2) * targetSet.card := Nat.mul_le_mul_left _ hle_target
    _ ≤ (4 * B ^ 2) * (p * (p / H)) := Nat.mul_le_mul_left _ htarget_le
    _ = p * (4 * B ^ 2 * (p / H)) := by ring
    _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hdiv_bound

end CarterWegmanPrime

/-! ## Section 2: Exact `(7, 9)` Chernoff Union Bound & `GoodPairPRGHypothesis` Discharge -/

section ChernoffAndDischarge

open Classical

private theorem sixtyfour_pow_fifty_gt : 2 * 63 ^ 50 < 64 ^ 50 := by norm_num

private theorem xorCat_involutive {c : Nat} (τ : Fin c → Bool) :
    Function.Involutive (xorCat τ) := by
  intro m
  funext i
  dsimp only [xorCat]
  cases τ i <;> cases m i <;> rfl

private theorem two_pow_clog_le_two_mul_nat {m : Nat} (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hclog1 : 1 ≤ Nat.clog 2 m := by
      by_contra hlt
      have h0 : Nat.clog 2 m = 0 := by omega
      rw [h0] at *
      have hle : m ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by omega)).mp (by omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hle
      have hle' : Nat.clog 2 m ≤ Nat.clog 2 m - 1 :=
        (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
      omega
    have hclog_sub : Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 := by omega
    have heq : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [hclog_sub]
      rw [pow_succ']
    omega

private theorem chernoff_union_exists_good_seeds
    {s c n S H B : Nat} (M : BitCatNDMachine s c Word)
    (hS : 1 ≤ S) (hashFam : Fin S → Fin (2 ^ s) × (Fin c → Bool) → Fin H)
    (hmaj : ∀ (x : Fin n → Bool) (τ : Fin c → Bool),
      RestoresOnHalt M (List.ofFn x) → CanReachHalt M (List.ofFn x) →
      9 * (Fintype.card (Fin c → Bool) * S) ≤
        16 * ((Finset.univ : Finset ((Fin c → Bool) × Fin S)).filter fun p =>
          GoodPair M (List.ofFn x) τ p.1 xorCat (hashFam p.2) B).card) :
    let K := 100 * (n + c + 1)
    ∃ (mask : Fin K → Fin c → Bool) (hash : Fin K → Fin (2 ^ s) × (Fin c → Bool) → Fin H),
      ∀ x : Word, x.length = n →
        RestoresOnHalt M x → CanReachHalt M x →
        ∀ τ : Fin c → Bool,
          K < 2 * (Finset.univ.filter fun u : Fin K =>
            GoodPair M x τ (mask u) xorCat (hash u) B).card := by
  intro K
  set a := 50 * (n + c + 1)
  have hK_eq : K = 2 * a := by dsimp only [K, a]; ring
  let Ω := Fin K → ((Fin c → Bool) × Fin S)
  let T := Fintype.card ((Fin c → Bool) × Fin S)
  have hT_eq : T = Fintype.card (Fin c → Bool) * S := by
    simp [T, Fintype.card_prod, Fintype.card_fin]
  have hT_pos : 1 ≤ T := by
    rw [hT_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.mul_pos (Nat.one_le_two_pow) hS
  let goodPairs (x : Fin n → Bool) (τ : Fin c → Bool) :
      Finset ((Fin c → Bool) × Fin S) :=
    Finset.univ.filter fun p => GoodPair M (List.ofFn x) τ p.1 xorCat (hashFam p.2) B
  let badΩ (x : Fin n → Bool) (τ : Fin c → Bool) : Finset Ω :=
    Finset.univ.filter fun ω : Ω =>
      2 * (Finset.univ.filter fun u : Fin K => ω u ∈ goodPairs x τ).card ≤ K
  have hbad_bound : ∀ (x : Fin n → Bool) (τ : Fin c → Bool),
      RestoresOnHalt M (List.ofFn x) → CanReachHalt M (List.ofFn x) →
      64 ^ a * (badΩ x τ).card ≤ 63 ^ a * T ^ K := by
    intro x τ hres hhalt
    let G := (goodPairs x τ).card
    have hG_le : G ≤ T := Finset.card_le_univ _
    have hm := hmaj x τ hres hhalt
    rw [← hT_eq] at hm
    let w : (Fin c → Bool) × Fin S → Nat := fun p =>
      if p ∈ goodPairs x τ then 7 else 9
    have hstep_sum : 8 * ∑ p : (Fin c → Bool) × Fin S, w p ≤ 63 * T := by
      have hsplit : ∑ p : (Fin c → Bool) × Fin S, w p =
          ∑ p : (Fin c → Bool) × Fin S, (if p ∈ goodPairs x τ then 7 else 0) +
          ∑ p : (Fin c → Bool) × Fin S, (if p ∈ goodPairs x τ then 0 else 9) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p ∈ goodPairs x τ <;> simp [w, hp]
      have h1 : ∑ p : (Fin c → Bool) × Fin S, (if p ∈ goodPairs x τ then 7 else 0) = 7 * G := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_univ_mem]
        change G * 7 = 7 * G
        ring
      have h2 : ∑ p : (Fin c → Bool) × Fin S, (if p ∈ goodPairs x τ then 0 else 9) =
          9 * (T - G) := by
        have hcomp : (goodPairs x τ)ᶜ.card = T - G := Finset.card_compl (goodPairs x τ)
        have heq_f : (fun p : (Fin c → Bool) × Fin S =>
            if p ∈ goodPairs x τ then (0 : Nat) else 9) =
            fun p => if p ∈ (goodPairs x τ)ᶜ then 9 else 0 := by
          funext p
          by_cases hp : p ∈ goodPairs x τ <;> simp [hp]
        rw [heq_f, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, smul_eq_mul,
          hcomp, Nat.mul_comm]
      rw [hsplit, h1, h2]
      have hmG : 9 * T ≤ 16 * G := hm
      omega
    have hsum_prod : ∑ ω : Ω, (∏ u : Fin K, w (ω u)) = (∑ p : (Fin c → Bool) × Fin S, w p) ^ K := by
      have hp := (Fintype.prod_sum fun (_ : Fin K) (p : (Fin c → Bool) × Fin S) => w p).symm
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp
    have hupper : 64 ^ a * ∑ ω : Ω, (∏ u : Fin K, w (ω u)) ≤ 63 ^ (2 * a) * T ^ K := by
      have h64 : (64 : Nat) = 8 ^ 2 := by norm_num
      have h8K : 64 ^ a = 8 ^ K := by
        calc 64 ^ a = (8 ^ 2) ^ a := by rw [h64]
          _ = 8 ^ (2 * a) := (pow_mul 8 2 a).symm
          _ = 8 ^ K := by rw [← hK_eq]
      rw [h8K, hsum_prod, ← mul_pow]
      calc (8 * ∑ p : (Fin c → Bool) × Fin S, w p) ^ K ≤ (63 * T) ^ K :=
            Nat.pow_le_pow_left hstep_sum K
        _ = 63 ^ (2 * a) * T ^ K := by rw [mul_pow, hK_eq]
    have hlower : 63 ^ a * (badΩ x τ).card ≤ ∑ ω : Ω, (∏ u : Fin K, w (ω u)) := by
      have hpt : ∀ ω ∈ badΩ x τ, 63 ^ a ≤ ∏ u : Fin K, w (ω u) := by
        intro ω hω
        rw [Finset.mem_filter] at hω
        set U := Finset.univ.filter fun u : Fin K => ω u ∈ goodPairs x τ
        have hg_le : U.card ≤ a := by omega
        have hpart : (Finset.univ : Finset (Fin K)) = U ∪ Uᶜ := (Finset.union_compl U).symm
        have hprod_split : ∏ u : Fin K, w (ω u) = 7 ^ U.card * 9 ^ (K - U.card) := by
          rw [hpart, Finset.prod_union disjoint_compl_right]
          have p1 : ∏ u ∈ U, w (ω u) = 7 ^ U.card := by
            have heq : ∀ u ∈ U, w (ω u) = 7 := fun u hu => by
              simp [w, (Finset.mem_filter.mp hu).2]
            rw [Finset.prod_congr rfl heq, Finset.prod_const]
          have p2 : ∏ u ∈ Uᶜ, w (ω u) = 9 ^ (K - U.card) := by
            have heq : ∀ u ∈ Uᶜ, w (ω u) = 9 := fun u hu => by
              have hnot : ω u ∉ goodPairs x τ := fun hmem =>
                (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmem⟩)
              simp [w, hnot]
            rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
          rw [p1, p2]
        rw [hprod_split]
        have h9 : 9 ^ (K - U.card) = 9 ^ a * 9 ^ (a - U.card) := by
          rw [← pow_add]; congr 1; omega
        have h7 : 7 ^ a = 7 ^ U.card * 7 ^ (a - U.card) := by
          rw [← pow_add]; congr 1; omega
        have h63 : 63 ^ a = 7 ^ a * 9 ^ a := by
          rw [show (63 : Nat) = 7 * 9 by norm_num, mul_pow]
        have hpow : 7 ^ (a - U.card) ≤ 9 ^ (a - U.card) := Nat.pow_le_pow_left (by omega) _
        rw [h63, h7, h9]
        calc (7 ^ U.card * 7 ^ (a - U.card)) * 9 ^ a
            = 7 ^ U.card * (9 ^ a * 7 ^ (a - U.card)) := by ring
          _ ≤ 7 ^ U.card * (9 ^ a * 9 ^ (a - U.card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
      calc
        63 ^ a * (badΩ x τ).card
            = ∑ _ω ∈ badΩ x τ, 63 ^ a := by
                rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ ω ∈ badΩ x τ, (∏ u : Fin K, w (ω u)) :=
              Finset.sum_le_sum fun ω hω => hpt ω hω
        _ ≤ ∑ ω : Ω, (∏ u : Fin K, w (ω u)) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hmul := Nat.mul_le_mul_left (64 ^ a) hlower
    have hchain : 63 ^ a * (64 ^ a * (badΩ x τ).card) ≤ 63 ^ a * (63 ^ a * T ^ K) := by
      calc 63 ^ a * (64 ^ a * (badΩ x τ).card)
          = 64 ^ a * (63 ^ a * (badΩ x τ).card) := by ring
        _ ≤ 64 ^ a * ∑ ω : Ω, (∏ u : Fin K, w (ω u)) := hmul
        _ ≤ 63 ^ (2 * a) * T ^ K := hupper
        _ = 63 ^ a * (63 ^ a * T ^ K) := by
            rw [two_mul, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by omega))
  let validPairs := (Finset.univ : Finset ((Fin n → Bool) × (Fin c → Bool))).filter
    fun p => RestoresOnHalt M (List.ofFn p.1) ∧ CanReachHalt M (List.ofFn p.1)
  let unionBad : Finset Ω := validPairs.biUnion fun p => badΩ p.1 p.2
  have hunion_le : 64 ^ a * unionBad.card ≤ 2 ^ (n + c) * (63 ^ a * T ^ K) := by
    have hsum_le : 64 ^ a * unionBad.card ≤ ∑ p ∈ validPairs, 64 ^ a * (badΩ p.1 p.2).card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
    refine le_trans hsum_le ?_
    calc
      ∑ p ∈ validPairs, 64 ^ a * (badΩ p.1 p.2).card
          ≤ ∑ _p ∈ validPairs, 63 ^ a * T ^ K :=
            Finset.sum_le_sum fun p hp =>
              hbad_bound p.1 p.2 (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
      _ = validPairs.card * (63 ^ a * T ^ K) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ (n + c) * (63 ^ a * T ^ K) := by
          have hvc : validPairs.card ≤ 2 ^ (n + c) := by
            calc validPairs.card
                ≤ (Finset.univ : Finset ((Fin n → Bool) × (Fin c → Bool))).card :=
                  Finset.card_le_univ _
              _ = 2 ^ n * 2 ^ c := by
                  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
              _ = 2 ^ (n + c) := (pow_add 2 n c).symm
          exact Nat.mul_le_mul_right _ hvc
  have hpow_strict : 2 ^ (n + c) * 63 ^ a < 64 ^ a := by
    have hpow_a : (2 * 63 ^ 50) ^ (n + c + 1) < (64 ^ 50) ^ (n + c + 1) :=
      Nat.pow_lt_pow_left sixtyfour_pow_fifty_gt (by omega)
    have h2 : 2 ^ (n + c) < 2 ^ (n + c + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hlhs : 2 ^ (n + c + 1) * 63 ^ a = (2 * 63 ^ 50) ^ (n + c + 1) := by
      rw [mul_pow, ← pow_mul]
    have hrhs : (64 ^ 50) ^ (n + c + 1) = 64 ^ a := by
      rw [← pow_mul]
    calc
      2 ^ (n + c) * 63 ^ a < 2 ^ (n + c + 1) * 63 ^ a :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by omega))
      _ = (2 * 63 ^ 50) ^ (n + c + 1) := hlhs
      _ < (64 ^ 50) ^ (n + c + 1) := hpow_a
      _ = 64 ^ a := hrhs
  have hT_K_pos : 0 < T ^ K := Nat.pow_pos hT_pos
  have hcard_lt : unionBad.card < (Finset.univ : Finset Ω).card := by
    have hcard_Omega : (Finset.univ : Finset Ω).card = T ^ K := by
      simp [Finset.card_univ, Ω, T, Fintype.card_fin]
    have hmul_lt : 64 ^ a * unionBad.card < 64 ^ a * (Finset.univ : Finset Ω).card := by
      calc 64 ^ a * unionBad.card ≤ 2 ^ (n + c) * (63 ^ a * T ^ K) := hunion_le
        _ = (2 ^ (n + c) * 63 ^ a) * T ^ K := by ring
        _ < 64 ^ a * T ^ K := Nat.mul_lt_mul_of_pos_right hpow_strict hT_K_pos
        _ = 64 ^ a * (Finset.univ : Finset Ω).card := by rw [hcard_Omega]
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨fun u => (ω u).1, fun u => hashFam (ω u).2, fun x hx hres hhalt τ => ?_⟩
  let xFin : Fin n → Bool := fun i => x[i.1]'(by rw [hx]; exact i.isLt)
  have hx_eq : List.ofFn xFin = x := by
    refine List.ext_getElem (by simp [hx]) fun i hi _ => by simp [xFin]
  rw [← hx_eq] at hres hhalt ⊢
  have hnot_bad : ω ∉ badΩ xFin τ := fun hmem =>
    hω (Finset.mem_biUnion.mpr ⟨(xFin, τ), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hres, hhalt⟩, hmem⟩)
  rw [Finset.mem_filter] at hnot_bad
  have hge := Nat.lt_of_not_ge fun hle => hnot_bad ⟨Finset.mem_univ ω, hle⟩
  simpa [goodPairs] using hge

/-- **Unconditional Discharge of `BKLS16.GoodPairPRGHypothesis` (`goodPairPRGHypothesis_uncond`):**
For every polynomial-bounded catalytic machine parameter `K_M`, setting `K_prg := 4 * K_M + 12`
and constructing Carter–Wegman prime `p > max (2 ^ (s + c)) (32 * B ^ 2)` with `B = 4 * 2 ^ s`,
`H = 8 * B ^ 2`, and `K = 100 * (n + c + 1)` unconditionally produces `(mask, hash)` seeds
with strictly majority `GoodPair` density for all `(x, τ)`. -/
theorem goodPairPRGHypothesis_uncond : GoodPairPRGHypothesis := by
  intro K_M
  refine ⟨4 * K_M + 12, fun n s c M hs hc => ?_⟩
  set B := 4 * 2 ^ s
  set K := 100 * (n + c + 1)
  set H := 8 * B ^ 2
  have hB_pos : 1 ≤ B := by dsimp only [B]; exact Nat.mul_pos (by omega) Nat.one_le_two_pow
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (2 ^ (s + c)) (32 * B ^ 2) + 1)
  have hp_card : 2 ^ (s + c) < p := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hp_ge
  have hp_B : 32 * B ^ 2 < p := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hp_ge
  let S := p * (p - 1)
  have hS_pos : 1 ≤ S := Nat.mul_pos hp_prime.pos (Nat.sub_pos_of_lt hp_prime.one_lt)
  let hashFam := cwHashFam s c B p hp_prime.one_lt.le hB_pos hp_card
  have hUniv := cwHashFam_hUniv s c B p hp_prime hB_pos hp_card hp_B
  have hmaj : ∀ (x : Fin n → Bool) (τ : Fin c → Bool),
      RestoresOnHalt M (List.ofFn x) → CanReachHalt M (List.ofFn x) →
      9 * (Fintype.card (Fin c → Bool) * S) ≤
        16 * ((Finset.univ : Finset ((Fin c → Bool) × Fin S)).filter fun p =>
          GoodPair M (List.ofFn x) τ p.1 xorCat (hashFam p.2) B).card := by
    intro x τ hres hhalt
    have hex := exists_good_pair_majority_bound M (List.ofFn x) τ xorCat
      ((xorCat_involutive τ).bijective) hS_pos hashFam
      (fun u v huv => by
        simpa [Fintype.card_fin] using hUniv u v huv)
      hres hhalt
    simpa [B, GoodPair] using hex
  obtain ⟨mask, hash, hgood⟩ :=
    chernoff_union_exists_good_seeds M hS_pos hashFam hmaj
  let n2 := n + 2
  have hn2 : 2 ≤ n2 := by omega
  have h2s : 2 ^ s ≤ n2 ^ (2 * K_M) := by
    have hlog : 2 ^ Nat.clog 2 n2 ≤ 2 * n2 := two_pow_clog_le_two_mul_nat (by omega)
    have h2n : 2 * n2 ≤ n2 ^ 2 := by nlinarith
    calc 2 ^ s ≤ 2 ^ (K_M * Nat.clog 2 n2) := Nat.pow_le_pow_right (by omega) hs
      _ = (2 ^ Nat.clog 2 n2) ^ K_M := by rw [mul_comm, pow_mul]
      _ ≤ (n2 ^ 2) ^ K_M := Nat.pow_le_pow_left (le_trans hlog h2n) K_M
      _ = n2 ^ (2 * K_M) := by rw [← pow_mul, mul_comm]
  have hB_bound : B ≤ n2 ^ (4 * K_M + 12) := by
    have h4 : 4 ≤ n2 ^ 2 := by nlinarith
    have hp : n2 ^ (2 * K_M + 2) ≤ n2 ^ (4 * K_M + 12) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc B = 4 * 2 ^ s := rfl
      _ ≤ n2 ^ 2 * n2 ^ (2 * K_M) := Nat.mul_le_mul h4 h2s
      _ = n2 ^ (2 * K_M + 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ n2 ^ (4 * K_M + 12) := hp
  have hH_bound : H ≤ n2 ^ (4 * K_M + 12) := by
    have hB_sub : B ≤ n2 ^ (2 * K_M + 2) := by
      have h4 : 4 ≤ n2 ^ 2 := by nlinarith
      calc B = 4 * 2 ^ s := rfl
        _ ≤ n2 ^ 2 * n2 ^ (2 * K_M) := Nat.mul_le_mul h4 h2s
        _ = n2 ^ (2 * K_M + 2) := by rw [← pow_add]; congr 1; ring
    have h8 : 8 ≤ n2 ^ 3 := by
      have : 2 ^ 3 ≤ n2 ^ 3 := Nat.pow_le_pow_left hn2 3
      omega
    have hp : n2 ^ (4 * K_M + 7) ≤ n2 ^ (4 * K_M + 12) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc H = 8 * B ^ 2 := rfl
      _ ≤ n2 ^ 3 * (n2 ^ (2 * K_M + 2)) ^ 2 :=
          Nat.mul_le_mul h8 (Nat.pow_le_pow_left hB_sub 2)
      _ = n2 ^ (4 * K_M + 7) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ n2 ^ (4 * K_M + 12) := hp
  have hK_bound : K ≤ n2 ^ (4 * K_M + 12) := by
    have h1 : 1 ≤ n2 ^ K_M := Nat.one_le_pow _ _ (by omega)
    have hc' : c ≤ n2 ^ K_M := hc
    have hnc : n + c + 1 ≤ n2 ^ (K_M + 2) := by
      have hsq : n2 + 1 ≤ n2 ^ 2 := by nlinarith
      calc n + c + 1 ≤ n2 + n2 ^ K_M := by dsimp only [n2]; omega
        _ ≤ n2 * n2 ^ K_M + n2 ^ K_M := Nat.add_le_add_right (by nlinarith) _
        _ = (n2 + 1) * n2 ^ K_M := by ring
        _ ≤ n2 ^ 2 * n2 ^ K_M := Nat.mul_le_mul_right _ hsq
        _ = n2 ^ (K_M + 2) := by rw [← pow_add]; congr 1; ring
    have h100 : 100 ≤ n2 ^ 7 := by
      have : 2 ^ 7 ≤ n2 ^ 7 := Nat.pow_le_pow_left hn2 7
      omega
    have hp : n2 ^ (K_M + 9) ≤ n2 ^ (4 * K_M + 12) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc K = 100 * (n + c + 1) := rfl
      _ ≤ n2 ^ 7 * n2 ^ (K_M + 2) := Nat.mul_le_mul h100 hnc
      _ = n2 ^ (K_M + 9) := by rw [← pow_add]; congr 1; ring
      _ ≤ n2 ^ (4 * K_M + 12) := hp
  exact ⟨B, K, H, mask, hash, hB_bound, hK_bound, hH_bound, hgood⟩

end ChernoffAndDischarge

/-! ## Section 3: Unconditional `KMPS '25` + `BKLS '16` Catalytic Bridge -/

section KMPS25AndBKLS16Bridge

/-- **Unconditional `CNL = co-CNL` via Discharged `GoodPairPRGHypothesis`:**
Specializes `bkls16_conditional_cnl_eq_cocnl` to the unconditionally proved
`goodPairPRGHypothesis_uncond`. -/
theorem bkls16_cnl_eq_cocnl_uncond (L : Lang) :
    InCNL L ↔ InCNL (fun x => ¬ L x) :=
  bkls16_conditional_cnl_eq_cocnl goodPairPRGHypothesis_uncond L

/-- **Unified Unconditional Catalytic Logspace Bridge (`BKLS '16` + `KMPS '25`):**
Unites the discharged `BKLS '16` `CNL = co-CNL` theorem and `ZPP` simulation with the
`KMPS '25` collapses (`InCL = InCUL = InCNL = InCPrL`, `CL = co-CNL`, `CPrL ⊆ ZPP`), while
keeping `CL ⊆ L` (`L = CL`) honestly open. -/
theorem catalytic_logspace_unconditional_master_bridge (L : Lang) :
    (InL L → InCL L) ∧
    (InCL L ↔ InCUL L) ∧
    (InCUL L ↔ InCNL L) ∧
    (InCNL L ↔ InCPrL L) ∧
    (InCL L ↔ InCPrL L) ∧
    (InCNL L ↔ InCNL (fun x => ¬ L x)) ∧
    (InCL L ↔ InCL (fun x => ¬ L x)) ∧
    (InCPrL L → InZPP L) ∧
    (InCNL L → InZPP L) := by
  have hc := kmps25_unconditional_catalytic_collapse L
  have hcnot := kmps25_unconditional_catalytic_collapse (fun x => ¬ L x)
  have hcnl := bkls16_cnl_eq_cocnl_uncond L
  refine ⟨l_subset_cl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hcnl, ?_,
    cprl_subset_zpp, bkls16_cnl_subset_zpp⟩
  exact hc.1.trans (hc.2.1.trans (hcnl.trans (hcnot.1.trans hcnot.2.1).symm))

end KMPS25AndBKLS16Bridge

/-! ## Section 4: `BinaryMachine`-Uniform `CNL`, Uniform `GoodPairPRG`, & `CNL/poly` Separation -/

section UniformCNLAndSeparation

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord)
open PNP.HeytingFPBinaryBridge (evalTransducer BMPolyTimeFn)

/-- Prefix-free unary binary-word encoding of `k : Nat` as `k` `true` bits followed by `false`. -/
def natUnaryBits (k : Nat) : Word :=
  List.replicate k true ++ [false]

/-- Recover `k` from `natUnaryBits k` by counting leading `true` bits. -/
def decodeNatUnary (w : Word) : Nat :=
  (w.takeWhile (· = true)).length

/-- Round-trip identity `decodeNatUnary (natUnaryBits k) = k` for unary length prefixes. -/
@[simp] theorem decodeNatUnary_natUnaryBits (k : Nat) :
    decodeNatUnary (natUnaryBits k) = k := by
  induction k with
  | zero => simp [natUnaryBits, decodeNatUnary]
  | succ k ih =>
      simp only [natUnaryBits, decodeNatUnary, List.replicate_succ, List.cons_append,
        List.takeWhile, decide_true, List.length_cons]
      exact congrArg Nat.succ ih

private def decodeWordListFuel : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, w =>
      if w.isEmpty then [] else fstWord w :: decodeWordListFuel fuel (sndWord w)

private def decodeStepList (s c : Nat) (w : Word) :
    List (Fin (2 ^ s) × (Fin c → Bool)) :=
  (decodeWordListFuel w.length w).filterMap fun cw =>
    let q := decodeNatUnary (fstWord cw)
    let τ := sndWord cw
    if hq : q < 2 ^ s then
      if hc : τ.length = c then
        some (⟨q, hq⟩, fun i => τ[i.1]'(by rw [hc]; exact i.isLt))
      else none
    else none

/-- Finite syntactic specification of a single uniform `BinaryMachine` catalytic family across
all input lengths `n`. -/
structure UniformCatSpec where
  -- Clean-space (`O(log n)`) and catalytic-space (`poly(n)`) degree bound.
  K : Nat
  -- Leading polynomial clock multiplier for `BinaryMachine` transitions.
  clockC : Nat
  -- Polynomial clock degree for `BinaryMachine` transitions.
  clockD : Nat
  -- Transducer computing clean-space count `s(n)` in unary.
  sProg : BinaryMachine.Program
  -- Transducer computing catalytic-space count `c(n)` in unary.
  cProg : BinaryMachine.Program
  -- Boolean decider checking whether clean state `q` halts at length `n`.
  haltProg : BinaryMachine.Program
  -- Boolean decider checking whether clean state `q` accepts at length `n`.
  accProg : BinaryMachine.Program
  -- Transducer computing step successor list on `(x, (q, τ))`.
  stepProg : BinaryMachine.Program

/-- Uniform clean-bit budget `s(n) ≤ U.K * Nat.clog 2 (n + 2)` decoded from `U.sProg`. -/
def UniformCatSpec.cleanBits (U : UniformCatSpec) (n : Nat) : Nat :=
  min (decodeNatUnary ((evalTransducer U.sProg (natUnaryBits n)
      (U.clockC * (n + 2) ^ U.clockD)).getD []))
    (U.K * Nat.clog 2 (n + 2))

/-- Uniform catalytic-bit budget `c(n) ≤ (n + 2) ^ U.K` decoded from `U.cProg`. -/
def UniformCatSpec.catBits (U : UniformCatSpec) (n : Nat) : Nat :=
  min (decodeNatUnary ((evalTransducer U.cProg (natUnaryBits n)
      (U.clockC * (n + 2) ^ U.clockD)).getD []))
    ((n + 2) ^ U.K)

/-- Concrete `BitCatNDMachine` at length `n` induced deterministically by `U`. -/
def UniformCatSpec.toMachine (U : UniformCatSpec) (n : Nat) :
    BitCatNDMachine (U.cleanBits n) (U.catBits n) Word where
  start := ⟨0, Nat.one_le_two_pow⟩
  halted q :=
    let w := pairWord (natUnaryBits n) (natUnaryBits q.1)
    (BinaryMachine.evaluate U.haltProg w (U.clockC * (w.length + 1) ^ U.clockD)).getD false
  accept q :=
    let w := pairWord (natUnaryBits n) (natUnaryBits q.1)
    (BinaryMachine.evaluate U.accProg w (U.clockC * (w.length + 1) ^ U.clockD)).getD false
  step x cfg :=
    let w := pairWord x (pairWord (natUnaryBits cfg.1.1) (List.ofFn cfg.2))
    decodeStepList (U.cleanBits n) (U.catBits n)
      ((evalTransducer U.stepProg w (U.clockC * (w.length + 1) ^ U.clockD)).getD [])

/-- **Certified Clocked Uniform Catalytic Nondeterministic Logspace Machine (`UniformBitCatNDMachine`):**
Pairs a syntactic `UniformCatSpec` with explicit `BinaryMachine` termination and space bounds. -/
structure UniformBitCatNDMachine where
  -- Underlying uniform syntactic specification.
  spec : UniformCatSpec
  -- `sProg` halts within polynomial budget and stays within `O(log n)`.
  s_valid : ∀ n : Nat, ∃ w : Word,
    evalTransducer spec.sProg (natUnaryBits n) (spec.clockC * (n + 2) ^ spec.clockD) = some w ∧
    decodeNatUnary w ≤ spec.K * Nat.clog 2 (n + 2)
  -- `cProg` halts within polynomial budget and stays within `poly(n)`.
  c_valid : ∀ n : Nat, ∃ w : Word,
    evalTransducer spec.cProg (natUnaryBits n) (spec.clockC * (n + 2) ^ spec.clockD) = some w ∧
    decodeNatUnary w ≤ (n + 2) ^ spec.K
  -- `haltProg` halts on every clean state `q` within polynomial clock.
  halt_valid : ∀ n : Nat, ∀ q : Fin (2 ^ spec.cleanBits n),
    ∃ b : Bool,
      let w := pairWord (natUnaryBits n) (natUnaryBits q.1)
      BinaryMachine.evaluate spec.haltProg w (spec.clockC * (w.length + 1) ^ spec.clockD) = some b
  -- `accProg` halts on every clean state `q` within polynomial clock.
  acc_valid : ∀ n : Nat, ∀ q : Fin (2 ^ spec.cleanBits n),
    ∃ b : Bool,
      let w := pairWord (natUnaryBits n) (natUnaryBits q.1)
      BinaryMachine.evaluate spec.accProg w (spec.clockC * (w.length + 1) ^ spec.clockD) = some b
  -- `stepProg` halts on every valid input/configuration within polynomial clock.
  step_valid : ∀ n : Nat, ∀ x : Word, x.length = n →
    ∀ cfg : Fin (2 ^ spec.cleanBits n) × (Fin (spec.catBits n) → Bool),
      ∃ w : Word,
        let inp := pairWord x (pairWord (natUnaryBits cfg.1.1) (List.ofFn cfg.2))
        evalTransducer spec.stepProg inp (spec.clockC * (inp.length + 1) ^ spec.clockD) = some w

/-- **Uniform Catalytic Nondeterministic Logspace (`UniformInCNL`):**
Requires a single clocked `UniformBitCatNDMachine` witnessing `RestoresOnHalt`, `CanReachHalt`,
and exact catalytic acceptance uniformly across all input lengths `n`. -/
def UniformInCNL (L : Lang) : Prop :=
  ∃ U : UniformBitCatNDMachine, ∀ n : Nat, ∀ x : Word, x.length = n →
    let M := U.spec.toMachine n
    RestoresOnHalt M x ∧
    CanReachHalt M x ∧
    (L x → ∀ τ : Fin (U.spec.catBits n) → Bool,
      ∃ q, M.halted q = true ∧ M.accept q = true ∧ Reach M x (M.start, τ) (q, τ)) ∧
    (¬ L x → ∀ (τ : Fin (U.spec.catBits n) → Bool) q τ',
      M.halted q = true → Reach M x (M.start, τ) (q, τ') → M.accept q = false)

/-- **Uniformity Embedding `UniformInCNL ⊆ InCNL`:**
Every uniformly decided catalytic language also lies in non-uniform `InCNL`. -/
theorem uniformInCNL_subset_inCNL {L : Lang} (hL : UniformInCNL L) : InCNL L := by
  obtain ⟨U, hU⟩ := hL
  exact ⟨U.spec.K, fun n => ⟨U.spec.cleanBits n, U.spec.catBits n, U.spec.toMachine n,
    min_le_right _ _, min_le_right _ _, hU n⟩⟩

open Classical in
/-- **Explicit Uniform `GoodPairPRG` Derandomization Hypothesis (`UniformGoodPairPRGHypothesis`):**
Unlike non-uniform `GoodPairPRGHypothesis` (discharged unconditionally above by `goodPairPRGHypothesis_uncond`),
the uniform version requires explicit polynomial-time `BinaryMachine` (`BMPolyTimeFn`) generators
for the good-pair mask/hash seed family over every uniform catalytic machine parameter `K_M`. -/
def UniformGoodPairPRGHypothesis : Prop :=
  ∀ K_M : Nat, ∃ (K_prg : Nat)
    (genMask : Word → Word) (genHash : Word → Word),
    BMPolyTimeFn genMask ∧ BMPolyTimeFn genHash ∧
    ∀ (n s c : Nat) (M : BitCatNDMachine s c Word),
      s ≤ K_M * Nat.clog 2 (n + 2) → c ≤ (n + 2) ^ K_M →
      ∃ (B K H : Nat) (mask : Fin K → Fin c → Bool)
        (hash : Fin K → Fin (2 ^ s) × (Fin c → Bool) → Fin H),
        B ≤ (n + 2) ^ K_prg ∧ K ≤ (n + 2) ^ K_prg ∧ H ≤ (n + 2) ^ K_prg ∧
        (∀ u : Fin K,
          List.take c (genMask (pairWord (natUnaryBits n) (natUnaryBits u.1))) =
            List.ofFn (mask u)) ∧
        (∀ (u : Fin K) (q : Fin (2 ^ s)) (τ : Fin c → Bool),
          decodeNatUnary
            (genHash (pairWord (natUnaryBits n)
              (pairWord (natUnaryBits u.1) (pairWord (natUnaryBits q.1) (List.ofFn τ))))) =
            (hash u (q, τ)).1) ∧
        ∀ x : Word, x.length = n →
          RestoresOnHalt M x → CanReachHalt M x →
          ∀ τ : Fin c → Bool,
            K < 2 * (Finset.univ.filter fun u : Fin K =>
              GoodPair M x τ (mask u) xorCat (hash u) B).card

private def specTuple (U : UniformCatSpec) :
    Nat × Nat × Nat × BinaryMachine.Program × BinaryMachine.Program ×
      BinaryMachine.Program × BinaryMachine.Program × BinaryMachine.Program :=
  (U.K, U.clockC, U.clockD, U.sProg, U.cProg, U.haltProg, U.accProg, U.stepProg)

private def ofSpecTuple
    (t : Nat × Nat × Nat × BinaryMachine.Program × BinaryMachine.Program ×
      BinaryMachine.Program × BinaryMachine.Program × BinaryMachine.Program) :
    UniformCatSpec :=
  { K := t.1
    clockC := t.2.1
    clockD := t.2.2.1
    sProg := t.2.2.2.1
    cProg := t.2.2.2.2.1
    haltProg := t.2.2.2.2.2.1
    accProg := t.2.2.2.2.2.2.1
    stepProg := t.2.2.2.2.2.2.2 }

private theorem ofSpecTuple_specTuple (U : UniformCatSpec) :
    ofSpecTuple (specTuple U) = U := rfl

private def defaultSpecTuple :
    Nat × Nat × Nat × BinaryMachine.Program × BinaryMachine.Program ×
      BinaryMachine.Program × BinaryMachine.Program × BinaryMachine.Program :=
  (0, 0, 0, [], [], [], [], [])

private def encodeCatSpec (U : UniformCatSpec) : Nat :=
  Encodable.encode (specTuple U)

private def decodeCatSpec (code : Nat) : UniformCatSpec :=
  ofSpecTuple ((Encodable.decode code).getD defaultSpecTuple)

@[simp] private theorem decodeCatSpec_encode (U : UniformCatSpec) :
    decodeCatSpec (encodeCatSpec U) = U := by
  rw [decodeCatSpec, encodeCatSpec, Encodable.encodek, Option.getD_some, ofSpecTuple_specTuple]

private def iterReachList {α : Type} (succ : α → List α) (init : α) : Nat → List α
  | 0 => [init]
  | k + 1 =>
      let prev := iterReachList succ init k
      prev ++ prev.flatMap succ

private theorem mem_iterReachList_self {α : Type} (succ : α → List α) (init : α) (k : Nat) :
    init ∈ iterReachList succ init k := by
  induction k with
  | zero => exact List.mem_cons_self
  | succ k ih => exact List.mem_append_left _ ih

private theorem mem_iterReachList_mono {α : Type} (succ : α → List α) (init : α)
    {a b : Nat} (hab : a ≤ b) {w : α} (hw : w ∈ iterReachList succ init a) :
    w ∈ iterReachList succ init b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact hw
  | succ d ih =>
      rw [← Nat.add_assoc]
      exact List.mem_append_left _ (ih (by omega))

private theorem iterReachList_sound {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp)
    (x : Inp) (init : Clean × Cat) :
    ∀ k w, w ∈ iterReachList (M.step x) init k → Reach M x init w
  | 0, w, hw => by
      simp only [iterReachList, List.mem_singleton] at hw
      rw [hw]
      exact reach_refl M x init
  | k + 1, w, hw => by
      dsimp only [iterReachList] at hw
      rcases List.mem_append.mp hw with hprev | hstep
      · exact iterReachList_sound M x init k w hprev
      · rcases List.mem_flatMap.mp hstep with ⟨v, hv, hvw⟩
        exact reach_trans (iterReachList_sound M x init k v hv) (reach_of_mem_step hvw)

private theorem reachStep_le_mem_iterReachList {Clean Cat Inp : Type}
    (M : CatNDMachine Clean Cat Inp) (x : Inp) (init : Clean × Cat) :
    ∀ {k : Nat} {w : Clean × Cat}, ReachStep M x k init w →
      w ∈ iterReachList (M.step x) init k
  | 0, w, h => by
      cases h
      exact List.mem_cons_self
  | k + 1, w, h => by
      cases h with
      | @step _ _ v _ hkv hvw =>
          dsimp only [iterReachList]
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨v, reachStep_le_mem_iterReachList M x init hkv, hvw⟩)

private def isCatPath {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp) (x : Inp) :
    Clean × Cat → List (Clean × Cat) → Prop
  | _, [] => True
  | a, b :: rest => b ∈ M.step x a ∧ isCatPath M x b rest

private def catPathEnd {α : Type} (a : α) : List α → α
  | [] => a
  | b :: rest => catPathEnd b rest

private theorem isCatPath_append {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp) (x : Inp)
    (w : Clean × Cat) :
    ∀ (a : Clean × Cat) (ps : List (Clean × Cat)),
      isCatPath M x a ps → w ∈ M.step x (catPathEnd a ps) →
      isCatPath M x a (ps ++ [w]) ∧ catPathEnd a (ps ++ [w]) = w
  | a, [], _, hw => ⟨⟨hw, trivial⟩, rfl⟩
  | a, b :: rest, hp, hw => by
      have ih := isCatPath_append M x w b rest hp.2 hw
      exact ⟨⟨hp.1, ih.1⟩, ih.2⟩

private theorem reachStep_of_isCatPath {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp) (x : Inp) :
    ∀ (ps : List (Clean × Cat)) (a : Clean × Cat),
      isCatPath M x a ps → ReachStep M x ps.length a (catPathEnd a ps)
  | [], a, _ => ReachStep.refl a
  | b :: rest, a, hp => by
      have ih := reachStep_of_isCatPath M x rest b hp.2
      have h1 : ReachStep M x 1 a b := ReachStep.step (ReachStep.refl a) hp.1
      have hadd := reachStep_add h1 ih
      simpa [catPathEnd, List.length_cons, Nat.add_comm] using hadd

private theorem truncateCatPath {Clean Cat Inp : Type} [DecidableEq (Clean × Cat)]
    (M : CatNDMachine Clean Cat Inp) (x : Inp) (w : Clean × Cat) :
    ∀ (a : Clean × Cat) (ps : List (Clean × Cat)),
      isCatPath M x a ps → w ∈ a :: ps →
      ∃ ps' : List (Clean × Cat),
        List.Sublist ps' ps ∧ isCatPath M x a ps' ∧ catPathEnd a ps' = w
  | a, [], _, hw => by
      simp only [List.mem_singleton] at hw
      exact ⟨[], List.nil_sublist _, trivial, hw.symm⟩
  | a, b :: rest, hp, hw => by
      by_cases hwa : w = a
      · exact ⟨[], List.nil_sublist _, trivial, hwa.symm⟩
      · have hw' : w ∈ b :: rest := by
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact absurd rfl hwa
          · exact hmem
        obtain ⟨ps', hsub, hpath', hend'⟩ := truncateCatPath M x w b rest hp.2 hw'
        exact ⟨b :: ps', hsub.cons_cons b, ⟨hp.1, hpath'⟩, hend'⟩

private theorem reachStep_exists_nodup {Clean Cat Inp : Type} [DecidableEq (Clean × Cat)]
    (M : CatNDMachine Clean Cat Inp) (x : Inp) (init : Clean × Cat) :
    ∀ {k : Nat} {tgt : Clean × Cat}, ReachStep M x k init tgt →
      ∃ ps : List (Clean × Cat),
        (init :: ps).Nodup ∧ isCatPath M x init ps ∧ catPathEnd init ps = tgt
  | 0, tgt, h => by
      cases h
      exact ⟨[], List.nodup_singleton _, trivial, rfl⟩
  | k + 1, tgt, h => by
      cases h with
      | @step _ _ v _ hkv hvw =>
          obtain ⟨ps, hnd, hpath, rfl⟩ := reachStep_exists_nodup M x init hkv
          by_cases hmem : tgt ∈ init :: ps
          · obtain ⟨ps', hsub, hpath', hend'⟩ := truncateCatPath M x tgt init ps hpath hmem
            have hnd' : (init :: ps').Nodup :=
              hnd.sublist (List.Sublist.cons_cons init hsub)
            exact ⟨ps', hnd', hpath', hend'⟩
          · have hnd' : (init :: (ps ++ [tgt])).Nodup := by
              have hnot_init : tgt ≠ init := fun h => hmem (h ▸ List.mem_cons_self)
              have hnot_ps : tgt ∉ ps := fun h => hmem (List.mem_cons_of_mem _ h)
              rw [← List.cons_append, List.nodup_append]
              refine ⟨hnd, List.nodup_singleton tgt, fun z hz1 z' hz2 => ?_⟩
              intro hzz
              subst hzz
              rw [List.mem_singleton] at hz2
              subst hz2
              rcases List.mem_cons.mp hz1 with rfl | hzps
              · exact hnot_init rfl
              · exact hnot_ps hzps
            have happ := isCatPath_append M x tgt init ps hpath hvw
            exact ⟨ps ++ [tgt], hnd', happ.1, happ.2⟩

private theorem reach_le_card_iterReachList {Clean Cat Inp : Type}
    [Fintype (Clean × Cat)] [DecidableEq (Clean × Cat)]
    (M : CatNDMachine Clean Cat Inp) (x : Inp) (init tgt : Clean × Cat)
    (hreach : Reach M x init tgt) :
    tgt ∈ iterReachList (M.step x) init (Fintype.card (Clean × Cat)) := by
  obtain ⟨k, hk⟩ := hreach
  obtain ⟨ps, hnd, hpath, hend⟩ := reachStep_exists_nodup M x init hk
  have hle : (init :: ps).length ≤ Fintype.card (Clean × Cat) := hnd.length_le_card
  have hps_le : ps.length ≤ Fintype.card (Clean × Cat) := by
    simp only [List.length_cons] at hle
    omega
  have hr : ReachStep M x ps.length init tgt := hend ▸ reachStep_of_isCatPath M x ps init hpath
  exact mem_iterReachList_mono _ _ hps_le (reachStep_le_mem_iterReachList M x init hr)

private noncomputable def uniformAcceptsSpec (U : UniformCatSpec) (n : Nat) : Bool :=
  let s := U.cleanBits n
  let c := U.catBits n
  let M := U.toMachine n
  let x := List.replicate n false
  let τ0 : Fin c → Bool := fun _ => false
  (iterReachList (M.step x) (M.start, τ0) (2 ^ s * 2 ^ c)).any fun w =>
    M.halted w.1 && M.accept w.1

private theorem uniformAcceptsSpec_iff (U : UniformCatSpec) (n : Nat) :
    uniformAcceptsSpec U n = true ↔
      ∃ q : Fin (2 ^ U.cleanBits n), ∃ τ' : Fin (U.catBits n) → Bool,
        (U.toMachine n).halted q = true ∧ (U.toMachine n).accept q = true ∧
        Reach (U.toMachine n) (List.replicate n false) ((U.toMachine n).start, fun _ => false) (q, τ') := by
  classical
  dsimp only [uniformAcceptsSpec]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hbool⟩
    rw [Bool.and_eq_true] at hbool
    exact ⟨w.1, w.2, hbool.1, hbool.2, iterReachList_sound (U.toMachine n) _ _ _ _ hw⟩
  · rintro ⟨q, τ', hhalt, hacc, hreach⟩
    have hcard : Fintype.card (Fin (2 ^ U.cleanBits n) × (Fin (U.catBits n) → Bool)) =
        2 ^ U.cleanBits n * 2 ^ U.catBits n := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have hmem := reach_le_card_iterReachList (U.toMachine n) (List.replicate n false)
      ((U.toMachine n).start, fun _ => false) (q, τ') hreach
    rw [hcard] at hmem
    exact ⟨(q, τ'), hmem, by simp [hhalt, hacc]⟩

/-- **Explicit Diagonal Unary Language Separating Non-Uniform `InCNL` (`CNL/poly`) from
`UniformInCNL`:**
On inputs of length `n`, `diagUnaryLang x` accepts iff the decoded `n`-th uniform catalytic
specification rejects `List.replicate n false` starting from all-`false` catalytic tape. -/
noncomputable def diagUnaryLang : Lang :=
  fun x => uniformAcceptsSpec (decodeCatSpec x.length) x.length = false

/-- **`diagUnaryLang ∈ InCNL` (`CNL/poly`):**
Because non-uniform `InCNL` picks an unrestricted `BitCatNDMachine` per input length `n`, a
trivial zero-clean, zero-catalytic halting machine decides `diagUnaryLang`. -/
theorem diagUnaryLang_inCNL : InCNL diagUnaryLang := by
  refine ⟨0, fun n => ⟨0, 0,
    { step := fun _ _ => []
      start := ⟨0, by simp⟩
      halted := fun _ => true
      accept := fun _ => !(uniformAcceptsSpec (decodeCatSpec n) n) },
    by simp, by simp, fun x hx => ?_⟩⟩
  have hτ : ∀ τ₁ τ₂ : Fin 0 → Bool, τ₁ = τ₂ := fun _ _ => funext fun i => Fin.elim0 i
  refine ⟨fun τ q τ' _ _ => hτ τ' τ,
    fun _ u _ => ⟨u.1, u.2, rfl, 0, ReachStep.refl u⟩, ?_, ?_⟩
  · intro hL τ
    have hf : uniformAcceptsSpec (decodeCatSpec n) n = false := by
      simpa [diagUnaryLang, hx] using hL
    refine ⟨⟨0, by simp⟩, rfl, ?_, reach_refl _ _ _⟩
    simp [hf]
  · intro hnL τ q τ' _ _
    have ht : uniformAcceptsSpec (decodeCatSpec n) n = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      apply hnL
      simpa [diagUnaryLang, hx] using hf'
    simp [ht]

/-- **`diagUnaryLang ∉ UniformInCNL`:**
No uniform `UniformBitCatNDMachine` decides `diagUnaryLang`, because its own code
`n = encodeCatSpec U.spec` forces a contradiction on `List.replicate n false`. -/
theorem diagUnaryLang_not_uniformInCNL : ¬ UniformInCNL diagUnaryLang := by
  rintro ⟨U, hDec⟩
  set n := encodeCatSpec U.spec
  let x0 : Word := List.replicate n false
  have hx0 : x0.length = n := List.length_replicate
  obtain ⟨_, _, hpos, hneg⟩ := hDec n x0 hx0
  have hd : decodeCatSpec n = U.spec := decodeCatSpec_encode U.spec
  cases hacc : uniformAcceptsSpec U.spec n
  · have hL : diagUnaryLang x0 := by
      dsimp only [diagUnaryLang]
      rw [hx0, hd, hacc]
    obtain ⟨q, hhalt, hq_acc, hreach⟩ := hpos hL (fun _ => false)
    have ht := (uniformAcceptsSpec_iff U.spec n).mpr ⟨q, fun _ => false, hhalt, hq_acc, hreach⟩
    rw [hacc] at ht
    cases ht
  · have hnL : ¬ diagUnaryLang x0 := by
      dsimp only [diagUnaryLang]
      rw [hx0, hd, hacc]
      simp
    obtain ⟨q, τ', hhalt, hq_acc, hreach⟩ := (uniformAcceptsSpec_iff U.spec n).mp hacc
    have hf := hneg hnL (fun _ => false) q τ' hhalt hreach
    rw [hq_acc] at hf
    cases hf

/-- **Strict Non-Uniform vs Uniform Separation (`CNL` vs `CNL/poly`):**
Packages `UniformInCNL ⊆ InCNL` together with the explicit unary witness `diagUnaryLang`
showing `InCNL diagUnaryLang ∧ ¬ UniformInCNL diagUnaryLang`. -/
theorem uniform_vs_nonuniform_cnl_separation :
    (∀ L : Lang, UniformInCNL L → InCNL L) ∧
    (∃ L : Lang, InCNL L ∧ ¬ UniformInCNL L) :=
  ⟨fun _ h => uniformInCNL_subset_inCNL h, ⟨diagUnaryLang, diagUnaryLang_inCNL, diagUnaryLang_not_uniformInCNL⟩⟩

end UniformCNLAndSeparation

end PNP.GoodPairPRGBKLSDischarge

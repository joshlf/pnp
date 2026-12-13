/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Knop18BestPartitionCore
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Shift and Segerlind `GF(2^t)` Best-Partition Lifting (`TR18-177` §3)

This module formalizes the two best-partition lifting transforms from Alexander Knop,
*The Diptych of Communication Complexity Classes in the Best-partition Model and the
Fixed-partition Model* (`https://eccc.weizmann.ac.il/report/2018/177/`, `§3`), together with
exact threshold and obstruction witnesses:

1. **Binary Encodings, General Injective Restrictions, & Pullback Transport (`Section 1`):**
   - Binary bit encodings `bitsToNat` / `natToBits` with `bitsToNat_lt`, `bitsToNat_natToBits`,
     and `natToBits_bitsToNat`.
   - `lowerBound_injective_restrict`: extends `Remark 2.1` (`remark_2_1_subseq_restrict`) from
     strictly monotone subsequences to arbitrary injective embeddings `ι : Fin k → Fin n` for every
     `LowerBoundCommMeasure`.
   - `SupportsPullback`: general two-party preprocessing invariance, proved uniformly for all 18
     `FormalCommMeasure` instances from `Knop18BestPartitionCore` (`detCommMeasure` through
     `uppMeasure`) as well as `sbpMeasure`.
2. **Shift Transform `S_+` (`Section 2`, `TR18-177` §3.1):**
   - Defines `shiftFn`, `shiftFamily`, `rotatePartition`, `extendBalancedPartition`,
     `shiftBasePartition`, and `IsEasilyPaddable`.
   - Proves `Remark 3.1`, `Lemma 3.3`, `Lemma 3.4`, and `Theorem 3.2` (`n ≥ 24`, guaranteeing
     simultaneously `|A(σ)| ≥ n / 8` and `|B(σ)| ≥ n / 8` under any balanced partition `Π`).
   - Proves threshold tightness at `N₀ = 24` (`n = 17, 23` counterexamples to the Knop
     `⌊n/2⌋ - ⌈log₂ n⌉` relaxation, holding for all `n ≥ 24`, plus the unrelaxed `n = 11` witness),
     proves `Theorem 3.5` for every `FormalCommMeasure`, and formalizes the periodic-partition
     `P_op` obstruction (`shift_periodic_pair_cc_le`) showing why single-shift `S_+` fails on
     fixed-pair coordinate functions unless `IsEasilyPaddable` holds.
3. **Segerlind `GF(2^t)` Affine Transform `S_{⊕}` (`Section 3`, `TR18-177` §3.2):**
   - Defines `segerlindFn`, `segerlindFamily`, and `xorCompose` over `GaloisField 2 t`.
   - Proves `Lemma 3.8` (exact affine covariance `|Γ|(|Γ| - q) / (q²(q - 1)) ≤ 0`), `Lemma 3.9`
     (discrete Chebyshev bound in `ℚ`), `Lemma 3.10` (`|Γ_b| ≥ 2^{t - 2}` for `t ≥ 6`), and
     `Lemma 3.7` (`t ≥ 6`, `k ≥ 100n`, `nk ≤ 2^t` hitting both Alice and Bob in every bucket).
   - Proves `Theorem 3.6` (lower-bound lifting from ANY partition `Π₀` to every balanced partition
     `Π` for every `LowerBoundCommMeasure`) and `Theorem 3.11` (upper-bound lifting from `f ∘ ⊕_2`
     to `S_{⊕}(f)` at additive cost `+ 2t = + 2⌈log₂(nk)⌉`).
-/

set_option autoImplicit false

namespace PNP.Knop18ShiftAndSegerlindLifting

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore
open PNP.Knop18BestPartitionCore

/-! ## Section 1: Binary Encodings, Injective Restrictions, & Pullback Transport -/

section EncodingsAndRestrictions

/-- Upper bound `Nat.clog b x ≤ Nat.log b x + 1` for every base `1 < b`. -/
theorem nat_clog_le_log_add_one (b x : Nat) (hb : 1 < b) :
    Nat.clog b x ≤ Nat.log b x + 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (Nat.clog_le_iff_le_pow hb).mpr (Nat.le_of_lt (Nat.lt_pow_succ_log_self hb x))

/-- Decode an `ℓ`-bit vector `b : Fin ℓ → Bool` as a natural number `∑ j < ℓ, b_j · 2^j`. -/
def bitsToNat (l : Nat) (b : Fin l → Bool) : Nat :=
  ∑ j : Fin l, if b j then 2 ^ j.val else 0

/-- Every `ℓ`-bit vector decodes strictly below `2 ^ ℓ`. -/
theorem bitsToNat_lt : ∀ (l : Nat) (b : Fin l → Bool), bitsToNat l b < 2 ^ l
  | 0, _ => by simp [bitsToNat]
  | l + 1, b => by
      have ih := bitsToNat_lt l (fun j => b j.castSucc)
      have hsum : bitsToNat (l + 1) b =
          bitsToNat l (fun j => b j.castSucc) +
            if b (Fin.last l) then 2 ^ l else 0 := by
        dsimp only [bitsToNat]
        rw [Fin.sum_univ_castSucc]
        simp
      have hlast : (if b (Fin.last l) then 2 ^ l else 0) ≤ 2 ^ l := by
        cases b (Fin.last l) <;> simp
      have hpow : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [Nat.pow_succ]; omega
      omega

/-- Encode a natural number `x` into `ℓ` little-endian Boolean bits. -/
def natToBits (l x : Nat) : Fin l → Bool :=
  fun j => decide ((x / 2 ^ j.val) % 2 = 1)

/-- Roundtrip identity `bitsToNat ℓ (natToBits ℓ x) = x` whenever `x < 2 ^ ℓ`. -/
theorem bitsToNat_natToBits :
    ∀ (l x : Nat), x < 2 ^ l → bitsToNat l (natToBits l x) = x
  | 0, x, hx => by simp at hx; subst hx; simp [bitsToNat]
  | l + 1, x, hx => by
      let r : Nat := x % 2 ^ l
      let q : Nat := x / 2 ^ l
      have hpow_pos : 0 < 2 ^ l := Nat.pow_pos (by decide : 0 < 2)
      have hr_lt : r < 2 ^ l := Nat.mod_lt x hpow_pos
      have hx_eq : x = r + 2 ^ l * q := (Nat.mod_add_div x (2 ^ l)).symm
      have hpow_succ : 2 ^ (l + 1) = 2 ^ l * 2 := by rw [Nat.pow_succ]
      have hq_le : q ≤ 1 := by
        dsimp only [q]
        have hlt2 : x / 2 ^ l < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hsub : ∀ j : Fin l, natToBits (l + 1) x j.castSucc = natToBits l r j := by
        intro j
        dsimp only [natToBits]
        have hj : j.val < l := j.isLt
        have hdiv_pow : 2 ^ l = 2 ^ j.val * (2 * 2 ^ (l - j.val - 1)) := by
          have hpow1 : 2 ^ l = 2 ^ j.val * 2 ^ (l - j.val) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
          have hpow2 : 2 ^ (l - j.val) = 2 * 2 ^ (l - j.val - 1) := by
            have hpos : 1 ≤ l - j.val := by omega
            calc 2 ^ (l - j.val) = 2 ^ (l - j.val - 1 + 1) := by congr 1; omega
              _ = 2 ^ (l - j.val - 1) * 2 := Nat.pow_succ _ _
              _ = 2 * 2 ^ (l - j.val - 1) := Nat.mul_comm _ _
          rw [hpow1, hpow2]
        have hpowj_pos : 0 < 2 ^ j.val := Nat.pow_pos (by decide : 0 < 2)
        have hx_split : x = r + 2 ^ j.val * (2 * (2 ^ (l - j.val - 1) * q)) := by
          calc x = r + 2 ^ l * q := hx_eq
            _ = r + (2 ^ j.val * (2 * 2 ^ (l - j.val - 1))) * q := by rw [hdiv_pow]
            _ = r + 2 ^ j.val * (2 * (2 ^ (l - j.val - 1) * q)) := by ring
        have hdiv_eq : x / 2 ^ j.val = r / 2 ^ j.val + 2 * (2 ^ (l - j.val - 1) * q) := by
          conv_lhs => rw [hx_split]
          exact Nat.add_mul_div_left r _ hpowj_pos
        simp only [Fin.val_castSucc, hdiv_eq]
        have hmod : (r / 2 ^ j.val + 2 * (2 ^ (l - j.val - 1) * q)) % 2 = (r / 2 ^ j.val) % 2 := by
          omega
        simp only [hmod]
      have ih := bitsToNat_natToBits l r hr_lt
      have hhead : bitsToNat l (fun j => natToBits (l + 1) x j.castSucc) = r := by
        calc bitsToNat l (fun j => natToBits (l + 1) x j.castSucc)
            = bitsToNat l (natToBits l r) := by
                dsimp only [bitsToNat]; congr 1; ext j; simp only [hsub j]
          _ = r := ih
      have htail : (if natToBits (l + 1) x (Fin.last l) then 2 ^ l else 0) = 2 ^ l * q := by
        dsimp only [natToBits]
        simp only [Fin.val_last]
        change (if decide (q % 2 = 1) then 2 ^ l else 0) = 2 ^ l * q
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with hq0 | hq1
        · simp [hq0]
        · simp [hq1]
      dsimp only [bitsToNat]
      rw [Fin.sum_univ_castSucc]
      change bitsToNat l (fun j => natToBits (l + 1) x j.castSucc) +
          (if natToBits (l + 1) x (Fin.last l) then 2 ^ l else 0) = x
      rw [hhead, htail]
      exact hx_eq.symm

/-- Inverse roundtrip identity `natToBits ℓ (bitsToNat ℓ b) = b`. -/
theorem natToBits_bitsToNat :
    ∀ (l : Nat) (b : Fin l → Bool), natToBits l (bitsToNat l b) = b
  | 0, _ => by funext j; exact Fin.elim0 j
  | l + 1, b => by
      let b0 : Fin l → Bool := fun j => b j.castSucc
      let r : Nat := bitsToNat l b0
      let q : Nat := if b (Fin.last l) then 1 else 0
      have hr_lt : r < 2 ^ l := bitsToNat_lt l b0
      have hpow_pos : 0 < 2 ^ l := Nat.pow_pos (by decide : 0 < 2)
      have hsum : bitsToNat (l + 1) b = r + 2 ^ l * q := by
        dsimp only [bitsToNat, r, q, b0]
        rw [Fin.sum_univ_castSucc]
        cases b (Fin.last l) <;> simp
      have ih := natToBits_bitsToNat l b0
      funext j
      by_cases hj : j.val < l
      · have hj_eq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
        rw [hj_eq]
        dsimp only [natToBits]
        have hdiv_pow : 2 ^ l = 2 ^ j.val * (2 * 2 ^ (l - j.val - 1)) := by
          have hpow1 : 2 ^ l = 2 ^ j.val * 2 ^ (l - j.val) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
          have hpow2 : 2 ^ (l - j.val) = 2 * 2 ^ (l - j.val - 1) := by
            calc 2 ^ (l - j.val) = 2 ^ (l - j.val - 1 + 1) := by congr 1; omega
              _ = 2 ^ (l - j.val - 1) * 2 := Nat.pow_succ _ _
              _ = 2 * 2 ^ (l - j.val - 1) := Nat.mul_comm _ _
          rw [hpow1, hpow2]
        have hpowj_pos : 0 < 2 ^ j.val := Nat.pow_pos (by decide : 0 < 2)
        have hsplit : bitsToNat (l + 1) b =
            r + 2 ^ j.val * (2 * (2 ^ (l - j.val - 1) * q)) := by
          calc bitsToNat (l + 1) b = r + 2 ^ l * q := hsum
            _ = r + (2 ^ j.val * (2 * 2 ^ (l - j.val - 1))) * q := by rw [hdiv_pow]
            _ = r + 2 ^ j.val * (2 * (2 ^ (l - j.val - 1) * q)) := by ring
        have hdiv : bitsToNat (l + 1) b / 2 ^ (⟨j.val, hj⟩ : Fin l).castSucc.val =
            r / 2 ^ j.val + 2 * (2 ^ (l - j.val - 1) * q) := by
          conv_lhs => rw [hsplit]
          exact Nat.add_mul_div_left r _ hpowj_pos
        have hmod : (r / 2 ^ j.val + 2 * (2 ^ (l - j.val - 1) * q)) % 2 = (r / 2 ^ j.val) % 2 := by
          omega
        simp only [hdiv, hmod]
        exact congrFun ih ⟨j.val, hj⟩
      · have hj_eq : j = Fin.last l := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hj_eq]
        dsimp only [natToBits]
        rw [Fin.val_last, hsum, Nat.add_mul_div_left r q hpow_pos, Nat.div_eq_of_lt hr_lt]
        cases hlast : b (Fin.last l) <;> simp [q, hlast]

-- Helper equivalence splitting `α` across a decidable `Finset α`.
private def splitFinsetEquiv {α : Type} [DecidableEq α] (S : Finset α) :
    α ≃ {x : α // x ∈ S} ⊕ {x : α // x ∉ S} where
  toFun x := if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  invFun s := match s with
    | Sum.inl ⟨x, _⟩ => x
    | Sum.inr ⟨x, _⟩ => x
  left_inv x := by by_cases hx : x ∈ S <;> simp [hx]
  right_inv s := by rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx]

/-- Generalized `Remark 2.1`: restricting along ANY injective coordinate map `ι : Fin k → Fin n`
(not necessarily monotone), fixing the remaining coordinates to `c : Fin n → Bool`, and equipping
`Fin k` with the induced partition cannot increase any `LowerBoundCommMeasure`. -/
theorem lowerBound_injective_restrict (μ : LowerBoundCommMeasure) {n k : Nat}
    (f : (Fin n → Bool) → Bool) (part : VarPartition n) (part' : VarPartition k)
    (c : Fin n → Bool) (ι : Fin k → Fin n) (hι : Function.Injective ι)
    (hside : ∀ j : Fin k, part'.side j = part.side (ι j)) :
    let g : (Fin k → Bool) → Bool := fun x =>
      f (fun i => if h : ∃ j : Fin k, ι j = i then x (Classical.choose h) else c i)
    μ.cost g part' ≤ μ.cost f part := by
  classical
  intro g
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective ι hι
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  let S : Finset (Fin n) := Finset.univ.image ι
  have hA_card : A.card = k := by
    refine (Finset.card_bij (fun (j : Fin k) _ => Fin.castLE hk j)
      (fun j _ => by simp [A, j.isLt])
      (fun a b _ _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun i hi => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans (by simp)
  have hS_card : S.card = k := by
    dsimp only [S]
    rw [Finset.card_image_of_injective Finset.univ hι, Finset.card_univ, Fintype.card_fin]
  have hAc_card : Fintype.card {i : Fin n // i ∉ A} = n - k := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin n => i ∈ A)
    have h2 : Fintype.card {i : Fin n // i ∈ A} = A.card := Fintype.card_coe A
    rw [h2, hA_card, Fintype.card_fin] at h1
    omega
  have hSc_card : Fintype.card {i : Fin n // i ∉ S} = n - k := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin n => i ∈ S)
    have h2 : Fintype.card {i : Fin n // i ∈ S} = S.card := Fintype.card_coe S
    rw [h2, hS_card, Fintype.card_fin] at h1
    omega
  let e1 : Fin k ≃ {i : Fin n // i ∈ A} := {
    toFun := fun j => ⟨Fin.castLE hk j, by simp [A, j.isLt]⟩
    invFun := fun ⟨i, hi⟩ => ⟨i.val, by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi⟩
    left_inv := fun j => Fin.ext rfl
    right_inv := fun ⟨i, _⟩ => Subtype.ext (Fin.ext rfl)
  }
  let e2 : Fin k ≃ {i : Fin n // i ∈ S} := {
    toFun := fun j => ⟨ι j, Finset.mem_image_of_mem ι (Finset.mem_univ j)⟩
    invFun := fun ⟨i, hi⟩ => Classical.choose (Finset.mem_image.mp hi)
    left_inv := fun j => hι (Classical.choose_spec
      (Finset.mem_image.mp (Finset.mem_image_of_mem ι (Finset.mem_univ j)))).2
    right_inv := fun ⟨i, hi⟩ => Subtype.ext
      (Classical.choose_spec (Finset.mem_image.mp hi)).2
  }
  let eComp : {i : Fin n // i ∉ A} ≃ {i : Fin n // i ∉ S} :=
    Fintype.equivOfCardEq (hAc_card.trans hSc_card.symm)
  let τ : Equiv.Perm (Fin n) :=
    (splitFinsetEquiv A).trans ((Equiv.sumCongr (e1.symm.trans e2) eComp).trans
      (splitFinsetEquiv S).symm)
  have hτ_cast : ∀ j : Fin k, τ (Fin.castLE hk j) = ι j := by
    intro j
    have hmem : Fin.castLE hk j ∈ A := by simp [A, j.isLt]
    dsimp only [τ, splitFinsetEquiv]
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, hmem, ↓reduceDIte, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.coe_fn_symm_mk]
    have hinv : e1.symm ⟨Fin.castLE hk j, hmem⟩ = j := Fin.ext rfl
    dsimp only [e2]
    change ι (e1.symm ⟨Fin.castLE hk j, hmem⟩) = ι j
    rw [hinv]
  let part₁ : VarPartition n := ⟨fun i => part.side (τ i)⟩
  let f₁ : (Fin n → Bool) → Bool := fun z => f (fun i => z (τ⁻¹ i))
  have hperm : μ.cost f₁ part₁ = μ.cost f part :=
    μ.perm_eq f part part₁ τ⁻¹ (fun j => by simp [part₁])
  let c₁ : Fin n → Bool := fun i => c (τ i)
  have hsub := remark_2_1_subseq_restrict μ f₁ part₁ part' c₁ (Fin.castLE hk)
    (fun a b hab => hab) (fun j => by
      dsimp only [part₁]
      rw [hτ_cast j, hside j])
  dsimp only at hsub
  have hg_eq : (fun x : Fin k → Bool => f₁ (fun i =>
      if h : ∃ j : Fin k, Fin.castLE hk j = i then x (Classical.choose h) else c₁ i)) = g := by
    funext x
    dsimp only [f₁, g]
    congr 1
    funext i
    have hτinv : ∀ a : Fin n, τ (τ⁻¹ a) = a := fun a => Equiv.apply_symm_apply τ a
    by_cases hex : ∃ j : Fin k, ι j = i
    · obtain ⟨j, hj⟩ := hex
      have hex' : ∃ m : Fin k, Fin.castLE hk m = τ⁻¹ i := by
        refine ⟨j, ?_⟩
        apply τ.injective
        rw [hτ_cast j, hτinv, hj]
      simp only [show ∃ j : Fin k, ι j = i from ⟨j, hj⟩, ↓reduceDIte, hex']
      have hm : Fin.castLE hk (Classical.choose hex') = Fin.castLE hk j := by
        rw [Classical.choose_spec hex']
        apply τ.injective
        rw [hτinv, hτ_cast j, hj]
      have hm_eq : Classical.choose hex' = j := Fin.ext (by simpa using congrArg Fin.val hm)
      have hj_eq : ι (Classical.choose (show ∃ j' : Fin k, ι j' = i from ⟨j, hj⟩)) = ι j := by
        rw [Classical.choose_spec (show ∃ j' : Fin k, ι j' = i from ⟨j, hj⟩), hj]
      rw [hm_eq, hι hj_eq]
    · have hnex' : ¬ ∃ m : Fin k, Fin.castLE hk m = τ⁻¹ i := by
        rintro ⟨m, hm⟩
        apply hex
        refine ⟨m, ?_⟩
        calc ι m = τ (Fin.castLE hk m) := (hτ_cast m).symm
          _ = τ (τ⁻¹ i) := by rw [hm]
          _ = i := hτinv i
      simp only [hex, ↓reduceDIte, hnex', c₁, hτinv]
  rw [hg_eq, hperm] at hsub
  exact hsub

/-- General two-party local preprocessing invariance (`evalUnderPartition g Π' =
(evalUnderPartition f Π) ∘ (ϕX × ϕY)` implies `μ.cost g Π' ≤ μ.cost f Π`). -/
def SupportsPullback (μ : LowerBoundCommMeasure) : Prop :=
  ∀ {n m : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n)
    (g : (Fin m → Bool) → Bool) (part' : VarPartition m)
    (ϕX : part'.AliceInput → part.AliceInput) (ϕY : part'.BobInput → part.BobInput),
    (∀ x y, evalUnderPartition g part' x y = evalUnderPartition f part (ϕX x) (ϕY y)) →
    μ.cost g part' ≤ μ.cost f part

/-- Generic bridge proving `SupportsPullback` for any measure characterized by a pullback-monotone
predicate `P`. -/
theorem supportsPullback_of_cost_iff (μ : LowerBoundCommMeasure)
    (P : ∀ {X Y : Type} [Fintype X] [Fintype Y], (X → Y → Bool) → Nat → Prop)
    (hiff : ∀ {n : Nat} (f : (Fin n → Bool) → Bool) (part : VarPartition n) (k : Nat),
      μ.cost f part ≤ k ↔ P (evalUnderPartition f part) k)
    (hpull : ∀ {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
      {f₁ : X₁ → Y₁ → Bool} {f₂ : X₂ → Y₂ → Bool} (ϕX : X₂ → X₁) (ϕY : Y₂ → Y₁),
      (∀ x y, f₂ x y = f₁ (ϕX x) (ϕY y)) → ∀ k, P f₁ k → P f₂ k) :
    SupportsPullback μ := by
  intro n m f part g part' ϕX ϕY hrel
  exact (hiff g part' (μ.cost f part)).mpr
    (hpull ϕX ϕY hrel (μ.cost f part) ((hiff f part (μ.cost f part)).mp le_rfl))

/-- `detCommMeasure` satisfies local preprocessing pullback invariance. -/
theorem detCommMeasure_supportsPullback :
    SupportsPullback detCommMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasCCCost f k)
    (fun f part k => detCommMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasCCCost_pullback ϕX ϕY hrel h)

/-- `n1Measure` satisfies local preprocessing pullback invariance. -/
theorem n1Measure_supportsPullback :
    SupportsPullback n1Measure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasN1Cost f k)
    (fun f part k => n1Measure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasN1Cost_pullback ϕX ϕY hrel h)

/-- `n0Measure` satisfies local preprocessing pullback invariance. -/
theorem n0Measure_supportsPullback :
    SupportsPullback n0Measure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasN0Cost f k)
    (fun f part k => n0Measure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasN0Cost_pullback ϕX ϕY hrel h)

/-- `u1Measure` satisfies local preprocessing pullback invariance. -/
theorem u1Measure_supportsPullback :
    SupportsPullback u1Measure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasU1Cost f k)
    (fun f part k => u1Measure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasU1Cost_pullback ϕX ϕY hrel h)

/-- `u0Measure` satisfies local preprocessing pullback invariance. -/
theorem u0Measure_supportsPullback :
    SupportsPullback u0Measure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasU0Cost f k)
    (fun f part k => u0Measure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasU0Cost_pullback ϕX ϕY hrel h)

/-- `usMeasure` satisfies local preprocessing pullback invariance. -/
theorem usMeasure_supportsPullback :
    SupportsPullback usMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasUSCost f k)
    (fun f part k => usMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasUSCost_pullback ϕX ϕY hrel h)

/-- `parityPMeasure` satisfies local preprocessing pullback invariance. -/
theorem parityPMeasure_supportsPullback :
    SupportsPullback parityPMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasParityPCost f k)
    (fun f part k => parityPMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasParityPCost_pullback ϕX ϕY hrel h)

/-- `dpMeasure` satisfies local preprocessing pullback invariance. -/
theorem dpMeasure_supportsPullback :
    SupportsPullback dpMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasDPCost f k)
    (fun f part k => dpMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasDPCost_pullback ϕX ϕY hrel h)

/-- `coDPMeasure` satisfies local preprocessing pullback invariance. -/
theorem coDPMeasure_supportsPullback :
    SupportsPullback coDPMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasCoDPCost f k)
    (fun f part k => coDPMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasCoDPCost_pullback ϕX ϕY hrel h)

/-- `zppMeasure` satisfies local preprocessing pullback invariance. -/
theorem zppMeasure_supportsPullback :
    SupportsPullback zppMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasZPPCost f k)
    (fun f part k => zppMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasZPPCost_pullback ϕX ϕY hrel h)

/-- `rpMeasure` satisfies local preprocessing pullback invariance. -/
theorem rpMeasure_supportsPullback :
    SupportsPullback rpMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasRPCost f k)
    (fun f part k => rpMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasRPCost_pullback ϕX ϕY hrel h)

/-- `corpMeasure` satisfies local preprocessing pullback invariance. -/
theorem corpMeasure_supportsPullback :
    SupportsPullback corpMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasCoRPCost f k)
    (fun f part k => corpMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasCoRPCost_pullback ϕX ϕY hrel h)

/-- `bppMeasure` satisfies local preprocessing pullback invariance. -/
theorem bppMeasure_supportsPullback :
    SupportsPullback bppMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f k => HasBPPCost f k)
    (fun f part k => bppMeasure_cost_le_iff f part k)
    (fun ϕX ϕY hrel _ h => hasBPPCost_pullback ϕX ϕY hrel h)

/-- `maMeasure` satisfies local preprocessing pullback invariance. -/
theorem maMeasure_supportsPullback :
    SupportsPullback maMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f K => HasMAMaxCost f K)
    (fun f part K => maMeasure_cost_le_iff f part K)
    (fun ϕX ϕY hrel _ h => hasMACost_pullback ϕX ϕY hrel h)

/-- `amMeasure` satisfies local preprocessing pullback invariance. -/
theorem amMeasure_supportsPullback :
    SupportsPullback amMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f K => HasAMMaxCost f K)
    (fun f part K => amMeasure_cost_le_iff f part K)
    (fun ϕX ϕY hrel _ h => hasAMCost_pullback ϕX ϕY hrel h)

/-- `sigma2Measure` satisfies local preprocessing pullback invariance. -/
theorem sigma2Measure_supportsPullback :
    SupportsPullback sigma2Measure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f K => HasSigma2MaxCost f K)
    (fun f part K => sigma2Measure_cost_le_iff f part K)
    (fun ϕX ϕY hrel _ h => hasSigma2Cost_pullback ϕX ϕY hrel h)

/-- `pi2Measure` satisfies local preprocessing pullback invariance. -/
theorem pi2Measure_supportsPullback :
    SupportsPullback pi2Measure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f K => HasPi2MaxCost f K)
    (fun f part K => pi2Measure_cost_le_iff f part K)
    (fun ϕX ϕY hrel _ h => hasPi2Cost_pullback ϕX ϕY hrel h)

/-- `uppMeasure` satisfies local preprocessing pullback invariance. -/
theorem uppMeasure_supportsPullback :
    SupportsPullback uppMeasure.toLowerBoundCommMeasure :=
  supportsPullback_of_cost_iff _ (fun f c => HasUPPCost f c)
    (fun f part c => uppMeasure_cost_le_iff f part c)
    (fun ϕX ϕY hrel _ h => hasUPPCost_pullback ϕX ϕY hrel h)

/-- `sbpMeasure` satisfies local preprocessing pullback invariance. -/
theorem sbpMeasure_supportsPullback :
    SupportsPullback sbpMeasure :=
  supportsPullback_of_cost_iff _ (fun f K => HasSBPMaxCost f K)
    (fun f part K => sbpMeasure_cost_le_iff f part K)
    (fun ϕX ϕY hrel _ h => hasSBPCost_pullback ϕX ϕY hrel h)

/-- Monotonicity of `PolylogCost` with respect to nondecreasing input-width functions. -/
theorem polylogCost_of_inputBits_le {in₁ in₂ cost : Nat → Nat}
    (hle : ∀ n, in₁ n ≤ in₂ n) (h : PolylogCost in₁ cost) : PolylogCost in₂ cost := by
  obtain ⟨C, d, hbound⟩ := h
  refine ⟨C, d, fun n => ?_⟩
  have hlog : polylogBase in₁ n ≤ polylogBase in₂ n := by
    dsimp only [polylogBase]
    have hl := Nat.log_mono_right (b := 2) (Nat.add_le_add_right (hle n) 2)
    omega
  exact (hbound n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog d))

end EncodingsAndRestrictions

/-! ## Section 2: `§3.1` Shift Transform `S_+` & Threshold Tightness (`N₀ = 24`) -/

section ShiftTransform

/-- Total variable count `n + ⌈log₂ n⌉` of the Knop `§3.1` shift transform `S_+(f)`. -/
def shiftNumVars (n : Nat) : Nat :=
  n + Nat.clog 2 n

/-- Cyclic index `(i + σ) % n` on `Fin n` for `0 < n`. -/
def shiftIndex {n : Nat} (hn : 0 < n) (σ : Nat) (i : Fin n) : Fin n :=
  ⟨(i.val + σ) % n, Nat.mod_lt _ hn⟩

-- `shiftIndex` is a bijection `Fin n ≃ Fin n`.
private theorem shiftIndex_bijective {n : Nat} (hn : 0 < n) (σ : Nat) :
    Function.Bijective (shiftIndex hn σ) := by
  refine ⟨fun a b hab => ?_, fun j => ?_⟩
  · have hval : (a.val + σ) % n = (b.val + σ) % n := congrArg Fin.val hab
    have ha : a.val < n := a.isLt
    have hb : b.val < n := b.isLt
    have hq : a.val = b.val := by
      have : (a.val + σ % n) % n = (b.val + σ % n) % n := by
        simpa [Nat.add_mod] using hval
      by_cases h1 : a.val + σ % n < n <;> by_cases h2 : b.val + σ % n < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; omega
      · have hmod : (b.val + σ % n) % n = b.val + σ % n - n := by
          have : b.val + σ % n < 2 * n := by have := Nat.mod_lt σ hn; omega
          exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        rw [Nat.mod_eq_of_lt h1, hmod] at this
        have := Nat.mod_lt σ hn
        omega
      · have hmod : (a.val + σ % n) % n = a.val + σ % n - n := by
          have : a.val + σ % n < 2 * n := by have := Nat.mod_lt σ hn; omega
          exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        rw [hmod, Nat.mod_eq_of_lt h2] at this
        have := Nat.mod_lt σ hn
        omega
      · have hm1 : (a.val + σ % n) % n = a.val + σ % n - n := by
          have : a.val + σ % n < 2 * n := by have := Nat.mod_lt σ hn; omega
          exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        have hm2 : (b.val + σ % n) % n = b.val + σ % n - n := by
          have : b.val + σ % n < 2 * n := by have := Nat.mod_lt σ hn; omega
          exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        rw [hm1, hm2] at this; omega
    exact Fin.ext hq
  · let r := σ % n
    let i0 : Fin n := ⟨(j.val + (n - r)) % n, Nat.mod_lt _ hn⟩
    refine ⟨i0, Fin.ext ?_⟩
    dsimp only [shiftIndex, i0]
    have hr : r < n := Nat.mod_lt σ hn
    have heq : (j.val + (n - r)) % n + σ ≡ j.val [MOD n] := by
      calc (j.val + (n - r)) % n + σ ≡ (j.val + (n - r)) + σ [MOD n] :=
            (Nat.mod_modEq _ n).add_right σ
        _ ≡ j.val + (n - r) + r [MOD n] := by
            exact Nat.ModEq.add_left _ (Nat.mod_modEq σ n).symm
        _ = j.val + n := by omega
        _ ≡ j.val [MOD n] := by
            rw [Nat.ModEq, Nat.add_mod_right]
    rw [heq, Nat.mod_eq_of_lt j.isLt]

/-- The Knop `§3.1` shift transform `S_+(f) : {0,1}^{n + ⌈log₂ n⌉} → {0,1}`, cyclically shifting
the `n` data bits by the unsigned integer encoded in the trailing `⌈log₂ n⌉` bits. -/
def shiftFn {n : Nat} (f : (Fin n → Bool) → Bool) (z : Fin (shiftNumVars n) → Bool) : Bool :=
  if hn : 0 < n then
    let l := Nat.clog 2 n
    let s : Fin l → Bool := fun j => z ⟨n + j.val, by dsimp [shiftNumVars]; omega⟩
    let σ := bitsToNat l s
    f (fun i => z (Fin.castAdd l (shiftIndex hn σ i)))
  else
    f (fun i => Fin.elim0 ⟨i.val, by omega⟩)

/-- Lift a `BestPartFamily` via the Knop `§3.1` shift transform `S_+`. -/
def shiftFamily (F : BestPartFamily) : BestPartFamily where
  numVars n := shiftNumVars (F.numVars n)
  fn n := shiftFn (F.fn n)

/-- Cyclically rotate a partition `Π : VarPartition n` by `k` coordinates. -/
def rotatePartition {n : Nat} (part : VarPartition n) (k : Nat) : VarPartition n where
  side i := if hn : 0 < n then part.side (shiftIndex hn k i) else part.side i

/-- Cyclic rotation preserves balancedness of a variable partition. -/
theorem rotatePartition_isBalanced {n : Nat} {part : VarPartition n}
    (hbal : part.IsBalanced) (k : Nat) : (rotatePartition part k).IsBalanced := by
  by_cases hn : 0 < n
  · have hcount : ∀ b : Bool, (rotatePartition part k).sideCount b = part.sideCount b := by
      intro b
      dsimp only [VarPartition.sideCount, rotatePartition]
      refine Finset.card_bij (fun i _ => shiftIndex hn k i)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hn, ↓reduceDIte] at hi ⊢
          exact hi)
        (fun a b _ _ hab => (shiftIndex_bijective hn k).1 hab)
        (fun j hj => by
          obtain ⟨i, hi⟩ := (shiftIndex_bijective hn k).2 j
          refine ⟨i, ?_, hi⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hn, ↓reduceDIte] at hj ⊢
          rwa [hi])
    rcases hbal with ⟨h0, h1⟩
    exact ⟨by rw [hcount false, hcount true]; exact h0,
      by rw [hcount true, hcount false]; exact h1⟩
  · have heq : rotatePartition part k = part := by
      cases part; simp [rotatePartition, hn]
    rwa [heq]

/-- Extend any `VarPartition n` to `VarPartition (n + ℓ)` by distributing the `ℓ` trailing bits
as evenly as possible so balancedness is preserved. -/
def extendBalancedPartition {n : Nat} (part : VarPartition n) (l : Nat) : VarPartition (n + l) where
  side i :=
    if h : i.val < n then
      part.side ⟨i.val, h⟩
    else
      let j := i.val - n
      if part.sideCount false ≤ part.sideCount true then
        decide (j % 2 = 1)
      else
        decide (j % 2 = 0)

-- Helper: parity count on `{0, ..., ℓ - 1}` for even vs odd indices.
private theorem card_fin_mod2_eq (l : Nat) :
    (Finset.univ.filter fun j : Fin l => j.val % 2 = 0).card = (l + 1) / 2 ∧
    (Finset.univ.filter fun j : Fin l => j.val % 2 = 1).card = l / 2 := by
  induction l with
  | zero => simp
  | succ m ih =>
      have he0 :
          (Finset.univ.filter fun j : Fin (m + 1) => j.val % 2 = 0).card =
          (Finset.univ.filter fun j : Fin m => j.val % 2 = 0).card +
            (if m % 2 = 0 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        simp
      have he1 :
          (Finset.univ.filter fun j : Fin (m + 1) => j.val % 2 = 1).card =
          (Finset.univ.filter fun j : Fin m => j.val % 2 = 1).card +
            (if m % 2 = 1 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
        simp
      rw [he0, he1, ih.1, ih.2]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] <;> omega

/-- Extending a balanced partition with `extendBalancedPartition` preserves `IsBalanced`. -/
theorem extendBalancedPartition_isBalanced {n : Nat} {part : VarPartition n}
    (hbal : part.IsBalanced) (l : Nat) : (extendBalancedPartition part l).IsBalanced := by
  classical
  let ext := extendBalancedPartition part l
  have hcount : ∀ b : Bool, ext.sideCount b = part.sideCount b +
      (Finset.univ.filter fun j : Fin l =>
        (if part.sideCount false ≤ part.sideCount true then
          decide (j.val % 2 = 1)
        else
          decide (j.val % 2 = 0)) = b).card := by
    intro b
    dsimp only [VarPartition.sideCount]
    have hsplit : Finset.univ.filter (fun i : Fin (n + l) => ext.side i = b) =
        (Finset.univ.filter fun i : Fin (n + l) => i.val < n ∧ ext.side i = b) ∪
        (Finset.univ.filter fun i : Fin (n + l) => ¬ i.val < n ∧ ext.side i = b) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (n + l) => i.val < n ∧ ext.side i = b)
        (Finset.univ.filter fun i : Fin (n + l) => ¬ i.val < n ∧ ext.side i = b) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2.1 h1.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hc1 : (Finset.univ.filter fun i : Fin (n + l) => i.val < n ∧ ext.side i = b).card =
        (Finset.univ.filter fun j : Fin n => part.side j = b).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩)
        (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [ext, extendBalancedPartition, h.1] using h.2)
        (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j hj => by
          refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨j.isLt, by simpa [ext, extendBalancedPartition, j.isLt] using hj⟩)
    have hc2 : (Finset.univ.filter fun i : Fin (n + l) => ¬ i.val < n ∧ ext.side i = b).card =
        (Finset.univ.filter fun j : Fin l =>
          (if part.sideCount false ≤ part.sideCount true then
            decide (j.val % 2 = 1)
          else
            decide (j.val % 2 = 0)) = b).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - n, by
          have h := (Finset.mem_filter.mp hi).2.1; omega⟩)
        (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [ext, extendBalancedPartition, h.1] using h.2)
        (fun a ha b hb hab => by
          have ha' := (Finset.mem_filter.mp ha).2.1
          have hb' := (Finset.mem_filter.mp hb).2.1
          have hval : a.val - n = b.val - n := congrArg Fin.val hab
          exact Fin.ext (by omega))
        (fun j hj => by
          refine ⟨⟨n + j.val, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          refine ⟨by omega, ?_⟩
          simpa [ext, extendBalancedPartition, show ¬ n + j.val < n by omega] using hj)
    rw [hc1, hc2]
    rfl
  obtain ⟨heven, hodd⟩ := card_fin_mod2_eq l
  have hcf := hcount false
  have hct := hcount true
  rcases hbal with ⟨h0, h1⟩
  by_cases hle : part.sideCount false ≤ part.sideCount true
  · simp only [hle, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] at hcf hct
    have hf_sub : (Finset.univ.filter fun j : Fin l => ¬ j.val % 2 = 1) =
        (Finset.univ.filter fun j : Fin l => j.val % 2 = 0) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hf_sub, heven] at hcf
    rw [hodd] at hct
    dsimp only [ext] at hcf hct
    exact ⟨by omega, by omega⟩
  · simp only [hle, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] at hcf hct
    have ht_sub : (Finset.univ.filter fun j : Fin l => ¬ j.val % 2 = 0) =
        (Finset.univ.filter fun j : Fin l => j.val % 2 = 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [ht_sub, hodd] at hcf
    rw [heven] at hct
    dsimp only [ext] at hcf hct
    exact ⟨by omega, by omega⟩

/-- Knop `Definition 3.1` (**Easily Paddable Families**): relative to reference balanced
partitions `partF` on `F`, every pair of subsets `S_A ⊆ (partF n)⁻¹(false)` and
`S_B ⊆ (partF n)⁻¹(true)` of cardinality at least `|(partG m)⁻¹(b)|` realizes an embedding of
`(G.fn m, partG m)` by assigning constants to the unused variables of `F.fn n`. -/
def IsEasilyPaddable (F : BestPartFamily) (partF : ∀ n, VarPartition (F.numVars n))
    (G : BestPartFamily) (partG : ∀ m, VarPartition (G.numVars m)) (scale : Nat → Nat) : Prop :=
  ∀ n : Nat,
    let m := scale n
    ∀ (S_A S_B : Finset (Fin (F.numVars n))),
      (∀ i ∈ S_A, (partF n).side i = false) →
      (∀ i ∈ S_B, (partF n).side i = true) →
      (partG m).sideCount false ≤ S_A.card →
      (partG m).sideCount true ≤ S_B.card →
      ∃ (c : Fin (F.numVars n) → Bool) (ι : Fin (G.numVars m) → Fin (F.numVars n)),
        Function.Injective ι ∧
        (∀ j, if (partG m).side j = false then ι j ∈ S_A else ι j ∈ S_B) ∧
        ∀ x : Fin (G.numVars m) → Bool,
          G.fn m x =
            F.fn n (fun i => if h : ∃ j, ι j = i then x (Classical.choose h) else c i)

/-- **Knop `Remark 3.1`:** Transporting `f` along an arbitrary injective variable map `ι` and
fixing unused bits to `c` never increases any `LowerBoundCommMeasure`. -/
theorem remark_3_1_subst_equiv (μ : LowerBoundCommMeasure) {n k : Nat}
    (f : (Fin n → Bool) → Bool) (part : VarPartition n) (part' : VarPartition k)
    (c : Fin n → Bool) (ι : Fin k → Fin n) (hι : Function.Injective ι)
    (hside : ∀ j : Fin k, part'.side j = part.side (ι j)) :
    let g : (Fin k → Bool) → Bool := fun x =>
      f (fun i => if h : ∃ j : Fin k, ι j = i then x (Classical.choose h) else c i)
    μ.cost g part' ≤ μ.cost f part :=
  lowerBound_injective_restrict μ f part part' c ι hι hside

/-- Canonical half-split `L₀ = {i < ⌊n/2⌋}` on `Fin n` (`shiftBasePartition n` Alice side). -/
def shiftL0 (n : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < n / 2

/-- Canonical half-split `R₀ = {i ≥ ⌊n/2⌋}` on `Fin n` (`shiftBasePartition n` Bob side). -/
def shiftR0 (n : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => n / 2 ≤ i.val

/-- Canonical balanced half-partition `(L₀, R₀)` putting the first `⌊n/2⌋` coordinates on Alice
and the remaining `⌈n/2⌉` coordinates on Bob. -/
def shiftBasePartition (n : Nat) : VarPartition n where
  side i := decide (n / 2 ≤ i.val)

-- Cardinality of `shiftL0` and `shiftR0`.
private theorem shiftL0_R0_card (n : Nat) :
    (shiftL0 n).card = n / 2 ∧ (shiftR0 n).card = n - n / 2 := by
  have h1 : (shiftL0 n).card = n / 2 := by
    dsimp only [shiftL0]
    refine (Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (n / 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun j _ => ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)).trans
        (Finset.card_univ.trans (Fintype.card_fin (n / 2)))
  have h2 : (shiftR0 n).card = n - n / 2 := by
    dsimp only [shiftR0]
    refine (Finset.card_bij (fun i hi =>
        (⟨i.val - n / 2, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (n - n / 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
      (fun j _ => ⟨⟨n / 2 + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by simp)⟩)).trans (Finset.card_univ.trans (Fintype.card_fin (n - n / 2)))
  exact ⟨h1, h2⟩

/-- `shiftBasePartition n` is always balanced (`|L₀| = ⌊n/2⌋`, `|R₀| = ⌈n/2⌉`). -/
theorem shiftBasePartition_isBalanced (n : Nat) : (shiftBasePartition n).IsBalanced := by
  have hc0 : (shiftBasePartition n).sideCount false = n / 2 := by
    dsimp only [VarPartition.sideCount, shiftBasePartition]
    have heq : (Finset.univ.filter fun i : Fin n => decide (n / 2 ≤ i.val) = false) =
        shiftL0 n := by
      ext i; simp [shiftL0]
    rw [heq, (shiftL0_R0_card n).1]
  have hc1 : (shiftBasePartition n).sideCount true = n - n / 2 := by
    dsimp only [VarPartition.sideCount, shiftBasePartition]
    have heq : (Finset.univ.filter fun i : Fin n => decide (n / 2 ≤ i.val) = true) =
        shiftR0 n := by
      ext i; simp [shiftR0]
    rw [heq, (shiftL0_R0_card n).2]
  exact ⟨by rw [hc0, hc1]; omega, by rw [hc0, hc1]; omega⟩

/-- Data coordinates assigned to Alice (`false`) under `part : VarPartition (shiftNumVars n)`. -/
def aliceDataBits {n : Nat} (part : VarPartition (shiftNumVars n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => part.side (Fin.castAdd (Nat.clog 2 n) i) = false

/-- Data coordinates assigned to Bob (`true`) under `part : VarPartition (shiftNumVars n)`. -/
def bobDataBits {n : Nat} (part : VarPartition (shiftNumVars n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => part.side (Fin.castAdd (Nat.clog 2 n) i) = true

/-- Set `A(σ)` of `L₀` inputs mapped to Alice's data bits by cyclic shift `σ : Fin n`. -/
def aliceWindow {n : Nat} (hn : 0 < n) (part : VarPartition (shiftNumVars n))
    (σ : Fin n) : Finset (Fin n) :=
  (shiftL0 n).filter fun i : Fin n => shiftIndex hn σ.val i ∈ aliceDataBits part

/-- Set `B(σ)` of `R₀` inputs mapped to Bob's data bits by cyclic shift `σ : Fin n`. -/
def bobWindow {n : Nat} (hn : 0 < n) (part : VarPartition (shiftNumVars n))
    (σ : Fin n) : Finset (Fin n) :=
  (shiftR0 n).filter fun i : Fin n => shiftIndex hn σ.val i ∈ bobDataBits part

/-- Lower bound on `(aliceDataBits part).card` and `(bobDataBits part).card` for balanced `part`. -/
theorem dataBits_card_ge {n : Nat} (part : VarPartition (shiftNumVars n))
    (hbal : part.IsBalanced) :
    (n + Nat.clog 2 n) / 2 - Nat.clog 2 n ≤ (aliceDataBits part).card ∧
    (n + Nat.clog 2 n) / 2 - Nat.clog 2 n ≤ (bobDataBits part).card := by
  classical
  let l := Nat.clog 2 n
  have hcount_split : ∀ b : Bool,
      part.sideCount b ≤
        (Finset.univ.filter fun i : Fin n => part.side (Fin.castAdd l i) = b).card + l := by
    intro b
    dsimp only [VarPartition.sideCount]
    have hun : Finset.univ.filter (fun i : Fin (shiftNumVars n) => part.side i = b) =
        (Finset.univ.filter fun i : Fin (shiftNumVars n) => i.val < n ∧ part.side i = b) ∪
        (Finset.univ.filter fun i : Fin (shiftNumVars n) => ¬ i.val < n ∧ part.side i = b) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hun]
    have h1 := Finset.card_union_le
      (Finset.univ.filter fun i : Fin (shiftNumVars n) => i.val < n ∧ part.side i = b)
      (Finset.univ.filter fun i : Fin (shiftNumVars n) => ¬ i.val < n ∧ part.side i = b)
    have hdata :
        (Finset.univ.filter fun i : Fin (shiftNumVars n) => i.val < n ∧ part.side i = b).card =
        (Finset.univ.filter fun i : Fin n => part.side (Fin.castAdd l i) = b).card := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin n))
        (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          have hval : (Fin.castAdd l (⟨i.val, h.1⟩ : Fin n) : Fin (shiftNumVars n)) = i :=
            Fin.ext rfl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hval]
          exact h.2)
        (fun x _ y _ hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
        (fun i hi => by
          refine ⟨(⟨i.val, by dsimp [shiftNumVars]; omega⟩ : Fin (shiftNumVars n)), ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hval : (⟨i.val, by dsimp [shiftNumVars]; omega⟩ : Fin (shiftNumVars n)) =
              Fin.castAdd l i := Fin.ext rfl
          exact ⟨i.isLt, by rw [hval]; exact hi⟩)
    have htail :
        (Finset.univ.filter fun i : Fin (shiftNumVars n) => ¬ i.val < n ∧ part.side i = b).card ≤ l := by
      calc (Finset.univ.filter fun i : Fin (shiftNumVars n) => ¬ i.val < n ∧ part.side i = b).card
          ≤ (Finset.univ.filter fun i : Fin (shiftNumVars n) => ¬ i.val < n).card :=
              Finset.card_le_card fun x hx => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact hx.1
        _ = l := by
            refine (Finset.card_bij (fun i hi => (⟨i.val - n, by
                have := (Finset.mem_filter.mp hi).2
                have hi_lt := i.isLt
                dsimp only [shiftNumVars] at hi_lt; omega⟩ : Fin l))
              (fun _ _ => Finset.mem_univ _)
              (fun x hx y hy hxy => by
                have hx' := (Finset.mem_filter.mp hx).2
                have hy' := (Finset.mem_filter.mp hy).2
                exact Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega))
              (fun j _ => ⟨⟨n + j.val, by dsimp [shiftNumVars]; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by simp)⟩)).trans (Finset.card_univ.trans (Fintype.card_fin l))
    omega
  have ha := hbal.le_sideCount false
  have hb := hbal.le_sideCount true
  have ha' := hcount_split false
  have hb' := hcount_split true
  dsimp only [l] at ha' hb'
  change (n + Nat.clog 2 n) / 2 ≤ part.sideCount false at ha
  change (n + Nat.clog 2 n) / 2 ≤ part.sideCount true at hb
  exact ⟨by dsimp [aliceDataBits]; omega, by dsimp [bobDataBits]; omega⟩

/-- **Knop `Lemma 3.3`:** Summing `|A(σ)|` over all `n` cyclic shifts `σ : Fin n` gives
`|L₀| · |AliceDataBits|`. -/
theorem lemma_3_3_shift_alice_sum {n : Nat} (hn : 0 < n)
    (part : VarPartition (shiftNumVars n)) :
    ∑ σ : Fin n, (aliceWindow hn part σ).card = (n / 2) * (aliceDataBits part).card := by
  have hsum_swap :
      (∑ σ : Fin n, (aliceWindow hn part σ).card) =
      ∑ i ∈ shiftL0 n,
        (Finset.univ.filter fun σ : Fin n => shiftIndex hn σ.val i ∈ aliceDataBits part).card := by
    have h1 : ∀ σ : Fin n, (aliceWindow hn part σ).card =
        ∑ i ∈ shiftL0 n, if shiftIndex hn σ.val i ∈ aliceDataBits part then 1 else 0 := by
      intro σ
      dsimp only [aliceWindow]
      rw [Finset.card_filter, ← Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  have hfixed : ∀ i : Fin n,
      (Finset.univ.filter fun σ : Fin n => shiftIndex hn σ.val i ∈ aliceDataBits part).card =
      (aliceDataBits part).card := by
    intro i
    have hbij : Function.Bijective (fun σ : Fin n => shiftIndex hn σ.val i) := by
      have heq : (fun σ : Fin n => shiftIndex hn σ.val i) = (fun σ : Fin n => shiftIndex hn i.val σ) := by
        funext σ; exact Fin.ext (by dsimp [shiftIndex]; rw [Nat.add_comm])
      rw [heq]
      exact shiftIndex_bijective hn i.val
    exact Finset.card_bij (fun σ _ => shiftIndex hn σ.val i)
      (fun σ hσ => (Finset.mem_filter.mp hσ).2)
      (fun a _ b _ hab => hbij.1 hab)
      (fun j hj => by
        obtain ⟨σ, hσ⟩ := hbij.2 j
        dsimp only at hσ
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hσ]; exact hj⟩, hσ⟩)
  rw [hsum_swap]
  simp_rw [hfixed, Finset.sum_const, smul_eq_mul, (shiftL0_R0_card n).1]

/-- **Knop `Lemma 3.4`:** Under every shift `σ : Fin n`, Bob's window count satisfies the exact
identity `|B(σ)| + ⌊n/2⌋ = |A(σ)| + |BobDataBits|`. -/
theorem lemma_3_4_shift_bob_identity {n : Nat} (hn : 0 < n)
    (part : VarPartition (shiftNumVars n)) (σ : Fin n) :
    (bobWindow hn part σ).card + n / 2 = (aliceWindow hn part σ).card + (bobDataBits part).card := by
  let V : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
    shiftIndex hn σ.val i ∈ bobDataBits part
  have hV_card : V.card = (bobDataBits part).card := by
    refine Finset.card_bij (fun i _ => shiftIndex hn σ.val i)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun a _ b _ hab => (shiftIndex_bijective hn σ.val).1 hab)
      (fun j hj => by
        obtain ⟨i, hi⟩ := (shiftIndex_bijective hn σ.val).2 j
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hj⟩, hi⟩)
  have hV_split : V = (shiftL0 n ∩ V) ∪ bobWindow hn part σ := by
    ext i
    simp only [V, bobWindow, shiftL0, shiftR0, Finset.mem_union, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i.val < n / 2 <;> simp [hi]; try omega
  have hdisj_V : Disjoint (shiftL0 n ∩ V) (bobWindow hn part σ) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [V, bobWindow, shiftL0, shiftR0, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hL0_split : shiftL0 n = aliceWindow hn part σ ∪ (shiftL0 n ∩ V) := by
    ext i
    simp only [aliceWindow, V, aliceDataBits, bobDataBits, Finset.mem_union, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      cases hside : part.side (Fin.castAdd (Nat.clog 2 n) (shiftIndex hn σ.val i))
      · exact Or.inl ⟨hi, rfl⟩
      · exact Or.inr ⟨hi, rfl⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj_L0 : Disjoint (aliceWindow hn part σ) (shiftL0 n ∩ V) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [aliceWindow, V, aliceDataBits, bobDataBits, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1.2] at hi2
    cases hi2.2
  have hV_sum := Finset.card_union_of_disjoint hdisj_V
  rw [← hV_split, hV_card] at hV_sum
  have hL0_sum := Finset.card_union_of_disjoint hdisj_L0
  rw [← hL0_split, (shiftL0_R0_card n).1] at hL0_sum
  omega

/-- Consequence of `Lemma 3.4`: whenever `σ` hits the average Alice count
`n * |A(σ)| ≥ (n / 2) * |AliceDataBits|`, it simultaneously satisfies
`n * |B(σ)| ≥ (n - n / 2) * |BobDataBits|`. -/
theorem lemma_3_4_shift_bob_lb {n : Nat} (hn : 0 < n)
    (part : VarPartition (shiftNumVars n)) (σ : Fin n)
    (ha : (n / 2) * (aliceDataBits part).card ≤ n * (aliceWindow hn part σ).card) :
    (n - n / 2) * (bobDataBits part).card ≤ n * (bobWindow hn part σ).card := by
  have hab_sum : (aliceDataBits part).card + (bobDataBits part).card = n := by
    have hdisj : Disjoint (aliceDataBits part) (bobDataBits part) := by
      dsimp only [aliceDataBits, bobDataBits]
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    have hun : aliceDataBits part ∪ bobDataBits part = Finset.univ := by
      ext i; simp only [aliceDataBits, bobDataBits, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      cases part.side (Fin.castAdd (Nat.clog 2 n) i) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  have hid := lemma_3_4_shift_bob_identity hn part σ
  have h1 : n * (bobWindow hn part σ).card + n * (n / 2) =
      n * (aliceWindow hn part σ).card + n * (bobDataBits part).card := by
    nlinarith
  have h2 : (n / 2) * (aliceDataBits part).card + (n / 2) * (bobDataBits part).card = n * (n / 2) := by
    nlinarith
  have hhalf : n / 2 ≤ n := Nat.div_le_self n 2
  have hmul : (n - n / 2) * (bobDataBits part).card + (n / 2) * (bobDataBits part).card =
      n * (bobDataBits part).card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hhalf]
  omega

-- Exponential beats `8k + 16` for every `k ≥ 6`.
private theorem eight_mul_add16_le_two_pow : ∀ k : Nat, 6 ≤ k → 8 * k + 16 ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by decide
  | k + 7, _ => by
      have ih := eight_mul_add16_le_two_pow (k + 6) (by omega)
      have hpow : 2 ^ (k + 7) = 2 * 2 ^ (k + 6) := by rw [Nat.pow_succ]; ring
      omega

-- Knop's `⌊n/2⌋ - ⌈log₂ n⌉` lower bound arithmetic holds for all `n ≥ 64`.
private theorem eight_clog_le_of_ge64 : ∀ n : Nat, 64 ≤ n → 8 * Nat.clog 2 n ≤ n := by
  intro n hn
  have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk6 : 6 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by simpa using hn)
  have hpow := eight_mul_add16_le_two_pow (Nat.log 2 n) hk6
  have hclog := nat_clog_le_log_add_one 2 n (by decide : 1 < 2)
  omega

/-- Exact arithmetic threshold `N₀ = 24` for Knop's relaxed bound `⌊n/2⌋ - ⌈log₂ n⌉`:
for every `n ≥ 24`, `8 * (n / 2) * (n / 2 - Nat.clog 2 n) ≥ n ^ 2`. -/
theorem shift_knop_relax_holds_ge_24 (n : Nat) (hn : 24 ≤ n) :
    n ^ 2 ≤ 8 * (n / 2) * (n / 2 - Nat.clog 2 n) := by
  by_cases h64 : n < 64
  · interval_cases n <;> decide
  · have hn64 : 64 ≤ n := by omega
    have hl := eight_clog_le_of_ge64 n hn64
    have hl' : Nat.clog 2 n ≤ n / 2 := by omega
    have hsub : n / 2 - Nat.clog 2 n + Nat.clog 2 n = n / 2 := Nat.sub_add_cancel hl'
    have hdiv : 2 * (n / 2) + n % 2 = n := by omega
    have hmod : n % 2 < 2 := Nat.mod_lt n (by decide : 0 < 2)
    nlinarith

/-- Sharpness witness: Knop's relaxed inequality `8 * (n / 2) * (n / 2 - Nat.clog 2 n) ≥ n ^ 2`
fails at `n = 17` (`192 < 289`). -/
theorem shift_knop_relax_fails_17 :
    8 * (17 / 2) * (17 / 2 - Nat.clog 2 17) < 17 ^ 2 := by
  decide

/-- Sharpness witness: Knop's relaxed inequality fails at `n = 23` by `1` (`528 < 529`). -/
theorem shift_knop_relax_fails_23 :
    8 * (23 / 2) * (23 / 2 - Nat.clog 2 23) < 23 ^ 2 := by
  decide

/-- Sharpness witness: even the unrelaxed balanced bound `8 * (n / 2) * ((n + l) / 2 - l) ≥ n ^ 2`
fails at `n = 11` (`120 < 121`). -/
theorem shift_true_threshold_fails_11 :
    8 * (11 / 2) * ((11 + Nat.clog 2 11) / 2 - Nat.clog 2 11) < 11 ^ 2 := by
  decide

/-- **Knop `Theorem 3.2` (Core Balanced-Window Extraction, `N₀ = 24`):**
For every `n ≥ 24` and every balanced partition `Π` of `shiftNumVars n` variables, there exists a
shift `σ : Fin n` such that simultaneously `n / 8 ≤ |A(σ)|` (in fact `n ≤ 8 * |A(σ)|`) and
`n / 8 ≤ |B(σ)|` (in fact `n ≤ 8 * |B(σ)|`). -/
theorem theorem_3_2_shift_balance {n : Nat} (hn : 24 ≤ n)
    (part : VarPartition (shiftNumVars n)) (hbal : part.IsBalanced) :
    ∃ σ : Fin n,
      n / 8 ≤ (aliceWindow (by omega) part σ).card ∧
      n / 8 ≤ (bobWindow (by omega) part σ).card ∧
      n ≤ 8 * (aliceWindow (by omega) part σ).card ∧
      n ≤ 8 * (bobWindow (by omega) part σ).card := by
  have hnpos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have hsum := lemma_3_3_shift_alice_sum hnpos part
  have havg : ∃ σ : Fin n,
      (n / 2) * (aliceDataBits part).card ≤ n * (aliceWindow hnpos part σ).card := by
    by_contra hall
    push Not at hall
    have hlt_sum :
        (∑ σ : Fin n, n * (aliceWindow hnpos part σ).card) <
        ∑ _σ : Fin n, (n / 2) * (aliceDataBits part).card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => hall σ)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hlt_sum
    omega
  obtain ⟨σ, ha_mul⟩ := havg
  have hb_mul := lemma_3_4_shift_bob_lb hnpos part σ ha_mul
  obtain ⟨ha_bits, hb_bits⟩ := dataBits_card_ge part hbal
  have hknop := shift_knop_relax_holds_ge_24 n hn
  have hk_le : n / 2 - Nat.clog 2 n ≤ (n + Nat.clog 2 n) / 2 - Nat.clog 2 n := by omega
  have ha_knop : n ^ 2 ≤ 8 * n * (aliceWindow hnpos part σ).card := by
    have h1 : (n / 2) * (n / 2 - Nat.clog 2 n) ≤ n * (aliceWindow hnpos part σ).card :=
      calc (n / 2) * (n / 2 - Nat.clog 2 n)
          ≤ (n / 2) * (aliceDataBits part).card :=
              Nat.mul_le_mul_left _ (hk_le.trans ha_bits)
        _ ≤ n * (aliceWindow hnpos part σ).card := ha_mul
    nlinarith
  have hb_knop : n ^ 2 ≤ 8 * n * (bobWindow hnpos part σ).card := by
    have hhalf : n / 2 ≤ n - n / 2 := by omega
    have h1 : (n / 2) * (n / 2 - Nat.clog 2 n) ≤ n * (bobWindow hnpos part σ).card :=
      calc (n / 2) * (n / 2 - Nat.clog 2 n)
          ≤ (n - n / 2) * (bobDataBits part).card :=
              Nat.mul_le_mul hhalf (hk_le.trans hb_bits)
        _ ≤ n * (bobWindow hnpos part σ).card := hb_mul
    nlinarith
  have hA8 : n ≤ 8 * (aliceWindow hnpos part σ).card := by nlinarith
  have hB8 : n ≤ 8 * (bobWindow hnpos part σ).card := by nlinarith
  exact ⟨σ, by omega, by omega, hA8, hB8⟩

/-- **Knop `Theorem 3.2` (`LowerBoundCommMeasure` Lifting for Easily Paddable Families):**
For every `LowerBoundCommMeasure` `μ`, if `F` is easily paddable from `(G, partG)` relative to
`shiftBasePartition` at scale `scale n` with `G.numVars (scale n) ≤ 2 * (F.numVars n / 8)` and
`(partG (scale n)).IsBalanced`, and `24 ≤ F.numVars n`, then every balanced partition `Π` of
`shiftFn (F.fn n)` satisfies `μ.cost (G.fn (scale n)) (partG (scale n)) ≤ μ.cost (shiftFn (F.fn n)) Π`. -/
theorem theorem_3_2_shift_lower_bound (μ : LowerBoundCommMeasure)
    (F G : BestPartFamily) (partG : ∀ m, VarPartition (G.numVars m)) (scale : Nat → Nat)
    (hpad : IsEasilyPaddable F (fun n => shiftBasePartition (F.numVars n)) G partG scale)
    (hbalG : ∀ m, (partG m).IsBalanced)
    (hscale : ∀ n, G.numVars (scale n) ≤ 2 * (F.numVars n / 8))
    (n : Nat) (hn : 24 ≤ F.numVars n) (part : VarPartition (shiftNumVars (F.numVars n)))
    (hbal : part.IsBalanced) :
    μ.cost (G.fn (scale n)) (partG (scale n)) ≤ μ.cost (shiftFn (F.fn n)) part := by
  let N := F.numVars n
  have hNpos : 0 < N := by omega
  obtain ⟨σ, hA_div, hB_div, -, -⟩ := theorem_3_2_shift_balance (n := N) hn part hbal
  let m := scale n
  let SA : Finset (Fin N) := aliceWindow hNpos part σ
  let SB : Finset (Fin N) := bobWindow hNpos part σ
  have hSA_side : ∀ i ∈ SA, (shiftBasePartition N).side i = false := by
    intro i hi
    have hiL : i ∈ shiftL0 N := (Finset.mem_filter.mp hi).1
    have hlt : i.val < N / 2 := (Finset.mem_filter.mp hiL).2
    dsimp [shiftBasePartition]
    rw [decide_eq_false_iff_not]; omega
  have hSB_side : ∀ i ∈ SB, (shiftBasePartition N).side i = true := by
    intro i hi
    have hiR : i ∈ shiftR0 N := (Finset.mem_filter.mp hi).1
    have hge : N / 2 ≤ i.val := (Finset.mem_filter.mp hiR).2
    dsimp [shiftBasePartition]
    exact decide_eq_true hge
  have hm_le := hscale n
  have hcnt_le : ∀ b : Bool, (partG m).sideCount b ≤ N / 8 := by
    intro b
    have hbal_m := (hbalG m).sideCount_le b
    dsimp only [m] at hbal_m ⊢
    omega
  obtain ⟨c_F, ι_F, hι_inj, hι_mem, hfn_eq⟩ :=
    hpad n SA SB hSA_side hSB_side ((hcnt_le false).trans hA_div) ((hcnt_le true).trans hB_div)
  let l := Nat.clog 2 N
  have hσ_lt : σ.val < 2 ^ l := lt_of_lt_of_le σ.isLt (Nat.le_pow_clog (by decide : 1 < 2) N)
  let s_bits : Fin l → Bool := natToBits l σ.val
  let ι : Fin (G.numVars m) → Fin (shiftNumVars N) :=
    fun j => Fin.castAdd l (shiftIndex hNpos σ.val (ι_F j))
  have hι : Function.Injective ι := by
    intro a b hab
    apply hι_inj
    apply (shiftIndex_bijective hNpos σ.val).1
    exact Fin.ext (by simpa [ι] using congrArg Fin.val hab)
  have hside : ∀ j : Fin (G.numVars m), (partG m).side j = part.side (ι j) := by
    intro j
    have hmem := hι_mem j
    cases hs : (partG m).side j
    · split_ifs at hmem with hs'
      · have hfa := (Finset.mem_filter.mp hmem).2
        simp only [aliceDataBits, Finset.mem_filter, Finset.mem_univ, true_and] at hfa
        exact hfa.symm
      · exact absurd hs hs'
    · split_ifs at hmem with hs'
      · rw [hs] at hs'; cases hs'
      · have hfb := (Finset.mem_filter.mp hmem).2
        simp only [bobDataBits, Finset.mem_filter, Finset.mem_univ, true_and] at hfb
        exact hfb.symm
  let c : Fin (shiftNumVars N) → Bool := fun r =>
    if hlt : r.val < N then
      let inv_i := (Equiv.ofBijective (shiftIndex hNpos σ.val)
        (shiftIndex_bijective hNpos σ.val)).symm ⟨r.val, hlt⟩
      c_F inv_i
    else
      s_bits ⟨r.val - N, by have hr := r.isLt; dsimp [shiftNumVars] at hr; omega⟩
  have hres := lowerBound_injective_restrict μ (shiftFn (F.fn n)) part (partG m) c ι hι hside
  have hfun_eq : (fun x : Fin (G.numVars m) → Bool => shiftFn (F.fn n)
      (fun r => if h : ∃ j, ι j = r then x (Classical.choose h) else c r)) = G.fn m := by
    classical
    funext x
    rw [hfn_eq x]
    dsimp only [shiftFn]
    split_ifs with hNpos'
    swap
    · exact absurd hNpos hNpos'
    congr 1
    funext i
    let e := Equiv.ofBijective (shiftIndex hNpos σ.val) (shiftIndex_bijective hNpos σ.val)
    let r : Fin (shiftNumVars N) := Fin.castAdd l (shiftIndex hNpos σ.val i)
    have hs_eq : (fun j : Fin l => (fun r' => if h : ∃ m', ι m' = r' then
        x (Classical.choose h) else c r') ⟨N + j.val, by dsimp [shiftNumVars]; omega⟩) = s_bits := by
      funext j
      have hnex : ¬ ∃ m', ι m' = ⟨N + j.val, by dsimp [shiftNumVars]; omega⟩ := by
        rintro ⟨m', hm'⟩
        have hlt := (shiftIndex hNpos σ.val (ι_F m')).isLt
        have hval : (shiftIndex hNpos σ.val (ι_F m')).val = N + j.val := by
          simpa [ι] using congrArg Fin.val hm'
        omega
      simp only [hnex, ↓reduceDIte, c, show ¬ N + j.val < N by omega]
      congr 1; apply Fin.ext; simp
    have hbits_eq : bitsToNat l (fun j => (fun r' => if h : ∃ m', ι m' = r' then
        x (Classical.choose h) else c r') ⟨N + j.val, by dsimp [shiftNumVars]; omega⟩) = σ.val := by
      rw [hs_eq]
      exact bitsToNat_natToBits l σ.val hσ_lt
    have hshift_eq : shiftIndex hNpos' (bitsToNat l (fun j => (fun r' =>
        if h : ∃ m', ι m' = r' then x (Classical.choose h) else c r')
          ⟨F.numVars n + j.val, by dsimp [shiftNumVars]; omega⟩)) i =
        shiftIndex hNpos σ.val i := by
      exact congrArg (fun k => shiftIndex hNpos k i) hbits_eq
    have hidx_eq : Fin.castAdd (Nat.clog 2 (F.numVars n)) (shiftIndex hNpos' (bitsToNat
        (Nat.clog 2 (F.numVars n)) fun j =>
          if h : ∃ j_1, ι j_1 = ⟨F.numVars n + j.val, by dsimp only [N, shiftNumVars] at *; omega⟩ then
            x (Classical.choose h) else c ⟨F.numVars n + j.val, by dsimp only [N, shiftNumVars] at *; omega⟩) i) =
        r := by
      rw [hshift_eq]
    rw [hidx_eq]
    by_cases hexF : ∃ j, ι_F j = i
    · obtain ⟨j, hj⟩ := hexF
      have hexI : ∃ m', ι m' = r := ⟨j, by dsimp [ι, r]; rw [hj]⟩
      simp only [show ∃ j, ι_F j = i from ⟨j, hj⟩, ↓reduceDIte, hexI]
      have hm_eq : Classical.choose hexI = j := by
        apply hι
        rw [Classical.choose_spec hexI]
        dsimp [ι, r]; rw [hj]
      have hj_eq : Classical.choose (show ∃ j', ι_F j' = i from ⟨j, hj⟩) = j :=
        hι_inj ((Classical.choose_spec (show ∃ j', ι_F j' = i from ⟨j, hj⟩)).trans hj.symm)
      rw [hm_eq, hj_eq]
    · have hnexI : ¬ ∃ m', ι m' = r := by
        rintro ⟨m', hm'⟩
        apply hexF
        refine ⟨m', (shiftIndex_bijective hNpos σ.val).1 ?_⟩
        exact Fin.ext (by simpa [ι, r] using congrArg Fin.val hm')
      simp only [hexF, ↓reduceDIte, hnexI, c, show r.val < N from (shiftIndex hNpos σ.val i).isLt]
      congr 1
      apply e.injective
      have hr_eq : (⟨r.val, (shiftIndex hNpos σ.val i).isLt⟩ : Fin N) = shiftIndex hNpos σ.val i :=
        Fin.ext rfl
      change e (e.symm ⟨r.val, (shiftIndex hNpos σ.val i).isLt⟩) = e i
      rw [hr_eq, Equiv.apply_symm_apply]
      rfl
  rw [hfun_eq] at hres
  exact hres

/-- **Knop `Theorem 3.5` (General Rotated-Partition Upper Bound):**
For every `FormalCommMeasure` `μ`, `f : (Fin n → Bool) → Bool` (`n ≥ 1`), and partition
`Π : VarPartition (shiftNumVars n)`, revealing the `⌈log₂ n⌉` shift bits yields a cyclic
shift `k` such that `μ.cost (shiftFn f) Π ≤ μ.cost f (rotatePartition Π_data k) + ⌈log₂ n⌉`. -/
theorem theorem_3_5_shifted_partition (μ : FormalCommMeasure) {n : Nat} (hn : 0 < n)
    (f : (Fin n → Bool) → Bool) (part : VarPartition (shiftNumVars n)) :
    ∃ k : Nat,
      let partData : VarPartition n := ⟨fun i => part.side (Fin.castAdd (Nat.clog 2 n) i)⟩
      μ.cost (shiftFn f) part ≤ μ.cost f (rotatePartition partData k) + Nat.clog 2 n := by
  let l := Nat.clog 2 n
  obtain ⟨c, hc⟩ := μ.reveal_le (n := n) (l := l) (shiftFn f) part
  let k := bitsToNat l c
  let partData : VarPartition n := ⟨fun i => part.side (Fin.castAdd l i)⟩
  let partRot := rotatePartition partData k
  refine ⟨k, ?_⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (shiftIndex hn k) (shiftIndex_bijective hn k)
  let g : (Fin n → Bool) → Bool := fun y => f (fun i => y (σ i))
  have hperm : μ.cost g partData = μ.cost f partRot :=
    μ.perm_eq f partRot partData σ (fun j => by simp [partRot, rotatePartition, hn, σ])
  have hdum : μ.cost (fun z : Fin (n + l) → Bool => g (fun j => z (Fin.castAdd l j))) part =
      μ.cost g partData :=
    μ.dummy_eq g partData part (Fin.castAdd l) (fun _ _ hab => hab) (fun j => rfl)
  have hfun : (fun z : Fin (n + l) → Bool => shiftFn f (overrideTail z c)) =
      (fun z : Fin (n + l) → Bool => g (fun j => z (Fin.castAdd l j))) := by
    funext z
    dsimp only [shiftFn, g]
    simp only [hn, ↓reduceDIte]
    have htail : (fun j : Fin l => overrideTail z c ⟨n + j.val, by omega⟩) = c := by
      funext j
      have hnot : ¬ n + j.val < n := by omega
      simp only [overrideTail, hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    change f (fun i => overrideTail z c (Fin.castAdd l (shiftIndex hn (bitsToNat l _) i))) = _
    erw [htail]
    congr 1; funext i
    have hlt : (Fin.castAdd l (shiftIndex hn (bitsToNat l c) i)).val < n :=
      (shiftIndex hn (bitsToNat l c) i).isLt
    simp only [overrideTail, hlt, ↓reduceDIte]
    rfl
  calc μ.cost (shiftFn f) part
      ≤ μ.cost (fun z => shiftFn f (overrideTail z c)) part + l := hc
    _ = μ.cost (fun z => g (fun j => z (Fin.castAdd l j))) part + l := by rw [hfun]
    _ = μ.cost g partData + l := by rw [hdum]
    _ = μ.cost f partRot + l := by rw [hperm]

/-- **Knop `Theorem 3.5` (Balanced Upper Bound):** If `μ.cost f Π' ≤ C` holds across every
balanced partition `Π' : VarPartition n`, then `bestCommCost μ (shiftFn f) ≤ C + ⌈log₂ n⌉`. -/
theorem theorem_3_5_balanced_ub (μ : FormalCommMeasure) {n : Nat} (hn : 0 < n)
    (f : (Fin n → Bool) → Bool) (C : Nat)
    (hbal_ub : ∀ part' : VarPartition n, part'.IsBalanced → μ.cost f part' ≤ C) :
    bestCommCost μ.toLowerBoundCommMeasure (shiftFn f) ≤ C + Nat.clog 2 n := by
  let ext := extendBalancedPartition (stdBalancedPartition n) (Nat.clog 2 n)
  have hext_bal : ext.IsBalanced :=
    extendBalancedPartition_isBalanced (stdBalancedPartition_isBalanced n) (Nat.clog 2 n)
  obtain ⟨k, hk⟩ := theorem_3_5_shifted_partition μ hn f ext
  dsimp only at hk
  have hdata_eq : (⟨fun i => ext.side (Fin.castAdd (Nat.clog 2 n) i)⟩ : VarPartition n) =
      stdBalancedPartition n := by
    congr 1
    funext i
    dsimp [ext, extendBalancedPartition]
    simp only [i.isLt]
    rfl
  rw [hdata_eq] at hk
  have hrot_bal := rotatePartition_isBalanced (stdBalancedPartition_isBalanced n) k
  exact (bestCommCost_le_of_balanced _ (shiftFn f) hext_bal).trans
    (hk.trans (Nat.add_le_add_right (hbal_ub _ hrot_bal) _))

/-- **Knop `Theorem 3.5` (Universal Upper Bound):** If `μ.cost f Π' ≤ C` holds across all
partitions `Π' : VarPartition n`, then `μ.cost (shiftFn f) Π ≤ C + ⌈log₂ n⌉` for every `Π`. -/
theorem theorem_3_5_universal_ub (μ : FormalCommMeasure) {n : Nat} (hn : 0 < n)
    (f : (Fin n → Bool) → Bool) (C : Nat)
    (huniv : ∀ part' : VarPartition n, μ.cost f part' ≤ C)
    (part : VarPartition (shiftNumVars n)) :
    μ.cost (shiftFn f) part ≤ C + Nat.clog 2 n := by
  obtain ⟨k, hk⟩ := theorem_3_5_shifted_partition μ hn f part
  exact hk.trans (Nat.add_le_add_right (huniv _) _)

/-- Periodic balanced partition of `4k + ℓ` bits with period `2k` on data bits
(`[0..k-1]` = Alice, `[k..2k-1]` = Bob, `[2k..3k-1]` = Alice, `[3k..4k-1]` = Bob),
causing every antipodal coordinate pair `(j, j + 2k)` to land on the same player under every shift. -/
def periodicBalancedPartition (k l : Nat) : VarPartition (2 * k + 2 * k + l) :=
  let base : VarPartition (2 * k + 2 * k) := ⟨fun i => decide (k ≤ i.val % (2 * k))⟩
  extendBalancedPartition base l

/-- `periodicBalancedPartition k ℓ` is balanced for every `k ≥ 1` and `ℓ`. -/
theorem periodicBalancedPartition_isBalanced {k : Nat} (hk : 0 < k) (l : Nat) :
    (periodicBalancedPartition k l).IsBalanced := by
  let base : VarPartition (2 * k + 2 * k) := ⟨fun i => decide (k ≤ i.val % (2 * k))⟩
  have hbase_bal : base.IsBalanced := by
    have heq_f : (Finset.univ.filter fun i : Fin (2 * k + 2 * k) =>
        decide (k ≤ i.val % (2 * k)) = false).card = 2 * k := by
      let S : Finset (Fin (2 * k + 2 * k)) := Finset.univ.filter fun i => i.val % (2 * k) < k
      have heq_set : (Finset.univ.filter fun i : Fin (2 * k + 2 * k) =>
          decide (k ≤ i.val % (2 * k)) = false) = S := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]
        omega
      rw [heq_set]
      refine (Finset.card_bij (fun i _ => (i.val / (2 * k) * k + i.val % (2 * k) : Nat))
        (fun i hi => by
          have hlt := (Finset.mem_filter.mp hi).2
          have hdiv : i.val / (2 * k) ≤ 1 := by
            have := i.isLt
            have hlt2 : i.val / (2 * k) < 2 := Nat.div_lt_of_lt_mul (by omega)
            omega
          have hmul : i.val / (2 * k) * k ≤ k := by nlinarith
          exact Finset.mem_range.mpr (by omega))
        (fun a ha b hb hab => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          let qa := a.val / (2 * k)
          let qb := b.val / (2 * k)
          let ra := a.val % (2 * k)
          let rb := b.val % (2 * k)
          have hda : qa * (2 * k) + ra = a.val := by
            dsimp [qa, ra]; rw [Nat.mul_comm]; exact Nat.div_add_mod a.val (2 * k)
          have hdb : qb * (2 * k) + rb = b.val := by
            dsimp [qb, rb]; rw [Nat.mul_comm]; exact Nat.div_add_mod b.val (2 * k)
          have hra : ra < k := ha'
          have hrb : rb < k := hb'
          have hsum_eq : qa * k + ra = qb * k + rb := hab
          have hq_eq : qa = qb := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
            · have hle := Nat.mul_le_mul_right k hlt
              rw [Nat.succ_mul] at hle
              nlinarith
            · have hle := Nat.mul_le_mul_right k hlt
              rw [Nat.succ_mul] at hle
              nlinarith
          have hr_eq : ra = rb := by rw [hq_eq] at hsum_eq; omega
          exact Fin.ext (by rw [← hda, ← hdb, hq_eq, hr_eq]))
        (fun r hr => by
          rw [Finset.mem_range] at hr
          let q := r / k
          let rem := r % k
          have hq : q < 2 := Nat.div_lt_of_lt_mul (by omega)
          have hrem : rem < k := Nat.mod_lt r hk
          have hmul_le : q * (2 * k) ≤ 2 * k := by nlinarith
          let i : Fin (2 * k + 2 * k) := ⟨q * (2 * k) + rem, by omega⟩
          have hmod : i.val % (2 * k) = rem := by
            dsimp only [i]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hdiv : i.val / (2 * k) = q := by
            dsimp only [i]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
            omega
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          rw [hdiv, hmod]
          dsimp only [q, rem]
          rw [Nat.mul_comm]
          exact Nat.div_add_mod r k)).trans (Finset.card_range (2 * k))
    have hadd := base.sideCount_add
    have hc0 : base.sideCount false = 2 * k := heq_f
    exact ⟨by omega, by omega⟩
  exact extendBalancedPartition_isBalanced hbase_bal l

/-- **Single-Shift `§3.1` Obstruction Theorem (`shift_periodic_pair_cc_le`):**
For ANY coordinatewise two-party disjunction `f x y = decide (∃ j < 2k, op (x j) (y j) = true)`
(covering `NEQ_{2k}` via `op = bne` and `¬ DISJ_{2k}` via `op = and`), under
`periodicBalancedPartition k`, every shift `σ` keeps every matched pair `(x_j, y_j)` on the SAME
player, so deterministic cost is at most `Nat.clog 2 (4 * k) + 2` (inside `P_op`). -/
theorem shift_periodic_pair_cc_le {k : Nat} (hk : 0 < k) (op : Bool → Bool → Bool) :
    let f : (Fin (2 * k) → Bool) → (Fin (2 * k) → Bool) → Bool :=
      fun x y => decide (∃ j : Fin (2 * k), op (x j) (y j) = true)
    let N := 2 * k + 2 * k
    detCommMeasure.cost (shiftFn (uncurryTwoParty f))
      (periodicBalancedPartition k (Nat.clog 2 N)) ≤ Nat.clog 2 N + 2 := by
  intro f N
  let part : VarPartition (shiftNumVars N) := periodicBalancedPartition k (Nat.clog 2 N)
  have hNpos : 0 < N := by dsimp [N]; omega
  change detCommMeasure.cost (shiftFn (uncurryTwoParty f)) part ≤ Nat.clog 2 N + 2
  rw [detCommMeasure_cost_le_iff]
  let l := Nat.clog 2 N
  let prot : DetCommProtocol part.AliceInput part.BobInput Bool :=
    exchangeTailProtocol part id id fun s =>
      let σ := bitsToNat l s
      let aliceBit (xA : part.AliceInput) : Bool :=
        decide (∃ j : Fin (2 * k),
          ∃ (ha : part.side (Fin.castAdd l (shiftIndex hNpos σ ⟨j.val, by dsimp [N]; omega⟩)) = false)
            (hb : part.side (Fin.castAdd l (shiftIndex hNpos σ
              ⟨2 * k + j.val, by dsimp [N]; omega⟩)) = false),
            op (xA ⟨Fin.castAdd l (shiftIndex hNpos σ ⟨j.val, by dsimp [N]; omega⟩), ha⟩)
               (xA ⟨Fin.castAdd l (shiftIndex hNpos σ ⟨2 * k + j.val, by dsimp [N]; omega⟩), hb⟩) =
              true)
      let bobBit (yB : part.BobInput) : Bool :=
        decide (∃ j : Fin (2 * k),
          ∃ (ha : part.side (Fin.castAdd l (shiftIndex hNpos σ ⟨j.val, by dsimp [N]; omega⟩)) = true)
            (hb : part.side (Fin.castAdd l (shiftIndex hNpos σ
              ⟨2 * k + j.val, by dsimp [N]; omega⟩)) = true),
            op (yB ⟨Fin.castAdd l (shiftIndex hNpos σ ⟨j.val, by dsimp [N]; omega⟩), ha⟩)
               (yB ⟨Fin.castAdd l (shiftIndex hNpos σ ⟨2 * k + j.val, by dsimp [N]; omega⟩), hb⟩) =
              true)
      .alice aliceBit
        (.bob bobBit (.leaf false) (.leaf true))
        (.leaf true)
  refine ⟨prot, ?_, fun xA yB => ?_⟩
  · exact exchangeTailProtocol_ccCost_le part id id _ 2 fun _ => le_rfl
  · dsimp only [prot]
    erw [exchangeTailProtocol_eval (part := part)]
    dsimp only [DetCommProtocol.eval, id]
    have hite_or : ∀ a b : Bool,
        (if a = true then true else if b = true then true else false) = (a || b) := by
      decide
    rw [hite_or]
    let z : Fin (shiftNumVars N) → Bool := part.combine xA yB
    let s : Fin l → Bool := extractTail z
    let σ : Nat := bitsToNat l s
    have hsigma_def : bitsToNat l (@extractTail N l
        (@VarPartition.combine (N + l) part xA yB)) = σ := rfl
    have hside_lt : ∀ u : Fin N, part.side (Fin.castAdd l u) = decide (k ≤ u.val % (2 * k)) := by
      intro u
      have hu_lt : (Fin.castAdd l u).val < 2 * k + 2 * k := by dsimp [Fin.castAdd]; exact u.isLt
      dsimp only [part, periodicBalancedPartition, extendBalancedPartition]
      simp only [hu_lt, ↓reduceDIte]
      rfl
    have hsame : ∀ j : Fin (2 * k),
        part.side (Fin.castAdd l (shiftIndex hNpos σ ⟨j.val, by dsimp [N]; omega⟩)) =
        part.side (Fin.castAdd l (shiftIndex hNpos σ ⟨2 * k + j.val, by dsimp [N]; omega⟩)) := by
      intro j
      rw [hside_lt, hside_lt, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      dsimp only [shiftIndex]
      have hdvd : 2 * k ∣ N := ⟨2, by dsimp [N]; ring⟩
      have hmod1 : ((j.val + σ) % N) % (2 * k) = (j.val + σ) % (2 * k) :=
        Nat.mod_mod_of_dvd _ hdvd
      have hmod2 : ((2 * k + j.val + σ) % N) % (2 * k) = (j.val + σ) % (2 * k) := by
        rw [Nat.mod_mod_of_dvd _ hdvd, show 2 * k + j.val + σ = 2 * k + (j.val + σ) by omega,
          Nat.add_mod_left]
      rw [hmod1, hmod2]
    have hev_eq : evalUnderPartition (shiftFn (uncurryTwoParty f)) part xA yB =
        f (fun j => z (Fin.castAdd l (shiftIndex hNpos σ ⟨j.val, by dsimp [N]; omega⟩)))
          (fun j => z (Fin.castAdd l (shiftIndex hNpos σ ⟨2 * k + j.val, by dsimp [N]; omega⟩))) := by
      dsimp only [evalUnderPartition, shiftFn]
      split_ifs with hNpos'
      swap
      · exact absurd hNpos hNpos'
      rfl
    have hcombineA : ∀ (idx : Fin (shiftNumVars N)) (h : part.side idx = false),
        z idx = xA ⟨idx, h⟩ := by
      intro idx h
      dsimp only [z, VarPartition.combine]
      split_ifs
      rfl
    have hcombineB : ∀ (idx : Fin (shiftNumVars N)) (h : part.side idx = true),
        z idx = yB ⟨idx, h⟩ := by
      intro idx h
      dsimp only [z, VarPartition.combine]
      split_ifs with h'
      · rw [h] at h'; cases h'
      · rfl
    erw [hev_eq, hsigma_def]
    dsimp only [f]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨j, ha, hb, hop⟩ | ⟨j, ha, hb, hop⟩)
      · refine ⟨j, ?_⟩
        erw [hcombineA _ ha, hcombineA _ hb]
        exact hop
      · refine ⟨j, ?_⟩
        erw [hcombineB _ ha, hcombineB _ hb]
        exact hop
    · rintro ⟨j, hj⟩
      have hsame_j := hsame j
      cases ha : part.side (Fin.castAdd l (shiftIndex hNpos σ ⟨j.val, by dsimp [N]; omega⟩))
      · have hb : part.side (Fin.castAdd l (shiftIndex hNpos σ ⟨2 * k + j.val, by dsimp [N]; omega⟩)) =
            false := hsame_j.symm.trans ha
        refine Or.inl ⟨j, ha, hb, ?_⟩
        erw [← hcombineA _ ha, ← hcombineA _ hb]
        exact hj
      · have hb : part.side (Fin.castAdd l (shiftIndex hNpos σ ⟨2 * k + j.val, by dsimp [N]; omega⟩)) =
            true := hsame_j.symm.trans ha
        refine Or.inr ⟨j, ha, hb, ?_⟩
        erw [← hcombineB _ ha, ← hcombineB _ hb]
        exact hj

end ShiftTransform

/-! ## Section 3: `§3.2` Segerlind `GF(2^t)` Affine Transform `S_{⊕}` -/

section SegerlindTransform

/-- Total input variable count `2^t + 2t` of the Knop `§3.2` Segerlind affine transform `S_{⊕}`. -/
def segerlindNumVars (t : Nat) : Nat :=
  2 ^ t + 2 * t

/-- Canonical bijection `Fin (2^t) ≃ GaloisField 2 t` for `t ≠ 0`. -/
noncomputable def gfEquivFin (t : Nat) (ht : t ≠ 0) : Fin (2 ^ t) ≃ GaloisField 2 t := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 t) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 t) = 2 ^ t := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 t ht
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Canonical bijection `(Fin t → Bool) ≃ GaloisField 2 t` for `t ≠ 0`. -/
noncomputable def gfVecEquiv (t : Nat) (ht : t ≠ 0) : (Fin t → Bool) ≃ GaloisField 2 t where
  toFun b := gfEquivFin t ht ⟨bitsToNat t b, bitsToNat_lt t b⟩
  invFun u := natToBits t ((gfEquivFin t ht).symm u).val
  left_inv b := by
    have hsymm : (gfEquivFin t ht).symm (gfEquivFin t ht ⟨bitsToNat t b, bitsToNat_lt t b⟩) =
        ⟨bitsToNat t b, bitsToNat_lt t b⟩ := Equiv.symm_apply_apply _ _
    dsimp only
    rw [hsymm]
    exact natToBits_bitsToNat t b
  right_inv u := by
    have hlt := ((gfEquivFin t ht).symm u).isLt
    have hrt := bitsToNat_natToBits t ((gfEquivFin t ht).symm u).val hlt
    apply (gfEquivFin t ht).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Fin.ext hrt

/-- `i`-th disjoint bucket `I_i ⊆ Fin (2^t)` of size `k` (`[i*k, (i+1)*k)`). -/
def segerlindBucket (n k t : Nat) (i : Fin n) : Finset (Fin (2 ^ t)) :=
  Finset.univ.filter fun u : Fin (2 ^ t) => i.val * k ≤ u.val ∧ u.val < (i.val + 1) * k

/-- Buckets `I_{i₁}` and `I_{i₂}` are disjoint whenever `i₁ ≠ i₂`. -/
theorem segerlindBucket_disjoint {n k t : Nat} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    Disjoint (segerlindBucket n k t i₁) (segerlindBucket n k t i₂) := by
  dsimp only [segerlindBucket]
  rw [Finset.disjoint_filter]
  intro u _ h1 h2
  have hval : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
  · have hm : (i₁.val + 1) * k ≤ i₂.val * k := Nat.mul_le_mul_right k hlt
    omega
  · have hm : (i₂.val + 1) * k ≤ i₁.val * k := Nat.mul_le_mul_right k hlt
    omega

/-- Each bucket `segerlindBucket n k t i` has exact cardinality `k` when `n * k ≤ 2^t`. -/
theorem segerlindBucket_card {n k t : Nat} (hnk : n * k ≤ 2 ^ t) (i : Fin n) :
    (segerlindBucket n k t i).card = k := by
  dsimp only [segerlindBucket]
  have hik : (i.val + 1) * k ≤ 2 ^ t :=
    (Nat.mul_le_mul_right k i.isLt).trans hnk
  have hmul : (i.val + 1) * k = i.val * k + k := Nat.succ_mul i.val k
  refine (Finset.card_bij (fun u hu =>
      (⟨u.val - i.val * k, by have h := (Finset.mem_filter.mp hu).2; omega⟩ : Fin k))
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
    (fun j _ => by
      have hj := j.isLt
      refine ⟨(⟨i.val * k + j.val, by omega⟩ : Fin (2 ^ t)), ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega)).trans (Finset.card_univ.trans (Fintype.card_fin k))

/-- The Knop `§3.2` Segerlind `GF(2^t)` affine transform `S_{⊕}(f)`: inputs consist of a
field-indexed vector `z : Fin (2^t) → Bool` and two affine parameters `(a, b) ∈ GF(2^t)^2`
encoded in the trailing `2t` bits, setting `x_i := ⊕_{u : a·u + b ∈ I_i} z_u`. -/
noncomputable def segerlindFn {n : Nat} (f : (Fin n → Bool) → Bool) (k t : Nat)
    (z : Fin (segerlindNumVars t) → Bool) : Bool :=
  if ht : t ≠ 0 ∧ n * k ≤ 2 ^ t then
    let e := gfEquivFin t ht.1
    let ev := gfVecEquiv t ht.1
    let a := ev (fun j => z ⟨2 ^ t + j.val, by dsimp [segerlindNumVars]; omega⟩)
    let b := ev (fun j => z ⟨2 ^ t + t + j.val, by dsimp [segerlindNumVars]; omega⟩)
    f (fun i =>
      decide (Odd (Finset.univ.filter fun u : Fin (2 ^ t) =>
        z (Fin.castAdd (2 * t) u) = true ∧
        e.symm (a * e u + b) ∈ segerlindBucket n k t i).card))
  else
    false

/-- Lift a `BestPartFamily` via the Knop `§3.2` Segerlind affine transform `S_{⊕}` with canonical
parameters `k = 100 · numVars m` and `t = max 6 ⌈log₂(numVars m · k)⌉`. -/
noncomputable def segerlindFamily (F : BestPartFamily) : BestPartFamily where
  numVars m := segerlindNumVars (max 6 (Nat.clog 2 (F.numVars m * (100 * F.numVars m))))
  fn m := segerlindFn (F.fn m) (100 * F.numVars m)
    (max 6 (Nat.clog 2 (F.numVars m * (100 * F.numVars m))))

/-- Two-party XOR composition `f ∘ ⊕_2 : {0,1}^n × {0,1}^n → {0,1}` under `stdPartition n n`. -/
def xorCompose {n : Nat} (f : (Fin n → Bool) → Bool) : (Fin (n + n) → Bool) → Bool :=
  uncurryTwoParty fun x y => f (fun i => xor (x i) (y i))

/-- Finite space `(𝔽 \ {0}) × 𝔽` of invertible affine maps `u ↦ a * u + b` over field `𝔽`. -/
def affineSpace (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] : Finset (𝔽 × 𝔽) :=
  (Finset.univ.erase (0 : 𝔽)) ×ˢ (Finset.univ : Finset 𝔽)

/-- Exact cardinality `|affineSpace 𝔽| = (q - 1) * q`. -/
theorem affineSpace_card (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] :
    (affineSpace 𝔽).card = (Fintype.card 𝔽 - 1) * Fintype.card 𝔽 := by
  dsimp only [affineSpace]
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

/-- Exact marginal count: for every `v : 𝔽` and `Γ : Finset 𝔽`, exactly `(q - 1) · |Γ|`
invertible affine pairs `(a, b)` map `v` into `Γ`. -/
theorem lemma_3_8_affine_hit_card {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (Γ : Finset 𝔽) (v : 𝔽) :
    ((affineSpace 𝔽).filter fun p => p.1 * v + p.2 ∈ Γ).card =
      (Fintype.card 𝔽 - 1) * Γ.card := by
  refine (Finset.card_bij (fun p _ => (p.1, p.1 * v + p.2))
    (fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have hpS : p.1 ∈ Finset.univ.erase (0 : 𝔽) := (Finset.mem_product.mp hp'.1).1
      exact Finset.mem_product.mpr ⟨hpS, hp'.2⟩)
    (fun p₁ _ p₂ _ h => by
      have h1 : p₁.1 = p₂.1 := (Prod.mk.injEq _ _ _ _).mp h |>.1
      have h2 : p₁.1 * v + p₁.2 = p₂.1 * v + p₂.2 := (Prod.mk.injEq _ _ _ _).mp h |>.2
      rw [h1] at h2
      exact Prod.ext h1 (add_left_cancel h2))
    (fun ag hag => by
      obtain ⟨ha, hg⟩ := Finset.mem_product.mp hag
      refine ⟨(ag.1, ag.2 - ag.1 * v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨ha, Finset.mem_univ _⟩, by simp only; ring_nf; exact hg⟩, ?_⟩
      exact Prod.ext rfl (by ring))).trans ?_
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

/-- Exact pairwise count: for distinct `v₁ ≠ v₂ : 𝔽`, exactly `|Γ| · (|Γ| - 1)` invertible affine
pairs `(a, b)` map both `v₁` and `v₂` into `Γ`. -/
theorem lemma_3_8_affine_pair_card {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (Γ : Finset 𝔽) {v₁ v₂ : 𝔽} (hv : v₁ ≠ v₂) :
    ((affineSpace 𝔽).filter fun p => p.1 * v₁ + p.2 ∈ Γ ∧ p.1 * v₂ + p.2 ∈ Γ).card =
      Γ.card * (Γ.card - 1) := by
  have hoff : Γ.offDiag.card = Γ.card * (Γ.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [← hoff]
  refine Finset.card_bij (fun p _ => (p.1 * v₁ + p.2, p.1 * v₂ + p.2))
    (fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have ha0 : p.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp'.1).1).1
      refine Finset.mem_offDiag.mpr ⟨hp'.2.1, hp'.2.2, ?_⟩
      intro heq
      apply hv
      exact mul_left_cancel₀ ha0 (add_right_cancel heq))
    (fun p₁ _ p₂ _ heq => by
      have h1 : p₁.1 * v₁ + p₁.2 = p₂.1 * v₁ + p₂.2 := (Prod.mk.injEq _ _ _ _).mp heq |>.1
      have h2 : p₁.1 * v₂ + p₁.2 = p₂.1 * v₂ + p₂.2 := (Prod.mk.injEq _ _ _ _).mp heq |>.2
      have hdiff : (p₁.1 - p₂.1) * (v₁ - v₂) = 0 := by linear_combination h1 - h2
      have hdv : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hv
      have ha_eq : p₁.1 = p₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hdv)
      rw [ha_eq] at h1
      exact Prod.ext ha_eq (add_left_cancel h1))
    (fun gg hgg => by
      obtain ⟨hg1, hg2, hgne⟩ := Finset.mem_offDiag.mp hgg
      let a : 𝔽 := (gg.1 - gg.2) * (v₁ - v₂)⁻¹
      let b : 𝔽 := gg.1 - a * v₁
      have hdg : gg.1 - gg.2 ≠ 0 := sub_ne_zero.mpr hgne
      have hdv : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hv
      have ha0 : a ≠ 0 := mul_ne_zero hdg (inv_ne_zero hdv)
      have ha_val1 : a * v₁ + b = gg.1 := by dsimp [b]; ring
      have ha_val2 : a * v₂ + b = gg.2 := by
        dsimp [a, b]
        have heq : (gg.1 - gg.2) * (v₁ - v₂)⁻¹ * v₂ + (gg.1 - (gg.1 - gg.2) * (v₁ - v₂)⁻¹ * v₁) =
            gg.1 - (gg.1 - gg.2) * ((v₁ - v₂) * (v₁ - v₂)⁻¹) := by ring
        rw [heq, mul_inv_cancel₀ hdv]
        ring
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩, ?_⟩
      · exact ⟨ha_val1.symm ▸ hg1, ha_val2.symm ▸ hg2⟩
      · exact Prod.ext ha_val1 ha_val2)

/-- **Knop `Lemma 3.8`:** Over uniformly random invertible affine maps `(a, b) ∈ affineSpace 𝔽`
(`q = |𝔽| ≥ 2`), the indicator pair `Y_{v₁}, Y_{v₂}` (`v₁ ≠ v₂`) for hitting `Γ` has exact
covariance `|Γ|(|Γ| - q) / (q²(q - 1)) ≤ 0`. -/
theorem lemma_3_8_affine_covariance {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (hq : 2 ≤ Fintype.card 𝔽) (Γ : Finset 𝔽) {v₁ v₂ : 𝔽} (hv : v₁ ≠ v₂) :
    let S := affineSpace 𝔽
    let q : ℚ := Fintype.card 𝔽
    let N : ℚ := S.card
    let ind (v : 𝔽) (p : 𝔽 × 𝔽) : ℚ := if p.1 * v + p.2 ∈ Γ then 1 else 0
    (∑ p ∈ S, ind v₁ p * ind v₂ p) / N -
        ((∑ p ∈ S, ind v₁ p) / N) * ((∑ p ∈ S, ind v₂ p) / N) =
      ((Γ.card : ℚ) * ((Γ.card : ℚ) - q)) / (q ^ 2 * (q - 1)) ∧
    (∑ p ∈ S, ind v₁ p * ind v₂ p) / N -
        ((∑ p ∈ S, ind v₁ p) / N) * ((∑ p ∈ S, ind v₂ p) / N) ≤ 0 := by
  intro S q N ind
  have hS_card : N = (q - 1) * q := by
    dsimp only [N, S, q]
    rw [affineSpace_card, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum1 : ∑ p ∈ S, ind v₁ p = (q - 1) * (Γ.card : ℚ) := by
    have hs : ∑ p ∈ S, ind v₁ p = ((S.filter fun p => p.1 * v₁ + p.2 ∈ Γ).card : ℚ) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hs, lemma_3_8_affine_hit_card Γ v₁, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum2 : ∑ p ∈ S, ind v₂ p = (q - 1) * (Γ.card : ℚ) := by
    have hs : ∑ p ∈ S, ind v₂ p = ((S.filter fun p => p.1 * v₂ + p.2 ∈ Γ).card : ℚ) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hs, lemma_3_8_affine_hit_card Γ v₂, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum12 : ∑ p ∈ S, ind v₁ p * ind v₂ p = (Γ.card : ℚ) * ((Γ.card : ℚ) - 1) := by
    have hs : ∑ p ∈ S, ind v₁ p * ind v₂ p =
        ((S.filter fun p => p.1 * v₁ + p.2 ∈ Γ ∧ p.1 * v₂ + p.2 ∈ Γ).card : ℚ) := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [ind]; split_ifs <;> simp_all
    rw [hs, lemma_3_8_affine_pair_card Γ hv, Nat.cast_mul]
    rcases Nat.eq_zero_or_pos Γ.card with h0 | hpos
    · simp [h0]
    · rw [Nat.cast_sub hpos, Nat.cast_one]
  have hq0 : q ≠ 0 := by dsimp [q]; positivity
  have hq2 : (2 : ℚ) ≤ q := by dsimp [q]; exact_mod_cast hq
  have hq1 : q - 1 ≠ 0 := by linarith
  have hN0 : N ≠ 0 := by rw [hS_card]; exact mul_ne_zero hq1 hq0
  have hid : (∑ p ∈ S, ind v₁ p * ind v₂ p) / N -
      ((∑ p ∈ S, ind v₁ p) / N) * ((∑ p ∈ S, ind v₂ p) / N) =
      ((Γ.card : ℚ) * ((Γ.card : ℚ) - q)) / (q ^ 2 * (q - 1)) := by
    rw [hsum12, hsum1, hsum2, hS_card]
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hle_univ : (Γ.card : ℚ) ≤ q := by dsimp [q]; exact_mod_cast (Finset.card_le_univ Γ)
  have hnum : (Γ.card : ℚ) * ((Γ.card : ℚ) - q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hle_univ)
  have hden_pos : 0 < q ^ 2 * (q - 1) := by
    have hqm1 : 0 < q - 1 := by linarith
    positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden_pos)

/-- **Knop `Lemma 3.9` (Discrete Chebyshev Inequality in `ℚ`):**
For any finite sample space `Ω` and `X : Ω → ℚ` with mean `μ`,
`#{p ∈ Ω | X p = 0} · μ² ≤ ∑ p ∈ Ω, (X p - μ)²`. -/
theorem lemma_3_9_discrete_chebyshev {α : Type} (Ω : Finset α) (X : α → ℚ) (μ : ℚ) :
    ((Ω.filter fun p => X p = 0).card : ℚ) * μ ^ 2 ≤ ∑ p ∈ Ω, (X p - μ) ^ 2 := by
  have hle : (Ω.filter fun p => X p = 0).card • μ ^ 2 =
      ∑ p ∈ Ω.filter fun p => X p = 0, (X p - μ) ^ 2 := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : X p = 0 := (Finset.mem_filter.mp hp).2
    rw [hp0]; ring
  rw [nsmul_eq_mul] at hle
  rw [hle]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => sq_nonneg _)

-- Helper: `2m ≤ 2^(m - 2)` for every `m ≥ 6`.
private theorem two_mul_le_two_pow_sub_two : ∀ m : Nat, 6 ≤ m → 2 * m ≤ 2 ^ (m - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by decide
  | m + 7, _ => by
      have ih := two_mul_le_two_pow_sub_two (m + 6) (by omega)
      have hpow : 2 ^ (m + 7 - 2) = 2 * 2 ^ (m + 6 - 2) := by
        have : m + 7 - 2 = (m + 6 - 2) + 1 := by omega
        rw [this, Nat.pow_succ]; ring
      omega

/-- **Knop `Lemma 3.10` (`Γ_b` Minimum Size for `t ≥ 6`):**
For `6 ≤ t` and any balanced partition `Π` of `segerlindNumVars t` variables, both Alice's data set
`Γ₀` and Bob's data set `Γ₁` in `GaloisField 2 t` have size at least `2^(t - 2)` (`2^t ≤ 4 · |Γ_b|`). -/
theorem lemma_3_10_segerlind_side_card_lb {t : Nat} (ht : 6 ≤ t)
    (part : VarPartition (segerlindNumVars t)) (hbal : part.IsBalanced) (b : Bool) :
    let Γ : Finset (Fin (2 ^ t)) :=
      Finset.univ.filter fun u : Fin (2 ^ t) => part.side (Fin.castAdd (2 * t) u) = b
    2 ^ (t - 2) ≤ Γ.card ∧ 2 ^ t ≤ 4 * Γ.card ∧ 0 < Γ.card := by
  classical
  intro Γ
  have hsplit : part.sideCount b ≤ Γ.card + 2 * t := by
    dsimp only [VarPartition.sideCount]
    have hun : Finset.univ.filter (fun i : Fin (segerlindNumVars t) => part.side i = b) =
        (Finset.univ.filter fun i : Fin (segerlindNumVars t) => i.val < 2 ^ t ∧ part.side i = b) ∪
        (Finset.univ.filter fun i : Fin (segerlindNumVars t) => ¬ i.val < 2 ^ t ∧ part.side i = b) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hun]
    have h1 := Finset.card_union_le
      (Finset.univ.filter fun i : Fin (segerlindNumVars t) => i.val < 2 ^ t ∧ part.side i = b)
      (Finset.univ.filter fun i : Fin (segerlindNumVars t) => ¬ i.val < 2 ^ t ∧ part.side i = b)
    have hdata :
        (Finset.univ.filter fun i : Fin (segerlindNumVars t) => i.val < 2 ^ t ∧ part.side i = b).card =
        Γ.card := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin (2 ^ t)))
        (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          have hval : (Fin.castAdd (2 * t) (⟨i.val, h.1⟩ : Fin (2 ^ t)) : Fin (segerlindNumVars t)) = i :=
            Fin.ext rfl
          simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hval]
          exact h.2)
        (fun x _ y _ hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
        (fun u hu => by
          refine ⟨(⟨u.val, by dsimp [segerlindNumVars]; omega⟩ : Fin (segerlindNumVars t)), ?_, Fin.ext rfl⟩
          simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have hval : (⟨u.val, by dsimp [segerlindNumVars]; omega⟩ : Fin (segerlindNumVars t)) =
              Fin.castAdd (2 * t) u := Fin.ext rfl
          exact ⟨u.isLt, by rw [hval]; exact hu⟩)
    have htail :
        (Finset.univ.filter fun i : Fin (segerlindNumVars t) => ¬ i.val < 2 ^ t ∧ part.side i = b).card ≤
        2 * t := by
      calc (Finset.univ.filter fun i : Fin (segerlindNumVars t) => ¬ i.val < 2 ^ t ∧ part.side i = b).card
          ≤ (Finset.univ.filter fun i : Fin (segerlindNumVars t) => ¬ i.val < 2 ^ t).card :=
              Finset.card_le_card fun x hx => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact hx.1
        _ = 2 * t := by
            refine (Finset.card_bij (fun i hi => (⟨i.val - 2 ^ t, by
                have := (Finset.mem_filter.mp hi).2
                have hi_lt := i.isLt
                dsimp only [segerlindNumVars] at hi_lt; omega⟩ : Fin (2 * t)))
              (fun _ _ => Finset.mem_univ _)
              (fun x hx y hy hxy => by
                have hx' := (Finset.mem_filter.mp hx).2
                have hy' := (Finset.mem_filter.mp hy).2
                exact Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega))
              (fun j _ => ⟨⟨2 ^ t + j.val, by dsimp [segerlindNumVars]; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by simp)⟩)).trans (Finset.card_univ.trans (Fintype.card_fin (2 * t)))
    omega
  have hbal_le := hbal.le_sideCount b
  change (2 ^ t + 2 * t) / 2 ≤ part.sideCount b at hbal_le
  have hhalf : 2 ^ t / 2 = 2 ^ (t - 1) := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by
      have h1 : t = (t - 1) + 1 := by omega
      calc 2 ^ t = 2 ^ ((t - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 ^ (t - 1) * 2 := Nat.pow_succ _ _
        _ = 2 * 2 ^ (t - 1) := Nat.mul_comm _ _
    omega
  have h2t : 2 * t ≤ 2 ^ (t - 2) := two_mul_le_two_pow_sub_two t ht
  have hsub_pow : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by
    have h1 : t - 1 = (t - 2) + 1 := by omega
    calc 2 ^ (t - 1) = 2 ^ ((t - 2) + 1) := congrArg (2 ^ ·) h1
      _ = 2 ^ (t - 2) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (t - 2) := Nat.mul_comm _ _
  have hpow_full : 2 ^ t = 4 * 2 ^ (t - 2) := by
    have h2 : t = (t - 2) + 2 := by omega
    calc 2 ^ t = 2 ^ ((t - 2) + 2) := congrArg (2 ^ ·) h2
      _ = 2 ^ (t - 2) * 2 ^ 2 := Nat.pow_add _ _ _
      _ = 4 * 2 ^ (t - 2) := by ring
  have h1 : 2 ^ (t - 2) ≤ Γ.card := by omega
  have h2 : 2 ^ t ≤ 4 * Γ.card := by omega
  have hpos : 0 < Γ.card := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h1
  exact ⟨h1, h2, hpos⟩

-- Core finite-field hitting bound: at most `4 / k` fraction of invertible affine maps miss `Γ` on `I`.
private theorem affine_bucket_miss_card_mul_le {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (hq : 2 ≤ Fintype.card 𝔽) (Γ I : Finset 𝔽)
    (hΓ : Fintype.card 𝔽 ≤ 4 * Γ.card) (hΓpos : 0 < Γ.card) (hkpos : 0 < I.card) :
    ((affineSpace 𝔽).filter fun p => ∀ v ∈ I, p.1 * v + p.2 ∉ Γ).card * I.card ≤
      4 * (affineSpace 𝔽).card := by
  let S := affineSpace 𝔽
  let q : ℚ := Fintype.card 𝔽
  let N : ℚ := S.card
  let ind (v : 𝔽) (p : 𝔽 × 𝔽) : ℚ := if p.1 * v + p.2 ∈ Γ then 1 else 0
  let X (p : 𝔽 × 𝔽) : ℚ := ∑ v ∈ I, ind v p
  let μ₀ : ℚ := (Γ.card : ℚ) / q
  let μ : ℚ := (I.card : ℚ) * μ₀
  have hq0 : q ≠ 0 := by dsimp [q]; positivity
  have hq2 : (2 : ℚ) ≤ q := by dsimp [q]; exact_mod_cast hq
  have hq1 : q - 1 ≠ 0 := by linarith
  have hNpos : 0 < N := by
    dsimp only [N, S]; rw [affineSpace_card]
    have hcard_pos : 0 < (Fintype.card 𝔽 - 1) * Fintype.card 𝔽 :=
      Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hcard_pos
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hind_mean : ∀ v : 𝔽, ∑ p ∈ S, ind v p = N * μ₀ := by
    intro v
    have hs : ∑ p ∈ S, ind v p = ((S.filter fun p => p.1 * v + p.2 ∈ Γ).card : ℚ) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hs, lemma_3_8_affine_hit_card Γ v]
    dsimp only [N, S, μ₀, q]
    rw [affineSpace_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  have hX_mean : μ = (∑ p ∈ S, X p) / N := by
    have hs : ∑ p ∈ S, X p = ∑ v ∈ I, ∑ p ∈ S, ind v p := Finset.sum_comm
    rw [hs]
    simp_rw [hind_mean, Finset.sum_const, nsmul_eq_mul]
    dsimp only [μ]
    field_simp
  have hcheb := lemma_3_9_discrete_chebyshev S X μ
  have hmiss_eq :
      (S.filter fun p => ∀ v ∈ I, p.1 * v + p.2 ∉ Γ) = S.filter fun p => X p = 0 := by
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro hno
      dsimp only [X, ind]
      exact Finset.sum_eq_zero fun v hv => by simp [hno v hv]
    · intro hx0 v hv
      by_contra hmem
      have hpos_v : (1 : ℚ) ≤ ind v p := by simp [ind, hmem]
      have hle_sum : ind v p ≤ ∑ w ∈ I, ind w p :=
        Finset.single_le_sum (f := fun w => ind w p)
          (fun w _ => by dsimp [ind]; split_ifs <;> norm_num) hv
      change ∑ w ∈ I, ind w p = 0 at hx0
      linarith
  have hvar_exp : ∑ p ∈ S, (X p - μ) ^ 2 =
      ∑ v₁ ∈ I, ∑ v₂ ∈ I, ∑ p ∈ S, (ind v₁ p - μ₀) * (ind v₂ p - μ₀) := by
    have hX_diff : ∀ p, X p - μ = ∑ v ∈ I, (ind v p - μ₀) := by
      intro p
      dsimp only [X, μ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hX_diff, sq, Finset.sum_mul, Finset.mul_sum]
    calc ∑ p ∈ S, ∑ v₁ ∈ I, ∑ v₂ ∈ I, (ind v₁ p - μ₀) * (ind v₂ p - μ₀)
        = ∑ v₁ ∈ I, ∑ p ∈ S, ∑ v₂ ∈ I, (ind v₁ p - μ₀) * (ind v₂ p - μ₀) := Finset.sum_comm
      _ = ∑ v₁ ∈ I, ∑ v₂ ∈ I, ∑ p ∈ S, (ind v₁ p - μ₀) * (ind v₂ p - μ₀) := by
          refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
  have hcov_bound : ∀ v₁ ∈ I, ∀ v₂ ∈ I,
      ∑ p ∈ S, (ind v₁ p - μ₀) * (ind v₂ p - μ₀) ≤ if v₁ = v₂ then N * μ₀ else 0 := by
    intro v₁ _ v₂ _
    have hid : ∑ p ∈ S, (ind v₁ p - μ₀) * (ind v₂ p - μ₀) =
        (∑ p ∈ S, ind v₁ p * ind v₂ p) - N * μ₀ * μ₀ := by
      have h1 : ∀ p, (ind v₁ p - μ₀) * (ind v₂ p - μ₀) =
          ind v₁ p * ind v₂ p - μ₀ * ind v₁ p - μ₀ * ind v₂ p + μ₀ * μ₀ := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      rw [hind_mean v₁, hind_mean v₂]
      change _ = (∑ p ∈ S, ind v₁ p * ind v₂ p) - N * μ₀ * μ₀
      ring
    rw [hid]
    by_cases heq : v₁ = v₂
    · subst heq
      simp only [↓reduceIte]
      have hsq : ∑ p ∈ S, ind v₁ p * ind v₁ p = ∑ p ∈ S, ind v₁ p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp [ind]; split_ifs <;> ring
      rw [hsq, hind_mean v₁]
      have hnn : 0 ≤ N * μ₀ * μ₀ := by
        dsimp only [μ₀]
        positivity
      linarith
    · simp only [heq, ↓reduceIte]
      have hcov := (lemma_3_8_affine_covariance hq Γ heq).2
      dsimp only at hcov
      have hdiv_le : ((∑ p ∈ S, ind v₁ p * ind v₂ p) - N * μ₀ * μ₀) / N ≤ 0 := by
        have hrew : ((∑ p ∈ S, ind v₁ p * ind v₂ p) - N * μ₀ * μ₀) / N =
            (∑ p ∈ S, ind v₁ p * ind v₂ p) / N -
              ((∑ p ∈ S, ind v₁ p) / N) * ((∑ p ∈ S, ind v₂ p) / N) := by
          rw [hind_mean v₁, hind_mean v₂]
          field_simp
        rw [hrew]; exact hcov
      calc ∑ p ∈ S, ind v₁ p * ind v₂ p - N * μ₀ * μ₀
          = N * (((∑ p ∈ S, ind v₁ p * ind v₂ p) - N * μ₀ * μ₀) / N) := by field_simp
        _ ≤ N * 0 := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hNpos)
        _ = 0 := mul_zero N
  have hvar_le : ∑ p ∈ S, (X p - μ) ^ 2 ≤ N * μ := by
    rw [hvar_exp]
    have hsum1 :
        ∑ v₁ ∈ I, ∑ v₂ ∈ I, ∑ p ∈ S, (ind v₁ p - μ₀) * (ind v₂ p - μ₀) ≤
        ∑ v₁ ∈ I, ∑ v₂ ∈ I, (if v₁ = v₂ then N * μ₀ else 0) :=
      Finset.sum_le_sum fun v₁ hv₁ => Finset.sum_le_sum fun v₂ hv₂ =>
        hcov_bound v₁ hv₁ v₂ hv₂
    have hsum2 : ∑ v₁ ∈ I, ∑ v₂ ∈ I, (if v₁ = v₂ then N * μ₀ else 0) = N * μ := by
      have hinner : ∀ v₁ ∈ I, (∑ v₂ ∈ I, if v₁ = v₂ then N * μ₀ else 0) = N * μ₀ := by
        intro v₁ hv₁
        rw [Finset.sum_congr rfl fun v₂ _ => if_congr eq_comm rfl rfl]
        simp [hv₁]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      dsimp only [μ]; ring
    exact hsum1.trans_eq hsum2
  rw [← hmiss_eq] at hcheb
  have hcheb_le := hcheb.trans hvar_le
  have hμ_pos : 0 < μ := by
    dsimp only [μ, μ₀]
    positivity
  have hmul_mu : ((S.filter fun p => ∀ v ∈ I, p.1 * v + p.2 ∉ Γ).card : ℚ) * μ ≤ N := by
    nlinarith
  have hclear : ((S.filter fun p => ∀ v ∈ I, p.1 * v + p.2 ∉ Γ).card : ℚ) *
      (I.card : ℚ) * (Γ.card : ℚ) ≤ N * q := by
    dsimp only [μ, μ₀] at hmul_mu
    have : ((S.filter fun p => ∀ v ∈ I, p.1 * v + p.2 ∉ Γ).card : ℚ) *
        (I.card : ℚ) * (Γ.card : ℚ) / q ≤ N := by
      simpa [mul_div_assoc, mul_assoc] using hmul_mu
    exact (div_le_iff₀ (by dsimp [q]; positivity)).mp this
  have hclear_nat :
      (S.filter fun p => ∀ v ∈ I, p.1 * v + p.2 ∉ Γ).card * I.card * Γ.card ≤
      S.card * Fintype.card 𝔽 := by
    dsimp only [N, q] at hclear
    exact_mod_cast hclear
  have hmul4 :
      (S.filter fun p => ∀ v ∈ I, p.1 * v + p.2 ∉ Γ).card * I.card * Γ.card ≤
      4 * S.card * Γ.card :=
    hclear_nat.trans (by
      calc S.card * Fintype.card 𝔽 ≤ S.card * (4 * Γ.card) := Nat.mul_le_mul_left _ hΓ
        _ = 4 * S.card * Γ.card := by ring)
  exact Nat.le_of_mul_le_mul_right hmul4 hΓpos

/-- **Knop `Lemma 3.7` (Simultaneous Alice/Bob Hitting Pair):**
Whenever `t ≥ 6`, `n ≥ 1`, `k ≥ 100n`, and `nk ≤ 2^t`, for every balanced partition `Π` of
`segerlindNumVars t` variables there exists `(a, b) ∈ GF(2^t)^2` with `a ≠ 0` such that EVERY
mapped bucket `{u : GF(2^t) | a · u + b ∈ I_i}` (`i < n`) contains BOTH an Alice bit (`false`)
and a Bob bit (`true`). -/
theorem lemma_3_7_segerlind_hitting {n k t : Nat} (ht : 6 ≤ t) (hn : 1 ≤ n)
    (hk : 100 * n ≤ k) (hnk : n * k ≤ 2 ^ t)
    (part : VarPartition (segerlindNumVars t)) (hbal : part.IsBalanced) :
    let e := gfEquivFin t (by omega)
    ∃ a b : GaloisField 2 t, a ≠ 0 ∧
      ∀ (i : Fin n) (side : Bool), ∃ u : Fin (2 ^ t),
        part.side (Fin.castAdd (2 * t) u) = side ∧
        e.symm (a * e u + b) ∈ segerlindBucket n k t i := by
  classical
  let e := gfEquivFin t (by omega)
  let _instFin : Fintype (GaloisField 2 t) := Fintype.ofFinite _
  have _instFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Fintype.card (GaloisField 2 t) = 2 ^ t := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 t (by omega)
  have h2 : 2 ≤ Fintype.card (GaloisField 2 t) := by
    rw [hcard]
    have h64 : 64 ≤ 2 ^ t := by
      have : 2 ^ 6 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht
      simpa using this
    omega
  let Γ (b : Bool) : Finset (GaloisField 2 t) :=
    (Finset.univ.filter fun u : Fin (2 ^ t) => part.side (Fin.castAdd (2 * t) u) = b).image e
  let I (i : Fin n) : Finset (GaloisField 2 t) := (segerlindBucket n k t i).image e
  have hI_card : ∀ i : Fin n, (I i).card = k := fun i => by
    dsimp only [I]
    rw [Finset.card_image_of_injective _ e.injective, segerlindBucket_card hnk i]
  have hΓ_lb : ∀ side : Bool, Fintype.card (GaloisField 2 t) ≤ 4 * (Γ side).card ∧ 0 < (Γ side).card := by
    intro side
    obtain ⟨_, h4, hpos⟩ := lemma_3_10_segerlind_side_card_lb ht part hbal side
    have himg : (Γ side).card =
        (Finset.univ.filter fun u : Fin (2 ^ t) => part.side (Fin.castAdd (2 * t) u) = side).card := by
      dsimp only [Γ]
      exact Finset.card_image_of_injective _ e.injective
    rw [himg, hcard]
    exact ⟨h4, hpos⟩
  let S := affineSpace (GaloisField 2 t)
  let bad (x : Fin n × Bool) : Finset (GaloisField 2 t × GaloisField 2 t) :=
    S.filter fun p => ∀ v ∈ I x.1, p.1 * v + p.2 ∉ Γ x.2
  have hkpos : 0 < k := by omega
  have hbad_le : ∀ x : Fin n × Bool, (bad x).card * k ≤ 4 * S.card := by
    intro x
    have hle := affine_bucket_miss_card_mul_le h2 (Γ x.2) (I x.1)
      (hΓ_lb x.2).1 (hΓ_lb x.2).2 (by rw [hI_card x.1]; exact hkpos)
    rwa [hI_card x.1] at hle
  let badAll := (Finset.univ : Finset (Fin n × Bool)).biUnion bad
  have hbadAll_mul : badAll.card * k < S.card * k := by
    have hsum_le : badAll.card ≤ ∑ x : Fin n × Bool, (bad x).card := Finset.card_biUnion_le
    have hmul : badAll.card * k ≤ ∑ x : Fin n × Bool, (bad x).card * k := by
      calc badAll.card * k ≤ (∑ x : Fin n × Bool, (bad x).card) * k :=
            Nat.mul_le_mul_right k hsum_le
        _ = ∑ x : Fin n × Bool, (bad x).card * k := Finset.sum_mul _ _ _
    have h8 : ∑ x : Fin n × Bool, (bad x).card * k ≤ (2 * n) * (4 * S.card) := by
      calc ∑ x : Fin n × Bool, (bad x).card * k
          ≤ ∑ _x : Fin n × Bool, (4 * S.card) := Finset.sum_le_sum fun x _ => hbad_le x
        _ = Fintype.card (Fin n × Bool) * (4 * S.card) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = (2 * n) * (4 * S.card) := by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    have hSpos : 0 < S.card := by
      dsimp only [S]; rw [affineSpace_card]
      exact Nat.mul_pos (by omega) (by omega)
    have hlt_kn : 8 * n < k := by omega
    nlinarith
  have hbadAll_lt : badAll.card < S.card := Nat.lt_of_mul_lt_mul_right hbadAll_mul
  have hnonempty : (S \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have hsub : S ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp heq
    have := Finset.card_le_card hsub
    omega
  obtain ⟨⟨a', b'⟩, hab⟩ := hnonempty
  obtain ⟨habS, habNotBad⟩ := Finset.mem_sdiff.mp hab
  have ha'0 : a' ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp habS).1).1
  let a : GaloisField 2 t := a'⁻¹
  let b : GaloisField 2 t := -a'⁻¹ * b'
  have ha0 : a ≠ 0 := inv_ne_zero ha'0
  refine ⟨a, b, ha0, fun i side => ?_⟩
  have hnot_mem : (a', b') ∉ bad (i, side) := fun hm =>
    habNotBad (Finset.mem_biUnion.mpr ⟨(i, side), Finset.mem_univ _, hm⟩)
  have hex : ∃ v ∈ I i, a' * v + b' ∈ Γ side := by
    by_contra hnone
    push Not at hnone
    exact hnot_mem (Finset.mem_filter.mpr ⟨habS, hnone⟩)
  obtain ⟨v, hvI, hvu⟩ := hex
  obtain ⟨u, huFilter, huEq⟩ := Finset.mem_image.mp hvu
  have huSide : part.side (Fin.castAdd (2 * t) u) = side := (Finset.mem_filter.mp huFilter).2
  obtain ⟨w, hwB, hwEq⟩ := Finset.mem_image.mp hvI
  have hau : a * e u + b = e w := by
    dsimp only [a, b]
    rw [huEq, ← hwEq]
    have h1 : a'⁻¹ * (a' * e w + b') + -a'⁻¹ * b' = (a'⁻¹ * a') * e w := by ring
    rw [h1, inv_mul_cancel₀ ha'0, one_mul]
  refine ⟨u, huSide, ?_⟩
  rw [hau, Equiv.symm_apply_apply]
  exact hwB

/-- **Knop `Theorem 3.6` (Segerlind `GF(2^t)` Lower-Bound Lifting):**
For ANY `LowerBoundCommMeasure` `μ`, any `t ≥ 6`, `n ≥ 1`, `k ≥ 100n`, `nk ≤ 2^t`, ANY
function `f : (Fin n → Bool) → Bool`, ANY fixed partition `Π₀ : VarPartition n`, and ANY balanced
partition `Π : VarPartition (segerlindNumVars t)`, we have
`μ.cost f Π₀ ≤ μ.cost (segerlindFn f k t) Π`. -/
theorem theorem_3_6_segerlind_lower_bound (μ : LowerBoundCommMeasure) {n k t : Nat}
    (ht : 6 ≤ t) (hn : 1 ≤ n) (hk : 100 * n ≤ k) (hnk : n * k ≤ 2 ^ t)
    (f : (Fin n → Bool) → Bool) (part₀ : VarPartition n)
    (part : VarPartition (segerlindNumVars t)) (hbal : part.IsBalanced) :
    μ.cost f part₀ ≤ μ.cost (segerlindFn f k t) part := by
  classical
  have ht0 : t ≠ 0 := by omega
  let e := gfEquivFin t ht0
  let ev := gfVecEquiv t ht0
  obtain ⟨a, b, -, hhit⟩ := lemma_3_7_segerlind_hitting ht hn hk hnk part hbal
  let pick : Fin n → Fin (2 ^ t) := fun i => Classical.choose (hhit i (part₀.side i))
  have hpick_side : ∀ i : Fin n, part.side (Fin.castAdd (2 * t) (pick i)) = part₀.side i :=
    fun i => (Classical.choose_spec (hhit i (part₀.side i))).1
  have hpick_mem : ∀ i : Fin n, e.symm (a * e (pick i) + b) ∈ segerlindBucket n k t i :=
    fun i => (Classical.choose_spec (hhit i (part₀.side i))).2
  let ι : Fin n → Fin (segerlindNumVars t) := fun i => Fin.castAdd (2 * t) (pick i)
  have hι_inj : Function.Injective ι := by
    intro i₁ i₂ heq
    by_contra hne
    have hpick_eq : pick i₁ = pick i₂ := Fin.ext (by simpa [ι] using congrArg Fin.val heq)
    have hm1 := hpick_mem i₁
    have hm2 := hpick_mem i₂
    rw [hpick_eq] at hm1
    exact Finset.disjoint_left.mp (segerlindBucket_disjoint hne) hm1 hm2
  have hside : ∀ i : Fin n, part₀.side i = part.side (ι i) := fun i => (hpick_side i).symm
  let a_bits := ev.symm a
  let b_bits := ev.symm b
  let c : Fin (segerlindNumVars t) → Bool := fun r =>
    if h1 : r.val < 2 ^ t then
      false
    else if h2 : r.val < 2 ^ t + t then
      a_bits ⟨r.val - 2 ^ t, by omega⟩
    else
      b_bits ⟨r.val - (2 ^ t + t), by
        have hr := r.isLt; dsimp [segerlindNumVars] at hr; omega⟩
  have hres := lowerBound_injective_restrict μ (segerlindFn f k t) part part₀ c ι hι_inj hside
  have hfun_eq : (fun x : Fin n → Bool => segerlindFn f k t
      (fun r => if h : ∃ j, ι j = r then x (Classical.choose h) else c r)) = f := by
    funext x
    dsimp only [segerlindFn]
    split_ifs with hcond
    swap
    · exact absurd ⟨ht0, hnk⟩ hcond
    let z : Fin (segerlindNumVars t) → Bool :=
      fun r => if h : ∃ j, ι j = r then x (Classical.choose h) else c r
    have ha_eq : gfVecEquiv t hcond.1 (fun j => z ⟨2 ^ t + j.val, by dsimp [segerlindNumVars]; omega⟩) = a := by
      have hb : (fun j : Fin t => z ⟨2 ^ t + j.val, by dsimp [segerlindNumVars]; omega⟩) = a_bits := by
        funext j
        have hnex : ¬ ∃ m, ι m = ⟨2 ^ t + j.val, by dsimp [segerlindNumVars]; omega⟩ := by
          rintro ⟨m, hm⟩
          have hlt := (pick m).isLt
          have hval : (pick m).val = 2 ^ t + j.val := by simpa [ι] using congrArg Fin.val hm
          omega
        simp only [z, hnex, ↓reduceDIte, c, show ¬ 2 ^ t + j.val < 2 ^ t by omega,
          show 2 ^ t + j.val < 2 ^ t + t by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      change ev (fun j => z ⟨2 ^ t + j.val, _⟩) = a
      rw [hb]
      exact ev.apply_symm_apply a
    have hb_eq : gfVecEquiv t hcond.1 (fun j => z ⟨2 ^ t + t + j.val, by dsimp [segerlindNumVars]; omega⟩) = b := by
      have hb : (fun j : Fin t => z ⟨2 ^ t + t + j.val, by dsimp [segerlindNumVars]; omega⟩) = b_bits := by
        funext j
        have hnex : ¬ ∃ m, ι m = ⟨2 ^ t + t + j.val, by dsimp [segerlindNumVars]; omega⟩ := by
          rintro ⟨m, hm⟩
          have hlt := (pick m).isLt
          have hval : (pick m).val = 2 ^ t + t + j.val := by simpa [ι] using congrArg Fin.val hm
          omega
        simp only [z, hnex, ↓reduceDIte, c, show ¬ 2 ^ t + t + j.val < 2 ^ t by omega,
          show ¬ 2 ^ t + t + j.val < 2 ^ t + t by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      change ev (fun j => z ⟨2 ^ t + t + j.val, _⟩) = b
      rw [hb]
      exact ev.apply_symm_apply b
    have hha := ha_eq
    have hhb := hb_eq
    change f (fun i => decide (Odd (Finset.univ.filter fun u : Fin (2 ^ t) =>
        z (Fin.castAdd (2 * t) u) = true ∧
        (gfEquivFin t hcond.1).symm (gfVecEquiv t hcond.1 _ * gfEquivFin t hcond.1 u +
          gfVecEquiv t hcond.1 _) ∈ segerlindBucket n k t i).card)) = f x
    rw [hha, hhb]
    congr 1
    funext i
    let S_i : Finset (Fin (2 ^ t)) := Finset.univ.filter fun u : Fin (2 ^ t) =>
      z (Fin.castAdd (2 * t) u) = true ∧ e.symm (a * e u + b) ∈ segerlindBucket n k t i
    have hsub_single : ∀ u : Fin (2 ^ t),
        u ∈ S_i ↔ u = pick i ∧ x i = true := by
      intro u
      simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzu, hbu⟩
        have hex : ∃ m : Fin n, ι m = Fin.castAdd (2 * t) u := by
          by_contra hnex
          have hcz : z (Fin.castAdd (2 * t) u) = false := by
            simp only [z, hnex, ↓reduceDIte, c, show (Fin.castAdd (2 * t) u).val < 2 ^ t from u.isLt,
              ↓reduceDIte]
          rw [hzu] at hcz
          cases hcz
        obtain ⟨m, hm⟩ := hex
        have hpick_m : pick m = u := Fin.ext (by simpa [ι] using congrArg Fin.val hm)
        have hm_eq_i : m = i := by
          by_contra hne
          have hm1 := hpick_mem m
          rw [hpick_m] at hm1
          exact Finset.disjoint_left.mp (segerlindBucket_disjoint hne) hm1 hbu
        rw [hm_eq_i] at hm hpick_m
        refine ⟨hpick_m.symm, ?_⟩
        have hpick_x : z (ι i) = x i := by
          have hex_i : ∃ j, ι j = ι i := ⟨i, rfl⟩
          simp only [z, hex_i, ↓reduceDIte]
          rw [hι_inj (Classical.choose_spec hex_i)]
        rwa [← hm, hpick_x] at hzu
      · rintro ⟨rfl, hxi⟩
        refine ⟨?_, hpick_mem i⟩
        have hex_i : ∃ j, ι j = Fin.castAdd (2 * t) (pick i) := ⟨i, rfl⟩
        simp only [z, hex_i, ↓reduceDIte]
        rw [hι_inj (Classical.choose_spec hex_i)]
        exact hxi
    have hset_eq : (Finset.univ.filter fun u : Fin (2 ^ t) =>
        z (Fin.castAdd (2 * t) u) = true ∧
        (gfEquivFin t hcond.1).symm (a * (gfEquivFin t hcond.1) u + b) ∈
          segerlindBucket n k t i) = S_i := rfl
    rw [hset_eq]
    cases hxi : x i
    · have hS0 : S_i = ∅ := by
        ext u; simp [hsub_single, hxi]
      rw [hS0]
      simp
    · have hS1 : S_i = {pick i} := by
        ext u; simp [hsub_single, hxi]
      rw [hS1]
      simp
  rw [hfun_eq] at hres
  exact hres

/-- Corollary of `Theorem 3.6`: `μ.cost f Π₀ ≤ bestCommCost μ (segerlindFn f k t)` for any
partition `Π₀`. -/
theorem theorem_3_6_bestCommCost_ge (μ : LowerBoundCommMeasure) {n k t : Nat}
    (ht : 6 ≤ t) (hn : 1 ≤ n) (hk : 100 * n ≤ k) (hnk : n * k ≤ 2 ^ t)
    (f : (Fin n → Bool) → Bool) (part₀ : VarPartition n) :
    μ.cost f part₀ ≤ bestCommCost μ (segerlindFn f k t) := by
  obtain ⟨part, hbal, heq⟩ := bestCommCost_attained μ (segerlindFn f k t)
  rw [← heq]
  exact theorem_3_6_segerlind_lower_bound μ ht hn hk hnk f part₀ part hbal

/-- **Knop `Theorem 3.11` (Segerlind `GF(2^t)` Upper-Bound Lifting):**
For any `FormalCommMeasure` `μ` supporting local preprocessing (`SupportsPullback`), revealing the
`2t` affine parameter bits `(a, b)` reduces `segerlindFn f k t` under ANY partition `Π` to
`xorCompose f = f ∘ ⊕_2` under `stdPartition n n`, giving
`μ.cost (segerlindFn f k t) Π ≤ μ.cost (xorCompose f) (stdPartition n n) + 2t`. -/
theorem theorem_3_11_segerlind_upper_bound (μ : FormalCommMeasure)
    (hpull : SupportsPullback μ.toLowerBoundCommMeasure)
    {n k t : Nat} (ht : 1 ≤ t) (hnk : n * k ≤ 2 ^ t)
    (f : (Fin n → Bool) → Bool) (part : VarPartition (segerlindNumVars t)) :
    μ.cost (segerlindFn f k t) part ≤ μ.cost (xorCompose f) (stdPartition n n) + 2 * t := by
  classical
  have ht0 : t ≠ 0 := by omega
  let e := gfEquivFin t ht0
  let ev := gfVecEquiv t ht0
  change μ.cost (segerlindFn f k t) part ≤ _ + 2 * t
  obtain ⟨c, hc⟩ := μ.reveal_le (n := 2 ^ t) (l := 2 * t) (segerlindFn f k t) part
  let a := ev (fun j : Fin t => c ⟨j.val, by omega⟩)
  let b := ev (fun j : Fin t => c ⟨t + j.val, by omega⟩)
  let ϕX : part.AliceInput → (stdPartition n n).AliceInput := fun xA =>
    (stdPartitionAliceEquiv n n).symm fun i =>
      decide (Odd (Finset.univ.filter fun u : Fin (2 ^ t) =>
        ∃ hA : part.side (Fin.castAdd (2 * t) u) = false,
          xA ⟨Fin.castAdd (2 * t) u, hA⟩ = true ∧
          e.symm (a * e u + b) ∈ segerlindBucket n k t i).card)
  let ϕY : part.BobInput → (stdPartition n n).BobInput := fun yB =>
    (stdPartitionBobEquiv n n).symm fun i =>
      decide (Odd (Finset.univ.filter fun u : Fin (2 ^ t) =>
        ∃ hB : part.side (Fin.castAdd (2 * t) u) = true,
          yB ⟨Fin.castAdd (2 * t) u, hB⟩ = true ∧
          e.symm (a * e u + b) ∈ segerlindBucket n k t i).card)
  have hrel : ∀ xA yB,
      evalUnderPartition (fun z => segerlindFn f k t (overrideTail z c)) part xA yB =
      evalUnderPartition (xorCompose f) (stdPartition n n) (ϕX xA) (ϕY yB) := by
    intro xA yB
    dsimp only [xorCompose]
    rw [evalUnderPartition_uncurryTwoParty]
    dsimp only [evalUnderPartition, segerlindFn]
    split_ifs with hcond
    swap
    · exact absurd ⟨ht0, hnk⟩ hcond
    dsimp only [ϕX, ϕY]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let z := overrideTail (part.combine xA yB) c
    have ha_eq : gfVecEquiv t hcond.1 (fun j => z ⟨2 ^ t + j.val, by omega⟩) = a := by
      congr 1; funext j
      have hnot : ¬ 2 ^ t + j.val < 2 ^ t := by omega
      dsimp only [z, overrideTail]
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    have hb_eq : gfVecEquiv t hcond.1 (fun j => z ⟨2 ^ t + t + j.val, by omega⟩) = b := by
      congr 1; funext j
      have hnot : ¬ 2 ^ t + t + j.val < 2 ^ t := by omega
      dsimp only [z, overrideTail]
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    change f (fun i => decide (Odd (Finset.univ.filter fun u : Fin (2 ^ t) =>
        z (Fin.castAdd (2 * t) u) = true ∧
        (gfEquivFin t hcond.1).symm
          (gfVecEquiv t hcond.1 (fun j => z ⟨2 ^ t + j.val, by omega⟩) * gfEquivFin t hcond.1 u +
           gfVecEquiv t hcond.1 (fun j => z ⟨2 ^ t + t + j.val, by omega⟩)) ∈
          segerlindBucket n k t i).card)) = _
    rw [ha_eq, hb_eq]
    congr 1
    funext i
    let S : Finset (Fin (2 ^ t)) := Finset.univ.filter fun u : Fin (2 ^ t) =>
      z (Fin.castAdd (2 * t) u) = true ∧ e.symm (a * e u + b) ∈ segerlindBucket n k t i
    let SA : Finset (Fin (2 ^ t)) := Finset.univ.filter fun u : Fin (2 ^ t) =>
      ∃ hA : part.side (Fin.castAdd (2 * t) u) = false,
        xA ⟨Fin.castAdd (2 * t) u, hA⟩ = true ∧ e.symm (a * e u + b) ∈ segerlindBucket n k t i
    let SB : Finset (Fin (2 ^ t)) := Finset.univ.filter fun u : Fin (2 ^ t) =>
      ∃ hB : part.side (Fin.castAdd (2 * t) u) = true,
        yB ⟨Fin.castAdd (2 * t) u, hB⟩ = true ∧ e.symm (a * e u + b) ∈ segerlindBucket n k t i
    have hdisj : Disjoint SA SB := by
      rw [Finset.disjoint_filter]
      rintro u _ ⟨hA, _⟩ ⟨hB, _⟩
      rw [hA] at hB; cases hB
    have hun : S = SA ∪ SB := by
      ext u
      simp only [S, SA, SB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz_eq : z (Fin.castAdd (2 * t) u) = part.combine xA yB (Fin.castAdd (2 * t) u) := by
        dsimp only [z, overrideTail]
        split_ifs with hu
        · rfl
        · exact absurd u.isLt hu
      rw [hz_eq]
      by_cases hs : part.side (Fin.castAdd (2 * t) u) = false
      · have hcombine :
            part.combine xA yB (Fin.castAdd (2 * t) u) = xA ⟨Fin.castAdd (2 * t) u, hs⟩ := by
          dsimp only [VarPartition.combine]; split_ifs; rfl
        rw [hcombine]
        constructor
        · rintro ⟨hx, hb⟩; exact Or.inl ⟨hs, hx, hb⟩
        · rintro (⟨_, hx, hb⟩ | ⟨hB, _⟩)
          · exact ⟨hx, hb⟩
          · rw [hs] at hB; cases hB
      · have hst : part.side (Fin.castAdd (2 * t) u) = true := Bool.eq_true_of_not_eq_false hs
        have hcombine :
            part.combine xA yB (Fin.castAdd (2 * t) u) = yB ⟨Fin.castAdd (2 * t) u, hst⟩ := by
          dsimp only [VarPartition.combine]; split_ifs; rfl
        rw [hcombine]
        constructor
        · rintro ⟨hy, hb⟩; exact Or.inr ⟨hst, hy, hb⟩
        · rintro (⟨hA, _⟩ | ⟨_, hy, hb⟩)
          · exact absurd hA hs
          · exact ⟨hy, hb⟩
    have hcard : S.card = SA.card + SB.card := by
      rw [hun, Finset.card_union_of_disjoint hdisj]
    rw [hcard]
    have hodd : ∀ m p : Nat, decide (Odd (m + p)) = xor (decide (Odd m)) (decide (Odd p)) := by
      intro m p
      simp only [Nat.odd_iff]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
        rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
        simp [Nat.add_mod, hm, hp]
    exact hodd SA.card SB.card
  have hsub := hpull (xorCompose f) (stdPartition n n)
    (fun z => segerlindFn f k t (overrideTail z c)) part ϕX ϕY hrel
  exact hc.trans (Nat.add_le_add_right hsub _)

/-- Corollary of `Theorem 3.11`:
`bestCommCost μ (segerlindFn f k t) ≤ μ.cost (xorCompose f) (stdPartition n n) + 2t`. -/
theorem theorem_3_11_bestCommCost_le (μ : FormalCommMeasure)
    (hpull : SupportsPullback μ.toLowerBoundCommMeasure)
    {n k t : Nat} (ht : 1 ≤ t) (hnk : n * k ≤ 2 ^ t)
    (f : (Fin n → Bool) → Bool) :
    bestCommCost μ.toLowerBoundCommMeasure (segerlindFn f k t) ≤
      μ.cost (xorCompose f) (stdPartition n n) + 2 * t :=
  (bestCommCost_le_of_balanced _ _ (stdBalancedPartition_isBalanced (segerlindNumVars t))).trans
    (theorem_3_11_segerlind_upper_bound μ hpull ht hnk f _)

/-- Helper: in `segerlindFamily F`, `t` is logarithmic in `numVars m` (`t ≤ Nat.log 2 (numVars m)`). -/
theorem segerlind_t_le_log (F : BestPartFamily) (m : Nat) :
    max 6 (Nat.clog 2 (F.numVars m * (100 * F.numVars m))) ≤
      Nat.log 2 ((segerlindFamily F).numVars m) := by
  have hpos : (segerlindFamily F).numVars m ≠ 0 := by
    dsimp [segerlindFamily, segerlindNumVars]
    have h1 := Nat.one_le_two_pow (n := max 6 (Nat.clog 2 (F.numVars m * (100 * F.numVars m))))
    omega
  refine (Nat.le_log_iff_pow_le (by decide : 1 < 2) hpos).mpr ?_
  dsimp [segerlindFamily, segerlindNumVars]
  exact Nat.le_add_right _ _

/-- Lifting `xorCompose (F.fn m)` membership under `stdPartition` directly into `InBestPartClass`
for `segerlindFamily F` via `Theorem 3.11`. -/
theorem segerlindFamily_inBestPartClass_of_xorCompose (μ : FormalCommMeasure)
    (hpull : SupportsPullback μ.toLowerBoundCommMeasure) (F : BestPartFamily)
    (costXor : Nat → Nat) (hpl : PolylogCost F.numVars costXor)
    (hbound : ∀ m, μ.cost (xorCompose (F.fn m)) (stdPartition (F.numVars m) (F.numVars m)) ≤
      costXor m) :
    InBestPartClass μ.toLowerBoundCommMeasure (segerlindFamily F) := by
  let tFn (m : Nat) : Nat := max 6 (Nat.clog 2 (F.numVars m * (100 * F.numVars m)))
  have hwidth_le : ∀ m, F.numVars m ≤ (segerlindFamily F).numVars m := by
    intro m
    have hle1 : F.numVars m ≤ F.numVars m * (100 * F.numVars m) := by
      by_cases h0 : F.numVars m = 0
      · simp [h0]
      · nlinarith [Nat.pos_of_ne_zero h0]
    have hle2 : F.numVars m * (100 * F.numVars m) ≤ 2 ^ tFn m :=
      (Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 6 _))
    dsimp [segerlindFamily, segerlindNumVars]
    exact hle1.trans (hle2.trans (Nat.le_add_right _ _))
  have hpl_xor : PolylogCost (segerlindFamily F).numVars costXor :=
    polylogCost_of_inputBits_le hwidth_le hpl
  have hpl_t : PolylogCost (segerlindFamily F).numVars (fun m => 2 * tFn m) := by
    refine polylogCost_of_le (fun m => ?_) (polylogCost_add
      (polylogCost_log (segerlindFamily F).numVars)
      (polylogCost_log (segerlindFamily F).numVars))
    have ht := segerlind_t_le_log F m
    have hlog := Nat.log_mono_right (b := 2) (Nat.le_add_right ((segerlindFamily F).numVars m) 2)
    dsimp only [tFn, polylogBase] at ht ⊢
    omega
  refine ⟨fun m => costXor m + 2 * tFn m, polylogCost_add hpl_xor hpl_t, fun m => ?_⟩
  have ht1 : 1 ≤ tFn m := by dsimp [tFn]; omega
  have hnk : F.numVars m * (100 * F.numVars m) ≤ 2 ^ tFn m :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 6 _))
  exact (theorem_3_11_bestCommCost_le μ hpull ht1 hnk (F.fn m)).trans
    (Nat.add_le_add_right (hbound m) _)

end SegerlindTransform

end PNP.Knop18ShiftAndSegerlindLifting

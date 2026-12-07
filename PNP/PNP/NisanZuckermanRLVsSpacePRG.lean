/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG

/-!
# Nisan–Zuckerman `O(S)`-Seed Space-Bounded PRG, Composition, & Derandomization (`NisanZuckermanRLVsSpacePRG`)

This module completes the Nisan–Zuckerman (`1996`) space-bounded pseudorandom generator
chain and derives unconditional space-bounded derandomization consequences
(*Randomness is Linear in Space*, *J. Comput. System Sci.* 52(1):43–52, 1996,
`doi:10.1006/jcss.1996.0004`):

1. **Bit-Level Seed Decoding & Single-Stage Recycling PRG (`Section 1`):**
   - Canonical binary bit-vector <-> `Fin (2 ^ s)` bijection (`bitsToFinVal`, `finValToBits`),
     finite-field modular seed decoding (`decodeZModBits`) with exact statistical-distance loss
     `≤ p / 2 ^ kp` (`tvDist_decodeZModBits_unif`), product-type tensorization (`tvDist_pi_unif_le`),
     and the pure bit-string single-stage block-source recycling PRG (`nzBitRecyclingPRG`,
     `nzBitRecyclingPRG_fools_robp`).
2. **`ROBP` Composition & Independent-Block Fooling (`Section 2`):**
   - Simulation branching program `composeROBP` of width `W * 2 ^ s₂` and length `K * s₂`,
     independent-block hybrid (`robp_indep_blocks_fooling`), and Nisan–Zuckerman's
     constant-depth composition lemma (`robp_compose_fooling_le`).
3. **Nisan (`1992`) `O(S log R)` PRG & Nisan–Zuckerman (`1996`) `O(S) → S^c` PRG (`Section 3`):**
   - Nisan's pairwise-independent binary-tree generator (`nisanPRG`, `nisanPRG_fools_robp`) via
     explicit Chebyshev matrix variance and `l1` row-norm telescoping (`O(S log R)` seed bits).
   - Nisan–Zuckerman's `O(S)`-seed polynomial-stretch generator (`nzPRG`, `nzPRG_poly_stretch`)
     via Bertrand's postulate (`Mathlib.NumberTheory.Bertrand`), constant-depth `composeROBP`
     amplification, stretching `≤ C_c * S` random bits to `≥ S ^ c` bits fooling width-`2 ^ S`
     ROBPs with error `≤ 1 / S ^ c`.
4. **Space-Bounded Derandomization (`Section 4`):**
   - Explicit configuration-graph and space-bounded probabilistic machine interfaces
     (`SpaceRandMachine`, `bptisp_linear_randomness_sim`, `nisan_deterministic_space_sim`),
     establishing that `BPTISP(S^c, S)` and `BPL`/`RL` require only `O(S)` random bits in
     `O(S)` space, together with deterministic `O(S log R)`-space simulation and comparison with
     `RL` vs. `L` and Savitch's `O(log^2 n)` theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NisanZuckermanRLVsSpacePRG

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG

/-! ## Section 1: Bit-Level Seed Decoding and Bit-String Recycling PRG -/

section BitSeedDecoding

/-- Encode a bit vector `Fin s → Bool` canonically into `Fin (2 ^ s)`. -/
def bitsToFinVal : ∀ {s : Nat}, (Fin s → Bool) → Fin (2 ^ s)
  | 0, _ => ⟨0, by norm_num⟩
  | s + 1, u =>
      let rest := bitsToFinVal (fun i : Fin s => u ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      ⟨rest.1 + (if u ⟨s, Nat.lt_succ_self s⟩ then 2 ^ s else 0), by
        have hlt := rest.isLt
        rw [Nat.pow_succ]
        split_ifs <;> omega⟩

/-- Decode `Fin (2 ^ s)` canonically back to `Fin s → Bool`. -/
def finValToBits : ∀ {s : Nat}, Fin (2 ^ s) → Fin s → Bool
  | 0, _ => fun i => Fin.elim0 i
  | s + 1, k => fun i =>
      if h : i.1 < s then
        finValToBits ⟨k.1 % 2 ^ s, Nat.mod_lt k.1 (by positivity)⟩ ⟨i.1, h⟩
      else decide (2 ^ s ≤ k.1)

/-- Round-trip inversion `finValToBits (bitsToFinVal u) = u`. -/
theorem finValToBits_bitsToFinVal {s : Nat} (u : Fin s → Bool) :
    finValToBits (bitsToFinVal u) = u := by
  induction s with
  | zero => funext i; exact Fin.elim0 i
  | succ s ih =>
      funext i
      dsimp only [finValToBits, bitsToFinVal]
      let rest := bitsToFinVal (fun j : Fin s => u ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)
      have hrest : rest.1 < 2 ^ s := rest.isLt
      by_cases h : i.1 < s
      · simp only [h, ↓reduceDIte]
        have hmod : (rest.1 + if u ⟨s, Nat.lt_succ_self s⟩ = true then 2 ^ s else 0) % 2 ^ s =
            rest.1 := by
          cases hb : u ⟨s, Nat.lt_succ_self s⟩
          · simp [hb, Nat.mod_eq_of_lt hrest]
          · simp [hb, Nat.add_mod_right, Nat.mod_eq_of_lt hrest]
        have hfin : (⟨(rest.1 + if u ⟨s, Nat.lt_succ_self s⟩ = true then 2 ^ s else 0) % 2 ^ s,
              Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ s)) = rest := Fin.ext hmod
        rw [hfin]
        exact congrFun (ih _) ⟨i.1, h⟩
      · simp only [h, ↓reduceDIte]
        have his : i = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        subst his
        by_cases hb : u ⟨s, Nat.lt_succ_self s⟩ = true
        · simp [hb]
        · have hbf : u ⟨s, Nat.lt_succ_self s⟩ = false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact decide_eq_false (not_le.mpr hrest)

/-- Prefix value of the first `t ≤ s` bits of `u : Fin s → Bool` inside `Nat`. -/
def bitsPrefixNat (s : Nat) (u : Fin s → Bool) : (t : Nat) → t ≤ s → Nat
  | 0, _ => 0
  | t + 1, ht =>
      bitsPrefixNat s u t (Nat.le_of_lt ht) + (if u ⟨t, ht⟩ then 2 ^ t else 0)

private theorem bitsPrefixNat_lt {s : Nat} (u : Fin s → Bool) (t : Nat) (ht : t ≤ s) :
    bitsPrefixNat s u t ht < 2 ^ t := by
  induction t with
  | zero => simp [bitsPrefixNat]
  | succ t ih =>
      dsimp only [bitsPrefixNat]
      have hlt := ih (Nat.le_of_lt ht)
      rw [Nat.pow_succ]
      split_ifs <;> omega

private theorem bitsPrefixNat_full {s : Nat} (u : Fin s → Bool) :
    bitsPrefixNat s u s le_rfl = (bitsToFinVal u).1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
      dsimp only [bitsPrefixNat, bitsToFinVal]
      have hpre : bitsPrefixNat (s + 1) u s (Nat.le_succ s) =
          bitsPrefixNat s (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) s le_rfl := by
        have gen : ∀ t (ht : t ≤ s),
            bitsPrefixNat (s + 1) u t (Nat.le_trans ht (Nat.le_succ s)) =
              bitsPrefixNat s (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) t ht := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t ih' =>
              dsimp only [bitsPrefixNat]
              rw [ih' (Nat.le_of_lt ht)]
        exact gen s le_rfl
      rw [hpre, ih]

/-- Bijection of `bitsToFinVal` (`(Fin s → Bool) → Fin (2 ^ s)`). -/
theorem bitsToFinVal_bijective (s : Nat) :
    Function.Bijective (bitsToFinVal (s := s)) := by
  refine (Fintype.bijective_iff_injective_and_card (bitsToFinVal (s := s))).mpr ?_
  refine ⟨Function.LeftInverse.injective finValToBits_bitsToFinVal, ?_⟩
  simp [Fintype.card_pi, Fintype.card_bool]

/-- Decode `kp` random bits into `ZMod p` via canonical binary integer modular reduction. -/
def decodeZModBits {p kp : Nat} (u : Fin kp → Bool) : ZMod p :=
  ((bitsToFinVal u).1 : ZMod p)

/-- Modular reduction `Fin kp → Bool ↦ ZMod p` lies within `tvDist ≤ p / 2 ^ kp` of `unifDist (ZMod p)`. -/
theorem tvDist_decodeZModBits_unif (p kp : Nat) [Fact p.Prime] :
    tvDist (mapDist (decodeZModBits (p := p) (kp := kp)) (unifDist (Fin kp → Bool)))
      (unifDist (ZMod p)) ≤ (p : ℚ) / (2 : ℚ) ^ kp := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let N : Nat := 2 ^ kp
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hpush : mapDist (decodeZModBits (p := p) (kp := kp)) (unifDist (Fin kp → Bool)) =
      mapDist (fun k : Fin N => (k.1 : ZMod p)) (unifDist (Fin N)) := by
    rw [show (decodeZModBits (p := p) (kp := kp)) =
        fun u => ((bitsToFinVal (s := kp) u).1 : ZMod p) from rfl,
      ← mapDist_comp (g := fun k : Fin N => (k.1 : ZMod p)) (f := bitsToFinVal (s := kp)),
      mapDist_unif_of_bijective (bitsToFinVal (s := kp)) (bitsToFinVal_bijective kp)]
  rw [hpush]
  let q : Nat := N / p
  have hpoint : ∀ z : ZMod p,
      |(mapDist (fun k : Fin N => (k.1 : ZMod p)) (unifDist (Fin N))).p z - (unifDist (ZMod p)).p z| ≤
        1 / (N : ℚ) := by
    intro z
    let Sz : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => (k.1 : ZMod p) = z)
    have hp_val : (mapDist (fun k : Fin N => (k.1 : ZMod p)) (unifDist (Fin N))).p z =
        (Sz.card : ℚ) / (N : ℚ) := by
      dsimp only [mapDist, unifDist]
      rw [Fintype.card_fin]
      calc
        ∑ k : Fin N, (if (k.1 : ZMod p) = z then (N : ℚ)⁻¹ else 0)
            = ∑ _k ∈ Sz, (N : ℚ)⁻¹ := by rw [← Finset.sum_filter]
        _ = (Sz.card : ℚ) / (N : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
    have hlow : q ≤ Sz.card := by
      have hinj : Finset.card (Finset.univ : Finset (Fin q)) ≤ Sz.card := by
        refine Finset.card_le_card_of_injOn
          (fun m : Fin q => ⟨m.1 * p + z.val, by
            have hzlt : z.val < p := ZMod.val_lt z
            have hmul : (m.1 + 1) * p ≤ q * p := Nat.mul_le_mul_right p m.isLt
            have hqp : q * p ≤ N := Nat.div_mul_le_self N p
            have hm1 : (m.1 + 1) * p ≤ N := le_trans hmul hqp
            rw [Nat.add_one_mul] at hm1
            omega⟩)
          (fun m _ => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only
            push_cast
            simp [ZMod.natCast_zmod_val])
          (fun m₁ _ m₂ _ h => by
            have hval := congrArg Fin.val h
            dsimp only at hval
            have hmul : m₁.1 * p = m₂.1 * p := Nat.add_right_cancel hval
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp hmul))
      simpa using hinj
    have hhigh : Sz.card ≤ q + 1 := by
      have hinj : Sz.card ≤ Finset.card (Finset.univ : Finset (Fin (q + 1))) := by
        refine Finset.card_le_card_of_injOn
          (fun k : Fin N => ⟨k.1 / p, by
            have hkN : k.1 < N := k.isLt
            have hN_lt : N < (q + 1) * p := by
              have hdiv : p * q + N % p = N := Nat.div_add_mod N p
              have hmod : N % p < p := Nat.mod_lt N hp
              rw [Nat.add_one_mul, Nat.mul_comm q p]
              omega
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_trans hkN hN_lt)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ h => by
            have hdiv : k₁.1 / p = k₂.1 / p := congrArg Fin.val h
            have hk1z : (k₁.1 : ZMod p) = z := (Finset.mem_filter.mp hk₁).2
            have hk2z : (k₂.1 : ZMod p) = z := (Finset.mem_filter.mp hk₂).2
            have hmod1 : k₁.1 % p = z.val := by
              calc k₁.1 % p = (k₁.1 : ZMod p).val := (ZMod.val_natCast p k₁.1).symm
                _ = z.val := by rw [hk1z]
            have hmod2 : k₂.1 % p = z.val := by
              calc k₂.1 % p = (k₂.1 : ZMod p).val := (ZMod.val_natCast p k₂.1).symm
                _ = z.val := by rw [hk2z]
            apply Fin.ext
            rw [← Nat.div_add_mod k₁.1 p, ← Nat.div_add_mod k₂.1 p, hdiv, hmod1, hmod2])
      simpa using hinj
    have hNq : (q : ℚ) * (p : ℚ) ≤ (N : ℚ) := by exact_mod_cast Nat.div_mul_le_self N p
    have hNq1 : (N : ℚ) < ((q : ℚ) + 1) * (p : ℚ) := by
      have hdiv : p * q + N % p = N := Nat.div_add_mod N p
      have hmod : N % p < p := Nat.mod_lt N hp
      have : N < (q + 1) * p := by rw [Nat.add_one_mul, Nat.mul_comm q p]; omega
      exact_mod_cast this
    have hNq_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    have hu_val : (unifDist (ZMod p)).p z = 1 / (p : ℚ) := by
      simp [unifDist, ZMod.card]
    have hq_le_inv : (q : ℚ) / (N : ℚ) ≤ 1 / (p : ℚ) := by
      rw [div_le_div_iff₀ hNq_pos hp_pos]; linarith
    have hinv_le_q1 : 1 / (p : ℚ) ≤ ((q : ℚ) + 1) / (N : ℚ) := by
      rw [div_le_div_iff₀ hp_pos hNq_pos]; linarith
    have hc_lo : (q : ℚ) / (N : ℚ) ≤ (Sz.card : ℚ) / (N : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlow) (le_of_lt hNq_pos)
    have hc_hi : (Sz.card : ℚ) / (N : ℚ) ≤ ((q : ℚ) + 1) / (N : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhigh) (le_of_lt hNq_pos)
    rw [hp_val, hu_val]
    have hdiff1 : (Sz.card : ℚ) / (N : ℚ) - 1 / (p : ℚ) ≤ 1 / (N : ℚ) := by
      linarith [show ((q : ℚ) + 1) / (N : ℚ) - (q : ℚ) / (N : ℚ) = 1 / (N : ℚ) by ring]
    have hdiff2 : -(1 / (N : ℚ)) ≤ (Sz.card : ℚ) / (N : ℚ) - 1 / (p : ℚ) := by
      linarith [show ((q : ℚ) + 1) / (N : ℚ) - (q : ℚ) / (N : ℚ) = 1 / (N : ℚ) by ring]
    exact abs_le.mpr ⟨hdiff2, hdiff1⟩
  unfold tvDist l1Dist
  calc
    (1 : ℚ) / 2 * ∑ z : ZMod p, |(mapDist (fun k : Fin N => (k.1 : ZMod p)) (unifDist (Fin N))).p z -
        (unifDist (ZMod p)).p z|
        ≤ (1 : ℚ) / 2 * ∑ _z : ZMod p, (1 / (N : ℚ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpoint z) (by norm_num)
    _ = (1 : ℚ) / 2 * ((p : ℚ) / (2 : ℚ) ^ kp) := by
          simp [Finset.sum_const, nsmul_eq_mul, ZMod.card, N, div_eq_mul_inv]
    _ ≤ (p : ℚ) / (2 : ℚ) ^ kp := by
          have hpnn : (0 : ℚ) ≤ (p : ℚ) / (2 : ℚ) ^ kp := by positivity
          linarith

/-- Functorial pushforward across independent product distributions. -/
theorem mapDist_prodMap {α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂] (f₁ : α₁ → β₁) (f₂ : α₂ → β₂)
    (P : NisanZuckermanExtractorCore.Dist α₁) (Q : NisanZuckermanExtractorCore.Dist α₂) :
    mapDist (fun pr : α₁ × α₂ => (f₁ pr.1, f₂ pr.2)) (prodDist P Q) =
      prodDist (mapDist f₁ P) (mapDist f₂ Q) := by
  ext ⟨b₁, b₂⟩
  dsimp only [mapDist, prodDist]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a₁ : α₁, (∑ a₂ : α₂, if (f₁ a₁, f₂ a₂) = (b₁, b₂) then P.p a₁ * Q.p a₂ else 0) =
      (if f₁ a₁ = b₁ then P.p a₁ else 0) * (∑ a₂ : α₂, if f₂ a₂ = b₂ then Q.p a₂ else 0) :=
    fun a₁ => by
      by_cases h : f₁ a₁ = b₁
      · simp only [h, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        by_cases h2 : f₂ a₂ = b₂ <;> simp [h2]
      · simp only [h, ↓reduceIte, zero_mul]
        exact Finset.sum_eq_zero fun a₂ _ => by
          simp only [show (f₁ a₁, f₂ a₂) ≠ (b₁, b₂) from fun heq => h (congrArg Prod.fst heq), ↓reduceIte]
  simp_rw [h1, ← Finset.sum_mul]

private def snocPiEquiv (n : Nat) (γ : Type) : (Fin (n + 1) → γ) ≃ (Fin n → γ) × γ where
  toFun g := (fun i => g i.castSucc, g (Fin.last n))
  invFun pr i := if h : i.1 < n then pr.1 ⟨i.1, h⟩ else pr.2
  left_inv g := by
    funext i
    by_cases h : i.1 < n
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]
      have hi : i = Fin.last n := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
      rw [hi]
  right_inv pr := by
    ext i
    · dsimp only [Fin.castSucc]
      simp [i.isLt]
    · dsimp only [Fin.last]
      simp

/-- Tensorization of statistical distance across `n` independent coordinates (`Fin n → α`). -/
theorem tvDist_pi_unif_le {α β : Type} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [DecidableEq β]
    (n : Nat) (f : α → β) {ε : ℚ}
    (hε : tvDist (mapDist f (unifDist α)) (unifDist β) ≤ ε) :
    tvDist (mapDist (fun g : Fin n → α => fun i => f (g i)) (unifDist (Fin n → α)))
      (unifDist (Fin n → β)) ≤ (n : ℚ) * ε := by
  have hε0 : 0 ≤ ε := le_trans (tvDist_nonneg _ _) hε
  induction n with
  | zero =>
      have heq : mapDist (fun (g : Fin 0 → α) (i : Fin 0) => f (g i)) (unifDist (Fin 0 → α)) =
          unifDist (Fin 0 → β) := by
        ext h
        dsimp only [mapDist, unifDist]
        have hc1 : Fintype.card (Fin 0 → α) = 1 := by simp
        have hc2 : Fintype.card (Fin 0 → β) = 1 := by simp
        have hsub : ∀ g : Fin 0 → α, (fun i => f (g i)) = h := fun _ => by funext i; exact Fin.elim0 i
        simp [hc1, hc2, hsub]
      rw [heq, tvDist_self]
      simp
  | succ n ih =>
      classical
      have hunif_a : unifDist (Fin (n + 1) → α) =
          mapDist (snocPiEquiv n α).symm (prodDist (unifDist (Fin n → α)) (unifDist α)) := by
        rw [prodDist_unif]
        exact (mapDist_unif_of_bijective (snocPiEquiv n α).symm
          (snocPiEquiv n α).symm.bijective).symm
      have hunif_b : unifDist (Fin (n + 1) → β) =
          mapDist (snocPiEquiv n β).symm (prodDist (unifDist (Fin n → β)) (unifDist β)) := by
        rw [prodDist_unif]
        exact (mapDist_unif_of_bijective (snocPiEquiv n β).symm
          (snocPiEquiv n β).symm.bijective).symm
      have hcomp_eq : mapDist (fun g : Fin (n + 1) → α => fun i => f (g i))
            (unifDist (Fin (n + 1) → α)) =
          mapDist (snocPiEquiv n β).symm
            (prodDist (mapDist (fun g : Fin n → α => fun i => f (g i)) (unifDist (Fin n → α)))
              (mapDist f (unifDist α))) := by
        rw [hunif_a, mapDist_comp, ← mapDist_prodMap, mapDist_comp]
        congr 1
        funext ⟨g, a⟩ i
        change f (if hi : i.1 < n then g ⟨i.1, hi⟩ else a) =
          if hi : i.1 < n then f (g ⟨i.1, hi⟩) else f a
        split_ifs <;> rfl
      rw [hcomp_eq, hunif_b]
      calc
        tvDist (mapDist (snocPiEquiv n β).symm _) (mapDist (snocPiEquiv n β).symm _)
            ≤ tvDist (prodDist (mapDist (fun g : Fin n → α => fun i => f (g i)) (unifDist (Fin n → α)))
                (mapDist f (unifDist α)))
              (prodDist (unifDist (Fin n → β)) (unifDist β)) :=
                tvDist_mapDist_le (snocPiEquiv n β).symm _ _
        _ ≤ tvDist (mapDist (fun g : Fin n → α => fun i => f (g i)) (unifDist (Fin n → α)))
              (unifDist (Fin n → β)) +
            tvDist (mapDist f (unifDist α)) (unifDist β) := tvDist_prodDist_le _ _ _ _
        _ ≤ (n : ℚ) * ε + ε := add_le_add ih hε
        _ = ((n + 1 : Nat) : ℚ) * ε := by push_cast; ring

/-- Step-seed bit length `(2 * m₀ + t) + r * (2 * rMom * kp)` for the bit-level block extractor. -/
def nzBitStepSeedLen (kp rMom r t m₀ : Nat) : Nat :=
  toeplitzSeedLen m₀ t + r * (2 * rMom * kp)

/-- Total seed length `t * p + K * nzBitStepSeedLen kp rMom r t m₀` for `nzBitRecyclingPRG`. -/
def nzBitPRGSeedLen (p kp rMom r t m₀ K : Nat) : Nat :=
  t * p + K * nzBitStepSeedLen kp rMom r t m₀

/-- Decode `nzBitStepSeedLen kp rMom r t m₀` random bits into `(ToeplitzSeed m₀ t × PolySeeds p rMom r)`. -/
def decodeStepSeed {p kp rMom r t m₀ : Nat}
    (bits : Fin (nzBitStepSeedLen kp rMom r t m₀) → Bool) :
    ToeplitzSeed m₀ t × PolySeeds p rMom r :=
  let sp := splitAddBits (a := toeplitzSeedLen m₀ t) (b := r * (2 * rMom * kp)) bits
  let hPart := splitAddBits (a := m₀ + t) (b := m₀) sp.1
  let blocks := splitMulBits (a := r) (b := 2 * rMom * kp) sp.2
  (hPart, fun l =>
    let row := splitMulBits (a := 2 * rMom) (b := kp) (blocks l)
    fun j => decodeZModBits (row j))

private theorem decodeStepSeed_tvDist_le (p kp rMom r t m₀ : Nat) [Fact p.Prime] :
    tvDist (mapDist (decodeStepSeed (p := p) (kp := kp) (rMom := rMom) (r := r) (t := t) (m₀ := m₀))
        (unifDist (Fin (nzBitStepSeedLen kp rMom r t m₀) → Bool)))
      (unifDist (ToeplitzSeed m₀ t × PolySeeds p rMom r)) ≤
      (r : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp)) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let fTop : (Fin (toeplitzSeedLen m₀ t) → Bool) → ToeplitzSeed m₀ t :=
    splitAddBits (a := m₀ + t) (b := m₀)
  let fRow : (Fin (2 * rMom * kp) → Bool) → (Fin (2 * rMom) → ZMod p) := fun u j =>
    decodeZModBits (splitMulBits (a := 2 * rMom) (b := kp) u j)
  let fPoly : (Fin (r * (2 * rMom * kp)) → Bool) → PolySeeds p rMom r := fun v l =>
    fRow (splitMulBits (a := r) (b := 2 * rMom * kp) v l)
  have hfTop : mapDist fTop (unifDist (Fin (toeplitzSeedLen m₀ t) → Bool)) =
      unifDist (ToeplitzSeed m₀ t) := by
    rw [← prodDist_unif]
    exact mapDist_splitAddBits_unif (m₀ + t) m₀
  have hfRow : tvDist (mapDist fRow (unifDist (Fin (2 * rMom * kp) → Bool)))
      (unifDist (Fin (2 * rMom) → ZMod p)) ≤ (2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp) := by
    have hcomp : mapDist fRow (unifDist (Fin (2 * rMom * kp) → Bool)) =
        mapDist (fun g : Fin (2 * rMom) → Fin kp → Bool => fun j => decodeZModBits (g j))
          (unifDist (Fin (2 * rMom) → Fin kp → Bool)) := by
      rw [← mapDist_splitMulBits_unif (2 * rMom) kp, mapDist_comp]
    rw [hcomp]
    have hbound := tvDist_pi_unif_le (2 * rMom) (decodeZModBits (p := p) (kp := kp))
      (tvDist_decodeZModBits_unif p kp)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hbound
  have hfPoly : tvDist (mapDist fPoly (unifDist (Fin (r * (2 * rMom * kp)) → Bool)))
      (unifDist (PolySeeds p rMom r)) ≤ (r : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp)) := by
    have hcomp : mapDist fPoly (unifDist (Fin (r * (2 * rMom * kp)) → Bool)) =
        mapDist (fun g : Fin r → Fin (2 * rMom * kp) → Bool => fun l => fRow (g l))
          (unifDist (Fin r → Fin (2 * rMom * kp) → Bool)) := by
      rw [← mapDist_splitMulBits_unif r (2 * rMom * kp), mapDist_comp]
    rw [hcomp]
    exact tvDist_pi_unif_le r fRow hfRow
  have hdec : mapDist (decodeStepSeed (p := p) (kp := kp) (rMom := rMom) (r := r) (t := t) (m₀ := m₀))
        (unifDist (Fin (nzBitStepSeedLen kp rMom r t m₀) → Bool)) =
      prodDist (mapDist fTop (unifDist (Fin (toeplitzSeedLen m₀ t) → Bool)))
        (mapDist fPoly (unifDist (Fin (r * (2 * rMom * kp)) → Bool))) := by
    rw [← mapDist_prodMap fTop fPoly, ← mapDist_splitAddBits_unif (toeplitzSeedLen m₀ t) (r * (2 * rMom * kp)),
      mapDist_comp]
    rfl
  rw [hdec, ← prodDist_unif, hfTop]
  calc
    tvDist (prodDist (unifDist (ToeplitzSeed m₀ t)) (mapDist fPoly _))
        (prodDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (PolySeeds p rMom r)))
        ≤ tvDist (unifDist (ToeplitzSeed m₀ t)) (unifDist (ToeplitzSeed m₀ t)) +
          tvDist (mapDist fPoly _) (unifDist (PolySeeds p rMom r)) := tvDist_prodDist_le _ _ _ _
    _ ≤ 0 + (r : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp)) := by
          rw [tvDist_self]; exact add_le_add le_rfl hfPoly
    _ = _ := zero_add _

/-- Pure bit-string Nisan–Zuckerman single-stage block-source recycling PRG mapping
`nzBitPRGSeedLen p kp rMom r t m₀ K` seed bits to `K * (r * m₀)` pseudorandom bits. -/
def nzBitRecyclingPRG {p kp rMom r t m₀ K : Nat} (hp : 0 < p)
    (seed : Fin (nzBitPRGSeedLen p kp rMom r t m₀ K) → Bool) :
    Fin (K * (r * m₀)) → Bool :=
  let sp := splitAddBits (a := t * p) (b := K * nzBitStepSeedLen kp rMom r t m₀) seed
  let steps := splitMulBits (a := K) (b := nzBitStepSeedLen kp rMom r t m₀) sp.2
  joinMulBits (fun j : Fin K => joinMulBits (nzBlockExtAlg hp sp.1 (decodeStepSeed (steps j))))

open Classical in
/-- **Bit-String Nisan–Zuckerman Single-Stage Recycling ROBP Fooling Theorem:**
pure bit-string `nzBitRecyclingPRG hp` fools every width-`W` length-`K * (r * m₀)` ROBP within
`K * (r * (2 * rMom) * (p / 2^kp)) + K * (δ₁ + r * nzBlockStepErr p rMom t m₀ L γ δ₂)`. -/
theorem nzBitRecyclingPRG_fools_robp {p kp rMom r t m₀ kMin kSub W K L : Nat} [Fact p.Prime]
    (hrm : 1 ≤ rMom) (ht : t ≤ p) (htpos : 1 ≤ t) (hm₀ : 8 * m₀ ≤ t) (hL : 1 ≤ L)
    (h58 : 5 * (t * p) ≤ 8 * kSub) (hkMargin : kSub + r * t ≤ kMin)
    {γ δ₁ δ₂ : ℚ} (hγ0 : 0 < γ) (hγhalf : γ ≤ 1 / 2)
    (hδ₁0 : 0 < δ₁) (hδ₂0 : 0 < δ₂)
    (hWpow : (W : ℚ) * (2 : ℚ) ^ kMin ≤ (2 : ℚ) ^ (t * p) * δ₁)
    (hδ₂pow : ((1 : ℚ) / 2) ^ (kMin - (kSub + r * t)) ≤ δ₂)
    (hηhalf : dyadicRho ^ L ≤ 1 / 2) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    robpFools W (K * (r * m₀)) (nzBitRecyclingPRG (kp := kp) (rMom := rMom) (r := r)
      (t := t) (m₀ := m₀) (K := K) hp)
      ((K : ℚ) * ((r : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp))) +
        (K : ℚ) * (δ₁ + (r : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂)) := by
  intro hp M
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let algPRG : (Fin (t * p) → Bool) × (Fin K → ToeplitzSeed m₀ t × PolySeeds p rMom r) →
      Fin (K * (r * m₀)) → Bool :=
    fun xys => joinMulBits (fun j : Fin K => joinMulBits (nzBlockExtAlg hp xys.1 (xys.2 j)))
  let decSeed : (Fin (t * p) → Bool) × (Fin (K * nzBitStepSeedLen kp rMom r t m₀) → Bool) →
      (Fin (t * p) → Bool) × (Fin K → ToeplitzSeed m₀ t × PolySeeds p rMom r) :=
    fun pr =>
      (pr.1, fun j => decodeStepSeed (splitMulBits (a := K) (b := nzBitStepSeedLen kp rMom r t m₀) pr.2 j))
  have hcomp : mapDist (nzBitRecyclingPRG (kp := kp) (rMom := rMom) (r := r) (t := t) (m₀ := m₀) (K := K) hp)
        (unifDist (Fin (nzBitPRGSeedLen p kp rMom r t m₀ K) → Bool)) =
      mapDist algPRG (mapDist decSeed
        (prodDist (unifDist (Fin (t * p) → Bool)) (unifDist (Fin (K * nzBitStepSeedLen kp rMom r t m₀) → Bool)))) := by
    rw [← mapDist_splitAddBits_unif (t * p) (K * nzBitStepSeedLen kp rMom r t m₀), mapDist_comp, mapDist_comp]
    rfl
  have hdec_tv : tvDist
      (mapDist decSeed (prodDist (unifDist (Fin (t * p) → Bool))
        (unifDist (Fin (K * nzBitStepSeedLen kp rMom r t m₀) → Bool))))
      (unifDist ((Fin (t * p) → Bool) × (Fin K → ToeplitzSeed m₀ t × PolySeeds p rMom r))) ≤
      (K : ℚ) * ((r : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp))) := by
    let gStep : (Fin (K * nzBitStepSeedLen kp rMom r t m₀) → Bool) →
        (Fin K → ToeplitzSeed m₀ t × PolySeeds p rMom r) := fun v j =>
      decodeStepSeed (splitMulBits (a := K) (b := nzBitStepSeedLen kp rMom r t m₀) v j)
    have hmap : mapDist decSeed (prodDist (unifDist (Fin (t * p) → Bool))
          (unifDist (Fin (K * nzBitStepSeedLen kp rMom r t m₀) → Bool))) =
        prodDist (unifDist (Fin (t * p) → Bool))
          (mapDist gStep (unifDist (Fin (K * nzBitStepSeedLen kp rMom r t m₀) → Bool))) := by
      have hid : (unifDist (Fin (t * p) → Bool)) = mapDist id (unifDist (Fin (t * p) → Bool)) := by
        ext x; simp [mapDist, Finset.sum_ite_eq']
      conv_rhs => rw [hid, ← mapDist_prodMap id gStep]
      convert rfl
      simp [id]
    have hg_eq : mapDist gStep (unifDist (Fin (K * nzBitStepSeedLen kp rMom r t m₀) → Bool)) =
        mapDist (fun f : Fin K → Fin (nzBitStepSeedLen kp rMom r t m₀) → Bool => fun j => decodeStepSeed (f j))
          (unifDist (Fin K → Fin (nzBitStepSeedLen kp rMom r t m₀) → Bool)) := by
      rw [← mapDist_splitMulBits_unif K (nzBitStepSeedLen kp rMom r t m₀),
        mapDist_comp (g := fun f : Fin K → Fin (nzBitStepSeedLen kp rMom r t m₀) → Bool =>
          fun j => decodeStepSeed (f j)) (f := splitMulBits (a := K) (b := nzBitStepSeedLen kp rMom r t m₀))]
    have hg_tv : tvDist (mapDist gStep (unifDist (Fin (K * nzBitStepSeedLen kp rMom r t m₀) → Bool)))
        (unifDist (Fin K → ToeplitzSeed m₀ t × PolySeeds p rMom r)) ≤
        (K : ℚ) * ((r : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp))) := by
      rw [hg_eq]
      convert tvDist_pi_unif_le K decodeStepSeed (decodeStepSeed_tvDist_le p kp rMom r t m₀)
    rw [hmap, ← prodDist_unif]
    calc
      tvDist (prodDist (unifDist (Fin (t * p) → Bool)) (mapDist gStep _))
          (prodDist (unifDist (Fin (t * p) → Bool)) (unifDist _))
          ≤ tvDist (unifDist (Fin (t * p) → Bool)) (unifDist (Fin (t * p) → Bool)) +
            tvDist (mapDist gStep _) (unifDist _) := tvDist_prodDist_le _ _ _ _
      _ ≤ 0 + _ := by rw [tvDist_self]; exact add_le_add le_rfl hg_tv
      _ = _ := zero_add _
  have halg := nzBlockAlgRecycling_fools_robp hrm ht htpos hm₀ hL h58 hkMargin hγ0 hγhalf hδ₁0 hδ₂0
    hWpow hδ₂pow hηhalf M
  have h1 : |robpProb M (mapDist (nzBitRecyclingPRG hp)
          (unifDist (Fin (nzBitPRGSeedLen p kp rMom r t m₀ K) → Bool))) -
        robpProb M (mapDist algPRG
          (unifDist ((Fin (t * p) → Bool) × (Fin K → ToeplitzSeed m₀ t × PolySeeds p rMom r))))| ≤
      (K : ℚ) * ((r : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp))) := by
    rw [hcomp, robpProb, robpProb]
    calc
      |probEvent (mapDist algPRG (mapDist decSeed _)) (robpEval M) -
          probEvent (mapDist algPRG (unifDist _)) (robpEval M)|
          ≤ tvDist (mapDist algPRG (mapDist decSeed _)) (mapDist algPRG (unifDist _)) :=
            abs_probEvent_sub_le_tvDist _ _ _
      _ ≤ tvDist (mapDist decSeed _) (unifDist _) := tvDist_mapDist_le algPRG _ _
      _ ≤ _ := hdec_tv
  exact le_trans (abs_sub_le _ (robpProb M (mapDist algPRG (unifDist _))) _) (add_le_add h1 halg)

end BitSeedDecoding

/-! ## Section 2: `ROBP` Composition and Independent-Block Fooling -/

section ROBPComposition

private theorem robpRunFrom_k_congr {W L : Nat} (M : ROBP W L) (s : Fin W)
    {k₁ k₂ m : Nat} (hk : k₁ = k₂) (h1 : k₁ + m ≤ L) (bits : Fin m → Bool) :
    robpRunFrom M s k₁ m h1 bits = robpRunFrom M s k₂ m (hk ▸ h1) bits := by
  subst hk
  rfl

private theorem robpRunBlocks_k_congr {W L : Nat} (M : ROBP W L) (s : Fin W)
    {k₁ k₂ K m : Nat} (hk : k₁ = k₂) (h1 : k₁ + K * m ≤ L) (blocks : Fin K → Fin m → Bool) :
    robpRunBlocks M s k₁ K m h1 blocks = robpRunBlocks M s k₂ K m (hk ▸ h1) blocks := by
  subst hk
  rfl

/-- Independent-block hybrid lemma: applying `G₂ : (Fin s₂ → Bool) → (Fin m → Bool)` independently across
`K` blocks fools every width-`W` length-`K * m` ROBP within `K * ε₂`. -/
theorem robp_indep_blocks_fooling {W K s₂ m : Nat} {ε₂ : ℚ}
    (G₂ : (Fin s₂ → Bool) → (Fin m → Bool)) (hε₂ : robpFools W m G₂ ε₂) :
    robpFools W (K * m)
      (fun z : Fin (K * s₂) → Bool => joinMulBits (fun j : Fin K => G₂ (splitMulBits z j)))
      ((K : ℚ) * ε₂) := by
  intro M
  let M0 : ROBP W m := ⟨M.start, fun _ s _ => s, fun _ => false⟩
  have hε₂0 : 0 ≤ ε₂ := le_trans (abs_nonneg _) (hε₂ M0)
  have hmap : mapDist (fun z : Fin (K * s₂) → Bool =>
        joinMulBits (fun j : Fin K => G₂ (splitMulBits z j)))
      (unifDist (Fin (K * s₂) → Bool)) =
      mapDist (fun us : Fin K → Fin s₂ → Bool => joinMulBits (fun j : Fin K => G₂ (us j)))
        (unifDist (Fin K → Fin s₂ → Bool)) := by
    rw [← mapDist_splitMulBits_unif K s₂, mapDist_comp]
  rw [hmap]
  let hybProb : Nat → ℚ := fun k =>
    ∑ us : Fin K → Fin s₂ → Bool, (unifDist (Fin K → Fin s₂ → Bool)).p us *
      ∑ vs : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p vs *
        if robpEval M (joinMulBits (fun l : Fin K => if l.1 < k then G₂ (us l) else vs l)) = true
        then 1 else 0
  have hhyb_K : hybProb K =
      robpProb M (mapDist (fun us : Fin K → Fin s₂ → Bool => joinMulBits (fun j => G₂ (us j)))
        (unifDist (Fin K → Fin s₂ → Bool))) := by
    rw [robpProb, probEvent_mapDist]
    unfold probEvent
    dsimp only [hybProb]
    refine Finset.sum_congr rfl fun us _ => ?_
    have hcon : ∀ vs : Fin K → Fin m → Bool,
        (if robpEval M (joinMulBits (fun l : Fin K => if l.1 < K then G₂ (us l) else vs l)) = true
          then (1 : ℚ) else 0) =
        if robpEval M (joinMulBits (fun l : Fin K => G₂ (us l))) = true then 1 else 0 := fun vs => by
      have hfn : (fun l : Fin K => if l.1 < K then G₂ (us l) else vs l) =
          fun l => G₂ (us l) := by funext l; simp [l.isLt]
      rw [hfn]
    simp_rw [hcon, ← Finset.sum_mul, (unifDist _).sum_one, one_mul]
    split_ifs <;> ring
  have hhyb_0 : hybProb 0 = robpProb M (unifDist (Fin (K * m) → Bool)) := by
    rw [robpProb, ← mapDist_joinMulBits_unif K m, probEvent_mapDist]
    unfold probEvent
    dsimp only [hybProb]
    have h0_eq : ∀ (us : Fin K → Fin s₂ → Bool) (vs : Fin K → Fin m → Bool),
        joinMulBits (fun l : Fin K => if l.1 < 0 then G₂ (us l) else vs l) = joinMulBits vs :=
      fun _ vs => congrArg joinMulBits (funext fun l => by simp)
    simp_rw [h0_eq]
    have h1 : (∑ us : Fin K → Fin s₂ → Bool,
        (unifDist (Fin K → Fin s₂ → Bool)).p us *
          ∑ vs : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p vs *
            (if robpEval M (joinMulBits vs) = true then (1 : ℚ) else 0)) =
        ∑ vs : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p vs *
          (if robpEval M (joinMulBits vs) = true then 1 else 0) := by
      rw [← Finset.sum_mul, (unifDist (Fin K → Fin s₂ → Bool)).sum_one, one_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun vs _ => by split_ifs <;> ring
  have hstep : ∀ k : Nat, k < K → |hybProb (k + 1) - hybProb k| ≤ ε₂ := by
    intro k hk
    let k₀ : Fin K := ⟨k, hk⟩
    let mkProg : (Fin K → Fin s₂ → Bool) → (Fin K → Fin m → Bool) → ROBP W m := fun us vs =>
      let z := robpRunBlocks M M.start 0 k m (by
        have hle : k * m ≤ K * m := Nat.mul_le_mul_right m (le_of_lt hk)
        omega) (fun j => G₂ (us ⟨j.1, lt_trans j.isLt hk⟩))
      { start := z
        step := fun i w b => M.step ⟨k * m + i.1, by
          have hle : (k + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
          rw [Nat.succ_mul] at hle; omega⟩ w b
        acc := fun w => M.acc (robpRunBlocks M w ((k + 1) * m) (K - (k + 1)) m (by
          have heq : (k + 1 + (K - (k + 1))) * m = K * m := by rw [Nat.add_sub_of_le hk]
          rw [Nat.add_mul] at heq; omega) (fun j => vs ⟨k + 1 + j.1, by omega⟩)) }
    have hrun_mk : ∀ (us : Fin K → Fin s₂ → Bool) (vs : Fin K → Fin m → Bool) (blk : Fin m → Bool)
        (b : Nat) (hb : b ≤ m) (s : Fin W),
        robpRunFrom (mkProg us vs) s 0 b (by omega) (fun i => blk ⟨i.1, lt_of_lt_of_le i.isLt hb⟩) =
        robpRunFrom M s (k * m) b (by
          have hle : (k + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
          rw [Nat.succ_mul] at hle; omega) (fun i => blk ⟨i.1, lt_of_lt_of_le i.isLt hb⟩) := by
      intro us vs blk b hb s
      induction b with
      | zero => rfl
      | succ b ih =>
          dsimp only [robpRunFrom]
          rw [ih (Nat.le_of_lt hb)]
          dsimp only [mkProg]
          congr 2
          omega
    have heval_step : ∀ (bStep : Bool) (us : Fin K → Fin s₂ → Bool) (vs : Fin K → Fin m → Bool),
        robpEval M (joinMulBits (fun l : Fin K =>
          if l.1 < k then G₂ (us l)
          else if l = k₀ then (if bStep then G₂ (us k₀) else vs k₀)
          else vs l)) =
        robpEval (mkProg us vs) (if bStep then G₂ (us k₀) else vs k₀) := by
      intro bStep us vs
      unfold robpEval
      rw [robpRunFrom_joinMulBits]
      have hK_eq : K = k + (1 + (K - (k + 1))) := by omega
      let blocks' : Fin (k + (1 + (K - (k + 1)))) → Fin m → Bool := fun l =>
        let l' : Fin K := ⟨l.1, by omega⟩
        if l'.1 < k then G₂ (us l')
        else if l' = k₀ then (if bStep then G₂ (us k₀) else vs k₀)
        else vs l'
      have hcast_gen : ∀ {N : Nat} (hN : K = N) (hL : 0 + N * m ≤ K * m)
          (b₁ : Fin K → Fin m → Bool) (b₂ : Fin N → Fin m → Bool),
          (∀ i (hi : i < K), b₁ ⟨i, hi⟩ = b₂ ⟨i, hN ▸ hi⟩) →
          robpRunBlocks M M.start 0 K m (by omega) b₁ = robpRunBlocks M M.start 0 N m hL b₂ := by
        intro N hN hL b₁ b₂ hb; subst hN; congr 1; funext i; exact hb i.1 i.isLt
      have hcast := hcast_gen hK_eq (by rw [← hK_eq]; omega)
        (fun l : Fin K => if l.1 < k then G₂ (us l)
          else if l = k₀ then (if bStep then G₂ (us k₀) else vs k₀) else vs l)
        blocks' (fun _ _ => rfl)
      rw [hcast, robpRunBlocks_split M M.start 0 k (1 + (K - (k + 1))) m]
      have hpref : (fun j : Fin k => blocks' ⟨j.1, by omega⟩) =
          fun j : Fin k => G₂ (us ⟨j.1, lt_trans j.isLt hk⟩) := by
        funext j; dsimp only [blocks']; simp [j.isLt]
      rw [hpref]
      change M.acc (robpRunBlocks M (mkProg us vs).start (0 + k * m) (1 + (K - (k + 1))) m _ _) = _
      rw [robpRunBlocks_split M (mkProg us vs).start (0 + k * m) 1 (K - (k + 1)) m]
      have hk1m : (k + 1) * m ≤ K * m := Nat.mul_le_mul_right m hk
      have hblk1 : robpRunBlocks M (mkProg us vs).start (0 + k * m) 1 m (by rw [Nat.succ_mul] at hk1m; omega)
          (fun j : Fin 1 => blocks' ⟨k + j.1, by omega⟩) =
          robpRunFrom (mkProg us vs) (mkProg us vs).start 0 m (by omega)
            (if bStep then G₂ (us k₀) else vs k₀) := by
        dsimp only [robpRunBlocks]
        have h0 : blocks' ⟨k + (Fin.last 0).1, by omega⟩ =
            (if bStep then G₂ (us k₀) else vs k₀) := by
          dsimp only [blocks', Fin.last]
          have hnk : ¬ (k < k) := Nat.lt_irrefl k
          have hek : (⟨k, hk⟩ : Fin K) = k₀ := rfl
          simp [hnk, hek]
        rw [h0, robpRunFrom_k_congr M _ (show 0 + k * m + 0 * m = k * m by ring)]
        exact (hrun_mk us vs _ m le_rfl (mkProg us vs).start).symm
      have hsuf : (fun j : Fin (K - (k + 1)) => blocks' ⟨k + (1 + j.1), by omega⟩) =
          fun j => vs ⟨k + 1 + j.1, by omega⟩ := by
        funext j; dsimp only [blocks']
        have hnk : ¬ (k + (1 + j.1) < k) := by omega
        have hne : (⟨k + (1 + j.1), by omega⟩ : Fin K) ≠ k₀ := fun h => by
          have := congrArg Fin.val h; simp [k₀] at this
        simp only [hnk, hne, ↓reduceIte]
        congr 1
        exact Fin.ext (by dsimp; omega)
      rw [hblk1, hsuf]
      have hoff : 0 + k * m + 1 * m = (k + 1) * m := by ring
      have hacc_eq : M.acc (robpRunBlocks M (robpRunFrom (mkProg us vs) (mkProg us vs).start 0 m (by omega)
            (if bStep then G₂ (us k₀) else vs k₀)) (0 + k * m + 1 * m) (K - (k + 1)) m
            (by rw [hoff]; have heq : (k + 1 + (K - (k + 1))) * m = K * m := by rw [Nat.add_sub_of_le hk]
                rw [Nat.add_mul] at heq; omega)
            (fun j => vs ⟨k + 1 + j.1, by omega⟩)) =
          robpEval (mkProg us vs) (if bStep then G₂ (us k₀) else vs k₀) := by
        rw [robpRunBlocks_k_congr M _ hoff]
        rfl
      exact hacc_eq
    have hsplit : ∀ bStep : Bool,
        hybProb (if bStep then k + 1 else k) =
        ∑ us : Fin K → Fin s₂ → Bool, (unifDist (Fin K → Fin s₂ → Bool)).p us *
          ∑ vs : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p vs *
            probEvent (if bStep then mapDist G₂ (unifDist (Fin s₂ → Bool))
              else unifDist (Fin m → Bool)) (robpEval (mkProg us vs)) := by
      intro bStep
      let coreFn : (Fin K → Fin s₂ → Bool) → (Fin K → Fin m → Bool) → ℚ := fun us vs =>
        if robpEval (mkProg us vs) (if bStep then G₂ (us k₀) else vs k₀) = true then 1 else 0
      have hupd_us : ∀ us uNew vs, mkProg (Function.update us k₀ uNew) vs = mkProg us vs := fun us uNew vs => by
        dsimp only [mkProg]
        congr 2; funext j
        have hne : (⟨j.1, lt_trans j.isLt hk⟩ : Fin K) ≠ k₀ := fun h => by
          have hv : j.1 = k := congrArg Fin.val h; exact absurd hv (ne_of_lt j.isLt)
        simp [Function.update, hne]
      have hupd_vs : ∀ us vs vNew, mkProg us (Function.update vs k₀ vNew) = mkProg us vs := fun us vs vNew => by
        have hfn : (fun j : Fin (K - (k + 1)) =>
            Function.update vs k₀ vNew ⟨k + 1 + j.1, by omega⟩) =
            fun j => vs ⟨k + 1 + j.1, by omega⟩ := by
          funext j
          have hne : (⟨k + 1 + j.1, by omega⟩ : Fin K) ≠ k₀ := fun h => by
            have hv := congrArg Fin.val h; simp [k₀] at hv; omega
          simp [Function.update, hne]
        dsimp only [mkProg]
        simp only [hfn]
      have hvec : ∀ (us : Fin K → Fin s₂ → Bool) (vs : Fin K → Fin m → Bool),
          (fun l : Fin K => if l.1 < (if bStep = true then k + 1 else k) then G₂ (us l) else vs l) =
          fun l : Fin K => if l.1 < k then G₂ (us l)
            else if l = k₀ then (if bStep then G₂ (us k₀) else vs k₀) else vs l := fun us vs => by
        funext l
        by_cases hlk : l.1 < k
        · cases bStep <;> simp [hlk, Nat.lt_succ_of_lt hlk]
        · by_cases hlk0 : l = k₀
          · subst hlk0; cases bStep <;> simp [show ¬ (k₀.1 < k) by simp [k₀], show k₀.1 < k + 1 by simp [k₀]]
          · have : ¬ (l.1 < k + 1) := by have : l.1 ≠ k := fun h => hlk0 (Fin.ext h); omega
            cases bStep <;> simp [hlk, this, hlk0]
      have hstep_val : ∀ us vs,
          robpEval M (joinMulBits (fun l : Fin K =>
            if l.1 < (if bStep = true then k + 1 else k) then G₂ (us l) else vs l)) =
          robpEval (mkProg us vs) (if bStep then G₂ (us k₀) else vs k₀) := fun us vs => by
        rw [hvec us vs]; exact heval_step bStep us vs
      dsimp only [hybProb]
      simp_rw [hstep_val]
      have havg_u : ∀ (g : (Fin K → Fin s₂ → Bool) → ℚ),
          ∑ us : Fin K → Fin s₂ → Bool, (unifDist (Fin K → Fin s₂ → Bool)).p us * g us =
          ∑ us : Fin K → Fin s₂ → Bool, (unifDist (Fin K → Fin s₂ → Bool)).p us *
            ∑ uNew : Fin s₂ → Bool, (unifDist (Fin s₂ → Bool)).p uNew *
              g (Function.update us k₀ uNew) := fun g => by
        classical
        simp only [unifDist_apply, ← Finset.mul_sum]
        congr 1
        let swapFn : (Fin K → Fin s₂ → Bool) × (Fin s₂ → Bool) →
            (Fin K → Fin s₂ → Bool) × (Fin s₂ → Bool) :=
          fun pr => (Function.update pr.1 k₀ pr.2, pr.1 k₀)
        have hswap : Function.Involutive swapFn := fun ⟨f, a⟩ => by
          simp only [swapFn, Function.update_self]
          refine Prod.ext (funext fun j => ?_) rfl
          by_cases hj : j = k₀
          · subst hj; simp
          · simp [Function.update, hj]
        have hbij := Function.Involutive.bijective hswap
        have hsum_eq := Fintype.sum_bijective swapFn hbij (fun pr => g (swapFn pr).1)
          (fun pr => g pr.1) (fun _ => rfl)
        have hLHS : ∑ pr : (Fin K → Fin s₂ → Bool) × (Fin s₂ → Bool), g pr.1 =
            (Fintype.card (Fin s₂ → Bool) : ℚ) * ∑ f, g f := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        have hRHS : ∑ pr : (Fin K → Fin s₂ → Bool) × (Fin s₂ → Bool), g (swapFn pr).1 =
            ∑ f, ∑ a, g (Function.update f k₀ a) := by rw [Fintype.sum_prod_type]
        have hc : (Fintype.card (Fin s₂ → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hres : ∑ f, g f = (Fintype.card (Fin s₂ → Bool) : ℚ)⁻¹ *
            ∑ f, ∑ a, g (Function.update f k₀ a) := by
          rw [← hRHS, hsum_eq, hLHS]; field_simp [hc]
        rw [hres, Finset.mul_sum]
      have havg_v : ∀ (g : (Fin K → Fin m → Bool) → ℚ),
          ∑ vs : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p vs * g vs =
          ∑ vs : Fin K → Fin m → Bool, (unifDist (Fin K → Fin m → Bool)).p vs *
            ∑ vNew : Fin m → Bool, (unifDist (Fin m → Bool)).p vNew *
              g (Function.update vs k₀ vNew) := fun g => by
        classical
        simp only [unifDist_apply, ← Finset.mul_sum]
        congr 1
        let swapFn : (Fin K → Fin m → Bool) × (Fin m → Bool) →
            (Fin K → Fin m → Bool) × (Fin m → Bool) :=
          fun pr => (Function.update pr.1 k₀ pr.2, pr.1 k₀)
        have hswap : Function.Involutive swapFn := fun ⟨f, a⟩ => by
          simp only [swapFn, Function.update_self]
          refine Prod.ext (funext fun j => ?_) rfl
          by_cases hj : j = k₀
          · subst hj; simp
          · simp [Function.update, hj]
        have hbij := Function.Involutive.bijective hswap
        have hsum_eq := Fintype.sum_bijective swapFn hbij (fun pr => g (swapFn pr).1)
          (fun pr => g pr.1) (fun _ => rfl)
        have hLHS : ∑ pr : (Fin K → Fin m → Bool) × (Fin m → Bool), g pr.1 =
            (Fintype.card (Fin m → Bool) : ℚ) * ∑ f, g f := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        have hRHS : ∑ pr : (Fin K → Fin m → Bool) × (Fin m → Bool), g (swapFn pr).1 =
            ∑ f, ∑ a, g (Function.update f k₀ a) := by rw [Fintype.sum_prod_type]
        have hc : (Fintype.card (Fin m → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hres : ∑ f, g f = (Fintype.card (Fin m → Bool) : ℚ)⁻¹ *
            ∑ f, ∑ a, g (Function.update f k₀ a) := by
          rw [← hRHS, hsum_eq, hLHS]; field_simp [hc]
        rw [hres, Finset.mul_sum]
      calc
        (∑ us, (unifDist (Fin K → Fin s₂ → Bool)).p us *
            ∑ vs, (unifDist (Fin K → Fin m → Bool)).p vs * coreFn us vs)
            = ∑ vs, (unifDist (Fin K → Fin m → Bool)).p vs *
                ∑ us, (unifDist (Fin K → Fin s₂ → Bool)).p us * coreFn us vs := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ vs, (unifDist (Fin K → Fin m → Bool)).p vs *
              ∑ us, (unifDist (Fin K → Fin s₂ → Bool)).p us *
                ∑ uNew, (unifDist (Fin s₂ → Bool)).p uNew *
                  coreFn (Function.update us k₀ uNew) vs := by
              refine Finset.sum_congr rfl fun vs _ => congrArg ((unifDist _).p vs * ·) ?_
              exact havg_u (fun us => coreFn us vs)
        _ = ∑ us, (unifDist (Fin K → Fin s₂ → Bool)).p us *
              ∑ uNew, (unifDist (Fin s₂ → Bool)).p uNew *
                ∑ vs, (unifDist (Fin K → Fin m → Bool)).p vs *
                  coreFn (Function.update us k₀ uNew) vs := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun us _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ us, (unifDist (Fin K → Fin s₂ → Bool)).p us *
              ∑ uNew, (unifDist (Fin s₂ → Bool)).p uNew *
                ∑ vs, (unifDist (Fin K → Fin m → Bool)).p vs *
                  ∑ vNew, (unifDist (Fin m → Bool)).p vNew *
                    coreFn (Function.update us k₀ uNew) (Function.update vs k₀ vNew) := by
              refine Finset.sum_congr rfl fun us _ => congrArg ((unifDist _).p us * ·) ?_
              refine Finset.sum_congr rfl fun uNew _ => congrArg ((unifDist _).p uNew * ·) ?_
              exact havg_v (fun vs => coreFn (Function.update us k₀ uNew) vs)
        _ = _ := by
              refine Finset.sum_congr rfl fun us _ => congrArg ((unifDist _).p us * ·) ?_
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun vs _ => ?_
              have hconst : ∀ uNew vNew, coreFn (Function.update us k₀ uNew) (Function.update vs k₀ vNew) =
                  if robpEval (mkProg us vs) (if bStep then G₂ uNew else vNew) = true then 1 else 0 := by
                intro uNew vNew; dsimp only [coreFn]
                rw [hupd_us, hupd_vs, Function.update_self, Function.update_self]
              simp_rw [hconst]
              cases bStep
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Finset.sum_comm]
                have hf1 : ∀ vNew, (∑ uNew, (unifDist (Fin s₂ → Bool)).p uNew *
                      ((unifDist (Fin K → Fin m → Bool)).p vs * ((unifDist (Fin m → Bool)).p vNew *
                        if robpEval (mkProg us vs) vNew = true then 1 else 0))) =
                    (unifDist (Fin K → Fin m → Bool)).p vs * ((unifDist (Fin m → Bool)).p vNew *
                      if robpEval (mkProg us vs) vNew = true then 1 else 0) := fun vNew => by
                  rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul]
                simp_rw [hf1, ← Finset.mul_sum]
                congr 1; unfold probEvent
                refine Finset.sum_congr rfl fun vNew _ => by split_ifs <;> ring
              · simp only [↓reduceIte]
                rw [probEvent_mapDist]
                have hf1 : ∀ uNew, (∑ vNew, (unifDist (Fin s₂ → Bool)).p uNew *
                      ((unifDist (Fin K → Fin m → Bool)).p vs * ((unifDist (Fin m → Bool)).p vNew *
                        if robpEval (mkProg us vs) (G₂ uNew) = true then 1 else 0))) =
                    (unifDist (Fin K → Fin m → Bool)).p vs * ((unifDist (Fin s₂ → Bool)).p uNew *
                      if robpEval (mkProg us vs) (G₂ uNew) = true then 1 else 0) := fun uNew => by
                  have hr : ∀ vNew, (unifDist (Fin s₂ → Bool)).p uNew *
                        ((unifDist (Fin K → Fin m → Bool)).p vs * ((unifDist (Fin m → Bool)).p vNew *
                          if robpEval (mkProg us vs) (G₂ uNew) = true then 1 else 0)) =
                      (unifDist (Fin m → Bool)).p vNew *
                        ((unifDist (Fin K → Fin m → Bool)).p vs * ((unifDist (Fin s₂ → Bool)).p uNew *
                          if robpEval (mkProg us vs) (G₂ uNew) = true then 1 else 0)) := fun vNew => by ring
                  simp_rw [hr, ← Finset.sum_mul, (unifDist _).sum_one, one_mul]
                simp_rw [hf1, ← Finset.mul_sum]
                congr 1; unfold probEvent
                refine Finset.sum_congr rfl fun uNew _ => by split_ifs <;> ring
    rw [show hybProb (k + 1) = hybProb (if true then k + 1 else k) by rfl]
    rw [show hybProb k = hybProb (if false then k + 1 else k) by rfl]
    rw [hsplit true, hsplit false, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ us, |(unifDist (Fin K → Fin s₂ → Bool)).p us * _ -
          (unifDist (Fin K → Fin s₂ → Bool)).p us * _|
          ≤ ∑ us, (unifDist (Fin K → Fin s₂ → Bool)).p us * ε₂ := by
            refine Finset.sum_le_sum fun us _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg ((unifDist _).nonneg us)]
            refine mul_le_mul_of_nonneg_left ?_ ((unifDist _).nonneg us)
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            calc
              ∑ vs, |(unifDist (Fin K → Fin m → Bool)).p vs * _ -
                  (unifDist (Fin K → Fin m → Bool)).p vs * _|
                  ≤ ∑ vs, (unifDist (Fin K → Fin m → Bool)).p vs * ε₂ := by
                    refine Finset.sum_le_sum fun vs _ => ?_
                    rw [← mul_sub, abs_mul, abs_of_nonneg ((unifDist _).nonneg vs)]
                    exact mul_le_mul_of_nonneg_left (hε₂ (mkProg us vs)) ((unifDist _).nonneg vs)
              _ = ε₂ := by rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul]
      _ = ε₂ := by rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul]
  have htri : ∀ k : Nat, k ≤ K → |hybProb k - hybProb 0| ≤ (k : ℚ) * ε₂ := by
    intro k hk
    induction k with
    | zero => simp [abs_zero]
    | succ k' ih =>
        calc
          |hybProb (k' + 1) - hybProb 0|
              ≤ |hybProb (k' + 1) - hybProb k'| + |hybProb k' - hybProb 0| := abs_sub_le _ _ _
          _ ≤ ε₂ + (k' : ℚ) * ε₂ := add_le_add (hstep k' hk) (ih (Nat.le_of_lt hk))
          _ = ((k' + 1 : Nat) : ℚ) * ε₂ := by push_cast; ring
  rw [← hhyb_K, ← hhyb_0]
  exact htri K le_rfl

/-- Encode `(w : Fin W, buf : Fin B)` into `Fin (W * B)` for composition ROBPs. -/
private def prodFinEnc {W B : Nat} (w : Fin W) (b : Fin B) : Fin (W * B) :=
  ⟨w.1 * B + b.1, by
    have hlt : w.1 * B + b.1 < (w.1 + 1) * B := by
      rw [Nat.add_one_mul]; exact Nat.add_lt_add_left b.isLt _
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right B w.isLt)⟩

/-- Decode `s : Fin (W * B)` into `(Fin W, Fin B)` when `0 < B`. -/
private def prodFinDec {W B : Nat} (hB : 0 < B) (s : Fin (W * B)) : Fin W × Fin B :=
  (⟨s.1 / B, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.isLt (Nat.mul_comm W B))⟩,
   ⟨s.1 % B, Nat.mod_lt s.1 hB⟩)

private theorem prodFinDec_enc {W B : Nat} (hB : 0 < B) (w : Fin W) (b : Fin B) :
    prodFinDec hB (prodFinEnc w b) = (w, b) := by
  ext
  · dsimp only [prodFinDec, prodFinEnc]
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b.isLt, add_zero]
  · dsimp only [prodFinDec, prodFinEnc]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.isLt]

/-- Simulation ROBP of width `W * 2 ^ s₂` and length `K * s₂` evaluating `M` composed blockwise with `G₂`. -/
def composeROBP {W K s₂ m : Nat} (_hs₂ : 0 < s₂) (M : ROBP W (K * m))
    (G₂ : (Fin s₂ → Bool) → (Fin m → Bool)) : ROBP (W * 2 ^ s₂) (K * s₂) where
  start := prodFinEnc M.start ⟨0, by positivity⟩
  step layer st bit :=
    let pr := prodFinDec (B := 2 ^ s₂) (by positivity) st
    let w := pr.1
    let buf := pr.2
    let j := layer.1 / s₂
    let t := layer.1 % s₂
    let buf' := buf.1 + (if bit then 2 ^ t else 0)
    if _ht : t + 1 < s₂ then
      prodFinEnc w ⟨buf' % 2 ^ s₂, Nat.mod_lt _ (by positivity)⟩
    else
      let chunk := finValToBits ⟨buf' % 2 ^ s₂, Nat.mod_lt _ (by positivity)⟩
      let w' := if hj : j * m + m ≤ K * m then robpRunFrom M w (j * m) m hj (G₂ chunk) else w
      prodFinEnc w' ⟨0, by positivity⟩
  acc st := M.acc (prodFinDec (B := 2 ^ s₂) (by positivity) st).1

private theorem robpEval_composeROBP {W K s₂ m : Nat} (hs₂ : 0 < s₂)
    (M : ROBP W (K * m)) (G₂ : (Fin s₂ → Bool) → (Fin m → Bool))
    (z : Fin (K * s₂) → Bool) :
    robpEval (composeROBP hs₂ M G₂) z =
      robpEval M (joinMulBits (fun j : Fin K => G₂ (splitMulBits z j))) := by
  let M' := composeROBP hs₂ M G₂
  have hchunk : ∀ (j : Nat) (hj : j < K) (w : Fin W) (u : Fin s₂ → Bool) (t : Nat) (ht : t ≤ s₂),
      robpRunFrom M' (prodFinEnc w ⟨0, by positivity⟩) (j * s₂) t (by
        have hle : (j + 1) * s₂ ≤ K * s₂ := Nat.mul_le_mul_right s₂ hj
        rw [Nat.succ_mul] at hle; omega) (fun i => u ⟨i.1, lt_of_lt_of_le i.isLt ht⟩) =
      if hlt : t < s₂ then
        prodFinEnc w ⟨bitsPrefixNat s₂ u t ht, lt_of_lt_of_le (bitsPrefixNat_lt u t ht)
          (Nat.pow_le_pow_right (by norm_num) ht)⟩
      else
        prodFinEnc (robpRunFrom M w (j * m) m (by
          have hle : (j + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj
          rw [Nat.succ_mul] at hle; omega) (G₂ u)) ⟨0, by positivity⟩ := by
    intro j hj w u t ht
    induction t with
    | zero =>
        simp only [robpRunFrom, hs₂, ↓reduceDIte, bitsPrefixNat]
    | succ t ih =>
        dsimp only [robpRunFrom]
        have iht := ih (Nat.le_of_lt ht)
        have hlt_t : t < s₂ := ht
        simp only [hlt_t, ↓reduceDIte] at iht
        rw [iht]
        dsimp only [M', composeROBP]
        have hdiv : (j * s₂ + t) / s₂ = j := by
          rw [Nat.mul_comm, Nat.mul_add_div hs₂, Nat.div_eq_of_lt hlt_t, add_zero]
        have hmod : (j * s₂ + t) % s₂ = t := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt_t]
        simp only [prodFinDec_enc, hdiv, hmod]
        have hpref_lt : bitsPrefixNat s₂ u t (Nat.le_of_lt ht) +
            (if u ⟨t, ht⟩ = true then 2 ^ t else 0) < 2 ^ s₂ := by
          have h1 := bitsPrefixNat_lt u t (Nat.le_of_lt ht)
          have h2 : bitsPrefixNat s₂ u t (Nat.le_of_lt ht) +
              (if u ⟨t, ht⟩ = true then 2 ^ t else 0) < 2 ^ (t + 1) := by
            rw [Nat.pow_succ]; split_ifs <;> omega
          exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) ht)
        by_cases hsucc : t + 1 < s₂
        · simp only [hsucc, ↓reduceDIte]
          congr 2; dsimp only [bitsPrefixNat]
          exact Nat.mod_eq_of_lt hpref_lt
        · have hts : t + 1 = s₂ := by omega
          simp only [hsucc, ↓reduceDIte]
          have hjm : j * m + m ≤ K * m := by
            have hle : (j + 1) * m ≤ K * m := Nat.mul_le_mul_right m hj
            rwa [Nat.succ_mul] at hle
          simp only [hjm, ↓reduceDIte]
          have hfin_u : (⟨(bitsPrefixNat s₂ u t (Nat.le_of_lt ht) +
              if u ⟨t, ht⟩ = true then 2 ^ t else 0) % 2 ^ s₂,
              Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ s₂)) = bitsToFinVal u := by
            apply Fin.ext; dsimp only
            rw [Nat.mod_eq_of_lt hpref_lt, ← bitsPrefixNat_full u]
            subst hts; rfl
          rw [hfin_u, finValToBits_bitsToFinVal]
  have hblocks : ∀ K' : Nat, (hK' : K' ≤ K) →
      robpRunBlocks M' M'.start 0 K' s₂ (by
        have hle := Nat.mul_le_mul_right s₂ hK'
        omega) (fun j => splitMulBits z ⟨j.1, lt_of_lt_of_le j.isLt hK'⟩) =
      prodFinEnc (robpRunBlocks M M.start 0 K' m (by
        have hle := Nat.mul_le_mul_right m hK'
        omega) (fun j => G₂ (splitMulBits z ⟨j.1, lt_of_lt_of_le j.isLt hK'⟩))) ⟨0, by positivity⟩ := by
    intro K' hK'
    induction K' with
    | zero => rfl
    | succ K' ih =>
        dsimp only [robpRunBlocks]
        simp only [Fin.val_castSucc, zero_add]
        rw [ih (Nat.le_of_lt hK')]
        have hstep := hchunk K' hK' (robpRunBlocks M M.start 0 K' m
          (by have hle := Nat.mul_le_mul_right m (Nat.le_of_lt hK'); omega)
          (fun j => G₂ (splitMulBits z ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_lt hK')⟩)))
          (splitMulBits z ⟨K', hK'⟩) s₂ le_rfl
        have hnot : ¬ (s₂ < s₂) := Nat.lt_irrefl s₂
        simp only [hnot, ↓reduceDIte, Fin.val_castSucc] at hstep
        exact hstep
  unfold robpEval
  have hfull : (fun j : Fin K => splitMulBits z ⟨j.1, j.isLt⟩) = splitMulBits z := rfl
  have hfull2 : (fun j : Fin K => G₂ (splitMulBits z ⟨j.1, j.isLt⟩)) =
      fun j => G₂ (splitMulBits z j) := rfl
  conv_lhs => rw [← (splitMulBitsEquiv K s₂).left_inv z]
  change M'.acc (robpRunFrom M' M'.start 0 (K * s₂) (by omega) (joinMulBits (splitMulBits z))) = _
  rw [robpRunFrom_joinMulBits, robpRunFrom_joinMulBits]
  have hb := hblocks K le_rfl
  rw [hfull, hfull2] at hb
  rw [hb]
  dsimp only [M', composeROBP]
  rw [prodFinDec_enc]

/-- **Constant-Depth ROBP PRG Composition Theorem (Nisan–Zuckerman):**
if `G₁ : Fin s₁ → Fin (K * s₂)` fools `ROBP (W * 2 ^ s₂) (K * s₂)` within `ε₁` (`0 < s₂`) and
`G₂ : Fin s₂ → Fin m` fools `ROBP W m` within `ε₂`, then the composed block generator
`z ↦ joinMulBits (fun j => G₂ (splitMulBits (G₁ z) j))` fools `ROBP W (K * m)` within `ε₁ + K * ε₂`. -/
theorem robp_compose_fooling_le {W K s₁ s₂ m : Nat} {ε₁ ε₂ : ℚ} (hs₂ : 0 < s₂)
    (G₁ : (Fin s₁ → Bool) → (Fin (K * s₂) → Bool))
    (G₂ : (Fin s₂ → Bool) → (Fin m → Bool))
    (hG₁ : robpFools (W * 2 ^ s₂) (K * s₂) G₁ ε₁)
    (hG₂ : robpFools W m G₂ ε₂) :
    robpFools W (K * m)
      (fun x : Fin s₁ → Bool => joinMulBits (fun j : Fin K => G₂ (splitMulBits (G₁ x) j)))
      (ε₁ + (K : ℚ) * ε₂) := by
  intro M
  let compOut : (Fin (K * s₂) → Bool) → (Fin (K * m) → Bool) :=
    fun z => joinMulBits (fun j : Fin K => G₂ (splitMulBits z j))
  have houter : |robpProb M (mapDist (fun x => compOut (G₁ x)) (unifDist (Fin s₁ → Bool))) -
      robpProb M (mapDist compOut (unifDist (Fin (K * s₂) → Bool)))| ≤ ε₁ := by
    have hp1 : robpProb M (mapDist (fun x => compOut (G₁ x)) (unifDist (Fin s₁ → Bool))) =
        robpProb (composeROBP hs₂ M G₂) (mapDist G₁ (unifDist (Fin s₁ → Bool))) := by
      rw [robpProb, robpProb, probEvent_mapDist, probEvent_mapDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [compOut]
      simp only [robpEval_composeROBP hs₂ M G₂]
    have hp2 : robpProb M (mapDist compOut (unifDist (Fin (K * s₂) → Bool))) =
        robpProb (composeROBP hs₂ M G₂) (unifDist (Fin (K * s₂) → Bool)) := by
      rw [robpProb, robpProb, probEvent_mapDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [compOut]
      simp only [robpEval_composeROBP hs₂ M G₂]
    rw [hp1, hp2]
    exact hG₁ (composeROBP hs₂ M G₂)
  have hinner := robp_indep_blocks_fooling G₂ hG₂ M
  have htri : |robpProb M (mapDist (fun x => compOut (G₁ x)) (unifDist (Fin s₁ → Bool))) -
        robpProb M (unifDist (Fin (K * m) → Bool))| ≤
      |robpProb M (mapDist (fun x => compOut (G₁ x)) (unifDist (Fin s₁ → Bool))) -
        robpProb M (mapDist compOut (unifDist (Fin (K * s₂) → Bool)))| +
      |robpProb M (mapDist compOut (unifDist (Fin (K * s₂) → Bool))) -
        robpProb M (unifDist (Fin (K * m) → Bool))| := abs_sub_le _ _ _
  exact le_trans htri (add_le_add houter hinner)

end ROBPComposition

/-! ## Section 3: Nisan (`1992`) `O(S log R)` PRG and Nisan–Zuckerman (`1996`) `O(S) → S^c` PRG -/

section Nisan1992AndNZ1996

private theorem robpRunBlocks_cast {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat)
    {K₁ K₂ : Nat} (hK : K₁ = K₂) (m : Nat) (hk : k + K₁ * m ≤ L) (blocks : Fin K₁ → Fin m → Bool) :
    robpRunBlocks M s k K₁ m hk blocks =
      robpRunBlocks M s k K₂ m (hK ▸ hk) (fun j => blocks ⟨j.1, hK ▸ j.isLt⟩) := by
  subst hK; rfl

private theorem robpRunFrom_len_congr {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat)
    {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : k + m₁ ≤ L) (b₁ : Fin m₁ → Bool) :
    robpRunFrom M s k m₁ h1 b₁ =
      robpRunFrom M s k m₂ (hm ▸ h1) (fun i => b₁ ⟨i.1, hm ▸ i.isLt⟩) := by
  subst hm; rfl

/-- Truncate a length-`L` bit vector to its first `L' ≤ L` coordinates. -/
def takePrefixBits {L' L : Nat} (h : L' ≤ L) (x : Fin L → Bool) : Fin L' → Bool :=
  fun i => x ⟨i.1, lt_of_lt_of_le i.isLt h⟩

/-- Prefix truncation of `unifDist (Fin L → Bool)` to length `L' ≤ L` is `unifDist (Fin L' → Bool)`. -/
theorem mapDist_takePrefixBits_unif {L' L : Nat} (h : L' ≤ L) :
    mapDist (takePrefixBits h) (unifDist (Fin L → Bool)) = unifDist (Fin L' → Bool) := by
  classical
  ext y
  dsimp only [mapDist, unifDist]
  have hfib : (Finset.univ.filter (fun x : Fin L → Bool => takePrefixBits h x = y)).card =
      2 ^ (L - L') := by
    let toTail : (Fin L → Bool) → (Fin (L - L') → Bool) := fun x j => x ⟨L' + j.1, by omega⟩
    let ofTail : (Fin (L - L') → Bool) → (Fin L → Bool) := fun z i =>
      if hi : i.1 < L' then y ⟨i.1, hi⟩ else z ⟨i.1 - L', by omega⟩
    have hc : (Finset.univ.filter (fun x : Fin L → Bool => takePrefixBits h x = y)).card =
        (Finset.univ : Finset (Fin (L - L') → Bool)).card := by
      refine Finset.card_bij (fun x _ => toTail x) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : takePrefixBits h x₁ = y := (Finset.mem_filter.mp hx₁).2
        have h2 : takePrefixBits h x₂ = y := (Finset.mem_filter.mp hx₂).2
        funext i
        by_cases hi : i.1 < L'
        · exact (congrFun h1 ⟨i.1, hi⟩).trans (congrFun h2 ⟨i.1, hi⟩).symm
        · have hidx : (⟨L' + (i.1 - L'), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
          simpa [toTail, hidx] using congrFun heq ⟨i.1 - L', by omega⟩
      · intro z _
        refine ⟨ofTail z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext i
          simp [takePrefixBits, ofTail, i.isLt]
        · funext j
          have hnot : ¬ (L' + j.1 < L') := by omega
          simp [toTail, ofTail, hnot]
    simpa [Fintype.card_pi, Fintype.card_bool] using hc
  have hsum : (∑ x : Fin L → Bool, if takePrefixBits h x = y then
        (Fintype.card (Fin L → Bool) : ℚ)⁻¹ else 0) =
      ((Finset.univ.filter (fun x : Fin L → Bool => takePrefixBits h x = y)).card : ℚ) *
        (Fintype.card (Fin L → Bool) : ℚ)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hfib]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (2 : ℚ) ^ L = (2 : ℚ) ^ L' * (2 : ℚ) ^ (L - L') := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have h2L : (2 : ℚ) ^ L ≠ 0 := by positivity
  have h2L' : (2 : ℚ) ^ L' ≠ 0 := by positivity
  push_cast
  rw [hpow]
  field_simp [h2L']

/-- Truncating the output of a length-`L` ROBP PRG to length `L' ≤ L` preserves `robpFools`. -/
theorem robpFools_takePrefix {Seed : Type} [Fintype Seed] [Nonempty Seed]
    {W L' L : Nat} (hL' : L' ≤ L) {G : Seed → (Fin L → Bool)} {ε : ℚ}
    (hG : robpFools W L G ε) :
    robpFools W L' (fun x => takePrefixBits hL' (G x)) ε := by
  intro M'
  let M : ROBP W L :=
    { start := M'.start
      step := fun i w b => if hi : i.1 < L' then M'.step ⟨i.1, hi⟩ w b else w
      acc := M'.acc }
  have hrun_le : ∀ (t : Nat) (ht : t ≤ L') (x : Fin L → Bool),
      robpRunFrom M M.start 0 t (by omega)
          (fun i : Fin t => x ⟨i.1, lt_of_lt_of_le i.isLt (le_trans ht hL')⟩) =
        robpRunFrom M' M'.start 0 t (by omega)
          (fun i : Fin t => x ⟨i.1, lt_of_lt_of_le i.isLt (le_trans ht hL')⟩) := by
    intro t ht x
    induction t with
    | zero => rfl
    | succ t ih =>
        dsimp only [robpRunFrom, M]
        have htL : t < L' := ht
        simp only [zero_add, htL, ↓reduceDIte]
        rw [ih (Nat.le_of_lt ht)]
  have hrun_ge : ∀ (d : Nat) (hd : L' + d ≤ L) (x : Fin L → Bool),
      robpRunFrom M M.start 0 (L' + d) (by omega)
          (fun i : Fin (L' + d) => x ⟨i.1, lt_of_lt_of_le i.isLt hd⟩) =
        robpRunFrom M' M'.start 0 L' (by simp) (takePrefixBits hL' x) := by
    intro d hd x
    induction d with
    | zero =>
        rw [robpRunFrom_len_congr M M.start 0 (Nat.add_zero L')]
        exact hrun_le L' le_rfl x
    | succ d ih =>
        dsimp only [robpRunFrom]
        have hstep : M.step ⟨0 + (L' + d), by omega⟩
            (robpRunFrom M M.start 0 (L' + d) (by omega)
              (fun i : Fin (L' + d) => x ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩))
            (x ⟨L' + d, by omega⟩) =
            robpRunFrom M M.start 0 (L' + d) (by omega)
              (fun i : Fin (L' + d) => x ⟨i.1, lt_of_lt_of_le i.isLt (by omega)⟩) := by
          dsimp only [M]
          have hnot : ¬ (0 + (L' + d) < L') := by omega
          simp [hnot]
        exact hstep.trans (ih (by omega))
  have heval : ∀ x : Fin L → Bool, robpEval M x = robpEval M' (takePrefixBits hL' x) := fun x => by
    unfold robpEval
    have hsplit : L' + (L - L') = L := Nat.add_sub_of_le hL'
    rw [robpRunFrom_len_congr M M.start 0 hsplit.symm]
    exact congrArg M'.acc (hrun_ge (L - L') (by omega) x)
  have hp1 : robpProb M' (mapDist (fun x => takePrefixBits hL' (G x)) (unifDist Seed)) =
      robpProb M (mapDist G (unifDist Seed)) := by
    rw [robpProb, robpProb, probEvent_mapDist, probEvent_mapDist]
    unfold probEvent
    refine Finset.sum_congr rfl fun x _ => by simp only [heval]
  have hp2 : robpProb M' (unifDist (Fin L' → Bool)) = robpProb M (unifDist (Fin L → Bool)) := by
    rw [robpProb, robpProb, ← mapDist_takePrefixBits_unif hL', probEvent_mapDist]
    unfold probEvent
    refine Finset.sum_congr rfl fun x _ => by simp only [heval]
  rw [hp1, hp2]
  exact hG M

private def findMaxBoolAux {n : Nat} (f : Fin n → Bool) : (m : Nat) → m ≤ n → Option (Fin n)
  | 0, _ => none
  | m + 1, hm => if f ⟨m, hm⟩ then some ⟨m, hm⟩ else findMaxBoolAux f m (Nat.le_of_lt hm)

private theorem findMaxBoolAux_spec {n : Nat} (f : Fin n → Bool) :
    ∀ (m : Nat) (hm : m ≤ n), (∃ j : Fin n, j.1 < m ∧ f j = true) →
      ∃ j₀ : Fin n, findMaxBoolAux f m hm = some j₀ ∧
        f j₀ = true ∧ ∀ j : Fin n, j₀ < j → j.1 < m → f j = false
  | 0, _, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, ⟨j, hj, hfj⟩ => by
      dsimp only [findMaxBoolAux]
      by_cases hm_true : f ⟨m, hm⟩ = true
      · refine ⟨⟨m, hm⟩, by simp [hm_true], hm_true, fun k hgt hlt => ?_⟩
        exfalso
        have hk1 : m < k.1 := hgt
        omega
      · have hmf : f ⟨m, hm⟩ = false := Bool.eq_false_iff.mpr hm_true
        have hjlt : j.1 < m := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
          · exact hlt
          · have : j = ⟨m, hm⟩ := Fin.ext heq
            rw [this, hmf] at hfj
            cases hfj
        obtain ⟨j₀, hres, hj₀, hgt⟩ := findMaxBoolAux_spec f m (Nat.le_of_lt hm) ⟨j, hjlt, hfj⟩
        refine ⟨j₀, by simp [hmf, hres], hj₀, fun k hkgt hklt => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hklt) with hlt | heq
        · exact hgt k hkgt hlt
        · have hk_eq : k = ⟨m, hm⟩ := Fin.ext heq
          rw [hk_eq, hmf]

/-- Marginal uniformity of `toeplitzHash` at every fixed input `x : Fin n → Bool`. -/
theorem toeplitzHash_uniform_marginal (m n : Nat) (x : Fin n → Bool) :
    mapDist (fun sb : ToeplitzSeed m n => toeplitzHash sb x) (unifDist (ToeplitzSeed m n)) =
      unifDist (Fin m → Bool) := by
  let ψ : ToeplitzSeed m n → ToeplitzSeed m n := fun sb => (sb.1, toeplitzHash sb x)
  have hinv : Function.Involutive ψ := fun ⟨T, b⟩ => by
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only [ψ, toeplitzHash]
    cases toeplitzMatMul T x i <;> cases b i <;> rfl
  have hbij : Function.Bijective ψ := Function.Involutive.bijective hinv
  have hpsi : mapDist ψ (unifDist (ToeplitzSeed m n)) = unifDist (ToeplitzSeed m n) :=
    mapDist_unif_of_bijective ψ hbij
  have hmar : mapDist (fun sb : ToeplitzSeed m n => toeplitzHash sb x)
      (unifDist (ToeplitzSeed m n)) =
      marginalSnd (mapDist ψ (unifDist (ToeplitzSeed m n))) := by
    rw [marginalSnd, mapDist_comp]
  rw [hmar, hpsi, ← prodDist_unif, marginalSnd_prodDist]

/-- Exact pairwise independence of `toeplitzHash` over `unifDist (ToeplitzSeed m n)` for `x₁ ≠ x₂`. -/
theorem toeplitzHash_pairwise_unif (m n : Nat) {x₁ x₂ : Fin n → Bool} (hne : x₁ ≠ x₂) :
    mapDist (fun sb : ToeplitzSeed m n => (toeplitzHash sb x₁, toeplitzHash sb x₂))
        (unifDist (ToeplitzSeed m n)) =
      unifDist ((Fin m → Bool) × (Fin m → Bool)) := by
  let d : Fin n → Bool := fun j => xor (x₁ j) (x₂ j)
  have hex : ∃ j : Fin n, j.1 < n ∧ d j = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    have hd : d j = false := Bool.eq_false_iff.mpr (hall j j.isLt)
    dsimp only [d] at hd
    cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp_all
  obtain ⟨j₀, _, hj₀_true, hj₀_max_aux⟩ := findMaxBoolAux_spec d n le_rfl hex
  have hj₀_max : ∀ j : Fin n, j₀ < j → d j = false := fun j hj => hj₀_max_aux j hj j.isLt
  let outWin : Fin n → (Fin (m + n) → Bool) → Fin n → Bool := fun j T k =>
    if _ : k.1 < j.1 then T ⟨k.1, by omega⟩ else T ⟨k.1 + m, by omega⟩
  let Φ : ToeplitzSeed m n → (Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool) :=
    fun sb => (outWin j₀ sb.1, toeplitzHash sb x₁, toeplitzHash sb x₂)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨T₁, b₁⟩ ⟨T₂, b₂⟩ hEq
    have hOut : outWin j₀ T₁ = outWin j₀ T₂ := congrArg Prod.fst hEq
    have hY₁ : toeplitzHash (T₁, b₁) x₁ = toeplitzHash (T₂, b₂) x₁ := congrArg (fun p => p.2.1) hEq
    have hY₂ : toeplitzHash (T₁, b₁) x₂ = toeplitzHash (T₂, b₂) x₂ := congrArg (fun p => p.2.2) hEq
    have hT_low : ∀ t : Nat, t < j₀.1 → ∀ ht : t < m + n, T₁ ⟨t, ht⟩ = T₂ ⟨t, ht⟩ := by
      intro t ht _
      have hk := congrFun hOut ⟨t, by omega⟩
      dsimp only [outWin] at hk
      simp only [ht, ↓reduceDIte] at hk
      exact hk
    have hT_high : ∀ t : Nat, j₀.1 + m ≤ t → ∀ ht : t < m + n, T₁ ⟨t, ht⟩ = T₂ ⟨t, ht⟩ := by
      intro t ht htlt
      have hk := congrFun hOut ⟨t - m, by omega⟩
      have hnot : ¬ (t - m < j₀.1) := by omega
      simp only [outWin, hnot, ↓reduceDIte] at hk
      have hidx : (⟨t, htlt⟩ : Fin (m + n)) = ⟨(⟨t - m, by omega⟩ : Fin n).1 + m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hk
    have hdiff_mat : toeplitzMatMul T₁ d = toeplitzMatMul T₂ d := by
      funext i
      have h1 := congrFun hY₁ i
      have h2 := congrFun hY₂ i
      have hxor : xor (toeplitzHash (T₁, b₁) x₁ i) (toeplitzHash (T₁, b₁) x₂ i) =
          xor (toeplitzHash (T₂, b₂) x₁ i) (toeplitzHash (T₂, b₂) x₂ i) := by rw [h1, h2]
      simp only [toeplitzHash] at hxor
      have hcancel : ∀ a b c : Bool, xor (xor a c) (xor b c) = xor a b := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      rw [hcancel, hcancel] at hxor
      have hlin : ∀ T, xor (toeplitzMatMul T x₁ i) (toeplitzMatMul T x₂ i) =
          toeplitzMatMul T d i := fun T => by
        dsimp only [toeplitzMatMul]
        rw [← xorAll_xor]
        refine xorAll_congr fun j => ?_
        dsimp only [d]
        cases T ⟨i.1 + j.1, by omega⟩ <;> cases x₁ j <;> cases x₂ j <;> rfl
      rwa [hlin T₁, hlin T₂] at hxor
    have hT_win : ∀ i : Nat, i < m → ∀ hi : j₀.1 + i < m + n,
        T₁ ⟨j₀.1 + i, hi⟩ = T₂ ⟨j₀.1 + i, hi⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
          intro him hi
          have hrow := congrFun hdiff_mat ⟨i, him⟩
          dsimp only [toeplitzMatMul] at hrow
          have hL := xorAll_split_at j₀ (fun j : Fin n => T₁ ⟨i + j.1, by omega⟩ && d j)
          have hR := xorAll_split_at j₀ (fun j : Fin n => T₂ ⟨i + j.1, by omega⟩ && d j)
          rw [hL, hR] at hrow
          have hrest :
              xorAll (fun j : Fin n => if j = j₀ then false else T₁ ⟨i + j.1, by omega⟩ && d j) =
              xorAll (fun j : Fin n => if j = j₀ then false else T₂ ⟨i + j.1, by omega⟩ && d j) := by
            refine xorAll_congr fun j => ?_
            by_cases hj : j = j₀
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              rcases lt_trichotomy j j₀ with hlt | rfl | hgt
              · by_cases hlow : i + j.1 < j₀.1
                · rw [hT_low (i + j.1) hlow (by omega)]
                · have hi' : i + j.1 - j₀.1 < i := by omega
                  have heq_idx : (⟨i + j.1, by omega⟩ : Fin (m + n)) =
                      ⟨j₀.1 + (i + j.1 - j₀.1), by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [heq_idx, ih (i + j.1 - j₀.1) hi' (by omega) (by omega)]
              · exact absurd rfl hj
              · rw [hj₀_max j hgt, Bool.and_false, Bool.and_false]
          rw [hrest, hj₀_true, Bool.and_true, Bool.and_true] at hrow
          have hbit : T₁ ⟨i + j₀.1, by omega⟩ = T₂ ⟨i + j₀.1, by omega⟩ := by
            cases h1 : T₁ ⟨i + j₀.1, by omega⟩ <;> cases h2 : T₂ ⟨i + j₀.1, by omega⟩ <;>
              cases h3 : xorAll (fun j : Fin n => if j = j₀ then false else T₂ ⟨i + j.1, by omega⟩ && d j) <;>
              simp_all
          have heq1 : (⟨j₀.1 + i, hi⟩ : Fin (m + n)) = ⟨i + j₀.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1]; exact hbit
    have hT : T₁ = T₂ := by
      funext t
      rcases lt_or_ge t.1 j₀.1 with h1 | h1
      · exact hT_low t.1 h1 t.isLt
      · rcases lt_or_ge t.1 (j₀.1 + m) with h2 | h2
        · have heq_idx : t = ⟨j₀.1 + (t.1 - j₀.1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx]; exact hT_win (t.1 - j₀.1) (by omega) (by omega)
        · exact hT_high t.1 h2 t.isLt
    subst hT
    have hb : b₁ = b₂ := by
      funext i
      have h1 := congrFun hY₁ i
      dsimp only [toeplitzHash] at h1
      cases hmv : toeplitzMatMul T₁ x₁ i <;> rw [hmv] at h1
      · simpa using h1
      · cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp_all
    subst hb; rfl
  have hcard : Fintype.card (ToeplitzSeed m n) =
      Fintype.card ((Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool)) := by
    simp [ToeplitzSeed, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
    ring
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩
  have hdist : mapDist Φ (unifDist (ToeplitzSeed m n)) =
      unifDist ((Fin n → Bool) × (Fin m → Bool) × (Fin m → Bool)) :=
    mapDist_unif_of_bijective Φ hΦ_bij
  have hmar : mapDist (fun sb : ToeplitzSeed m n => (toeplitzHash sb x₁, toeplitzHash sb x₂))
      (unifDist (ToeplitzSeed m n)) =
      marginalSnd (mapDist Φ (unifDist (ToeplitzSeed m n))) := by
    rw [marginalSnd, mapDist_comp]
  rw [hmar, hdist, ← prodDist_unif, marginalSnd_prodDist]

/-- Transition matrix composition `(matComp P Q u).p w = ∑ v, (P u).p v * (Q v).p w`. -/
private def matComp {W : Nat} (P Q : Fin W → NisanZuckermanExtractorCore.Dist (Fin W))
    (u : Fin W) : NisanZuckermanExtractorCore.Dist (Fin W) :=
  mixDist (P u) Q

private theorem l1Dist_matComp_le {W : Nat}
    (P₁ Q₁ P₂ Q₂ : Fin W → NisanZuckermanExtractorCore.Dist (Fin W))
    {ε₁ ε₂ : ℚ} (h1 : ∀ u, l1Dist (P₁ u) (Q₁ u) ≤ ε₁) (h2 : ∀ v, l1Dist (P₂ v) (Q₂ v) ≤ ε₂) :
    ∀ u, l1Dist (matComp P₁ P₂ u) (matComp Q₁ Q₂ u) ≤ ε₁ + ε₂ := by
  intro u
  have h1' : 2 * tvDist (P₁ u) (Q₁ u) ≤ ε₁ := by simpa [tvDist] using h1 u
  have h2' : ∀ v, 2 * tvDist (P₂ v) (Q₂ v) ≤ ε₂ := fun v => by simpa [tvDist] using h2 v
  have htv : tvDist (mixDist (P₁ u) P₂) (mixDist (Q₁ u) Q₂) ≤ (ε₁ + ε₂) / 2 := by
    calc
      tvDist (mixDist (P₁ u) P₂) (mixDist (Q₁ u) Q₂)
          ≤ tvDist (mixDist (P₁ u) P₂) (mixDist (P₁ u) Q₂) +
            tvDist (mixDist (P₁ u) Q₂) (mixDist (Q₁ u) Q₂) := tvDist_triangle _ _ _
      _ ≤ (∑ v : Fin W, (P₁ u).p v * tvDist (P₂ v) (Q₂ v)) + tvDist (P₁ u) (Q₁ u) := by
            refine add_le_add (tvDist_mixDist_le (P₁ u) P₂ Q₂) ?_
            rw [mixDist_eq_marginalSnd_bindDist, mixDist_eq_marginalSnd_bindDist]
            exact le_trans (tvDist_mapDist_le Prod.snd _ _)
              (le_of_eq (tvDist_bindDist_left (P₁ u) (Q₁ u) Q₂))
      _ ≤ (∑ v : Fin W, (P₁ u).p v * (ε₂ / 2)) + (ε₁ / 2) := by
            refine add_le_add (Finset.sum_le_sum fun v _ => ?_) (by linarith)
            exact mul_le_mul_of_nonneg_left (by linarith [h2' v]) ((P₁ u).nonneg v)
      _ = (ε₁ + ε₂) / 2 := by rw [← Finset.sum_mul, (P₁ u).sum_one, one_mul]; ring
  have hl1 : l1Dist (matComp P₁ P₂ u) (matComp Q₁ Q₂ u) =
      2 * tvDist (mixDist (P₁ u) P₂) (mixDist (Q₁ u) Q₂) := by
    unfold matComp tvDist; ring
  rw [hl1]; linarith

/-- Pairwise-independent Chebyshev matrix-concentration step for Nisan's 1992 generator:
for fixed transition functions `f₁, f₂ : (Fin k → Bool) → Fin W → Fin W` and threshold `α > 0`,
sampling `h ~ unifDist (ToeplitzSeed k k)` makes `(u ↦ f₂ (h(x)) (f₁ x u))` deviate in row-`l1`
from `matComp P₁ P₂` by `> W^2 * α` with probability at most `W^3 / (α^2 * 2^k)`. -/
private theorem nisanPRG_step_matrix {W k : Nat} [Nonempty (Fin W)]
    (f₁ f₂ : (Fin k → Bool) → Fin W → Fin W) {α : ℚ} (hα : 0 < α) :
    let P₁ : Fin W → NisanZuckermanExtractorCore.Dist (Fin W) :=
      fun u => mapDist (fun x => f₁ x u) (unifDist (Fin k → Bool))
    let P₂ : Fin W → NisanZuckermanExtractorCore.Dist (Fin W) :=
      fun v => mapDist (fun y => f₂ y v) (unifDist (Fin k → Bool))
    let P₁₂ : ToeplitzSeed k k → Fin W → NisanZuckermanExtractorCore.Dist (Fin W) := fun h u =>
      mapDist (fun x => f₂ (toeplitzHash h x) (f₁ x u)) (unifDist (Fin k → Bool))
    probEvent (unifDist (ToeplitzSeed k k))
      (fun h => !decide (∀ u : Fin W, l1Dist (P₁₂ h u) (matComp P₁ P₂ u) ≤ (W : ℚ) ^ 2 * α)) ≤
      (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) := by
  intro P₁ P₂ P₁₂
  let U := unifDist (ToeplitzSeed k k)
  let I₁ : (Fin k → Bool) → Fin W → Fin W → ℚ := fun x u v => if f₁ x u = v then 1 else 0
  let I₂ : (Fin k → Bool) → Fin W → Fin W → ℚ := fun y v w => if f₂ y v = w then 1 else 0
  let X : Fin W → Fin W → Fin W → ToeplitzSeed k k → ℚ := fun u v w h =>
    ((2 : ℚ) ^ k)⁻¹ * ∑ x : Fin k → Bool, I₁ x u v * I₂ (toeplitzHash h x) v w
  let μ : Fin W → Fin W → Fin W → ℚ := fun u v w => (P₁ u).p v * (P₂ v).p w
  have hP1_val : ∀ u v, (P₁ u).p v = ((2 : ℚ) ^ k)⁻¹ * ∑ x : Fin k → Bool, I₁ x u v := fun u v => by
    dsimp only [P₁, mapDist, unifDist, I₁]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    split_ifs <;> ring
  have hP2_val : ∀ v w, (P₂ v).p w = ((2 : ℚ) ^ k)⁻¹ * ∑ y : Fin k → Bool, I₂ y v w := fun v w => by
    dsimp only [P₂, mapDist, unifDist, I₂]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    split_ifs <;> ring
  have hE_I2 : ∀ x v w, expect U (fun h => I₂ (toeplitzHash h x) v w) = (P₂ v).p w := fun x v w => by
    have heq : expect U (fun h => I₂ (toeplitzHash h x) v w) =
        probEvent (mapDist (fun sb => toeplitzHash sb x) U) (fun y => decide (f₂ y v = w)) := by
      rw [probEvent_mapDist]
      unfold expect probEvent
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [I₂]
      by_cases hf : f₂ (toeplitzHash h x) v = w <;> simp [hf]
    rw [heq, toeplitzHash_uniform_marginal k k x]
    dsimp only [P₂, probEvent, mapDist]
    refine Finset.sum_congr rfl fun y _ => by
      by_cases hf : f₂ y v = w <;> simp [hf]
  have hE_I2_pair : ∀ {x₁ x₂ : Fin k → Bool}, x₁ ≠ x₂ → ∀ v w,
      expect U (fun h => I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₂) v w) =
        (P₂ v).p w * (P₂ v).p w := fun {x₁ x₂} hne v w => by
    have heq : expect U (fun h => I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₂) v w) =
        probEvent (mapDist (fun sb => (toeplitzHash sb x₁, toeplitzHash sb x₂)) U)
          (fun pr => decide (f₂ pr.1 v = w ∧ f₂ pr.2 v = w)) := by
      rw [probEvent_mapDist]
      unfold expect probEvent
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [I₂]
      by_cases h1 : f₂ (toeplitzHash h x₁) v = w <;> by_cases h2 : f₂ (toeplitzHash h x₂) v = w <;>
        simp [h1, h2]
    rw [heq, toeplitzHash_pairwise_unif k k hne]
    unfold probEvent
    rw [Fintype.sum_prod_type]
    have hprod : (∑ y₁ : Fin k → Bool, ∑ y₂ : Fin k → Bool,
        if decide (f₂ y₁ v = w ∧ f₂ y₂ v = w) = true then
          (unifDist ((Fin k → Bool) × (Fin k → Bool))).p (y₁, y₂) else 0) =
        (probEvent (unifDist (Fin k → Bool)) (fun y => decide (f₂ y v = w))) *
          (probEvent (unifDist (Fin k → Bool)) (fun y => decide (f₂ y v = w))) := by
      rw [← prodDist_unif]
      unfold probEvent prodDist
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => by
        by_cases h1 : f₂ y₁ v = w <;> by_cases h2 : f₂ y₂ v = w <;> simp [h1, h2]
    rw [hprod]
    congr 1 <;> [skip; skip] <;> {
      dsimp only [P₂, probEvent, mapDist]
      refine Finset.sum_congr rfl fun y _ => by by_cases hf : f₂ y v = w <;> simp [hf]
    }
  have htriple_prob : ∀ u v w,
      probEvent U (fun h => decide (α ≤ |X u v w h - μ u v w|)) ≤
        1 / (α ^ 2 * (2 : ℚ) ^ k) := by
    intro u v w
    have hEX : expect U (X u v w) = μ u v w := by
      unfold expect
      dsimp only [X]
      have hlin : (∑ h : ToeplitzSeed k k, U.p h * (((2 : ℚ) ^ k)⁻¹ *
            ∑ x : Fin k → Bool, I₁ x u v * I₂ (toeplitzHash h x) v w)) =
          ((2 : ℚ) ^ k)⁻¹ * ∑ x : Fin k → Bool, I₁ x u v *
            expect U (fun h => I₂ (toeplitzHash h x) v w) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold expect
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [hlin]
      simp_rw [hE_I2, ← Finset.sum_mul]
      dsimp only [μ]
      rw [hP1_val u v]
      ring
    have hEX2 : expect U (fun h => (X u v w h) ^ 2) ≤ (μ u v w) ^ 2 + ((2 : ℚ) ^ k)⁻¹ := by
      have hexp : expect U (fun h => (X u v w h) ^ 2) =
          (((2 : ℚ) ^ k)⁻¹) ^ 2 * ∑ x₁ : Fin k → Bool, ∑ x₂ : Fin k → Bool,
            (I₁ x₁ u v * I₁ x₂ u v) *
              expect U (fun h => I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₂) v w) := by
        unfold expect
        dsimp only [X]
        have hsq : ∀ h, U.p h * (((2 : ℚ) ^ k)⁻¹ * ∑ x, I₁ x u v * I₂ (toeplitzHash h x) v w) ^ 2 =
            (((2 : ℚ) ^ k)⁻¹) ^ 2 * ∑ x₁, ∑ x₂,
              (I₁ x₁ u v * I₁ x₂ u v) *
                (U.p h * (I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₂) v w)) := fun h => by
          rw [mul_pow]
          conv_lhs => rhs; rhs; rw [sq, Finset.sum_mul_sum]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
        simp_rw [hsq, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [← Finset.mul_sum]
      have hterm : ∀ x₁ x₂ : Fin k → Bool,
          (I₁ x₁ u v * I₁ x₂ u v) *
            expect U (fun h => I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₂) v w) ≤
          (I₁ x₁ u v * I₁ x₂ u v) * ((P₂ v).p w * (P₂ v).p w) + (if x₁ = x₂ then 1 else 0) := by
        intro x₁ x₂
        by_cases h12 : x₁ = x₂
        · subst h12
          simp only [↓reduceIte]
          have hI1 : 0 ≤ I₁ x₁ u v * I₁ x₁ u v := by dsimp [I₁]; split_ifs <;> norm_num
          have hI1_le : I₁ x₁ u v * I₁ x₁ u v ≤ 1 := by dsimp [I₁]; split_ifs <;> norm_num
          have hE_le : expect U (fun h => I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₁) v w) ≤ 1 := by
            unfold expect
            have hle1 : ∑ h : ToeplitzSeed k k,
                  U.p h * (I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₁) v w) ≤
                ∑ h : ToeplitzSeed k k, U.p h * 1 := Finset.sum_le_sum fun h _ =>
              mul_le_mul_of_nonneg_left (by dsimp [I₂]; split_ifs <;> norm_num) (U.nonneg h)
            simpa [U.sum_one] using hle1
          have h1 : (I₁ x₁ u v * I₁ x₁ u v) *
              expect U (fun h => I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₁) v w) ≤
              I₁ x₁ u v * I₁ x₁ u v * 1 := mul_le_mul_of_nonneg_left hE_le hI1
          have hp2_nn : 0 ≤ (P₂ v).p w * (P₂ v).p w := mul_nonneg ((P₂ v).nonneg w) ((P₂ v).nonneg w)
          have hprod_nn : 0 ≤ (I₁ x₁ u v * I₁ x₁ u v) * ((P₂ v).p w * (P₂ v).p w) :=
            mul_nonneg hI1 hp2_nn
          linarith
        · simp only [h12, ↓reduceIte, add_zero]
          rw [hE_I2_pair h12 v w]
      rw [hexp]
      calc
        (((2 : ℚ) ^ k)⁻¹) ^ 2 * ∑ x₁, ∑ x₂, (I₁ x₁ u v * I₁ x₂ u v) *
            expect U (fun h => I₂ (toeplitzHash h x₁) v w * I₂ (toeplitzHash h x₂) v w)
            ≤ (((2 : ℚ) ^ k)⁻¹) ^ 2 * ∑ x₁, ∑ x₂,
                ((I₁ x₁ u v * I₁ x₂ u v) * ((P₂ v).p w * (P₂ v).p w) + if x₁ = x₂ then 1 else 0) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => hterm x₁ x₂
        _ = (μ u v w) ^ 2 + ((2 : ℚ) ^ k)⁻¹ := by
              simp_rw [Finset.sum_add_distrib]
              have hmu : (((2 : ℚ) ^ k)⁻¹) ^ 2 * ∑ x₁ : Fin k → Bool, ∑ x₂ : Fin k → Bool,
                  (I₁ x₁ u v * I₁ x₂ u v) * ((P₂ v).p w * (P₂ v).p w) = (μ u v w) ^ 2 := by
                have hfac : ∑ x₁ : Fin k → Bool, ∑ x₂ : Fin k → Bool,
                    (I₁ x₁ u v * I₁ x₂ u v) * ((P₂ v).p w * (P₂ v).p w) =
                    (∑ x : Fin k → Bool, I₁ x u v) ^ 2 * ((P₂ v).p w) ^ 2 := by
                  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul]
                  simp_rw [Finset.sum_mul]
                rw [hfac, show μ u v w = (P₁ u).p v * (P₂ v).p w from rfl, hP1_val u v]
                ring
              have hdiag : (((2 : ℚ) ^ k)⁻¹) ^ 2 * ∑ x₁ : Fin k → Bool, ∑ x₂ : Fin k → Bool,
                  (if x₁ = x₂ then (1 : ℚ) else 0) = ((2 : ℚ) ^ k)⁻¹ := by
                have hrow : ∀ x₁ : Fin k → Bool,
                    (∑ x₂ : Fin k → Bool, (if x₁ = x₂ then (1 : ℚ) else 0)) = 1 := fun x₁ => by
                  have : ∀ x₂ : Fin k → Bool, (if x₁ = x₂ then (1 : ℚ) else 0) =
                      (if x₂ = x₁ then 1 else 0) := fun x₂ => by
                    by_cases h : x₁ = x₂ <;> simp [h, eq_comm]
                  simp_rw [this, Finset.sum_ite_eq']
                  simp
                have hrowSum : (∑ x₁ : Fin k → Bool,
                    ∑ x₂ : Fin k → Bool, (if x₁ = x₂ then (1 : ℚ) else 0)) = (2 : ℚ) ^ k := by
                  simp_rw [hrow]
                  simp [Fintype.card_pi, Fintype.card_bool]
                rw [hrowSum]
                have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
                field_simp [h2k]
              rw [mul_add, hmu, hdiag]
    have hvar : expect U (fun h => (X u v w h - μ u v w) ^ 2) ≤ ((2 : ℚ) ^ k)⁻¹ := by
      have hexp_sq : expect U (fun h => (X u v w h - μ u v w) ^ 2) =
          expect U (fun h => (X u v w h) ^ 2) - 2 * μ u v w * expect U (X u v w) + (μ u v w) ^ 2 := by
        unfold expect
        have hsub : ∑ h, U.p h * (X u v w h - μ u v w) ^ 2 =
            ∑ h, (U.p h * (X u v w h) ^ 2 - 2 * μ u v w * (U.p h * X u v w h) + U.p h * (μ u v w) ^ 2) :=
          Finset.sum_congr rfl fun h _ => by ring
        rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, U.sum_one, one_mul]
      rw [hexp_sq, hEX]
      linarith
    have hmk := markov_probEvent U (fun h => (X u v w h - μ u v w) ^ 2)
      (fun _ => sq_nonneg _) (c := α ^ 2)
    have hmono : probEvent U (fun h => decide (α ≤ |X u v w h - μ u v w|)) ≤
        probEvent U (fun h => decide (α ^ 2 ≤ (X u v w h - μ u v w) ^ 2)) := by
      refine probEvent_mono U fun h hh => ?_
      have habs : α ≤ |X u v w h - μ u v w| := by simpa using hh
      refine decide_eq_true ?_
      have hsq : α ^ 2 ≤ |X u v w h - μ u v w| ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hα) habs 2
      simpa [sq_abs] using hsq
    have hden : (0 : ℚ) < α ^ 2 := sq_pos_of_pos hα
    have hdiv : probEvent U (fun h => decide (α ^ 2 ≤ (X u v w h - μ u v w) ^ 2)) ≤
        ((2 : ℚ) ^ k)⁻¹ / α ^ 2 := (le_div_iff₀' hden).mpr (le_trans hmk hvar)
    calc
      probEvent U (fun h => decide (α ≤ |X u v w h - μ u v w|))
          ≤ ((2 : ℚ) ^ k)⁻¹ / α ^ 2 := le_trans hmono hdiv
      _ = 1 / (α ^ 2 * (2 : ℚ) ^ k) := by ring
  have hgood_bound : ∀ h, (∀ u v w, |X u v w h - μ u v w| ≤ α) →
      ∀ u, l1Dist (P₁₂ h u) (matComp P₁ P₂ u) ≤ (W : ℚ) ^ 2 * α := by
    intro h hgood u
    unfold l1Dist
    have hP12 : ∀ w, (P₁₂ h u).p w = ∑ v : Fin W, X u v w h := fun w => by
      dsimp only [P₁₂, mapDist, unifDist, X]
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsum_v : ∑ v : Fin W, I₁ x u v * I₂ (toeplitzHash h x) v w =
          if f₂ (toeplitzHash h x) (f₁ x u) = w then 1 else 0 := by
        have hv : ∀ v : Fin W, I₁ x u v * I₂ (toeplitzHash h x) v w =
            if v = f₁ x u then I₂ (toeplitzHash h x) (f₁ x u) w else 0 := fun v => by
          dsimp only [I₁, I₂]
          by_cases hfv : v = f₁ x u
          · subst hfv; simp
          · simp [hfv, Ne.symm hfv]
        simp_rw [hv, Finset.sum_ite_eq']
        simp [I₂]
      rw [← Finset.mul_sum, hsum_v]
      split_ifs <;> ring
    have hComp : ∀ w, (matComp P₁ P₂ u).p w = ∑ v : Fin W, μ u v w := fun w => by
      dsimp only [matComp, mixDist, μ]
    calc
      ∑ w : Fin W, |(P₁₂ h u).p w - (matComp P₁ P₂ u).p w|
          = ∑ w : Fin W, |∑ v : Fin W, (X u v w h - μ u v w)| := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hP12 w, hComp w, Finset.sum_sub_distrib]
      _ ≤ ∑ w : Fin W, ∑ v : Fin W, |X u v w h - μ u v w| :=
            Finset.sum_le_sum fun w _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : Fin W, ∑ _v : Fin W, α :=
            Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ => hgood u v w
      _ = (W : ℚ) ^ 2 * α := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hmono_bad : probEvent U
        (fun h => !decide (∀ u : Fin W, l1Dist (P₁₂ h u) (matComp P₁ P₂ u) ≤ (W : ℚ) ^ 2 * α)) ≤
      ∑ u : Fin W, ∑ v : Fin W, ∑ w : Fin W,
        probEvent U (fun h => decide (α ≤ |X u v w h - μ u v w|)) := by
    unfold probEvent
    have hpt : ∀ h : ToeplitzSeed k k,
        (if (!decide (∀ u : Fin W, l1Dist (P₁₂ h u) (matComp P₁ P₂ u) ≤ (W : ℚ) ^ 2 * α)) = true
          then U.p h else 0) ≤
        ∑ u : Fin W, ∑ v : Fin W, ∑ w : Fin W,
          (if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0) := fun h => by
      have hterm_nn : ∀ u v w, 0 ≤ if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0 :=
        fun u v w => by by_cases hc : decide (α ≤ |X u v w h - μ u v w|) = true <;> simp [hc, U.nonneg h]
      by_cases hbad : ∀ u : Fin W, l1Dist (P₁₂ h u) (matComp P₁ P₂ u) ≤ (W : ℚ) ^ 2 * α
      · simp only [decide_eq_true hbad, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          Finset.sum_nonneg fun w _ => hterm_nn u v w
      · simp only [decide_eq_false hbad, Bool.not_false, ↓reduceIte]
        have hex : ∃ u v w, α ≤ |X u v w h - μ u v w| := by
          by_contra hall
          push Not at hall
          exact hbad (hgood_bound h (fun u v w => le_of_lt (hall u v w)))
        obtain ⟨u₀, v₀, w₀, hgt⟩ := hex
        have h1 : U.p h ≤ ∑ w : Fin W,
            (if decide (α ≤ |X u₀ v₀ w h - μ u₀ v₀ w|) = true then U.p h else 0) :=
          calc
            U.p h = (if decide (α ≤ |X u₀ v₀ w₀ h - μ u₀ v₀ w₀|) = true then U.p h else 0) := by
                  simp [decide_eq_true hgt]
              _ ≤ ∑ w : Fin W,
                    (if decide (α ≤ |X u₀ v₀ w h - μ u₀ v₀ w|) = true then U.p h else 0) :=
                  Finset.single_le_sum (fun w _ => hterm_nn u₀ v₀ w) (Finset.mem_univ w₀)
        have h2 : (∑ w : Fin W, if decide (α ≤ |X u₀ v₀ w h - μ u₀ v₀ w|) = true then U.p h else 0) ≤
            ∑ v : Fin W, ∑ w : Fin W,
              if decide (α ≤ |X u₀ v w h - μ u₀ v w|) = true then U.p h else 0 :=
          Finset.single_le_sum (fun v _ => Finset.sum_nonneg fun w _ => hterm_nn u₀ v w)
            (Finset.mem_univ v₀)
        have h3 : (∑ v : Fin W, ∑ w : Fin W,
              if decide (α ≤ |X u₀ v w h - μ u₀ v w|) = true then U.p h else 0) ≤
            ∑ u : Fin W, ∑ v : Fin W, ∑ w : Fin W,
              if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0 :=
          Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ =>
            Finset.sum_nonneg fun w _ => hterm_nn u v w) (Finset.mem_univ u₀)
        exact le_trans h1 (le_trans h2 h3)
    have hsum_swap :
        (∑ u : Fin W, ∑ v : Fin W, ∑ w : Fin W,
          ∑ h : ToeplitzSeed k k, if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0) =
        ∑ h : ToeplitzSeed k k, ∑ u : Fin W, ∑ v : Fin W, ∑ w : Fin W,
          if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0 := by
      have h1 : ∀ u v : Fin W,
          (∑ w : Fin W, ∑ h : ToeplitzSeed k k,
            if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0) =
          ∑ h : ToeplitzSeed k k, ∑ w : Fin W,
            if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0 :=
        fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ u : Fin W,
          (∑ v : Fin W, ∑ h : ToeplitzSeed k k, ∑ w : Fin W,
            if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0) =
          ∑ h : ToeplitzSeed k k, ∑ v : Fin W, ∑ w : Fin W,
            if decide (α ≤ |X u v w h - μ u v w|) = true then U.p h else 0 :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      exact Finset.sum_comm
    rw [hsum_swap]
    exact Finset.sum_le_sum fun h _ => hpt h
  calc
    probEvent U
        (fun h => !decide (∀ u : Fin W, l1Dist (P₁₂ h u) (matComp P₁ P₂ u) ≤ (W : ℚ) ^ 2 * α))
        ≤ ∑ _u : Fin W, ∑ _v : Fin W, ∑ _w : Fin W, (1 / (α ^ 2 * (2 : ℚ) ^ k)) :=
          le_trans hmono_bad (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
            Finset.sum_le_sum fun w _ => htriple_prob u v w)
    _ = (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Recursive block output of Nisan's (`1992`) binary-tree PRG at depth `d` with chunk size `k`. -/
def nisanBlocks (k : Nat) : (d : Nat) → (Fin k → Bool) → (Fin d → ToeplitzSeed k k) →
    Fin (2 ^ d) → Fin k → Bool
  | 0, x, _, _ => x
  | d + 1, x, hs, j =>
      let hTop := hs (Fin.last d)
      let hs' : Fin d → ToeplitzSeed k k := fun i => hs i.castSucc
      if hj : j.1 < 2 ^ d then nisanBlocks k d x hs' ⟨j.1, hj⟩
      else nisanBlocks k d (toeplitzHash hTop x) hs'
        ⟨j.1 - 2 ^ d, by
          have hj_lt : j.1 < 2 ^ d * 2 := by simpa [Nat.pow_succ] using j.isLt
          omega⟩

/-- Bit-length `k + d * toeplitzSeedLen k k` of the seed for `nisanPRG k d`. -/
abbrev nisanSeedLen (k d : Nat) : Nat :=
  k + d * toeplitzSeedLen k k

/-- Nisan's (`1992`) `O((S + log R) log R)`-seed PRG mapping `k + d * (3 * k)` bits to `2 ^ d * k` bits. -/
def nisanPRG (k d : Nat) (seed : Fin (nisanSeedLen k d) → Bool) : Fin (2 ^ d * k) → Bool :=
  let sp := splitAddBits (a := k) (b := d * toeplitzSeedLen k k) seed
  let hsRaw := splitMulBits (a := d) (b := toeplitzSeedLen k k) sp.2
  let hs : Fin d → ToeplitzSeed k k := fun i => splitAddBits (a := k + k) (b := k) (hsRaw i)
  joinMulBits (nisanBlocks k d sp.1 hs)

/-- **Nisan (`1992`) `O(S log R)` ROBP Fooling Theorem:**
for any width `W`, tree depth `d`, chunk size `k`, and parameter `α > 0`, `nisanPRG k d` fools
every width-`W` length-`(2 ^ d * k)` ROBP within `((2^d - 1) * W^3 / (α^2 * 2^k)) + (2^d - 1) * W^2 * α`. -/
theorem nisanPRG_fools_robp {W d k : Nat} {α : ℚ} (hα : 0 < α) :
    robpFools W (2 ^ d * k) (nisanPRG k d)
      (((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) +
        ((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α) := by
  intro M
  have : Nonempty (Fin W) := ⟨M.start⟩
  have hmap : mapDist (nisanPRG k d) (unifDist (Fin (nisanSeedLen k d) → Bool)) =
      mapDist (fun xhs : (Fin k → Bool) × (Fin d → ToeplitzSeed k k) =>
        joinMulBits (nisanBlocks k d xhs.1 xhs.2))
        (unifDist ((Fin k → Bool) × (Fin d → ToeplitzSeed k k))) := by
    let fTop : (Fin (toeplitzSeedLen k k) → Bool) → ToeplitzSeed k k :=
      splitAddBits (a := k + k) (b := k)
    let fHs : (Fin (d * toeplitzSeedLen k k) → Bool) → (Fin d → ToeplitzSeed k k) := fun v i =>
      fTop (splitMulBits (a := d) (b := toeplitzSeedLen k k) v i)
    have hfTop : mapDist fTop (unifDist (Fin (toeplitzSeedLen k k) → Bool)) =
        unifDist (ToeplitzSeed k k) := by
      rw [← prodDist_unif]; exact mapDist_splitAddBits_unif (k + k) k
    have hfHs : mapDist fHs (unifDist (Fin (d * toeplitzSeedLen k k) → Bool)) =
        unifDist (Fin d → ToeplitzSeed k k) := by
      have hc : mapDist fHs (unifDist (Fin (d * toeplitzSeedLen k k) → Bool)) =
          mapDist (fun g : Fin d → Fin (toeplitzSeedLen k k) → Bool => fun i => fTop (g i))
            (unifDist (Fin d → Fin (toeplitzSeedLen k k) → Bool)) := by
        rw [← mapDist_splitMulBits_unif d (toeplitzSeedLen k k), mapDist_comp]
      rw [hc]
      have htv := tvDist_pi_unif_le d fTop (by rw [hfTop, tvDist_self])
      simp only [mul_zero] at htv
      exact (tvDist_eq_zero_iff _ _).mp (le_antisymm htv (tvDist_nonneg _ _))
    have hsplit_eq : mapDist (fun pr : (Fin k → Bool) × (Fin (d * toeplitzSeedLen k k) → Bool) =>
          (pr.1, fHs pr.2))
        (prodDist (unifDist (Fin k → Bool)) (unifDist (Fin (d * toeplitzSeedLen k k) → Bool))) =
        unifDist ((Fin k → Bool) × (Fin d → ToeplitzSeed k k)) := by
      have hid : unifDist (Fin k → Bool) = mapDist id (unifDist (Fin k → Bool)) := by
        ext z; simp [mapDist, Finset.sum_ite_eq']
      conv_rhs => rw [← prodDist_unif, ← hfHs, hid, ← mapDist_prodMap id fHs]
      rfl
    have hsp : mapDist (splitAddBits (a := k) (b := d * toeplitzSeedLen k k))
          (unifDist (Fin (nisanSeedLen k d) → Bool)) =
        prodDist (unifDist (Fin k → Bool)) (unifDist (Fin (d * toeplitzSeedLen k k) → Bool)) :=
      mapDist_splitAddBits_unif k (d * toeplitzSeedLen k k)
    have hmap_lhs : mapDist (nisanPRG k d) (unifDist (Fin (nisanSeedLen k d) → Bool)) =
        mapDist (fun pr : (Fin k → Bool) × (Fin (d * toeplitzSeedLen k k) → Bool) =>
          joinMulBits (nisanBlocks k d pr.1 (fHs pr.2)))
          (mapDist (splitAddBits (a := k) (b := d * toeplitzSeedLen k k))
            (unifDist (Fin (nisanSeedLen k d) → Bool))) := by
      rw [mapDist_comp]
      refine congrArg (fun f => mapDist f _) (funext fun _ => rfl)
    rw [hmap_lhs, hsp, ← hsplit_eq, mapDist_comp]
  rw [hmap]
  have hind : ∀ (d' off : Nat) (hoff : off + 2 ^ d' * k ≤ 2 ^ d * k),
      let U_d := fun u : Fin W =>
        mapDist (fun blks : Fin (2 ^ d') → Fin k → Bool =>
          robpRunBlocks M u off (2 ^ d') k hoff blks) (unifDist (Fin (2 ^ d') → Fin k → Bool))
      let P_d := fun (hs : Fin d' → ToeplitzSeed k k) (u : Fin W) =>
        mapDist (fun x : Fin k → Bool =>
          robpRunBlocks M u off (2 ^ d') k hoff (nisanBlocks k d' x hs)) (unifDist (Fin k → Bool))
      probEvent (unifDist (Fin d' → ToeplitzSeed k k))
        (fun hs => !decide (∀ u : Fin W, l1Dist (P_d hs u) (U_d u) ≤
          ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α)) ≤
        ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) := by
    intro d'
    induction d' with
    | zero =>
        intro off hoff
        dsimp only
        have hzero : ∀ hs : Fin 0 → ToeplitzSeed k k, ∀ u : Fin W,
            l1Dist (mapDist (fun x => robpRunBlocks M u off (2 ^ 0) k hoff (nisanBlocks k 0 x hs))
              (unifDist (Fin k → Bool)))
              (mapDist (fun blks => robpRunBlocks M u off (2 ^ 0) k hoff blks)
              (unifDist (Fin (2 ^ 0) → Fin k → Bool))) = 0 := fun hs u => by
          let to1 : (Fin k → Bool) → (Fin (2 ^ 0) → Fin k → Bool) := fun x _ => x
          have hbij : Function.Bijective to1 := ⟨fun x₁ x₂ h => congrFun h ⟨0, by norm_num⟩,
            fun g => ⟨g ⟨0, by norm_num⟩, funext fun i => by
              have : i = ⟨0, by norm_num⟩ := Fin.ext (by have := i.isLt; omega); rw [this]⟩⟩
          have hu1 : mapDist to1 (unifDist (Fin k → Bool)) =
              unifDist (Fin (2 ^ 0) → Fin k → Bool) := mapDist_unif_of_bijective to1 hbij
          have heq : mapDist (fun x => robpRunBlocks M u off (2 ^ 0) k hoff (nisanBlocks k 0 x hs))
              (unifDist (Fin k → Bool)) =
              mapDist (fun blks => robpRunBlocks M u off (2 ^ 0) k hoff blks)
              (unifDist (Fin (2 ^ 0) → Fin k → Bool)) := by
            rw [← hu1, mapDist_comp]; rfl
          rw [heq]
          unfold l1Dist
          simp
        simp only [Nat.pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div]
        refine le_of_eq (Finset.sum_eq_zero fun hs _ => ?_)
        have hz : ∀ u : Fin W, l1Dist
            (mapDist (fun x => robpRunBlocks M u off 1 k hoff (nisanBlocks k 0 x hs))
              (unifDist (Fin k → Bool)))
            (mapDist (fun blks => robpRunBlocks M u off 1 k hoff blks)
              (unifDist (Fin 1 → Fin k → Bool))) ≤ 0 := fun u =>
          le_of_eq (by simpa using hzero hs u)
        simp [hz]
    | succ d' ih =>
        intro off hoff
        dsimp only
        have h2d : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [Nat.pow_succ]; ring
        have h2d_pos : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by norm_num)
        have hsub_eq : 2 ^ (d' + 1) - 1 = 2 * (2 ^ d' - 1) + 1 := by rw [h2d]; omega
        have hoff₁ : off + 2 ^ d' * k ≤ 2 ^ d * k := by
          have : 2 ^ d' * k ≤ 2 ^ (d' + 1) * k := Nat.mul_le_mul_right k (by rw [h2d]; omega)
          omega
        have hoff₂ : off + 2 ^ d' * k + 2 ^ d' * k ≤ 2 ^ d * k := by
          have : (2 ^ d' + 2 ^ d') * k = 2 ^ (d' + 1) * k := by rw [← h2d]
          rw [Nat.add_mul] at this
          omega
        let U₁ := fun u : Fin W =>
          mapDist (fun blks => robpRunBlocks M u off (2 ^ d') k hoff₁ blks)
            (unifDist (Fin (2 ^ d') → Fin k → Bool))
        let U₂ := fun v : Fin W =>
          mapDist (fun blks => robpRunBlocks M v (off + 2 ^ d' * k) (2 ^ d') k hoff₂ blks)
            (unifDist (Fin (2 ^ d') → Fin k → Bool))
        let U₁₂ := fun u : Fin W =>
          mapDist (fun blks => robpRunBlocks M u off (2 ^ (d' + 1)) k hoff blks)
            (unifDist (Fin (2 ^ (d' + 1)) → Fin k → Bool))
        have hU_comp : ∀ u : Fin W, U₁₂ u = matComp U₁ U₂ u := fun u => by
          let splitBlk : (Fin (2 ^ (d' + 1)) → Fin k → Bool) ≃
              (Fin (2 ^ d') → Fin k → Bool) × (Fin (2 ^ d') → Fin k → Bool) :=
            { toFun := fun blks =>
                (fun i => blks ⟨i.1, by rw [h2d]; omega⟩,
                 fun j => blks ⟨2 ^ d' + j.1, by rw [h2d]; omega⟩)
              invFun := fun pr l =>
                if hl : l.1 < 2 ^ d' then pr.1 ⟨l.1, hl⟩
                else pr.2 ⟨l.1 - 2 ^ d', by
                  have hl_lt : l.1 < 2 ^ d' * 2 := by simpa [Nat.pow_succ] using l.isLt
                  omega⟩
              left_inv := fun blks => by
                funext l; by_cases hl : l.1 < 2 ^ d' <;> simp [hl]
                have hidx : (⟨2 ^ d' + (l.1 - 2 ^ d'), by
                    have hl_lt : l.1 < 2 ^ d' * 2 := by simpa [Nat.pow_succ] using l.isLt
                    omega⟩ : Fin (2 ^ (d' + 1))) = l := Fin.ext (by dsimp; omega)
                rw [hidx]
              right_inv := fun pr => by
                rcases pr with ⟨b1, b2⟩
                ext j
                · simp [j.isLt]
                · have hnot : ¬ (2 ^ d' + j.1 < 2 ^ d') := by omega
                  simp [hnot] }
          have hu_split : mapDist splitBlk (unifDist (Fin (2 ^ (d' + 1)) → Fin k → Bool)) =
              prodDist (unifDist (Fin (2 ^ d') → Fin k → Bool))
                (unifDist (Fin (2 ^ d') → Fin k → Bool)) := by
            rw [prodDist_unif]; exact mapDist_unif_of_bijective splitBlk splitBlk.bijective
          have hrun : ∀ blks : Fin (2 ^ (d' + 1)) → Fin k → Bool,
              robpRunBlocks M u off (2 ^ (d' + 1)) k hoff blks =
              robpRunBlocks M (robpRunBlocks M u off (2 ^ d') k hoff₁ (splitBlk blks).1)
                (off + 2 ^ d' * k) (2 ^ d') k hoff₂ (splitBlk blks).2 := fun blks => by
            rw [robpRunBlocks_cast M u off h2d k hoff blks, robpRunBlocks_split]
            rfl
          have hmap_u : U₁₂ u = mapDist (fun pr : (Fin (2 ^ d') → Fin k → Bool) ×
                (Fin (2 ^ d') → Fin k → Bool) =>
                robpRunBlocks M (robpRunBlocks M u off (2 ^ d') k hoff₁ pr.1)
                  (off + 2 ^ d' * k) (2 ^ d') k hoff₂ pr.2)
              (prodDist (unifDist (Fin (2 ^ d') → Fin k → Bool))
                (unifDist (Fin (2 ^ d') → Fin k → Bool))) := by
            rw [← hu_split, mapDist_comp]
            dsimp only [U₁₂]; refine congrArg (fun f => mapDist f _) (funext hrun)
          rw [hmap_u]
          unfold matComp mixDist
          ext w
          dsimp only [U₁, U₂, mapDist, prodDist]
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          have h1 : ∀ v : Fin W, (∑ x : Fin (2 ^ d') → Fin k → Bool,
                (if robpRunBlocks M u off (2 ^ d') k hoff₁ b1 = v then
                  (unifDist (Fin (2 ^ d') → Fin k → Bool)).p b1 else 0) *
                (if robpRunBlocks M v (off + 2 ^ d' * k) (2 ^ d') k hoff₂ x = w then
                  (unifDist (Fin (2 ^ d') → Fin k → Bool)).p x else 0)) =
              if v = robpRunBlocks M u off (2 ^ d') k hoff₁ b1 then
                ∑ x : Fin (2 ^ d') → Fin k → Bool,
                  (if robpRunBlocks M (robpRunBlocks M u off (2 ^ d') k hoff₁ b1)
                        (off + 2 ^ d' * k) (2 ^ d') k hoff₂ x = w then
                    (unifDist (Fin (2 ^ d') → Fin k → Bool)).p b1 *
                      (unifDist (Fin (2 ^ d') → Fin k → Bool)).p x else 0)
              else 0 := fun v => by
            by_cases hv : v = robpRunBlocks M u off (2 ^ d') k hoff₁ b1
            · subst hv
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
            · have hne : robpRunBlocks M u off (2 ^ d') k hoff₁ b1 ≠ v := Ne.symm hv
              simp only [hv, hne, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          simp_rw [h1, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        let P₁ := fun (hs : Fin d' → ToeplitzSeed k k) (u : Fin W) =>
          mapDist (fun x => robpRunBlocks M u off (2 ^ d') k hoff₁ (nisanBlocks k d' x hs))
            (unifDist (Fin k → Bool))
        let P₂ := fun (hs : Fin d' → ToeplitzSeed k k) (v : Fin W) =>
          mapDist (fun y => robpRunBlocks M v (off + 2 ^ d' * k) (2 ^ d') k hoff₂
            (nisanBlocks k d' y hs)) (unifDist (Fin k → Bool))
        let fL : (Fin d' → ToeplitzSeed k k) → (Fin k → Bool) → Fin W → Fin W := fun hs x u =>
          robpRunBlocks M u off (2 ^ d') k hoff₁ (nisanBlocks k d' x hs)
        let fR : (Fin d' → ToeplitzSeed k k) → (Fin k → Bool) → Fin W → Fin W := fun hs y v =>
          robpRunBlocks M v (off + 2 ^ d' * k) (2 ^ d') k hoff₂ (nisanBlocks k d' y hs)
        let P₁₂ := fun (hs : Fin d' → ToeplitzSeed k k) (hTop : ToeplitzSeed k k) (u : Fin W) =>
          mapDist (fun x => fR hs (toeplitzHash hTop x) (fL hs x u)) (unifDist (Fin k → Bool))
        have hP12_match : ∀ (hs : Fin (d' + 1) → ToeplitzSeed k k) (u : Fin W),
            mapDist (fun x => robpRunBlocks M u off (2 ^ (d' + 1)) k hoff (nisanBlocks k (d' + 1) x hs))
              (unifDist (Fin k → Bool)) =
            P₁₂ (fun i => hs i.castSucc) (hs (Fin.last d')) u := fun hs u => by
          dsimp only [P₁₂]
          refine congrArg (fun f => mapDist f _) (funext fun x => ?_)
          rw [robpRunBlocks_cast M u off h2d k hoff (nisanBlocks k (d' + 1) x hs), robpRunBlocks_split]
          congr 2
          · funext i; dsimp only [nisanBlocks]; simp [i.isLt]
          · funext j; dsimp only [nisanBlocks]
            have hnot : ¬ (2 ^ d' + j.1 < 2 ^ d') := by omega
            simp [hnot]
        let badHalf₁ : (Fin d' → ToeplitzSeed k k) → Bool := fun hs =>
          !decide (∀ u : Fin W, l1Dist (P₁ hs u) (U₁ u) ≤
            ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α)
        let badHalf₂ : (Fin d' → ToeplitzSeed k k) → Bool := fun hs =>
          !decide (∀ v : Fin W, l1Dist (P₂ hs v) (U₂ v) ≤
            ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α)
        let badTop : (Fin d' → ToeplitzSeed k k) → ToeplitzSeed k k → Bool := fun hs hTop =>
          !decide (∀ u : Fin W, l1Dist (P₁₂ hs hTop u) (matComp (P₁ hs) (P₂ hs) u) ≤
            (W : ℚ) ^ 2 * α)
        have hpush_snoc : unifDist (Fin (d' + 1) → ToeplitzSeed k k) =
            mapDist (snocPiEquiv d' (ToeplitzSeed k k)).symm
              (prodDist (unifDist (Fin d' → ToeplitzSeed k k)) (unifDist (ToeplitzSeed k k))) := by
          rw [prodDist_unif]
          exact (mapDist_unif_of_bijective (snocPiEquiv d' (ToeplitzSeed k k)).symm
            (snocPiEquiv d' (ToeplitzSeed k k)).symm.bijective).symm
        let badFull : (Fin (d' + 1) → ToeplitzSeed k k) → Bool := fun hs =>
          !decide (∀ u : Fin W, l1Dist
            (mapDist (fun x => robpRunBlocks M u off (2 ^ (d' + 1)) k hoff
              (nisanBlocks k (d' + 1) x hs)) (unifDist (Fin k → Bool)))
            (U₁₂ u) ≤ ((2 ^ (d' + 1) - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α)
        have hbad_sub : ∀ (hs' : Fin d' → ToeplitzSeed k k) (hTop : ToeplitzSeed k k),
            badFull ((snocPiEquiv d' (ToeplitzSeed k k)).symm (hs', hTop)) = true →
            badHalf₁ hs' = true ∨ badHalf₂ hs' = true ∨ badTop hs' hTop = true := by
          intro hs' hTop hbf
          by_contra hnone
          push Not at hnone
          have hg1 : ∀ u, l1Dist (P₁ hs' u) (U₁ u) ≤ ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α := by
            by_contra h1
            exact hnone.1 (by dsimp only [badHalf₁]; rw [decide_eq_false h1]; rfl)
          have hg2 : ∀ v, l1Dist (P₂ hs' v) (U₂ v) ≤ ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α := by
            by_contra h2
            exact hnone.2.1 (by dsimp only [badHalf₂]; rw [decide_eq_false h2]; rfl)
          have hgt : ∀ u, l1Dist (P₁₂ hs' hTop u) (matComp (P₁ hs') (P₂ hs') u) ≤ (W : ℚ) ^ 2 * α := by
            by_contra ht
            exact hnone.2.2 (by dsimp only [badTop]; rw [decide_eq_false ht]; rfl)
          have hsnoc_cast :
              (fun i : Fin d' =>
                ((snocPiEquiv d' (ToeplitzSeed k k)).symm (hs', hTop)) i.castSucc) = hs' := by
            funext i; simp [snocPiEquiv, i.isLt]
          have hsnoc_last : ((snocPiEquiv d' (ToeplitzSeed k k)).symm (hs', hTop)) (Fin.last d') = hTop := by
            simp [snocPiEquiv]
          have hbound_u : ∀ u : Fin W, l1Dist
              (mapDist (fun x => robpRunBlocks M u off (2 ^ (d' + 1)) k hoff
                (nisanBlocks k (d' + 1) x ((snocPiEquiv d' (ToeplitzSeed k k)).symm (hs', hTop))))
                (unifDist (Fin k → Bool)))
              (U₁₂ u) ≤ ((2 ^ (d' + 1) - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α := fun u => by
            rw [hP12_match, hsnoc_cast, hsnoc_last, hU_comp u]
            have hcomp_err := l1Dist_matComp_le (P₁ hs') U₁ (P₂ hs') U₂ hg1 hg2 u
            have htri := l1Dist_triangle (P₁₂ hs' hTop u) (matComp (P₁ hs') (P₂ hs') u) (matComp U₁ U₂ u)
            calc
              l1Dist (P₁₂ hs' hTop u) (matComp U₁ U₂ u)
                  ≤ (W : ℚ) ^ 2 * α + (((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α +
                      ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α) := le_trans htri (add_le_add (hgt u) hcomp_err)
              _ = ((2 ^ (d' + 1) - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α := by
                    rw [hsub_eq]; push_cast; ring
          have hbf_false : badFull ((snocPiEquiv d' (ToeplitzSeed k k)).symm (hs', hTop)) = false := by
            dsimp only [badFull]; rw [decide_eq_true hbound_u]; rfl
          rw [hbf_false] at hbf; cases hbf
        have ih1 := ih off hoff₁
        have ih2 := ih (off + 2 ^ d' * k) hoff₂
        have htop_bound : ∀ hs' : Fin d' → ToeplitzSeed k k,
            probEvent (unifDist (ToeplitzSeed k k)) (badTop hs') ≤ (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) :=
          fun hs' => nisanPRG_step_matrix (fL hs') (fR hs') hα
        rw [hpush_snoc, probEvent_mapDist]
        unfold probEvent
        rw [Fintype.sum_prod_type]
        dsimp only [prodDist]
        calc
          ∑ hs' : Fin d' → ToeplitzSeed k k, ∑ hTop : ToeplitzSeed k k,
              (if badFull ((snocPiEquiv d' (ToeplitzSeed k k)).symm (hs', hTop)) = true then
                (unifDist (Fin d' → ToeplitzSeed k k)).p hs' * (unifDist (ToeplitzSeed k k)).p hTop
              else 0)
              ≤ ∑ hs' : Fin d' → ToeplitzSeed k k, ∑ hTop : ToeplitzSeed k k,
                  ((if badHalf₁ hs' = true then
                      (unifDist (Fin d' → ToeplitzSeed k k)).p hs' * (unifDist (ToeplitzSeed k k)).p hTop
                    else 0) +
                   (if badHalf₂ hs' = true then
                      (unifDist (Fin d' → ToeplitzSeed k k)).p hs' * (unifDist (ToeplitzSeed k k)).p hTop
                    else 0) +
                   (if badTop hs' hTop = true then
                      (unifDist (Fin d' → ToeplitzSeed k k)).p hs' * (unifDist (ToeplitzSeed k k)).p hTop
                    else 0)) := by
                refine Finset.sum_le_sum fun hs' _ => Finset.sum_le_sum fun hTop _ => ?_
                have hnn : 0 ≤ (unifDist (Fin d' → ToeplitzSeed k k)).p hs' *
                    (unifDist (ToeplitzSeed k k)).p hTop :=
                  mul_nonneg ((unifDist _).nonneg hs') ((unifDist _).nonneg hTop)
                by_cases hbf : badFull ((snocPiEquiv d' (ToeplitzSeed k k)).symm (hs', hTop)) = true
                · simp only [hbf, ↓reduceIte]
                  rcases hbad_sub hs' hTop hbf with h1 | h2 | h3
                  · simp only [h1, ↓reduceIte]
                    split_ifs <;> linarith
                  · simp only [h2, ↓reduceIte]
                    split_ifs <;> linarith
                  · simp only [h3, ↓reduceIte]
                    split_ifs <;> linarith
                · simp only [Bool.eq_false_iff.mpr hbf, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> linarith
          _ = probEvent (unifDist (Fin d' → ToeplitzSeed k k)) badHalf₁ +
                probEvent (unifDist (Fin d' → ToeplitzSeed k k)) badHalf₂ +
                ∑ hs' : Fin d' → ToeplitzSeed k k, (unifDist (Fin d' → ToeplitzSeed k k)).p hs' *
                  probEvent (unifDist (ToeplitzSeed k k)) (badTop hs') := by
                simp_rw [Finset.sum_add_distrib]
                congr 1; congr 1
                · unfold probEvent
                  refine Finset.sum_congr rfl fun hs' _ => ?_
                  by_cases h1 : badHalf₁ hs' = true
                  · simp only [h1, ↓reduceIte, ← Finset.mul_sum, (unifDist _).sum_one, mul_one]
                  · simp [Bool.eq_false_iff.mpr h1]
                · unfold probEvent
                  refine Finset.sum_congr rfl fun hs' _ => ?_
                  by_cases h2 : badHalf₂ hs' = true
                  · simp only [h2, ↓reduceIte, ← Finset.mul_sum, (unifDist _).sum_one, mul_one]
                  · simp [Bool.eq_false_iff.mpr h2]
                · refine Finset.sum_congr rfl fun hs' _ => ?_
                  unfold probEvent
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun hTop _ => by split_ifs <;> ring
          _ ≤ ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) +
                ((2 ^ d' - 1 : Nat) : ℚ) * (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) +
                ∑ hs' : Fin d' → ToeplitzSeed k k, (unifDist (Fin d' → ToeplitzSeed k k)).p hs' *
                  ((W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k)) := by
                refine add_le_add (add_le_add ih1 ih2) (Finset.sum_le_sum fun hs' _ => ?_)
                exact mul_le_mul_of_nonneg_left (htop_bound hs') ((unifDist _).nonneg hs')
          _ = ((2 ^ (d' + 1) - 1 : Nat) : ℚ) * (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) := by
                rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul, hsub_eq]
                push_cast; ring
  have htop := hind d 0 (by simp)
  have heval_mat : ∀ (D : NisanZuckermanExtractorCore.Dist (Fin (2 ^ d * k) → Bool)),
      robpProb M D = probEvent (mapDist (robpRunFrom M M.start 0 (2 ^ d * k) (by simp)) D) M.acc :=
    fun D => by rw [robpProb, probEvent_mapDist]; rfl
  have hrun_eq_gen : ∀ hs : Fin d → ToeplitzSeed k k,
      mapDist (robpRunFrom M M.start 0 (2 ^ d * k) (by simp))
        (mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool))) =
      mapDist (fun x => robpRunBlocks M M.start 0 (2 ^ d) k (by simp) (nisanBlocks k d x hs))
        (unifDist (Fin k → Bool)) := fun hs => by
    rw [mapDist_comp]
    refine congrArg (fun f => mapDist f _) (funext fun x => ?_)
    exact robpRunFrom_joinMulBits M M.start 0 (2 ^ d) k (by simp) (nisanBlocks k d x hs)
  have hrun_eq_unif :
      mapDist (robpRunFrom M M.start 0 (2 ^ d * k) (by simp)) (unifDist (Fin (2 ^ d * k) → Bool)) =
      mapDist (fun blks => robpRunBlocks M M.start 0 (2 ^ d) k (by simp) blks)
        (unifDist (Fin (2 ^ d) → Fin k → Bool)) := by
    rw [← mapDist_joinMulBits_unif (2 ^ d) k, mapDist_comp]
    refine congrArg (fun f => mapDist f _) (funext fun blks => ?_)
    exact robpRunFrom_joinMulBits M M.start 0 (2 ^ d) k (by simp) blks
  have hmix : mapDist (fun xhs : (Fin k → Bool) × (Fin d → ToeplitzSeed k k) =>
        joinMulBits (nisanBlocks k d xhs.1 xhs.2))
      (unifDist ((Fin k → Bool) × (Fin d → ToeplitzSeed k k))) =
      mixDist (unifDist (Fin d → ToeplitzSeed k k)) (fun hs =>
        mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool))) := by
    ext z
    dsimp only [mapDist, mixDist, unifDist]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun hs _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv]
    split_ifs <;> ring
  have hprob_mix :
      robpProb M (mixDist (unifDist (Fin d → ToeplitzSeed k k)) (fun hs =>
        mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool)))) =
      ∑ hs : Fin d → ToeplitzSeed k k, (unifDist (Fin d → ToeplitzSeed k k)).p hs *
        robpProb M (mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool))) := by
    rw [robpProb]
    unfold probEvent mixDist
    have hite : ∀ z : Fin (2 ^ d * k) → Bool,
        (if robpEval M z = true then
          ∑ hs : Fin d → ToeplitzSeed k k, (unifDist (Fin d → ToeplitzSeed k k)).p hs *
            (mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool))).p z
        else 0) =
        ∑ hs : Fin d → ToeplitzSeed k k,
          if robpEval M z = true then
            (unifDist (Fin d → ToeplitzSeed k k)).p hs *
              (mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool))).p z
          else 0 := fun z => by split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun hs _ => ?_
    rw [robpProb]
    unfold probEvent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  rw [hmix, hprob_mix]
  let badHs : (Fin d → ToeplitzSeed k k) → Bool := fun hs =>
    !decide (∀ u : Fin W, l1Dist (mapDist (fun x => robpRunBlocks M u 0 (2 ^ d) k (by simp)
      (nisanBlocks k d x hs)) (unifDist (Fin k → Bool)))
      (mapDist (fun blks => robpRunBlocks M u 0 (2 ^ d) k (by simp) blks)
        (unifDist (Fin (2 ^ d) → Fin k → Bool))) ≤ ((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α)
  calc
    |(∑ hs, (unifDist (Fin d → ToeplitzSeed k k)).p hs *
          robpProb M (mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool)))) -
        robpProb M (unifDist (Fin (2 ^ d * k) → Bool))|
        = |∑ hs, (unifDist (Fin d → ToeplitzSeed k k)).p hs *
            (robpProb M (mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool))) -
              robpProb M (unifDist (Fin (2 ^ d * k) → Bool)))| := by
            congr 1
            have hsum_c : (∑ hs : Fin d → ToeplitzSeed k k, (unifDist (Fin d → ToeplitzSeed k k)).p hs *
                robpProb M (unifDist (Fin (2 ^ d * k) → Bool))) =
                robpProb M (unifDist (Fin (2 ^ d * k) → Bool)) := by
              rw [← Finset.sum_mul, (unifDist _).sum_one, one_mul]
            conv_lhs => rhs; rw [← hsum_c]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun hs _ => by ring
    _ ≤ ∑ hs, (unifDist (Fin d → ToeplitzSeed k k)).p hs *
          |robpProb M (mapDist (fun x => joinMulBits (nisanBlocks k d x hs)) (unifDist (Fin k → Bool))) -
            robpProb M (unifDist (Fin (2 ^ d * k) → Bool))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun hs _ => ?_)
          rw [abs_mul, abs_of_nonneg ((unifDist _).nonneg hs)]
    _ ≤ ∑ hs, ((if badHs hs = true then (unifDist (Fin d → ToeplitzSeed k k)).p hs else 0) +
          (if badHs hs = false then (unifDist (Fin d → ToeplitzSeed k k)).p hs *
            (((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α) else 0)) := by
          refine Finset.sum_le_sum fun hs _ => ?_
          by_cases hbh : badHs hs = true
          · simp only [hbh, Bool.true_eq_false, ↓reduceIte, add_zero]
            refine mul_le_of_le_one_right ((unifDist _).nonneg hs) ?_
            have hp1 := probEvent_nonneg (mapDist (fun x => joinMulBits (nisanBlocks k d x hs))
              (unifDist (Fin k → Bool))) (robpEval M)
            have hp2 := probEvent_le_one (mapDist (fun x => joinMulBits (nisanBlocks k d x hs))
              (unifDist (Fin k → Bool))) (robpEval M)
            have hq1 := probEvent_nonneg (unifDist (Fin (2 ^ d * k) → Bool)) (robpEval M)
            have hq2 := probEvent_le_one (unifDist (Fin (2 ^ d * k) → Bool)) (robpEval M)
            exact abs_sub_le_iff.mpr ⟨by unfold robpProb at *; linarith, by unfold robpProb at *; linarith⟩
          · have hbf : badHs hs = false := Bool.eq_false_iff.mpr hbh
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_add]
            refine mul_le_mul_of_nonneg_left ?_ ((unifDist _).nonneg hs)
            have hdec : decide (∀ u : Fin W, l1Dist
                (mapDist (fun x => robpRunBlocks M u 0 (2 ^ d) k (by simp) (nisanBlocks k d x hs))
                  (unifDist (Fin k → Bool)))
                (mapDist (fun blks => robpRunBlocks M u 0 (2 ^ d) k (by simp) blks)
                  (unifDist (Fin (2 ^ d) → Fin k → Bool))) ≤
                ((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α) = true := by
              dsimp only [badHs] at hbf; simpa using hbf
            have hgood := of_decide_eq_true hdec
            have htv : tvDist (mapDist (fun x => robpRunBlocks M M.start 0 (2 ^ d) k (by simp)
                  (nisanBlocks k d x hs)) (unifDist (Fin k → Bool)))
                (mapDist (fun blks => robpRunBlocks M M.start 0 (2 ^ d) k (by simp) blks)
                  (unifDist (Fin (2 ^ d) → Fin k → Bool))) ≤
                ((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α := by
              unfold tvDist
              have hl := hgood M.start
              have hnn : 0 ≤ l1Dist (mapDist (fun x => robpRunBlocks M M.start 0 (2 ^ d) k (by simp)
                  (nisanBlocks k d x hs)) (unifDist (Fin k → Bool)))
                (mapDist (fun blks => robpRunBlocks M M.start 0 (2 ^ d) k (by simp) blks)
                  (unifDist (Fin (2 ^ d) → Fin k → Bool))) := by
                unfold l1Dist; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
              linarith
            rw [heval_mat, heval_mat, hrun_eq_gen hs, hrun_eq_unif]
            exact le_trans (abs_probEvent_sub_le_tvDist _ _ M.acc) htv
    _ = probEvent (unifDist (Fin d → ToeplitzSeed k k)) badHs +
          (∑ hs, if badHs hs = false then (unifDist (Fin d → ToeplitzSeed k k)).p hs else 0) *
            (((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun hs _ => by split_ifs <;> ring
    _ ≤ ((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) +
          1 * (((2 ^ d - 1 : Nat) : ℚ) * (W : ℚ) ^ 2 * α) := by
          refine add_le_add htop (mul_le_mul_of_nonneg_right ?_ (by positivity))
          calc
            ∑ hs, (if badHs hs = false then (unifDist (Fin d → ToeplitzSeed k k)).p hs else 0)
                ≤ ∑ hs, (unifDist (Fin d → ToeplitzSeed k k)).p hs :=
                  Finset.sum_le_sum fun hs _ => by split_ifs; exact le_rfl; exact (unifDist _).nonneg hs
            _ = 1 := (unifDist _).sum_one
    _ = _ := by ring

/-- Concrete `O((S + d + e) * d)`-seed parameterization of `nisanPRG` fooling width-`2 ^ S`
length-`2 ^ d` ROBPs within `1 / 2 ^ e`. -/
theorem nisanPRG_explicit_param (S d e : Nat) :
    let k : Nat := 7 * S + 3 * d + 3 * e + 8
    nisanSeedLen k d = (7 * S + 3 * d + 3 * e + 8) * (1 + 3 * d) ∧
    robpFools (2 ^ S) (2 ^ d)
      (fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
        (nisanPRG k d seed))
      ((1 : ℚ) / (2 : ℚ) ^ e) := by
  intro k
  refine ⟨by dsimp only [nisanSeedLen, toeplitzSeedLen, k]; ring, ?_⟩
  let α : ℚ := (1 : ℚ) / (2 : ℚ) ^ (2 * S + d + e + 2)
  have hα : 0 < α := by dsimp [α]; positivity
  have hf := robpFools_takePrefix (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
    (nisanPRG_fools_robp (W := 2 ^ S) (d := d) (k := k) hα)
  have h2d1 : ((2 ^ d - 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ d := by
    have : (2 ^ d - 1 : Nat) ≤ 2 ^ d := Nat.sub_le _ _
    exact_mod_cast this
  have hterm1 : ((2 ^ d - 1 : Nat) : ℚ) * ((2 ^ S : Nat) : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) ≤
      (1 : ℚ) / (2 * (2 : ℚ) ^ e) := by
    have hden_eq : α ^ 2 * (2 : ℚ) ^ k = (2 : ℚ) ^ (3 * S + d + e + 4) := by
      let mExp : Nat := 2 * S + d + e + 2
      have hα_eq : α = ((2 : ℚ) ^ mExp)⁻¹ := one_div _
      have hk_split : k = 2 * mExp + (3 * S + d + e + 4) := by
        dsimp only [k, mExp]; ring
      rw [hα_eq, inv_pow, ← pow_mul, mul_comm mExp 2, hk_split, pow_add]
      have hpos : (2 : ℚ) ^ (2 * mExp) ≠ 0 := by positivity
      field_simp [hpos]
    have hW3 : ((2 ^ S : Nat) : ℚ) ^ 3 = (2 : ℚ) ^ (3 * S) := by
      push_cast; rw [← pow_mul, Nat.mul_comm]
    rw [hden_eq, hW3]
    calc
      ((2 ^ d - 1 : Nat) : ℚ) * (2 : ℚ) ^ (3 * S) / (2 : ℚ) ^ (3 * S + d + e + 4)
          ≤ (2 : ℚ) ^ d * (2 : ℚ) ^ (3 * S) / (2 : ℚ) ^ (3 * S + d + e + 4) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right h2d1 (by positivity)
      _ = (2 : ℚ) ^ (3 * S + d) / ((2 : ℚ) ^ (3 * S + d) * (2 : ℚ) ^ (e + 4)) := by
            rw [← pow_add, Nat.add_comm d (3 * S), ← pow_add, show 3 * S + d + (e + 4) =
              3 * S + d + e + 4 by omega]
      _ = (1 : ℚ) / (2 : ℚ) ^ (e + 4) := by
            have hnz : (2 : ℚ) ^ (3 * S + d) ≠ 0 := by positivity
            field_simp [hnz]
      _ ≤ (1 : ℚ) / (2 * (2 : ℚ) ^ e) := by
            rw [pow_add, show (2 : ℚ) ^ 4 = 16 by norm_num]
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hpe : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
            linarith
  have hterm2 : ((2 ^ d - 1 : Nat) : ℚ) * ((2 ^ S : Nat) : ℚ) ^ 2 * α ≤
      (1 : ℚ) / (2 * (2 : ℚ) ^ e) := by
    have hW2 : ((2 ^ S : Nat) : ℚ) ^ 2 = (2 : ℚ) ^ (2 * S) := by
      push_cast; rw [← pow_mul, Nat.mul_comm]
    rw [hW2]
    dsimp only [α]
    calc
      ((2 ^ d - 1 : Nat) : ℚ) * (2 : ℚ) ^ (2 * S) * ((1 : ℚ) / (2 : ℚ) ^ (2 * S + d + e + 2))
          ≤ (2 : ℚ) ^ d * (2 : ℚ) ^ (2 * S) / (2 : ℚ) ^ (2 * S + d + e + 2) := by
            rw [← mul_div_assoc, mul_one]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right h2d1 (by positivity)
      _ = (2 : ℚ) ^ (2 * S + d) / ((2 : ℚ) ^ (2 * S + d) * (2 : ℚ) ^ (e + 2)) := by
            rw [← pow_add, Nat.add_comm d (2 * S), ← pow_add, show 2 * S + d + (e + 2) =
              2 * S + d + e + 2 by omega]
      _ = (1 : ℚ) / (2 : ℚ) ^ (e + 2) := by
            have hnz : (2 : ℚ) ^ (2 * S + d) ≠ 0 := by positivity
            field_simp [hnz]
      _ ≤ (1 : ℚ) / (2 * (2 : ℚ) ^ e) := by
            rw [pow_add, show (2 : ℚ) ^ 2 = 4 by norm_num]
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hpe : (0 : ℚ) < (2 : ℚ) ^ e := by positivity
            linarith
  intro M
  have hfM := hf M
  have hsum : ((2 ^ d - 1 : Nat) : ℚ) * ((2 ^ S : Nat) : ℚ) ^ 3 / (α ^ 2 * (2 : ℚ) ^ k) +
      ((2 ^ d - 1 : Nat) : ℚ) * ((2 ^ S : Nat) : ℚ) ^ 2 * α ≤ (1 : ℚ) / (2 : ℚ) ^ e := by
    have hadd := add_le_add hterm1 hterm2
    have heq : (1 : ℚ) / (2 * (2 : ℚ) ^ e) + (1 : ℚ) / (2 * (2 : ℚ) ^ e) = (1 : ℚ) / (2 : ℚ) ^ e := by
      have hpe : (2 : ℚ) ^ e ≠ 0 := by positivity
      field_simp [hpe]; ring
    linarith
  exact le_trans hfM hsum

end Nisan1992AndNZ1996

/-! ## Section 3B: Nisan–Zuckerman (`1996`) `O(S) → S^c` Polynomial-Stretch PRG -/

section NZPolyStretch

private theorem lt_pow_succ_log2 (a : Nat) : a < 2 ^ (Nat.log2 a + 1) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
      by_cases h2 : a < 2
      · cases a with
        | zero => decide
        | succ a' =>
            have ha' : a' = 0 := by omega
            subst ha'
            decide
      · rw [Nat.log2_def]
        simp only [show 2 ≤ a by omega, ↓reduceIte]
        have hsub := ih (a / 2) (by omega)
        rw [Nat.pow_succ]
        omega

private theorem log2_le_of_lt_pow {m k : Nat} (hlt : m < 2 ^ (k + 1)) : Nat.log2 m ≤ k := by
  by_contra hgt
  have hm0 : m ≠ 0 := by
    intro hm
    subst hm
    simp at hgt
  have hge : k + 1 ≤ Nat.log2 m := by omega
  have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by decide) hge
  have h2 := Nat.log2_self_le hm0
  omega

private theorem const_mul_pow_le_two_pow_aux {C k D b x : Nat} (hD : 8 * k + 4 ≤ D)
    (hDx : D * x ≤ b) (hb : b ≤ D * (x + 1)) (hC : C ≤ x) (h2D : 2 * D ≤ x) :
    C * b ^ k ≤ 2 ^ (b / 4) := by
  have hb_le_x2 : b ≤ x ^ 2 := calc
    b ≤ D * (x + 1) := hb
    _ ≤ D * (2 * x) := Nat.mul_le_mul_left D (by omega)
    _ = (2 * D) * x := by ring
    _ ≤ x * x := Nat.mul_le_mul_right x h2D
    _ = x ^ 2 := (sq x).symm
  have hCbk : C * b ^ k ≤ (2 ^ x) ^ (2 * k + 1) := calc
    C * b ^ k ≤ x * (x ^ 2) ^ k := Nat.mul_le_mul hC (Nat.pow_le_pow_left hb_le_x2 k)
    _ = x ^ (2 * k + 1) := by rw [← Nat.pow_mul]; ring
    _ ≤ (2 ^ x) ^ (2 * k + 1) :=
      Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) (2 * k + 1)
  have hexp : (2 * k + 1) * x ≤ b / 4 := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_
    calc
      (2 * k + 1) * x * 4 = (8 * k + 4) * x := by ring
      _ ≤ D * x := Nat.mul_le_mul_right x hD
      _ ≤ b := hDx
  calc
    C * b ^ k ≤ (2 ^ x) ^ (2 * k + 1) := hCbk
    _ = 2 ^ ((2 * k + 1) * x) := by rw [← Nat.pow_mul, Nat.mul_comm x (2 * k + 1)]
    _ ≤ 2 ^ (b / 4) := Nat.pow_le_pow_right (by decide) hexp

private theorem exists_const_mul_pow_le_two_pow_div (C k : Nat) :
    ∃ B₀ : Nat, ∀ b : Nat, B₀ ≤ b → C * b ^ k ≤ 2 ^ (b / 4) := by
  refine ⟨(16 * (k + 2)) * (C + 2 * (16 * (k + 2)) + 1), fun b hb => ?_⟩
  have hDpos : 0 < 16 * (k + 2) := by omega
  have hDx : (16 * (k + 2)) * (b / (16 * (k + 2))) ≤ b := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self b _
  have hb_lt : b ≤ (16 * (k + 2)) * (b / (16 * (k + 2)) + 1) := by
    have hdm := Nat.div_add_mod b (16 * (k + 2))
    have hmod := Nat.mod_lt b hDpos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hx_ge : C + 2 * (16 * (k + 2)) + 1 ≤ b / (16 * (k + 2)) :=
    (Nat.le_div_iff_mul_le hDpos).mpr (by rw [Nat.mul_comm]; exact hb)
  have hD_le : 8 * k + 4 ≤ 16 * (k + 2) := by omega
  have hC_le : C ≤ b / (16 * (k + 2)) :=
    le_trans (le_trans (Nat.le_add_right C _) (Nat.le_add_right _ 1)) hx_ge
  have h2D_le : 2 * (16 * (k + 2)) ≤ b / (16 * (k + 2)) :=
    le_trans (le_trans (Nat.le_add_left _ C) (Nat.le_add_right _ 1)) hx_ge
  exact const_mul_pow_le_two_pow_aux hD_le hDx hb_lt hC_le h2D_le

private theorem u_sq_bounds {S : Nat} (hS : 1 ≤ S) :
    S < (Nat.sqrt S + 1) ^ 2 ∧ (Nat.sqrt S + 1) ^ 2 ≤ 4 * S := by
  have hlt := Nat.lt_succ_sqrt S
  have hle := Nat.sqrt_le S
  have hsq1 : 1 ≤ Nat.sqrt S := by
    by_contra h0
    have hz : Nat.sqrt S = 0 := by omega
    rw [hz] at hlt
    omega
  refine ⟨by rw [sq]; exact hlt, ?_⟩
  have h2 : Nat.sqrt S + 1 ≤ 2 * Nat.sqrt S := by omega
  calc
    (Nat.sqrt S + 1) ^ 2 ≤ (2 * Nat.sqrt S) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 4 * (Nat.sqrt S * Nat.sqrt S) := by ring
    _ ≤ 4 * S := Nat.mul_le_mul_left 4 hle

private theorem two_pow_b_le {S : Nat} (hS : 1 ≤ S) :
    2 ^ (Nat.log2 (S + 2) + 1) ≤ 4 * (Nat.sqrt S + 1) ^ 2 := by
  have h1 : 2 ^ Nat.log2 (S + 2) ≤ S + 2 := Nat.log2_self_le (by omega)
  have hu := (u_sq_bounds hS).1
  have hu2 : 4 ≤ (Nat.sqrt S + 1) ^ 2 := by
    have : 2 ≤ Nat.sqrt S + 1 := by
      have : 1 ≤ Nat.sqrt S := by
        by_contra h0
        have hz : Nat.sqrt S = 0 := by omega
        have := (u_sq_bounds hS).1
        rw [hz] at this
        omega
      omega
    nlinarith
  rw [Nat.pow_succ, Nat.mul_comm]
  omega

private theorem exists_S0_const_mul_b_pow_le_u (C k : Nat) :
    ∃ S₀ : Nat, 1 ≤ S₀ ∧
      ∀ S : Nat, S₀ ≤ S → C * (Nat.log2 (S + 2) + 1) ^ k ≤ Nat.sqrt S + 1 := by
  obtain ⟨B₀, hB₀⟩ := exists_const_mul_pow_le_two_pow_div (4 * C ^ 2) (2 * k)
  refine ⟨2 ^ B₀ + 1, Nat.le_add_left 1 _, fun S hS => ?_⟩
  have hS1 : 1 ≤ S := le_trans (Nat.le_add_left 1 _) hS
  let b : Nat := Nat.log2 (S + 2) + 1
  have hb_lt : S + 2 < 2 ^ b := lt_pow_succ_log2 (S + 2)
  have hBb : B₀ ≤ b := by
    by_contra hgt
    have hpow : 2 ^ b ≤ 2 ^ B₀ := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_ge hgt)
    have hlt2 : S + 2 < 2 ^ B₀ := lt_of_lt_of_le hb_lt hpow
    have hle2 : 2 ^ B₀ ≤ S + 2 := le_trans (Nat.le_add_right _ 1) (le_trans hS (Nat.le_add_right S 2))
    exact Nat.not_lt_of_ge hle2 hlt2
  have hdiv : (4 * C ^ 2) * b ^ (2 * k) ≤ 2 ^ (b / 4) := hB₀ b hBb
  have h2b : 2 ^ (b / 4) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.div_le_self b 4)
  have h4u : 2 ^ b ≤ 4 * (Nat.sqrt S + 1) ^ 2 := two_pow_b_le hS1
  have hsq : 4 * (C * b ^ k) ^ 2 ≤ 4 * (Nat.sqrt S + 1) ^ 2 := by
    calc
      4 * (C * b ^ k) ^ 2 = (4 * C ^ 2) * b ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
      _ ≤ 2 ^ (b / 4) := hdiv
      _ ≤ 2 ^ b := h2b
      _ ≤ 4 * (Nat.sqrt S + 1) ^ 2 := h4u
  have hsq' : (C * b ^ k) ^ 2 ≤ (Nat.sqrt S + 1) ^ 2 := Nat.le_of_mul_le_mul_left hsq (by decide)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq'

private theorem exists_S0_const_mul_u_pow_le_two_pow_div (C k : Nat) :
    ∃ S₀ : Nat, 1 ≤ S₀ ∧
      ∀ S : Nat, S₀ ≤ S → C * (Nat.sqrt S + 1) ^ k ≤ 2 ^ ((Nat.sqrt S + 1) / 4) := by
  obtain ⟨U₀, hU₀⟩ := exists_const_mul_pow_le_two_pow_div C k
  refine ⟨U₀ ^ 2 + 1, Nat.le_add_left 1 _, fun S hS => ?_⟩
  have hu : U₀ ≤ Nat.sqrt S + 1 := by
    have h1 := Nat.lt_succ_sqrt S
    have h2 : U₀ ^ 2 < (Nat.sqrt S + 1) ^ 2 :=
      lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) hS)
        (by rw [sq, ← Nat.succ_eq_add_one]; exact le_of_lt h1)
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (le_of_lt h2)
  exact hU₀ (Nat.sqrt S + 1) hu

/-- Bertrand's postulate prime selector returning a prime `p` with `t < p ≤ 2 * t` for `0 < t`. -/
noncomputable def nzStagePrime (t : Nat) : Nat :=
  if ht : 0 < t then
    Classical.choose (Nat.exists_prime_lt_and_le_two_mul t (Nat.ne_of_gt ht))
  else 2

/-- Correctness of `nzStagePrime`: for `0 < t`, `nzStagePrime t` is prime in `(t, 2 * t]`. -/
theorem nzStagePrime_spec {t : Nat} (ht : 0 < t) :
    Nat.Prime (nzStagePrime t) ∧ t < nzStagePrime t ∧ nzStagePrime t ≤ 2 * t := by
  dsimp only [nzStagePrime]
  simp only [ht, ↓reduceDIte]
  exact Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul t (Nat.ne_of_gt ht))

/-- Block and source scale `u = Nat.sqrt S + 1` for a single Nisan–Zuckerman stage at space `S`. -/
def nzStageU (S : Nat) : Nat := Nat.sqrt S + 1

/-- Bin count `t = 8 * u` for a single Nisan–Zuckerman stage at space `S`. -/
def nzStageT (S : Nat) : Nat := 8 * nzStageU S

/-- Field prime `p ∈ (2 * t, 4 * t]` for a single Nisan–Zuckerman stage at space `S`. -/
noncomputable def nzStageP (S : Nat) : Nat := nzStagePrime (2 * nzStageT S)

/-- Bit-precision `kp` per `ZMod p` polynomial coefficient in a single stage. -/
def nzStageKp (S E : Nat) : Nat :=
  Nat.log2 (4 * nzStageT S) + 1 + (E + 4) * (Nat.log2 (S + 2) + 1)

/-- Half the moment degree `rMom` (`2 * rMom`-wise independence) for error exponent `E`. -/
def nzStageRMom (E : Nat) : Nat := 2 * (4 * E + 10)

/-- Seed length of one algebraic block-extraction step inside a stage. -/
def nzStageStepSeed (S E : Nat) : Nat :=
  nzBitStepSeedLen (nzStageKp S E) (nzStageRMom E) (nzStageU S) (nzStageT S) (nzStageU S)

/-- Number of recycled extraction steps `K = max 1 (S / stepSeed)` per stage. -/
def nzStageK (S E : Nat) : Nat := max 1 (S / nzStageStepSeed S E)

/-- Total seed length `t * p + K * stepSeed` of single stage `nzStage S E`. -/
noncomputable def nzStageSeedLen (S E : Nat) : Nat :=
  nzBitPRGSeedLen (nzStageP S) (nzStageKp S E) (nzStageRMom E)
    (nzStageU S) (nzStageT S) (nzStageU S) (nzStageK S E)

/-- Total output length `K * u ^ 2` of single stage `nzStage S E`. -/
def nzStageOutLen (S E : Nat) : Nat := nzStageK S E * (nzStageU S * nzStageU S)

private theorem nzStageP_spec (S : Nat) :
    Nat.Prime (nzStageP S) ∧ 2 * nzStageT S < nzStageP S ∧ nzStageP S ≤ 4 * nzStageT S := by
  have ht2 : 0 < 2 * nzStageT S := by dsimp [nzStageT, nzStageU]; omega
  have h := nzStagePrime_spec ht2
  exact ⟨h.1, h.2.1, le_trans h.2.2 (by rw [← Nat.mul_assoc])⟩

/-- Single-stage Nisan–Zuckerman block-source recycling PRG at target space `S` and error exponent `E`. -/
noncomputable def nzStage (S E : Nat) (seed : Fin (nzStageSeedLen S E) → Bool) :
    Fin (nzStageOutLen S E) → Bool :=
  nzBitRecyclingPRG (kp := nzStageKp S E) (rMom := nzStageRMom E)
    (r := nzStageU S) (t := nzStageT S) (m₀ := nzStageU S) (K := nzStageK S E)
    (nzStageP_spec S).1.pos seed

private theorem rat_mul3_le {K S u A B : ℚ} (hK0 : 0 ≤ K) (hKS : K ≤ S) (hu0 : 0 ≤ u)
    (hu2S : u ≤ 2 * S) (hA0 : 0 ≤ A) (hAB : A ≤ B) :
    K * (u * A) ≤ S * ((2 * S) * B) := by
  have hS0 : 0 ≤ S := le_trans hK0 hKS
  have hB0 : 0 ≤ B := le_trans hA0 hAB
  calc
    K * (u * A) ≤ K * (u * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB hu0) hK0
    _ ≤ K * ((2 * S) * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2S hB0) hK0
    _ ≤ S * ((2 * S) * B) := mul_le_mul_of_nonneg_right hKS (by positivity)

private theorem nzStage_err_sum_le {S E u t p kp K b L rMom kSub kMin : Nat}
    (hS1 : 1 ≤ S) (hS131 : 131072 + 32 * rMom ≤ S) (hu_sq1 : S < u ^ 2)
    (hu_lt_2S : u ≤ 2 * S) (ht_def : t = 8 * u) (hp_hi : p ≤ 4 * t) (htp_le : t * p ≤ 1024 * S)
    (hb_exp : S ≤ 2 ^ b) (hkp_eq : kp = Nat.log2 (4 * t) + 1 + (E + 4) * b) (hK_le_S : K ≤ S)
    (hkMin_eq : kMin = kSub + u * t + 2 * E * b + 4 * S) (hrMom_eq : rMom = 2 * (4 * E + 10))
    (hL_eq : L = 11 * ((2 * E + 7) * b + 1)) (hAnat_sq : (16 * rMom ^ 2 * L ^ 2) ^ 2 ≤ u)
    (hSexp : 16 * u ^ (2 * E + 4) ≤ 2 ^ (u / 4)) :
    let γ : ℚ := (1 : ℚ) / (16 * (S : ℚ) ^ (E + 2))
    let δ₁ : ℚ := (1 : ℚ) / (2 : ℚ) ^ (2 * S)
    let δ₂ : ℚ := (1 : ℚ) / (2 : ℚ) ^ (kMin - (kSub + u * t))
    (K : ℚ) * ((u : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp))) +
      (K : ℚ) * (δ₁ + (u : ℚ) * nzBlockStepErr p rMom t u L γ δ₂) ≤
    (1 : ℚ) / (S : ℚ) ^ E := by
  intro γ δ₁ δ₂
  have hexp_u : 16 * (S : ℚ) ^ (E + 2) ≤ (2 : ℚ) ^ (u / 4) := by
    have hSE : S ^ (E + 2) ≤ u ^ (2 * E + 4) := calc
      S ^ (E + 2) ≤ (u ^ 2) ^ (E + 2) := Nat.pow_le_pow_left (le_of_lt hu_sq1) (E + 2)
      _ = u ^ (2 * (E + 2)) := (Nat.pow_mul u 2 (E + 2)).symm
      _ = u ^ (2 * E + 4) := by rw [Nat.mul_add]
    exact_mod_cast le_trans (Nat.mul_le_mul_left 16 hSE) hSexp
  have h2u4_le_2S : (2 : ℚ) ^ (u / 4) ≤ (2 : ℚ) ^ (2 * S) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2u4_le_u2 : (2 : ℚ) ^ (u / 4) ≤ (2 : ℚ) ^ (u / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hSq_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS1
  have hKq : (K : ℚ) ≤ (S : ℚ) := by exact_mod_cast hK_le_S
  have hK0q : (0 : ℚ) ≤ (K : ℚ) := by exact_mod_cast (Nat.zero_le K)
  have huq : (u : ℚ) ≤ 2 * (S : ℚ) := by exact_mod_cast hu_lt_2S
  have hu0q : (0 : ℚ) ≤ (u : ℚ) := by exact_mod_cast (Nat.zero_le u)
  have hterm_kp : (K : ℚ) * ((u : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp))) ≤
      (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
    have hp_lt_pow : p < 2 ^ (Nat.log2 (4 * t) + 1) := lt_of_le_of_lt hp_hi (lt_pow_succ_log2 (4 * t))
    have hpow_kp : (p : ℚ) * (2 : ℚ) ^ ((E + 4) * b) ≤ (2 : ℚ) ^ kp := by
      have hk_nat : p * 2 ^ ((E + 4) * b) ≤ 2 ^ kp := by
        rw [hkp_eq, Nat.pow_add]; exact Nat.mul_le_mul_right _ (le_of_lt hp_lt_pow)
      exact_mod_cast hk_nat
    have hSb_pow : (S : ℚ) ^ (E + 4) ≤ (2 : ℚ) ^ ((E + 4) * b) := by
      have : S ^ (E + 4) ≤ (2 ^ b) ^ (E + 4) := Nat.pow_le_pow_left hb_exp (E + 4)
      rw [← Nat.pow_mul, Nat.mul_comm b (E + 4)] at this; exact_mod_cast this
    have hp_div : (p : ℚ) / (2 : ℚ) ^ kp ≤ (1 : ℚ) / (S : ℚ) ^ (E + 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (p : ℚ) * (S : ℚ) ^ (E + 4) ≤ (p : ℚ) * (2 : ℚ) ^ ((E + 4) * b) :=
            mul_le_mul_of_nonneg_left hSb_pow (by positivity)
        _ ≤ 1 * (2 : ℚ) ^ kp := by linarith
    have hrMom_le : 32 * (rMom : ℚ) ≤ (S : ℚ) ^ 2 := by
      have h1 : 32 * rMom ≤ S := by omega
      have h2 : S ≤ S ^ 2 := calc
        S = S * 1 := (Nat.mul_one S).symm
        _ ≤ S * S := Nat.mul_le_mul_left S hS1
        _ = S ^ 2 := (sq S).symm
      have h4 : ((32 * rMom : Nat) : ℚ) ≤ ((S ^ 2 : Nat) : ℚ) := by exact_mod_cast le_trans h1 h2
      push_cast at h4; exact h4
    have hprod := rat_mul3_le hK0q hKq hu0q huq (A := (2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp))
      (B := (2 * rMom : ℚ) * ((1 : ℚ) / (S : ℚ) ^ (E + 4)))
      (by positivity) (mul_le_mul_of_nonneg_left hp_div (by positivity))
    calc (K : ℚ) * ((u : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp)))
          ≤ (S : ℚ) * ((2 * (S : ℚ)) * ((2 * rMom : ℚ) * ((1 : ℚ) / (S : ℚ) ^ (E + 4)))) := hprod
      _ = 4 * (rMom : ℚ) / (S : ℚ) ^ (E + 2) := by
            rw [show (S : ℚ) ^ (E + 4) = (S : ℚ) ^ 2 * (S : ℚ) ^ (E + 2) by rw [← pow_add]; congr 1; ring]
            have hS0 : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos
            field_simp [hS0]; ring
      _ ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h4 : 4 * (rMom : ℚ) * (8 * (S : ℚ) ^ E) = (32 * (rMom : ℚ)) * (S : ℚ) ^ E := by ring
            have hSE2 : 1 * (S : ℚ) ^ (E + 2) = (S : ℚ) ^ 2 * (S : ℚ) ^ E := by
              rw [one_mul, ← pow_add, show E + 2 = 2 + E by omega]
            rw [h4, hSE2]; exact mul_le_mul_of_nonneg_right hrMom_le (by positivity)
  have hterm_δ₁ : (K : ℚ) * δ₁ ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
    dsimp only [δ₁]
    have hden : 8 * (S : ℚ) ^ (E + 1) ≤ (2 : ℚ) ^ (2 * S) := by
      have h1 : (S : ℚ) ^ (E + 1) ≤ (S : ℚ) ^ (E + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast hS1) (by omega)
      have h8 : 8 * (S : ℚ) ^ (E + 1) ≤ 16 * (S : ℚ) ^ (E + 2) := calc
        8 * (S : ℚ) ^ (E + 1) ≤ 8 * (S : ℚ) ^ (E + 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 16 * (S : ℚ) ^ (E + 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact le_trans h8 (le_trans hexp_u h2u4_le_2S)
    calc (K : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (2 * S)) ≤ (S : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (2 * S)) :=
          mul_le_mul_of_nonneg_right hKq (by positivity)
      _ = (S : ℚ) / (2 : ℚ) ^ (2 * S) := by ring
      _ ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity),
            show (S : ℚ) * (8 * (S : ℚ) ^ E) = 8 * (S : ℚ) ^ (E + 1) by rw [pow_succ]; ring, one_mul]
          exact hden
  have hterm_δ₂ : (K : ℚ) * ((u : ℚ) * δ₂) ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
    have hle_exp : 2 * S ≤ kMin - (kSub + u * t) := by rw [hkMin_eq]; omega
    have hδ₂_le : δ₂ ≤ (1 : ℚ) / (2 : ℚ) ^ (2 * S) := by
      dsimp only [δ₂]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hle_exp)
    calc (K : ℚ) * ((u : ℚ) * δ₂) ≤ (S : ℚ) * ((2 * (S : ℚ)) * ((1 : ℚ) / (2 : ℚ) ^ (2 * S))) :=
          rat_mul3_le hK0q hKq hu0q huq (by positivity) hδ₂_le
      _ = (2 * (S : ℚ) ^ 2) / (2 : ℚ) ^ (2 * S) := by ring
      _ ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity),
            show 2 * (S : ℚ) ^ 2 * (8 * (S : ℚ) ^ E) = 16 * (S : ℚ) ^ (E + 2) by rw [pow_add]; ring, one_mul]
          exact le_trans hexp_u h2u4_le_2S
  have hterm_γ : (K : ℚ) * ((u : ℚ) * γ) ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
    dsimp only [γ]
    calc (K : ℚ) * ((u : ℚ) * ((1 : ℚ) / (16 * (S : ℚ) ^ (E + 2))))
          ≤ (S : ℚ) * ((2 * (S : ℚ)) * ((1 : ℚ) / (16 * (S : ℚ) ^ (E + 2)))) :=
            rat_mul3_le hK0q hKq hu0q huq (by positivity) le_rfl
      _ = (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
          rw [show (S : ℚ) ^ (E + 2) = (S : ℚ) ^ 2 * (S : ℚ) ^ E by rw [pow_add]; ring]
          have hS0 : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos; field_simp [hS0]; ring
  have hterm_half : (K : ℚ) * ((u : ℚ) * (((1 : ℚ) / 2) ^ (u / 2))) ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
    rw [one_div, inv_pow, ← one_div]
    calc (K : ℚ) * ((u : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (u / 2)))
          ≤ (S : ℚ) * ((2 * (S : ℚ)) * ((1 : ℚ) / (2 : ℚ) ^ (u / 2))) :=
            rat_mul3_le hK0q hKq hu0q huq (by positivity) le_rfl
      _ = (2 * (S : ℚ) ^ 2) / (2 : ℚ) ^ (u / 2) := by ring
      _ ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity),
            show 2 * (S : ℚ) ^ 2 * (8 * (S : ℚ) ^ E) = 16 * (S : ℚ) ^ (E + 2) by rw [pow_add]; ring, one_mul]
          exact le_trans hexp_u h2u4_le_u2
  have hterm_L : (K : ℚ) * ((u : ℚ) * (((t * p : ℚ) * dyadicRho ^ L) / γ)) ≤
      (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
    have hrho_pow : dyadicRho ^ L ≤ (1 : ℚ) / (2 * (S : ℚ) ^ (2 * E + 7)) := by
      have h11 : dyadicRho ^ L = (dyadicRho ^ 11) ^ ((2 * E + 7) * b + 1) := by rw [hL_eq, ← pow_mul]
      rw [h11]
      have hpow2 : (dyadicRho ^ 11) ^ ((2 * E + 7) * b + 1) ≤ ((1 : ℚ) / 2) ^ ((2 * E + 7) * b + 1) :=
        pow_le_pow_left₀ (by dsimp [dyadicRho]; positivity) dyadicRho_half_le _
      have hSE7 : 2 * (S : ℚ) ^ (2 * E + 7) ≤ (2 : ℚ) ^ ((2 * E + 7) * b + 1) := by
        have hnat : 2 * S ^ (2 * E + 7) ≤ 2 ^ ((2 * E + 7) * b + 1) := by
          rw [Nat.pow_succ 2, Nat.mul_comm _ 2, Nat.mul_comm (2 * E + 7) b, Nat.pow_mul]
          exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hb_exp (2 * E + 7))
        exact_mod_cast hnat
      calc (dyadicRho ^ 11) ^ ((2 * E + 7) * b + 1) ≤ ((1 : ℚ) / 2) ^ ((2 * E + 7) * b + 1) := hpow2
        _ = (1 : ℚ) / (2 : ℚ) ^ ((2 * E + 7) * b + 1) := by rw [one_div, inv_pow, one_div]
        _ ≤ (1 : ℚ) / (2 * (S : ℚ) ^ (2 * E + 7)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hSE7
    have htpq : (t * p : ℚ) ≤ 1024 * (S : ℚ) := by exact_mod_cast htp_le
    have hS131q : (131072 : ℚ) ≤ (S : ℚ) := by exact_mod_cast (by omega : 131072 ≤ S)
    have hdiv_γ : ∀ a : ℚ, a / γ = a * (16 * (S : ℚ) ^ (E + 2)) := fun a => by
      dsimp [γ]; rw [div_eq_mul_inv, one_div, inv_inv]
    rw [hdiv_γ]
    have hrho_nn : 0 ≤ dyadicRho ^ L := by dsimp [dyadicRho]; positivity
    have hL_in : (t * p : ℚ) * dyadicRho ^ L * (16 * (S : ℚ) ^ (E + 2)) ≤
        (1024 * (S : ℚ)) * ((1 : ℚ) / (2 * (S : ℚ) ^ (2 * E + 7))) * (16 * (S : ℚ) ^ (E + 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul htpq hrho_pow hrho_nn (by positivity)) (by positivity)
    have hL_nn : 0 ≤ (t * p : ℚ) * dyadicRho ^ L * (16 * (S : ℚ) ^ (E + 2)) :=
      mul_nonneg (mul_nonneg (by positivity) hrho_nn) (by positivity)
    calc (K : ℚ) * ((u : ℚ) * ((t * p : ℚ) * dyadicRho ^ L * (16 * (S : ℚ) ^ (E + 2))))
          ≤ (S : ℚ) * ((2 * (S : ℚ)) * ((1024 * (S : ℚ)) *
              ((1 : ℚ) / (2 * (S : ℚ) ^ (2 * E + 7))) * (16 * (S : ℚ) ^ (E + 2)))) :=
            rat_mul3_le hK0q hKq hu0q huq hL_nn hL_in
      _ = (16384 : ℚ) / ((S : ℚ) ^ 2 * (S : ℚ) ^ E) := by
            rw [show (2 * E + 7 : Nat) = (E + 5) + (E + 2) by omega, pow_add,
              show (E + 5 : Nat) = 3 + 2 + E by omega, pow_add, pow_add]
            have hS0 : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos; field_simp [hS0]; ring
      _ ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity),
              show (16384 : ℚ) * (8 * (S : ℚ) ^ E) = 131072 * (S : ℚ) ^ E by ring, one_mul]
            have hS2 : (131072 : ℚ) ≤ (S : ℚ) ^ 2 := calc
              (131072 : ℚ) ≤ (S : ℚ) := hS131q
              _ = (S : ℚ) * 1 := (mul_one _).symm
              _ ≤ (S : ℚ) * (S : ℚ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hS1) (by positivity)
              _ = (S : ℚ) ^ 2 := (sq _).symm
            exact mul_le_mul_of_nonneg_right hS2 (by positivity)
  have hterm_mom : (K : ℚ) * ((u : ℚ) * (subsampleMomErr rMom L t / γ)) ≤
      (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
    let Anat : Nat := 16 * rMom ^ 2 * L ^ 2
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => by rw [hu0] at hu_sq1; simp at hu_sq1
    have hsub_le : subsampleMomErr rMom L t ≤ (1 : ℚ) / (S : ℚ) ^ (2 * E + 5) := by
      dsimp only [subsampleMomErr]
      have hbase_le : (16 : ℚ) * (rMom : ℚ) ^ 2 * (L : ℚ) ^ 2 / ((121 : ℚ) * (t : ℚ)) ≤
          (Anat : ℚ) / (u : ℚ) := by
        have heq : (16 : ℚ) * (rMom : ℚ) ^ 2 * (L : ℚ) ^ 2 = (Anat : ℚ) := by dsimp [Anat]; push_cast; ring
        rw [heq]; refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hu_pos) ?_
        have : u ≤ 121 * t := by rw [ht_def]; omega
        exact_mod_cast this
      have hpow_r := pow_le_pow_left₀ (by positivity) hbase_le rMom
      have hsq_u : ((Anat : ℚ) / (u : ℚ)) ^ 2 ≤ (1 : ℚ) / (u : ℚ) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by exact_mod_cast hu_pos)]
        have h1 : (Anat : ℚ) ^ 2 ≤ (u : ℚ) := by exact_mod_cast hAnat_sq
        calc (Anat : ℚ) ^ 2 * (u : ℚ) ≤ (u : ℚ) * (u : ℚ) :=
              mul_le_mul_of_nonneg_right h1 (by exact_mod_cast Nat.zero_le u)
          _ = 1 * (u : ℚ) ^ 2 := by ring
      have hpow_u : ((Anat : ℚ) / (u : ℚ)) ^ rMom ≤ (1 : ℚ) / (u : ℚ) ^ (4 * E + 10) := by
        rw [hrMom_eq, pow_mul]
        calc (((Anat : ℚ) / (u : ℚ)) ^ 2) ^ (4 * E + 10) ≤ ((1 : ℚ) / (u : ℚ)) ^ (4 * E + 10) :=
              pow_le_pow_left₀ (by positivity) hsq_u (4 * E + 10)
          _ = (1 : ℚ) / (u : ℚ) ^ (4 * E + 10) := by rw [one_div, inv_pow, one_div]
      have hu_S : (S : ℚ) ^ (2 * E + 5) ≤ (u : ℚ) ^ (4 * E + 10) := by
        have hnat : S ^ (2 * E + 5) ≤ u ^ (4 * E + 10) := calc
          S ^ (2 * E + 5) ≤ (u ^ 2) ^ (2 * E + 5) := Nat.pow_le_pow_left (le_of_lt hu_sq1) _
          _ = u ^ (2 * (2 * E + 5)) := (Nat.pow_mul u 2 _).symm
          _ = u ^ (4 * E + 10) := by congr 1; ring
        exact_mod_cast hnat
      exact le_trans (le_trans hpow_r hpow_u) (div_le_div_of_nonneg_left (by norm_num) (by positivity) hu_S)
    have hdiv_γ : ∀ a : ℚ, a / γ = a * (16 * (S : ℚ) ^ (E + 2)) := fun a => by
      dsimp [γ]; rw [div_eq_mul_inv, one_div, inv_inv]
    rw [hdiv_γ]
    have hS256 : (256 : ℚ) ≤ (S : ℚ) := by exact_mod_cast (by omega : 256 ≤ S)
    have hmom_nn : 0 ≤ subsampleMomErr rMom L t := by dsimp [subsampleMomErr]; positivity
    calc (K : ℚ) * ((u : ℚ) * (subsampleMomErr rMom L t * (16 * (S : ℚ) ^ (E + 2))))
          ≤ (S : ℚ) * ((2 * (S : ℚ)) * (((1 : ℚ) / (S : ℚ) ^ (2 * E + 5)) * (16 * (S : ℚ) ^ (E + 2)))) :=
            rat_mul3_le hK0q hKq hu0q huq (mul_nonneg hmom_nn (by positivity))
              (mul_le_mul_of_nonneg_right hsub_le (by positivity))
      _ = (32 : ℚ) / ((S : ℚ) * (S : ℚ) ^ E) := by
            rw [show (2 * E + 5 : Nat) = 1 + (E + 2) + (E + 2) by omega, pow_add, pow_add, pow_one,
              show (E + 2 : Nat) = 2 + E by omega, pow_add]
            have hS0 : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos; field_simp [hS0]; ring
      _ ≤ (1 : ℚ) / (8 * (S : ℚ) ^ E) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity),
              show (32 : ℚ) * (8 * (S : ℚ) ^ E) = 256 * (S : ℚ) ^ E by ring, one_mul]
            exact mul_le_mul_of_nonneg_right hS256 (by positivity)
  have hsplit_step :
      (K : ℚ) * (δ₁ + (u : ℚ) * nzBlockStepErr p rMom t u L γ δ₂) =
      (K : ℚ) * δ₁ + (K : ℚ) * ((u : ℚ) * δ₂) + (K : ℚ) * ((u : ℚ) * (((t * p : ℚ) * dyadicRho ^ L) / γ)) +
        (K : ℚ) * ((u : ℚ) * (subsampleMomErr rMom L t / γ)) + (K : ℚ) * ((u : ℚ) * γ) +
        (K : ℚ) * ((u : ℚ) * (((1 : ℚ) / 2) ^ (u / 2))) := by
    dsimp only [nzBlockStepErr]; rw [add_div]; ring
  rw [hsplit_step]
  have h78 : 7 * ((1 : ℚ) / (8 * (S : ℚ) ^ E)) ≤ (1 : ℚ) / (S : ℚ) ^ E := by
    have hSE0 : (S : ℚ) ^ E ≠ 0 := by positivity
    field_simp [hSE0]; linarith
  linarith

/-- **Single-Stage Nisan–Zuckerman Theorem (`nzStage_spec`):**
for any error exponent `E ≥ 1`, there exists threshold `S₀ ≥ 1` such that for all `S ≥ S₀`,
`nzStage S E` uses seed length `≤ 1025 * S`, achieves `S < u^2` and `S ≤ K^4` (`K ≤ S`),
and fools every width-`2 ^ S` ROBP of length `nzStageOutLen S E` within `1 / S ^ E`. -/
theorem nzStage_spec (E : Nat) (hE : 1 ≤ E) :
    ∃ S₀ : Nat, 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
      1 ≤ nzStageSeedLen S E ∧
      nzStageSeedLen S E ≤ 1025 * S ∧
      S < nzStageU S * nzStageU S ∧
      S ≤ (nzStageK S E) ^ 4 ∧
      nzStageK S E ≤ S ∧
      robpFools (2 ^ S) (nzStageOutLen S E) (nzStage S E) ((1 : ℚ) / (S : ℚ) ^ E) := by
  let rMom : Nat := nzStageRMom E
  let Cstep : Nat := 10 + 2 * rMom * (E + 12)
  let CL : Nat := 11 * (2 * E + 8)
  let Cmom : Nat := 16 * rMom ^ 2 * CL ^ 2
  obtain ⟨S_bE, hSbE1, hSbE⟩ := exists_S0_const_mul_b_pow_le_u (4 * E) 1
  obtain ⟨S_step, hSstep1, hSstep⟩ := exists_S0_const_mul_b_pow_le_u (32 * Cstep ^ 2) 2
  obtain ⟨S_mom, hSmom1, hSmom⟩ := exists_S0_const_mul_b_pow_le_u (Cmom ^ 2) 4
  obtain ⟨S_exp, hSexp1, hSexp⟩ := exists_S0_const_mul_u_pow_le_two_pow_div 16 (2 * E + 4)
  let S₀ : Nat := max (max (max S_bE S_step) (max S_mom S_exp)) (131072 + 32 * rMom)
  refine ⟨S₀, by omega, fun S hS => ?_⟩
  have hS1 : 1 ≤ S := by omega
  have hS131 : 131072 + 32 * rMom ≤ S := by omega
  let u : Nat := nzStageU S
  let t : Nat := nzStageT S
  let p : Nat := nzStageP S
  let kp : Nat := nzStageKp S E
  let K : Nat := nzStageK S E
  let b : Nat := Nat.log2 (S + 2) + 1
  let L : Nat := 11 * ((2 * E + 7) * b + 1)
  have hu_sq : S < u ^ 2 ∧ u ^ 2 ≤ 4 * S := u_sq_bounds hS1
  have hu_lt_2S : u ≤ 2 * S := by
    have hsq_le : Nat.sqrt S ≤ S := Nat.sqrt_le_self S
    dsimp [u, nzStageU]; omega
  have ht_def : t = 8 * u := rfl
  have hp_spec := nzStageP_spec S
  have hprime : p.Prime := hp_spec.1
  have hp_lo : 2 * t < p := hp_spec.2.1
  have hp_hi : p ≤ 4 * t := hp_spec.2.2
  have htp_gt : 128 * u ^ 2 + 16 ≤ t * p := by
    have hu2 : 2 ≤ u := by
      dsimp [u, nzStageU]
      have hsq1 : 1 ≤ Nat.sqrt S := by
        by_contra h0
        have hz : Nat.sqrt S = 0 := by omega
        have := hu_sq.1; dsimp [u, nzStageU] at this; rw [hz] at this; omega
      omega
    have h1 : t * (2 * t + 1) ≤ t * p := Nat.mul_le_mul_left t hp_lo
    rw [ht_def] at h1 ⊢
    calc
      128 * u ^ 2 + 16 ≤ 128 * u ^ 2 + 8 * u := by omega
      _ = 8 * u * (2 * (8 * u) + 1) := by ring
      _ ≤ 8 * u * p := h1
  have htp_le : t * p ≤ 1024 * S := by
    have h1 : t * p ≤ t * (4 * t) := Nat.mul_le_mul_left t hp_hi
    rw [ht_def] at h1 ⊢
    calc
      8 * u * p ≤ 8 * u * (4 * (8 * u)) := h1
      _ = 256 * u ^ 2 := by ring
      _ ≤ 256 * (4 * S) := Nat.mul_le_mul_left 256 hu_sq.2
      _ = 1024 * S := by ring
  have hb_pos : 1 ≤ b := by omega
  have hS_lt_2b : S + 2 < 2 ^ b := lt_pow_succ_log2 (S + 2)
  have hb_exp : S ≤ 2 ^ b := le_trans (Nat.le_add_right S 2) (le_of_lt hS_lt_2b)
  have h4t_lt : Nat.log2 (4 * t) + 1 ≤ 8 * b := by
    have hS_lt : S < 2 ^ b := lt_of_le_of_lt (Nat.le_add_right S 2) hS_lt_2b
    have h4t_pow : 4 * t < 2 ^ (6 + b + 1) := by
      calc
        4 * t = 32 * u := by rw [ht_def]; ring
        _ ≤ 64 * S := by omega
        _ < 64 * 2 ^ b := Nat.mul_lt_mul_of_pos_left hS_lt (by decide)
        _ = 2 ^ (6 + b) := by rw [Nat.pow_add]; ring
        _ ≤ 2 ^ (6 + b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlog := log2_le_of_lt_pow h4t_pow
    omega
  have hkp_le : kp ≤ (E + 12) * b := by
    dsimp [kp, nzStageKp]
    change Nat.log2 (4 * t) + 1 + (E + 4) * b ≤ (E + 12) * b
    calc
      Nat.log2 (4 * t) + 1 + (E + 4) * b ≤ 8 * b + (E + 4) * b := Nat.add_le_add_right h4t_lt _
      _ = (E + 12) * b := by ring
  let D₀ : Nat := 10 + 2 * rMom * kp
  have hD0_le : D₀ ≤ Cstep * b := by
    dsimp [D₀, Cstep]
    have hmul : 2 * rMom * kp ≤ 2 * rMom * ((E + 12) * b) := Nat.mul_le_mul_left _ hkp_le
    calc
      10 + 2 * rMom * kp ≤ 10 * b + 2 * rMom * ((E + 12) * b) := by nlinarith
      _ = (10 + 2 * rMom * (E + 12)) * b := by ring
  have hstep_eq : nzStageStepSeed S E = u * D₀ := by
    dsimp [nzStageStepSeed, nzBitStepSeedLen, toeplitzSeedLen, D₀, rMom, u, t, kp, nzStageT]
    ring
  have h32D : 32 * D₀ ^ 2 ≤ u := by
    have hb2 : S_step ≤ S := by omega
    have hpow := hSstep S hb2
    change 32 * Cstep ^ 2 * b ^ 2 ≤ u at hpow
    have hD2 : D₀ ^ 2 ≤ Cstep ^ 2 * b ^ 2 := by
      have := Nat.pow_le_pow_left hD0_le 2
      rwa [Nat.mul_pow] at this
    exact le_trans (Nat.mul_le_mul_left 32 hD2) (by rw [Nat.mul_assoc] at hpow; exact hpow)
  have hstep_pos : 1 ≤ nzStageStepSeed S E := by
    rw [hstep_eq]
    have hu1 : 1 ≤ u := by omega
    have hd1 : 1 ≤ D₀ := by dsimp [D₀]; omega
    exact Nat.mul_pos hu1 hd1
  have hstep_le_S : nzStageStepSeed S E ≤ S := by
    have h4D : 4 * D₀ ≤ u := by
      have hu1 : 1 ≤ u := Nat.le_add_left 1 _
      have hsq4 : (4 * D₀) ^ 2 ≤ u ^ 2 := calc
        (4 * D₀) ^ 2 = 16 * D₀ ^ 2 := by ring
        _ ≤ 32 * D₀ ^ 2 := by omega
        _ ≤ u := h32D
        _ = u * 1 := (Nat.mul_one u).symm
        _ ≤ u * u := Nat.mul_le_mul_left u hu1
        _ = u ^ 2 := (sq u).symm
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq4
    have h4step : 4 * (u * D₀) ≤ 4 * S := calc
      4 * (u * D₀) = u * (4 * D₀) := by ring
      _ ≤ u * u := Nat.mul_le_mul_left u h4D
      _ = u ^ 2 := (sq u).symm
      _ ≤ 4 * S := hu_sq.2
    rw [hstep_eq]
    omega
  have hK_div : 1 ≤ S / nzStageStepSeed S E := (Nat.le_div_iff_mul_le hstep_pos).mpr (by simpa using hstep_le_S)
  have hK_eq : K = S / nzStageStepSeed S E := by
    dsimp [K, nzStageK]
    exact Nat.max_eq_right hK_div
  have hK_le_S : K ≤ S := by rw [hK_eq]; exact Nat.div_le_self S _
  have hK_pos : 1 ≤ K := by omega
  have hK_step_le : K * nzStageStepSeed S E ≤ S := by
    rw [hK_eq]
    exact Nat.div_mul_le_self S _
  have hseed_pos : 1 ≤ nzStageSeedLen S E := by
    dsimp [nzStageSeedLen, nzBitPRGSeedLen]
    change 1 ≤ t * p + K * nzStageStepSeed S E
    have htp1 : 1 ≤ t * p := Nat.mul_pos (by dsimp [t, u, nzStageT, nzStageU]; omega) hprime.pos
    exact le_trans htp1 (Nat.le_add_right _ _)
  have hseed_le : nzStageSeedLen S E ≤ 1025 * S := by
    dsimp [nzStageSeedLen, nzBitPRGSeedLen]
    change t * p + K * nzStageStepSeed S E ≤ 1025 * S
    omega
  have hS_lt_K4 : S < K ^ 4 := by
    have hlt_mul : S < (K + 1) * nzStageStepSeed S E := Nat.lt_mul_div_succ S hstep_pos |> fun h => by
      rwa [← hK_eq, Nat.mul_comm] at h
    have h2K : S < 2 * K * nzStageStepSeed S E := by
      have : K + 1 ≤ 2 * K := by omega
      have := Nat.mul_le_mul_right (nzStageStepSeed S E) this
      omega
    have hpow4 : S ^ 4 < (2 * K * nzStageStepSeed S E) ^ 4 := Nat.pow_lt_pow_left h2K (by norm_num)
    have h256D : 256 * D₀ ^ 4 ≤ S := by
      have h1024 : 1024 * D₀ ^ 4 ≤ u ^ 2 := by
        calc
          1024 * D₀ ^ 4 = (32 * D₀ ^ 2) ^ 2 := by ring
          _ ≤ u ^ 2 := Nat.pow_le_pow_left h32D 2
      have : 1024 * D₀ ^ 4 ≤ 4 * S := le_trans h1024 hu_sq.2
      omega
    have hu4 : u ^ 4 ≤ 16 * S ^ 2 := by
      calc
        u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ ≤ (4 * S) ^ 2 := Nat.pow_le_pow_left hu_sq.2 2
        _ = 16 * S ^ 2 := by ring
    have hrhs : (2 * K * nzStageStepSeed S E) ^ 4 ≤ K ^ 4 * S ^ 3 := by
      rw [hstep_eq]
      calc
        (2 * K * (u * D₀)) ^ 4 = K ^ 4 * u ^ 4 * (16 * D₀ ^ 4) := by ring
        _ ≤ K ^ 4 * (16 * S ^ 2) * (16 * D₀ ^ 4) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu4)
        _ = K ^ 4 * S ^ 2 * (256 * D₀ ^ 4) := by ring
        _ ≤ K ^ 4 * S ^ 2 * S := Nat.mul_le_mul_left _ h256D
        _ = K ^ 4 * S ^ 3 := by ring
    have hlt4 : S ^ 4 < K ^ 4 * S ^ 3 := lt_of_lt_of_le hpow4 hrhs
    have hS3 : 0 < S ^ 3 := Nat.pow_pos hS1
    by_contra hle
    have hK4_le : K ^ 4 ≤ S := by omega
    have : K ^ 4 * S ^ 3 ≤ S * S ^ 3 := Nat.mul_le_mul_right (S ^ 3) hK4_le
    rw [show S * S ^ 3 = S ^ 4 by ring] at this
    omega
  -- Now construct the `ROBP` fooling bound via `nzBitRecyclingPRG_fools_robp`.
  have : Fact p.Prime := ⟨hprime⟩
  let kSub : Nat := (5 * (t * p) + 7) / 8
  have h58 : 5 * (t * p) ≤ 8 * kSub := by
    have hdm := Nat.div_add_mod (5 * (t * p) + 7) 8
    have hmod := Nat.mod_lt (5 * (t * p) + 7) (by norm_num : 0 < 8)
    dsimp [kSub]
    omega
  have hkSub_le : 16 * kSub ≤ 10 * (t * p) + 14 := by
    have : 8 * kSub ≤ 5 * (t * p) + 7 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ 8
    omega
  let kMin : Nat := kSub + u * t + 2 * E * b + 4 * S
  have hkMargin : kSub + u * t ≤ kMin := by dsimp [kMin]; omega
  have h2Eb_le : 2 * E * b ≤ S := by
    have h1 := hSbE S (by omega)
    rw [pow_one] at h1
    have h2 : 4 * E * b ≤ 2 * S := le_trans h1 hu_lt_2S
    have hmul2 : 2 * (2 * E * b) = 4 * E * b := by ring
    omega
  have hkMin_margin : kMin + 3 * S ≤ t * p := by
    have h16rt : 16 * (u * t) + 16 ≤ t * p := by
      rw [ht_def]
      calc
        16 * (u * (8 * u)) + 16 = 128 * u ^ 2 + 16 := by ring
        _ ≤ 8 * u * p := by rw [← ht_def]; exact htp_gt
    have h128S : 128 * S + 144 ≤ t * p := by
      have : 128 * (S + 1) ≤ 128 * u ^ 2 := Nat.mul_le_mul_left 128 (Nat.succ_le_of_lt hu_sq.1)
      omega
    have hsum16 : 16 * (kMin + 3 * S) ≤ 16 * (t * p) := by
      calc
        16 * (kMin + 3 * S) = 16 * kSub + 16 * (u * t) + 16 * (2 * E * b + 7 * S) := by
          dsimp [kMin]; ring
        _ ≤ (10 * (t * p) + 14) + (t * p - 16) + 16 * (8 * S) := by omega
        _ ≤ 11 * (t * p) + 128 * S := by omega
        _ ≤ 12 * (t * p) := by omega
        _ ≤ 16 * (t * p) := by omega
    omega
  let γ : ℚ := (1 : ℚ) / (16 * (S : ℚ) ^ (E + 2))
  let δ₁ : ℚ := (1 : ℚ) / (2 : ℚ) ^ (2 * S)
  let δ₂ : ℚ := (1 : ℚ) / (2 : ℚ) ^ (kMin - (kSub + u * t))
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγhalf : γ ≤ 1 / 2 := by
    dsimp [γ]
    have hSq : (1 : ℚ) ≤ (S : ℚ) ^ (E + 2) := one_le_pow₀ (by exact_mod_cast hS1)
    have hden : (2 : ℚ) ≤ 16 * (S : ℚ) ^ (E + 2) := by linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  have hδ₁0 : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₂0 : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hWpow : ((2 ^ S : Nat) : ℚ) * (2 : ℚ) ^ kMin ≤ (2 : ℚ) ^ (t * p) * δ₁ := by
    have hle : (2 : ℚ) ^ (S + kMin + 2 * S) ≤ (2 : ℚ) ^ (t * p) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2S : (2 : ℚ) ^ (2 * S) ≠ 0 := by positivity
    rw [show ((2 ^ S : Nat) : ℚ) = (2 : ℚ) ^ S by push_cast; rfl, ← pow_add]
    dsimp only [δ₁]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    rwa [← pow_add]
  have hδ₂pow : ((1 : ℚ) / 2) ^ (kMin - (kSub + u * t)) ≤ δ₂ := by
    dsimp [δ₂]; rw [one_div, inv_pow, one_div]
  have hL_ge : 11 ≤ L := by dsimp [L]; omega
  have hηhalf : dyadicRho ^ L ≤ 1 / 2 := by
    have hpow : dyadicRho ^ L ≤ dyadicRho ^ 11 :=
      pow_le_pow_of_le_one (by dsimp [dyadicRho]; norm_num) (by dsimp [dyadicRho]; norm_num) hL_ge
    exact le_trans hpow dyadicRho_half_le
  have hbase := nzBitRecyclingPRG_fools_robp (p := p) (kp := kp) (rMom := rMom)
    (r := u) (t := t) (m₀ := u) (kMin := kMin) (kSub := kSub) (W := 2 ^ S) (K := K) (L := L)
    (by dsimp [rMom, nzStageRMom]; omega) (by omega) (by rw [ht_def]; omega)
    (by rw [ht_def]) (by omega) h58 hkMargin hγ0 hγhalf hδ₁0 hδ₂0 hWpow hδ₂pow hηhalf
  have hAnat_sq : (16 * rMom ^ 2 * L ^ 2) ^ 2 ≤ u := by
    have hL_le : L ≤ CL * b := calc
      11 * ((2 * E + 7) * b + 1) ≤ 11 * ((2 * E + 7) * b + b) :=
        Nat.mul_le_mul_left 11 (Nat.add_le_add_left hb_pos _)
      _ = 11 * (2 * E + 8) * b := by ring
    have h1 : 16 * rMom ^ 2 * L ^ 2 ≤ Cmom * b ^ 2 := calc
      16 * rMom ^ 2 * L ^ 2 ≤ 16 * rMom ^ 2 * (CL * b) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le 2)
      _ = (16 * rMom ^ 2 * CL ^ 2) * b ^ 2 := by ring
    have h2 : (16 * rMom ^ 2 * L ^ 2) ^ 2 ≤ Cmom ^ 2 * b ^ 4 := calc
      (16 * rMom ^ 2 * L ^ 2) ^ 2 ≤ (Cmom * b ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = Cmom ^ 2 * b ^ 4 := by ring
    exact le_trans h2 (hSmom S (by omega))
  have hSexp' := hSexp S (by omega)
  change 16 * u ^ (2 * E + 4) ≤ 2 ^ (u / 4) at hSexp'
  have herr_sum := nzStage_err_sum_le (kSub := kSub) (kMin := kMin)
    hS1 hS131 hu_sq.1 hu_lt_2S ht_def hp_hi htp_le hb_exp
    rfl hK_le_S rfl rfl rfl hAnat_sq hSexp'
  refine ⟨hseed_pos, hseed_le, by rw [← sq]; exact hu_sq.1, le_of_lt hS_lt_K4, hK_le_S, fun M => ?_⟩
  exact le_trans (hbase M) herr_sum

/-- Seed length of the `d`-level recursive Nisan–Zuckerman composition tower. -/
noncomputable def towerSeedLen : Nat → Nat → Nat → Nat
  | 0, E, S => nzStageSeedLen S E
  | d + 1, E, S => nzStageSeedLen (S + towerSeedLen d E S) E

/-- Output bit length of the `d`-level recursive Nisan–Zuckerman composition tower. -/
noncomputable def towerOutLen : Nat → Nat → Nat → Nat
  | 0, E, S => nzStageOutLen S E
  | d + 1, E, S =>
      let s₂ := towerSeedLen d E S
      (nzStageOutLen (S + s₂) E / s₂) * towerOutLen d E S

private theorem towerSeedLen_pos (d E : Nat) {S : Nat} (hS : 1 ≤ S) :
    1 ≤ towerSeedLen d E S := by
  induction d generalizing S with
  | zero =>
      dsimp [towerSeedLen, nzStageSeedLen, nzBitPRGSeedLen, nzStageT, nzStageU]
      have hp := (nzStageP_spec S).2.1
      nlinarith
  | succ d ih =>
      dsimp [towerSeedLen]
      have h1 : 1 ≤ S + towerSeedLen d E S := by omega
      dsimp [nzStageSeedLen, nzBitPRGSeedLen, nzStageT, nzStageU]
      have hp := (nzStageP_spec (S + towerSeedLen d E S)).2.1
      nlinarith

/-- Recursive `d`-level Nisan–Zuckerman constant-depth composition PRG mapping `towerSeedLen d E S`
seed bits to `towerOutLen d E S` pseudorandom bits. -/
noncomputable def nzTower : (d E S : Nat) →
    (Fin (towerSeedLen d E S) → Bool) → (Fin (towerOutLen d E S) → Bool)
  | 0, E, S, seed => nzStage S E seed
  | d + 1, E, S, seed =>
      let s₂ := towerSeedLen d E S
      let m₁ := nzStageOutLen (S + s₂) E
      let K₀ := m₁ / s₂
      let topBits := takePrefixBits (Nat.div_mul_le_self m₁ s₂) (nzStage (S + s₂) E seed)
      joinMulBits (fun j : Fin K₀ => nzTower d E S (splitMulBits topBits j))

/-- **Tower Composition Invariant (`nzTower_spec`):**
for `E ≥ 1` and `2 * d < E`, there exist constants `C, M, S₀ ≥ 1` depending only on `d, E`
such that for all `S ≥ S₀`, `towerSeedLen d E S ≤ C * S`, `(S ^ (d + 1)) ≤ (towerOutLen d E S) ^ 4`,
and `nzTower d E S` fools every width-`2 ^ S` ROBP of length `towerOutLen d E S` within `M / S ^ (E - 2 * d)`. -/
theorem nzTower_spec (E : Nat) (hE : 1 ≤ E) (d : Nat) (hd : 2 * d < E) :
    ∃ C M S₀ : Nat, 1 ≤ C ∧ 1 ≤ M ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
      towerSeedLen d E S ≤ C * S ∧
      S ^ (d + 1) ≤ (towerOutLen d E S) ^ 4 ∧
      robpFools (2 ^ S) (towerOutLen d E S) (nzTower d E S)
        ((M : ℚ) / (S : ℚ) ^ (E - 2 * d)) := by
  induction d with
  | zero =>
      obtain ⟨S₀, hS0, hst⟩ := nzStage_spec E hE
      refine ⟨1025, 1, S₀, by omega, by omega, hS0, fun S hS => ?_⟩
      obtain ⟨_, hsd, hu, hK4, _, hf⟩ := hst S hS
      have hOut : S ^ 1 ≤ (nzStageOutLen S E) ^ 4 := by
        have h1 : S ≤ nzStageOutLen S E := by
          dsimp [nzStageOutLen]
          have hK1 : 1 ≤ nzStageK S E := by dsimp [nzStageK]; exact le_max_left _ _
          calc S ≤ nzStageU S * nzStageU S := le_of_lt hu
            _ ≤ nzStageK S E * (nzStageU S * nzStageU S) := Nat.le_mul_of_pos_left _ hK1
        calc
          S ^ 1 = S := pow_one S
          _ ≤ nzStageOutLen S E := h1
          _ ≤ (nzStageOutLen S E) ^ 4 := Nat.le_self_pow (by decide) _
      exact ⟨hsd, hOut, hf⟩
  | succ d ih =>
      obtain ⟨C, M, S₀, hC, hM, hS0, hih⟩ := ih (by omega)
      obtain ⟨S_st, hSst1, hst⟩ := nzStage_spec E hE
      refine ⟨1025 * (C + 1), 1 + 4 * (C + 1) ^ 2 * M, max S₀ S_st,
        by omega, by omega, by omega, fun S hS => ?_⟩
      obtain ⟨hsd₂, hout₂, hf₂⟩ := hih S (le_trans (le_max_left _ _) hS)
      let s₂ := towerSeedLen d E S
      let S₁ := S + s₂
      have hS_pos : 1 ≤ S := by omega
      have hs₂_pos : 1 ≤ s₂ := towerSeedLen_pos d E hS_pos
      have hS₁_ge : S_st ≤ S₁ := by dsimp [S₁]; omega
      obtain ⟨_, hsd₁, hu₁, hK4₁, hKS₁, hf₁⟩ := hst S₁ hS₁_ge
      have hS₁_le : S₁ ≤ (C + 1) * S := by
        dsimp [S₁]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (C * S) S]
        exact Nat.add_le_add_left hsd₂ S
      have hs₁_le : towerSeedLen (d + 1) E S ≤ 1025 * (C + 1) * S := by
        dsimp [towerSeedLen]
        calc
          nzStageSeedLen (S + s₂) E ≤ 1025 * S₁ := hsd₁
          _ ≤ 1025 * ((C + 1) * S) := Nat.mul_le_mul_left 1025 hS₁_le
          _ = 1025 * (C + 1) * S := by ring
      let m₁ := nzStageOutLen S₁ E
      let K₀ := m₁ / s₂
      have hs₂_le_S₁ : s₂ ≤ S₁ := by dsimp [S₁]; omega
      have hK_stage_le_K0 : nzStageK S₁ E ≤ K₀ := by
        refine (Nat.le_div_iff_mul_le hs₂_pos).mpr ?_
        have h1 : nzStageK S₁ E * s₂ ≤ nzStageK S₁ E * S₁ := Nat.mul_le_mul_left _ hs₂_le_S₁
        have h2 : nzStageK S₁ E * S₁ ≤ m₁ := by
          dsimp [m₁, nzStageOutLen]
          exact Nat.mul_le_mul_left _ (le_of_lt hu₁)
        exact le_trans h1 h2
      have hS_le_K04 : S ≤ K₀ ^ 4 := by
        have h1 : S ≤ S₁ := by dsimp [S₁]; omega
        have h2 : S₁ ≤ (nzStageK S₁ E) ^ 4 := hK4₁
        have h3 : (nzStageK S₁ E) ^ 4 ≤ K₀ ^ 4 := Nat.pow_le_pow_left hK_stage_le_K0 4
        exact le_trans h1 (le_trans h2 h3)
      have hout_succ : S ^ (d + 2) ≤ (towerOutLen (d + 1) E S) ^ 4 := by
        change S ^ (d + 1 + 1) ≤ (K₀ * towerOutLen d E S) ^ 4
        rw [Nat.mul_pow, Nat.pow_succ, Nat.mul_comm (K₀ ^ 4)]
        exact Nat.mul_le_mul hout₂ hS_le_K04
      have hK0_le : K₀ ≤ 4 * (C + 1) ^ 2 * S ^ 2 := by
        have hm₁_le : m₁ ≤ 4 * S₁ ^ 2 := by
          dsimp [m₁, nzStageOutLen]
          have hu4 : nzStageU S₁ * nzStageU S₁ ≤ 4 * S₁ := by
            rw [← sq]; exact (u_sq_bounds (by omega)).2
          calc
            nzStageK S₁ E * (nzStageU S₁ * nzStageU S₁) ≤ S₁ * (4 * S₁) :=
              Nat.mul_le_mul hKS₁ hu4
            _ = 4 * S₁ ^ 2 := by ring
        calc
          K₀ = m₁ / s₂ := rfl
          _ ≤ m₁ := Nat.div_le_self m₁ s₂
          _ ≤ 4 * S₁ ^ 2 := hm₁_le
          _ ≤ 4 * ((C + 1) * S) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hS₁_le 2)
          _ = 4 * (C + 1) ^ 2 * S ^ 2 := by ring
      have htop_pref : robpFools (2 ^ S * 2 ^ s₂) (K₀ * s₂)
          (fun x => takePrefixBits (Nat.div_mul_le_self m₁ s₂) (nzStage S₁ E x))
          ((1 : ℚ) / (S₁ : ℚ) ^ E) := by
        have hW_eq : 2 ^ S * 2 ^ s₂ = 2 ^ S₁ := by rw [← Nat.pow_add]
        rw [hW_eq]
        exact robpFools_takePrefix (Nat.div_mul_le_self m₁ s₂) hf₁
      have hcomp := robp_compose_fooling_le (W := 2 ^ S) hs₂_pos
        (fun x => takePrefixBits (Nat.div_mul_le_self m₁ s₂) (nzStage S₁ E x))
        (nzTower d E S) htop_pref hf₂
      have herr_le : (1 : ℚ) / (S₁ : ℚ) ^ E + (K₀ : ℚ) * ((M : ℚ) / (S : ℚ) ^ (E - 2 * d)) ≤
          ((1 + 4 * (C + 1) ^ 2 * M : Nat) : ℚ) / (S : ℚ) ^ (E - 2 * (d + 1)) := by
        have hSq_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
        have hS_le_S1 : (S : ℚ) ≤ (S₁ : ℚ) := by exact_mod_cast (by dsimp [S₁]; omega : S ≤ S₁)
        have ht1 : (1 : ℚ) / (S₁ : ℚ) ^ E ≤ (1 : ℚ) / (S : ℚ) ^ (E - 2 * (d + 1)) := by
          have h1 : (S : ℚ) ^ (E - 2 * (d + 1)) ≤ (S : ℚ) ^ E :=
            pow_le_pow_right₀ (by exact_mod_cast hS_pos) (by omega)
          have h2 : (S : ℚ) ^ E ≤ (S₁ : ℚ) ^ E := pow_le_pow_left₀ (le_of_lt hSq_pos) hS_le_S1 E
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_trans h1 h2)
        have ht2 : (K₀ : ℚ) * ((M : ℚ) / (S : ℚ) ^ (E - 2 * d)) ≤
            ((4 * (C + 1) ^ 2 * M : Nat) : ℚ) / (S : ℚ) ^ (E - 2 * (d + 1)) := by
          have hK0q : (K₀ : ℚ) ≤ (4 * (C + 1) ^ 2 : ℚ) * (S : ℚ) ^ 2 := by exact_mod_cast hK0_le
          have hpow_split : E - 2 * d = (E - 2 * (d + 1)) + 2 := by omega
          have hmul : (K₀ : ℚ) * ((M : ℚ) / (S : ℚ) ^ (E - 2 * d)) ≤
              ((4 * (C + 1) ^ 2 : ℚ) * (S : ℚ) ^ 2) * ((M : ℚ) / (S : ℚ) ^ (E - 2 * d)) :=
            mul_le_mul_of_nonneg_right hK0q (by positivity)
          have heq : ((4 * (C + 1) ^ 2 : ℚ) * (S : ℚ) ^ 2) * ((M : ℚ) / (S : ℚ) ^ (E - 2 * d)) =
              ((4 * (C + 1) ^ 2 * M : Nat) : ℚ) / (S : ℚ) ^ (E - 2 * (d + 1)) := by
            rw [hpow_split, pow_add]
            have hS0' : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos
            push_cast
            field_simp [hS0']
          exact le_trans hmul (le_of_eq heq)
        have hadd := add_le_add ht1 ht2
        have hrhs : (1 : ℚ) / (S : ℚ) ^ (E - 2 * (d + 1)) +
            ((4 * (C + 1) ^ 2 * M : Nat) : ℚ) / (S : ℚ) ^ (E - 2 * (d + 1)) =
            ((1 + 4 * (C + 1) ^ 2 * M : Nat) : ℚ) / (S : ℚ) ^ (E - 2 * (d + 1)) := by
          push_cast; ring
        rwa [hrhs] at hadd
      refine ⟨hs₁_le, hout_succ, fun Mprog => le_trans (hcomp Mprog) herr_le⟩

/-- Seed bit length `nzPRGSeedLen c S` of the Nisan–Zuckerman polynomial-stretch PRG for
exponent `c` and space parameter `S`. -/
noncomputable def nzPRGSeedLen (c S : Nat) : Nat := towerSeedLen (4 * c) (9 * c + 2) S

/-- **Nisan–Zuckerman (`1996`) `O(S) → S ^ c` Polynomial-Stretch Space-Bounded PRG (`nzPRG`):**
maps `nzPRGSeedLen c S = O_c(S)` uniform bits to `S ^ c` pseudorandom bits via constant-depth
`4 * c` composition of `nzStage`. -/
noncomputable def nzPRG (c S : Nat) (seed : Fin (nzPRGSeedLen c S) → Bool) : Fin (S ^ c) → Bool :=
  let out := nzTower (4 * c) (9 * c + 2) S seed
  fun i => if hi : i.1 < towerOutLen (4 * c) (9 * c + 2) S then out ⟨i.1, hi⟩ else false

/-- **Nisan–Zuckerman (`1996`) Linear-Randomness Polynomial-Stretch ROBP Fooling Theorem
(`nzPRG_poly_stretch`):**
for every `c ≥ 1`, there exist constants `C, S₀ ≥ 1` such that for every space bound `S ≥ S₀`,
`nzPRG c S` uses `nzPRGSeedLen c S ≤ C * S` seed bits and fools every width-`2 ^ S` ROBP of
length `S ^ c` within error `≤ 1 / S ^ c`. -/
theorem nzPRG_poly_stretch (c : Nat) (hc : 1 ≤ c) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
      nzPRGSeedLen c S ≤ C * S ∧
      robpFools (2 ^ S) (S ^ c) (nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c) := by
  have hd : 2 * (4 * c) < 9 * c + 2 := by omega
  obtain ⟨C, M, S₀, hC, hM, hS0, htower⟩ := nzTower_spec (9 * c + 2) (by omega) (4 * c) hd
  refine ⟨C, max S₀ M, hC, by omega, fun S hS => ?_⟩
  obtain ⟨hsd, hout, hf⟩ := htower S (le_trans (le_max_left _ _) hS)
  have hMS : M ≤ S := le_trans (le_max_right _ _) hS
  have hout_ge : S ^ c ≤ towerOutLen (4 * c) (9 * c + 2) S := by
    have h4 : (S ^ c) ^ 4 ≤ (towerOutLen (4 * c) (9 * c + 2) S) ^ 4 := by
      have h1 : (S ^ c) ^ 4 ≤ S ^ (4 * c + 1) := by
        rw [← Nat.pow_mul, Nat.mul_comm c 4]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans h1 hout
    by_contra hlt
    have hgt : towerOutLen (4 * c) (9 * c + 2) S < S ^ c := by omega
    have : (towerOutLen (4 * c) (9 * c + 2) S) ^ 4 < (S ^ c) ^ 4 :=
      Nat.pow_lt_pow_left hgt (by norm_num)
    omega
  have heq : (fun seed => takePrefixBits hout_ge (nzTower (4 * c) (9 * c + 2) S seed)) =
      nzPRG c S := by
    funext seed i
    dsimp only [takePrefixBits, nzPRG]
    have hi : i.1 < towerOutLen (4 * c) (9 * c + 2) S := lt_of_lt_of_le i.isLt hout_ge
    simp [hi]
  have hf_pref := robpFools_takePrefix hout_ge hf
  rw [heq] at hf_pref
  have herr : (M : ℚ) / (S : ℚ) ^ (9 * c + 2 - 2 * (4 * c)) ≤ (1 : ℚ) / (S : ℚ) ^ c := by
    have hexp : 9 * c + 2 - 2 * (4 * c) = c + 2 := by omega
    rw [hexp, pow_add]
    have hSq : (0 : ℚ) < (S : ℚ) := by exact_mod_cast (by omega : 0 < S)
    have hS0' : (S : ℚ) ≠ 0 := ne_of_gt hSq
    have hMSq : (M : ℚ) ≤ (S : ℚ) := by exact_mod_cast hMS
    have hS2 : (M : ℚ) ≤ (S : ℚ) ^ 2 := by
      have hS1 : (1 : ℚ) ≤ (S : ℚ) := by exact_mod_cast (by omega : 1 ≤ S)
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm ((S : ℚ) ^ c) ((S : ℚ) ^ 2)]
    exact mul_le_mul_of_nonneg_right hS2 (by positivity)
  exact ⟨hsd, fun Mprog => le_trans (hf_pref Mprog) herr⟩

end NZPolyStretch

/-! ## Section 4: Space-Bounded Derandomization (`BPTISP`, `BPL`, `RL`, & Nisan vs. Savitch) -/

section SpaceBoundedDerandomization

/-- Finite randomized space-`S` branching-program computation consuming `R` coin flips across a
state space of size `2 ^ S` (identical to `ROBP (2 ^ S) R`). -/
abbrev RandSpaceStepMachine (S R : Nat) := ROBP (2 ^ S) R

/-- Bounded-error (`2/3` vs. `1/3`) acceptance specification for a `RandSpaceStepMachine`. -/
def HasBoundedError {S R : Nat} (M : RandSpaceStepMachine S R) (b : Bool) : Prop :=
  if b then (2 : ℚ) / 3 ≤ robpProb M (unifDist (Fin R → Bool))
  else robpProb M (unifDist (Fin R → Bool)) ≤ (1 : ℚ) / 3

/-- One-sided-error (`1/2` vs. `0`) `RL`-style acceptance specification for `RandSpaceStepMachine`. -/
def HasOneSidedError {S R : Nat} (M : RandSpaceStepMachine S R) (b : Bool) : Prop :=
  if b then (1 : ℚ) / 2 ≤ robpProb M (unifDist (Fin R → Bool))
  else robpProb M (unifDist (Fin R → Bool)) = 0

/-- A generator `G` simulates `M` on target answer `b` if the pushforward acceptance probability is
strictly separated around `1/2` (`> 1/2` when `b = true`, `< 1/2` when `b = false`). -/
def SimulatesWithPRG {Seed : Type} [Fintype Seed] [Nonempty Seed] {S R : Nat}
    (G : Seed → (Fin R → Bool)) (M : RandSpaceStepMachine S R) (b : Bool) : Prop :=
  if b then (1 : ℚ) / 2 < robpProb M (mapDist G (unifDist Seed))
  else robpProb M (mapDist G (unifDist Seed)) < (1 : ℚ) / 2

/-- Deterministic exhaustive majority decider over all `2 ^ seedLen` PRG seeds. -/
noncomputable def detEnumPRG {seedLen R S : Nat} (G : (Fin seedLen → Bool) → (Fin R → Bool))
    (M : RandSpaceStepMachine S R) : Bool :=
  decide ((2 : ℚ) ^ seedLen / 2 <
    ∑ s : Fin seedLen → Bool, if robpEval M (G s) = true then (1 : ℚ) else 0)

/-- Exact equivalence between `detEnumPRG G M = true` and `(1/2 : ℚ) < robpProb M (mapDist G U)`. -/
theorem detEnumPRG_eq_true_iff {seedLen R S : Nat}
    (G : (Fin seedLen → Bool) → (Fin R → Bool)) (M : RandSpaceStepMachine S R) :
    detEnumPRG G M = true ↔
      (1 : ℚ) / 2 < robpProb M (mapDist G (unifDist (Fin seedLen → Bool))) := by
  have hprob : robpProb M (mapDist G (unifDist (Fin seedLen → Bool))) =
      (∑ s : Fin seedLen → Bool, if robpEval M (G s) = true then (1 : ℚ) else 0) /
        (2 : ℚ) ^ seedLen := by
    rw [robpProb, probEvent_mapDist]
    unfold probEvent unifDist
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    split_ifs <;> ring
  dsimp only [detEnumPRG]
  rw [decide_eq_true_eq, hprob]
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ seedLen := by positivity
  rw [lt_div_iff₀ h2pos, show (1 : ℚ) / 2 * (2 : ℚ) ^ seedLen = (2 : ℚ) ^ seedLen / 2 by ring]

/-- Any bounded-error `ROBP` fooled within `ε < 1/6` is simulated strictly around `1/2` and decided
exactly by `detEnumPRG`. -/
theorem boundedError_of_robpFools {seedLen R S : Nat}
    (G : (Fin seedLen → Bool) → (Fin R → Bool)) {ε : ℚ} (hε : ε < (1 : ℚ) / 6)
    (hFool : robpFools (2 ^ S) R G ε) (M : RandSpaceStepMachine S R) (b : Bool)
    (hErr : HasBoundedError M b) :
    SimulatesWithPRG G M b ∧ detEnumPRG G M = b := by
  have hM := abs_sub_lt_iff.mp (lt_of_le_of_lt (hFool M) hε)
  cases b
  · simp only [HasBoundedError, Bool.false_eq_true, ↓reduceIte] at hErr
    have hlt : robpProb M (mapDist G (unifDist (Fin seedLen → Bool))) < (1 : ℚ) / 2 := by
      linarith [hM.1]
    have hf : detEnumPRG G M = false := Bool.eq_false_iff.mpr fun h => by
      have hgt := (detEnumPRG_eq_true_iff G M).mp h
      linarith
    exact ⟨by simpa [SimulatesWithPRG] using hlt, hf⟩
  · simp only [HasBoundedError, ↓reduceIte] at hErr
    have hgt : (1 : ℚ) / 2 < robpProb M (mapDist G (unifDist (Fin seedLen → Bool))) := by
      linarith [hM.2]
    exact ⟨by simpa [SimulatesWithPRG] using hgt, (detEnumPRG_eq_true_iff G M).mpr hgt⟩

/-- **Nisan–Zuckerman (`1996`) `BPTISP(S^c, S)` Linear-Randomness Simulation
(`bptisp_linear_randomness_sim`):**
for every `c ≥ 1`, there exist `C, S₀ ≥ 1` such that for every `S ≥ S₀`, every bounded-error
space-`S`, time-`(S ^ c)` computation `M` is simulated in `≤ C * S` random bits by `nzPRG c S`. -/
theorem bptisp_linear_randomness_sim (c : Nat) (hc : 1 ≤ c) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
      nzPRGSeedLen c S ≤ C * S ∧
      ∀ (M : RandSpaceStepMachine S (S ^ c)) (b : Bool),
        HasBoundedError M b →
        SimulatesWithPRG (nzPRG c S) M b ∧ detEnumPRG (nzPRG c S) M = b := by
  obtain ⟨C, S₀, hC, hS0, hnz⟩ := nzPRG_poly_stretch c hc
  refine ⟨C, max S₀ 7, hC, by omega, fun S hS => ?_⟩
  obtain ⟨hsd, hFool⟩ := hnz S (le_trans (le_max_left _ _) hS)
  have hε : (1 : ℚ) / (S : ℚ) ^ c < (1 : ℚ) / 6 := by
    have h7 : (7 : Nat) ≤ S := le_trans (le_max_right _ _) hS
    have hSc : (7 : ℚ) ≤ (S : ℚ) ^ c := by
      have h1 : 7 ≤ S ^ c := le_trans h7 (Nat.le_self_pow (by omega) S)
      exact_mod_cast h1
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  exact ⟨hsd, fun M b hErr => boundedError_of_robpFools (nzPRG c S) hε hFool M b hErr⟩

/-- **Nisan–Zuckerman (`1996`) One-Sided-Error (`RL` / `BPTISP`) Simulation
(`rl_linear_randomness_sim`):**
for `c ≥ 1` and `S ≥ max S₀ 12`, `nzPRG c S` uses `≤ C * S` random bits and preserves a gap
`≥ 5/12` vs `≤ 1/12` on every one-sided-error (`1/2` vs `0`) computation `M`. -/
theorem rl_linear_randomness_sim (c : Nat) (hc : 1 ≤ c) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
      nzPRGSeedLen c S ≤ C * S ∧
      ∀ (M : RandSpaceStepMachine S (S ^ c)) (b : Bool),
        HasOneSidedError M b →
        if b then (5 : ℚ) / 12 ≤ robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool)))
        else robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool))) ≤ (1 : ℚ) / 12 := by
  obtain ⟨C, S₀, hC, hS0, hnz⟩ := nzPRG_poly_stretch c hc
  refine ⟨C, max S₀ 12, hC, by omega, fun S hS => ?_⟩
  obtain ⟨hsd, hFool⟩ := hnz S (le_trans (le_max_left _ _) hS)
  have h12 : (1 : ℚ) / (S : ℚ) ^ c ≤ (1 : ℚ) / 12 := by
    have hSc : (12 : ℚ) ≤ (S : ℚ) ^ c := by
      have : 12 ≤ S ^ c := le_trans (le_trans (le_max_right _ _) hS) (Nat.le_self_pow (by omega) S)
      exact_mod_cast this
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hSc
  refine ⟨hsd, fun M b hOne => ?_⟩
  have hM := abs_sub_le_iff.mp (le_trans (hFool M) h12)
  cases b
  · simp only [HasOneSidedError, Bool.false_eq_true, ↓reduceIte] at hOne ⊢
    linarith [hM.1]
  · simp only [HasOneSidedError, ↓reduceIte] at hOne ⊢
    linarith [hM.2]

/-- Uniform input-length family of space-`S n`, random-bit-`R n` machines deciding `L`. -/
structure UniformSpaceRandFamily (S R : Nat → Nat) (L : List Bool → Bool) where
  -- Per-input `ROBP` transition graph `M_x` of width `2 ^ S |x|` and length `R |x|`.
  machine : (n : Nat) → (Fin n → Bool) → RandSpaceStepMachine (S n) (R n)
  -- Bounded-error acceptance guarantee matching `L` on every fixed-length input.
  correct : ∀ (n : Nat) (x : Fin n → Bool),
    HasBoundedError (machine n x) (L ((List.finRange n).map x))

/-- Uniform `BPTISP` linear-randomness consequence: if `R n ≤ (S n) ^ c` and `S n ≥ S₀(c)`,
every uniform family `F : UniformSpaceRandFamily S R L` is decided via `nzPRG c (S n)` using
`≤ C * S n` random bits (`O(S)` randomness). -/
theorem uniform_bptisp_linear_randomness {S R : Nat → Nat} {L : List Bool → Bool}
    (c : Nat) (hc : 1 ≤ c) (F : UniformSpaceRandFamily S R L)
    (hR : ∀ n, R n ≤ (S n) ^ c) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ (n : Nat) (x : Fin n → Bool),
      S₀ ≤ S n →
      nzPRGSeedLen c (S n) ≤ C * S n ∧
      detEnumPRG (fun s => takePrefixBits (hR n) (nzPRG c (S n) s)) (F.machine n x) =
        L ((List.finRange n).map x) := by
  obtain ⟨C, S₀, hC, hS0, hnz⟩ := nzPRG_poly_stretch c hc
  refine ⟨C, max S₀ 7, hC, by omega, fun n x hSn => ?_⟩
  obtain ⟨hsd, hFool⟩ := hnz (S n) (le_trans (le_max_left _ _) hSn)
  have hFool' := robpFools_takePrefix (hR n) hFool
  have hε : (1 : ℚ) / (S n : ℚ) ^ c < (1 : ℚ) / 6 := by
    have h7 : 7 ≤ (S n) ^ c :=
      le_trans (le_trans (le_max_right _ _) hSn) (Nat.le_self_pow (by omega) (S n))
    have hSc : (7 : ℚ) ≤ (S n : ℚ) ^ c := by exact_mod_cast h7
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  exact ⟨hsd, (boundedError_of_robpFools
    (fun s => takePrefixBits (hR n) (nzPRG c (S n) s)) hε hFool'
    (F.machine n x) _ (F.correct n x)).2⟩

/-- **Nisan (`1992`) Deterministic `O((S + log R) log R)`-Space Simulation
(`nisan_deterministic_space_sim`):**
for any `S, d : Nat`, using seed length `nisanSeedLen (7 * S + 3 * d + 20) d =
(7 * S + 3 * d + 20) * (1 + 3 * d)` (`= O((S + d) * d)`), exhaustive seed enumeration over
`nisanPRG` deterministically decides every bounded-error width-`2 ^ S`, length-`2 ^ d` ROBP. -/
theorem nisan_deterministic_space_sim (S d : Nat) :
    let k : Nat := 7 * S + 3 * d + 20
    let G : (Fin (nisanSeedLen k d) → Bool) → (Fin (2 ^ d) → Bool) :=
      fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
        (nisanPRG k d seed)
    nisanSeedLen k d = (7 * S + 3 * d + 20) * (1 + 3 * d) ∧
    ∀ (M : RandSpaceStepMachine S (2 ^ d)) (b : Bool),
      HasBoundedError M b →
      SimulatesWithPRG G M b ∧ detEnumPRG G M = b := by
  intro k G
  obtain ⟨hlen, hFool⟩ := nisanPRG_explicit_param S d 4
  have hk_eq : 7 * S + 3 * d + 3 * 4 + 8 = k := rfl
  have hlen' : nisanSeedLen k d = (7 * S + 3 * d + 20) * (1 + 3 * d) := by
    dsimp [nisanSeedLen, toeplitzSeedLen, k]; ring
  have hFool' : robpFools (2 ^ S) (2 ^ d) G ((1 : ℚ) / 16) := by
    have heq : (1 : ℚ) / (2 : ℚ) ^ 4 = (1 : ℚ) / 16 := by norm_num
    rw [← heq]
    simpa only [G, hk_eq] using hFool
  exact ⟨hlen', fun M b hErr =>
    boundedError_of_robpFools G (by norm_num : (1 : ℚ) / 16 < (1 : ℚ) / 6) hFool' M b hErr⟩

/-- **Three-Way Space Derandomization Contrast (`nz_vs_nisan_vs_savitch_contrast`):**
unifies:
1. **Nisan–Zuckerman (`1996`):** `O(S)` random bits suffice for `BPTISP(S ^ c, S)` / polynomial
   stretch `S ^ c` (`nzPRG_poly_stretch`, `bptisp_linear_randomness_sim`).
2. **Nisan (`1992`):** `O((S + d) * d)` seed bits derandomize width-`2 ^ S` length-`2 ^ d` ROBPs
   deterministically via seed enumeration (`nisan_deterministic_space_sim`, e.g., `O(log^2 n)`
   space / deterministic `2 ^ O(log^2 n)` time for `BPL`/`RL`).
3. **One-sided vs. Two-sided Separation:** `rl_linear_randomness_sim` preserves exact one-sided
   vs. small-error separation in `O(S)` random bits (while full `BPL = L` and `RL = L` vs. Savitch's
   `NL ⊆ NC^2` / `O(log^2 n)` space remain open beyond the proved ROBP/finite-model bounds). -/
theorem nz_vs_nisan_vs_savitch_contrast :
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        nzPRGSeedLen c S ≤ C * S ∧
        robpFools (2 ^ S) (S ^ c) (nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c) ∧
        ∀ (M : RandSpaceStepMachine S (S ^ c)) (b : Bool),
          HasBoundedError M b →
          SimulatesWithPRG (nzPRG c S) M b ∧ detEnumPRG (nzPRG c S) M = b) ∧
    (∀ S d : Nat,
      let k : Nat := 7 * S + 3 * d + 20
      let G : (Fin (nisanSeedLen k d) → Bool) → (Fin (2 ^ d) → Bool) :=
        fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
          (nisanPRG k d seed)
      nisanSeedLen k d = (7 * S + 3 * d + 20) * (1 + 3 * d) ∧
      ∀ (M : RandSpaceStepMachine S (2 ^ d)) (b : Bool),
        HasBoundedError M b → SimulatesWithPRG G M b ∧ detEnumPRG G M = b) :=
  ⟨fun c hc => by
    obtain ⟨C, S₀, hC, hS0, hnz⟩ := nzPRG_poly_stretch c hc
    obtain ⟨C', S₁, _, _, hbpt⟩ := bptisp_linear_randomness_sim c hc
    refine ⟨max C C', max S₀ S₁, by omega, by omega, fun S hS => ?_⟩
    obtain ⟨hsd, hFool⟩ := hnz S (le_trans (le_max_left _ _) hS)
    obtain ⟨hsd', hSim⟩ := hbpt S (le_trans (le_max_right _ _) hS)
    exact ⟨le_trans hsd (Nat.mul_le_mul_right S (le_max_left _ _)), hFool, hSim⟩,
   nisan_deterministic_space_sim⟩

end SpaceBoundedDerandomization

end PNP.NisanZuckermanRLVsSpacePRG

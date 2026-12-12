/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Bollig08MultMSBInequalityCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OBDDCore
import PNP.Bryant86OrderingSeparationTheorem

/-!
# Bollig (`2008`) Separated-Pair Fooling Sets, Shift-Pigeonhole, & Wegener Squaring Core

This module builds the communication-complexity and combinatorial engine of Beate Bollig,
*"On the OBDD complexity of the most significant bit of integer multiplication"*, *TAMC 2008*,
LNCS Vol. 4978, pp. 306–317 (`doi:10.1007/978-3-540-79228-4_27`) / *Theoretical Computer Science*
412(18):1686–1695, 2011 (`doi:10.1016/j.tcs.2010.12.043`) / *ECCC TR08-056*.

## Main Components

1. **Embedding Cofactor Preservation & Symmetric Fooling-Set Bridge:**
   - `cofactors_embedding_le` and `exists_induced_order_cofactors_le`: lift cofactor lower bounds
     across arbitrary injective variable embeddings (enabling the `[BOLLIG08-E5]` odd-to-even LSB
     reduction for arbitrary variable orderings `π`).
   - `cofactors_ge_of_fooling_family`: reusable symmetric fooling-set bridge mapping any cut-respecting
     fooling family directly to `Fintype.card α ≤ (allCofactors π f k).card`.
2. **Sawitzki-Improving `2 ^ (n / 4 - 1)` LSB-First `interleavedOrder n` Lower Bound:**
   - `bollig08_lsb_interleaved_cofactors_even`, `bollig08_lsb_interleaved_cofactors`, and
     `bollig08_sawitzki_lsb_interleaved_obdd_lb` (analytic-number-theory-free improvement over
     Sawitzki's `Ω(2^{n / 6})` bound for `interleavedOrder n`).
3. **`Lemma 1` — Separated `(x_i, y_{i+1})` Pairs (`\overline{GT^*}`):**
   - `bollig08_lemma1_cofactors_lb` and `bollig08_lemma1_obdd_lb`: any `t` separated
     `(x_{h+j}, y_{h+j+1})` pairs (`1 ≤ j ≤ h / 2 - 2`) across cut `k` yield `2 ^ t` distinct
     cofactors of `mulMSB (2 * h)`.
4. **Balanced Cut & Bryant Cross-Half Shift-Pigeonhole Lemma:**
   - `exists_balanced_w_cut`: locates a cut `k` with exactly `m / 2` variables of `w` in the prefix.
   - `bryant_shift_pigeonhole`: proves `∃ d ∈ [1, m - 1], m ≤ 8 * |P_d|` with automatic window
     disjointness (`|P_d| ≤ d` and `∀ i j ∈ P_d, j < i + d`).
5. **Wegener Squaring Decomposition & `[BOLLIG08-E1]` Refutation / Repair:**
   - `wegenerSquare_mulMSB_iff`: exact equivalence `mulMSB (2 * h) z = decide ((2^d + 1) * w ≤ r')`
     under the `Case 2` bit layout (`9 * m + 9 ≤ h`).
   - `wegenerAssign` + `xVal_wegenerAssign` / `yVal_wegenerAssign` (using exact `Nat.testBit` for
     `u² = (2^d + 1)²` and fixed `u`-complement range `h + 2*m + 3 ≤ j ≤ h + 3*m + 2`).
   - `bollig08_e1_d1_carry_collision_refutation`: explicit refutation of Bollig's `{0, d+1, 2d}`
     bit formula at `d = 1` (`5 ≠ 9`) together with exact correctness for `d ≥ 2` and `Nat.testBit`.
-/

set_option autoImplicit false

namespace PNP.Bollig08SeparatedPairFoolingCore

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.Bollig08MultMSBInequalityCore

/-! ## Section 1: Embedding Cofactor Preservation & Symmetric Fooling-Set Bridge -/

/-- **Order-Preserving Embedding Cofactor-Count Lower Bound:**
Whenever `ι : Fin N₁ ↪ Fin N₂` preserves rank order from `π₁` into `π₂`, every cut `k₁ ≤ N₁`
lifts to a cut `k₂ ≤ N₂` with at least as many distinct cofactors of `f`. -/
theorem cofactors_embedding_le {N₁ N₂ : Nat} (ι : Fin N₁ ↪ Fin N₂)
    (c : Fin N₂ → Bool) (π₁ : Equiv.Perm (Fin N₁)) (π₂ : Equiv.Perm (Fin N₂))
    (hmono : ∀ r₁ r₂ : Fin N₁, r₁ < r₂ → (π₂.symm (ι (π₁ r₁))).val < (π₂.symm (ι (π₁ r₂))).val)
    (f : (Fin N₂ → Bool) → Bool) {k₁ : Nat} (hk₁ : k₁ ≤ N₁) :
    ∃ k₂ : Nat, k₂ ≤ N₂ ∧
      (allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁).card ≤
        (allCofactors π₂ f k₂).card := by
  classical
  by_cases hk0 : k₁ = 0
  · refine ⟨0, Nat.zero_le N₂, ?_⟩
    subst hk0
    have h1 : (allCofactors π₁ (fun z => f (embedAssign ι c z)) 0).card ≤ 1 := by
      unfold allCofactors
      calc (Finset.univ.image (cofactor π₁ (fun z => f (embedAssign ι c z)) 0)).card
          ≤ (Finset.univ : Finset (Fin 0 → Bool)).card := Finset.card_image_le
        _ = 1 := by simp
    have h2 : 1 ≤ (allCofactors π₂ f 0).card := by
      unfold allCofactors
      exact Finset.card_pos.mpr ⟨cofactor π₂ f 0 Fin.elim0, Finset.mem_image.mpr
        ⟨Fin.elim0, Finset.mem_univ _, rfl⟩⟩
    exact Nat.le_trans h1 h2
  · let rLast : Fin N₁ := ⟨k₁ - 1, by omega⟩
    let k₂ : Nat := (π₂.symm (ι (π₁ rLast))).val + 1
    have hk₂ : k₂ ≤ N₂ := (π₂.symm (ι (π₁ rLast))).isLt
    refine ⟨k₂, hk₂, ?_⟩
    let liftPref : (Fin k₁ → Bool) → (Fin k₂ → Bool) := fun α₁ t =>
      if h : ∃ i : Fin N₁, ι i = π₂ ⟨t.val, by omega⟩ then
        if hr : (π₁.symm h.choose).val < k₁ then α₁ ⟨(π₁.symm h.choose).val, hr⟩
        else c (π₂ ⟨t.val, by omega⟩)
      else c (π₂ ⟨t.val, by omega⟩)
    have hpatch : ∀ (α₁ : Fin k₁ → Bool) (z : Fin N₁ → Bool),
        patchPrefix π₂ k₂ (liftPref α₁) (embedAssign ι c z) =
          embedAssign ι c (patchPrefix π₁ k₁ α₁ z) := by
      intro α₁ z; funext j; unfold patchPrefix
      by_cases hex : ∃ i : Fin N₁, ι i = j
      · obtain ⟨i, rfl⟩ := hex
        rw [embedAssign_apply_emb, embedAssign_apply_emb]
        by_cases hlt1 : (π₁.symm i).val < k₁
        · have hle_r : π₁.symm i ≤ rLast := Fin.le_def.mpr (by dsimp only [rLast]; omega)
          have hlt2 : (π₂.symm (ι i)).val < k₂ := by
            have hcmp : (π₂.symm (ι (π₁ (π₁.symm i)))).val ≤ (π₂.symm (ι (π₁ rLast))).val := by
              rcases lt_or_eq_of_le hle_r with hlt | heq
              · exact Nat.le_of_lt (hmono _ _ hlt)
              · rw [heq]
            rw [Equiv.apply_symm_apply] at hcmp; dsimp only [k₂]; omega
          simp only [hlt2, ↓reduceDIte, hlt1, liftPref]
          have hπ₂_eq : π₂ ⟨(π₂.symm (ι i)).val, by omega⟩ = ι i := by
            have : (⟨(π₂.symm (ι i)).val, by omega⟩ : Fin N₂) = π₂.symm (ι i) := Fin.ext rfl
            rw [this, Equiv.apply_symm_apply]
          have hex2 : ∃ i' : Fin N₁, ι i' = π₂ ⟨(π₂.symm (ι i)).val, by omega⟩ := ⟨i, hπ₂_eq.symm⟩
          simp only [hex2, ↓reduceDIte]
          have hch : hex2.choose = i := ι.injective (hex2.choose_spec.trans hπ₂_eq)
          rw [hch]; simp [hlt1]
        · have hgt_r : rLast < π₁.symm i := Fin.lt_def.mpr (by dsimp only [rLast]; omega)
          have hge2 : ¬ ((π₂.symm (ι i)).val < k₂) := by
            have hcmp := hmono rLast (π₁.symm i) hgt_r
            rw [Equiv.apply_symm_apply] at hcmp; dsimp only [k₂]; omega
          simp only [hge2, hlt1, ↓reduceDIte]
      · by_cases hlt2 : (π₂.symm j).val < k₂
        · simp only [hlt2, ↓reduceDIte, liftPref]
          have hπ₂_eq : π₂ ⟨(π₂.symm j).val, by omega⟩ = j := by
            have : (⟨(π₂.symm j).val, by omega⟩ : Fin N₂) = π₂.symm j := Fin.ext rfl
            rw [this, Equiv.apply_symm_apply]
          have hno2 : ¬ ∃ i' : Fin N₁, ι i' = π₂ ⟨(π₂.symm j).val, by omega⟩ := by
            rw [hπ₂_eq]; exact hex
          simp only [hπ₂_eq]
          rw [dite_eq_right_iff.mpr (fun h => False.elim (hex h))]
          unfold embedAssign; simp [hex]
        · simp only [hlt2, ↓reduceDIte]
          unfold embedAssign; simp [hex]
    have hex_pref : ∀ g ∈ allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁,
        ∃ α₁ : Fin k₁ → Bool, cofactor π₁ (fun z => f (embedAssign ι c z)) k₁ α₁ = g := by
      intro g hg; unfold allCofactors at hg; rw [Finset.mem_image] at hg
      obtain ⟨α₁, _, rfl⟩ := hg; exact ⟨α₁, rfl⟩
    choose prefOf hprefOf using hex_pref
    let φ : {g // g ∈ allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁} →
        ((Fin N₂ → Bool) → Bool) :=
      fun x => cofactor π₂ f k₂ (liftPref (prefOf x.1 x.2))
    have hinj : Set.InjOn φ (allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁).attach := by
      intro x _ y _ heq; apply Subtype.ext
      rw [← hprefOf x.1 x.2, ← hprefOf y.1 y.2]; funext z
      have hz := congrFun heq (embedAssign ι c z)
      dsimp only [φ] at hz
      unfold cofactor at hz ⊢; rw [hpatch, hpatch] at hz; exact hz
    have hsub : ((allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁).attach.image φ) ⊆
        allCofactors π₂ f k₂ := by
      intro g hg; rw [Finset.mem_image] at hg; obtain ⟨x, _, rfl⟩ := hg
      unfold allCofactors
      exact Finset.mem_image.mpr ⟨liftPref (prefOf x.1 x.2), Finset.mem_univ _, rfl⟩
    calc (allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁).card
        = (allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁).attach.card :=
          Finset.card_attach.symm
      _ = ((allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁).attach.image φ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (allCofactors π₂ f k₂).card := Finset.card_le_card hsub

/-- **Existence of an Order-Preserving Induced Ordering:**
Given any injective embedding `ι : Fin N₁ ↪ Fin N₂` and any `π₂ : Equiv.Perm (Fin N₂)`, there
exists an induced ordering `π₁ : Equiv.Perm (Fin N₁)` lifting cofactor bounds into `π₂`. -/
theorem exists_induced_order_cofactors_le {N₁ N₂ : Nat} (ι : Fin N₁ ↪ Fin N₂)
    (c : Fin N₂ → Bool) (π₂ : Equiv.Perm (Fin N₂)) (f : (Fin N₂ → Bool) → Bool) :
    ∃ π₁ : Equiv.Perm (Fin N₁), ∀ {k₁ : Nat}, k₁ ≤ N₁ →
      ∃ k₂ : Nat, k₂ ≤ N₂ ∧
        (allCofactors π₁ (fun z => f (embedAssign ι c z)) k₁).card ≤
          (allCofactors π₂ f k₂).card := by
  classical
  let rankFn : Fin N₁ → Nat := fun i => (π₂.symm (ι i)).val
  have hrank_inj : Function.Injective rankFn := fun a b hab =>
    ι.injective (π₂.symm.injective (Fin.ext hab))
  let S : Finset Nat := Finset.univ.image rankFn
  have hScard : S.card = N₁ := by
    rw [Finset.card_image_of_injective _ hrank_inj, Finset.card_univ, Fintype.card_fin]
  let eRank : Fin N₁ ≃o S := S.orderIsoOfFin hScard
  have hmem_inv : ∀ r : Fin N₁, ∃ i : Fin N₁, rankFn i = (eRank r).val := by
    intro r
    have hm : (eRank r).val ∈ S := (eRank r).property
    rw [Finset.mem_image] at hm; obtain ⟨i, _, hi⟩ := hm; exact ⟨i, hi⟩
  choose toFun htoFun using hmem_inv
  have htoFun_inj : Function.Injective toFun := fun r₁ r₂ heq =>
    eRank.injective (Subtype.ext (by rw [← htoFun r₁, ← htoFun r₂, heq]))
  let π₁ : Equiv.Perm (Fin N₁) :=
    Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp htoFun_inj)
  have hmono : ∀ r₁ r₂ : Fin N₁, r₁ < r₂ →
      (π₂.symm (ι (π₁ r₁))).val < (π₂.symm (ι (π₁ r₂))).val := by
    intro r₁ r₂ hlt
    change rankFn (toFun r₁) < rankFn (toFun r₂)
    rw [htoFun r₁, htoFun r₂]; exact eRank.strictMono hlt
  exact ⟨π₁, fun hk₁ => cofactors_embedding_le ι c π₁ π₂ hmono f hk₁⟩

/-- Boolean predicate indicating whether variable `v` lies in the first `k` variables under `π`. -/
def inPrefix {N : Nat} (π : Equiv.Perm (Fin N)) (k : Nat) (v : Fin N) : Bool :=
  decide ((π.symm v).val < k)

/-- A variable pair `(u, v)` is separated across cut `k` of `π` iff exactly one lies in the prefix. -/
def IsSeparated {N : Nat} (π : Equiv.Perm (Fin N)) (k : Nat) (u v : Fin N) : Prop :=
  inPrefix π k u ≠ inPrefix π k v

/-- **Symmetric Fooling-Set Bridge (`cofactors_ge_of_fooling_family`):**
Given any finite index type `α` and cut-respecting constructor `build : α → α → (Fin N → Bool)`
that equals `true` on every diagonal `(a, a)` and equals `false` on at least one of `(a, b)` or
`(b, a)` for every `a ≠ b`, `Fintype.card α ≤ (allCofactors π f k).card`. -/
theorem cofactors_ge_of_fooling_family {N : Nat} {α : Type} [Fintype α]
    (π : Equiv.Perm (Fin N)) (f : (Fin N → Bool) → Bool) {k : Nat} (hk : k ≤ N)
    (build : α → α → (Fin N → Bool))
    (hpref : ∀ a b j, (π.symm j).val < k → build a b j = build a a j)
    (hsuf : ∀ a b j, k ≤ (π.symm j).val → build a b j = build b b j)
    (hdiag : ∀ a, f (build a a) = true)
    (hoff : ∀ a b, a ≠ b → f (build a b) = false ∨ f (build b a) = false) :
    Fintype.card α ≤ (allCofactors π f k).card := by
  classical
  let prefOf : α → (Fin k → Bool) := fun a r => build a a (π ⟨r.val, by omega⟩)
  have hpatch : ∀ a b : α, patchPrefix π k (prefOf a) (build b b) = build a b := by
    intro a b; funext j; unfold patchPrefix
    by_cases hlt : (π.symm j).val < k
    · simp only [hlt, ↓reduceDIte, prefOf]
      have hfin : (⟨(π.symm j).val, by omega⟩ : Fin N) = π.symm j := Fin.ext rfl
      rw [hfin, Equiv.apply_symm_apply, hpref a b j hlt]
    · simp only [hlt, ↓reduceDIte]
      exact (hsuf a b j (by omega)).symm
  have hinj : Function.Injective (fun a : α => cofactor π f k (prefOf a)) := by
    intro a b heq
    by_contra hne
    have h1 : f (build a b) = true := by
      have hv := congrFun heq (build b b)
      dsimp only at hv
      unfold cofactor at hv; rw [hpatch a b, hpatch b b, hdiag b] at hv; exact hv
    have h2 : f (build b a) = true := by
      have hv := congrFun heq (build a a)
      dsimp only at hv
      unfold cofactor at hv; rw [hpatch a a, hpatch b a, hdiag a] at hv; exact hv.symm
    rcases hoff a b hne with hf | hf
    · rw [hf] at h1; cases h1
    · rw [hf] at h2; cases h2
  have hsub : (Finset.univ.image fun a : α => cofactor π f k (prefOf a)) ⊆ allCofactors π f k := by
    intro g hg; rw [Finset.mem_image] at hg; obtain ⟨a, _, rfl⟩ := hg
    unfold allCofactors; exact Finset.mem_image.mpr ⟨prefOf a, Finset.mem_univ _, rfl⟩
  calc Fintype.card α
      = (Finset.univ : Finset α).card := Finset.card_univ.symm
    _ = (Finset.univ.image fun a : α => cofactor π f k (prefOf a)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (allCofactors π f k).card := Finset.card_le_card hsub

/-! ## Section 2: Sawitzki-Improving `2 ^ (n / 4 - 1)` LSB-First `interleavedOrder n` Lower Bound -/

/-- **Sawitzki-Improving Cofactor Lower Bound (Even `n = 2 * h`, `interleavedOrder (2 * h)`):**
Across the middle cut `k = 2 * h` of the LSB-first ordering `interleavedOrder (2 * h)`,
`mulMSB (2 * h)` has at least `2 ^ (h / 2 - 1)` pairwise distinct cofactors. -/
theorem bollig08_lsb_interleaved_cofactors_even (h : Nat) :
    2 ^ (h / 2 - 1) ≤ (allCofactors (interleavedOrder (2 * h)) (mulMSB (2 * h)) (2 * h)).card := by
  classical
  by_cases hh : h < 4
  · have ht0 : h / 2 - 1 = 0 := by omega
    rw [ht0, Nat.pow_zero]; unfold allCofactors
    exact Finset.card_pos.mpr ⟨cofactor (interleavedOrder (2 * h)) (mulMSB (2 * h)) (2 * h)
      (fun _ => false), Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩
  · push Not at hh
    set t := h / 2 - 1
    let build : Fin (2 ^ t) → Fin (2 ^ t) → (Fin (2 * (2 * h)) → Bool) := fun i₁ i₂ j =>
      if j.val < 2 * h then
        if j.val < h then false
        else Nat.testBit (2 ^ (h - 1) + (i₂.val + 1)) (j.val - h)
      else
        if j.val - 2 * h < h then
          Nat.testBit (bolligLowOffset h (i₁.val + 1)) (j.val - 2 * h)
        else Nat.testBit (2 ^ h - 2 * (i₂.val + 1)) (j.val - 2 * h - h)
    have hxy : ∀ i₁ i₂ : Fin (2 ^ t),
        xVal (2 * h) (build i₁ i₂) = 2 ^ (2 * h - 1) + (i₂.val + 1) * 2 ^ h ∧
        yVal (2 * h) (build i₁ i₂) =
          2 ^ (2 * h) - (i₂.val + 1) * 2 ^ (h + 1) + bolligLowOffset h (i₁.val + 1) := by
      intro i₁ i₂
      have hℓ₂_ltH : i₂.val + 1 < 2 ^ (h - 1) :=
        Nat.lt_of_le_of_lt i₂.isLt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hoff_lt : bolligLowOffset h (i₁.val + 1) < 2 ^ h :=
        (bollig08_cubic_gap_gt_prev_sq hh (by omega) i₁.isLt).2
      have h2h_eq : 2 * h = h + h := by omega
      constructor
      · unfold xVal
        rw [natOfBits_cast h2h_eq, natOfBits_add]
        have hlo : (fun j : Fin h => build i₁ i₂ ⟨j.val, by omega⟩) = fun _ => false := by
          funext j; dsimp only [build]; simp [show j.val < 2 * h by omega, j.isLt]
        have hhi : (fun j : Fin h => build i₁ i₂ ⟨h + j.val, by omega⟩) =
            bitsOfNat h (2 ^ (h - 1) + (i₂.val + 1)) := by
          funext j; dsimp only [build, bitsOfNat]
          simp [show h + j.val < 2 * h by omega, show ¬ (h + j.val < h) by omega]
        have hsum_lt : 2 ^ (h - 1) + (i₂.val + 1) < 2 ^ h := by
          have : 2 ^ h = 2 ^ (h - 1) + 2 ^ (h - 1) := by
            conv_lhs => rw [show h = (h - 1) + 1 by omega]
            rw [Nat.pow_succ]; omega
          omega
        rw [hlo, hhi, natOfBits_false, Nat.zero_add, natOfBits_bitsOfNat hsum_lt, Nat.mul_add,
            ← Nat.pow_add, show h + (h - 1) = 2 * h - 1 by omega, Nat.mul_comm (2 ^ h)]
      · unfold yVal
        rw [natOfBits_cast h2h_eq, natOfBits_add]
        have hlo : (fun j : Fin h => build i₁ i₂ ⟨2 * h + j.val, by omega⟩) =
            bitsOfNat h (bolligLowOffset h (i₁.val + 1)) := by
          funext j; dsimp only [build, bitsOfNat]
          have h1 : ¬ (2 * h + j.val < 2 * h) := by omega
          have h2 : 2 * h + j.val - 2 * h = j.val := by omega
          simp [h1, h2, j.isLt]
        have hhi : (fun j : Fin h => build i₁ i₂ ⟨2 * h + (h + j.val), by omega⟩) =
            bitsOfNat h (2 ^ h - 2 * (i₂.val + 1)) := by
          funext j; dsimp only [build, bitsOfNat]
          have h1 : ¬ (2 * h + (h + j.val) < 2 * h) := by omega
          simp [h1]
        have hhi_lt : 2 ^ h - 2 * (i₂.val + 1) < 2 ^ h := by omega
        rw [hlo, hhi, natOfBits_bitsOfNat hoff_lt, natOfBits_bitsOfNat hhi_lt]
        have hmul : 2 ^ h * (2 ^ h - 2 * (i₂.val + 1)) = 2 ^ (2 * h) - (i₂.val + 1) * 2 ^ (h + 1) := by
          rw [Nat.mul_sub_left_distrib, ← Nat.pow_add, show h + h = 2 * h by omega,
              show 2 ^ (h + 1) = 2 * 2 ^ h by rw [Nat.pow_succ, Nat.mul_comm]]
          ring_nf
        rw [hmul, Nat.add_comm]
    have hmul_iff : ∀ i₁ i₂ : Fin (2 ^ t),
        mulMSB (2 * h) (build i₁ i₂) = decide (i₂.val ≤ i₁.val) := by
      intro i₁ i₂
      unfold mulMSB
      have hn0 : 2 * h ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, (hxy i₁ i₂).1, (hxy i₁ i₂).2]
      have hℓ₂_le_H : i₂.val + 1 ≤ 2 ^ (h - 1) :=
        Nat.le_trans i₂.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      have hq_le : (4 * (i₂.val + 1) ^ 3) / (2 ^ (h - 1) + (i₂.val + 1)) ≤ 4 * (i₂.val + 1) ^ 2 := by
        have hHpos : 0 < 2 ^ (h - 1) := Nat.two_pow_pos _
        rw [Nat.div_le_iff_le_mul_add_pred (by omega),
            Nat.mul_comm (2 ^ (h - 1) + (i₂.val + 1)) (4 * (i₂.val + 1) ^ 2)]
        have : 4 * (i₂.val + 1) ^ 3 ≤ 4 * (i₂.val + 1) ^ 2 * (2 ^ (h - 1) + (i₂.val + 1)) := by nlinarith
        omega
      have hT_eq : bolligThreshold h (i₂.val + 1) =
          2 ^ (2 * h) - (i₂.val + 1) * 2 ^ (h + 1) + bolligLowOffset h (i₂.val + 1) := by
        unfold bolligThreshold bolligLowOffset; omega
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [show 2 * (2 * h) - 1 = 4 * h - 1 by omega,
          bollig_reciprocal_threshold_iff (by omega) hℓ₂_le_H, hT_eq]
      constructor
      · intro hle
        by_contra hlt
        have hstrict := bolligLowOffset_strictMono hh (by omega) (by omega : i₁.val + 1 < i₂.val + 1) i₂.isLt
        omega
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · have hstrict := bolligLowOffset_strictMono hh (by omega) (by omega : i₂.val + 1 < i₁.val + 1) i₁.isLt
          omega
    have hcard := cofactors_ge_of_fooling_family (interleavedOrder (2 * h)) (mulMSB (2 * h))
      (k := 2 * h) (by omega) build
      (fun a b j hlt => by
        dsimp only [build]
        by_cases hj : j.val < 2 * h
        · have hrk := interleavedOrder_symm_x (2 * h) ⟨j.val, hj⟩
          rw [show (⟨j.val, by omega⟩ : Fin (2 * (2 * h))) = j from Fin.ext rfl] at hrk
          dsimp only at hrk; simp [hj, show j.val < h by omega]
        · have hrk := interleavedOrder_symm_y (2 * h) ⟨j.val - 2 * h, by omega⟩
          rw [show (⟨2 * h + (j.val - 2 * h), by omega⟩ : Fin (2 * (2 * h))) = j from
            Fin.ext (by dsimp only; omega)] at hrk
          dsimp only at hrk; simp [hj, show j.val - 2 * h < h by omega])
      (fun a b j hge => by
        dsimp only [build]
        by_cases hj : j.val < 2 * h
        · have hrk := interleavedOrder_symm_x (2 * h) ⟨j.val, hj⟩
          rw [show (⟨j.val, by omega⟩ : Fin (2 * (2 * h))) = j from Fin.ext rfl] at hrk
          dsimp only at hrk; simp [hj, show ¬ (j.val < h) by omega]
        · have hrk := interleavedOrder_symm_y (2 * h) ⟨j.val - 2 * h, by omega⟩
          rw [show (⟨2 * h + (j.val - 2 * h), by omega⟩ : Fin (2 * (2 * h))) = j from
            Fin.ext (by dsimp only; omega)] at hrk
          dsimp only at hrk; simp [hj, show ¬ (j.val - 2 * h < h) by omega])
      (fun a => by rw [hmul_iff]; simp)
      (fun a b hne => by
        rw [hmul_iff, hmul_iff]
        rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact Or.inl (decide_eq_false (by omega))
        · exact False.elim (hne (Fin.ext heq))
        · exact Or.inr (decide_eq_false (by omega)))
    simpa [Fintype.card_fin] using hcard

/-- **Sawitzki-Improving Cofactor Lower Bound (All `n : Nat`, Even and Odd):**
For every `n : Nat`, there exists a cut `k ≤ 2 * n` of `interleavedOrder n` across which
`mulMSB n` has at least `2 ^ (n / 4 - 1)` pairwise distinct cofactors. -/
theorem bollig08_lsb_interleaved_cofactors (n : Nat) :
    ∃ k : Nat, k ≤ 2 * n ∧
      2 ^ (n / 4 - 1) ≤ (allCofactors (interleavedOrder n) (mulMSB n) k).card := by
  by_cases hn4 : n < 4
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have h0 : n / 4 - 1 = 0 := by omega
    rw [h0, Nat.pow_zero]; unfold allCofactors
    exact Finset.card_pos.mpr ⟨cofactor (interleavedOrder n) (mulMSB n) 0 Fin.elim0,
      Finset.mem_image.mpr ⟨Fin.elim0, Finset.mem_univ _, rfl⟩⟩
  · push Not at hn4
    rcases Nat.even_or_odd n with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · refine ⟨2 * h, by omega, ?_⟩
      rw [show (h + h) / 4 - 1 = h / 2 - 1 by omega, show h + h = 2 * h by omega]
      exact bollig08_lsb_interleaved_cofactors_even h
    · have hh : 1 ≤ h := by omega
      have hrank : ∀ r : Fin (2 * (2 * h)),
          ((interleavedOrder (2 * h + 1)).symm
            (liftEvenToOddEmb h (interleavedOrder (2 * h) r))).val = r.val + 2 := by
        intro r
        have hemb_val : ∀ i : Fin (2 * (2 * h)),
            (liftEvenToOddEmb h i).val =
              if i.val < 2 * h then i.val + 1 else 2 * h + 2 + (i.val - 2 * h) := by
          intro i
          change (if i.val < 2 * h then (⟨i.val + 1, by omega⟩ : Fin (2 * (2 * h + 1)))
            else ⟨2 * h + 2 + (i.val - 2 * h), by omega⟩).val = _
          split_ifs <;> rfl
        by_cases hev : r.val % 2 = 0
        · have h1 : (interleavedOrder (2 * h) r).val = r.val / 2 := by
            simp [interleavedOrder, hev]
          have h2 : liftEvenToOddEmb h (interleavedOrder (2 * h) r) =
              ⟨r.val / 2 + 1, by omega⟩ := by
            apply Fin.ext; rw [hemb_val, h1]; simp [show r.val / 2 < 2 * h by omega]
          rw [h2]
          have h3 := interleavedOrder_symm_x (2 * h + 1) ⟨r.val / 2 + 1, by omega⟩
          dsimp only at h3; omega
        · have h1 : (interleavedOrder (2 * h) r).val = 2 * h + r.val / 2 := by
            simp [interleavedOrder, hev]
          have h2 : liftEvenToOddEmb h (interleavedOrder (2 * h) r) =
              ⟨(2 * h + 1) + (r.val / 2 + 1), by omega⟩ := by
            apply Fin.ext; rw [hemb_val, h1]
            have hge : ¬ (2 * h + r.val / 2 < 2 * h) := by omega
            simp only [hge, ↓reduceIte]; omega
          rw [h2]
          have h3 := interleavedOrder_symm_y (2 * h + 1) ⟨r.val / 2 + 1, by omega⟩
          dsimp only at h3; omega
      have hmono : ∀ r₁ r₂ : Fin (2 * (2 * h)), r₁ < r₂ →
          ((interleavedOrder (2 * h + 1)).symm
            (liftEvenToOddEmb h (interleavedOrder (2 * h) r₁))).val <
          ((interleavedOrder (2 * h + 1)).symm
            (liftEvenToOddEmb h (interleavedOrder (2 * h) r₂))).val := by
        intro r₁ r₂ hlt; rw [hrank r₁, hrank r₂]; exact Nat.add_lt_add_right hlt 2
      obtain ⟨k₂, hk₂, hle⟩ := cofactors_embedding_le (liftEvenToOddEmb h) (fun _ => false)
        (interleavedOrder (2 * h)) (interleavedOrder (2 * h + 1)) hmono (mulMSB (2 * h + 1))
        (k₁ := 2 * h) (by omega)
      have hfeq : (fun z => mulMSB (2 * h + 1) (embedAssign (liftEvenToOddEmb h) (fun _ => false) z)) =
          mulMSB (2 * h) := funext fun z => by
        rw [embedAssign_liftEvenToOddEmb, mulMSB_liftEvenToOdd hh]
      rw [hfeq] at hle
      refine ⟨k₂, hk₂, ?_⟩
      rw [show (2 * h + 1) / 4 - 1 = h / 2 - 1 by omega]
      exact Nat.le_trans (bollig08_lsb_interleaved_cofactors_even h) hle

/-- **Bollig (`2008`) Sawitzki-Improving LSB-First `OBDD` Lower Bound (Section 3, p. 14):**
For every `n : Nat` and every well-ordered `OBDD (2 * n)` computing `mulMSB n` under the LSB-first
interleaved ordering `interleavedOrder n = (x_0, y_0, ..., x_{n-1}, y_{n-1})`,
`2 ^ (n / 4 - 1) ≤ G.size` (proved without analytic number theory). -/
theorem bollig08_sawitzki_lsb_interleaved_obdd_lb (n : Nat) (G : OBDD (2 * n))
    (hwo : WellOrdered (interleavedOrder n) G) (heval : ∀ z, evalOBDD G z = mulMSB n z) :
    2 ^ (n / 4 - 1) ≤ G.size := by
  obtain ⟨k, hk, hcard⟩ := bollig08_lsb_interleaved_cofactors n
  have hfn : evalOBDD G = mulMSB n := funext heval
  have hlb := obdd_size_ge_distinct_cofactors hwo hk
  rw [hfn] at hlb
  exact Nat.le_trans hcard hlb

/-! ## Section 3: `Lemma 1` — Separated `(x_i, y_{i+1})` Pairs (`\overline{GT^*}`) Fooling Set -/

/-- **Bollig (`2008`) `Lemma 1` (Cofactor Form):**
For even `n = 2 * h` (`h ≥ 4`), any ordering `π`, any cut `k ≤ 4 * h`, and any set `J` of offsets
`j ∈ [1, h / 2 - 2]` such that every pair `(x_{h+j}, y_{h+j+1})` is separated across cut `k`,
`mulMSB (2 * h)` has at least `2 ^ J.card` pairwise distinct cofactors at cut `k`. -/
theorem bollig08_lemma1_cofactors_lb {h : Nat} (hh : 4 ≤ h)
    (π : Equiv.Perm (Fin (2 * (2 * h)))) {k : Nat} (hk : k ≤ 2 * (2 * h))
    (J : Finset Nat) (hJ_range : ∀ j ∈ J, 1 ≤ j ∧ j ≤ h / 2 - 2)
    (hJ_sep : ∀ j (hj : j ∈ J),
      IsSeparated π k
        (xVar (2 * h) (h + j) (by have := hJ_range j hj; omega))
        (yVar (2 * h) (h + j + 1) (by have := hJ_range j hj; omega))) :
    2 ^ J.card ≤ (allCofactors π (mulMSB (2 * h)) k).card := by
  classical
  let build : ({j // j ∈ J} → Bool) → ({j // j ∈ J} → Bool) → (Fin (2 * (2 * h)) → Bool) :=
    fun f₁ f₂ v =>
      if hlt : v.val < 2 * h then
        if v.val < h then false
        else if v.val = h then true
        else if v.val = 2 * h - 1 then true
        else if hj : v.val - h ∈ J then
          if inPrefix π k v then f₁ ⟨v.val - h, hj⟩ else f₂ ⟨v.val - h, hj⟩
        else false
      else
        let idx := v.val - 2 * h
        if idx < h then false
        else if idx = h then true
        else if idx = h + 1 then true
        else if hj : idx - (h + 1) ∈ J then
          if inPrefix π k v then !f₁ ⟨idx - (h + 1), hj⟩ else !f₂ ⟨idx - (h + 1), hj⟩
        else true
  -- Bit vectors representing `ℓ₁` (from `x`) and `ℓ₂` (complemented from `y`) of width `h - 1`.
  let xBitVec (f₁ f₂ : {j // j ∈ J} → Bool) : Fin (h - 1) → Bool := fun i =>
    if i.val = 0 then true
    else if hj : i.val ∈ J then
      let v := xVar (2 * h) (h + i.val) (by have := hJ_range i.val hj; omega)
      if inPrefix π k v then f₁ ⟨i.val, hj⟩ else f₂ ⟨i.val, hj⟩
    else false
  let yBitVec (f₁ f₂ : {j // j ∈ J} → Bool) : Fin (h - 1) → Bool := fun i =>
    if i.val = 0 then true
    else if hj : i.val ∈ J then
      let v := yVar (2 * h) (h + i.val + 1) (by have := hJ_range i.val hj; omega)
      if inPrefix π k v then f₁ ⟨i.val, hj⟩ else f₂ ⟨i.val, hj⟩
    else false
  have hbound_vec : ∀ (b : Fin (h - 1) → Bool), b ⟨0, by omega⟩ = true →
      (∀ i : Fin (h - 1), h / 2 - 1 ≤ i.val → b i = false) →
      1 ≤ natOfBits (h - 1) b ∧ natOfBits (h - 1) b < 2 ^ (h / 2 - 1) := by
    intro b hb0 hzero
    constructor
    · have hle := Finset.single_le_sum (f := fun i : Fin (h - 1) => if b i then 2 ^ i.val else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
      simpa [natOfBits, hb0] using hle
    · have hcast : h - 1 = (h / 2 - 1) + (h - 1 - (h / 2 - 1)) := by omega
      rw [natOfBits_cast hcast, natOfBits_add]
      have hhi0 : natOfBits (h - 1 - (h / 2 - 1))
          (fun i => b ⟨(h / 2 - 1) + i.val, by omega⟩) = 0 := by
        unfold natOfBits
        refine Finset.sum_eq_zero fun i _ => ?_
        have hz : b ⟨(h / 2 - 1) + i.val, by omega⟩ = false :=
          hzero ⟨(h / 2 - 1) + i.val, by omega⟩ (by dsimp only; omega)
        dsimp only; rw [congrArg (fun x => if x = true then 2 ^ i.val else 0) hz]; rfl
      rw [hhi0, Nat.mul_zero, Nat.add_zero]
      exact natOfBits_lt (h / 2 - 1) _
  have hxy : ∀ f₁ f₂ : {j // j ∈ J} → Bool,
      let ℓ₁ := natOfBits (h - 1) (xBitVec f₁ f₂)
      let ℓ₂ := natOfBits (h - 1) (yBitVec f₁ f₂)
      xVal (2 * h) (build f₁ f₂) = 2 ^ (2 * h - 1) + ℓ₁ * 2 ^ h ∧
      yVal (2 * h) (build f₁ f₂) = (2 ^ h - 2 * ℓ₂ + 1) * 2 ^ h ∧
      1 ≤ ℓ₁ ∧ ℓ₁ < 2 ^ (h / 2 - 1) ∧ 1 ≤ ℓ₂ ∧ ℓ₂ < 2 ^ (h / 2 - 1) := by
    intro f₁ f₂
    have hb1 := hbound_vec (xBitVec f₁ f₂) (by simp [xBitVec]) (fun i hi => by
      have h0 : i.val ≠ 0 := by omega
      have hnot : i.val ∉ J := fun hm => by have := hJ_range i.val hm; omega
      simp [xBitVec, h0, hnot])
    have hb2 := hbound_vec (yBitVec f₁ f₂) (by simp [yBitVec]) (fun i hi => by
      have h0 : i.val ≠ 0 := by omega
      have hnot : i.val ∉ J := fun hm => by have := hJ_range i.val hm; omega
      simp [yBitVec, h0, hnot])
    refine ⟨?_, ?_, hb1.1, hb1.2, hb2.1, hb2.2⟩
    · -- Compute `xVal (2 * h) (build f₁ f₂)`.
      unfold xVal
      have h2h : 2 * h = h + ((h - 1) + 1) := by omega
      rw [natOfBits_cast h2h, natOfBits_add, natOfBits_succ_last]
      have hlo : natOfBits h (fun i => build f₁ f₂ ⟨i.val, by omega⟩) = 0 := by
        unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : i.val < 2 * h := by omega
        simp [build, h1, i.isLt]
      have hlast : build f₁ f₂ ⟨h + (Fin.last (h - 1)).val, by omega⟩ = true := by
        dsimp only [Fin.val_last, build]
        split_ifs <;> first | rfl | omega
      have hmid : (fun i : Fin (h - 1) => build f₁ f₂ ⟨h + i.castSucc.val, by omega⟩) =
          xBitVec f₁ f₂ := by
        funext i; dsimp only [Fin.val_castSucc, build, xBitVec]
        have h1 : h + i.val < 2 * h := by omega
        have h2 : ¬ (h + i.val < h) := by omega
        have h4 : h + i.val ≠ 2 * h - 1 := by omega
        simp only [h1, h2, h4, ↓reduceDIte, ↓reduceIte]
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · have h3 : h + i.val ≠ h := by omega
          have hsub : h + i.val - h = i.val := by omega
          simp only [hi0, h3, hsub, ↓reduceIte]
          by_cases hj : i.val ∈ J
          · simp only [hj, ↓reduceDIte]; rfl
          · simp [hj]
      rw [hlo, Nat.zero_add, hlast, hmid]
      simp only [↓reduceIte]
      rw [Nat.mul_add, ← Nat.pow_add,
          show h + (h - 1) = 2 * h - 1 by omega, Nat.add_comm, Nat.mul_comm (2 ^ h)]
    · -- Compute `yVal (2 * h) (build f₁ f₂)` via `natOfBits_two_complement`.
      unfold yVal
      have h2h : 2 * h = h + (1 + (h - 1)) := by omega
      rw [natOfBits_cast h2h, natOfBits_add, natOfBits_add]
      have hlo : natOfBits h (fun i => build f₁ f₂ ⟨2 * h + i.val, by omega⟩) = 0 := by
        unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : ¬ (2 * h + i.val < 2 * h) := by omega
        simp [build, h1, i.isLt]
      have hbitH : natOfBits 1 (fun i => build f₁ f₂ ⟨2 * h + (h + i.val), by omega⟩) = 1 := by
        rw [natOfBits_succ, natOfBits_zero, Nat.mul_zero, Nat.add_zero]
        have hb : build f₁ f₂ ⟨2 * h + (h + (0 : Fin 1).val), by omega⟩ = true := by
          dsimp only [Fin.val_zero, build]; split_ifs <;> first | rfl | omega
        simp only [hb, ↓reduceIte]
      let yUp : Fin (h - 1) → Bool := fun i => build f₁ f₂ ⟨2 * h + (h + (1 + i.val)), by omega⟩
      have hcomp : natOfBits (h - 1) (yBitVec f₁ f₂) + natOfBits (h - 1) yUp = 2 ^ (h - 1) := by
        refine natOfBits_two_complement (h - 1) ⟨0, by omega⟩ (yBitVec f₁ f₂) yUp
          (fun j hj => by dsimp only at hj; omega) ⟨by simp [yBitVec], ?_⟩ ?_
        · dsimp only [yUp, build]
          have h1 : ¬ (2 * h + (h + (1 + 0)) < 2 * h) := by omega
          have hsub : 2 * h + (h + (1 + 0)) - 2 * h = h + 1 := by omega
          have h2 : ¬ (h + 1 < h) := by omega
          have h3 : h + 1 ≠ h := by omega
          simp only [h1, hsub, h2, h3, ↓reduceDIte, ↓reduceIte]
        · intro j hj
          dsimp only [yUp, build, yBitVec]
          have hj0 : j.val ≠ 0 := by omega
          have h1 : ¬ (2 * h + (h + (1 + j.val)) < 2 * h) := by omega
          have h2 : ¬ (2 * h + (h + (1 + j.val)) - 2 * h < h) := by omega
          have h3 : 2 * h + (h + (1 + j.val)) - 2 * h ≠ h := by omega
          have h4 : 2 * h + (h + (1 + j.val)) - 2 * h ≠ h + 1 := by omega
          have hsub : 2 * h + (h + (1 + j.val)) - 2 * h - (h + 1) = j.val := by omega
          simp only [hj0, h1, h2, h3, h4, hsub, ↓reduceDIte, ↓reduceIte]
          by_cases hjJ : j.val ∈ J
          · simp only [hjJ, ↓reduceDIte]
            have hfin : (⟨2 * h + (h + (1 + j.val)), by omega⟩ : Fin (2 * (2 * h))) =
                yVar (2 * h) (h + j.val + 1) (by have := hJ_range j.val hjJ; omega) :=
              Fin.ext (by dsimp [yVar]; omega)
            rw [hfin]
            cases inPrefix π k (yVar (2 * h) (h + j.val + 1) _) <;> rfl
          · simp [hjJ]
      have hUp_eq : natOfBits (h - 1) yUp = 2 ^ (h - 1) - natOfBits (h - 1) (yBitVec f₁ f₂) := by
        omega
      rw [hlo, Nat.zero_add, hbitH]
      change 2 ^ h * (1 + 2 ^ 1 * natOfBits (h - 1) yUp) = _
      rw [hUp_eq, Nat.pow_one]
      have h2h_eq : 2 ^ h = 2 * 2 ^ (h - 1) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hleH : natOfBits (h - 1) (yBitVec f₁ f₂) ≤ 2 ^ (h - 1) :=
        Nat.le_trans (Nat.le_of_lt hb2.2) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mul_comm (2 ^ h)]
      congr 1
      omega
  have hmul_iff : ∀ f₁ f₂ : {j // j ∈ J} → Bool,
      mulMSB (2 * h) (build f₁ f₂) =
        decide (natOfBits (h - 1) (yBitVec f₁ f₂) ≤ natOfBits (h - 1) (xBitVec f₁ f₂)) := by
    intro f₁ f₂
    obtain ⟨hx, hy, h1pos, h1lt, _, h2lt⟩ := hxy f₁ f₂
    unfold mulMSB
    have hn0 : 2 * h ≠ 0 := by omega
    simp only [hn0, ↓reduceIte, hx, hy]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [show 2 * (2 * h) - 1 = 4 * h - 1 by omega, bollig08_claim2 (by omega) h1pos h1lt]
    have hbase : 2 ^ (2 * h) - natOfBits (h - 1) (xBitVec f₁ f₂) * 2 ^ (h + 1) + 2 ^ h =
        (2 ^ h - 2 * natOfBits (h - 1) (xBitVec f₁ f₂) + 1) * 2 ^ h := by
      have h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [show 2 * h = h + h by omega, Nat.pow_add]
      rw [h1, h2, Nat.add_mul, Nat.one_mul, Nat.sub_mul,
          show natOfBits (h - 1) (xBitVec f₁ f₂) * (2 * 2 ^ h) =
            2 * natOfBits (h - 1) (xBitVec f₁ f₂) * 2 ^ h by ring]
    rw [hbase, Nat.mul_le_mul_right_iff (Nat.two_pow_pos h)]
    have h2l1 : 2 * natOfBits (h - 1) (xBitVec f₁ f₂) ≤ 2 ^ h := by
      have : 2 ^ (h / 2 - 1) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 * 2 ^ (h - 1) = 2 ^ h := by
        conv_rhs => rw [show h = (h - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have h2l2 : 2 * natOfBits (h - 1) (yBitVec f₁ f₂) ≤ 2 ^ h := by
      have : 2 ^ (h / 2 - 1) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 * 2 ^ (h - 1) = 2 ^ h := by
        conv_rhs => rw [show h = (h - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]
      omega
    omega
  have hcard := cofactors_ge_of_fooling_family π (mulMSB (2 * h)) hk build
    (fun a b v hlt => by
      have hp : inPrefix π k v = true := decide_eq_true hlt
      dsimp only [build]; simp only [hp, ↓reduceIte])
    (fun a b v hge => by
      have hp : inPrefix π k v = false := decide_eq_false (by omega)
      dsimp only [build]; simp only [hp, Bool.false_eq_true, ↓reduceIte])
    (fun a => by
      rw [hmul_iff]
      have heq : yBitVec a a = xBitVec a a := by
        funext i; dsimp only [xBitVec, yBitVec]
        split_ifs <;> rfl
      rw [heq]; simp)
    (fun a b hne => by
      -- Pick the largest index `j* ∈ J` where `a j* ≠ b j*`.
      let D := J.filter fun j => if hj : j ∈ J then a ⟨j, hj⟩ ≠ b ⟨j, hj⟩ else false
      have hD : D.Nonempty := by
        by_contra hempty
        apply hne; funext ⟨j, hj⟩; by_contra hdiff
        exact hempty ⟨j, Finset.mem_filter.mpr ⟨hj, by simp [hj, hdiff]⟩⟩
      let jStar := D.max' hD
      have hjStar_D : jStar ∈ D := Finset.max'_mem D hD
      have hjStar_J : jStar ∈ J := (Finset.mem_filter.mp hjStar_D).1
      have hjStar_ne : a ⟨jStar, hjStar_J⟩ ≠ b ⟨jStar, hjStar_J⟩ := by
        have h := (Finset.mem_filter.mp hjStar_D).2
        simp only [hjStar_J, ↓reduceDIte] at h; exact h
      have hjStar_lt : jStar < h - 1 := by have := hJ_range jStar hjStar_J; omega
      -- Helper: if `f₁ j* = false`, `f₂ j* = true`, and `f₁, f₂` agree above `j*`, then
      -- either `build f₁ f₂` or `build f₂ f₁` gives `mulMSB = false`.
      have hsep_dir : ∀ f₁ f₂ : {j // j ∈ J} → Bool,
          f₁ ⟨jStar, hjStar_J⟩ = false → f₂ ⟨jStar, hjStar_J⟩ = true →
          (∀ j (hj : j ∈ J), jStar < j → f₁ ⟨j, hj⟩ = f₂ ⟨j, hj⟩) →
          mulMSB (2 * h) (build f₁ f₂) = false ∨ mulMSB (2 * h) (build f₂ f₁) = false := by
        intro f₁ f₂ hf1 hf2 hagree
        let vx := xVar (2 * h) (h + jStar) (by have := hJ_range jStar hjStar_J; omega)
        let vy := yVar (2 * h) (h + jStar + 1) (by have := hJ_range jStar hjStar_J; omega)
        have hsep := hJ_sep jStar hjStar_J
        have hhi_eq : ∀ g₁ g₂ : {j // j ∈ J} → Bool,
            (∀ j (hj : j ∈ J), jStar < j → g₁ ⟨j, hj⟩ = g₂ ⟨j, hj⟩) →
            ∀ i : Fin (h - 1), jStar < i.val → xBitVec g₁ g₂ i = yBitVec g₁ g₂ i := by
          intro g₁ g₂ hag i hi
          dsimp only [xBitVec, yBitVec]
          have hi0 : i.val ≠ 0 := by omega
          simp only [hi0, ↓reduceIte]
          by_cases hj : i.val ∈ J
          · simp only [hj, ↓reduceDIte]
            rw [hag i.val hj hi]; split_ifs <;> rfl
          · simp [hj]
        have hj0 : jStar ≠ 0 := by have := hJ_range jStar hjStar_J; omega
        cases hxP : inPrefix π k vx
        · -- `vx ∉ S`, so `vy ∈ S`: `build f₂ f₁` has `x_{j*} = f₁ j* = false`, `y_{j*} = f₂ j* = true`.
          have hyP : inPrefix π k vy = true := by
            cases hy : inPrefix π k vy
            · exact False.elim (hsep (hxP.trans hy.symm))
            · rfl
          right; rw [hmul_iff]; apply decide_eq_false; push Not
          refine natOfBits_lt_of_highest_diff ⟨jStar, hjStar_lt⟩
            (hhi_eq f₂ f₁ fun j hj hgt => (hagree j hj hgt).symm) ?_ ?_
          · dsimp only [xBitVec]; simp only [hj0, hjStar_J, ↓reduceIte, ↓reduceDIte]
            change (if inPrefix π k vx then _ else _) = false
            simp [hxP, hf1]
          · dsimp only [yBitVec]; simp only [hj0, hjStar_J, ↓reduceIte, ↓reduceDIte]
            change (if inPrefix π k vy then _ else _) = true
            simp [hyP, hf2]
        · -- `vx ∈ S`, so `vy ∉ S`: `build f₁ f₂` has `x_{j*} = f₁ j* = false`, `y_{j*} = f₂ j* = true`.
          have hyP : inPrefix π k vy = false := by
            cases hy : inPrefix π k vy
            · rfl
            · exact False.elim (hsep (hxP.trans hy.symm))
          left; rw [hmul_iff]; apply decide_eq_false; push Not
          refine natOfBits_lt_of_highest_diff ⟨jStar, hjStar_lt⟩ (hhi_eq f₁ f₂ hagree) ?_ ?_
          · dsimp only [xBitVec]; simp only [hj0, hjStar_J, ↓reduceIte, ↓reduceDIte]
            change (if inPrefix π k vx then _ else _) = false
            simp [hxP, hf1]
          · dsimp only [yBitVec]; simp only [hj0, hjStar_J, ↓reduceIte, ↓reduceDIte]
            change (if inPrefix π k vy then _ else _) = true
            simp [hyP, hf2]
      have hagree_ab : ∀ j (hj : j ∈ J), jStar < j → a ⟨j, hj⟩ = b ⟨j, hj⟩ := by
        intro j hj hgt; by_contra hdiff
        have hm : j ∈ D := Finset.mem_filter.mpr ⟨hj, by simp [hj, hdiff]⟩
        exact absurd hgt (not_lt.mpr (Finset.le_max' D j hm))
      cases ha : a ⟨jStar, hjStar_J⟩
      · have hb : b ⟨jStar, hjStar_J⟩ = true := by cases h : b ⟨jStar, hjStar_J⟩ <;> simp_all
        exact hsep_dir a b ha hb hagree_ab
      · have hb : b ⟨jStar, hjStar_J⟩ = false := by cases h : b ⟨jStar, hjStar_J⟩ <;> simp_all
        rcases hsep_dir b a hb ha (fun j hj hgt => (hagree_ab j hj hgt).symm) with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2)
  have hcard_fun : Fintype.card ({j // j ∈ J} → Bool) = 2 ^ J.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hcard_fun] at hcard
  exact hcard

/-- **Bollig (`2008`) `Lemma 1` (OBDD Form):**
Any well-ordered `OBDD (2 * (2 * h))` computing `mulMSB (2 * h)` under `π` with `J.card`
separated `(x_{h+j}, y_{h+j+1})` pairs (`1 ≤ j ≤ h / 2 - 2`) has size at least `2 ^ J.card`. -/
theorem bollig08_lemma1_obdd_lb {h : Nat} (hh : 4 ≤ h)
    (π : Equiv.Perm (Fin (2 * (2 * h)))) (G : OBDD (2 * (2 * h)))
    (hwo : WellOrdered π G) (heval : ∀ z, evalOBDD G z = mulMSB (2 * h) z)
    {k : Nat} (hk : k ≤ 2 * (2 * h)) (J : Finset Nat)
    (hJ_range : ∀ j ∈ J, 1 ≤ j ∧ j ≤ h / 2 - 2)
    (hJ_sep : ∀ j (hj : j ∈ J),
      IsSeparated π k
        (xVar (2 * h) (h + j) (by have := hJ_range j hj; omega))
        (yVar (2 * h) (h + j + 1) (by have := hJ_range j hj; omega))) :
    2 ^ J.card ≤ G.size := by
  have hc := bollig08_lemma1_cofactors_lb hh π hk J hJ_range hJ_sep
  have hlb := obdd_size_ge_distinct_cofactors hwo hk
  rw [funext heval] at hlb
  exact Nat.le_trans hc hlb

/-! ## Section 4: Balanced Cut Existence & Bryant Cross-Half Shift-Pigeonhole Lemma -/

/-- Set of `w`-indices `j ∈ {0, ..., m - 1}` whose variable `x_{h + j}` lies in the first `k`
variables of ordering `π`. -/
def wPrefixSet (h m : Nat) (π : Equiv.Perm (Fin (2 * (2 * h)))) (k : Nat) : Finset Nat :=
  (Finset.range m).filter fun j =>
    if hj : h + j < 2 * h then inPrefix π k (xVar (2 * h) (h + j) hj) = true else false

/-- **Balanced Cut Existence:**
For any `m ≤ h` and any variable ordering `π : Equiv.Perm (Fin (2 * (2 * h)))`, there exists a
cut `k ≤ 4 * h` placing exactly `m / 2` variables of `{w_0, ..., w_{m-1}}` in the prefix. -/
theorem exists_balanced_w_cut {h m : Nat} (hm : m ≤ h)
    (π : Equiv.Perm (Fin (2 * (2 * h)))) :
    ∃ k : Nat, k ≤ 2 * (2 * h) ∧ (wPrefixSet h m π k).card = m / 2 := by
  have hstep : ∀ k : Nat, k < 2 * (2 * h) →
      (wPrefixSet h m π (k + 1)).card ≤ (wPrefixSet h m π k).card + 1 := by
    intro k hk; let v := π ⟨k, hk⟩
    have hsub : wPrefixSet h m π (k + 1) ⊆ insert (v.val - h) (wPrefixSet h m π k) := by
      intro j hj; simp only [wPrefixSet, Finset.mem_filter, Finset.mem_range] at hj
      have hjh : h + j < 2 * h := by omega
      simp only [hjh, ↓reduceDIte, inPrefix, decide_eq_true_eq] at hj
      by_cases hlt : (π.symm (xVar (2 * h) (h + j) hjh)).val < k
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj.1, by simp [hjh, inPrefix, hlt]⟩)
      · have hfin : π.symm (xVar (2 * h) (h + j) hjh) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        have hv_eq : xVar (2 * h) (h + j) hjh = v := by simpa [v] using congrArg π hfin
        have hjv : j = v.val - h := by have := congrArg Fin.val hv_eq; dsimp [xVar] at this; omega
        rw [hjv]; exact Finset.mem_insert_self _ _
    exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have h0 : (wPrefixSet h m π 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj; simp only [wPrefixSet, Finset.mem_filter, Finset.mem_range] at hj
    simp [show h + j < 2 * h by omega, inPrefix] at hj
  have hfull : (wPrefixSet h m π (2 * (2 * h))).card = m := by
    have heq : wPrefixSet h m π (2 * (2 * h)) = Finset.range m := by
      ext j; simp only [wPrefixSet, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hj; simp [show h + j < 2 * h by omega, inPrefix]
    rw [heq, Finset.card_range]
  have hivt : ∀ n : Nat, n ≤ 2 * (2 * h) → m / 2 ≤ (wPrefixSet h m π n).card →
      ∃ k ≤ n, (wPrefixSet h m π k).card = m / 2 := by
    intro n; induction n with
    | zero => intro _ hge; rw [h0] at hge; exact ⟨0, Nat.le_refl 0, by omega⟩
    | succ n ih =>
      intro hn hge
      by_cases hprev : m / 2 ≤ (wPrefixSet h m π n).card
      · obtain ⟨k, hkn, hk_eq⟩ := ih (by omega) hprev; exact ⟨k, by omega, hk_eq⟩
      · have hs := hstep n (by omega); exact ⟨n + 1, Nat.le_refl _, by omega⟩
  exact hivt (2 * (2 * h)) (Nat.le_refl _) (by rw [hfull]; omega)

/-- Cross-half separated shift pairs at distance `d`: indices `0 ≤ i < m / 2` with
`m / 2 ≤ i + d < m` where `i` and `i + d` lie on opposite sides of `I_S`. -/
def shiftPairs (m : Nat) (I_S : Finset Nat) (d : Nat) : Finset Nat :=
  (Finset.range (m / 2)).filter fun i =>
    m / 2 ≤ i + d ∧ i + d < m ∧ decide (i ∈ I_S) ≠ decide (i + d ∈ I_S)

/-- Every shift pair set `shiftPairs m I_S d` has cardinality at most `d` and strictly separated
windows (`j < i + d` for all `i, j ∈ shiftPairs m I_S d`). -/
theorem shiftPairs_bounds (m : Nat) (I_S : Finset Nat) (d : Nat) :
    (shiftPairs m I_S d).card ≤ d ∧
    ∀ i ∈ shiftPairs m I_S d, ∀ j ∈ shiftPairs m I_S d, j < i + d := by
  constructor
  · have hsub : shiftPairs m I_S d ⊆ Finset.Ico (m / 2 - d) (m / 2) := by
      intro i hi
      simp only [shiftPairs, Finset.mem_filter, Finset.mem_range] at hi
      exact Finset.mem_Ico.mpr ⟨by omega, hi.1⟩
    calc (shiftPairs m I_S d).card
        ≤ (Finset.Ico (m / 2 - d) (m / 2)).card := Finset.card_le_card hsub
      _ = m / 2 - (m / 2 - d) := Nat.card_Ico _ _
      _ ≤ d := by omega
  · intro i hi j hj
    simp only [shiftPairs, Finset.mem_filter, Finset.mem_range] at hi hj
    omega

/-- **Bryant (`1991`) Cross-Half Shift-Pigeonhole Lemma:**
For every `m ≥ 2` and every subset `I_S ⊆ Finset.range m` of size `m / 2`, there exists a shift
distance `1 ≤ d < m` such that `m ≤ 8 * (shiftPairs m I_S d).card`. -/
theorem bryant_shift_pigeonhole {m : Nat} (hm : 2 ≤ m) (I_S : Finset Nat)
    (hsub : I_S ⊆ Finset.range m) (hcard : I_S.card = m / 2) :
    ∃ d : Nat, 1 ≤ d ∧ d < m ∧ m ≤ 8 * (shiftPairs m I_S d).card := by
  classical
  let half := m / 2
  let A := I_S.filter (· < half)
  let B := (Finset.range half).filter (· ∉ I_S)
  let C := I_S.filter (fun j => ¬ (j < half))
  let D := (Finset.Ico half m).filter (· ∉ I_S)
  have hcard_split : ∀ (S : Finset Nat) (P : Nat → Prop) [DecidablePred P],
      (S.filter P).card + (S.filter (fun x => ¬ P x)).card = S.card := by
    intro S P _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
        Finset.filter_union_filter_not_eq]
  have hAC : A.card + C.card = half := by rw [hcard_split I_S (· < half), hcard]
  have hAB : A.card + B.card = half := by
    have hA_eq : A = (Finset.range half).filter (· ∈ I_S) := by
      ext x; simp only [A, Finset.mem_filter, Finset.mem_range]; tauto
    rw [hA_eq, hcard_split (Finset.range half) (· ∈ I_S), Finset.card_range]
  have hCD : C.card + D.card = m - half := by
    have hC_eq : C = (Finset.Ico half m).filter (· ∈ I_S) := by
      ext x; simp only [C, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨fun ⟨hxI, hxge⟩ => ⟨⟨by omega, Finset.mem_range.mp (hsub hxI)⟩, hxI⟩,
        fun ⟨⟨hxge, _⟩, hxI⟩ => ⟨hxI, by omega⟩⟩
    rw [hC_eq, hcard_split (Finset.Ico half m) (· ∈ I_S), Nat.card_Ico]
  -- Count all cross-half separated pairs `(i, j) ∈ [0, half) × [half, m)`.
  let cross := ((Finset.range half) ×ˢ (Finset.Ico half m)).filter fun p =>
    decide (p.1 ∈ I_S) ≠ decide (p.2 ∈ I_S)
  have hcross_eq_union : cross = (A ×ˢ D) ∪ (B ×ˢ C) := by
    ext ⟨i, j⟩
    simp only [cross, A, B, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Ico]
    by_cases hiI : i ∈ I_S <;> by_cases hjI : j ∈ I_S
    · simp [hiI, hjI]
    · simp [hiI, hjI]
    · have hj_lt : j < m := Finset.mem_range.mp (hsub hjI)
      simp only [hiI, hjI, decide_false, decide_true, ne_eq, Bool.false_eq_true, not_false_eq_true,
        and_true, false_and, true_and, false_or]
      constructor <;> intro h <;> rcases h with ⟨h1, h2⟩ <;> omega
    · simp [hiI, hjI]
  have hdisj : Disjoint (A ×ˢ D) (B ×ˢ C) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [A, B, Finset.mem_product, Finset.mem_filter] at h1 h2
    exact h2.1.2 h1.1.1
  have hcross_card : cross.card = A.card * D.card + B.card * C.card := by
    rw [hcross_eq_union, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  -- Partition `cross` by distance `d = j - i ∈ Finset.Ico 1 m`.
  have hsum_eq : ∑ d ∈ Finset.Ico 1 m, (shiftPairs m I_S d).card = cross.card := by
    have hbi : cross = (Finset.Ico 1 m).biUnion fun d =>
        (shiftPairs m I_S d).image fun i => (i, i + d) := by
      ext ⟨i, j⟩
      simp only [cross, shiftPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj1, hj2⟩, hsep⟩
        exact ⟨j - i, ⟨by omega, by omega⟩, i, ⟨hi, by omega, by omega, by
          rwa [show i + (j - i) = j by omega]⟩, rfl, by omega⟩
      · rintro ⟨d, _, i', ⟨hi', h1, h2, hsep⟩, rfl, rfl⟩
        exact ⟨⟨hi', h1, h2⟩, hsep⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
    · intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨i₁, _, h1eq⟩ := h1; obtain ⟨i₂, _, h2eq⟩ := h2
      have := Prod.mk.inj h1eq; have := Prod.mk.inj h2eq
      omega
  -- Quadratic lower bound: `8 * cross.card ≥ m * (m - 1) + 1 > (m - 1) * (m - 1)`.
  have h8cross : (m - 1) * m ≤ 8 * cross.card := by
    rw [hcross_card]
    have hBc : B.card = half - A.card := by omega
    have hCc : C.card = half - A.card := by omega
    have hDc : D.card = A.card + (m % 2) := by omega
    rw [hBc, hCc, hDc]
    have hm_split : m = 2 * half + m % 2 := by omega
    have hmod2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod2 with hm0 | hm1
    · rw [hm0, Nat.add_zero] at hm_split ⊢
      have hsq : 4 * (A.card * A.card + (half - A.card) * (half - A.card)) ≥ 2 * half * half := by
        zify [show A.card ≤ half by omega]
        nlinarith [sq_nonneg ((2 : Int) * A.card - half)]
      rw [hm_split]
      have hle : (2 * half - 1) * (2 * half) ≤ (2 * half) * (2 * half) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      nlinarith
    · rw [hm1] at hm_split ⊢
      have hsq : 8 * (A.card * (A.card + 1) + (half - A.card) * (half - A.card)) ≥
          (2 * half + 1) * (2 * half) := by
        zify [show A.card ≤ half by omega]
        have hodd : ((4 : Int) * A.card - 2 * half + 1) ^ 2 ≥ 1 := by
          by_cases hpos : (4 : Int) * A.card - 2 * half + 1 ≥ 1
          · nlinarith
          · have hneg : (4 : Int) * A.card - 2 * half + 1 ≤ -1 := by omega
            nlinarith
        nlinarith
      rw [hm_split, Nat.add_sub_cancel]; nlinarith
  -- Pigeonhole over the `m - 1` values `d ∈ Finset.Ico 1 m`.
  by_contra hall
  push Not at hall
  have hsum_lt : 8 * ∑ d ∈ Finset.Ico 1 m, (shiftPairs m I_S d).card < (m - 1) * m := by
    rw [Finset.mul_sum]
    have hle : ∑ d ∈ Finset.Ico 1 m, 8 * (shiftPairs m I_S d).card ≤
        ∑ _d ∈ Finset.Ico 1 m, (m - 1) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' := Finset.mem_Ico.mp hd
      have hlt := hall d hd'.1 hd'.2
      omega
    have hcard_ico : (Finset.Ico 1 m).card = m - 1 := Nat.card_Ico 1 m
    rw [Finset.sum_const, hcard_ico, smul_eq_mul] at hle
    have : (m - 1) * (m - 1) < (m - 1) * m :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  rw [hsum_eq] at hsum_lt
  omega

/-! ## Section 5: Wegener Squaring Decomposition & `[BOLLIG08-E1]` Refutation / Repair -/

private theorem two_pow_d_add_one_lt {d m : Nat} (hd1 : 1 ≤ d) (hdm : d < m) :
    2 ^ d + 1 < 2 ^ m := by
  have hdle : 2 ^ d ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Nat.pow_succ]; omega
  have hpos : 2 ≤ 2 ^ (m - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega); simpa using this
  omega

/-- **Wegener Squaring Threshold Equivalence (`Case 2` Core Engine):**
For even `n = 2 * h` with `m ≥ 1`, `9 * m + 9 ≤ h`, `1 ≤ d < m`, `1 ≤ w < 2 ^ m`, and
`r' < 2 ^ (2 * m)`, any assignment `z` realizing `x = 2^(2h-1) + ((2^d + 1) * 2^(2m+2) + w) * 2^h`
and `y = 2^(2h) - ℓ * 2^(h+1) + (2^d + 1)^2 * 2^(4m+6) + r' * 2^(2m+5) + (2^(2m) - 1) * 2^2`
satisfies **`mulMSB (2 * h) z = decide ((2 ^ d + 1) * w ≤ r')`**. -/
theorem wegenerSquare_mulMSB_iff {h m d w r' : Nat} (hm : 1 ≤ m) (hh : 9 * m + 9 ≤ h)
    (hd1 : 1 ≤ d) (hdm : d < m) (hw1 : 1 ≤ w) (hwm : w < 2 ^ m)
    (z : Fin (2 * (2 * h)) → Bool)
    (hx : xVal (2 * h) z = 2 ^ (2 * h - 1) + ((2 ^ d + 1) * 2 ^ (2 * m + 2) + w) * 2 ^ h)
    (hy : yVal (2 * h) z =
      2 ^ (2 * h) - ((2 ^ d + 1) * 2 ^ (2 * m + 2) + w) * 2 ^ (h + 1) +
        ((2 ^ d + 1) ^ 2 * 2 ^ (4 * m + 6) + r' * 2 ^ (2 * m + 5) + (2 ^ (2 * m) - 1) * 2 ^ 2)) :
    mulMSB (2 * h) z = decide ((2 ^ d + 1) * w ≤ r') := by
  set u := 2 ^ d + 1
  set ℓ := u * 2 ^ (2 * m + 2) + w
  have hu_lt : u < 2 ^ m := two_pow_d_add_one_lt hd1 hdm
  have hℓ_lt : ℓ < 2 ^ (3 * m + 2) := by
    have hpow : 2 ^ (3 * m + 2) = 2 ^ m * 2 ^ (2 * m + 2) := by
      rw [← Nat.pow_add, show m + (2 * m + 2) = 3 * m + 2 by omega]
    have hu_le : u + 1 ≤ 2 ^ m := hu_lt
    have hmul : (u + 1) * 2 ^ (2 * m + 2) ≤ 2 ^ m * 2 ^ (2 * m + 2) :=
      Nat.mul_le_mul_right _ hu_le
    have hw_lt' : w < 2 ^ (2 * m + 2) :=
      Nat.lt_of_lt_of_le hwm (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hℓ_claim1 : ℓ ≤ 2 ^ (h / 3 - 1) :=
    Nat.le_trans (Nat.le_of_lt hℓ_lt) (Nat.pow_le_pow_right (by omega) (by omega))
  -- Exact algebraic expansion of `4 * ℓ ^ 2`.
  have h4ℓsq : 4 * ℓ ^ 2 =
      u ^ 2 * 2 ^ (4 * m + 6) + (u * w) * 2 ^ (2 * m + 5) + w ^ 2 * 2 ^ 2 := by
    have h1 : 2 ^ (4 * m + 6) = 4 * (2 ^ (2 * m + 2)) ^ 2 := by
      rw [← Nat.pow_mul,
          show (4 : Nat) * 2 ^ ((2 * m + 2) * 2) = 2 ^ 2 * 2 ^ ((2 * m + 2) * 2) by rfl,
          ← Nat.pow_add, show 2 + (2 * m + 2) * 2 = 4 * m + 6 by omega]
    have h2 : 2 ^ (2 * m + 5) = 8 * 2 ^ (2 * m + 2) := by
      rw [show (8 : Nat) * 2 ^ (2 * m + 2) = 2 ^ 3 * 2 ^ (2 * m + 2) by rfl,
          ← Nat.pow_add, show 3 + (2 * m + 2) = 2 * m + 5 by omega]
    rw [h1, h2]; dsimp only [ℓ]; ring
  -- Key strict inequality `w ^ 2 < 2 ^ (2 * m) - 1` (so `(2^(2m) - 1) * 4` beats `w^2 * 4` yet
  -- stays strictly below `2 ^ (2 * m + 5)`!).
  have hw2_lt : w ^ 2 < 2 ^ (2 * m) - 1 := by
    have hwle : w ≤ 2 ^ m - 1 := by omega
    have hpow : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [show 2 * m = m + m by omega, Nat.pow_add]
    have h2m_ge : 2 ≤ 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; simpa using this
    have hsq : w ^ 2 ≤ (2 ^ m - 1) ^ 2 := Nat.pow_le_pow_left hwle 2
    have hexp : (2 ^ m - 1) ^ 2 + 2 * 2 ^ m = 2 ^ (2 * m) + 1 := by
      rw [hpow]; zify [show 1 ≤ 2 ^ m by omega]; ring
    omega
  unfold mulMSB
  have hn0 : 2 * h ≠ 0 := by omega
  simp only [hn0, ↓reduceIte, hx, hy]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [show 2 * (2 * h) - 1 = 4 * h - 1 by omega, bollig08_claim1 (by omega) hℓ_claim1]
  have hpow_cmp : (2 ^ (2 * m) - 1) * 2 ^ 2 < 2 ^ (2 * m + 5) := by
    have h1 : 2 ^ (2 * m + 5) = 2 ^ (2 * m) * 32 := by rw [Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    omega
  rw [h4ℓsq]
  set base := 2 ^ (2 * h) - ℓ * 2 ^ (h + 1)
  constructor
  · intro hle
    by_contra hlt
    have hstep : r' + 1 ≤ u * w := by omega
    have hmul : (r' + 1) * 2 ^ (2 * m + 5) ≤ (u * w) * 2 ^ (2 * m + 5) :=
      Nat.mul_le_mul_right _ hstep
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · intro hle
    have hmul : (u * w) * 2 ^ (2 * m + 5) ≤ r' * 2 ^ (2 * m + 5) := Nat.mul_le_mul_right _ hle
    omega

/-- Concrete bit-level assignment realizing the Wegener squaring layout (`Case 2`) for even
`n = 2 * h`:
- `x` encodes `2^(2h-1) + ((2^d + 1) * 2^(2m+2) + w) * 2^h` (with `w` from `wBits`);
- `y` upper bits `[h+1 .. h+m]` come from `yWBits` (two's-complement companion of `wBits`),
  `[h+m+1 .. h+2m+2]` are `1`, `[h+2m+3 .. h+3m+2]` complement `u = 2^d + 1` (`[BOLLIG08-E1]`),
  `[h+3m+3 .. 2h-1]` are `1`;
- `y` lower bits `[2 .. 2m+1]` are `1`, `[2m+5 .. 4m+4]` come from `rBits`, and `[4m+6 .. 6m+5]`
  encode `u^2 = (2^d + 1)^2` via exact `Nat.testBit` (`[BOLLIG08-E1]`). -/
def wegenerAssign (h m d : Nat) (wBits yWBits : Fin m → Bool) (rBits : Fin (2 * m) → Bool) :
    Fin (2 * (2 * h)) → Bool :=
  fun v =>
    if v.val < 2 * h then
      if v.val = 2 * h - 1 then true
      else if h1 : h ≤ v.val ∧ v.val < h + m then wBits ⟨v.val - h, by omega⟩
      else if v.val = h + 2 * m + 2 then true
      else if v.val = h + 2 * m + 2 + d then true
      else false
    else
      let j := v.val - 2 * h
      if 2 ≤ j ∧ j ≤ 2 * m + 1 then true
      else if h2 : 2 * m + 5 ≤ j ∧ j < 4 * m + 5 then rBits ⟨j - (2 * m + 5), by omega⟩
      else if 4 * m + 6 ≤ j ∧ j < 6 * m + 6 then Nat.testBit ((2 ^ d + 1) ^ 2) (j - (4 * m + 6))
      else if h3 : h + 1 ≤ j ∧ j < h + m + 1 then yWBits ⟨j - (h + 1), by omega⟩
      else if h + m + 1 ≤ j ∧ j ≤ h + 2 * m + 2 then true
      else if h + 2 * m + 3 ≤ j ∧ j ≤ h + 3 * m + 2 then
        decide (j ≠ h + 2 * m + 3 ∧ j ≠ h + 2 * m + 3 + d)
      else if h + 3 * m + 3 ≤ j then true
      else false

private def wegenerℓBits (m d : Nat) (wBits : Fin m → Bool) : Fin (3 * m + 2) → Bool := fun i =>
  if hi : i.val < m then wBits ⟨i.val, hi⟩
  else if i.val = 2 * m + 2 ∨ i.val = 2 * m + 2 + d then true else false

private def wegenerℓComp (m d : Nat) (yWBits : Fin m → Bool) : Fin (3 * m + 2) → Bool := fun i =>
  if hi : i.val < m then yWBits ⟨i.val, hi⟩
  else if i.val < 2 * m + 2 then true
  else decide (i.val ≠ 2 * m + 2 ∧ i.val ≠ 2 * m + 2 + d)

private theorem wegenerℓBits_val {m d : Nat} (hd1 : 1 ≤ d) (hdm : d < m) (wBits : Fin m → Bool) :
    natOfBits (3 * m + 2) (wegenerℓBits m d wBits) =
      (2 ^ d + 1) * 2 ^ (2 * m + 2) + natOfBits m wBits := by
  have hsp : 3 * m + 2 = (2 * m + 2) + m := by omega
  rw [natOfBits_cast hsp, natOfBits_add]
  have hlow : natOfBits (2 * m + 2) (fun i => wegenerℓBits m d wBits ⟨i.val, by omega⟩) =
      natOfBits m wBits := by
    have hsp2 : 2 * m + 2 = m + (m + 2) := by omega
    rw [natOfBits_cast hsp2, natOfBits_add]
    have h1 : (fun i : Fin m => wegenerℓBits m d wBits ⟨i.val, by omega⟩) = wBits := by
      funext i; simp [wegenerℓBits, i.isLt]
    have h2 : natOfBits (m + 2) (fun i => wegenerℓBits m d wBits ⟨m + i.val, by omega⟩) = 0 := by
      unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
      have hge : ¬ (m + i.val < m) := by omega
      have hne1 : m + i.val ≠ 2 * m + 2 := by omega
      have hne2 : m + i.val ≠ 2 * m + 2 + d := by omega
      simp [wegenerℓBits, hge, hne1, hne2]
    rw [h1, h2, Nat.mul_zero, Nat.add_zero]
  have hup : natOfBits m (fun i => wegenerℓBits m d wBits ⟨2 * m + 2 + i.val, by omega⟩) =
      2 ^ d + 1 := by
    unfold natOfBits
    have hpt : ∀ i : Fin m,
        (if wegenerℓBits m d wBits ⟨2 * m + 2 + i.val, by omega⟩ = true then 2 ^ i.val else 0) =
        (if i = ⟨0, by omega⟩ then 1 else 0) + (if i = ⟨d, hdm⟩ then 2 ^ d else 0) := by
      intro i; dsimp only [wegenerℓBits]
      have hge : ¬ (2 * m + 2 + i.val < m) := by omega
      simp only [hge, ↓reduceDIte]
      by_cases hi0 : i.val = 0
      · have h1 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h2 : i ≠ ⟨d, hdm⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
        have hc : 2 * m + 2 + i.val = 2 * m + 2 ∨ 2 * m + 2 + i.val = 2 * m + 2 + d :=
          Or.inl (by omega)
        simp only [hc, h2, ↓reduceIte]
        simp only [h1, ↓reduceIte, Nat.pow_zero, Nat.add_zero]
      · by_cases hid : i.val = d
        · have h1 : i = ⟨d, hdm⟩ := Fin.ext hid
          have h2 : i ≠ ⟨0, by omega⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
          have hc : 2 * m + 2 + i.val = 2 * m + 2 ∨ 2 * m + 2 + i.val = 2 * m + 2 + d :=
            Or.inr (by omega)
          simp only [hc, h2, ↓reduceIte]
          simp only [h1, ↓reduceIte, Nat.zero_add]
        · have hne0 : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
          have hned : i ≠ ⟨d, hdm⟩ := fun h => hid (congrArg Fin.val h)
          have hnc : ¬ (2 * m + 2 + i.val = 2 * m + 2 ∨ 2 * m + 2 + i.val = 2 * m + 2 + d) := by
            omega
          simp only [hnc, hne0, hned, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [Nat.add_comm]
  rw [hlow, hup, Nat.mul_comm, Nat.add_comm]

private theorem wegenerℓComp_sum {m d : Nat} (wBits yWBits : Fin m → Bool) (j₀ : Fin m)
    (hlo : ∀ j : Fin m, j.val < j₀.val → wBits j = false ∧ yWBits j = false)
    (hpiv : wBits j₀ = true ∧ yWBits j₀ = true)
    (hhi : ∀ j : Fin m, j₀.val < j.val → yWBits j = !wBits j) :
    natOfBits (3 * m + 2) (wegenerℓBits m d wBits) +
      natOfBits (3 * m + 2) (wegenerℓComp m d yWBits) = 2 ^ (3 * m + 2) := by
  refine natOfBits_two_complement (3 * m + 2) ⟨j₀.val, by omega⟩
    (wegenerℓBits m d wBits) (wegenerℓComp m d yWBits)
    (fun j hj => by
      dsimp only at hj
      have hjm : j.val < m := by omega
      have h0 := hlo ⟨j.val, hjm⟩ hj
      simp [wegenerℓBits, wegenerℓComp, hjm, h0.1, h0.2])
    ⟨by simp [wegenerℓBits, j₀.isLt, hpiv.1], by simp [wegenerℓComp, j₀.isLt, hpiv.2]⟩
    (fun j hj => by
      dsimp only at hj
      by_cases hjm : j.val < m
      · have hf := hhi ⟨j.val, hjm⟩ hj
        simp [wegenerℓBits, wegenerℓComp, hjm, hf]
      · by_cases hlt2 : j.val < 2 * m + 2
        · have hne1 : j.val ≠ 2 * m + 2 := by omega
          have hne2 : j.val ≠ 2 * m + 2 + d := by omega
          simp [wegenerℓBits, wegenerℓComp, hjm, hlt2, hne1, hne2]
        · dsimp only [wegenerℓBits, wegenerℓComp]
          simp only [hjm, hlt2, ↓reduceDIte, ↓reduceIte]
          by_cases h1 : j.val = 2 * m + 2
          · simp [h1]
          · by_cases h2 : j.val = 2 * m + 2 + d <;> simp [h1, h2])

private theorem wegenerAssign_xBit {h m d : Nat} (wBits yWBits : Fin m → Bool)
    (rBits : Fin (2 * m) → Bool) (j : Nat) (hj : j < 2 * h) :
    wegenerAssign h m d wBits yWBits rBits ⟨j, by omega⟩ =
      if j = 2 * h - 1 then true
      else if h1 : h ≤ j ∧ j < h + m then wBits ⟨j - h, by omega⟩
      else if j = h + 2 * m + 2 then true
      else if j = h + 2 * m + 2 + d then true
      else false := by
  dsimp only [wegenerAssign]; simp only [hj, ↓reduceIte]

private theorem wegenerAssign_xVal {h m d : Nat} (hh : 9 * m + 9 ≤ h) (hd1 : 1 ≤ d) (hdm : d < m)
    (wBits yWBits : Fin m → Bool) (rBits : Fin (2 * m) → Bool) :
    xVal (2 * h) (wegenerAssign h m d wBits yWBits rBits) =
      2 ^ (2 * h - 1) + ((2 ^ d + 1) * 2 ^ (2 * m + 2) + natOfBits m wBits) * 2 ^ h := by
  set z := wegenerAssign h m d wBits yWBits rBits
  unfold xVal
  have hsp1 : 2 * h = h + ((3 * m + 2) + ((h - 3 * m - 3) + 1)) := by omega
  have hlo : natOfBits h (fun i => z ⟨i.val, by omega⟩) = 0 := by
    unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
    have hz : z ⟨i.val, by omega⟩ = false := by
      dsimp only [z]; rw [wegenerAssign_xBit wBits yWBits rBits i.val (by omega)]
      split_ifs <;> first | rfl | omega
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
  have hmid : (fun i : Fin (3 * m + 2) => z ⟨h + i.val, by omega⟩) = wegenerℓBits m d wBits := by
    funext i; dsimp only [z, wegenerℓBits]
    rw [wegenerAssign_xBit wBits yWBits rBits (h + i.val) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; exact Fin.ext (by dsimp only; omega))
  have hgap : natOfBits (h - 3 * m - 3) (fun i => z ⟨h + (3 * m + 2 + i.val), by omega⟩) = 0 := by
    unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
    have hz : z ⟨h + (3 * m + 2 + i.val), by omega⟩ = false := by
      dsimp only [z]; rw [wegenerAssign_xBit wBits yWBits rBits (h + (3 * m + 2 + i.val)) (by omega)]
      split_ifs <;> first | rfl | omega
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
  have htop : z ⟨h + (3 * m + 2 + (Fin.last (h - 3 * m - 3)).val), by omega⟩ = true := by
    dsimp only [z, Fin.val_last]
    rw [wegenerAssign_xBit wBits yWBits rBits (h + (3 * m + 2 + (h - 3 * m - 3))) (by omega)]
    split_ifs <;> first | rfl | omega
  rw [natOfBits_cast hsp1, natOfBits_add, hlo, Nat.zero_add, natOfBits_add, hmid,
      wegenerℓBits_val hd1 hdm, natOfBits_succ_last]
  simp only [Fin.val_castSucc]
  rw [hgap, Nat.zero_add, htop]
  simp only [↓reduceIte]
  rw [Nat.mul_add, ← Nat.pow_add, ← Nat.pow_add,
      show h + (3 * m + 2 + (h - 3 * m - 3)) = 2 * h - 1 by omega,
      Nat.add_comm, Nat.mul_comm (2 ^ h)]

private theorem wegenerAssign_yBit {h m d : Nat} (wBits yWBits : Fin m → Bool)
    (rBits : Fin (2 * m) → Bool) (j : Nat) (hj : j < 2 * h) :
    wegenerAssign h m d wBits yWBits rBits ⟨2 * h + j, by omega⟩ =
      if 2 ≤ j ∧ j ≤ 2 * m + 1 then true
      else if h2 : 2 * m + 5 ≤ j ∧ j < 4 * m + 5 then rBits ⟨j - (2 * m + 5), by omega⟩
      else if 4 * m + 6 ≤ j ∧ j < 6 * m + 6 then Nat.testBit ((2 ^ d + 1) ^ 2) (j - (4 * m + 6))
      else if h3 : h + 1 ≤ j ∧ j < h + m + 1 then yWBits ⟨j - (h + 1), by omega⟩
      else if h + m + 1 ≤ j ∧ j ≤ h + 2 * m + 2 then true
      else if h + 2 * m + 3 ≤ j ∧ j ≤ h + 3 * m + 2 then
        decide (j ≠ h + 2 * m + 3 ∧ j ≠ h + 2 * m + 3 + d)
      else if h + 3 * m + 3 ≤ j then true
      else false := by
  dsimp only [wegenerAssign]
  have h1 : ¬ (2 * h + j < 2 * h) := by omega
  simp only [h1, Nat.add_sub_cancel_left, ↓reduceIte]

private theorem wegenerAssign_yZero {h m : Nat} (d : Nat) (hh : 9 * m + 9 ≤ h)
    (wBits yWBits : Fin m → Bool) (rBits : Fin (2 * m) → Bool) (j : Nat) (hj : j < 2 * h)
    (hcond : j < 2 ∨ (2 * m + 2 ≤ j ∧ j < 2 * m + 5) ∨ j = 4 * m + 5 ∨
      (6 * m + 6 ≤ j ∧ j ≤ h)) :
    wegenerAssign h m d wBits yWBits rBits ⟨2 * h + j, by omega⟩ = false := by
  rw [wegenerAssign_yBit wBits yWBits rBits j hj]; split_ifs <;> first | rfl | omega

private theorem wegenerAssign_yVal_lo {h m d : Nat} (hh : 9 * m + 9 ≤ h)
    (hd1 : 1 ≤ d) (hdm : d < m)
    (wBits yWBits : Fin m → Bool) (rBits : Fin (2 * m) → Bool) :
    natOfBits h (fun i => wegenerAssign h m d wBits yWBits rBits ⟨2 * h + i.val, by omega⟩) =
      (2 ^ d + 1) ^ 2 * 2 ^ (4 * m + 6) + natOfBits (2 * m) rBits * 2 ^ (2 * m + 5) +
        (2 ^ (2 * m) - 1) * 2 ^ 2 := by
  set z := wegenerAssign h m d wBits yWBits rBits
  have hc1 : natOfBits (2 * m + 2) (fun i => z ⟨2 * h + i.val, by omega⟩) =
      (2 ^ (2 * m) - 1) * 2 ^ 2 := by
    rw [natOfBits_cast (show 2 * m + 2 = 2 + 2 * m by omega), natOfBits_add]
    have hz : natOfBits 2 (fun i => z ⟨2 * h + i.val, by omega⟩) = 0 := by
      unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
      exact congrArg (fun b => if b = true then 2 ^ i.val else 0)
        (wegenerAssign_yZero d hh wBits yWBits rBits i.val (by omega) (by omega))
    have hones : (fun i : Fin (2 * m) => z ⟨2 * h + (2 + i.val), by omega⟩) = fun _ => true := by
      funext i; dsimp only [z]
      rw [wegenerAssign_yBit wBits yWBits rBits (2 + i.val) (by omega)]
      split_ifs <;> first | rfl | omega
    rw [hz, Nat.zero_add, hones, natOfBits_true, Nat.mul_comm]
  have hc2 : natOfBits (2 * m + 3) (fun i => z ⟨2 * h + ((2 * m + 2) + i.val), by omega⟩) =
      2 ^ 3 * natOfBits (2 * m) rBits := by
    rw [natOfBits_cast (show 2 * m + 3 = 3 + 2 * m by omega), natOfBits_add]
    have hz : natOfBits 3 (fun i => z ⟨2 * h + ((2 * m + 2) + i.val), by omega⟩) = 0 := by
      unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
      exact congrArg (fun b => if b = true then 2 ^ i.val else 0)
        (wegenerAssign_yZero d hh wBits yWBits rBits ((2 * m + 2) + i.val) (by omega) (by omega))
    have hr : (fun i : Fin (2 * m) => z ⟨2 * h + ((2 * m + 2) + (3 + i.val)), by omega⟩) = rBits := by
      funext i; dsimp only [z]
      rw [wegenerAssign_yBit wBits yWBits rBits ((2 * m + 2) + (3 + i.val)) (by omega)]
      split_ifs <;> try (exfalso; omega)
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hz, Nat.zero_add, hr]
  have hc3 : natOfBits (2 * m + 1) (fun i => z ⟨2 * h + ((4 * m + 5) + i.val), by omega⟩) =
      2 * (2 ^ d + 1) ^ 2 := by
    rw [natOfBits_cast (show 2 * m + 1 = 1 + 2 * m by omega), natOfBits_add]
    have hz : natOfBits 1 (fun i => z ⟨2 * h + ((4 * m + 5) + i.val), by omega⟩) = 0 := by
      unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
      exact congrArg (fun b => if b = true then 2 ^ i.val else 0)
        (wegenerAssign_yZero d hh wBits yWBits rBits ((4 * m + 5) + i.val) (by omega) (by omega))
    have hu : (fun i : Fin (2 * m) => z ⟨2 * h + ((4 * m + 5) + (1 + i.val)), by omega⟩) =
        bitsOfNat (2 * m) ((2 ^ d + 1) ^ 2) := by
      funext i; dsimp only [z, bitsOfNat]
      rw [wegenerAssign_yBit wBits yWBits rBits ((4 * m + 5) + (1 + i.val)) (by omega)]
      split_ifs <;> try (exfalso; omega)
      congr 1; omega
    have hu2_lt : (2 ^ d + 1) ^ 2 < 2 ^ (2 * m) := by
      have hsq := Nat.pow_lt_pow_left (two_pow_d_add_one_lt hd1 hdm) (by omega : 2 ≠ 0)
      rwa [← Nat.pow_mul, Nat.mul_comm] at hsq
    rw [hz, Nat.zero_add, hu, natOfBits_bitsOfNat hu2_lt, Nat.pow_one]
  have hc4 : natOfBits (h - (6 * m + 6)) (fun i => z ⟨2 * h + ((6 * m + 6) + i.val), by omega⟩) = 0 := by
    unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
    exact congrArg (fun b => if b = true then 2 ^ i.val else 0)
      (wegenerAssign_yZero d hh wBits yWBits rBits ((6 * m + 6) + i.val) (by omega) (by omega))
  rw [natOfBits_cast (show h = (6 * m + 6) + (h - (6 * m + 6)) by omega), natOfBits_add, hc4,
      Nat.mul_zero, Nat.add_zero]
  rw [natOfBits_cast (show 6 * m + 6 = (4 * m + 5) + (2 * m + 1) by omega), natOfBits_add, hc3]
  rw [natOfBits_cast (show 4 * m + 5 = (2 * m + 2) + (2 * m + 3) by omega), natOfBits_add, hc1, hc2]
  have hp1 : 2 ^ (2 * m + 2) * 2 ^ 3 = 2 ^ (2 * m + 5) := by rw [← Nat.pow_add]
  have hp2 : 2 ^ (4 * m + 5) * 2 = 2 ^ (4 * m + 6) := by rw [← Nat.pow_succ]
  calc (2 ^ (2 * m) - 1) * 2 ^ 2 + 2 ^ (2 * m + 2) * (2 ^ 3 * natOfBits (2 * m) rBits) +
        2 ^ (4 * m + 5) * (2 * (2 ^ d + 1) ^ 2)
      = (2 ^ d + 1) ^ 2 * (2 ^ (4 * m + 5) * 2) +
        natOfBits (2 * m) rBits * (2 ^ (2 * m + 2) * 2 ^ 3) +
        (2 ^ (2 * m) - 1) * 2 ^ 2 := by ring
    _ = _ := by rw [hp1, hp2]

private theorem wegenerAssign_yVal_hi {h m d : Nat} (hh : 9 * m + 9 ≤ h)
    (hd1 : 1 ≤ d) (hdm : d < m)
    (wBits yWBits : Fin m → Bool) (rBits : Fin (2 * m) → Bool) (j₀ : Fin m)
    (hlo : ∀ j : Fin m, j.val < j₀.val → wBits j = false ∧ yWBits j = false)
    (hpiv : wBits j₀ = true ∧ yWBits j₀ = true)
    (hhi : ∀ j : Fin m, j₀.val < j.val → yWBits j = !wBits j) :
    2 ^ h * natOfBits h (fun i => wegenerAssign h m d wBits yWBits rBits ⟨2 * h + (h + i.val), by omega⟩) =
      2 ^ (2 * h) - ((2 ^ d + 1) * 2 ^ (2 * m + 2) + natOfBits m wBits) * 2 ^ (h + 1) := by
  set z := wegenerAssign h m d wBits yWBits rBits
  have hℓBits_val := wegenerℓBits_val hd1 hdm wBits
  have hℓComp_sum := wegenerℓComp_sum (d := d) wBits yWBits j₀ hlo hpiv hhi
  have hsp_hi : h = 1 + ((3 * m + 2) + (h - (3 * m + 3))) := by omega
  have hbit0 : natOfBits 1 (fun i => z ⟨2 * h + (h + i.val), by omega⟩) = 0 := by
    unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
    exact congrArg (fun b => if b = true then 2 ^ i.val else 0)
      (wegenerAssign_yZero d hh wBits yWBits rBits (h + i.val) (by omega) (by omega))
  have hcomp_blk : (fun i : Fin (3 * m + 2) =>
      z ⟨2 * h + (h + (1 + i.val)), by omega⟩) = wegenerℓComp m d yWBits := by
    funext i; dsimp only [z, wegenerℓComp]
    rw [wegenerAssign_yBit wBits yWBits rBits (h + (1 + i.val)) (by omega)]
    split_ifs
    all_goals
      first
      | rfl
      | (exfalso; omega)
      | (congr 1; exact Fin.ext (by dsimp only; omega))
      | (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)
  have htop_ones : (fun i : Fin (h - (3 * m + 3)) =>
      z ⟨2 * h + (h + (1 + (3 * m + 2 + i.val))), by omega⟩) = fun _ => true := by
    funext i; dsimp only [z]
    rw [wegenerAssign_yBit wBits yWBits rBits (h + (1 + (3 * m + 2 + i.val))) (by omega)]
    split_ifs <;> first | rfl | omega
  rw [natOfBits_cast hsp_hi, natOfBits_add, hbit0, Nat.zero_add, natOfBits_add, hcomp_blk,
      htop_ones, natOfBits_true, Nat.pow_one]
  have hcomp_val : natOfBits (3 * m + 2) (wegenerℓComp m d yWBits) =
      2 ^ (3 * m + 2) - ((2 ^ d + 1) * 2 ^ (2 * m + 2) + natOfBits m wBits) := by omega
  have hpow_hi : 2 ^ (3 * m + 2) * (2 ^ (h - (3 * m + 3)) - 1) = 2 ^ (h - 1) - 2 ^ (3 * m + 2) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add,
        show 3 * m + 2 + (h - (3 * m + 3)) = h - 1 by omega]
  have hle_ℓ : (2 ^ d + 1) * 2 ^ (2 * m + 2) + natOfBits m wBits ≤ 2 ^ (3 * m + 2) := by
    rw [← hℓBits_val]; exact Nat.le_of_lt (natOfBits_lt _ _)
  have hle_pow : 2 ^ (3 * m + 2) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hcomp_val, hpow_hi,
      show 2 ^ (3 * m + 2) - ((2 ^ d + 1) * 2 ^ (2 * m + 2) + natOfBits m wBits) +
        (2 ^ (h - 1) - 2 ^ (3 * m + 2)) =
        2 ^ (h - 1) - ((2 ^ d + 1) * 2 ^ (2 * m + 2) + natOfBits m wBits) by omega,
      ← Nat.mul_assoc, show 2 ^ h * 2 = 2 ^ (h + 1) by rw [Nat.pow_succ],
      Nat.mul_sub_left_distrib, ← Nat.pow_add, show h + 1 + (h - 1) = 2 * h by omega,
      Nat.mul_comm (2 ^ (h + 1))]

/-- Exact `xVal` and `yVal` evaluation of `wegenerAssign` whenever `yWBits` is the carry-free
two's complement of `wBits` with pinned lowest `1`-bit `j₀ : Fin m`. -/
theorem wegenerAssign_xy {h m d : Nat} (hh : 9 * m + 9 ≤ h) (hd1 : 1 ≤ d) (hdm : d < m)
    (wBits yWBits : Fin m → Bool) (rBits : Fin (2 * m) → Bool) (j₀ : Fin m)
    (hlo : ∀ j : Fin m, j.val < j₀.val → wBits j = false ∧ yWBits j = false)
    (hpiv : wBits j₀ = true ∧ yWBits j₀ = true)
    (hhi : ∀ j : Fin m, j₀.val < j.val → yWBits j = !wBits j) :
    let z := wegenerAssign h m d wBits yWBits rBits
    let w := natOfBits m wBits
    let r' := natOfBits (2 * m) rBits
    1 ≤ w ∧ w < 2 ^ m ∧
    xVal (2 * h) z = 2 ^ (2 * h - 1) + ((2 ^ d + 1) * 2 ^ (2 * m + 2) + w) * 2 ^ h ∧
    yVal (2 * h) z =
      2 ^ (2 * h) - ((2 ^ d + 1) * 2 ^ (2 * m + 2) + w) * 2 ^ (h + 1) +
        ((2 ^ d + 1) ^ 2 * 2 ^ (4 * m + 6) + r' * 2 ^ (2 * m + 5) + (2 ^ (2 * m) - 1) * 2 ^ 2) := by
  dsimp only
  have hw1 : 1 ≤ natOfBits m wBits := by
    have hle := Finset.single_le_sum (f := fun i : Fin m => if wBits i then 2 ^ i.val else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
    simp only [hpiv.1, ↓reduceIte] at hle
    exact Nat.le_trans Nat.one_le_two_pow hle
  refine ⟨hw1, natOfBits_lt m wBits, wegenerAssign_xVal hh hd1 hdm wBits yWBits rBits, ?_⟩
  unfold yVal
  rw [natOfBits_cast (show 2 * h = h + h by omega), natOfBits_add,
      wegenerAssign_yVal_lo hh hd1 hdm wBits yWBits rBits,
      wegenerAssign_yVal_hi hh hd1 hdm wBits yWBits rBits j₀ hlo hpiv hhi, Nat.add_comm]

/-- **Erratum `[BOLLIG08-E1]` Refutation & Repair (`d = 1` Carry Collision `5 ≠ 9`):**
1. At `d = 1`, Bollig's p. 10 bit formula setting `{y_{4m+6}, y_{4m+d+7}, y_{4m+2d+6}}` collides
   `4m + d + 7 = 4m + 2d + 6 = 4m + 8`, producing `2^0 + 2^2 = 5 ≠ 9 = (2^1 + 1)^2`;
2. For every `d ≥ 2` and `d < m`, the three offsets `0 < d + 1 < 2 * d < 2 * m` are strictly
   distinct and sum to `(2^d + 1)^2`;
3. Using `Nat.testBit ((2^d + 1)^2)` in `wegenerAssign` encodes `(2^d + 1)^2` identically for
   every `1 ≤ d < m` (`m ≥ 2`), and the `u`-complement range in `y` is
   `h + 2 * m + 3 ≤ j ≤ h + 3 * m + 2` (repairing Bollig's inverted range on p. 10). -/
theorem bollig08_e1_d1_carry_collision_refutation :
    (1 + 1 = 2 * 1 ∧ (2 ^ 0 + 2 ^ 2 : Nat) = 5 ∧ (2 ^ 1 + 1) ^ 2 = 9 ∧ 5 ≠ 9) ∧
    (∀ d m : Nat, 2 ≤ d → d < m →
      0 < d + 1 ∧ d + 1 < 2 * d ∧ 2 * d < 2 * m ∧
      2 ^ 0 + 2 ^ (d + 1) + 2 ^ (2 * d) = (2 ^ d + 1) ^ 2) ∧
    (∀ d m : Nat, 1 ≤ d → d < m →
      natOfBits (2 * m) (bitsOfNat (2 * m) ((2 ^ d + 1) ^ 2)) = (2 ^ d + 1) ^ 2) := by
  refine ⟨by decide, fun d m hd hdm => ⟨by omega, by omega, by omega, by
      rw [Nat.pow_zero, show 2 ^ (d + 1) = 2 * 2 ^ d by rw [Nat.pow_succ, Nat.mul_comm],
          show 2 ^ (2 * d) = (2 ^ d) ^ 2 by rw [Nat.mul_comm, Nat.pow_mul]]; ring⟩,
    fun d m hd hdm => natOfBits_bitsOfNat (by
      have hsq := Nat.pow_lt_pow_left (two_pow_d_add_one_lt hd hdm) (by omega : 2 ≠ 0)
      rwa [← Nat.pow_mul, Nat.mul_comm] at hsq)⟩

end PNP.Bollig08SeparatedPairFoolingCore

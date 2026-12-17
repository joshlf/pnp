/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Tiu06BVStructuresAndWebsCore

/-!
# Forbidden 4-Atom Configurations, Shallow Systems, and `S₀` Rigidity (`Tiu06` §§6–7)

This module formalizes the core proof-complexity machinery for Alwen Tiu's deep-inference
impossibility theorem (*Logical Methods in Computer Science* 2(2:4):1–24, 2006, Sections 6 and 7),
completely without Mathlib (`0`-Mathlib) and without `Classical.choice`.

## Main Components

1. **Backward `NoDupRaw` Propagation, Context Preservation, and `DualPar`:**
   Every intermediate structure in a `BVDeriv` ending at a distinct-atom structure retains
   `NoDupRaw`, and every provable distinct-atom structure places every dual pair `(x, x.dual)`
   in the `par` relation (`DualPar`).
2. **Lemma 7.3 (`lemma_7_3_no_forbidden4`):**
   Pure `0`-table proof excluding the three forbidden 4-atom configurations
   `[(a, b̄), (ā, b)]`, `[⟨a; b̄⟩, (ā, b)]`, and `[⟨a; b̄⟩, ⟨b; ā⟩]` via dual-pair erasure
   (`Prop. 3.5`), the `NoMixedCross4` invariant, canonical web injectivity (`Thm. 5.4`),
   and Boolean soundness (`bvProvable_ks_eval`).
3. **Shallow Systems & Lemma 6.6 (`lemma_6_6_shallow_preserves`):**
   Formalization of structure ordering `R ≺ T` (`Def. 6.1`), variable-enriched structure
   schemes (`Def. 6.2`), shallow rules and bounded-depth shallow systems (`Defs. 6.3–6.4`),
   bottom-most non-trivial step extraction (`last_nontrivial_step`), and preservation of all
   structural relations inside substructures at canonical depth `> depth ρ` (`Lemma 6.6`).
4. **Lemma 7.8 (`lemma_7_8_web_rigidity` and `lemma_7_8_shallow`):**
   Complete 9-case proof of the 6-atom rigidity of `S₀ = [⟨[a, b]; c⟩, ⟨ā; [b̄, c̄]⟩]`
   (including the corrected Case 6 `a ↓_T c̄` step).
-/

set_option linter.unusedSimpArgs false

namespace PNP.Tiu06

open PNP.DeepInference

/-! ## Section 1: Backward `NoDupRaw`, Context Preservation, and `DualPar` -/

/-- Atom leaf multiplicity lifted to `Option (NNFTree α)`. -/
def optCount {α : Type} [DecidableEq α] (x : α) : Option (NNFTree α) → Nat
  | none => 0
  | some t => t.countLeaf x

private theorem optCount_combineOpt {α : Type} [DecidableEq α] (c : Conn) (x : α)
    (o₁ o₂ : Option (NNFTree α)) :
    optCount x (NNFTree.combineOpt c o₁ o₂) = optCount x o₁ + optCount x o₂ := by
  cases o₁ <;> cases o₂ <;> simp [optCount, NNFTree.combineOpt, NNFTree.countLeaf]

private theorem noDupRaw_iff_rawCount {α : Type} [DecidableEq α] (dualLeaf : α → α)
    (s : RawTree α) :
    NNFTree.NoDupRaw dualLeaf s ↔ ∀ x, NNFTree.rawCount dualLeaf x s ≤ 1 :=
  NNFTree.noDup_norm_iff dualLeaf true s

private theorem rawCount_conn {α : Type} [DecidableEq α] (dualLeaf : α → α) (c : Conn)
    (x : α) (l r : RawTree α) :
    NNFTree.rawCount dualLeaf x (.conn c l r) =
    NNFTree.rawCount dualLeaf x l + NNFTree.rawCount dualLeaf x r :=
  optCount_combineOpt c x (NNFTree.normOfRaw dualLeaf true l) (NNFTree.normOfRaw dualLeaf true r)

private theorem normCount_leaf {α : Type} [DecidableEq α] (dualLeaf : α → α) (p : Bool)
    (a x : α) :
    NNFTree.normCount dualLeaf p x (.leaf a) =
    if (if p then a else dualLeaf a) = x then 1 else 0 := by
  cases p <;> simp [NNFTree.normCount, NNFTree.normOfRaw, NNFTree.countLeaf] <;> split <;> simp_all

private theorem rawCount_leaf {α : Type} [DecidableEq α] (dualLeaf : α → α) (a x : α) :
    NNFTree.rawCount dualLeaf x (.leaf a) = if a = x then 1 else 0 :=
  normCount_leaf dualLeaf true a x

/-- Atom multiplicity inside the side trees of a `RawCtx α`. -/
def ctxCount {α : Type} [DecidableEq α] (dualLeaf : α → α) (x : α) : RawCtx α → Nat
  | .hole => 0
  | .connL _ ctx r => ctxCount dualLeaf x ctx + NNFTree.rawCount dualLeaf x r
  | .connR _ l ctx => NNFTree.rawCount dualLeaf x l + ctxCount dualLeaf x ctx

/-- `rawCount` of `ctx.fill s` splits additively into `ctxCount` and `rawCount` of `s`. -/
theorem rawCount_fill {α : Type} [DecidableEq α] (dualLeaf : α → α) (ctx : RawCtx α)
    (x : α) (s : RawTree α) :
    NNFTree.rawCount dualLeaf x (ctx.fill s) =
    ctxCount dualLeaf x ctx + NNFTree.rawCount dualLeaf x s := by
  induction ctx with
  | hole => simp [RawCtx.fill, ctxCount]
  | connL c _ r ih => dsimp only [RawCtx.fill, ctxCount]; rw [rawCount_conn, ih]; omega
  | connR c l _ ih => dsimp only [RawCtx.fill, ctxCount]; rw [rawCount_conn, ih]; omega

private theorem rawCount_fill_le {α : Type} [DecidableEq α] (dualLeaf : α → α) (ctx : RawCtx α)
    {u v : RawTree α} (hle : ∀ x, NNFTree.rawCount dualLeaf x u ≤ NNFTree.rawCount dualLeaf x v) :
    ∀ x, NNFTree.rawCount dualLeaf x (ctx.fill u) ≤ NNFTree.rawCount dualLeaf x (ctx.fill v) := by
  intro x; rw [rawCount_fill, rawCount_fill]; exact Nat.add_le_add_left (hle x) _

private theorem rawCount_rule_le (r : BVRule) (x : BVAtom) :
    NNFTree.rawCount BVAtom.dual x r.prem ≤ NNFTree.rawCount BVAtom.dual x r.concl := by
  cases r with
  | aiDown _ => exact Nat.zero_le _
  | switch _ _ _ | qDown _ _ _ _ =>
      dsimp only [BVRule.prem, BVRule.concl]; simp only [rawCount_conn]; omega

/-- If `BVDeriv A B` holds and `B` has `NoDupRaw`, then `A` also has `NoDupRaw`. -/
theorem noDupRaw_of_bvDeriv {A B : BVStruct} (d : BVDeriv A B)
    (hnd : NNFTree.NoDupRaw BVAtom.dual B) : NNFTree.NoDupRaw BVAtom.dual A := by
  induction d with
  | refl _ => exact hnd
  | eqStep h _ ih => exact NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm h) (ih hnd)
  | step ctx r hs ht _ ih =>
      have hB := (noDupRaw_iff_rawCount BVAtom.dual _).mp (ih hnd)
      rw [noDupRaw_iff_rawCount]; intro x
      have hle := rawCount_fill_le BVAtom.dual ctx (rawCount_rule_le r) x
      rw [← hs, ← ht] at hle; exact Nat.le_trans hle (hB x)

private theorem mem_leaves_iff_rawCount_pos {α : Type} [DecidableEq α] {dualLeaf : α → α}
    {s : RawTree α} {t : NNFTree α} (hs : NNFTree.ofRaw dualLeaf s = some t) (x : α) :
    x ∈ t.leaves ↔ 1 ≤ NNFTree.rawCount dualLeaf x s := by
  rw [NNFTree.mem_leaves_iff_countLeaf_pos]
  change 1 ≤ optCount x (some t) ↔ 1 ≤ optCount x (NNFTree.ofRaw dualLeaf s)
  rw [hs]

/-- Membership predicate lifted to `Option (NNFTree α)`. -/
def optMem {α : Type} (z : α) : Option (NNFTree α) → Prop
  | none => False
  | some t => z ∈ t.leaves

instance instDecidableOptMem {α : Type} [DecidableEq α] (z : α) (o : Option (NNFTree α)) :
    Decidable (optMem z o) :=
  match o with
  | none => isFalse id
  | some t => inferInstanceAs (Decidable (z ∈ t.leaves))

/-- `NoDup` predicate lifted to `Option (NNFTree α)`. -/
def optNoDup {α : Type} : Option (NNFTree α) → Prop
  | none => True
  | some t => t.NoDup

private theorem optMem_combineOpt {α : Type} (c : Conn) (z : α) (oL oR : Option (NNFTree α)) :
    optMem z (NNFTree.combineOpt c oL oR) ↔ optMem z oL ∨ optMem z oR := by
  cases oL <;> cases oR <;> simp [optMem, NNFTree.combineOpt, NNFTree.leaves]

private theorem optNoDup_combineOpt {α : Type} {c : Conn} {oL oR : Option (NNFTree α)}
    (hnd : optNoDup (NNFTree.combineOpt c oL oR)) : optNoDup oL ∧ optNoDup oR := by
  cases oL <;> cases oR <;> simp only [optNoDup, NNFTree.combineOpt] at hnd ⊢
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, hnd⟩
  · exact ⟨hnd, trivial⟩
  · have h := List.nodup_append.mp hnd; exact ⟨h.1, h.2.1⟩

private theorem relOpt_combineOpt_ll {α : Type} [DecidableEq α] (c : Conn)
    {oL oR : Option (NNFTree α)} {x y : α} (hx : optMem x oL) (hy : optMem y oL) :
    NNFTree.relOpt (NNFTree.combineOpt c oL oR) x y = NNFTree.relOpt oL x y := by
  cases oL with
  | none => exact absurd hx id
  | some tL => cases oR with
    | none => rfl
    | some tR => exact NNFTree.relTree_bin_ll c tL tR hx hy

private theorem relOpt_combineOpt_rr {α : Type} [DecidableEq α] (c : Conn)
    {oL oR : Option (NNFTree α)} (hnd : optNoDup (NNFTree.combineOpt c oL oR))
    {x y : α} (hx : optMem x oR) (hy : optMem y oR) :
    NNFTree.relOpt (NNFTree.combineOpt c oL oR) x y = NNFTree.relOpt oR x y := by
  cases oR with
  | none => exact absurd hx id
  | some tR => cases oL with
    | none => rfl
    | some tL => exact NNFTree.relTree_bin_rr c hnd hx hy

private theorem relOpt_combineOpt_lr {α : Type} [DecidableEq α] (c : Conn)
    {oL oR : Option (NNFTree α)} (hnd : optNoDup (NNFTree.combineOpt c oL oR))
    {x y : α} (hx : optMem x oL) (hy : optMem y oR) :
    NNFTree.relOpt (NNFTree.combineOpt c oL oR) x y = some (.ofConn c true) := by
  cases oL with
  | none => exact absurd hx id
  | some tL => cases oR with
    | none => exact absurd hy id
    | some tR => exact NNFTree.relTree_bin_lr c hnd hx hy

private theorem relOpt_combineOpt_rl {α : Type} [DecidableEq α] (c : Conn)
    {oL oR : Option (NNFTree α)} (hnd : optNoDup (NNFTree.combineOpt c oL oR))
    {x y : α} (hx : optMem x oR) (hy : optMem y oL) :
    NNFTree.relOpt (NNFTree.combineOpt c oL oR) x y = some (.ofConn c false) := by
  cases oL with
  | none => exact absurd hy id
  | some tL => cases oR with
    | none => exact absurd hx id
    | some tR => exact NNFTree.relTree_bin_rl c hnd hx hy

private theorem relOpt_combineOpt_none {α : Type} [DecidableEq α] (c : Conn)
    {oL oR : Option (NNFTree α)} {x y : α}
    (h : ¬ optMem x (NNFTree.combineOpt c oL oR) ∨ ¬ optMem y (NNFTree.combineOpt c oL oR)) :
    NNFTree.relOpt (NNFTree.combineOpt c oL oR) x y = none := by
  cases hm : NNFTree.combineOpt c oL oR with
  | none => rfl
  | some t =>
      rw [hm] at h; exact NNFTree.relTree_eq_none_of_not_mem t h

private theorem optMem_iff_rawCount {α : Type} [DecidableEq α] (dualLeaf : α → α)
    (s : RawTree α) (z : α) :
    optMem z (NNFTree.ofRaw dualLeaf s) ↔ 1 ≤ NNFTree.rawCount dualLeaf z s := by
  cases hs : NNFTree.ofRaw dualLeaf s with
  | none =>
      simp only [optMem, NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw] at *
      rw [hs]; dsimp only; exact ⟨False.elim, fun h => by omega⟩
  | some t =>
      dsimp only [optMem]; exact mem_leaves_iff_rawCount_pos hs z

private theorem optMem_disjoint_of_combineOpt {α : Type} {c : Conn} {oL oR : Option (NNFTree α)}
    (hnd : optNoDup (NNFTree.combineOpt c oL oR)) {z : α}
    (hzL : optMem z oL) (hzR : optMem z oR) : False := by
  cases oL with
  | none => exact absurd hzL id
  | some tL => cases oR with
    | none => exact absurd hzR id
    | some tR => exact (List.nodup_append.mp hnd).2.2 z hzL z hzR rfl

private theorem relOpt_combineOpt_none_l {α : Type} [DecidableEq α] (c : Conn)
    {oL oR : Option (NNFTree α)} {x y : α} (h1 : ¬ optMem x oL) (h2 : ¬ optMem x oR) :
    NNFTree.relOpt (NNFTree.combineOpt c oL oR) x y = none :=
  relOpt_combineOpt_none c (.inl (by rw [optMem_combineOpt]; rintro (m | m) <;> contradiction))

private theorem relOpt_combineOpt_none_r {α : Type} [DecidableEq α] (c : Conn)
    {oL oR : Option (NNFTree α)} {x y : α} (h1 : ¬ optMem y oL) (h2 : ¬ optMem y oR) :
    NNFTree.relOpt (NNFTree.combineOpt c oL oR) x y = none :=
  relOpt_combineOpt_none c (.inr (by rw [optMem_combineOpt]; rintro (m | m) <;> contradiction))

private theorem relOpt_combineOpt_congr_mem {α : Type} [DecidableEq α] (c : Conn)
    {oL₁ oL₂ oR₁ oR₂ : Option (NNFTree α)} {x y : α}
    (hnd₁ : optNoDup (NNFTree.combineOpt c oL₁ oR₁))
    (hnd₂ : optNoDup (NNFTree.combineOpt c oL₂ oR₂))
    (hLx : optMem x oL₁ ↔ optMem x oL₂) (hLy : optMem y oL₁ ↔ optMem y oL₂)
    (hRx : optMem x oR₁ ↔ optMem x oR₂) (hRy : optMem y oR₁ ↔ optMem y oR₂)
    (hLrel : NNFTree.relOpt oL₁ x y = NNFTree.relOpt oL₂ x y)
    (hRrel : NNFTree.relOpt oR₁ x y = NNFTree.relOpt oR₂ x y) :
    NNFTree.relOpt (NNFTree.combineOpt c oL₁ oR₁) x y =
    NNFTree.relOpt (NNFTree.combineOpt c oL₂ oR₂) x y := by
  by_cases hxL : optMem x oL₁ <;> by_cases hyL : optMem y oL₁ <;>
    by_cases hxR : optMem x oR₁ <;> by_cases hyR : optMem y oR₁
  all_goals first
    | exact absurd hxR (optMem_disjoint_of_combineOpt hnd₁ hxL)
    | exact absurd hyR (optMem_disjoint_of_combineOpt hnd₁ hyL)
    | (rw [relOpt_combineOpt_ll c hxL hyL, relOpt_combineOpt_ll c (hLx.mp hxL) (hLy.mp hyL), hLrel])
    | (rw [relOpt_combineOpt_lr c hnd₁ hxL hyR, relOpt_combineOpt_lr c hnd₂ (hLx.mp hxL) (hRy.mp hyR)])
    | (rw [relOpt_combineOpt_rl c hnd₁ hxR hyL, relOpt_combineOpt_rl c hnd₂ (hRx.mp hxR) (hLy.mp hyL)])
    | (rw [relOpt_combineOpt_rr c hnd₁ hxR hyR, relOpt_combineOpt_rr c hnd₂ (hRx.mp hxR) (hRy.mp hyR), hRrel])
    | (rw [relOpt_combineOpt_none_l c hxL hxR,
           relOpt_combineOpt_none_l c (fun m => hxL (hLx.mpr m)) (fun m => hxR (hRx.mpr m))])
    | (rw [relOpt_combineOpt_none_r c hyL hyR,
           relOpt_combineOpt_none_r c (fun m => hyL (hLy.mpr m)) (fun m => hyR (hRy.mpr m))])

private theorem relRaw_fill_sub_opt {α : Type} [DecidableEq α] (dualLeaf : α → α)
    (ctx : RawCtx α) (u : RawTree α) (hnd : NNFTree.NoDupRaw dualLeaf (ctx.fill u))
    {x y : α} (hx : optMem x (NNFTree.ofRaw dualLeaf u))
    (hy : optMem y (NNFTree.ofRaw dualLeaf u)) :
    NNFTree.relRaw dualLeaf (ctx.fill u) x y = NNFTree.relRaw dualLeaf u x y := by
  induction ctx with
  | hole => rfl
  | connL c ctx' r ih =>
      change optNoDup (NNFTree.combineOpt c
        (NNFTree.ofRaw dualLeaf (ctx'.fill u)) (NNFTree.ofRaw dualLeaf r)) at hnd
      have m : ∀ z, optMem z (NNFTree.ofRaw dualLeaf u) →
          optMem z (NNFTree.ofRaw dualLeaf (ctx'.fill u)) := fun z hz => by
        rw [optMem_iff_rawCount] at hz ⊢; rw [rawCount_fill]; omega
      change NNFTree.relOpt (NNFTree.combineOpt c
        (NNFTree.ofRaw dualLeaf (ctx'.fill u)) (NNFTree.ofRaw dualLeaf r)) x y = _
      rw [relOpt_combineOpt_ll c (m x hx) (m y hy)]; exact ih (optNoDup_combineOpt hnd).1
  | connR c l ctx' ih =>
      change optNoDup (NNFTree.combineOpt c
        (NNFTree.ofRaw dualLeaf l) (NNFTree.ofRaw dualLeaf (ctx'.fill u))) at hnd
      have m : ∀ z, optMem z (NNFTree.ofRaw dualLeaf u) →
          optMem z (NNFTree.ofRaw dualLeaf (ctx'.fill u)) := fun z hz => by
        rw [optMem_iff_rawCount] at hz ⊢; rw [rawCount_fill]; omega
      change NNFTree.relOpt (NNFTree.combineOpt c
        (NNFTree.ofRaw dualLeaf l) (NNFTree.ofRaw dualLeaf (ctx'.fill u))) x y = _
      rw [relOpt_combineOpt_rr c hnd (m x hx) (m y hy)]; exact ih (optNoDup_combineOpt hnd).2

/-- Any substructure relation inside `u` agrees with `ctx.fill u` when `NoDupRaw` holds. -/
theorem relRaw_fill_sub {α : Type} [DecidableEq α] (dualLeaf : α → α) (ctx : RawCtx α)
    (u : RawTree α) (hnd : NNFTree.NoDupRaw dualLeaf (ctx.fill u)) {x y : α}
    (hx : 1 ≤ NNFTree.rawCount dualLeaf x u) (hy : 1 ≤ NNFTree.rawCount dualLeaf y u) :
    NNFTree.relRaw dualLeaf (ctx.fill u) x y = NNFTree.relRaw dualLeaf u x y :=
  relRaw_fill_sub_opt dualLeaf ctx u hnd
    ((optMem_iff_rawCount dualLeaf u x).mpr hx) ((optMem_iff_rawCount dualLeaf u y).mpr hy)

/-- Homogeneity of a non-unit substructure `u` inside `ctx.fill u` on `relRaw`. -/
theorem relRaw_fill_homog {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) (ctx : RawCtx α) (u : RawTree α)
    (hnd : NNFTree.NoDupRaw dualLeaf (ctx.fill u)) {a b c : α}
    (ha : 1 ≤ NNFTree.rawCount dualLeaf a (ctx.fill u)) (ha_out : NNFTree.rawCount dualLeaf a u = 0)
    (hb : 1 ≤ NNFTree.rawCount dualLeaf b u) (hc : 1 ≤ NNFTree.rawCount dualLeaf c u) :
    NNFTree.relRaw dualLeaf (ctx.fill u) a b = NNFTree.relRaw dualLeaf (ctx.fill u) a c := by
  cases hu : NNFTree.ofRaw dualLeaf u with
  | none =>
      exfalso; dsimp only [NNFTree.rawCount, NNFTree.normCount] at hb
      rw [show NNFTree.normOfRaw dualLeaf true u = NNFTree.ofRaw dualLeaf u from rfl, hu] at hb
      dsimp only at hb; omega
  | some tu =>
      have hEq : RawEquiv dualLeaf (ctx.fill u) (ctx.fill tu.toRaw) :=
        RawEquiv.inCtx ctx (.symm (by
          have h := NNFTree.optToRaw_ofRaw hInv u; rw [hu] at h; exact h))
      obtain ⟨t, ht, _⟩ := NNFTree.ofRaw_fill_nonempty dualLeaf ctx tu
      have hndT : t.NoDup := by
        have h1 := NNFTree.noDupRaw_equiv hInv hEq hnd
        dsimp only [NNFTree.NoDupRaw] at h1; rwa [ht] at h1
      have haT : a ∈ t.leaves := by
        have hcnt := NNFTree.rawCount_equiv hInv hEq a
        exact (mem_leaves_iff_rawCount_pos ht a).mpr (by rw [← hcnt]; exact ha)
      have haOut : a ∉ tu.leaves := fun m => by
        have := (mem_leaves_iff_rawCount_pos hu a).mp m; omega
      rw [NNFTree.relRaw_equiv hInv hEq hnd a b, NNFTree.relRaw_equiv hInv hEq hnd a c]
      dsimp only [NNFTree.relRaw, NNFTree.relOpt]; rw [ht]
      exact NNFTree.relTree_fill_homog dualLeaf ctx tu ht hndT haT haOut
        ((mem_leaves_iff_rawCount_pos hu b).mpr hb) ((mem_leaves_iff_rawCount_pos hu c).mpr hc)

private theorem add_pos_iff_of_pos_iff {k a b : Nat} (hab : (1 ≤ a) ↔ (1 ≤ b)) :
    (1 ≤ k + a) ↔ (1 ≤ k + b) := by
  cases k with
  | zero => simpa using hab
  | succ k' => exact ⟨fun _ => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k')) (Nat.le_add_right _ _),
      fun _ => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k')) (Nat.le_add_right _ _)⟩

/-- Replacing `u` by `v` inside `ctx` preserves `relRaw` at `(x, y)` whenever `u` and `v` agree
on membership of `x` and `y` and do not both contain `x` and `y`. -/
theorem relRaw_fill_congr_outside {α : Type} [DecidableEq α] (dualLeaf : α → α)
    (ctx : RawCtx α) (u v : RawTree α)
    (hndU : NNFTree.NoDupRaw dualLeaf (ctx.fill u))
    (hndV : NNFTree.NoDupRaw dualLeaf (ctx.fill v))
    {x y : α}
    (hxSame : (1 ≤ NNFTree.rawCount dualLeaf x u) ↔ (1 ≤ NNFTree.rawCount dualLeaf x v))
    (hySame : (1 ≤ NNFTree.rawCount dualLeaf y u) ↔ (1 ≤ NNFTree.rawCount dualLeaf y v))
    (hNotBoth : ¬ (1 ≤ NNFTree.rawCount dualLeaf x u ∧ 1 ≤ NNFTree.rawCount dualLeaf y u)) :
    NNFTree.relRaw dualLeaf (ctx.fill u) x y = NNFTree.relRaw dualLeaf (ctx.fill v) x y := by
  induction ctx with
  | hole =>
      dsimp only [NNFTree.relRaw, RawCtx.fill]
      rw [← optMem_iff_rawCount dualLeaf u x, ← optMem_iff_rawCount dualLeaf u y] at hNotBoth
      rw [← optMem_iff_rawCount dualLeaf u x, ← optMem_iff_rawCount dualLeaf v x] at hxSame
      rw [← optMem_iff_rawCount dualLeaf u y, ← optMem_iff_rawCount dualLeaf v y] at hySame
      have hNone : ∀ (o : Option (NNFTree α)), (¬ optMem x o ∨ ¬ optMem y o) →
          NNFTree.relOpt o x y = none := fun o h => by
        cases o with | none => rfl | some t => exact NNFTree.relTree_eq_none_of_not_mem t h
      by_cases hx : optMem x (NNFTree.ofRaw dualLeaf u)
      · have hny : ¬ optMem y (NNFTree.ofRaw dualLeaf u) := fun hy => hNotBoth ⟨hx, hy⟩
        rw [hNone _ (.inr hny), hNone _ (.inr (fun m => hny (hySame.mpr m)))]
      · rw [hNone _ (.inl hx), hNone _ (.inl (fun m => hx (hxSame.mpr m)))]
  | connL c ctx' r ih =>
      dsimp only [NNFTree.NoDupRaw, NNFTree.ofRaw, NNFTree.normOfRaw, RawCtx.fill] at hndU hndV
      have ih' := ih (optNoDup_combineOpt hndU).1 (optNoDup_combineOpt hndV).1
      change NNFTree.relOpt (NNFTree.combineOpt c
          (NNFTree.ofRaw dualLeaf (ctx'.fill u)) (NNFTree.ofRaw dualLeaf r)) x y =
        NNFTree.relOpt (NNFTree.combineOpt c
          (NNFTree.ofRaw dualLeaf (ctx'.fill v)) (NNFTree.ofRaw dualLeaf r)) x y
      refine relOpt_combineOpt_congr_mem c hndU hndV ?_ ?_ (Iff.refl _) (Iff.refl _) ih' rfl
      · rw [optMem_iff_rawCount, optMem_iff_rawCount, rawCount_fill, rawCount_fill]
        exact add_pos_iff_of_pos_iff hxSame
      · rw [optMem_iff_rawCount, optMem_iff_rawCount, rawCount_fill, rawCount_fill]
        exact add_pos_iff_of_pos_iff hySame
  | connR c l ctx' ih =>
      dsimp only [NNFTree.NoDupRaw, NNFTree.ofRaw, NNFTree.normOfRaw, RawCtx.fill] at hndU hndV
      have ih' := ih (optNoDup_combineOpt hndU).2 (optNoDup_combineOpt hndV).2
      change NNFTree.relOpt (NNFTree.combineOpt c
          (NNFTree.ofRaw dualLeaf l) (NNFTree.ofRaw dualLeaf (ctx'.fill u))) x y =
        NNFTree.relOpt (NNFTree.combineOpt c
          (NNFTree.ofRaw dualLeaf l) (NNFTree.ofRaw dualLeaf (ctx'.fill v))) x y
      refine relOpt_combineOpt_congr_mem c hndU hndV (Iff.refl _) (Iff.refl _) ?_ ?_ rfl ih'
      · rw [optMem_iff_rawCount, optMem_iff_rawCount, rawCount_fill, rawCount_fill]
        exact add_pos_iff_of_pos_iff hxSame
      · rw [optMem_iff_rawCount, optMem_iff_rawCount, rawCount_fill, rawCount_fill]
        exact add_pos_iff_of_pos_iff hySame

private theorem relOpt_switch_props {α : Type} [DecidableEq α]
    (oR oT oU : Option (NNFTree α))
    (hndU : optNoDup (NNFTree.combineOpt .copar (NNFTree.combineOpt .par oR oT) oU))
    (hndV : optNoDup (NNFTree.combineOpt .par (NNFTree.combineOpt .copar oR oU) oT))
    (x y : α) :
    (NNFTree.relOpt (NNFTree.combineOpt .copar (NNFTree.combineOpt .par oR oT) oU) x y = some .par →
     NNFTree.relOpt (NNFTree.combineOpt .par (NNFTree.combineOpt .copar oR oU) oT) x y = some .par) ∧
    (NNFTree.relOpt (NNFTree.combineOpt .par (NNFTree.combineOpt .copar oR oU) oT) x y ≠ some .par →
     NNFTree.relOpt (NNFTree.combineOpt .par (NNFTree.combineOpt .copar oR oU) oT) x y =
     NNFTree.relOpt (NNFTree.combineOpt .copar (NNFTree.combineOpt .par oR oT) oU) x y) := by
  have hndRT := (optNoDup_combineOpt hndU).1
  have hndRU := (optNoDup_combineOpt hndV).1
  have mRT : ∀ z, optMem z (NNFTree.combineOpt .par oR oT) ↔ optMem z oR ∨ optMem z oT :=
    fun z => optMem_combineOpt .par z oR oT
  have mRU : ∀ z, optMem z (NNFTree.combineOpt .copar oR oU) ↔ optMem z oR ∨ optMem z oU :=
    fun z => optMem_combineOpt .copar z oR oU
  by_cases hxR : optMem x oR <;> by_cases hxT : optMem x oT <;> by_cases hxU : optMem x oU <;>
    by_cases hyR : optMem y oR <;> by_cases hyT : optMem y oT <;> by_cases hyU : optMem y oU
  all_goals first
    | exact absurd hxT (optMem_disjoint_of_combineOpt hndRT hxR)
    | exact absurd hxU (optMem_disjoint_of_combineOpt hndU ((mRT x).mpr (.inl hxR)))
    | exact absurd hxU (optMem_disjoint_of_combineOpt hndU ((mRT x).mpr (.inr hxT)))
    | exact absurd hyT (optMem_disjoint_of_combineOpt hndRT hyR)
    | exact absurd hyU (optMem_disjoint_of_combineOpt hndU ((mRT y).mpr (.inl hyR)))
    | exact absurd hyU (optMem_disjoint_of_combineOpt hndU ((mRT y).mpr (.inr hyT)))
    | (rw [relOpt_combineOpt_ll .copar ((mRT x).mpr (.inl hxR)) ((mRT y).mpr (.inl hyR)),
        relOpt_combineOpt_ll .par hxR hyR, relOpt_combineOpt_ll .par ((mRU x).mpr (.inl hxR))
        ((mRU y).mpr (.inl hyR)), relOpt_combineOpt_ll .copar hxR hyR]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_ll .copar ((mRT x).mpr (.inl hxR)) ((mRT y).mpr (.inr hyT)),
        relOpt_combineOpt_lr .par hndRT hxR hyT, relOpt_combineOpt_lr .par hndV
        ((mRU x).mpr (.inl hxR)) hyT]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_lr .copar hndU ((mRT x).mpr (.inl hxR)) hyU, relOpt_combineOpt_ll .par
        ((mRU x).mpr (.inl hxR)) ((mRU y).mpr (.inr hyU)), relOpt_combineOpt_lr .copar hndRU hxR hyU]
       exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_ll .copar ((mRT x).mpr (.inr hxT)) ((mRT y).mpr (.inl hyR)),
        relOpt_combineOpt_rl .par hndRT hxT hyR, relOpt_combineOpt_rl .par hndV hxT
        ((mRU y).mpr (.inl hyR))]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_ll .copar ((mRT x).mpr (.inr hxT)) ((mRT y).mpr (.inr hyT)),
        relOpt_combineOpt_rr .par hndRT hxT hyT, relOpt_combineOpt_rr .par hndV hxT hyT]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_lr .copar hndU ((mRT x).mpr (.inr hxT)) hyU,
        relOpt_combineOpt_rl .par hndV hxT ((mRU y).mpr (.inr hyU))]; exact ⟨fun _ => rfl, fun h => absurd rfl h⟩)
    | (rw [relOpt_combineOpt_rl .copar hndU hxU ((mRT y).mpr (.inl hyR)), relOpt_combineOpt_ll .par
        ((mRU x).mpr (.inr hxU)) ((mRU y).mpr (.inl hyR)), relOpt_combineOpt_rl .copar hndRU hxU hyR]
       exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_rl .copar hndU hxU ((mRT y).mpr (.inr hyT)),
        relOpt_combineOpt_lr .par hndV ((mRU x).mpr (.inr hxU)) hyT]; exact ⟨fun _ => rfl, fun h => absurd rfl h⟩)
    | (rw [relOpt_combineOpt_rr .copar hndU hxU hyU, relOpt_combineOpt_ll .par ((mRU x).mpr (.inr hxU))
        ((mRU y).mpr (.inr hyU)), relOpt_combineOpt_rr .copar hndRU hxU hyU]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_none .copar (by simp only [optMem_combineOpt, not_or]; first
        | exact .inl ⟨⟨hxR, hxT⟩, hxU⟩ | exact .inr ⟨⟨hyR, hyT⟩, hyU⟩),
        relOpt_combineOpt_none .par (by simp only [optMem_combineOpt, not_or]; first
        | exact .inl ⟨⟨hxR, hxU⟩, hxT⟩ | exact .inr ⟨⟨hyR, hyU⟩, hyT⟩)]
       exact ⟨fun h => by contradiction, fun _ => rfl⟩)

private theorem relOpt_qDown_props {α : Type} [DecidableEq α]
    (oR oT oR' oT' : Option (NNFTree α))
    (hndU : optNoDup (NNFTree.combineOpt .seq
      (NNFTree.combineOpt .par oR oT) (NNFTree.combineOpt .par oR' oT')))
    (hndV : optNoDup (NNFTree.combineOpt .par
      (NNFTree.combineOpt .seq oR oR') (NNFTree.combineOpt .seq oT oT')))
    (x y : α) :
    (NNFTree.relOpt (NNFTree.combineOpt .seq
      (NNFTree.combineOpt .par oR oT) (NNFTree.combineOpt .par oR' oT')) x y = some .par →
     NNFTree.relOpt (NNFTree.combineOpt .par
      (NNFTree.combineOpt .seq oR oR') (NNFTree.combineOpt .seq oT oT')) x y = some .par) ∧
    (NNFTree.relOpt (NNFTree.combineOpt .par
      (NNFTree.combineOpt .seq oR oR') (NNFTree.combineOpt .seq oT oT')) x y ≠ some .par →
     NNFTree.relOpt (NNFTree.combineOpt .par
      (NNFTree.combineOpt .seq oR oR') (NNFTree.combineOpt .seq oT oT')) x y =
     NNFTree.relOpt (NNFTree.combineOpt .seq
      (NNFTree.combineOpt .par oR oT) (NNFTree.combineOpt .par oR' oT')) x y) := by
  have hndRT := (optNoDup_combineOpt hndU).1; have hndR'T' := (optNoDup_combineOpt hndU).2
  have hndRR' := (optNoDup_combineOpt hndV).1; have hndTT' := (optNoDup_combineOpt hndV).2
  have mRT : ∀ z, optMem z (NNFTree.combineOpt .par oR oT) ↔ optMem z oR ∨ optMem z oT :=
    fun z => optMem_combineOpt .par z oR oT
  have mR'T' : ∀ z, optMem z (NNFTree.combineOpt .par oR' oT') ↔ optMem z oR' ∨ optMem z oT' :=
    fun z => optMem_combineOpt .par z oR' oT'
  have mRR' : ∀ z, optMem z (NNFTree.combineOpt .seq oR oR') ↔ optMem z oR ∨ optMem z oR' :=
    fun z => optMem_combineOpt .seq z oR oR'
  have mTT' : ∀ z, optMem z (NNFTree.combineOpt .seq oT oT') ↔ optMem z oT ∨ optMem z oT' :=
    fun z => optMem_combineOpt .seq z oT oT'
  by_cases hxR : optMem x oR <;> by_cases hxT : optMem x oT <;> by_cases hxR' : optMem x oR' <;>
    by_cases hxT' : optMem x oT' <;> by_cases hyR : optMem y oR <;> by_cases hyT : optMem y oT <;>
    by_cases hyR' : optMem y oR' <;> by_cases hyT' : optMem y oT'
  all_goals first
    | exact absurd hxT (optMem_disjoint_of_combineOpt hndRT hxR)
    | exact absurd hxT' (optMem_disjoint_of_combineOpt hndR'T' hxR')
    | exact absurd ((mR'T' x).mpr (.inl hxR')) (optMem_disjoint_of_combineOpt hndU ((mRT x).mpr (.inl hxR)))
    | exact absurd ((mR'T' x).mpr (.inr hxT')) (optMem_disjoint_of_combineOpt hndU ((mRT x).mpr (.inl hxR)))
    | exact absurd ((mR'T' x).mpr (.inl hxR')) (optMem_disjoint_of_combineOpt hndU ((mRT x).mpr (.inr hxT)))
    | exact absurd ((mR'T' x).mpr (.inr hxT')) (optMem_disjoint_of_combineOpt hndU ((mRT x).mpr (.inr hxT)))
    | exact absurd hyT (optMem_disjoint_of_combineOpt hndRT hyR)
    | exact absurd hyT' (optMem_disjoint_of_combineOpt hndR'T' hyR')
    | exact absurd ((mR'T' y).mpr (.inl hyR')) (optMem_disjoint_of_combineOpt hndU ((mRT y).mpr (.inl hyR)))
    | exact absurd ((mR'T' y).mpr (.inr hyT')) (optMem_disjoint_of_combineOpt hndU ((mRT y).mpr (.inl hyR)))
    | exact absurd ((mR'T' y).mpr (.inl hyR')) (optMem_disjoint_of_combineOpt hndU ((mRT y).mpr (.inr hyT)))
    | exact absurd ((mR'T' y).mpr (.inr hyT')) (optMem_disjoint_of_combineOpt hndU ((mRT y).mpr (.inr hyT)))
    | (rw [relOpt_combineOpt_ll .seq ((mRT x).mpr (.inl hxR)) ((mRT y).mpr (.inl hyR)),
        relOpt_combineOpt_ll .par hxR hyR, relOpt_combineOpt_ll .par ((mRR' x).mpr (.inl hxR))
        ((mRR' y).mpr (.inl hyR)), relOpt_combineOpt_ll .seq hxR hyR]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_ll .seq ((mRT x).mpr (.inl hxR)) ((mRT y).mpr (.inr hyT)),
        relOpt_combineOpt_lr .par hndRT hxR hyT, relOpt_combineOpt_lr .par hndV
        ((mRR' x).mpr (.inl hxR)) ((mTT' y).mpr (.inl hyT))]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_lr .seq hndU ((mRT x).mpr (.inl hxR)) ((mR'T' y).mpr (.inl hyR')),
        relOpt_combineOpt_ll .par ((mRR' x).mpr (.inl hxR)) ((mRR' y).mpr (.inr hyR')),
        relOpt_combineOpt_lr .seq hndRR' hxR hyR']; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_lr .seq hndU ((mRT x).mpr (.inl hxR)) ((mR'T' y).mpr (.inr hyT')),
        relOpt_combineOpt_lr .par hndV ((mRR' x).mpr (.inl hxR)) ((mTT' y).mpr (.inr hyT'))]
       exact ⟨fun _ => rfl, fun h => absurd rfl h⟩)
    | (rw [relOpt_combineOpt_ll .seq ((mRT x).mpr (.inr hxT)) ((mRT y).mpr (.inl hyR)),
        relOpt_combineOpt_rl .par hndRT hxT hyR, relOpt_combineOpt_rl .par hndV
        ((mTT' x).mpr (.inl hxT)) ((mRR' y).mpr (.inl hyR))]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_ll .seq ((mRT x).mpr (.inr hxT)) ((mRT y).mpr (.inr hyT)),
        relOpt_combineOpt_rr .par hndRT hxT hyT, relOpt_combineOpt_rr .par hndV ((mTT' x).mpr (.inl hxT))
        ((mTT' y).mpr (.inl hyT)), relOpt_combineOpt_ll .seq hxT hyT]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_lr .seq hndU ((mRT x).mpr (.inr hxT)) ((mR'T' y).mpr (.inl hyR')),
        relOpt_combineOpt_rl .par hndV ((mTT' x).mpr (.inl hxT)) ((mRR' y).mpr (.inr hyR'))]
       exact ⟨fun _ => rfl, fun h => absurd rfl h⟩)
    | (rw [relOpt_combineOpt_lr .seq hndU ((mRT x).mpr (.inr hxT)) ((mR'T' y).mpr (.inr hyT')),
        relOpt_combineOpt_rr .par hndV ((mTT' x).mpr (.inl hxT)) ((mTT' y).mpr (.inr hyT')),
        relOpt_combineOpt_lr .seq hndTT' hxT hyT']; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_rl .seq hndU ((mR'T' x).mpr (.inl hxR')) ((mRT y).mpr (.inl hyR)),
        relOpt_combineOpt_ll .par ((mRR' x).mpr (.inr hxR')) ((mRR' y).mpr (.inl hyR)),
        relOpt_combineOpt_rl .seq hndRR' hxR' hyR]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_rl .seq hndU ((mR'T' x).mpr (.inl hxR')) ((mRT y).mpr (.inr hyT)),
        relOpt_combineOpt_lr .par hndV ((mRR' x).mpr (.inr hxR')) ((mTT' y).mpr (.inl hyT))]
       exact ⟨fun _ => rfl, fun h => absurd rfl h⟩)
    | (rw [relOpt_combineOpt_rr .seq hndU ((mR'T' x).mpr (.inl hxR')) ((mR'T' y).mpr (.inl hyR')),
        relOpt_combineOpt_ll .par hxR' hyR', relOpt_combineOpt_ll .par ((mRR' x).mpr (.inr hxR'))
        ((mRR' y).mpr (.inr hyR')), relOpt_combineOpt_rr .seq hndRR' hxR' hyR']; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_rr .seq hndU ((mR'T' x).mpr (.inl hxR')) ((mR'T' y).mpr (.inr hyT')),
        relOpt_combineOpt_lr .par hndR'T' hxR' hyT', relOpt_combineOpt_lr .par hndV
        ((mRR' x).mpr (.inr hxR')) ((mTT' y).mpr (.inr hyT'))]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_rl .seq hndU ((mR'T' x).mpr (.inr hxT')) ((mRT y).mpr (.inl hyR)),
        relOpt_combineOpt_rl .par hndV ((mTT' x).mpr (.inr hxT')) ((mRR' y).mpr (.inl hyR))]
       exact ⟨fun _ => rfl, fun h => absurd rfl h⟩)
    | (rw [relOpt_combineOpt_rl .seq hndU ((mR'T' x).mpr (.inr hxT')) ((mRT y).mpr (.inr hyT)),
        relOpt_combineOpt_rr .par hndV ((mTT' x).mpr (.inr hxT')) ((mTT' y).mpr (.inl hyT)),
        relOpt_combineOpt_rl .seq hndTT' hxT' hyT]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_rr .seq hndU ((mR'T' x).mpr (.inr hxT')) ((mR'T' y).mpr (.inl hyR')),
        relOpt_combineOpt_rl .par hndR'T' hxT' hyR', relOpt_combineOpt_rl .par hndV
        ((mTT' x).mpr (.inr hxT')) ((mRR' y).mpr (.inr hyR'))]; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_rr .seq hndU ((mR'T' x).mpr (.inr hxT')) ((mR'T' y).mpr (.inr hyT')),
        relOpt_combineOpt_rr .par hndR'T' hxT' hyT', relOpt_combineOpt_rr .par hndV ((mTT' x).mpr (.inr hxT'))
        ((mTT' y).mpr (.inr hyT')), relOpt_combineOpt_rr .seq hndTT' hxT' hyT']; exact ⟨id, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_none_l .seq (fun m => (mRT x).mp m |>.elim hxR hxT)
        (fun m => (mR'T' x).mp m |>.elim hxR' hxT'), relOpt_combineOpt_none_l .par
        (fun m => (mRR' x).mp m |>.elim hxR hxR') (fun m => (mTT' x).mp m |>.elim hxT hxT')]
       exact ⟨fun h => by contradiction, fun _ => rfl⟩)
    | (rw [relOpt_combineOpt_none_r .seq (fun m => (mRT y).mp m |>.elim hyR hyT)
        (fun m => (mR'T' y).mp m |>.elim hyR' hyT'), relOpt_combineOpt_none_r .par
        (fun m => (mRR' y).mp m |>.elim hyR hyR') (fun m => (mTT' y).mp m |>.elim hyT hyT')]
       exact ⟨fun h => by contradiction, fun _ => rfl⟩)

private theorem relRaw_nonAi_props (ctx : BVCtx) {r : BVRule}
    (hNonAi : ∀ c, r ≠ .aiDown c)
    (hndV : NNFTree.NoDupRaw BVAtom.dual (ctx.fill r.concl)) (x y : BVAtom) :
    (NNFTree.relRaw BVAtom.dual (ctx.fill r.prem) x y = some .par →
     NNFTree.relRaw BVAtom.dual (ctx.fill r.concl) x y = some .par) ∧
    (NNFTree.relRaw BVAtom.dual (ctx.fill r.concl) x y ≠ some .par →
     NNFTree.relRaw BVAtom.dual (ctx.fill r.concl) x y =
     NNFTree.relRaw BVAtom.dual (ctx.fill r.prem) x y) := by
  have hSameCnt : ∀ z, NNFTree.rawCount BVAtom.dual z r.prem =
      NNFTree.rawCount BVAtom.dual z r.concl := fun z => by
    cases r with
    | aiDown c => exact absurd rfl (hNonAi c)
    | switch _ _ _ | qDown _ _ _ _ =>
        dsimp only [BVRule.prem, BVRule.concl]; simp only [rawCount_conn]; omega
  have hndU : NNFTree.NoDupRaw BVAtom.dual (ctx.fill r.prem) := by
    rw [noDupRaw_iff_rawCount] at hndV ⊢; intro z
    have h1 := hndV z; rw [rawCount_fill] at h1; rw [rawCount_fill, hSameCnt z]; exact h1
  by_cases hBoth : 1 ≤ NNFTree.rawCount BVAtom.dual x r.prem ∧
      1 ≤ NNFTree.rawCount BVAtom.dual y r.prem
  · have hBothV : 1 ≤ NNFTree.rawCount BVAtom.dual x r.concl ∧
        1 ≤ NNFTree.rawCount BVAtom.dual y r.concl := by
      rw [← hSameCnt x, ← hSameCnt y]; exact hBoth
    rw [relRaw_fill_sub BVAtom.dual ctx r.prem hndU hBoth.1 hBoth.2,
      relRaw_fill_sub BVAtom.dual ctx r.concl hndV hBothV.1 hBothV.2]
    have hndUp : optNoDup (NNFTree.ofRaw BVAtom.dual r.prem) :=
      (noDupRaw_iff_rawCount BVAtom.dual _).mpr fun z =>
        Nat.le_trans (by rw [rawCount_fill]; omega) ((noDupRaw_iff_rawCount BVAtom.dual _).mp hndU z)
    have hndVp : optNoDup (NNFTree.ofRaw BVAtom.dual r.concl) :=
      (noDupRaw_iff_rawCount BVAtom.dual _).mpr fun z =>
        Nat.le_trans (by rw [rawCount_fill]; omega) ((noDupRaw_iff_rawCount BVAtom.dual _).mp hndV z)
    cases r with
    | aiDown c => exact absurd rfl (hNonAi c)
    | switch R T U => exact relOpt_switch_props _ _ _ hndUp hndVp x y
    | qDown R T R' T' => exact relOpt_qDown_props _ _ _ _ hndUp hndVp x y
  · have hEq := relRaw_fill_congr_outside BVAtom.dual ctx r.prem r.concl hndU hndV
      (by rw [hSameCnt x]) (by rw [hSameCnt y]) hBoth
    rw [hEq]; exact ⟨id, fun _ => rfl⟩

/-- `DualPar`: in a structure `U`, every present dual atom pair `(x, x.dual)` is related by
`par` (`↓`). -/
def DualPar (U : BVStruct) : Prop :=
  ∀ x : BVAtom, 1 ≤ NNFTree.rawCount BVAtom.dual x U →
    1 ≤ NNFTree.rawCount BVAtom.dual x.dual U →
    NNFTree.relRaw BVAtom.dual U x x.dual = some .par

private theorem dualPar_equiv {s t : BVStruct} (h : BVEquiv s t)
    (hnd : NNFTree.NoDupRaw BVAtom.dual t) (hs : DualPar s) : DualPar t := by
  intro x hx hxd
  have h1 := (NNFTree.rawCount_equiv BVAtom.dual_dual h x).symm ▸ hx
  have h2 := (NNFTree.rawCount_equiv BVAtom.dual_dual h x.dual).symm ▸ hxd
  rw [← NNFTree.relRaw_equiv BVAtom.dual_dual h (NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm h) hnd)]
  exact hs x h1 h2

/-- Any `BVDeriv A B` ending at a `NoDupRaw` structure `B` preserves `DualPar`. -/
theorem bvDeriv_dualPar {A B : BVStruct} (d : BVDeriv A B)
    (hnd : NNFTree.NoDupRaw BVAtom.dual B) (hA : DualPar A) : DualPar B := by
  induction d with
  | refl _ => exact hA
  | eqStep h rest ih =>
      exact ih hnd (dualPar_equiv h (noDupRaw_of_bvDeriv rest hnd) hA)
  | @step s t u ctx r hs ht rest ih =>
      have hndT : NNFTree.NoDupRaw BVAtom.dual t := noDupRaw_of_bvDeriv rest hnd
      refine ih hnd ?_
      subst hs; subst ht
      intro x hx hxd
      cases r with
      | aiDown c =>
          have hndPrem : NNFTree.NoDupRaw BVAtom.dual (ctx.fill .unit) :=
            noDupRaw_of_bvDeriv ((BVDeriv.single (.aiDown c)).inCtx ctx) hndT
          by_cases hxc : x = c ∨ x = c.dual
          · have hIn : ∀ z ∈ [c, c.dual], 1 ≤ NNFTree.rawCount BVAtom.dual z (BVRule.aiDown c).concl := by
              intro z hz; simp only [BVRule.concl, rawCount_conn, rawCount_leaf]
              rcases List.mem_cons.mp hz with rfl | hz1
              · simp
              · rw [List.mem_singleton.mp hz1]; simp
            have hSub := relRaw_fill_sub BVAtom.dual ctx (BVRule.aiDown c).concl hndT
              (hIn x (by rcases hxc with rfl | rfl <;> simp))
              (hIn x.dual (by rcases hxc with rfl | rfl <;> simp [BVAtom.dual_dual]))
            rw [hSub]
            rcases hxc with rfl | rfl <;>
              simp [BVRule.concl, NNFTree.relRaw, NNFTree.relOpt, NNFTree.ofRaw, NNFTree.normOfRaw,
                NNFTree.combineOpt, NNFTree.relTree, NNFTree.leaves, RelKind.ofConn,
                BVAtom.dual_ne, (BVAtom.dual_ne _).symm, BVAtom.dual_dual]
          · have hnot : x ≠ c ∧ x ≠ c.dual := ⟨fun e => hxc (.inl e), fun e => hxc (.inr e)⟩
            have hnotD : x.dual ≠ c ∧ x.dual ≠ c.dual :=
              ⟨fun e => hnot.2 (by rw [← BVAtom.dual_dual x, e]), fun e => hnot.1 (BVAtom.dual_inj e)⟩
            have hZero : ∀ (z : BVAtom), z ≠ c → z ≠ c.dual →
                NNFTree.rawCount BVAtom.dual z (BVRule.aiDown c).concl = 0 := fun z h1 h2 => by
              dsimp only [BVRule.concl]; rw [rawCount_conn]
              simp [NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw, NNFTree.normOfRaw,
                NNFTree.countLeaf, h1.symm, h2.symm]
            have hx0 := hZero x hnot.1 hnot.2
            have hxd0 := hZero x.dual hnotD.1 hnotD.2
            have hPrem0 : ∀ z, NNFTree.rawCount BVAtom.dual z (BVRule.aiDown c).prem = 0 := fun _ => rfl
            rw [rawCount_fill, hx0] at hx; rw [rawCount_fill, hxd0] at hxd
            have hxP : 1 ≤ NNFTree.rawCount BVAtom.dual x (ctx.fill .unit) := by rw [rawCount_fill]; exact hx
            have hxdP : 1 ≤ NNFTree.rawCount BVAtom.dual x.dual (ctx.fill .unit) := by rw [rawCount_fill]; exact hxd
            have hEq := relRaw_fill_congr_outside BVAtom.dual ctx (BVRule.aiDown c).prem
              (BVRule.aiDown c).concl hndPrem hndT
              ⟨fun h => by rw [hPrem0] at h; omega, fun h => by rw [hx0] at h; omega⟩
              ⟨fun h => by rw [hPrem0] at h; omega, fun h => by rw [hxd0] at h; omega⟩
              (fun hp => by have h0 := hp.1; rw [hPrem0] at h0; omega)
            rw [← hEq]; exact hA x hxP hxdP
      | switch R T U =>
          have h1 : 1 ≤ NNFTree.rawCount BVAtom.dual x (ctx.fill (BVRule.switch R T U).prem) := by
            rw [rawCount_fill] at hx ⊢; simp [BVRule.prem, BVRule.concl, rawCount_conn] at hx ⊢; omega
          have h2 : 1 ≤ NNFTree.rawCount BVAtom.dual x.dual (ctx.fill (BVRule.switch R T U).prem) := by
            rw [rawCount_fill] at hxd ⊢; simp [BVRule.prem, BVRule.concl, rawCount_conn] at hxd ⊢; omega
          exact (relRaw_nonAi_props ctx (fun c h => by cases h) hndT x x.dual).1 (hA x h1 h2)
      | qDown R T R' T' =>
          have h1 : 1 ≤ NNFTree.rawCount BVAtom.dual x (ctx.fill (BVRule.qDown R T R' T').prem) := by
            rw [rawCount_fill] at hx ⊢; simp [BVRule.prem, BVRule.concl, rawCount_conn] at hx ⊢; omega
          have h2 : 1 ≤ NNFTree.rawCount BVAtom.dual x.dual (ctx.fill (BVRule.qDown R T R' T').prem) := by
            rw [rawCount_fill] at hxd ⊢; simp [BVRule.prem, BVRule.concl, rawCount_conn] at hxd ⊢; omega
          exact (relRaw_nonAi_props ctx (fun c h => by cases h) hndT x x.dual).1 (hA x h1 h2)

/-- Every `BVProvable` structure with distinct atoms satisfies `DualPar`. -/
theorem bvProvable_dualPar {S : BVStruct} (h : BVProvable S) (hnd : NNFTree.NoDupRaw BVAtom.dual S) :
    DualPar S :=
  let ⟨d⟩ := h; bvDeriv_dualPar d hnd (fun _ hx _ => by
    simp [NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw, NNFTree.normOfRaw] at hx)

/-! ## Section 2: Lemma 7.3 (`0`-Table Forbidden 4-Atom Configurations) -/

/-- `relRaw` symmetry helper on any `NoDupRaw` structure. -/
theorem relRaw_symm {α : Type} [DecidableEq α] {dualLeaf : α → α} {s : RawTree α}
    (hnd : NNFTree.NoDupRaw dualLeaf s) (x y : α) :
    NNFTree.relRaw dualLeaf s y x = (NNFTree.relRaw dualLeaf s x y).map RelKind.flip := by
  dsimp only [NNFTree.NoDupRaw] at hnd
  dsimp only [NNFTree.relRaw, NNFTree.relOpt]
  cases ho : NNFTree.ofRaw dualLeaf s with
  | none => rfl
  | some t => rw [ho] at hnd; exact NNFTree.relTree_symm hnd x y

private theorem relRaw_flip_eq {α : Type} [DecidableEq α] {dualLeaf : α → α} {s : RawTree α}
    (hnd : NNFTree.NoDupRaw dualLeaf s) {x y : α} {r : RelKind}
    (h : NNFTree.relRaw dualLeaf s x y = some r) :
    NNFTree.relRaw dualLeaf s y x = some r.flip := by
  rw [relRaw_symm hnd x y, h]; rfl

private theorem same_nonPar_of_par_pair {α : Type} [DecidableEq α] {dualLeaf : α → α}
    {s : RawTree α} (hnd : NNFTree.NoDupRaw dualLeaf s) {p q q' : α}
    (hqq' : NNFTree.relRaw dualLeaf s q q' = some .par)
    (hpq : NNFTree.relRaw dualLeaf s p q ≠ some .par)
    (hpq' : NNFTree.relRaw dualLeaf s p q' ≠ some .par)
    (hp : 1 ≤ NNFTree.rawCount dualLeaf p s)
    (hq : 1 ≤ NNFTree.rawCount dualLeaf q s)
    (hq' : 1 ≤ NNFTree.rawCount dualLeaf q' s) :
    NNFTree.relRaw dualLeaf s p q = NNFTree.relRaw dualLeaf s p q' := by
  cases hs : NNFTree.ofRaw dualLeaf s with
  | none => rw [← optMem_iff_rawCount dualLeaf s p, hs] at hp; exact False.elim hp
  | some t =>
      dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw] at hnd hqq' hpq hpq' ⊢
      rw [hs] at hnd hqq' hpq hpq' ⊢; dsimp only [NNFTree.relOpt] at hqq' hpq hpq' ⊢
      have hmp := (mem_leaves_iff_rawCount_pos hs p).mpr hp
      have hmq := (mem_leaves_iff_rawCount_pos hs q).mpr hq
      have hmq' := (mem_leaves_iff_rawCount_pos hs q').mpr hq'
      have hne_pq : p ≠ q := fun e => by subst e; exact hpq' hqq'
      have hne_pq' : p ≠ q' := fun e => by
        subst e; exact hpq (by rw [NNFTree.relTree_flip_eq hnd hqq']; rfl)
      obtain ⟨r₁, hr₁⟩ := NNFTree.relTree_of_mem_ne hnd hmp hmq hne_pq
      obtain ⟨r₂, hr₂⟩ := NNFTree.relTree_of_mem_ne hnd hmp hmq' hne_pq'
      rw [hr₁, hr₂]
      have hr₁_ne : r₁ ≠ .par := fun e => hpq (by rw [hr₁, e])
      have hr₂_ne : r₂ ≠ .par := fun e => hpq' (by rw [hr₂, e])
      have htri := NNFTree.relTree_triangular hnd hr₁ hqq' (NNFTree.relTree_flip_eq hnd hr₂)
      simp only [RelKind.triClass, RelKind.triClass_flip] at htri
      cases r₁ <;> cases r₂ <;> simp_all [RelKind.triClass]
      all_goals first
        | exact absurd htri (by decide)
        | (have htr := NNFTree.relTree_seqL_trans hnd (NNFTree.relTree_flip_eq hnd hr₂) hr₁
           have hq'q := NNFTree.relTree_flip_eq hnd hqq'; rw [htr] at hq'q; cases hq'q)
        | (have htr := NNFTree.relTree_seqL_trans hnd (NNFTree.relTree_flip_eq hnd hr₁) hr₂
           rw [htr] at hqq'; cases hqq')

/-- Restriction predicate asserting `U` contains only atoms with IDs in `{a.id, b.id}`. -/
def OnlyTwoIds (a b : BVAtom) (U : BVStruct) : Prop :=
  ∀ x, 1 ≤ NNFTree.rawCount BVAtom.dual x U → x.id = a.id ∨ x.id = b.id

private theorem onlyTwoIds_equiv {a b : BVAtom} {s t : BVStruct} (h : BVEquiv s t)
    (ht : OnlyTwoIds a b t) : OnlyTwoIds a b s := fun x hx =>
  ht x ((NNFTree.rawCount_equiv BVAtom.dual_dual h x).symm ▸ hx)

private theorem onlyTwoIds_step {a b : BVAtom} (ctx : BVCtx) (r : BVRule)
    (ht : OnlyTwoIds a b (ctx.fill r.concl)) : OnlyTwoIds a b (ctx.fill r.prem) := fun x hx =>
  ht x (Nat.le_trans hx (rawCount_fill_le BVAtom.dual ctx (rawCount_rule_le r) x))

/-- 4-atom cross-relation consistency invariant (`NoMixedCross4`). -/
def NoMixedCross4 (a b : BVAtom) (U : BVStruct) : Prop :=
  a.id ≠ b.id →
  1 ≤ NNFTree.rawCount BVAtom.dual a U → 1 ≤ NNFTree.rawCount BVAtom.dual a.dual U →
  1 ≤ NNFTree.rawCount BVAtom.dual b U → 1 ≤ NNFTree.rawCount BVAtom.dual b.dual U →
  ∀ p₁ p₂ : BVAtom, p₁ ∈ [a, a.dual] → p₂ ∈ [a, a.dual] →
  ∀ q₁ q₂ : BVAtom, q₁ ∈ [b, b.dual] → q₂ ∈ [b, b.dual] →
    NNFTree.relRaw BVAtom.dual U p₁ q₁ ≠ some .par →
    NNFTree.relRaw BVAtom.dual U p₂ q₂ ≠ some .par →
    NNFTree.relRaw BVAtom.dual U p₁ q₁ = NNFTree.relRaw BVAtom.dual U p₂ q₂

private theorem noMixedCross4_equiv {a b : BVAtom} {s t : BVStruct} (h : BVEquiv s t)
    (hnd : NNFTree.NoDupRaw BVAtom.dual t) (hs : NoMixedCross4 a b s) : NoMixedCross4 a b t := by
  intro hne ha had hb hbd p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ hnp₁ hnp₂
  have hndS := NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm h) hnd
  have h1 : ∀ z, 1 ≤ NNFTree.rawCount BVAtom.dual z s ↔ 1 ≤ NNFTree.rawCount BVAtom.dual z t :=
    fun z => by rw [NNFTree.rawCount_equiv BVAtom.dual_dual h z]
  have h2 : ∀ x y, NNFTree.relRaw BVAtom.dual t x y = NNFTree.relRaw BVAtom.dual s x y :=
    fun x y => (NNFTree.relRaw_equiv BVAtom.dual_dual h hndS x y).symm
  rw [h2 p₁ q₁, h2 p₂ q₂]
  exact hs hne ((h1 a).mpr ha) ((h1 a.dual).mpr had) ((h1 b).mpr hb) ((h1 b.dual).mpr hbd)
    p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ (by rwa [← h2]) (by rwa [← h2])

private theorem same_id_cases {x y : BVAtom} (h : x.id = y.id) : x = y ∨ x = y.dual := by
  cases x with | mk xi xp => cases y with | mk yi yp =>
    dsimp only at h; subst h; cases xp <;> cases yp <;> simp [BVAtom.dual]

private theorem mem_pair_iff {u x : BVAtom} : u ∈ [x, x.dual] ↔ u = x ∨ u = x.dual := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false]

private theorem noMixedCross4_aiDown_left {a b c : BVAtom} (ctx : BVCtx)
    (hndT : NNFTree.NoDupRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl))
    (hDualT : DualPar (ctx.fill (BVRule.aiDown c).concl))
    (hca : c.id = a.id) :
    NoMixedCross4 a b (ctx.fill (BVRule.aiDown c).concl) := by
  intro hne ha had hb hbd p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ hnp₁ hnp₂
  have hParB : NNFTree.relRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl) b b.dual = some .par :=
    hDualT b hb hbd
  have hcc : (c = a ∧ c.dual = a.dual) ∨ (c = a.dual ∧ c.dual = a) := by
    rcases same_id_cases hca with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, BVAtom.dual_dual a⟩
  have haIn : ∀ p ∈ [a, a.dual], 1 ≤ NNFTree.rawCount BVAtom.dual p (BVRule.aiDown c).concl := by
    intro p hp; rw [mem_pair_iff] at hp
    dsimp only [BVRule.concl]; rw [rawCount_conn, rawCount_leaf, rawCount_leaf]
    rcases hcc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hp with rfl | rfl <;> simp [BVAtom.dual_dual]
  have hqOut : ∀ q ∈ [b, b.dual], NNFTree.rawCount BVAtom.dual q (BVRule.aiDown c).concl = 0 := by
    intro q hq; rw [mem_pair_iff] at hq
    have hqid : q.id = b.id := by rcases hq with rfl | rfl <;> rfl
    have hqc : q ≠ c := fun e => hne (hca.symm.trans (by rw [← hqid, e]))
    have hqcd : q ≠ c.dual := fun e => hne (hca.symm.trans (by rw [← hqid, e]; rfl))
    dsimp only [BVRule.concl]; rw [rawCount_conn, rawCount_leaf, rawCount_leaf]
    simp [hqc.symm, hqcd.symm]
  have hqIn : ∀ q ∈ [b, b.dual],
      1 ≤ NNFTree.rawCount BVAtom.dual q (ctx.fill (BVRule.aiDown c).concl) := fun q hq => by
    rw [mem_pair_iff] at hq; rcases hq with rfl | rfl <;> first | exact hb | exact hbd
  have hHomogA : ∀ p ∈ [a, a.dual], ∀ q ∈ [b, b.dual],
      NNFTree.relRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl) p q =
      NNFTree.relRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl) a q := fun p hp q hq => by
    rw [mem_pair_iff] at hp; rcases hp with rfl | rfl
    · rfl
    · have h1 := relRaw_fill_homog BVAtom.dual_dual ctx (BVRule.aiDown c).concl hndT
        (hqIn q hq) (hqOut q hq) (haIn a (by simp)) (haIn a.dual (by simp))
      rw [relRaw_symm hndT a q, relRaw_symm hndT a.dual q] at h1
      cases hr1 : NNFTree.relRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl) a q <;>
        cases hr2 : NNFTree.relRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl) a.dual q <;>
        simp_all [Option.map]
      rename_i r₁ r₂; cases r₁ <;> cases r₂ <;> simp [RelKind.flip] at h1 <;> rfl
  rw [hHomogA p₁ hp₁ q₁ hq₁, hHomogA p₂ hp₂ q₂ hq₂] at *
  rw [mem_pair_iff] at hq₁ hq₂
  rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
  · rfl
  · exact same_nonPar_of_par_pair hndT hParB hnp₁ hnp₂ ha hb hbd
  · exact (same_nonPar_of_par_pair hndT hParB hnp₂ hnp₁ ha hb hbd).symm
  · rfl

private theorem noMixedCross4_aiDown {a b c : BVAtom} (ctx : BVCtx)
    (hndT : NNFTree.NoDupRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl))
    (hDualT : DualPar (ctx.fill (BVRule.aiDown c).concl))
    (hIdsT : OnlyTwoIds a b (ctx.fill (BVRule.aiDown c).concl)) :
    NoMixedCross4 a b (ctx.fill (BVRule.aiDown c).concl) := by
  have hCin : 1 ≤ NNFTree.rawCount BVAtom.dual c (ctx.fill (BVRule.aiDown c).concl) := by
    rw [rawCount_fill]; simp [BVRule.concl, rawCount_conn, rawCount_leaf]; omega
  rcases hIdsT c hCin with hca | hcb
  · exact noMixedCross4_aiDown_left ctx hndT hDualT hca
  · intro hne ha had hb hbd p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ hnp₁ hnp₂
    have hFlip : ∀ x y,
        NNFTree.relRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl) x y ≠ some .par →
        NNFTree.relRaw BVAtom.dual (ctx.fill (BVRule.aiDown c).concl) y x ≠ some .par :=
      fun x y h heq => h (by simpa [RelKind.flip] using relRaw_flip_eq hndT heq)
    have h := noMixedCross4_aiDown_left (a := b) (b := a) ctx hndT hDualT hcb hne.symm
      hb hbd ha had q₁ q₂ hq₁ hq₂ p₁ p₂ hp₁ hp₂ (hFlip _ _ hnp₁) (hFlip _ _ hnp₂)
    rw [relRaw_symm hndT q₁ p₁, relRaw_symm hndT q₂ p₂, h]

private theorem onlyTwoIds_of_bvDeriv {a b : BVAtom} {A B : BVStruct} (d : BVDeriv A B)
    (h : OnlyTwoIds a b B) : OnlyTwoIds a b A := by
  induction d with
  | refl _ => exact h
  | eqStep hEq _ ih => exact onlyTwoIds_equiv hEq (ih h)
  | step ctx r hs ht _ ih => exact hs ▸ onlyTwoIds_step ctx r (ht ▸ ih h)

private theorem bvDeriv_noMixedCross4 {a b : BVAtom} {A B : BVStruct} (d : BVDeriv A B)
    (hnd : NNFTree.NoDupRaw BVAtom.dual B) (hDualA : DualPar A)
    (hIdsB : OnlyTwoIds a b B) (hMixA : NoMixedCross4 a b A) : NoMixedCross4 a b B := by
  induction d with
  | refl _ => exact hMixA
  | eqStep h rest ih =>
      have hndT := noDupRaw_of_bvDeriv rest hnd
      have hDualT := dualPar_equiv h hndT hDualA
      exact ih hnd hDualT hIdsB (noMixedCross4_equiv h hndT hMixA)
  | @step s t u ctx r hs ht rest ih =>
      have hndT := noDupRaw_of_bvDeriv rest hnd
      have hDualT := bvDeriv_dualPar (BVDeriv.step ctx r hs ht (.refl _)) hndT hDualA
      have hIdsT : OnlyTwoIds a b t := onlyTwoIds_of_bvDeriv rest hIdsB
      refine ih hnd hDualT hIdsB ?_
      subst hs; subst ht
      cases r with
      | aiDown c => exact noMixedCross4_aiDown ctx hndT hDualT hIdsT
      | switch R T U =>
          intro hne ha had hb hbd p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ hnp₁ hnp₂
          have hP1 := relRaw_nonAi_props ctx (fun c h => by cases h) hndT p₁ q₁
          have hP2 := relRaw_nonAi_props ctx (fun c h => by cases h) hndT p₂ q₂
          rw [hP1.2 hnp₁, hP2.2 hnp₂]
          have hInP : ∀ {z}, 1 ≤ NNFTree.rawCount BVAtom.dual z (ctx.fill (BVRule.switch R T U).concl) →
              1 ≤ NNFTree.rawCount BVAtom.dual z (ctx.fill (BVRule.switch R T U).prem) := fun {z} hz => by
            rw [rawCount_fill] at hz ⊢; dsimp only [BVRule.prem, BVRule.concl] at hz ⊢
            simp only [rawCount_conn] at hz ⊢; omega
          exact hMixA hne (hInP ha) (hInP had) (hInP hb) (hInP hbd) p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂
            (by rw [← hP1.2 hnp₁]; exact hnp₁) (by rw [← hP2.2 hnp₂]; exact hnp₂)
      | qDown R T R' T' =>
          intro hne ha had hb hbd p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ hnp₁ hnp₂
          have hP1 := relRaw_nonAi_props ctx (fun c h => by cases h) hndT p₁ q₁
          have hP2 := relRaw_nonAi_props ctx (fun c h => by cases h) hndT p₂ q₂
          rw [hP1.2 hnp₁, hP2.2 hnp₂]
          have hInP : ∀ {z}, 1 ≤ NNFTree.rawCount BVAtom.dual z (ctx.fill (BVRule.qDown R T R' T').concl) →
              1 ≤ NNFTree.rawCount BVAtom.dual z (ctx.fill (BVRule.qDown R T R' T').prem) := fun {z} hz => by
            rw [rawCount_fill] at hz ⊢; dsimp only [BVRule.prem, BVRule.concl] at hz ⊢
            simp only [rawCount_conn] at hz ⊢; omega
          exact hMixA hne (hInP ha) (hInP had) (hInP hb) (hInP hbd) p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂
            (by rw [← hP1.2 hnp₁]; exact hnp₁) (by rw [← hP2.2 hnp₂]; exact hnp₂)

/-- Every 4-atom-restricted `BVProvable` structure satisfies `NoMixedCross4`. -/
theorem bvProvable_noMixedCross4_of_onlyTwoIds {a b : BVAtom} {S : BVStruct}
    (h : BVProvable S) (hnd : NNFTree.NoDupRaw BVAtom.dual S) (hIds : OnlyTwoIds a b S) :
    NoMixedCross4 a b S :=
  let ⟨d⟩ := h
  bvDeriv_noMixedCross4 d hnd
    (fun _ hx _ => by simp [NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw, NNFTree.normOfRaw] at hx)
    hIds (fun _ hx _ => by simp [NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw, NNFTree.normOfRaw] at hx)

/-- Lemma 7.3 forbidden configuration 1 (`[(a, b̄), (ā, b)]`). -/
def Forbidden4_1 (S : BVStruct) (a b : BVAtom) : Prop :=
  a.id ≠ b.id ∧
  1 ≤ NNFTree.rawCount BVAtom.dual a S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual a.dual S ∧
  1 ≤ NNFTree.rawCount BVAtom.dual b S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual b.dual S ∧
  NNFTree.relRaw BVAtom.dual S a a.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S b b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a b = some .par ∧
  NNFTree.relRaw BVAtom.dual S a.dual b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a b.dual = some .copar ∧
  NNFTree.relRaw BVAtom.dual S a.dual b = some .copar

/-- Lemma 7.3 forbidden configuration 2 (`[⟨a; b̄⟩, (ā, b)]`). -/
def Forbidden4_2 (S : BVStruct) (a b : BVAtom) : Prop :=
  a.id ≠ b.id ∧
  1 ≤ NNFTree.rawCount BVAtom.dual a S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual a.dual S ∧
  1 ≤ NNFTree.rawCount BVAtom.dual b S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual b.dual S ∧
  NNFTree.relRaw BVAtom.dual S a a.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S b b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a b = some .par ∧
  NNFTree.relRaw BVAtom.dual S a.dual b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a b.dual = some .seqL ∧
  NNFTree.relRaw BVAtom.dual S a.dual b = some .copar

/-- Lemma 7.3 forbidden configuration 3 (`[⟨a; b̄⟩, ⟨b; ā⟩]`). -/
def Forbidden4_3 (S : BVStruct) (a b : BVAtom) : Prop :=
  a.id ≠ b.id ∧
  1 ≤ NNFTree.rawCount BVAtom.dual a S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual a.dual S ∧
  1 ≤ NNFTree.rawCount BVAtom.dual b S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual b.dual S ∧
  NNFTree.relRaw BVAtom.dual S a a.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S b b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a b = some .par ∧
  NNFTree.relRaw BVAtom.dual S a.dual b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a b.dual = some .seqL ∧
  NNFTree.relRaw BVAtom.dual S b a.dual = some .seqL

/-- Combined predicate for any of the three Lemma 7.3 forbidden 4-atom configurations. -/
def HasForbidden4 (S : BVStruct) (a b : BVAtom) : Prop :=
  Forbidden4_1 S a b ∨ Forbidden4_2 S a b ∨ Forbidden4_3 S a b

private theorem normCount_eraseAtomById (keep : Nat → Bool) :
    ∀ (p : Bool) (x : BVAtom) (S : BVStruct),
      NNFTree.normCount BVAtom.dual p x (eraseAtomById keep S) =
      if keep x.id then NNFTree.normCount BVAtom.dual p x S else 0
  | _, _, .unit => by simp [eraseAtomById, NNFTree.normCount, NNFTree.normOfRaw]
  | p, x, .leaf a => by
      dsimp only [eraseAtomById]
      cases hka : keep a.id <;> cases hkx : keep x.id <;> cases p <;>
        simp [hka, hkx, NNFTree.normCount, NNFTree.normOfRaw, NNFTree.countLeaf]
      all_goals (intro h; have hi := congrArg BVAtom.id h; change a.id = x.id at hi
                 rw [hi, hkx] at hka; cases hka)
  | true, x, .conn c l r => by
      dsimp only [eraseAtomById]
      change optCount x (NNFTree.combineOpt c _ _) =
        if keep x.id then optCount x (NNFTree.combineOpt c _ _) else 0
      rw [optCount_combineOpt, optCount_combineOpt]
      have ihl := normCount_eraseAtomById keep true x l
      have ihr := normCount_eraseAtomById keep true x r
      change optCount x _ = if keep x.id then optCount x _ else 0 at ihl ihr
      rw [ihl, ihr]; by_cases hk : keep x.id <;> simp [hk]
  | false, x, .conn c l r => by
      dsimp only [eraseAtomById]
      change optCount x (NNFTree.combineOpt c.dual _ _) =
        if keep x.id then optCount x (NNFTree.combineOpt c.dual _ _) else 0
      rw [optCount_combineOpt, optCount_combineOpt]
      have ihl := normCount_eraseAtomById keep false x l
      have ihr := normCount_eraseAtomById keep false x r
      change optCount x _ = if keep x.id then optCount x _ else 0 at ihl ihr
      rw [ihl, ihr]; by_cases hk : keep x.id <;> simp [hk]
  | p, x, .neg s => normCount_eraseAtomById keep (!p) x s

private theorem rawCount_eraseAtomById (keep : Nat → Bool) (x : BVAtom) (S : BVStruct) :
    NNFTree.rawCount BVAtom.dual x (eraseAtomById keep S) =
    if keep x.id then NNFTree.rawCount BVAtom.dual x S else 0 :=
  normCount_eraseAtomById keep true x S

/-- Strong exclusion of forbidden configuration 2 (`a ⊳ b̄` and `ā ↑ b`) requiring only
presence of `{a, ā, b, b̄}` in a `BVProvable`, `NoDupRaw` structure `S`. -/
private theorem lemma_7_3_noMixed_pair {S : BVStruct} (hProv : BVProvable S)
    (hnd : NNFTree.NoDupRaw BVAtom.dual S) {a b : BVAtom} (hne : a.id ≠ b.id)
    (ha : 1 ≤ NNFTree.rawCount BVAtom.dual a S) (had : 1 ≤ NNFTree.rawCount BVAtom.dual a.dual S)
    (hb : 1 ≤ NNFTree.rawCount BVAtom.dual b S) (hbd : 1 ≤ NNFTree.rawCount BVAtom.dual b.dual S)
    {r₁ r₂ : RelKind} (hr₁ : r₁ ≠ .par) (hr₂ : r₂ ≠ .par) (hneR : r₁ ≠ r₂)
    (h1 : NNFTree.relRaw BVAtom.dual S a b.dual = some r₁)
    (h2 : NNFTree.relRaw BVAtom.dual S a.dual b = some r₂) : False := by
  let keep : Nat → Bool := fun k => k == a.id || k == b.id
  let S' := eraseAtomById keep S
  have hkA : keep a.id = true := by dsimp only [keep]; rw [Bool.or_eq_true, beq_iff_eq]; exact .inl rfl
  have hkAd : keep a.dual.id = true := hkA
  have hkB : keep b.id = true := by dsimp only [keep]; rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]; exact .inr rfl
  have hkBd : keep b.dual.id = true := hkB
  have hIds : OnlyTwoIds a b S' := fun x hx => by
    rw [rawCount_eraseAtomById] at hx
    cases hkx : keep x.id with
    | false => rw [hkx] at hx; exact False.elim (Nat.not_succ_le_zero 0 hx)
    | true => dsimp only [keep] at hkx; rwa [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hkx
  have hMix := bvProvable_noMixedCross4_of_onlyTwoIds (bvProvable_eraseById keep hProv)
    (noDupRaw_eraseById keep hnd) hIds hne (by simpa [rawCount_eraseAtomById, hkA] using ha)
    (by simpa [rawCount_eraseAtomById, hkAd] using had)
    (by simpa [rawCount_eraseAtomById, hkB] using hb)
    (by simpa [rawCount_eraseAtomById, hkBd] using hbd)
    a a.dual List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    b.dual b (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h1' : NNFTree.relRaw BVAtom.dual S' a b.dual = some r₁ := by
    rw [relRaw_eraseById keep hnd hkA hkBd]; exact h1
  have h2' : NNFTree.relRaw BVAtom.dual S' a.dual b = some r₂ := by
    rw [relRaw_eraseById keep hnd hkAd hkB]; exact h2
  have hEq := hMix (by rw [h1']; exact fun e => hr₁ (Option.some.inj e))
    (by rw [h2']; exact fun e => hr₂ (Option.some.inj e))
  rw [h1', h2'] at hEq; exact hneR (Option.some.inj hEq)

/-- Strong exclusion of forbidden configuration 2 (`a ⊳ b̄` and `ā ↑ b`) requiring only
presence of `{a, ā, b, b̄}` in a `BVProvable`, `NoDupRaw` structure `S`. -/
theorem lemma_7_3_f2_strong {S : BVStruct} (hProv : BVProvable S)
    (hnd : NNFTree.NoDupRaw BVAtom.dual S) {a b : BVAtom} (hne : a.id ≠ b.id)
    (ha : 1 ≤ NNFTree.rawCount BVAtom.dual a S) (had : 1 ≤ NNFTree.rawCount BVAtom.dual a.dual S)
    (hb : 1 ≤ NNFTree.rawCount BVAtom.dual b S) (hbd : 1 ≤ NNFTree.rawCount BVAtom.dual b.dual S)
    (h1 : NNFTree.relRaw BVAtom.dual S a b.dual = some .seqL)
    (h2 : NNFTree.relRaw BVAtom.dual S a.dual b = some .copar) : False :=
  lemma_7_3_noMixed_pair hProv hnd hne ha had hb hbd (by decide) (by decide) (by decide) h1 h2

/-- Strong exclusion of forbidden configuration 3 (`a ⊳ b̄` and `b ⊳ ā`) requiring only
presence of `{a, ā, b, b̄}` in a `BVProvable`, `NoDupRaw` structure `S`. -/
theorem lemma_7_3_f3_strong {S : BVStruct} (hProv : BVProvable S)
    (hnd : NNFTree.NoDupRaw BVAtom.dual S) {a b : BVAtom} (hne : a.id ≠ b.id)
    (ha : 1 ≤ NNFTree.rawCount BVAtom.dual a S) (had : 1 ≤ NNFTree.rawCount BVAtom.dual a.dual S)
    (hb : 1 ≤ NNFTree.rawCount BVAtom.dual b S) (hbd : 1 ≤ NNFTree.rawCount BVAtom.dual b.dual S)
    (h1 : NNFTree.relRaw BVAtom.dual S a b.dual = some .seqL)
    (h2 : NNFTree.relRaw BVAtom.dual S b a.dual = some .seqL) : False :=
  lemma_7_3_noMixed_pair hProv hnd hne ha had hb hbd (by decide) (by decide) (by decide)
    h1 (relRaw_flip_eq hnd h2)

/-- Refutation of Lemma 7.3 forbidden configuration 1 (`[(a, b̄), (ā, b)]`) via `Thm. 5.4` and
Boolean soundness (`bvProvable_ks_eval`). -/
theorem lemma_7_3_f1 {S : BVStruct} (hProv : BVProvable S)
    (hnd : NNFTree.NoDupRaw BVAtom.dual S) {a b : BVAtom} (hf : Forbidden4_1 S a b) : False := by
  rcases hf with ⟨hne, ha, had, hb, hbd, haa, hbb, hab, hadbd, habd, hadb⟩
  let keep : Nat → Bool := fun k => k == a.id || k == b.id
  let S' := eraseAtomById keep S
  let f1 : BVStruct := .mkPar (.mkCopar (.leaf a) (.leaf b.dual)) (.mkCopar (.leaf a.dual) (.leaf b))
  have hkA : keep a.id = true := by dsimp only [keep]; rw [Bool.or_eq_true, beq_iff_eq]; exact .inl rfl
  have hkAd : keep a.dual.id = true := hkA
  have hkB : keep b.id = true := by dsimp only [keep]; rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]; exact .inr rfl
  have hkBd : keep b.dual.id = true := hkB
  have hnd' := noDupRaw_eraseById keep hnd; have hProv' := bvProvable_eraseById keep hProv
  have hNeId : ∀ {u v : BVAtom}, u.id = a.id → v.id = b.id → u ≠ v :=
    fun hu hv e => hne (hu.symm.trans ((congrArg BVAtom.id e).trans hv))
  have hneAdBd : a.dual ≠ b.dual := hNeId rfl rfl; have hneABd : a ≠ b.dual := hNeId rfl rfl
  have hneAdB : a.dual ≠ b := hNeId rfl rfl; have hneAB : a ≠ b := hNeId rfl rfl
  have hNnfF1 : NNFTree.ofRaw BVAtom.dual f1 =
      some (.bin .par (.bin .copar (.leaf a) (.leaf b.dual)) (.bin .copar (.leaf a.dual) (.leaf b))) := rfl
  have hndF1 : NNFTree.NoDupRaw BVAtom.dual f1 := by
    change optNoDup (NNFTree.ofRaw BVAtom.dual f1); rw [hNnfF1]
    simp [optNoDup, NNFTree.NoDup, NNFTree.leaves, List.nodup_cons, BVAtom.dual_ne,
      (BVAtom.dual_ne a).symm, (BVAtom.dual_ne b).symm, hneAB, hneABd, hneAdB, hneAdBd,
      hneAB.symm, hneABd.symm, hneAdB.symm, hneAdBd.symm]
  have hMem : ∀ x : BVAtom,
      (1 ≤ NNFTree.rawCount BVAtom.dual x S') ↔ (1 ≤ NNFTree.rawCount BVAtom.dual x f1) := by
    intro x
    have hF1 : (1 ≤ NNFTree.rawCount BVAtom.dual x f1) ↔
        (x = a ∨ x = b.dual ∨ x = a.dual ∨ x = b) := by
      rw [← mem_leaves_iff_rawCount_pos hNnfF1 x]
      simp [NNFTree.leaves, or_assoc]
    rw [hF1, rawCount_eraseAtomById]
    constructor
    · intro hx; cases hkx : keep x.id with
      | false => rw [hkx] at hx; exact False.elim (Nat.not_succ_le_zero 0 hx)
      | true => dsimp only [keep] at hkx; rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hkx
                rcases hkx with hxa | hxb
                · rcases same_id_cases hxa with rfl | rfl <;> simp
                · rcases same_id_cases hxb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact by simpa [hkA] using ha
      · exact by simpa [hkBd] using hbd
      · exact by simpa [hkAd] using had
      · exact by simpa [hkB] using hb
  have hRel : ∀ x y : BVAtom,
      NNFTree.relRaw BVAtom.dual S' x y = NNFTree.relRaw BVAtom.dual f1 x y := by
    let tF1 : NNFTree BVAtom :=
      .bin .par (.bin .copar (.leaf a) (.leaf b.dual)) (.bin .copar (.leaf a.dual) (.leaf b))
    have hNone : ∀ {s : BVStruct} {u v : BVAtom},
        (¬ optMem u (NNFTree.ofRaw BVAtom.dual s) ∨ ¬ optMem v (NNFTree.ofRaw BVAtom.dual s)) →
        NNFTree.relRaw BVAtom.dual s u v = none := fun {s u v} h => by
      dsimp only [NNFTree.relRaw, NNFTree.relOpt, optMem] at h ⊢
      cases hs : NNFTree.ofRaw BVAtom.dual s with
      | none => rfl
      | some t => rw [hs] at h; exact NNFTree.relTree_eq_none_of_not_mem t h
    have hSelf : ∀ (s : BVStruct) (u : BVAtom), NNFTree.relRaw BVAtom.dual s u u = none := fun s u => by
      dsimp only [NNFTree.relRaw, NNFTree.relOpt]
      cases hs : NNFTree.ofRaw BVAtom.dual s with
      | none => rfl
      | some t => exact NNFTree.relTree_irrefl t u
    have hF1Rel : ∀ {u v : BVAtom}, NNFTree.relRaw BVAtom.dual f1 u v = tF1.relTree u v := fun {u v} => by
      dsimp only [NNFTree.relRaw, NNFTree.relOpt]; rw [hNnfF1]
    have hF1Mem : ∀ z, 1 ≤ NNFTree.rawCount BVAtom.dual z f1 →
        z = a ∨ z = b.dual ∨ z = a.dual ∨ z = b := fun z hz => by
      rw [← mem_leaves_iff_rawCount_pos hNnfF1 z] at hz
      simp only [NNFTree.leaves, List.mem_append, List.mem_singleton, or_assoc] at hz; exact hz
    intro x y
    by_cases hx : 1 ≤ NNFTree.rawCount BVAtom.dual x f1
    · by_cases hy : 1 ≤ NNFTree.rawCount BVAtom.dual y f1
      · rcases hF1Mem x hx with hxE | hxE | hxE | hxE <;>
          rcases hF1Mem y hy with hyE | hyE | hyE | hyE <;> rw [hxE, hyE]
        all_goals first
          | rw [hSelf, hSelf]
          | ((first
              | rw [relRaw_eraseById keep hnd hkA hkAd, haa]
              | rw [relRaw_eraseById keep hnd hkA hkB, hab]
              | rw [relRaw_eraseById keep hnd hkA hkBd, habd]
              | rw [relRaw_eraseById keep hnd hkAd hkA, relRaw_flip_eq hnd haa]
              | rw [relRaw_eraseById keep hnd hkAd hkB, hadb]
              | rw [relRaw_eraseById keep hnd hkAd hkBd, hadbd]
              | rw [relRaw_eraseById keep hnd hkB hkA, relRaw_flip_eq hnd hab]
              | rw [relRaw_eraseById keep hnd hkB hkAd, relRaw_flip_eq hnd hadb]
              | rw [relRaw_eraseById keep hnd hkB hkBd, hbb]
              | rw [relRaw_eraseById keep hnd hkBd hkA, relRaw_flip_eq hnd habd]
              | rw [relRaw_eraseById keep hnd hkBd hkAd, relRaw_flip_eq hnd hadbd]
              | rw [relRaw_eraseById keep hnd hkBd hkB, relRaw_flip_eq hnd hbb]);
             rw [hF1Rel]; simp [tF1, NNFTree.relTree, NNFTree.leaves, RelKind.ofConn, RelKind.flip,
               BVAtom.dual_ne, (BVAtom.dual_ne _).symm, hneAB, hneAB.symm, hneABd, hneABd.symm,
               hneAdB, hneAdB.symm, hneAdBd, hneAdBd.symm])
      · rw [hNone (.inr (fun m => hy ((hMem y).mp ((optMem_iff_rawCount BVAtom.dual S' y).mp m)))),
            hNone (.inr (fun m => hy ((optMem_iff_rawCount BVAtom.dual f1 y).mp m)))]
    · rw [hNone (.inl (fun m => hx ((hMem x).mp ((optMem_iff_rawCount BVAtom.dual S' x).mp m)))),
          hNone (.inl (fun m => hx ((optMem_iff_rawCount BVAtom.dual f1 x).mp m)))]
  have hEq := CanonBV.bvEquiv_of_sameRelRaw BVAtom.dual_dual hnd' hndF1 hMem hRel
  have hProvF1 : BVProvable f1 := let ⟨d'⟩ := hProv'; ⟨d'.trans (.eqStep hEq (.refl f1))⟩
  let α : Nat → Bool := fun k => if k = a.id then a.pol else if k = b.id then b.pol else false
  have hAa : α a.id = a.pol := by dsimp only [α]; simp
  have hAb : α b.id = b.pol := by dsimp only [α]; simp [hne.symm]
  have hEv := bvProvable_ks_eval hProvF1 α; rw [hNnfF1] at hEv
  cases haP : a.pol <;> cases hbP : b.pol <;>
    simp [optToKS, nnfToKS, KSForm.eval, BVAtom.dual, hAa, hAb, haP, hbP] at hEv

/-- **Lemma 7.3 (`Tiu06` p. 15):** No `BV`-provable distinct-atom structure contains any of the
three forbidden 4-atom configurations `[(a, b̄), (ā, b)]`, `[⟨a; b̄⟩, (ā, b)]`, or
`[⟨a; b̄⟩, ⟨b; ā⟩]`. -/
theorem lemma_7_3_no_forbidden4 {S : BVStruct} (hProv : BVProvable S)
    (hnd : NNFTree.NoDupRaw BVAtom.dual S) (a b : BVAtom) : ¬ HasForbidden4 S a b := by
  rintro (h1 | h2 | h3)
  · exact lemma_7_3_f1 hProv hnd h1
  · rcases h2 with ⟨hne, ha, had, hb, hbd, _, _, _, _, h1, h2⟩
    exact lemma_7_3_f2_strong hProv hnd hne ha had hb hbd h1 h2
  · rcases h3 with ⟨hne, ha, had, hb, hbd, _, _, _, _, h1, h2⟩
    exact lemma_7_3_f3_strong hProv hnd hne ha had hb hbd h1 h2

/-! ## Section 3: Shallow Ordering (`Def. 6.1`), Schemes (`Def. 6.2`), and Systems (`Defs. 6.3–6.4`) -/

/-- Ordering on structural relations (`↓ ≺ ⊳ ≺ ↑` and `↓ ≺ ⊲ ≺ ↑`, Definition 6.1). -/
def RelPrec (rR rT : RelKind) : Prop :=
  match rT with
  | .par => rR = .par
  | .seqL => rR = .seqL ∨ rR = .par
  | .seqR => rR = .seqR ∨ rR = .par
  | .copar => True

/-- `RelPrec` is reflexive. -/
theorem RelPrec.refl (r : RelKind) : RelPrec r r := by
  cases r <;> simp [RelPrec]

/-- `RelPrec` commutes with `RelKind.flip`. -/
theorem RelPrec.flip {rR rT : RelKind} (h : RelPrec rR rT) : RelPrec rR.flip rT.flip := by
  cases rR <;> cases rT <;> simp [RelPrec, RelKind.flip] at h ⊢ <;> exact h

/-- If `RelPrec .seqL rT`, then `rT = .seqL` or `rT = .copar`. -/
theorem RelPrec.seqL_cases {rT : RelKind} (h : RelPrec .seqL rT) : rT = .seqL ∨ rT = .copar := by
  cases rT <;> simp [RelPrec] at h <;> simp

/-- If `rR ≠ .par` and `RelPrec rR rT`, then `rT ≠ .par`. -/
theorem RelPrec.ne_par {rR rT : RelKind} (h : RelPrec rR rT) (hR : rR ≠ .par) : rT ≠ .par := by
  intro e; subst e; exact hR h

/-- Relation-web weakening predicate `R ≺_w T` (`WebPrec`). -/
def WebPrec {α : Type} [DecidableEq α] (dualLeaf : α → α) (R T : RawTree α) : Prop :=
  ∀ x y : α, ∀ rT : RelKind, NNFTree.relRaw dualLeaf T x y = some rT →
    ∃ rR : RelKind, NNFTree.relRaw dualLeaf R x y = some rR ∧ RelPrec rR rT

/-- Equality of leaf-occurrence sets (`o R = o T`). -/
def SameLeaves {α : Type} [DecidableEq α] (dualLeaf : α → α) (R T : RawTree α) : Prop :=
  ∀ x : α, (1 ≤ NNFTree.rawCount dualLeaf x R) ↔ (1 ≤ NNFTree.rawCount dualLeaf x T)

/-- Strict structure ordering `R ≺ T` (Definition 6.1). -/
def StructPrec {α : Type} [DecidableEq α] (dualLeaf : α → α) (R T : RawTree α) : Prop :=
  ¬ RawEquiv dualLeaf R T ∧ SameLeaves dualLeaf R T ∧ WebPrec dualLeaf R T

/-- Leaf type for structure schemes (Definition 6.2): tagged concrete atoms and polarized
structure variables. -/
inductive SchemeLeaf where
  | atom (a : BVAtom) (occ : Nat)
  | var (id : Nat) (pol : Bool)
  deriving DecidableEq, Repr, Inhabited

namespace SchemeLeaf
/-- De Morgan dual of a `SchemeLeaf`. -/
def dual : SchemeLeaf → SchemeLeaf
  | .atom a k => .atom a.dual k
  | .var id p => .var id (!p)

/-- Scheme leaf duality is involutive. -/
@[simp] theorem dual_dual : ∀ x : SchemeLeaf, x.dual.dual = x := fun x => by cases x <;> simp [dual]
end SchemeLeaf

/-- Variable-enriched structure scheme (`Def. 6.2`). -/
abbrev BVScheme := RawTree SchemeLeaf

/-- Ground instantiation of a structure scheme under substitution `σ : Nat → BVStruct`. -/
def instScheme (σ : Nat → BVStruct) : BVScheme → BVStruct
  | .unit => .unit
  | .leaf (.atom a _) => .leaf a
  | .leaf (.var id true) => σ id
  | .leaf (.var id false) => .neg (σ id)
  | .conn c l r => .conn c (instScheme σ l) (instScheme σ r)
  | .neg s => .neg (instScheme σ s)

/-- `instScheme` preserves syntactic equivalence (`RawEquiv`). -/
theorem instScheme_equiv (σ : Nat → BVStruct) {S₁ S₂ : BVScheme}
    (h : RawEquiv SchemeLeaf.dual S₁ S₂) : BVEquiv (instScheme σ S₁) (instScheme σ S₂) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | assoc c _ _ _ => exact .assoc c _ _ _
  | commPar _ _ => exact .commPar _ _
  | commCopar _ _ => exact .commCopar _ _
  | unitL c _ => exact .unitL c _
  | unitR c _ => exact .unitR c _
  | negUnit => exact .negUnit
  | negLeaf x => cases x with
      | atom _ _ => exact .negLeaf _
      | var _ b => cases b with
          | true => exact .refl _
          | false => exact .negNeg _
  | negConn c _ _ => exact .negConn c _ _
  | negNeg _ => exact .negNeg _
  | congConn _ _ ihl ihr => exact .congConn ihl ihr
  | congNeg _ ih => exact .congNeg ih

/-- Ground NNF instantiation of a single `SchemeLeaf`. -/
def instLeafNNF (σ : Nat → BVStruct) : SchemeLeaf → Option (NNFTree BVAtom)
  | .atom a _ => some (.leaf a)
  | .var id true => NNFTree.ofRaw BVAtom.dual (σ id)
  | .var id false => NNFTree.normOfRaw BVAtom.dual false (σ id)

/-- Ground NNF instantiation of an `NNFTree SchemeLeaf`. -/
def instNNF (σ : Nat → BVStruct) : NNFTree SchemeLeaf → Option (NNFTree BVAtom)
  | .leaf x => instLeafNNF σ x
  | .bin c l r => NNFTree.combineOpt c (instNNF σ l) (instNNF σ r)

private theorem combineOpt_bind_inst (σ : Nat → BVStruct) (c : Conn)
    (o₁ o₂ : Option (NNFTree SchemeLeaf)) :
    (NNFTree.combineOpt c o₁ o₂).bind (instNNF σ) =
    NNFTree.combineOpt c (o₁.bind (instNNF σ)) (o₂.bind (instNNF σ)) := by
  cases o₁ with
  | none => cases o₂ <;> rfl
  | some a => cases o₂ with
    | none => simp only [NNFTree.combineOpt, Option.bind]; cases instNNF σ a <;> rfl
    | some b => rfl

/-- `normOfRaw` commutes with `instScheme` via `instNNF`. -/
theorem normOfRaw_instScheme (σ : Nat → BVStruct) :
    ∀ (p : Bool) (s : BVScheme),
      NNFTree.normOfRaw BVAtom.dual p (instScheme σ s) =
      (NNFTree.normOfRaw SchemeLeaf.dual p s).bind (instNNF σ)
  | _, .unit | true, .leaf (.atom _ _) | false, .leaf (.atom _ _)
  | true, .leaf (.var _ true) | true, .leaf (.var _ false) | false, .leaf (.var _ true) => rfl
  | false, .leaf (.var id false) => by
      dsimp only [instScheme, NNFTree.normOfRaw, SchemeLeaf.dual, Option.bind, instNNF, instLeafNNF]
      rfl
  | true, .conn c l r => by
      dsimp only [instScheme, NNFTree.normOfRaw]
      rw [normOfRaw_instScheme σ true l, normOfRaw_instScheme σ true r, ← combineOpt_bind_inst]
  | false, .conn c l r => by
      dsimp only [instScheme, NNFTree.normOfRaw]
      rw [normOfRaw_instScheme σ false l, normOfRaw_instScheme σ false r, ← combineOpt_bind_inst]
  | p, .neg s => normOfRaw_instScheme σ (!p) s

/-- Atom membership inside the instantiation of a single `SchemeLeaf`. -/
def instLeaves (σ : Nat → BVStruct) (lx : SchemeLeaf) (x : BVAtom) : Prop :=
  optMem x (instLeafNNF σ lx)

private theorem optMem_instNNF (σ : Nat → BVStruct) :
    ∀ (t : NNFTree SchemeLeaf) (x : BVAtom),
      optMem x (instNNF σ t) ↔ ∃ lx ∈ t.leaves, instLeaves σ lx x
  | .leaf lx, x => by
      dsimp only [instNNF, NNFTree.leaves, instLeaves]
      exact ⟨fun h => ⟨lx, List.mem_cons_self, h⟩, fun ⟨_, hm, h⟩ => by
        rw [List.mem_singleton.mp hm] at h; exact h⟩
  | .bin c l r, x => by
      dsimp only [instNNF, NNFTree.leaves]
      rw [optMem_combineOpt, optMem_instNNF σ l x, optMem_instNNF σ r x]
      exact ⟨fun | .inl ⟨lx, h, hx⟩ => ⟨lx, List.mem_append_left _ h, hx⟩
                 | .inr ⟨lx, h, hx⟩ => ⟨lx, List.mem_append_right _ h, hx⟩,
             fun ⟨lx, hm, hx⟩ => (List.mem_append.mp hm).elim
                 (fun h => .inl ⟨lx, h, hx⟩) (fun h => .inr ⟨lx, h, hx⟩)⟩

private theorem instLeaves_disjoint_of_nodup (σ : Nat → BVStruct) :
    ∀ (t : NNFTree SchemeLeaf), optNoDup (instNNF σ t) →
      ∀ lx ∈ t.leaves, ∀ ly ∈ t.leaves, lx ≠ ly →
        ∀ x, instLeaves σ lx x → instLeaves σ ly x → False
  | .leaf a, _, lx, hlx, ly, hly, hne, x, _, _ => by
      simp only [NNFTree.leaves, List.mem_singleton] at hlx hly; subst hlx; subst hly; exact hne rfl
  | .bin c l r, hnd, lx, hlx, ly, hly, hne, x, hxl, hyl => by
      have hndLR := optNoDup_combineOpt hnd
      simp only [NNFTree.leaves, List.mem_append] at hlx hly
      rcases hlx with hl₁ | hr₁ <;> rcases hly with hl₂ | hr₂
      · exact instLeaves_disjoint_of_nodup σ l hndLR.1 lx hl₁ ly hl₂ hne x hxl hyl
      · exact optMem_disjoint_of_combineOpt hnd
          ((optMem_instNNF σ l x).mpr ⟨lx, hl₁, hxl⟩)
          ((optMem_instNNF σ r x).mpr ⟨ly, hr₂, hyl⟩)
      · exact optMem_disjoint_of_combineOpt hnd
          ((optMem_instNNF σ l x).mpr ⟨ly, hl₂, hyl⟩)
          ((optMem_instNNF σ r x).mpr ⟨lx, hr₁, hxl⟩)
      · exact instLeaves_disjoint_of_nodup σ r hndLR.2 lx hr₁ ly hr₂ hne x hxl hyl

private theorem relTree_instNNF_all (σ : Nat → BVStruct) :
    ∀ (t : NNFTree SchemeLeaf), t.NoDup → optNoDup (instNNF σ t) →
      (∀ {lx ly : SchemeLeaf} {x y : BVAtom},
        lx ∈ t.leaves → ly ∈ t.leaves → lx ≠ ly →
        instLeaves σ lx x → instLeaves σ ly y →
        NNFTree.relOpt (instNNF σ t) x y = t.relTree lx ly) ∧
      (∀ {lx : SchemeLeaf} {x y : BVAtom},
        lx ∈ t.leaves → instLeaves σ lx x → instLeaves σ lx y →
        NNFTree.relOpt (instNNF σ t) x y = NNFTree.relOpt (instLeafNNF σ lx) x y)
  | .leaf a, _, _ =>
      ⟨fun hlx hly hne => by
         simp only [NNFTree.leaves, List.mem_singleton] at hlx hly; exact absurd (hlx.trans hly.symm) hne,
       fun hlx _ _ => by simp only [NNFTree.leaves, List.mem_singleton] at hlx; subst hlx; rfl⟩
  | .bin c l r, hndT, hndG => by
      have hndT' := List.nodup_append.mp hndT
      have hndGLR := optNoDup_combineOpt hndG
      have ihl := relTree_instNNF_all σ l hndT'.1 hndGLR.1
      have ihr := relTree_instNNF_all σ r hndT'.2.1 hndGLR.2
      refine ⟨fun {lx ly x y} hlx hly hne hx hy => ?_, fun {lx x y} hlx hx hy => ?_⟩
      · simp only [NNFTree.leaves, List.mem_append] at hlx hly; dsimp only [instNNF]
        have ml := fun {z u} hu hz => (optMem_instNNF σ l z).mpr ⟨u, hu, hz⟩
        have mr := fun {z u} hu hz => (optMem_instNNF σ r z).mpr ⟨u, hu, hz⟩
        rcases hlx with h1 | h1 <;> rcases hly with h2 | h2
        · rw [NNFTree.relTree_bin_ll c l r h1 h2, ← ihl.1 h1 h2 hne hx hy]
          exact relOpt_combineOpt_ll c (ml h1 hx) (ml h2 hy)
        · rw [NNFTree.relTree_bin_lr c hndT h1 h2]; exact relOpt_combineOpt_lr c hndG (ml h1 hx) (mr h2 hy)
        · rw [NNFTree.relTree_bin_rl c hndT h1 h2]; exact relOpt_combineOpt_rl c hndG (mr h1 hx) (ml h2 hy)
        · rw [NNFTree.relTree_bin_rr c hndT h1 h2, ← ihr.1 h1 h2 hne hx hy]
          exact relOpt_combineOpt_rr c hndG (mr h1 hx) (mr h2 hy)
      · simp only [NNFTree.leaves, List.mem_append] at hlx; dsimp only [instNNF]
        rcases hlx with hl | hr
        · rw [relOpt_combineOpt_ll c ((optMem_instNNF σ l x).mpr ⟨lx, hl, hx⟩)
            ((optMem_instNNF σ l y).mpr ⟨lx, hl, hy⟩)]; exact ihl.2 hl hx hy
        · rw [relOpt_combineOpt_rr c hndG ((optMem_instNNF σ r x).mpr ⟨lx, hr, hx⟩)
            ((optMem_instNNF σ r y).mpr ⟨lx, hr, hy⟩)]; exact ihr.2 hr hx hy

private def instCountLeaf (σ : Nat → BVStruct) (z : BVAtom) (lx : SchemeLeaf) : Nat :=
  optCount z (instLeafNNF σ lx)

private def listSum : List Nat → Nat
  | [] => 0 | n :: ns => n + listSum ns

private theorem perm_listSum_eq {xs ys : List Nat} (hp : List.Perm xs ys) :
    listSum xs = listSum ys := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => dsimp only [listSum]; omega
  | swap _ _ _ => dsimp only [listSum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem optCount_instNNF (σ : Nat → BVStruct) (z : BVAtom) (t : NNFTree SchemeLeaf) :
    optCount z (instNNF σ t) = listSum (t.leaves.map (instCountLeaf σ z)) := by
  induction t with
  | leaf lx => dsimp only [instNNF, NNFTree.leaves, List.map, listSum, instCountLeaf]; omega
  | bin c l r ihl ihr =>
      dsimp only [instNNF, NNFTree.leaves]
      rw [optCount_combineOpt, List.map_append]
      have hApp : ∀ as bs : List Nat, listSum (as ++ bs) = listSum as + listSum bs := by
        intro as bs; induction as with
        | nil => simp [listSum]
        | cons a _ iha => dsimp only [listSum]; rw [List.cons_append, listSum, iha]; omega
      rw [hApp, ihl, ihr]

/-- Variable-disjointness predicate on `NNFTree SchemeLeaf` (Definition 6.3). -/
def NoDupVarsTree (t : NNFTree SchemeLeaf) : Prop :=
  (t.leaves.filterMap (fun | .atom _ _ => none | .var id _ => some id)).Nodup

/-- A shallow inference rule `ρ : prem / concl` (Definition 6.3). -/
structure ShallowRule where
  prem : BVScheme
  concl : BVScheme
  prem_nnf : NNFTree SchemeLeaf
  concl_nnf : NNFTree SchemeLeaf
  prem_ofRaw : NNFTree.ofRaw SchemeLeaf.dual prem = some prem_nnf
  concl_ofRaw : NNFTree.ofRaw SchemeLeaf.dual concl = some concl_nnf
  noDup_prem : prem_nnf.NoDup
  noDup_concl : concl_nnf.NoDup
  noDupVars_prem : NoDupVarsTree prem_nnf
  noDupVars_concl : NoDupVarsTree concl_nnf
  prec : StructPrec SchemeLeaf.dual concl prem

namespace ShallowRule
/-- Canonical depth of a shallow rule (`max (depth R) (depth T)`, Definition 6.3). -/
def depth (ρ : ShallowRule) : Nat :=
  max (CanonBV.depth (CanonBV.ofNNF ρ.prem_nnf)) (CanonBV.depth (CanonBV.ofNNF ρ.concl_nnf))
end ShallowRule

private theorem rawCount_instScheme_eq (ρ : ShallowRule) (σ : Nat → BVStruct) (z : BVAtom) :
    NNFTree.rawCount BVAtom.dual z (instScheme σ ρ.prem) =
    NNFTree.rawCount BVAtom.dual z (instScheme σ ρ.concl) := by
  change optCount z (NNFTree.normOfRaw BVAtom.dual true (instScheme σ ρ.prem)) =
    optCount z (NNFTree.normOfRaw BVAtom.dual true (instScheme σ ρ.concl))
  have hP := ρ.prem_ofRaw; have hC := ρ.concl_ofRaw; dsimp only [NNFTree.ofRaw] at hP hC
  rw [normOfRaw_instScheme, normOfRaw_instScheme, hP, hC]
  dsimp only [Option.bind]
  rw [optCount_instNNF, optCount_instNNF]
  refine perm_listSum_eq (List.Perm.map _ ?_)
  refine perm_of_nodup_subset ρ.noDup_prem ρ.noDup_concl ?_ ?_
  · intro lx hlx
    rw [mem_leaves_iff_rawCount_pos ρ.prem_ofRaw] at hlx
    rw [mem_leaves_iff_rawCount_pos ρ.concl_ofRaw]
    exact (ρ.prec.2.1 lx).mpr hlx
  · intro lx hlx
    rw [mem_leaves_iff_rawCount_pos ρ.concl_ofRaw] at hlx
    rw [mem_leaves_iff_rawCount_pos ρ.prem_ofRaw]
    exact (ρ.prec.2.1 lx).mp hlx

/-- Instantiating `ρ.prem` retains `NoDupRaw` whenever `instScheme σ ρ.concl` has `NoDupRaw`. -/
theorem noDupRaw_instScheme_prem (ρ : ShallowRule) (σ : Nat → BVStruct)
    (hnd : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl)) :
    NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.prem) := by
  rw [noDupRaw_iff_rawCount] at hnd ⊢; intro z
  rw [rawCount_instScheme_eq ρ σ z]; exact hnd z

private theorem ofRaw_instScheme_eq (σ : Nat → BVStruct) {s : BVScheme} {t : NNFTree SchemeLeaf}
    (hs : NNFTree.ofRaw SchemeLeaf.dual s = some t) :
    NNFTree.ofRaw BVAtom.dual (instScheme σ s) = instNNF σ t := by
  change NNFTree.normOfRaw BVAtom.dual true (instScheme σ s) = _
  dsimp only [NNFTree.ofRaw] at hs; rw [normOfRaw_instScheme, hs]; rfl

private theorem ofRaw_instScheme_prem (ρ : ShallowRule) (σ : Nat → BVStruct) :
    NNFTree.ofRaw BVAtom.dual (instScheme σ ρ.prem) = instNNF σ ρ.prem_nnf :=
  ofRaw_instScheme_eq σ ρ.prem_ofRaw

private theorem ofRaw_instScheme_concl (ρ : ShallowRule) (σ : Nat → BVStruct) :
    NNFTree.ofRaw BVAtom.dual (instScheme σ ρ.concl) = instNNF σ ρ.concl_nnf :=
  ofRaw_instScheme_eq σ ρ.concl_ofRaw

/-- Instantiating a shallow rule preserves `WebPrec` (`instScheme σ ρ.concl ≺_w instScheme σ ρ.prem`). -/
theorem webPrec_instScheme (ρ : ShallowRule) (σ : Nat → BVStruct)
    (hndC : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl)) :
    WebPrec BVAtom.dual (instScheme σ ρ.concl) (instScheme σ ρ.prem) := by
  intro x y rT hrT
  have hndP := noDupRaw_instScheme_prem ρ σ hndC
  have hInstP := ofRaw_instScheme_prem ρ σ
  have hInstC := ofRaw_instScheme_concl ρ σ
  dsimp only [NNFTree.relRaw] at hrT ⊢
  rw [hInstP] at hrT; rw [hInstC]
  cases hp : instNNF σ ρ.prem_nnf with
  | none => rw [hp] at hrT; cases hrT
  | some gp =>
      rw [hp] at hrT
      have hrT' : gp.relTree x y = some rT := hrT
      obtain ⟨hxP, hyP, hne⟩ := NNFTree.mem_of_relTree_eq_some hrT'
      have hndGp : optNoDup (instNNF σ ρ.prem_nnf) := hInstP ▸ hndP
      have hndGc : optNoDup (instNNF σ ρ.concl_nnf) := hInstC ▸ hndC
      obtain ⟨lx, hlxP, hxLx⟩ := (optMem_instNNF σ ρ.prem_nnf x).mp (by rw [hp]; exact hxP)
      obtain ⟨ly, hlyP, hyLy⟩ := (optMem_instNNF σ ρ.prem_nnf y).mp (by rw [hp]; exact hyP)
      have hlxC : lx ∈ ρ.concl_nnf.leaves := (mem_leaves_iff_rawCount_pos ρ.concl_ofRaw lx).mpr
        ((ρ.prec.2.1 lx).mpr ((mem_leaves_iff_rawCount_pos ρ.prem_ofRaw lx).mp hlxP))
      have hlyC : ly ∈ ρ.concl_nnf.leaves := (mem_leaves_iff_rawCount_pos ρ.concl_ofRaw ly).mpr
        ((ρ.prec.2.1 ly).mpr ((mem_leaves_iff_rawCount_pos ρ.prem_ofRaw ly).mp hlyP))
      by_cases hlxy : lx = ly
      · subst hlxy
        have hPeq := (relTree_instNNF_all σ ρ.prem_nnf ρ.noDup_prem hndGp).2 hlxP hxLx hyLy
        have hCeq := (relTree_instNNF_all σ ρ.concl_nnf ρ.noDup_concl hndGc).2 hlxC hxLx hyLy
        rw [hp] at hPeq
        rw [hCeq, ← hPeq, hrT]; exact ⟨rT, rfl, RelPrec.refl rT⟩
      · have hPeq := (relTree_instNNF_all σ ρ.prem_nnf ρ.noDup_prem hndGp).1 hlxP hlyP hlxy hxLx hyLy
        have hCeq := (relTree_instNNF_all σ ρ.concl_nnf ρ.noDup_concl hndGc).1 hlxC hlyC hlxy hxLx hyLy
        rw [hp] at hPeq
        have hRelP : NNFTree.relRaw SchemeLeaf.dual ρ.prem lx ly = some rT := by
          dsimp only [NNFTree.relRaw]; rw [ρ.prem_ofRaw]; exact hPeq.symm.trans hrT'
        obtain ⟨rR, hrR, hPrec⟩ := ρ.prec.2.2 lx ly rT hRelP
        dsimp only [NNFTree.relRaw] at hrR; rw [ρ.concl_ofRaw] at hrR
        exact ⟨rR, by rw [hCeq]; exact hrR, hPrec⟩

/-- A shallow system `S` of bounded depth `bound` (Definition 6.4). -/
structure ShallowSystem where
  bound : Nat
  rules : ShallowRule → Prop
  depth_le : ∀ ρ, rules ρ → ρ.depth ≤ bound

/-- Derivations in a shallow system `S`, consisting of `BVEquiv` (`=`), general interaction
`i↓` in arbitrary context `ctx`, and root-level shallow rule instances `ρ ∈ S.rules` (`Def. 6.4`). -/
inductive ShallowDeriv (S : ShallowSystem) : BVStruct → BVStruct → Type where
  | refl (s : BVStruct) : ShallowDeriv S s s
  | eqStep {s t u : BVStruct} (h : BVEquiv s t) (rest : ShallowDeriv S t u) :
      ShallowDeriv S s u
  | iDown {s t u : BVStruct} (ctx : BVCtx) (R : BVStruct) (hs : s = ctx.fill .unit)
      (ht : t = ctx.fill (.mkPar R (.neg R))) (rest : ShallowDeriv S t u) :
      ShallowDeriv S s u
  | shallow {s t u : BVStruct} (ρ : ShallowRule) (hρ : S.rules ρ) (σ : Nat → BVStruct)
      (hs : s = instScheme σ ρ.prem) (ht : t = instScheme σ ρ.concl)
      (rest : ShallowDeriv S t u) : ShallowDeriv S s u

/-- Provability in shallow system `S` (`◦↓` axiom at the top, Definition 3.4 / 6.4). -/
def ShallowProvable (S : ShallowSystem) (U : BVStruct) : Prop :=
  Nonempty (ShallowDeriv S .unit U)

/-- Vertical composition of `ShallowDeriv` derivations. -/
def ShallowDeriv.trans {S : ShallowSystem} {A B C : BVStruct} :
    ShallowDeriv S A B → ShallowDeriv S B C → ShallowDeriv S A C
  | .refl _, d₂ => d₂
  | .eqStep h rest, d₂ => .eqStep h (rest.trans d₂)
  | .iDown ctx R hs ht rest, d₂ => .iDown ctx R hs ht (rest.trans d₂)
  | .shallow ρ hρ σ hs ht rest, d₂ => .shallow ρ hρ σ hs ht (rest.trans d₂)

/-- Equivalence of a shallow system `S` with System `BV` (Definition 3.4). -/
def ShallowSystem.EquivToBV (S : ShallowSystem) : Prop :=
  ∀ U : BVStruct, ShallowProvable S U ↔ BVProvable U

/-- Construct `NoDupRaw` backward propagation along any `ShallowDeriv`. -/
theorem noDupRaw_of_shallowDeriv (S : ShallowSystem) {A B : BVStruct}
    (d : ShallowDeriv S A B) (hndB : NNFTree.NoDupRaw BVAtom.dual B) :
    NNFTree.NoDupRaw BVAtom.dual A := by
  induction d with
  | refl _ => exact hndB
  | eqStep h _ ih => exact NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm h) (ih hndB)
  | iDown ctx R hs ht _ ih =>
      have hB := (noDupRaw_iff_rawCount BVAtom.dual _).mp (ih hndB)
      rw [noDupRaw_iff_rawCount, hs]; intro z
      have h1 := hB z; rw [ht, rawCount_fill] at h1; rw [rawCount_fill]
      have h0 : NNFTree.rawCount BVAtom.dual z .unit = 0 := rfl; omega
  | shallow ρ _ σ hs ht _ ih => rw [hs]; exact noDupRaw_instScheme_prem ρ σ (ht ▸ ih hndB)

private def sameRelCheck (u v : BVStruct) : Bool :=
  match NNFTree.ofRaw BVAtom.dual u, NNFTree.ofRaw BVAtom.dual v with
  | none, none => true
  | some tu, some tv =>
      tu.leaves.all (fun x => tv.countLeaf x == 1) &&
      tv.leaves.all (fun x => tu.countLeaf x == 1) &&
      tu.leaves.all (fun x => tu.leaves.all (fun y => tu.relTree x y == tv.relTree x y))
  | _, _ => false

private theorem sameRelCheck_iff_bvEquiv {u v : BVStruct}
    (hndU : NNFTree.NoDupRaw BVAtom.dual u) (hndV : NNFTree.NoDupRaw BVAtom.dual v) :
    sameRelCheck u v = true ↔ BVEquiv u v := by
  constructor
  · intro hChk
    dsimp only [sameRelCheck] at hChk
    cases hu : NNFTree.ofRaw BVAtom.dual u <;> cases hv : NNFTree.ofRaw BVAtom.dual v <;>
      simp only [hu, hv, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hChk
    · exact .trans ((NNFTree.ofRaw_eq_none_iff_equiv_unit BVAtom.dual_dual u).mp hu)
        (.symm ((NNFTree.ofRaw_eq_none_iff_equiv_unit BVAtom.dual_dual v).mp hv))
    · cases hChk
    · cases hChk
    · rcases hChk with ⟨⟨h1, h2⟩, h3⟩
      have hSame : SameLeaves BVAtom.dual u v := fun x => by
        rw [← mem_leaves_iff_rawCount_pos hu x, ← mem_leaves_iff_rawCount_pos hv x]
        exact ⟨fun hx => NNFTree.mem_leaves_iff_countLeaf_pos.mpr (by rw [h1 x hx]; decide),
          fun hx => NNFTree.mem_leaves_iff_countLeaf_pos.mpr (by rw [h2 x hx]; decide)⟩
      refine CanonBV.bvEquiv_of_sameRelRaw BVAtom.dual_dual hndU hndV hSame (fun x y => ?_)
      dsimp only [NNFTree.relRaw]; rw [hu, hv]; dsimp only [NNFTree.relOpt]
      rename_i tu tv
      by_cases hx : x ∈ tu.leaves
      · by_cases hy : y ∈ tu.leaves
        · exact h3 x hx y hy
        · have hyv : y ∉ tv.leaves := fun m => hy ((mem_leaves_iff_rawCount_pos hu y).mpr
            ((hSame y).mpr ((mem_leaves_iff_rawCount_pos hv y).mp m)))
          rw [NNFTree.relTree_eq_none_of_not_mem _ (.inr hy), NNFTree.relTree_eq_none_of_not_mem _ (.inr hyv)]
      · have hxv : x ∉ tv.leaves := fun m => hx ((mem_leaves_iff_rawCount_pos hu x).mpr
          ((hSame x).mpr ((mem_leaves_iff_rawCount_pos hv x).mp m)))
        rw [NNFTree.relTree_eq_none_of_not_mem _ (.inl hx), NNFTree.relTree_eq_none_of_not_mem _ (.inl hxv)]
  · intro hEq
    dsimp only [sameRelCheck]
    cases hu : NNFTree.ofRaw BVAtom.dual u <;> cases hv : NNFTree.ofRaw BVAtom.dual v
    · rfl
    · exfalso; rename_i tv; obtain ⟨x, hx⟩ := tv.exists_mem_leaves
      have h1 := (mem_leaves_iff_rawCount_pos hv x).mp hx
      rwa [← NNFTree.rawCount_equiv BVAtom.dual_dual hEq x, ← optMem_iff_rawCount BVAtom.dual u x, hu] at h1
    · exfalso; rename_i tu; obtain ⟨x, hx⟩ := tu.exists_mem_leaves
      have h1 := (mem_leaves_iff_rawCount_pos hu x).mp hx
      rwa [NNFTree.rawCount_equiv BVAtom.dual_dual hEq x, ← optMem_iff_rawCount BVAtom.dual v x, hv] at h1
    · rename_i tu tv
      have hCnt : ∀ (s₁ s₂ : BVStruct) (t₁ t₂ : NNFTree BVAtom), BVEquiv s₁ s₂ →
          NNFTree.NoDupRaw BVAtom.dual s₁ → NNFTree.ofRaw BVAtom.dual s₁ = some t₁ →
          NNFTree.ofRaw BVAtom.dual s₂ = some t₂ → t₁.leaves.all (fun x => t₂.countLeaf x == 1) = true :=
        fun s₁ s₂ t₁ t₂ he nd1 o1 o2 => by
          rw [List.all_eq_true]; intro x hx; simp only [beq_iff_eq]
          have hGe := NNFTree.mem_leaves_iff_countLeaf_pos.mp hx
          have hLe := (noDupRaw_iff_rawCount BVAtom.dual s₁).mp nd1 x
          have hEqC := NNFTree.rawCount_equiv BVAtom.dual_dual he x
          change optCount x (NNFTree.ofRaw BVAtom.dual s₁) = optCount x (NNFTree.ofRaw BVAtom.dual s₂) at hEqC
          change 1 ≤ t₁.countLeaf x at hGe; change optCount x (NNFTree.ofRaw BVAtom.dual s₁) ≤ 1 at hLe
          rw [o1, o2] at hEqC; rw [o1] at hLe
          change t₁.countLeaf x = t₂.countLeaf x at hEqC; change t₁.countLeaf x ≤ 1 at hLe; omega
      simp only [Bool.and_eq_true]; refine ⟨⟨hCnt u v tu tv hEq hndU hu hv, hCnt v u tv tu (.symm hEq) hndV hv hu⟩, ?_⟩
      rw [List.all_eq_true]; intro x _; rw [List.all_eq_true]; intro y _; simp only [beq_iff_eq]
      have hR := NNFTree.relRaw_equiv BVAtom.dual_dual hEq hndU x y
      dsimp only [NNFTree.relRaw] at hR; rw [hu, hv] at hR; exact hR

private theorem shallowDeriv_equiv_or_last_step (S : ShallowSystem) :
    ∀ {A B : BVStruct}, ShallowDeriv S A B → NNFTree.NoDupRaw BVAtom.dual B →
      BVEquiv A B ∨ ((∃ (ctx : BVCtx) (R : BVStruct), NNFTree.ofRaw BVAtom.dual R ≠ none ∧
        BVEquiv (ctx.fill (.mkPar R (.neg R))) B) ∨ (∃ (ρ : ShallowRule) (σ : Nat → BVStruct),
        S.rules ρ ∧ Nonempty (ShallowDeriv S A (instScheme σ ρ.prem)) ∧
        BVEquiv (instScheme σ ρ.concl) B ∧ ¬ BVEquiv (instScheme σ ρ.prem) (instScheme σ ρ.concl)))
  | _, _, .refl _, _ => .inl (.refl _)
  | _, _, .eqStep h rest, hndB => match shallowDeriv_equiv_or_last_step S rest hndB with
      | .inl htb => .inl (.trans h htb)
      | .inr (.inl hL) => .inr (.inl hL)
      | .inr (.inr ⟨ρ, σ, hρ, ⟨dPre⟩, hConcl, hNt⟩) => .inr (.inr ⟨ρ, σ, hρ, ⟨.eqStep h dPre⟩, hConcl, hNt⟩)
  | s, B, .iDown ctx R hs ht rest, hndB => match shallowDeriv_equiv_or_last_step S rest hndB with
      | .inr (.inl hL) => .inr (.inl hL)
      | .inr (.inr ⟨ρ, σ, hρ, ⟨dPre⟩, hConcl, hNt⟩) => .inr (.inr ⟨ρ, σ, hρ, ⟨.iDown ctx R hs ht dPre⟩, hConcl, hNt⟩)
      | .inl htb => by
          cases hR : NNFTree.ofRaw BVAtom.dual R with
          | none =>
              have hUnit : BVEquiv R .unit := (NNFTree.ofRaw_eq_none_iff_equiv_unit BVAtom.dual_dual R).mp hR
              have hParUnit : BVEquiv (.mkPar R (.neg R)) .unit :=
                .trans (.congConn hUnit (.trans (.congNeg hUnit) .negUnit)) (.unitL .par .unit)
              exact .inl (.trans (by rw [hs, ht]; exact RawEquiv.inCtx ctx (.symm hParUnit)) htb)
          | some _ => exact .inr (.inl ⟨ctx, R, by simp [hR], ht ▸ htb⟩)
  | s, B, .shallow ρ hρ σ hs ht rest, hndB => match shallowDeriv_equiv_or_last_step S rest hndB with
      | .inr (.inl hL) => .inr (.inl hL)
      | .inr (.inr ⟨ρ', σ', hρ', ⟨dPre⟩, hConcl, hNt⟩) =>
          .inr (.inr ⟨ρ', σ', hρ', ⟨.shallow ρ hρ σ hs ht dPre⟩, hConcl, hNt⟩)
      | .inl htb => by
          have hndC : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl) := ht ▸ noDupRaw_of_shallowDeriv S rest hndB
          have hndP := noDupRaw_instScheme_prem ρ σ hndC
          cases hChk : sameRelCheck (instScheme σ ρ.prem) (instScheme σ ρ.concl) with
          | true => exact .inl (.trans (by rw [hs, ht]; exact (sameRelCheck_iff_bvEquiv hndP hndC).mp hChk) htb)
          | false =>
              have hNt : ¬ BVEquiv (instScheme σ ρ.prem) (instScheme σ ρ.concl) := fun hEq => by
                rw [(sameRelCheck_iff_bvEquiv hndP hndC).mpr hEq] at hChk; cases hChk
              exact .inr (.inr ⟨ρ, σ, hρ, ⟨hs ▸ .refl _⟩, ht ▸ htb, hNt⟩)

/-- Extract the bottom-most non-trivial inference step from any non-unit `ShallowDeriv`. -/
theorem last_nontrivial_step (S : ShallowSystem) {A B : BVStruct}
    (d : ShallowDeriv S A B) (hndB : NNFTree.NoDupRaw BVAtom.dual B) (hne : ¬ BVEquiv A B) :
    (∃ (ctx : BVCtx) (R : BVStruct), NNFTree.ofRaw BVAtom.dual R ≠ none ∧
      BVEquiv (ctx.fill (.mkPar R (.neg R))) B) ∨
    (∃ (ρ : ShallowRule) (σ : Nat → BVStruct), S.rules ρ ∧
      Nonempty (ShallowDeriv S A (instScheme σ ρ.prem)) ∧
      BVEquiv (instScheme σ ρ.concl) B ∧
      ¬ BVEquiv (instScheme σ ρ.prem) (instScheme σ ρ.concl)) :=
  (shallowDeriv_equiv_or_last_step S d hndB).resolve_left hne

/-! ## Section 4: Normal Contexts (`NNFCtx`) and Lemma 6.6 -/

/-- Normal (unit-free, negation-free) single-hole context over `NNFTree α`. -/
inductive NNFCtx (α : Type) where
  | hole
  | connL (c : Conn) (ctx : NNFCtx α) (r : NNFTree α)
  | connR (c : Conn) (l : NNFTree α) (ctx : NNFCtx α)
  deriving DecidableEq, Repr, Inhabited

namespace NNFCtx
/-- Convert an `NNFCtx α` into a `RawCtx α`. -/
def toRaw {α : Type} : NNFCtx α → RawCtx α
  | .hole => .hole
  | .connL c ctx r => .connL c ctx.toRaw r.toRaw
  | .connR c l ctx => .connR c l.toRaw ctx.toRaw

/-- Plug an `NNFTree α` directly into an `NNFCtx α` yielding an `NNFTree α`. -/
def fillTree {α : Type} : NNFCtx α → NNFTree α → NNFTree α
  | .hole, s => s
  | .connL c ctx r, s => .bin c (ctx.fillTree s) r
  | .connR c l ctx, s => .bin c l (ctx.fillTree s)

/-- `(ctx.fillTree s).toRaw = ctx.toRaw.fill s.toRaw`. -/
theorem toRaw_fillTree {α : Type} (ctx : NNFCtx α) (s : NNFTree α) :
    (ctx.fillTree s).toRaw = ctx.toRaw.fill s.toRaw := by
  induction ctx with
  | hole => rfl
  | connL _ _ _ ih | connR _ _ _ ih => simp [fillTree, toRaw, NNFTree.toRaw, RawCtx.fill, ih]

/-- Outermost connective of an `NNFCtx α`, if any. -/
def topConn {α : Type} : NNFCtx α → Option Conn
  | .hole => none
  | .connL c _ _ | .connR c _ _ => some c

/-- Alternation depth of a normal context (`Def. 2.3`). -/
def depth {α : Type} : NNFCtx α → Nat
  | .hole => 0
  | .connL c ctx _ | .connR c _ ctx => if ctx.topConn = some c then ctx.depth else ctx.depth + 1

/-- Peel all outermost constructors matching connective `c`. -/
def peelSameRoot {α : Type} (c : Conn) : NNFCtx α → NNFCtx α
  | .hole => .hole
  | .connL c' ctx r => if c' = c then peelSameRoot c ctx else .connL c' ctx r
  | .connR c' l ctx => if c' = c then peelSameRoot c ctx else .connR c' l ctx

private theorem peelSameRoot_step_aux {α : Type} (c : Conn) (ctx' : NNFCtx α)
    (htop : ctx'.topConn ≠ some c) :
    (ctx'.peelSameRoot c = .hole → (if ctx'.topConn = some c then ctx'.depth else ctx'.depth + 1) = 1) ∧
    (ctx'.peelSameRoot c ≠ .hole →
      (ctx'.peelSameRoot c).topConn ≠ some c ∧
      (if ctx'.topConn = some c then ctx'.depth else ctx'.depth + 1) =
        (ctx'.peelSameRoot c).depth + 1) := by
  simp only [htop, ↓reduceIte]
  cases ctx' with
  | hole => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | connL c'' _ _ =>
      dsimp only [topConn] at htop
      have hc : c'' ≠ c := fun e => htop (congrArg some e)
      simp only [peelSameRoot, hc, ↓reduceIte]; exact And.intro (fun h => nomatch h) (fun _ => ⟨htop, trivial⟩)
  | connR c'' _ _ =>
      dsimp only [topConn] at htop
      have hc : c'' ≠ c := fun e => htop (congrArg some e)
      simp only [peelSameRoot, hc, ↓reduceIte]; exact And.intro (fun h => nomatch h) (fun _ => ⟨htop, trivial⟩)

/-- Properties of `peelSameRoot`: `depth` drops by exactly `1` whenever inner is non-hole. -/
theorem peelSameRoot_spec {α : Type} (c : Conn) :
    ∀ ctx : NNFCtx α, ctx.topConn = some c →
      (ctx.peelSameRoot c = .hole → ctx.depth = 1) ∧
      (ctx.peelSameRoot c ≠ .hole →
        (ctx.peelSameRoot c).topConn ≠ some c ∧
        ctx.depth = (ctx.peelSameRoot c).depth + 1)
  | .hole, h => by simp [topConn] at h
  | .connL c' ctx' _, h | .connR c' _ ctx', h => by
      dsimp only [topConn] at h; cases h
      simp only [peelSameRoot, depth, ↓reduceIte]
      by_cases htop : ctx'.topConn = some c
      · have ih := peelSameRoot_spec c ctx' htop; simp only [htop, ↓reduceIte]; exact ih
      · exact peelSameRoot_step_aux c ctx' htop
end NNFCtx

private theorem flattenKids_nonempty {α : Type} (c : Conn) :
    ∀ t : NNFTree α, 1 ≤ (CanonBV.flattenKids c t).length
  | .leaf _ => by simp only [CanonBV.flattenKids]; exact Nat.le_refl 1
  | .bin c' l r => by
      simp only [CanonBV.flattenKids]
      split
      · rw [List.length_append]; have := flattenKids_nonempty c l; omega
      · simp

private theorem listLeaves_flattenKids {α : Type} (c : Conn) :
    ∀ t : NNFTree α, CanonBV.listLeaves (CanonBV.flattenKids c t) = t.leaves
  | .leaf x => by simp [CanonBV.flattenKids, CanonBV.listLeaves, CanonBV.leaves, NNFTree.leaves]
  | .bin c' l r => by
      simp only [CanonBV.flattenKids]
      split
      · rw [CanonBV.listLeaves_append, listLeaves_flattenKids c l, listLeaves_flattenKids c r]; rfl
      · simp only [CanonBV.listLeaves, List.append_nil]; exact CanonBV.leaves_ofNNF _

private theorem valid_flattenKids {α : Type} (c : Conn) :
    ∀ (t : NNFTree α) (ch : CanonBV.CanonBV α), ch ∈ CanonBV.flattenKids c t → CanonBV.Valid ch
  | .leaf _, ch, h => by simp [CanonBV.flattenKids] at h; subst h; trivial
  | .bin c' l r, ch, h => by
      simp only [CanonBV.flattenKids] at h
      split at h
      · simp only [List.mem_append] at h; exact h.elim (valid_flattenKids c l ch) (valid_flattenKids c r ch)
      · simp only [List.mem_singleton] at h; subst h; exact CanonBV.ofNNF_valid _

private theorem flattenKids_ctx_inner {α : Type} (c : Conn) (p : NNFTree α) (ctx' : NNFCtx α)
    (hne : ctx'.peelSameRoot c ≠ .hole) (htop : ctx'.topConn ≠ some c) :
    ctx'.peelSameRoot c = ctx' ∧
    CanonBV.ofNNF ((ctx'.peelSameRoot c).fillTree p) ∈ CanonBV.flattenKids c (ctx'.fillTree p) := by
  cases ctx' with
  | hole => exact absurd rfl hne
  | connL c'' _ _ | connR c'' _ _ =>
      dsimp only [NNFCtx.topConn] at htop
      have hc : c'' ≠ c := fun e => htop (congrArg some e)
      simp [NNFCtx.peelSameRoot, NNFCtx.fillTree, CanonBV.flattenKids, hc]

private theorem flattenKids_sib_witness {α : Type} (c : Conn) (p : NNFTree α) (ctx' : NNFCtx α) (sib : NNFTree α)
    (hne : ctx'.peelSameRoot c ≠ .hole)
    (hDisj : ∀ a ∈ (ctx'.fillTree p).leaves, ∀ b ∈ sib.leaves, a ≠ b)
    (hRec : ctx'.topConn = some c →
      CanonBV.ofNNF ((ctx'.peelSameRoot c).fillTree p) ∈ CanonBV.flattenKids c (ctx'.fillTree p)) :
    CanonBV.ofNNF ((ctx'.peelSameRoot c).fillTree p) ∈ CanonBV.flattenKids c (ctx'.fillTree p) ∧
    ∃ chS ∈ CanonBV.flattenKids c sib, chS ≠ CanonBV.ofNNF ((ctx'.peelSameRoot c).fillTree p) ∧
      ∃ w ∈ CanonBV.leaves chS, w ∉ CanonBV.leaves (CanonBV.ofNNF ((ctx'.peelSameRoot c).fillTree p)) := by
  cases hS : CanonBV.flattenKids c sib with
  | nil => have := flattenKids_nonempty c sib; rw [hS] at this; simp at this
  | cons chS restS =>
      have hMemS : chS ∈ CanonBV.flattenKids c sib := by rw [hS]; exact List.mem_cons_self
      obtain ⟨w, hw⟩ := CanonBV.exists_mem_leaves chS (valid_flattenKids c sib chS hMemS)
      have hwS : w ∈ sib.leaves := by rw [← listLeaves_flattenKids c sib]; exact CanonBV.mem_listLeaves_of_mem hMemS hw
      have hwNotIn : w ∉ (ctx'.fillTree p).leaves := fun m => hDisj w m w hwS rfl
      by_cases htop : ctx'.topConn = some c
      · have ihMem := hRec htop
        have hSub : ∀ z, z ∈ CanonBV.leaves (CanonBV.ofNNF ((ctx'.peelSameRoot c).fillTree p)) →
            z ∈ (ctx'.fillTree p).leaves := fun z hz => by
          rw [← listLeaves_flattenKids c (ctx'.fillTree p)]; exact CanonBV.mem_listLeaves_of_mem ihMem hz
        exact ⟨ihMem, chS, List.mem_cons_self, fun e => hwNotIn (hSub w (e ▸ hw)), w, hw,
          fun m => hwNotIn (hSub w m)⟩
      · obtain ⟨hInEq, hChMem⟩ := flattenKids_ctx_inner c p ctx' hne htop
        have hwNot : w ∉ CanonBV.leaves (CanonBV.ofNNF ((ctx'.peelSameRoot c).fillTree p)) := by
          rw [CanonBV.leaves_ofNNF, hInEq]; exact hwNotIn
        exact ⟨hChMem, chS, List.mem_cons_self, fun e => hwNot (e ▸ hw), w, hw, hwNot⟩

private theorem flattenKids_ctx_mem {α : Type} (c : Conn) (p : NNFTree α) :
    ∀ ctx : NNFCtx α, ctx.topConn = some c → ctx.peelSameRoot c ≠ .hole →
      (ctx.fillTree p).NoDup →
      CanonBV.ofNNF ((ctx.peelSameRoot c).fillTree p) ∈ CanonBV.flattenKids c (ctx.fillTree p) ∧
      ∃ other ∈ CanonBV.flattenKids c (ctx.fillTree p),
        other ≠ CanonBV.ofNNF ((ctx.peelSameRoot c).fillTree p) ∧
        ∃ w ∈ CanonBV.leaves other, w ∉ CanonBV.leaves (CanonBV.ofNNF ((ctx.peelSameRoot c).fillTree p))
  | .hole, h, _, _ => by simp [NNFCtx.topConn] at h
  | .connL c' ctx' r, h, hne, hnd => by
      dsimp only [NNFCtx.topConn] at h; cases h
      simp only [NNFCtx.peelSameRoot, eq_self_iff_true, ↓reduceIte] at hne ⊢
      simp only [NNFCtx.fillTree, CanonBV.flattenKids, eq_self_iff_true, ↓reduceIte]
      have hndLR := List.nodup_append.mp (by simpa [NNFCtx.fillTree, NNFTree.NoDup, NNFTree.leaves] using hnd)
      obtain ⟨hIn, chR, hMemR, hneR, w, hw, hwN⟩ := flattenKids_sib_witness c p ctx' r hne hndLR.2.2
        (fun ht => (flattenKids_ctx_mem c p ctx' ht hne hndLR.1).1)
      exact ⟨List.mem_append_left _ hIn, chR, List.mem_append_right _ hMemR, hneR, w, hw, hwN⟩
  | .connR c' l ctx', h, hne, hnd => by
      dsimp only [NNFCtx.topConn] at h; cases h
      simp only [NNFCtx.peelSameRoot, eq_self_iff_true, ↓reduceIte] at hne ⊢
      simp only [NNFCtx.fillTree, CanonBV.flattenKids, eq_self_iff_true, ↓reduceIte]
      have hndLR := List.nodup_append.mp (by simpa [NNFCtx.fillTree, NNFTree.NoDup, NNFTree.leaves] using hnd)
      obtain ⟨hIn, chL, hMemL, hneL, w, hw, hwN⟩ := flattenKids_sib_witness c p ctx' l hne
        (fun a ha b hb e => hndLR.2.2 b hb a ha e.symm) (fun ht => (flattenKids_ctx_mem c p ctx' ht hne hndLR.2.1).1)
      exact ⟨List.mem_append_right _ hIn, chL, List.mem_append_left _ hMemL, hneL, w, hw, hwN⟩

private theorem leaves_fillTree_sub {α : Type} (p : NNFTree α) :
    ∀ ctx : NNFCtx α, ∀ x ∈ p.leaves, x ∈ (ctx.fillTree p).leaves
  | .hole, _, hx => hx
  | .connL _ ctx' _, _, hx => List.mem_append_left _ (leaves_fillTree_sub p ctx' _ hx)
  | .connR _ _ ctx', _, hx => List.mem_append_right _ (leaves_fillTree_sub p ctx' _ hx)

private theorem instCanon_deep_substructure (σ : Nat → BVStruct) :
    ∀ (s : CanonBV.CanonBV SchemeLeaf),
      CanonBV.Valid s → (CanonBV.leaves s).Nodup →
      ∀ (ctx : NNFCtx BVAtom) (p : NNFTree BVAtom),
        (ctx.fillTree p).NoDup →
        (∀ x ∈ (ctx.fillTree p).leaves, ∃ lx ∈ CanonBV.leaves s, instLeaves σ lx x) →
        (∀ {lx ly : SchemeLeaf} {x y : BVAtom},
          lx ∈ CanonBV.leaves s → ly ∈ CanonBV.leaves s → lx ≠ ly →
          x ∈ (ctx.fillTree p).leaves → y ∈ (ctx.fillTree p).leaves →
          instLeaves σ lx x → instLeaves σ ly y →
          CanonBV.relCanon (CanonBV.ofNNF (ctx.fillTree p)) x y = CanonBV.relCanon s lx ly) →
        CanonBV.depth s < ctx.depth →
        ∃ lx ∈ CanonBV.leaves s, ∀ x ∈ p.leaves, instLeaves σ lx x
  | .leaf lx, _, _, ctx, p, _, hCover, _, _ => by
      refine ⟨lx, List.mem_cons_self, fun x hx => ?_⟩
      obtain ⟨ly, hly, hxy⟩ := hCover x (leaves_fillTree_sub p ctx x hx)
      simp only [CanonBV.leaves, List.mem_singleton] at hly; rwa [← hly]
  | .node c cs, hv, hndS, ctx, p, hndG, hCover, hRel, hDepth => by
      have hDepthPos : 1 ≤ CanonBV.depth (.node c cs) := by simp [CanonBV.depth]
      have hCtxGe2 : 2 ≤ ctx.depth := by omega
      cases hTop : ctx.topConn with
      | none =>
          have : ctx = .hole := by cases ctx <;> simp_all [NNFCtx.topConn]
          subst this; simp [NNFCtx.depth] at hCtxGe2
      | some c_out =>
          have hSpec := NNFCtx.peelSameRoot_spec c_out ctx hTop
          have hInnerNe : ctx.peelSameRoot c_out ≠ .hole := fun he => by
            have := hSpec.1 he; omega
          have hDepthEq := hSpec.2 hInnerNe
          have hBin : ∃ l r, ctx.fillTree p = .bin c_out l r := by
            cases ctx with
            | hole => simp [NNFCtx.topConn] at hTop
            | connL c' _ _ => simp [NNFCtx.topConn] at hTop; subst hTop; exact ⟨_, _, rfl⟩
            | connR c' _ _ => simp [NNFCtx.topConn] at hTop; subst hTop; exact ⟨_, _, rfl⟩
          obtain ⟨gL, gR, hgEq⟩ := hBin
          let inner := ctx.peelSameRoot c_out
          let ch_t := CanonBV.ofNNF (inner.fillTree p)
          let cs_t := CanonBV.flattenKids c_out (ctx.fillTree p)
          have hKidsMem := flattenKids_ctx_mem c_out p ctx hTop hInnerNe hndG
          have hGCanon : CanonBV.ofNNF (ctx.fillTree p) = .node c_out cs_t := by
            dsimp only [cs_t]; rw [hgEq]; simp only [CanonBV.ofNNF, CanonBV.flattenKids, eq_self_iff_true, ↓reduceIte]
          have hChMem : ch_t ∈ cs_t := hKidsMem.1
          obtain ⟨other, hoMem, hone, w, hwOther, hwNotCh⟩ := hKidsMem.2
          have hndGCanon : (CanonBV.leaves (.node c_out cs_t)).Nodup := by
            rw [← hGCanon, CanonBV.leaves_ofNNF]; exact hndG
          have hvGCanon : CanonBV.Valid (.node c_out cs_t) := by
            rw [← hGCanon]; exact CanonBV.ofNNF_valid _
          have hwMemG : w ∈ (ctx.fillTree p).leaves := by
            rw [← CanonBV.leaves_ofNNF (ctx.fillTree p), hGCanon]
            exact CanonBV.mem_listLeaves_of_mem hoMem hwOther
          obtain ⟨x₀, hx₀⟩ := (inner.fillTree p).exists_mem_leaves
          have hx₀Ch : x₀ ∈ CanonBV.leaves ch_t := by rw [CanonBV.leaves_ofNNF]; exact hx₀
          have hx₀G : x₀ ∈ (ctx.fillTree p).leaves := by
            rw [← CanonBV.leaves_ofNNF (ctx.fillTree p), hGCanon]
            exact CanonBV.mem_listLeaves_of_mem hChMem hx₀Ch
          obtain ⟨lx₀, hlx₀S, hx₀Lx⟩ := hCover x₀ hx₀G
          obtain ⟨ch_s, hChsMem, hlx₀Chs⟩ := CanonBV.exists_mem_of_mem_listLeaves hlx₀S
          obtain ⟨ich, hich, hChEq⟩ := List.getElem_of_mem hChMem
          obtain ⟨io, hio, hOtherEq⟩ := List.getElem_of_mem hoMem
          obtain ⟨i, hi, hChsEq⟩ := List.getElem_of_mem hChsMem
          have hio_ne : io ≠ ich := fun e => by
            have hSub : cs_t[io] = cs_t[ich] := by simp [e]
            rw [hOtherEq, hChEq] at hSub; exact hone hSub
          have hPropsG := CanonBV.relCanon_node_props hndGCanon
          have hPropsS := CanonBV.relCanon_node_props hndS
          have hAllInChs : ∀ y ∈ CanonBV.leaves ch_t, ∃ ly ∈ CanonBV.leaves ch_s, instLeaves σ ly y := by
            intro y hyCh
            have hyG : y ∈ (ctx.fillTree p).leaves := by
              rw [← CanonBV.leaves_ofNNF (ctx.fillTree p), hGCanon]
              exact CanonBV.mem_listLeaves_of_mem hChMem hyCh
            obtain ⟨ly, hlyS, hyLy⟩ := hCover y hyG
            obtain ⟨ch_s', hChs'Mem, hlyChs'⟩ := CanonBV.exists_mem_of_mem_listLeaves hlyS
            obtain ⟨j, hj, hChs'Eq⟩ := List.getElem_of_mem hChs'Mem
            by_cases hij : i = j
            · have hSameCh : ch_s' = ch_s := by rw [← hChs'Eq, ← hChsEq]; simp [hij]
              exact ⟨ly, hSameCh ▸ hlyChs', hyLy⟩
            · exfalso
              have hRelW : ∀ {z}, z ∈ CanonBV.leaves ch_t →
                  CanonBV.relCanon (CanonBV.ofNNF (ctx.fillTree p)) w z = some (.ofConn c_out (decide (io < ich))) := by
                intro z hz; rw [hGCanon]
                exact hPropsG.2 io ich hio hich hio_ne w (hOtherEq.symm ▸ hwOther) z (hChEq.symm ▸ hz)
              obtain ⟨lw, hlwS, hwLw⟩ := hCover w hwMemG
              obtain ⟨ch_sw, hChswMem, hlwChsw⟩ := CanonBV.exists_mem_of_mem_listLeaves hlwS
              obtain ⟨kw, hkw, hChswEq⟩ := List.getElem_of_mem hChswMem
              have hMatchC : ∀ {k ch_sk lk} {hk : k < cs.length} {z}, z ∈ CanonBV.leaves ch_t →
                  ch_sk = cs[k] → lk ∈ CanonBV.leaves ch_sk → lk ∈ CanonBV.leaves (.node c cs) →
                  z ∈ (ctx.fillTree p).leaves → instLeaves σ lk z → kw ≠ k → c = c_out := by
                intro k ch_sk lk hk z hz hCEq hlkCh hlkS hzG hzLz hneK
                have hneWL : lw ≠ lk := fun e =>
                  CanonBV.child_disjoint_of_nodup hndS hkw hk hneK (hChswEq.symm ▸ hlwChsw) (e ▸ hCEq ▸ hlkCh)
                have h1 := hRel hlwS hlkS hneWL hwMemG hzG hwLw hzLz
                rw [hRelW hz, hPropsS.2 kw k hkw hk hneK lw (hChswEq.symm ▸ hlwChsw) lk (hCEq ▸ hlkCh)] at h1
                cases c <;> cases c_out <;> first
                  | rfl
                  | exact absurd h1 (by cases decide (io < ich) <;> cases decide (kw < k) <;> simp [RelKind.ofConn])
              have hcEq : c = c_out := if hkwi : kw = i then
                hMatchC hyCh hChs'Eq.symm hlyChs' hlyS hyG hyLy (fun e => hij (hkwi.symm.trans e)) else
                hMatchC hx₀Ch hChsEq.symm hlx₀Chs hlx₀S hx₀G hx₀Lx hkwi
              subst hcEq
              have hneXY : lx₀ ≠ ly := fun e =>
                CanonBV.child_disjoint_of_nodup hndS hi hj hij (hChsEq.symm ▸ hlx₀Chs) (e ▸ hChs'Eq.symm ▸ hlyChs')
              have hRelXY : CanonBV.relCanon (.node c cs_t) x₀ y = some (.ofConn c (decide (i < j))) := by
                rw [← hGCanon, hRel hlx₀S hlyS hneXY hx₀G hyG hx₀Lx hyLy]
                exact hPropsS.2 i j hi hj hij lx₀ (hChsEq.symm ▸ hlx₀Chs) ly (hChs'Eq.symm ▸ hlyChs')
              have hx₀Top : x₀ ∈ CanonBV.leaves (.node c cs_t) := by rw [← hGCanon, CanonBV.leaves_ofNNF]; exact hx₀G
              have hyTop : y ∈ CanonBV.leaves (.node c cs_t) := by rw [← hGCanon, CanonBV.leaves_ofNNF]; exact hyG
              rcases (CanonBV.sameChild_node_iff hvGCanon hndGCanon hx₀Top hyTop).mpr
                  ⟨ch_t, hChMem, hx₀Ch, hyCh⟩ with rfl | hnr | ⟨z, hzTop, hxz, hzy⟩
              · rw [← hGCanon, CanonBV.relCanon_ofNNF _ hndG, NNFTree.relTree_irrefl] at hRelXY; cases hRelXY
              · rw [hRelXY, CanonBV.isNonRootRel_ofConn] at hnr; exact hnr rfl
              · have hzG : z ∈ (ctx.fillTree p).leaves := by rw [← CanonBV.leaves_ofNNF _, hGCanon]; exact hzTop
                obtain ⟨lz, hlzS, hzLz⟩ := hCover z hzG
                obtain ⟨ch_sz, hChszMem, hlzChsz⟩ := CanonBV.exists_mem_of_mem_listLeaves hlzS
                obtain ⟨kz, hkz, hChszEq⟩ := List.getElem_of_mem hChszMem
                by_cases hkzi : kz = i
                · have hkzj : kz ≠ j := fun e => hij (hkzi.symm.trans e)
                  have hneZY : lz ≠ ly := fun e => CanonBV.child_disjoint_of_nodup hndS hkz hj hkzj
                    (hChszEq.symm ▸ hlzChsz) (e ▸ hChs'Eq.symm ▸ hlyChs')
                  have h1 := hRel hlzS hlyS hneZY hzG hyG hzLz hyLy
                  rw [hGCanon, hPropsS.2 kz j hkz hj hkzj lz (hChszEq.symm ▸ hlzChsz) ly (hChs'Eq.symm ▸ hlyChs')] at h1
                  rw [h1, CanonBV.isNonRootRel_ofConn] at hzy; exact hzy rfl
                · have hneXZ : lx₀ ≠ lz := fun e =>
                    CanonBV.child_disjoint_of_nodup hndS hi hkz (fun e' => hkzi e'.symm)
                      (hChsEq.symm ▸ hlx₀Chs) (e ▸ hChszEq.symm ▸ hlzChsz)
                  have h1 := hRel hlx₀S hlzS hneXZ hx₀G hzG hx₀Lx hzLz
                  rw [hGCanon, hPropsS.2 i kz hi hkz (fun e' => hkzi e'.symm)
                    lx₀ (hChsEq.symm ▸ hlx₀Chs) lz (hChszEq.symm ▸ hlzChsz)] at h1
                  rw [h1, CanonBV.isNonRootRel_ofConn] at hxz; exact hxz rfl
          have hvChs : CanonBV.Valid ch_s := ((CanonBV.validList_iff c cs).mp hv.2 ch_s hChsMem).2
          have hndChs : (CanonBV.leaves ch_s).Nodup := CanonBV.nodup_child_of_listLeaves hndS hChsMem
          have hndInner : (inner.fillTree p).NoDup := by
            change (inner.fillTree p).leaves.Nodup
            rw [← CanonBV.leaves_ofNNF]; exact CanonBV.nodup_child_of_listLeaves hndGCanon hChMem
          have hSubDepth := CanonBV.child_depth_lt (c := c) hChsMem
          obtain ⟨lx, hlxChs, hAns⟩ := instCanon_deep_substructure σ ch_s hvChs hndChs inner p hndInner
            (fun x hx => hAllInChs x (by rw [CanonBV.leaves_ofNNF]; exact hx))
            (fun {lx ly x y} hlx hly hne hxI hyI hx hy => by
              have hlxS := CanonBV.mem_listLeaves_of_mem hChsMem hlx
              have hlyS := CanonBV.mem_listLeaves_of_mem hChsMem hly
              have hInG : ∀ z, z ∈ (inner.fillTree p).leaves → z ∈ (ctx.fillTree p).leaves := fun z hz => by
                rw [← CanonBV.leaves_ofNNF (ctx.fillTree p), hGCanon]
                exact CanonBV.mem_listLeaves_of_mem hChMem (by rw [CanonBV.leaves_ofNNF]; exact hz)
              have h1 := hRel hlxS hlyS hne (hInG x hxI) (hInG y hyI) hx hy
              rw [hPropsS.1 ch_s hChsMem lx hlx ly hly, hGCanon, hPropsG.1 ch_t hChMem x
                (by rw [CanonBV.leaves_ofNNF]; exact hxI) y (by rw [CanonBV.leaves_ofNNF]; exact hyI)] at h1
              exact h1) (by change CanonBV.depth ch_s < (ctx.peelSameRoot c_out).depth; omega)
          exact ⟨lx, CanonBV.mem_listLeaves_of_mem hChsMem hlxChs, hAns⟩
termination_by s _ _ _ _ _ _ _ _ => CanonBV.astSize s
decreasing_by exact CanonBV.mem_astSize_lt hChsMem

/-- **Lemma 6.6 (`Tiu06` p. 13):** If a substructure `p` occurs at canonical depth `> ρ.depth`
inside an instance `instScheme σ ρ.concl` of a shallow rule `ρ`, then all structural relations
between atoms of `p` are preserved in `instScheme σ ρ.prem`. -/
theorem lemma_6_6_shallow_preserves (ρ : ShallowRule) (σ : Nat → BVStruct)
    (hndC : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl))
    (ctx : NNFCtx BVAtom) (p : NNFTree BVAtom)
    (hDepth : ρ.depth < ctx.depth)
    (hEq : BVEquiv (ctx.toRaw.fill p.toRaw) (instScheme σ ρ.concl)) :
    ∀ x y : BVAtom, x ∈ p.leaves → y ∈ p.leaves →
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.concl) x y =
      NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) x y := by
  have hGTree : NNFTree.ofRaw BVAtom.dual (ctx.toRaw.fill p.toRaw) = some (ctx.fillTree p) := by
    rw [← NNFCtx.toRaw_fillTree]; exact NNFTree.ofRaw_toRaw BVAtom.dual (ctx.fillTree p)
  have hndG : (ctx.fillTree p).NoDup := by
    have h1 := NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm hEq) hndC
    dsimp only [NNFTree.NoDupRaw] at h1; rwa [hGTree] at h1
  have hInstC := ofRaw_instScheme_concl ρ σ
  have hInstP := ofRaw_instScheme_prem ρ σ
  have hndInstC : optNoDup (instNNF σ ρ.concl_nnf) := hInstC ▸ hndC
  have hndP : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.prem) := noDupRaw_instScheme_prem ρ σ hndC
  have hndInstP : optNoDup (instNNF σ ρ.prem_nnf) := hInstP ▸ hndP
  have hMemCG : ∀ x : BVAtom, x ∈ (ctx.fillTree p).leaves ↔ optMem x (instNNF σ ρ.concl_nnf) := by
    intro x
    have h1 := NNFTree.rawCount_equiv BVAtom.dual_dual hEq x
    rw [← hInstC, optMem_iff_rawCount]
    exact (mem_leaves_iff_rawCount_pos hGTree x).trans (by rw [h1])
  have hCover : ∀ x ∈ (ctx.fillTree p).leaves,
      ∃ lx ∈ CanonBV.leaves (CanonBV.ofNNF ρ.concl_nnf), instLeaves σ lx x := fun x hx => by
    obtain ⟨lx, hlx, hxL⟩ := (optMem_instNNF σ ρ.concl_nnf x).mp ((hMemCG x).mp hx)
    exact ⟨lx, by rw [CanonBV.leaves_ofNNF]; exact hlx, hxL⟩
  have hRelMatch : ∀ {lx ly : SchemeLeaf} {x y : BVAtom},
      lx ∈ CanonBV.leaves (CanonBV.ofNNF ρ.concl_nnf) →
      ly ∈ CanonBV.leaves (CanonBV.ofNNF ρ.concl_nnf) → lx ≠ ly →
      x ∈ (ctx.fillTree p).leaves → y ∈ (ctx.fillTree p).leaves →
      instLeaves σ lx x → instLeaves σ ly y →
      CanonBV.relCanon (CanonBV.ofNNF (ctx.fillTree p)) x y =
      CanonBV.relCanon (CanonBV.ofNNF ρ.concl_nnf) lx ly := by
    intro lx ly x y hlx hly hne hxG hyG hxL hyL
    rw [CanonBV.leaves_ofNNF] at hlx hly
    rw [CanonBV.relCanon_ofNNF _ hndG, CanonBV.relCanon_ofNNF _ ρ.noDup_concl]
    have hRelEq := NNFTree.relRaw_equiv BVAtom.dual_dual hEq
      (NNFTree.noDupRaw_equiv BVAtom.dual_dual (.symm hEq) hndC) x y
    change NNFTree.relOpt (NNFTree.ofRaw BVAtom.dual (ctx.toRaw.fill p.toRaw)) x y =
      NNFTree.relOpt (NNFTree.ofRaw BVAtom.dual (instScheme σ ρ.concl)) x y at hRelEq
    rw [hGTree, hInstC] at hRelEq; dsimp only [NNFTree.relOpt] at hRelEq
    rw [hRelEq]
    exact (relTree_instNNF_all σ ρ.concl_nnf ρ.noDup_concl hndInstC).1 hlx hly hne hxL hyL
  have hDepthC : CanonBV.depth (CanonBV.ofNNF ρ.concl_nnf) < ctx.depth := by
    dsimp only [ShallowRule.depth] at hDepth; omega
  obtain ⟨lx, hlxCanon, hPin⟩ := instCanon_deep_substructure σ (CanonBV.ofNNF ρ.concl_nnf)
    (CanonBV.ofNNF_valid _) (by rw [CanonBV.leaves_ofNNF]; exact ρ.noDup_concl)
    ctx p hndG hCover hRelMatch hDepthC
  have hlxC : lx ∈ ρ.concl_nnf.leaves := by rw [CanonBV.leaves_ofNNF] at hlxCanon; exact hlxCanon
  have hlxP : lx ∈ ρ.prem_nnf.leaves := (mem_leaves_iff_rawCount_pos ρ.prem_ofRaw lx).mpr
    ((ρ.prec.2.1 lx).mp ((mem_leaves_iff_rawCount_pos ρ.concl_ofRaw lx).mp hlxC))
  intro x y hx hy
  dsimp only [NNFTree.relRaw]; rw [hInstC, hInstP]
  rw [(relTree_instNNF_all σ ρ.concl_nnf ρ.noDup_concl hndInstC).2 hlxC (hPin x hx) (hPin y hy),
    (relTree_instNNF_all σ ρ.prem_nnf ρ.noDup_prem hndInstP).2 hlxP (hPin x hx) (hPin y hy)]

/-! ## Section 5: Lemma 7.8 (9-Case 6-Atom Rigidity of `S₀`) -/

/-- The 15-edge structural relation configuration of `S₀ = [⟨[a, b]; c⟩, ⟨ā; [b̄, c̄]⟩]` on
pairwise distinct atoms `a, b, c`. -/
def S0Config (S : BVStruct) (a b c : BVAtom) : Prop :=
  a.id ≠ b.id ∧ a.id ≠ c.id ∧ b.id ≠ c.id ∧
  1 ≤ NNFTree.rawCount BVAtom.dual a S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual a.dual S ∧
  1 ≤ NNFTree.rawCount BVAtom.dual b S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual b.dual S ∧
  1 ≤ NNFTree.rawCount BVAtom.dual c S ∧ 1 ≤ NNFTree.rawCount BVAtom.dual c.dual S ∧
  NNFTree.relRaw BVAtom.dual S a a.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S b b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S c c.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a b = some .par ∧
  NNFTree.relRaw BVAtom.dual S b.dual c.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a c.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S b a.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S b c.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S c a.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S c b.dual = some .par ∧
  NNFTree.relRaw BVAtom.dual S a c = some .seqL ∧
  NNFTree.relRaw BVAtom.dual S b c = some .seqL ∧
  NNFTree.relRaw BVAtom.dual S a.dual b.dual = some .seqL ∧
  NNFTree.relRaw BVAtom.dual S a.dual c.dual = some .seqL

private theorem relRaw_square_par {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y z w : BVAtom}
    (hxy : NNFTree.relRaw BVAtom.dual s x y = some .par)
    (hxw : NNFTree.relRaw BVAtom.dual s x w = some .par)
    (hzw : NNFTree.relRaw BVAtom.dual s z w = some .par) :
    NNFTree.relRaw BVAtom.dual s x z = some .par ∨
    NNFTree.relRaw BVAtom.dual s y z = some .par ∨
    NNFTree.relRaw BVAtom.dual s y w = some .par := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none => rw [ho] at hxy; contradiction
  | some t =>
      rw [ho] at hnd hxy hxw hzw; dsimp only at hnd hxy hxw hzw
      exact NNFTree.relTree_square_par hnd hxy hxw hzw

private theorem relRaw_inv_square_par {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y z w : BVAtom}
    (hnxy : NNFTree.relRaw BVAtom.dual s x y ≠ some .par)
    (hnxw : NNFTree.relRaw BVAtom.dual s x w ≠ some .par)
    (hnzw : NNFTree.relRaw BVAtom.dual s z w ≠ some .par)
    (hxz : NNFTree.relRaw BVAtom.dual s x z = some .par)
    (hyw : NNFTree.relRaw BVAtom.dual s y w = some .par) :
    NNFTree.relRaw BVAtom.dual s y z ≠ some .par := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none => rw [ho] at hxz; contradiction
  | some t =>
      rw [ho] at hnd hnxy hnxw hnzw hxz hyw; dsimp only at hnd hnxy hnxw hnzw hxz hyw
      exact NNFTree.relTree_inv_square_par hnd hnxy hnxw hnzw hxz hyw

private theorem relRaw_triangular {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y z : BVAtom} {r₁ r₂ r₃ : RelKind}
    (hxy : NNFTree.relRaw BVAtom.dual s x y = some r₁)
    (hyz : NNFTree.relRaw BVAtom.dual s y z = some r₂)
    (hzx : NNFTree.relRaw BVAtom.dual s z x = some r₃) :
    r₁.triClass = r₂.triClass ∨ r₂.triClass = r₃.triClass ∨ r₃.triClass = r₁.triClass := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none => rw [ho] at hxy; contradiction
  | some t =>
      rw [ho] at hnd hxy hyz hzx; dsimp only at hnd hxy hyz hzx
      exact NNFTree.relTree_triangular hnd hxy hyz hzx

private theorem relRaw_of_mem_ne {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y : BVAtom} (hx : 1 ≤ NNFTree.rawCount BVAtom.dual x s)
    (hy : 1 ≤ NNFTree.rawCount BVAtom.dual y s) (hne : x ≠ y) :
    ∃ r : RelKind, NNFTree.relRaw BVAtom.dual s x y = some r := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.relRaw, NNFTree.relOpt] at *
  cases ho : NNFTree.ofRaw BVAtom.dual s with
  | none =>
      dsimp only [NNFTree.rawCount, NNFTree.normCount] at hx
      rw [show NNFTree.normOfRaw BVAtom.dual true s = NNFTree.ofRaw BVAtom.dual s from rfl, ho] at hx
      dsimp only at hx; exact False.elim (Nat.not_succ_le_zero 0 hx)
  | some t =>
      rw [ho] at hnd; exact NNFTree.relTree_of_mem_ne hnd
        ((mem_leaves_iff_rawCount_pos ho x).mpr hx)
        ((mem_leaves_iff_rawCount_pos ho y).mpr hy) hne

private theorem prec_seqL_cases {R T : BVStruct} (hPrec : WebPrec BVAtom.dual R T)
    (hndT : NNFTree.NoDupRaw BVAtom.dual T) {x y : BVAtom}
    (hx : 1 ≤ NNFTree.rawCount BVAtom.dual x T) (hy : 1 ≤ NNFTree.rawCount BVAtom.dual y T)
    (hne : x ≠ y) (hR : NNFTree.relRaw BVAtom.dual R x y = some .seqL) :
    NNFTree.relRaw BVAtom.dual T x y = some .seqL ∨
    NNFTree.relRaw BVAtom.dual T x y = some .copar := by
  obtain ⟨rT, hrT⟩ := relRaw_of_mem_ne hndT hx hy hne
  obtain ⟨rR, hrR, hp⟩ := hPrec x y rT hrT
  rw [hR] at hrR; cases hrR
  rcases RelPrec.seqL_cases hp with rfl | rfl <;> simp [hrT]

/-- **Lemma 7.8 (`Tiu06` pp. 17–20, Web Formulation):** Given `BVProvable T`, `R ≺_w T` with
identical atom sets, `S₀` configuration on `{a, ā, b, b̄, c, c̄}` in `R`, and preserved innermost
`par` pairs `a ↓_T b` and `b̄ ↓_T c̄`, all 15 structural relations of `S₀` are preserved in `T`
(fixing the Case 6 typo `a ↓_T c` → `a ↓_T c̄`). -/
theorem lemma_7_8_web_rigidity {R T : BVStruct} (hProvT : BVProvable T)
    (_hndR : NNFTree.NoDupRaw BVAtom.dual R) (hndT : NNFTree.NoDupRaw BVAtom.dual T)
    (hSame : SameLeaves BVAtom.dual R T) (hPrec : WebPrec BVAtom.dual R T)
    {a b c : BVAtom} (hS0 : S0Config R a b c)
    (hAB_T : NNFTree.relRaw BVAtom.dual T a b = some .par)
    (hBdCd_T : NNFTree.relRaw BVAtom.dual T b.dual c.dual = some .par) : S0Config T a b c := by
  rcases hS0 with ⟨hab_id, hac_id, hbc_id, haR, hadR, hbR, hbdR, hcR, hcdR,
    _, _, _, _, _, _, _, _, _, _, _, hacR, hbcR, hadbdR, hadcdR⟩
  have haT := (hSame a).mp haR; have hadT := (hSame a.dual).mp hadR
  have hbT := (hSame b).mp hbR; have hbdT := (hSame b.dual).mp hbdR
  have hcT := (hSame c).mp hcR; have hcdT := (hSame c.dual).mp hcdR
  have hDualT := bvProvable_dualPar hProvT hndT
  have hFlipPar : ∀ {x y}, NNFTree.relRaw BVAtom.dual T x y = some .par →
      NNFTree.relRaw BVAtom.dual T y x = some .par := fun h => by
    simpa [RelKind.flip] using relRaw_flip_eq hndT h
  have hFlipNe : ∀ {x y}, NNFTree.relRaw BVAtom.dual T x y ≠ some .par →
      NNFTree.relRaw BVAtom.dual T y x ≠ some .par := fun h h' => h (hFlipPar h')
  have haaT := hDualT a haT hadT; have hbbT := hDualT b hbT hbdT; have hccT := hDualT c hcT hcdT
  have hadaT := hFlipPar haaT; have hbdbT := hFlipPar hbbT; have hcdcT := hFlipPar hccT
  have hbaT := hFlipPar hAB_T; have hcdbdT := hFlipPar hBdCd_T
  have hneAC : a ≠ c := fun e => hac_id (congrArg BVAtom.id e)
  have hneBC : b ≠ c := fun e => hbc_id (congrArg BVAtom.id e)
  have hneAdBd : a.dual ≠ b.dual := fun e => hab_id (by simpa [BVAtom.dual] using congrArg BVAtom.id e)
  have hneAdCd : a.dual ≠ c.dual := fun e => hac_id (by simpa [BVAtom.dual] using congrArg BVAtom.id e)
  have hac_cases := prec_seqL_cases hPrec hndT haT hcT hneAC hacR
  have hbc_cases := prec_seqL_cases hPrec hndT hbT hcT hneBC hbcR
  have hadbd_cases := prec_seqL_cases hPrec hndT hadT hbdT hneAdBd hadbdR
  have hadcd_cases := prec_seqL_cases hPrec hndT hadT hcdT hneAdCd hadcdR
  have hNotPar : ∀ {u v},
      NNFTree.relRaw BVAtom.dual T u v = some .seqL ∨ NNFTree.relRaw BVAtom.dual T u v = some .copar →
      NNFTree.relRaw BVAtom.dual T u v ≠ some .par := fun h e => by rcases h with h1 | h1 <;> simp [e] at h1
  have hnac := hNotPar hac_cases; have hnbc := hNotPar hbc_cases
  have hnadbd := hNotPar hadbd_cases; have hnadcd := hNotPar hadcd_cases
  have hnca := hFlipNe hnac; have hncb := hFlipNe hnbc
  have hnbdad := hFlipNe hnadbd; have hncdad := hFlipNe hnadcd
  have habdT : NNFTree.relRaw BVAtom.dual T a b.dual = some .par :=
    if hnabd : NNFTree.relRaw BVAtom.dual T a b.dual = some .par then hnabd else False.elim (by
      have hn_acd := hFlipNe (relRaw_inv_square_par hndT hnadcd hnadbd hnabd hadaT hcdbdT)
      have hbcd_tmp : NNFTree.relRaw BVAtom.dual T b c.dual = some .par := by
        rcases relRaw_square_par hndT hbaT hbbT hcdbdT with h1 | h1 | h1 <;>
          first | exact h1 | exact absurd h1 hn_acd | exact absurd h1 hnabd
      rcases relRaw_square_par hndT hbaT hbcd_tmp hccT with h1 | h1 | h1 <;>
        first | exact hnbc h1 | exact hnac h1 | exact hn_acd h1)
  have hacdT : NNFTree.relRaw BVAtom.dual T a c.dual = some .par :=
    if hnacd : NNFTree.relRaw BVAtom.dual T a c.dual = some .par then hnacd else False.elim (by
      rcases relRaw_square_par hndT haaT habdT hcdbdT with h1 | h1 | h1 <;>
        first | exact hnacd h1 | exact hnadcd h1 | exact hnadbd h1)
  have hc_adT : NNFTree.relRaw BVAtom.dual T c a.dual = some .par :=
    if hncad : NNFTree.relRaw BVAtom.dual T c a.dual = some .par then hncad else False.elim
      ((relRaw_inv_square_par hndT hnca hncad hncdad hccT haaT) hacdT)
  have hadcT := hFlipPar hc_adT
  have hbadT : NNFTree.relRaw BVAtom.dual T b a.dual = some .par :=
    if hnbad : NNFTree.relRaw BVAtom.dual T b a.dual = some .par then hnbad else False.elim (by
      rcases relRaw_square_par hndT hAB_T haaT hc_adT with h1 | h1 | h1 <;>
        first | exact hnac h1 | exact hnbc h1 | exact hnbad h1)
  have hbcdT : NNFTree.relRaw BVAtom.dual T b c.dual = some .par :=
    if hnbcd : NNFTree.relRaw BVAtom.dual T b c.dual = some .par then hnbcd else False.elim
      ((relRaw_inv_square_par hndT hnca hncb (hFlipNe hnbcd) hccT hAB_T) hacdT)
  have hcbdT : NNFTree.relRaw BVAtom.dual T c b.dual = some .par :=
    if hncbd : NNFTree.relRaw BVAtom.dual T c b.dual = some .par then hncbd else False.elim (by
      rcases relRaw_square_par hndT habdT haaT hc_adT with h1 | h1 | h1 <;>
        first | exact hnac h1 | exact hFlipNe hncbd h1 | exact hnbdad h1)
  have hCoupL : NNFTree.relRaw BVAtom.dual T a c = some .copar ↔
      NNFTree.relRaw BVAtom.dual T b c = some .copar := by
    rcases hac_cases with h1 | h1 <;> rcases hbc_cases with h2 | h2 <;> first
      | (simp [h1, h2]; done)
      | (have htri := relRaw_triangular hndT hAB_T h2 (relRaw_flip_eq hndT h1)
         simp [RelKind.triClass, RelKind.flip] at htri)
  have hCoupR : NNFTree.relRaw BVAtom.dual T a.dual b.dual = some .copar ↔
      NNFTree.relRaw BVAtom.dual T a.dual c.dual = some .copar := by
    rcases hadbd_cases with h1 | h1 <;> rcases hadcd_cases with h2 | h2 <;> first
      | (simp [h1, h2]; done)
      | (have htri := relRaw_triangular hndT h1 hBdCd_T (relRaw_flip_eq hndT h2)
         simp [RelKind.triClass, RelKind.flip] at htri)
  have hacT : NNFTree.relRaw BVAtom.dual T a c = some .seqL := by
    rcases hac_cases with h1 | h1
    · exact h1
    · exfalso; rcases hadcd_cases with h2 | h2
      · exact lemma_7_3_f2_strong (a := a.dual) (b := c) hProvT hndT hac_id hadT
          (by simpa [BVAtom.dual_dual] using haT) hcT hcdT h2 (by simpa [BVAtom.dual_dual] using h1)
      · exact lemma_7_3_f1 (a := a) (b := c.dual) hProvT hndT ⟨hac_id, haT, hadT, hcdT,
          by simpa [BVAtom.dual_dual] using hcT, haaT, by simpa [BVAtom.dual_dual] using hcdcT,
          hacdT, by simpa [BVAtom.dual_dual] using hadcT, by simpa [BVAtom.dual_dual] using h1, h2⟩
  have hadcdT : NNFTree.relRaw BVAtom.dual T a.dual c.dual = some .seqL := by
    rcases hadcd_cases with h2 | h2
    · exact h2
    · exact False.elim (lemma_7_3_f2_strong (a := a) (b := c.dual) hProvT hndT hac_id haT hadT
        hcdT (by simpa [BVAtom.dual_dual] using hcT) (by simpa [BVAtom.dual_dual] using hacT) h2)
  have hbcT : NNFTree.relRaw BVAtom.dual T b c = some .seqL :=
    hbc_cases.elim id fun h => False.elim (by have := hCoupL.mpr h; rw [hacT] at this; cases this)
  have hadbdT : NNFTree.relRaw BVAtom.dual T a.dual b.dual = some .seqL :=
    hadbd_cases.elim id fun h => False.elim (by have := hCoupR.mp h; rw [hadcdT] at this; cases this)
  exact ⟨hab_id, hac_id, hbc_id, haT, hadT, hbT, hbdT, hcT, hcdT,
    haaT, hbbT, hccT, hAB_T, hBdCd_T, habdT, hacdT, hbadT, hbcdT, hc_adT, hcbdT,
    hacT, hbcT, hadbdT, hadcdT⟩

/-- **Lemma 7.8 (Shallow Rule Instantiation Wrapper):** specialization of `lemma_7_8_web_rigidity`
to any shallow rule instance `instScheme σ ρ.prem / instScheme σ ρ.concl` with `BV`-provable
premise. -/
theorem lemma_7_8_shallow (ρ : ShallowRule) (σ : Nat → BVStruct)
    (hProvT : BVProvable (instScheme σ ρ.prem))
    (hndC : NNFTree.NoDupRaw BVAtom.dual (instScheme σ ρ.concl))
    {a b c : BVAtom} (hS0 : S0Config (instScheme σ ρ.concl) a b c)
    (hAB_T : NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) a b = some .par)
    (hBdCd_T : NNFTree.relRaw BVAtom.dual (instScheme σ ρ.prem) b.dual c.dual = some .par) :
    S0Config (instScheme σ ρ.prem) a b c :=
  lemma_7_8_web_rigidity hProvT hndC (noDupRaw_instScheme_prem ρ σ hndC)
    (fun z => by rw [rawCount_instScheme_eq ρ σ z]) (webPrec_instScheme ρ σ hndC)
    hS0 hAB_T hBdCd_T

end PNP.Tiu06

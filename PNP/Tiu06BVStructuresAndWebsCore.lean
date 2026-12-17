/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DeepInferenceCalculusOfStructuresCore

/-!
# System BV Structures, Flattened Normal Forms, Relation Webs, and MLL Embedding

This module formalizes the foundational syntax, structural equivalence, inference rules, relation
webs, and canonical web injectivity theorem for Guglielmi's System `BV` (Guglielmi 2002; Tiu 2006,
*Logical Methods in Computer Science* 2(2:4):1–24, Sections 2, 3, and 5), completely without
Mathlib (`0`-Mathlib) and anchored onto `PNP.DeepInference` (`KSForm` / `CoSDeriv`).

## Main Components

1. **Polymorphic Structures (`RawTree`, `BVAtom`, `BVStruct`, `BVCtx`, `BVEquiv`):**
   Ground `BV` structures (`BVStruct := RawTree BVAtom`) and single-hole deep contexts
   (`BVCtx := RawCtx BVAtom`) with Figure 1 syntactic equivalence (`RawEquiv` / `BVEquiv`).
2. **Binary NNF (`NNFTree`) and Flattened Canonical Trees (`CanonBV`, Def. 2.3):**
   Unit-free, negation-normal normalization (`NNFTree.ofRaw`, `CanonBV.ofNNF`) preserving
   `RawEquiv` and leaf multiplicities (`rawCount`), plus context depth (`RawCtx.depth`) and
   canonical flattened depth (`CanonBV.depth`).
3. **Relation Webs (`Prop. 5.1`, `Thm. 5.2`, `Cor. 5.3`, `Thm. 5.4`):**
   Structural relations `⊳`, `⊲`, `↓`, `↑` on NNF and canonical trees, proving homogeneity
   (`Prop. 5.1`), `s1`–`s7` (`Thm. 5.2`), inverse square (`Cor. 5.3`), `RawEquiv` invariance,
   and canonical web injectivity (`Thm. 5.4`: `bvEquiv_of_sameRelRaw` and `bvEquiv_of_webIso`).
4. **System `BV` (`BVRule`, `BVDeriv`, `BVProvable`), Proposition 3.5, and `KSForm` Embedding:**
   Inference rules `ai↓`, `s`, `q↓` inside contexts `BVCtx`, dual-pair erasure (`Prop. 3.5`),
   sound compilation of MLL `CoSDeriv` derivations into `BVDeriv`, and Boolean soundness.
-/

set_option linter.unusedSimpArgs false

namespace PNP.Tiu06

open PNP.DeepInference

/-! ## Section 1: Atoms, Connectives, Raw Trees, Context Depth, and Figure 1 Equivalence -/

/-- Polarity-tagged propositional atom (`pol = true` is positive, `pol = false` is negative). -/
structure BVAtom where
  id : Nat
  pol : Bool
  deriving DecidableEq, Repr, Inhabited
namespace BVAtom
/-- De Morgan negation dual of a `BVAtom`, flipping polarity while preserving `id`. -/
def dual (a : BVAtom) : BVAtom := ⟨a.id, !a.pol⟩
/-- Atom duality is involutive (`a.dual.dual = a`). -/
@[simp] theorem dual_dual (a : BVAtom) : a.dual.dual = a := by cases a; simp [dual]
/-- An atom is never equal to its own dual (`a.dual ≠ a`). -/
theorem dual_ne (a : BVAtom) : a.dual ≠ a := by
  cases a with | mk _ p => intro h; have hp : (!p) = p := congrArg BVAtom.pol h; cases p <;> contradiction
/-- Dualization is injective. -/
theorem dual_inj {a b : BVAtom} (h : a.dual = b.dual) : a = b := by have h2 := congrArg dual h; simpa using h2
/-- Convenience constructor for a positive atom. -/
def pos (i : Nat) : BVAtom := ⟨i, true⟩
/-- Convenience constructor for a negative atom. -/
def neg (i : Nat) : BVAtom := ⟨i, false⟩
end BVAtom
/-- The three binary structural connectives of System `BV`: `par`, `copar`, and `seq`. -/
inductive Conn where | par | copar | seq
  deriving DecidableEq, Repr, Inhabited
namespace Conn
/-- Dual connective under De Morgan negation (`par ↔ copar`, `seq ↔ seq`). -/
def dual : Conn → Conn | .par => .copar | .copar => .par | .seq => .seq
/-- Connective duality is involutive. -/
@[simp] theorem dual_dual : ∀ c : Conn, c.dual.dual = c | .par | .copar | .seq => rfl
end Conn
/-- Binary syntax tree for `BV` structures (and schemes) parameterized by leaf type `α`. -/
inductive RawTree (α : Type) where
  | unit | leaf (x : α) | conn (c : Conn) (l r : RawTree α) | neg (s : RawTree α)
  deriving DecidableEq, Repr, Inhabited
/-- Ground `BV` structures (Definition 2.1). -/
abbrev BVStruct := RawTree BVAtom
namespace RawTree
/-- Smart constructor for `par` (`[l, r]`). -/
abbrev mkPar {α : Type} (l r : RawTree α) : RawTree α := .conn .par l r
/-- Smart constructor for `copar` (`(l, r)`). -/
abbrev mkCopar {α : Type} (l r : RawTree α) : RawTree α := .conn .copar l r
/-- Smart constructor for `seq` (`⟨l; r⟩`). -/
abbrev mkSeq {α : Type} (l r : RawTree α) : RawTree α := .conn .seq l r
/-- Map a leaf transformation across a `RawTree`, commuting with connectives and `neg`. -/
def mapLeaves {α β : Type} (f : α → β) : RawTree α → RawTree β
  | .unit => .unit | .leaf x => .leaf (f x)
  | .conn c l r => .conn c (l.mapLeaves f) (r.mapLeaves f) | .neg s => .neg (s.mapLeaves f)
/-- `mapLeaves id s = s`. -/
@[simp] theorem mapLeaves_id {α : Type} : ∀ s : RawTree α, s.mapLeaves id = s
  | .unit | .leaf _ => rfl
  | .conn _ l r => by simp [mapLeaves, mapLeaves_id l, mapLeaves_id r] | .neg s => by simp [mapLeaves, mapLeaves_id s]
/-- `mapLeaves` distributes over composition. -/
theorem mapLeaves_comp {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ s : RawTree α, (s.mapLeaves f).mapLeaves g = s.mapLeaves (g ∘ f)
  | .unit | .leaf _ => rfl
  | .conn _ l r => by simp [mapLeaves, mapLeaves_comp g f l, mapLeaves_comp g f r]
  | .neg s => by simp [mapLeaves, mapLeaves_comp g f s]
/-- Syntactic AST size of a `RawTree`. -/
def size {α : Type} : RawTree α → Nat
  | .unit | .leaf _ => 1 | .conn _ l r => l.size + r.size + 1 | .neg s => s.size + 1
/-- Every `RawTree` has positive size. -/
theorem size_pos {α : Type} : ∀ s : RawTree α, 1 ≤ s.size
  | .unit | .leaf _ => Nat.le_refl 1 | .conn _ _ _ | .neg _ => by dsimp only [size]; omega
end RawTree
/-- Single-hole deep structure context (hole never occurs under `neg`, matching Definition 2.1). -/
inductive RawCtx (α : Type) where
  | hole | connL (c : Conn) (ctx : RawCtx α) (r : RawTree α)
  | connR (c : Conn) (l : RawTree α) (ctx : RawCtx α)
  deriving DecidableEq, Repr, Inhabited
/-- Ground `BV` deep context. -/
abbrev BVCtx := RawCtx BVAtom
namespace RawCtx
/-- Plug a structure `s` into the unique hole of context `ctx`. -/
@[simp] def fill {α : Type} : RawCtx α → RawTree α → RawTree α
  | .hole, s => s | .connL c ctx r, s => .conn c (ctx.fill s) r | .connR c l ctx, s => .conn c l (ctx.fill s)
/-- Composition of two contexts: `(ctx₁.comp ctx₂).fill s = ctx₁.fill (ctx₂.fill s)`. -/
def comp {α : Type} : RawCtx α → RawCtx α → RawCtx α
  | .hole, ctx₂ => ctx₂
  | .connL c ctx₁ r, ctx₂ => .connL c (ctx₁.comp ctx₂) r | .connR c l ctx₁, ctx₂ => .connR c l (ctx₁.comp ctx₂)
/-- `fill` respects context composition. -/
@[simp] theorem fill_comp {α : Type} (ctx₁ ctx₂ : RawCtx α) (s : RawTree α) :
    (ctx₁.comp ctx₂).fill s = ctx₁.fill (ctx₂.fill s) := by
  induction ctx₁ with | hole => rfl | connL _ _ _ ih | connR _ _ _ ih => simp only [comp, fill, ih]
/-- Top-level connective enclosing the hole in a `RawCtx`, if any. -/
def topConn {α : Type} : RawCtx α → Option Conn | .hole => none | .connL c _ _ | .connR c _ _ => some c
/-- Context depth (Definition 2.3): counts connective-alternation boundaries from root to `{ }`. -/
def depth {α : Type} : RawCtx α → Nat
  | .hole => 0 | .connL c ctx _ | .connR c _ ctx => if ctx.topConn = some c then ctx.depth else ctx.depth + 1
/-- Map a leaf function across a context. -/
def mapLeaves {α β : Type} (f : α → β) : RawCtx α → RawCtx β
  | .hole => .hole
  | .connL c ctx r => .connL c (ctx.mapLeaves f) (r.mapLeaves f)
  | .connR c l ctx => .connR c (l.mapLeaves f) (ctx.mapLeaves f)
/-- Mapping leaves commutes with `fill`. -/
@[simp] theorem mapLeaves_fill {α β : Type} (f : α → β) (ctx : RawCtx α) (s : RawTree α) :
    (ctx.mapLeaves f).fill (s.mapLeaves f) = (ctx.fill s).mapLeaves f := by
  induction ctx with
  | hole => rfl | connL _ _ _ ih | connR _ _ _ ih => simp only [mapLeaves, fill, RawTree.mapLeaves, ih]
end RawCtx
/-- Figure 1 syntactic equivalence `=` on `RawTree α` parameterized by leaf negation `dualLeaf`. -/
inductive RawEquiv {α : Type} (dualLeaf : α → α) : RawTree α → RawTree α → Prop where
  | refl (s : RawTree α) : RawEquiv dualLeaf s s
  | symm {s t : RawTree α} : RawEquiv dualLeaf s t → RawEquiv dualLeaf t s
  | trans {s t u : RawTree α} : RawEquiv dualLeaf s t → RawEquiv dualLeaf t u → RawEquiv dualLeaf s u
  | assoc (c : Conn) (s t u : RawTree α) : RawEquiv dualLeaf (.conn c (.conn c s t) u) (.conn c s (.conn c t u))
  | commPar (s t : RawTree α) : RawEquiv dualLeaf (.conn .par s t) (.conn .par t s)
  | commCopar (s t : RawTree α) : RawEquiv dualLeaf (.conn .copar s t) (.conn .copar t s)
  | unitL (c : Conn) (s : RawTree α) : RawEquiv dualLeaf (.conn c .unit s) s
  | unitR (c : Conn) (s : RawTree α) : RawEquiv dualLeaf (.conn c s .unit) s
  | negUnit : RawEquiv dualLeaf (.neg .unit) .unit
  | negLeaf (x : α) : RawEquiv dualLeaf (.neg (.leaf x)) (.leaf (dualLeaf x))
  | negConn (c : Conn) (s t : RawTree α) : RawEquiv dualLeaf (.neg (.conn c s t)) (.conn c.dual (.neg s) (.neg t))
  | negNeg (s : RawTree α) : RawEquiv dualLeaf (.neg (.neg s)) s
  | congConn {c : Conn} {l₁ l₂ r₁ r₂ : RawTree α} :
      RawEquiv dualLeaf l₁ l₂ → RawEquiv dualLeaf r₁ r₂ → RawEquiv dualLeaf (.conn c l₁ r₁) (.conn c l₂ r₂)
  | congNeg {s t : RawTree α} : RawEquiv dualLeaf s t → RawEquiv dualLeaf (.neg s) (.neg t)
/-- Ground `BV` syntactic equivalence (`=` from Figure 1). -/
abbrev BVEquiv := RawEquiv BVAtom.dual
namespace RawEquiv
/-- Contextual congruence in any `RawCtx`. -/
theorem inCtx {α : Type} {dualLeaf : α → α} (ctx : RawCtx α) {s t : RawTree α}
    (h : RawEquiv dualLeaf s t) : RawEquiv dualLeaf (ctx.fill s) (ctx.fill t) := by
  induction ctx with
  | hole => exact h | connL _ _ r ih => exact .congConn ih (.refl r) | connR _ l _ ih => exact .congConn (.refl l) ih
/-- Commutativity helper for `par` or `copar`. -/
theorem commOf {α : Type} {dualLeaf : α → α} {c : Conn} (hc : c ≠ .seq) (s t : RawTree α) :
    RawEquiv dualLeaf (.conn c s t) (.conn c t s) := by
  cases c with | par => exact .commPar s t | copar => exact .commCopar s t | seq => exact absurd rfl hc
/-- Mapping leaves along an involution-commuting map preserves `RawEquiv`. -/
theorem mapLeaves {α β : Type} {dA : α → α} {dB : β → β} (f : α → β)
    (hDual : ∀ x, f (dA x) = dB (f x)) {s t : RawTree α} (h : RawEquiv dA s t) :
    RawEquiv dB (s.mapLeaves f) (t.mapLeaves f) := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂ | assoc c _ _ _ => exact .assoc c _ _ _
  | commPar _ _ => exact .commPar _ _ | commCopar _ _ => exact .commCopar _ _
  | unitL c _ => exact .unitL c _ | unitR c _ => exact .unitR c _ | negUnit => exact .negUnit
  | negLeaf x => dsimp only [RawTree.mapLeaves]; rw [hDual x]; exact .negLeaf (f x)
  | negConn c _ _ => exact .negConn c _ _ | negNeg _ => exact .negNeg _
  | congConn _ _ ihl ihr => exact .congConn ihl ihr | congNeg _ ih => exact .congNeg ih
end RawEquiv

/-! ## Section 2: List Helpers, Binary NNF Trees, and Normalization -/

/-- Pure `0`-Mathlib characterization of `List.Nodup` via element counts (`≤ 1`). -/
theorem nodup_iff_count_le_one {α : Type} [DecidableEq α] (xs : List α) : xs.Nodup ↔ ∀ x : α, xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a _ ih =>
      rw [List.nodup_cons, ih]
      exact ⟨fun ⟨hna, hrest⟩ x => by
          rw [List.count_cons]; by_cases hx : a = x
          · subst hx; simp [List.count_eq_zero.mpr hna]
          · simp [beq_false_of_ne hx, hrest x],
        fun hc => ⟨fun ha => by
            have h1 := hc a; rw [List.count_cons] at h1; have := List.count_pos_iff.mpr ha; simp at h1; omega,
          fun x => by have h1 := hc x; rw [List.count_cons] at h1; by_cases hx : a = x <;> simp_all <;> omega⟩⟩
/-- Mapping an injective-on-list function preserves `Nodup` (`0`-Mathlib). -/
theorem nodup_map_on {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a _ ih =>
      rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hnd.2⟩
      rw [List.mem_map] at hm; obtain ⟨y, hy, hfy⟩ := hm
      have haeq := hinj y (List.mem_cons_of_mem _ hy) a List.mem_cons_self hfy; rw [← haeq] at hnd; exact hnd.1 hy
private theorem nodup_range_pure (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ k ih =>
      rw [List.range_succ, List.nodup_append]
      exact ⟨ih, .cons (fun _ h => by cases h) .nil, fun x hx y hy => by
        rw [List.mem_range] at hx; rw [List.mem_singleton] at hy; omega⟩
private def eraseDec {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => [] | b :: bs => if b = a then bs else b :: eraseDec a bs
private theorem perm_cons_eraseDec {α : Type} [DecidableEq α] {a : α} :
    ∀ {xs : List α}, a ∈ xs → List.Perm xs (a :: eraseDec a xs)
  | [], h => by cases h
  | b :: bs, h => by
      dsimp only [eraseDec]; by_cases hb : b = a
      · subst hb; simp only [↓reduceIte]; exact .refl _
      · simp only [hb, ↓reduceIte]
        have hmem : a ∈ bs := (List.mem_cons.mp h).elim (fun e => absurd e.symm hb) id
        exact (List.Perm.cons b (perm_cons_eraseDec hmem)).trans (.swap _ _ _)
/-- Two `Nodup` lists with identical element membership are permutations (`0`-Mathlib). -/
theorem perm_of_nodup_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hndX : xs.Nodup) (hndY : ys.Nodup) (hSub : ∀ x ∈ xs, x ∈ ys) (hSur : ∀ y ∈ ys, y ∈ xs) : List.Perm xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil | cons y _ => exact absurd (hSur y List.mem_cons_self) (fun h => by cases h)
  | cons a _ ih =>
      rw [List.nodup_cons] at hndX; have hPermY := perm_cons_eraseDec (hSub a List.mem_cons_self)
      have hndE := hPermY.nodup_iff.mp hndY; rw [List.nodup_cons] at hndE
      exact (List.Perm.cons a (ih hndX.2 hndE.2
        (fun x hx => (List.mem_cons.mp (hPermY.mem_iff.mp
          (hSub x (List.mem_cons_of_mem _ hx)))).elim (fun h => absurd (h ▸ hx) hndX.1) id)
        (fun y hy => (List.mem_cons.mp (hSur y (hPermY.symm.mem_iff.mp
          (List.mem_cons_of_mem _ hy)))).elim (fun h => absurd (h ▸ hy) hndE.1) id))).trans hPermY.symm
/-- Unit-free, negation-free binary normal-form tree over leaf type `α`. -/
inductive NNFTree (α : Type) where | leaf (x : α) | bin (c : Conn) (l r : NNFTree α)
  deriving DecidableEq, Repr, Inhabited
namespace NNFTree
/-- Embed an `NNFTree` back into `RawTree`. -/
def toRaw {α : Type} : NNFTree α → RawTree α | .leaf x => .leaf x | .bin c l r => .conn c l.toRaw r.toRaw
/-- Ordered list of leaf occurrences in an `NNFTree` (`o S`). -/
def leaves {α : Type} : NNFTree α → List α | .leaf x => [x] | .bin _ l r => l.leaves ++ r.leaves
/-- Leaf count (`≥ 1`). -/
def leafCount {α : Type} : NNFTree α → Nat | .leaf _ => 1 | .bin _ l r => l.leafCount + r.leafCount
/-- `leaves.length = leafCount`. -/
@[simp] theorem length_leaves {α : Type} : ∀ t : NNFTree α, t.leaves.length = t.leafCount
  | .leaf _ => rfl | .bin _ l r => by simp [leaves, leafCount, length_leaves l, length_leaves r]
/-- Every `NNFTree` has at least one leaf. -/
theorem leafCount_pos {α : Type} : ∀ t : NNFTree α, 1 ≤ t.leafCount
  | .leaf _ => Nat.le_refl 1 | .bin _ l _ => Nat.le_trans (leafCount_pos l) (Nat.le_add_right _ _)
/-- Every `NNFTree` has at least one member in `leaves`. -/
theorem exists_mem_leaves {α : Type} (t : NNFTree α) : ∃ x, x ∈ t.leaves := by
  cases h : t.leaves with
  | nil => have := t.length_leaves; have := t.leafCount_pos; rw [h] at *; simp at *; omega
  | cons x _ => exact ⟨x, List.mem_cons_self⟩
/-- Occurrences of leaf `x` in an `NNFTree`. -/
def countLeaf {α : Type} [DecidableEq α] (x : α) : NNFTree α → Nat
  | .leaf y => if y = x then 1 else 0 | .bin _ l r => l.countLeaf x + r.countLeaf x
/-- `countLeaf` equals `List.count x` on `leaves`. -/
theorem countLeaf_eq_count {α : Type} [DecidableEq α] (x : α) : ∀ t : NNFTree α, t.countLeaf x = t.leaves.count x
  | .leaf y => by
      dsimp only [countLeaf, leaves]; rw [List.count_cons, List.count_nil]
      by_cases hy : y = x <;> simp [hy, beq_false_of_ne]
  | .bin _ l r => by simp [countLeaf, leaves, List.count_append, countLeaf_eq_count x l, countLeaf_eq_count x r]
/-- Membership in `leaves` iff `1 ≤ countLeaf`. -/
theorem mem_leaves_iff_countLeaf_pos {α : Type} [DecidableEq α] {x : α} {t : NNFTree α} :
    x ∈ t.leaves ↔ 1 ≤ t.countLeaf x := by
  rw [countLeaf_eq_count]
  exact ⟨fun h => Nat.succ_le_of_lt (List.count_pos_iff.mpr h),
    fun h => List.count_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h)⟩
/-- Apply `dual` to an `NNFTree`, flipping `par ↔ copar` and applying `dualLeaf` at leaves. -/
def dual {α : Type} (dualLeaf : α → α) : NNFTree α → NNFTree α
  | .leaf x => .leaf (dualLeaf x) | .bin c l r => .bin c.dual (l.dual dualLeaf) (r.dual dualLeaf)
/-- `toRaw (t.dual dualLeaf)` is `RawEquiv` to `(t.toRaw).neg`. -/
theorem toRaw_dual {α : Type} {dualLeaf : α → α} (t : NNFTree α) :
    RawEquiv dualLeaf (t.dual dualLeaf).toRaw (.neg t.toRaw) := by
  induction t with
  | leaf x => exact .symm (.negLeaf x)
  | bin c l r ihl ihr => exact .trans (.congConn ihl ihr) (.symm (.negConn c l.toRaw r.toRaw))
/-- Dualization preserves leaf lists up to `List.map dualLeaf`. -/
theorem leaves_dual {α : Type} (dualLeaf : α → α) : ∀ t : NNFTree α, (t.dual dualLeaf).leaves = t.leaves.map dualLeaf
  | .leaf _ => rfl | .bin _ l r => by simp [dual, leaves, leaves_dual dualLeaf l, leaves_dual dualLeaf r]
/-- Combine two `Option (NNFTree α)` values with connective `c`. -/
def combineOpt {α : Type} (c : Conn) : Option (NNFTree α) → Option (NNFTree α) → Option (NNFTree α)
  | none, o | o, none => o | some l, some r => some (.bin c l r)
/-- Embed `Option (NNFTree α)` back into `RawTree α` (`none ↦ .unit`). -/
def optToRaw {α : Type} : Option (NNFTree α) → RawTree α | none => .unit | some t => t.toRaw
/-- `optToRaw (combineOpt c o₁ o₂)` is `RawEquiv` to `.conn c (optToRaw o₁) (optToRaw o₂)`. -/
theorem optToRaw_combineOpt {α : Type} (dualLeaf : α → α) (c : Conn) (o₁ o₂ : Option (NNFTree α)) :
    RawEquiv dualLeaf (optToRaw (combineOpt c o₁ o₂)) (.conn c (optToRaw o₁) (optToRaw o₂)) := by
  cases o₁ <;> cases o₂
  · exact .symm (.unitL c .unit)
  · exact .symm (.unitL c _)
  · exact .symm (.unitR c _)
  · exact .refl _
/-- Normalize a `RawTree α` with polarity `pol` (`true` = positive, `false` = negated). -/
def normOfRaw {α : Type} (dualLeaf : α → α) : Bool → RawTree α → Option (NNFTree α)
  | _, .unit => none | true, .leaf x => some (.leaf x) | false, .leaf x => some (.leaf (dualLeaf x))
  | true, .conn c l r => combineOpt c (normOfRaw dualLeaf true l) (normOfRaw dualLeaf true r)
  | false, .conn c l r => combineOpt c.dual (normOfRaw dualLeaf false l) (normOfRaw dualLeaf false r)
  | p, .neg s => normOfRaw dualLeaf (!p) s
/-- Normalized `Option (NNFTree α)` of a `RawTree α`. -/
def ofRaw {α : Type} (dualLeaf : α → α) (s : RawTree α) : Option (NNFTree α) := normOfRaw dualLeaf true s
/-- `ofRaw` of `t.toRaw` is `some t`. -/
@[simp] theorem ofRaw_toRaw {α : Type} (dualLeaf : α → α) : ∀ t : NNFTree α, ofRaw dualLeaf t.toRaw = some t
  | .leaf _ => rfl
  | .bin c l r => by
      dsimp only [ofRaw, normOfRaw, toRaw]
      change combineOpt c (ofRaw dualLeaf l.toRaw) (ofRaw dualLeaf r.toRaw) = some (.bin c l r)
      rw [ofRaw_toRaw dualLeaf l, ofRaw_toRaw dualLeaf r]; rfl
/-- `normOfRaw` preserves `RawEquiv` modulo negation when `pol = false`. -/
theorem optToRaw_normOfRaw {α : Type} {dualLeaf : α → α} (hInv : ∀ x, dualLeaf (dualLeaf x) = x) :
    ∀ (p : Bool) (s : RawTree α), RawEquiv dualLeaf (optToRaw (normOfRaw dualLeaf p s)) (if p then s else .neg s)
  | true, .unit => .refl .unit | false, .unit => .symm .negUnit
  | true, .leaf x => .refl (.leaf x) | false, .leaf x => .symm (.negLeaf x)
  | true, .conn c l r => .trans (optToRaw_combineOpt dualLeaf c _ _)
      (.congConn (optToRaw_normOfRaw hInv true l) (optToRaw_normOfRaw hInv true r))
  | false, .conn c l r => .trans (optToRaw_combineOpt dualLeaf c.dual _ _)
      (.trans (.congConn (optToRaw_normOfRaw hInv false l) (optToRaw_normOfRaw hInv false r)) (.symm (.negConn c l r)))
  | true, .neg s => by simpa [normOfRaw] using optToRaw_normOfRaw hInv false s
  | false, .neg s => .trans (optToRaw_normOfRaw hInv true s) (.symm (.negNeg s))
/-- Every `RawTree α` is `RawEquiv` to its normal form `optToRaw (ofRaw dualLeaf s)`. -/
theorem optToRaw_ofRaw {α : Type} {dualLeaf : α → α} (hInv : ∀ x, dualLeaf (dualLeaf x) = x)
    (s : RawTree α) : RawEquiv dualLeaf (optToRaw (ofRaw dualLeaf s)) s := optToRaw_normOfRaw hInv true s
/-- Leaf count of `normOfRaw dualLeaf p s`. -/
def normCount {α : Type} [DecidableEq α] (dualLeaf : α → α) (p : Bool) (x : α) (s : RawTree α) : Nat :=
  match normOfRaw dualLeaf p s with | none => 0 | some t => t.countLeaf x
/-- Leaf-occurrence count of a `RawTree α` under normalization. -/
def rawCount {α : Type} [DecidableEq α] (dualLeaf : α → α) (x : α) (s : RawTree α) : Nat :=
  normCount dualLeaf true x s
private theorem normCount_combineOpt {α : Type} [DecidableEq α] (c : Conn) (x : α) (o₁ o₂ : Option (NNFTree α)) :
    (match combineOpt c o₁ o₂ with | none => 0 | some t => t.countLeaf x) =
    (match o₁ with | none => 0 | some t => t.countLeaf x) +
    (match o₂ with | none => 0 | some t => t.countLeaf x) := by cases o₁ <;> cases o₂ <;> simp [combineOpt, countLeaf]
/-- Figure 1 equivalence `RawEquiv` preserves `normCount` for every polarity and leaf. -/
theorem normCount_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {p : Bool} {s t : RawTree α}
    (h : RawEquiv dualLeaf s t) (x : α) : normCount dualLeaf p x s = normCount dualLeaf p x t := by
  induction h generalizing p with
  | refl _ => rfl | symm _ ih => exact (ih (p := p)).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ (p := p)).trans (ih₂ (p := p))
  | assoc _ _ _ _ | commPar _ _ | commCopar _ _ =>
      cases p <;> dsimp only [normCount, normOfRaw] <;> simp only [normCount_combineOpt] <;> omega
  | unitL _ _ | unitR _ _ | negConn _ _ _ => cases p <;> simp [normCount, normOfRaw, normCount_combineOpt]
  | negUnit | negNeg _ => cases p <;> simp [normCount, normOfRaw]
  | negLeaf _ => cases p <;> simp [normCount, normOfRaw, countLeaf, hInv]
  | congConn _ _ ihl ihr =>
      cases p <;> dsimp only [normCount, normOfRaw] <;> simp only [normCount_combineOpt]
      · have hl := ihl (p := false); have hr := ihr (p := false); dsimp only [normCount] at hl hr; rw [hl, hr]
      · have hl := ihl (p := true); have hr := ihr (p := true); dsimp only [normCount] at hl hr; rw [hl, hr]
  | congNeg _ ih => exact ih (p := !p)
/-- Figure 1 equivalence `RawEquiv` preserves `rawCount` identically for every leaf. -/
theorem rawCount_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {s t : RawTree α}
    (h : RawEquiv dualLeaf s t) (x : α) : rawCount dualLeaf x s = rawCount dualLeaf x t := normCount_equiv hInv h x
/-- Equivalence preserves membership in normalized `leaves`. -/
theorem mem_norm_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {p : Bool} {s t : RawTree α}
    (h : RawEquiv dualLeaf s t) {ns nt : NNFTree α}
    (hs : normOfRaw dualLeaf p s = some ns) (ht : normOfRaw dualLeaf p t = some nt) (x : α) :
    x ∈ ns.leaves ↔ x ∈ nt.leaves := by
  have hc := normCount_equiv (p := p) hInv h x
  simp only [normCount, hs, ht] at hc; rw [mem_leaves_iff_countLeaf_pos, mem_leaves_iff_countLeaf_pos, hc]
/-- A `RawTree α` is unit-equivalent iff its normalized `ofRaw` is `none`. -/
theorem ofRaw_eq_none_iff_equiv_unit {α : Type} {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) [DecidableEq α] (s : RawTree α) :
    ofRaw dualLeaf s = none ↔ RawEquiv dualLeaf s .unit := by
  refine ⟨fun h => .symm (by have h1 := optToRaw_ofRaw hInv s; rw [h] at h1; exact h1), fun h => ?_⟩
  cases ho : ofRaw dualLeaf s with
  | none => rfl
  | some t =>
      exfalso; obtain ⟨x, hx⟩ := t.exists_mem_leaves
      have hpos := mem_leaves_iff_countLeaf_pos.mp hx; have hc := rawCount_equiv hInv h x
      simp only [rawCount, normCount, ofRaw, normOfRaw] at hc ho; rw [ho] at hc; dsimp only at hc; omega
/-- Map a leaf function across an `NNFTree`. -/
def mapLeaves {α β : Type} (f : α → β) : NNFTree α → NNFTree β
  | .leaf x => .leaf (f x) | .bin c l r => .bin c (l.mapLeaves f) (r.mapLeaves f)
/-- Mapping leaves preserves `leaves` via `List.map`. -/
@[simp] theorem leaves_mapLeaves {α β : Type} (f : α → β) : ∀ t : NNFTree α, (t.mapLeaves f).leaves = t.leaves.map f
  | .leaf _ => rfl | .bin _ l r => by simp [mapLeaves, leaves, leaves_mapLeaves f l, leaves_mapLeaves f r]
/-- Predicate that no leaf appears more than once in `t : NNFTree α`. -/
def NoDup {α : Type} (t : NNFTree α) : Prop := t.leaves.Nodup
private theorem noDup_bin_iff {α : Type} {c : Conn} {l r : NNFTree α} :
    (NNFTree.bin c l r).NoDup ↔ l.NoDup ∧ r.NoDup ∧ ∀ a ∈ l.leaves, ∀ b ∈ r.leaves, a ≠ b := by
  dsimp only [NoDup, leaves]; exact List.nodup_append
/-- Predicate that a `RawTree α` has pairwise distinct leaves after normalization. -/
def NoDupRaw {α : Type} (dualLeaf : α → α) (s : RawTree α) : Prop :=
  match ofRaw dualLeaf s with | none => True | some t => t.NoDup
/-- `NoDup` holds for `normOfRaw dualLeaf p s` iff for all `x`, `normCount ≤ 1`. -/
theorem noDup_norm_iff {α : Type} [DecidableEq α] (dualLeaf : α → α) (p : Bool) (s : RawTree α) :
    (match normOfRaw dualLeaf p s with | none => True | some t => t.NoDup) ↔ ∀ x, normCount dualLeaf p x s ≤ 1 := by
  cases hn : normOfRaw dualLeaf p s with
  | none => simp [normCount, hn]
  | some t =>
      dsimp only [NoDup, normCount]; rw [hn]; dsimp only; rw [nodup_iff_count_le_one]
      exact ⟨fun h x => by rw [countLeaf_eq_count]; exact h x, fun h x => by rw [← countLeaf_eq_count]; exact h x⟩
/-- `NoDup` is preserved by `RawEquiv` at any polarity. -/
theorem noDup_norm_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {p : Bool} {s t : RawTree α} (h : RawEquiv dualLeaf s t)
    (hs : match normOfRaw dualLeaf p s with | none => True | some u => u.NoDup) :
    match normOfRaw dualLeaf p t with | none => True | some u => u.NoDup := by
  rw [noDup_norm_iff] at hs ⊢; intro x; rw [← normCount_equiv hInv h x]; exact hs x
/-- `NoDupRaw` is preserved by `RawEquiv`. -/
theorem noDupRaw_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {s t : RawTree α} (h : RawEquiv dualLeaf s t)
    (hs : NoDupRaw dualLeaf s) : NoDupRaw dualLeaf t := noDup_norm_equiv hInv h hs
/-- Context filling with a non-unit `NNFTree` always normalizes to `some t` containing `r.leaves`. -/
theorem ofRaw_fill_nonempty {α : Type} (dualLeaf : α → α) (ctx : RawCtx α) (r : NNFTree α) :
    ∃ t : NNFTree α, ofRaw dualLeaf (ctx.fill r.toRaw) = some t ∧ ∀ z ∈ r.leaves, z ∈ t.leaves := by
  induction ctx with
  | hole => exact ⟨r, ofRaw_toRaw dualLeaf r, fun _ h => h⟩
  | connL c _ rhs ih =>
      obtain ⟨t', ht', hsub⟩ := ih; dsimp only [RawCtx.fill, ofRaw, normOfRaw] at ht' ⊢; rw [ht']
      cases normOfRaw dualLeaf true rhs with
      | none => exact ⟨t', rfl, hsub⟩
      | some tr => exact ⟨.bin c t' tr, rfl, fun z hz => List.mem_append_left _ (hsub z hz)⟩
  | connR c lhs _ ih =>
      obtain ⟨t', ht', hsub⟩ := ih; dsimp only [RawCtx.fill, ofRaw, normOfRaw] at ht' ⊢; rw [ht']
      cases normOfRaw dualLeaf true lhs with
      | none => exact ⟨t', rfl, hsub⟩
      | some tl => exact ⟨.bin c tl t', rfl, fun z hz => List.mem_append_right _ (hsub z hz)⟩
end NNFTree

/-! ## Section 3: Relation Webs (`Prop. 5.1`, `Thm. 5.2`, `Cor. 5.3`, and `RawEquiv` Invariance) -/

/-- The four structural relations between distinct atom occurrences in a relation web (`⊳`, `⊲`,
`↓`, `↑`). -/
inductive RelKind where | par | copar | seqL | seqR
  deriving DecidableEq, Repr, Inhabited
namespace RelKind
/-- Symmetric flip (`seqL ↔ seqR`, `par ↔ par`, `copar ↔ copar`). -/
def flip : RelKind → RelKind | .par => .par | .copar => .copar | .seqL => .seqR | .seqR => .seqL
/-- `flip` is involutive. -/
@[simp] theorem flip_flip : ∀ r : RelKind, r.flip.flip = r | .par | .copar | .seqL | .seqR => rfl
/-- De Morgan dual of a structural relation (`par ↔ copar`, `seqL ↔ seqL`, `seqR ↔ seqR`). -/
def dual : RelKind → RelKind | .par => .copar | .copar => .par | .seqL => .seqL | .seqR => .seqR
/-- Relation duality is involutive. -/
@[simp] theorem dual_dual : ∀ r : RelKind, r.dual.dual = r | .par | .copar | .seqL | .seqR => rfl
/-- Relation assigned by binary connective `c` (`leftToRight = true` gives `seqL` for `seq`). -/
def ofConn (c : Conn) (leftToRight : Bool) : RelKind :=
  match c with | .par => .par | .copar => .copar | .seq => if leftToRight then .seqL else .seqR
/-- `ofConn` under flipped argument order equals `(ofConn c lr).flip`. -/
@[simp] theorem ofConn_flip (c : Conn) (b : Bool) : (ofConn c b).flip = ofConn c (!b) := by
  cases c <;> cases b <;> rfl
/-- `ofConn c.dual b = (ofConn c b).dual`. -/
@[simp] theorem ofConn_dual (c : Conn) (b : Bool) : ofConn c.dual b = (ofConn c b).dual := by
  cases c <;> cases b <;> rfl
/-- Undirected triangle-equivalence class (`⊳ ∪ ⊲` collapsed to `2`, `↓` to `0`, `↑` to `1`). -/
def triClass : RelKind → Fin 3 | .par => 0 | .copar => 1 | .seqL | .seqR => 2
/-- `triClass` is invariant under `flip`. -/
@[simp] theorem triClass_flip : ∀ r : RelKind, r.flip.triClass = r.triClass | .par | .copar | .seqL | .seqR => rfl
end RelKind
namespace NNFTree
/-- Structural relation between two leaves `x` and `y` in an `NNFTree α`. -/
def relTree {α : Type} [DecidableEq α] : NNFTree α → α → α → Option RelKind
  | .leaf _, _, _ => none
  | .bin c l r, x, y =>
      if x ∈ l.leaves ∧ y ∈ l.leaves then relTree l x y
      else if x ∈ r.leaves ∧ y ∈ r.leaves then relTree r x y
      else if x ∈ l.leaves ∧ y ∈ r.leaves then some (.ofConn c true)
      else if x ∈ r.leaves ∧ y ∈ l.leaves then some (.ofConn c false)
      else none
/-- Lifted relation web on an `Option (NNFTree α)`. -/
def relOpt {α : Type} [DecidableEq α] : Option (NNFTree α) → α → α → Option RelKind
  | none, _, _ => none | some t, x, y => t.relTree x y
/-- Relation web of a `RawTree α` (`o S` / `relWeb`). -/
def relRaw {α : Type} [DecidableEq α] (dualLeaf : α → α) (s : RawTree α) (x y : α) : Option RelKind :=
  relOpt (ofRaw dualLeaf s) x y
/-- Helper: both endpoints in `l` recurse into `l`. -/
theorem relTree_bin_ll {α : Type} [DecidableEq α] (c : Conn) (l r : NNFTree α) {x y : α}
    (hx : x ∈ l.leaves) (hy : y ∈ l.leaves) : (NNFTree.bin c l r).relTree x y = l.relTree x y := by
  dsimp only [relTree]; simp only [hx, hy, and_self, ↓reduceIte]
/-- Helper: both endpoints in `r` recurse into `r`. -/
theorem relTree_bin_rr {α : Type} [DecidableEq α] (c : Conn) {l r : NNFTree α}
    (hnd : (NNFTree.bin c l r).NoDup) {x y : α} (hx : x ∈ r.leaves) (hy : y ∈ r.leaves) :
    (NNFTree.bin c l r).relTree x y = r.relTree x y := by
  have h1 : ¬ (x ∈ l.leaves ∧ y ∈ l.leaves) := fun h => (noDup_bin_iff.mp hnd).2.2 x h.1 x hx rfl
  dsimp only [relTree]; simp only [h1, ↓reduceIte]; simp only [hx, hy, and_self, ↓reduceIte]
/-- Helper: `x ∈ l` and `y ∈ r` gives `ofConn c true`. -/
theorem relTree_bin_lr {α : Type} [DecidableEq α] (c : Conn) {l r : NNFTree α}
    (hnd : (NNFTree.bin c l r).NoDup) {x y : α} (hx : x ∈ l.leaves) (hy : y ∈ r.leaves) :
    (NNFTree.bin c l r).relTree x y = some (.ofConn c true) := by
  have hnd' := noDup_bin_iff.mp hnd
  have h1 : ¬ (x ∈ l.leaves ∧ y ∈ l.leaves) := fun h => hnd'.2.2 y h.2 y hy rfl
  have h2 : ¬ (x ∈ r.leaves ∧ y ∈ r.leaves) := fun h => hnd'.2.2 x hx x h.1 rfl
  dsimp only [relTree]; simp only [h1, h2, ↓reduceIte]; simp only [hx, hy, and_self, ↓reduceIte]
/-- Helper: `x ∈ r` and `y ∈ l` gives `ofConn c false`. -/
theorem relTree_bin_rl {α : Type} [DecidableEq α] (c : Conn) {l r : NNFTree α}
    (hnd : (NNFTree.bin c l r).NoDup) {x y : α} (hx : x ∈ r.leaves) (hy : y ∈ l.leaves) :
    (NNFTree.bin c l r).relTree x y = some (.ofConn c false) := by
  have hnd' := noDup_bin_iff.mp hnd
  have h1 : ¬ (x ∈ l.leaves ∧ y ∈ l.leaves) := fun h => hnd'.2.2 x h.1 x hx rfl
  have h2 : ¬ (x ∈ r.leaves ∧ y ∈ r.leaves) := fun h => hnd'.2.2 y hy y h.2 rfl
  have h3 : ¬ (x ∈ l.leaves ∧ y ∈ r.leaves) := fun h => hnd'.2.2 x h.1 x hx rfl
  dsimp only [relTree]; simp only [h1, h2, h3, ↓reduceIte]; simp only [hx, hy, and_self, ↓reduceIte]
/-- `relTree` returns `none` when either endpoint is missing from `t.leaves`. -/
theorem relTree_eq_none_of_not_mem {α : Type} [DecidableEq α] (t : NNFTree α) {x y : α}
    (h : x ∉ t.leaves ∨ y ∉ t.leaves) : t.relTree x y = none := by
  cases t with
  | leaf _ => rfl
  | bin c l r =>
      dsimp only [relTree]; simp only [leaves, List.mem_append] at h
      rcases h with hx | hy
      · simp [show x ∉ l.leaves from fun m => hx (.inl m), show x ∉ r.leaves from fun m => hx (.inr m)]
      · simp [show y ∉ l.leaves from fun m => hy (.inl m), show y ∉ r.leaves from fun m => hy (.inr m)]
/-- **Theorem 5.2 (`s1`): Irreflexivity** (`relTree t x x = none`). -/
theorem relTree_irrefl {α : Type} [DecidableEq α] (t : NNFTree α) (x : α) : t.relTree x x = none := by
  induction t with
  | leaf _ => rfl
  | bin _ l r ihl ihr =>
      dsimp only [relTree]; by_cases hxl : x ∈ l.leaves <;> by_cases hxr : x ∈ r.leaves <;> simp [hxl, hxr, ihl, ihr]
/-- **Theorem 5.2 (`s2`): Dichotomy / Totality** on distinct leaves of a `NoDup` tree. -/
theorem relTree_of_mem_ne {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {x y : α} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) (hne : x ≠ y) : ∃ r : RelKind, t.relTree x y = some r := by
  induction t with
  | leaf _ => simp only [leaves, List.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hne
  | bin c l r ihl ihr =>
      have hnd' := noDup_bin_iff.mp hnd; rw [leaves, List.mem_append] at hx hy
      rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
      · rw [relTree_bin_ll c l r hxl hyl]; exact ihl hnd'.1 hxl hyl
      · rw [relTree_bin_lr c hnd hxl hyr]; exact ⟨_, rfl⟩
      · rw [relTree_bin_rl c hnd hxr hyl]; exact ⟨_, rfl⟩
      · rw [relTree_bin_rr c hnd hxr hyr]; exact ihr hnd'.2.1 hxr hyr
/-- **Theorem 5.2 (`s3`, `s5`): Symmetry and Inverse Law** (`relTree t y x = (relTree t x y).map flip`). -/
theorem relTree_symm {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup) (x y : α) :
    t.relTree y x = (t.relTree x y).map RelKind.flip := by
  induction t with
  | leaf _ => rfl
  | bin c l r ihl ihr =>
      have hnd' := noDup_bin_iff.mp hnd
      by_cases hm : x ∈ (NNFTree.bin c l r).leaves ∧ y ∈ (NNFTree.bin c l r).leaves
      · have hx := hm.1; have hy := hm.2; rw [leaves, List.mem_append] at hx hy
        rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
        · rw [relTree_bin_ll c l r hyl hxl, relTree_bin_ll c l r hxl hyl, ihl hnd'.1]
        · rw [relTree_bin_rl c hnd hyr hxl, relTree_bin_lr c hnd hxl hyr]; simp
        · rw [relTree_bin_lr c hnd hyl hxr, relTree_bin_rl c hnd hxr hyl]; simp
        · rw [relTree_bin_rr c hnd hyr hxr, relTree_bin_rr c hnd hxr hyr, ihr hnd'.2.1]
      · have o1 : x ∉ (NNFTree.bin c l r).leaves ∨ y ∉ (NNFTree.bin c l r).leaves :=
          if hx : x ∈ (NNFTree.bin c l r).leaves then .inr fun hy => hm ⟨hx, hy⟩ else .inl hx
        rw [relTree_eq_none_of_not_mem _ (o1.elim .inr .inl), relTree_eq_none_of_not_mem _ o1]; rfl
/-- Helper for `relTree_symm` when `relTree t x y = some r`. -/
theorem relTree_flip_eq {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {x y : α} {r : RelKind} (h : t.relTree x y = some r) : t.relTree y x = some r.flip := by
  rw [relTree_symm hnd, h]; rfl
/-- Helper: `relTree t x y = some r` implies `x ∈ t.leaves`, `y ∈ t.leaves`, `x ≠ y`. -/
theorem mem_of_relTree_eq_some {α : Type} [DecidableEq α] {t : NNFTree α}
    {x y : α} {r : RelKind} (h : t.relTree x y = some r) : x ∈ t.leaves ∧ y ∈ t.leaves ∧ x ≠ y := by
  by_cases hx : x ∈ t.leaves
  · by_cases hy : y ∈ t.leaves
    · by_cases hxy : x = y
      · subst hxy; rw [relTree_irrefl] at h; contradiction
      · exact ⟨hx, hy, hxy⟩
    · rw [relTree_eq_none_of_not_mem t (.inr hy)] at h; contradiction
  · rw [relTree_eq_none_of_not_mem t (.inl hx)] at h; contradiction
/-- **Theorem 5.2 (`s4`): Transitivity of `seqL` (`⊳`)**. -/
theorem relTree_seqL_trans {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {x y z : α} (hxy : t.relTree x y = some .seqL) (hyz : t.relTree y z = some .seqL) :
    t.relTree x z = some .seqL := by
  induction t with
  | leaf _ => simp [relTree] at hxy
  | bin c l r ihl ihr =>
      have hnd' := noDup_bin_iff.mp hnd
      obtain ⟨hx, hy, _⟩ := mem_of_relTree_eq_some hxy; obtain ⟨_, hz, _⟩ := mem_of_relTree_eq_some hyz
      rw [leaves, List.mem_append] at hx hy hz
      rcases hx with hxl | hxr <;> rcases hy with hyl | hyr <;> rcases hz with hzl | hzr
      · rw [relTree_bin_ll c l r hxl hyl] at hxy; rw [relTree_bin_ll c l r hyl hzl] at hyz
        rw [relTree_bin_ll c l r hxl hzl]; exact ihl hnd'.1 hxy hyz
      · rw [relTree_bin_lr c hnd hyl hzr] at hyz; cases c <;> simp [RelKind.ofConn] at hyz
        rw [relTree_bin_lr .seq hnd hxl hzr]; rfl
      · rw [relTree_bin_rl c hnd hyr hzl] at hyz; cases c <;> simp [RelKind.ofConn] at hyz
      · rw [relTree_bin_lr c hnd hxl hyr] at hxy; cases c <;> simp [RelKind.ofConn] at hxy
        rw [relTree_bin_lr .seq hnd hxl hzr]; rfl
      · rw [relTree_bin_rl c hnd hxr hyl] at hxy; cases c <;> simp [RelKind.ofConn] at hxy
      · rw [relTree_bin_rl c hnd hxr hyl] at hxy; cases c <;> simp [RelKind.ofConn] at hxy
      · rw [relTree_bin_rl c hnd hyr hzl] at hyz; cases c <;> simp [RelKind.ofConn] at hyz
      · rw [relTree_bin_rr c hnd hxr hyr] at hxy; rw [relTree_bin_rr c hnd hyr hzr] at hyz
        rw [relTree_bin_rr c hnd hxr hzr]; exact ihr hnd'.2.1 hxy hyz
/-- **Theorem 5.2 (`s4`): Transitivity of `seqR` (`⊲`)**. -/
theorem relTree_seqR_trans {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {x y z : α} (hxy : t.relTree x y = some .seqR) (hyz : t.relTree y z = some .seqR) :
    t.relTree x z = some .seqR :=
  relTree_flip_eq hnd (relTree_seqL_trans hnd (relTree_flip_eq hnd hyz) (relTree_flip_eq hnd hxy))
/-- **Theorem 5.2 (`s6`): Triangular property** on any three distinct leaves. -/
theorem relTree_triangular {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {a b c : α} {r₁ r₂ r₃ : RelKind}
    (hab : t.relTree a b = some r₁) (hbc : t.relTree b c = some r₂) (hca : t.relTree c a = some r₃) :
    r₁.triClass = r₂.triClass ∨ r₂.triClass = r₃.triClass ∨ r₃.triClass = r₁.triClass := by
  induction t with
  | leaf _ => simp [relTree] at hab
  | bin conn l r ihl ihr =>
      have hnd' := noDup_bin_iff.mp hnd
      obtain ⟨ha, hb, _⟩ := mem_of_relTree_eq_some hab; obtain ⟨_, hc, _⟩ := mem_of_relTree_eq_some hbc
      rw [leaves, List.mem_append] at ha hb hc
      rcases ha with hal | har <;> rcases hb with hbl | hbr <;> rcases hc with hcl | hcr
      · rw [relTree_bin_ll conn l r hal hbl, relTree_bin_ll conn l r hbl hcl, relTree_bin_ll conn l r hcl hal] at *
        exact ihl hnd'.1 hab hbc hca
      · rw [relTree_bin_lr conn hnd hbl hcr] at hbc; rw [relTree_bin_rl conn hnd hcr hal] at hca
        cases hbc; cases hca; exact .inr (.inl (by cases conn <;> simp [RelKind.ofConn, RelKind.triClass]))
      · rw [relTree_bin_lr conn hnd hal hbr] at hab; rw [relTree_bin_rl conn hnd hbr hcl] at hbc
        cases hab; cases hbc; exact .inl (by cases conn <;> simp [RelKind.ofConn, RelKind.triClass])
      · rw [relTree_bin_lr conn hnd hal hbr] at hab; rw [relTree_bin_rl conn hnd hcr hal] at hca
        cases hab; cases hca; exact .inr (.inr (by cases conn <;> simp [RelKind.ofConn, RelKind.triClass]))
      · rw [relTree_bin_rl conn hnd har hbl] at hab; rw [relTree_bin_lr conn hnd hcl har] at hca
        cases hab; cases hca; exact .inr (.inr (by cases conn <;> simp [RelKind.ofConn, RelKind.triClass]))
      · rw [relTree_bin_rl conn hnd har hbl] at hab; rw [relTree_bin_lr conn hnd hbl hcr] at hbc
        cases hab; cases hbc; exact .inl (by cases conn <;> simp [RelKind.ofConn, RelKind.triClass])
      · rw [relTree_bin_rl conn hnd hbr hcl] at hbc; rw [relTree_bin_lr conn hnd hcl har] at hca
        cases hbc; cases hca; exact .inr (.inl (by cases conn <;> simp [RelKind.ofConn, RelKind.triClass]))
      · rw [relTree_bin_rr conn hnd har hbr, relTree_bin_rr conn hnd hbr hcr, relTree_bin_rr conn hnd hcr har] at *
        exact ihr hnd'.2.1 hab hbc hca
private theorem square_symm_aux {α : Type} [DecidableEq α] (cTarget : Conn) (hc : cTarget ≠ .seq)
    {t : NNFTree α} (hnd : t.NoDup) {a b c d : α}
    (hab : t.relTree a b = some (.ofConn cTarget true)) (had : t.relTree a d = some (.ofConn cTarget true))
    (hcd : t.relTree c d = some (.ofConn cTarget true)) :
    t.relTree a c = some (.ofConn cTarget true) ∨ t.relTree b c = some (.ofConn cTarget true) ∨
    t.relTree b d = some (.ofConn cTarget true) := by
  induction t with
  | leaf _ => simp [relTree] at hab
  | bin conn l r ihl ihr =>
      have hnd' := noDup_bin_iff.mp hnd
      obtain ⟨ha, hb, _⟩ := mem_of_relTree_eq_some hab; obtain ⟨hcM, hd, _⟩ := mem_of_relTree_eq_some hcd
      rw [leaves, List.mem_append] at ha hb hcM hd
      have hOfEq : ∀ b1 b2, RelKind.ofConn conn b1 = RelKind.ofConn cTarget b2 → conn = cTarget := fun b1 b2 h => by
        cases conn <;> cases cTarget <;> cases b1 <;> cases b2 <;>
          simp [RelKind.ofConn] at h <;> first | rfl | exact absurd rfl hc
      have flipOf : RelKind.ofConn cTarget false = RelKind.ofConn cTarget true := by
        cases cTarget <;> first | rfl | exact absurd rfl hc
      rcases ha with hal | har <;> rcases hb with hbl | hbr <;>
        rcases hcM with hcl | hcr <;> rcases hd with hdl | hdr
      · rw [relTree_bin_ll conn l r hal hbl, relTree_bin_ll conn l r hal hdl, relTree_bin_ll conn l r hcl hdl] at *
        rw [relTree_bin_ll conn l r hal hcl, relTree_bin_ll conn l r hbl hcl, relTree_bin_ll conn l r hbl hdl]
        exact ihl hnd'.1 hab had hcd
      · rw [relTree_bin_lr conn hnd hal hdr] at had; rw [relTree_bin_lr conn hnd hbl hdr]; exact .inr (.inr had)
      · rw [relTree_bin_rl conn hnd hcr hdl] at hcd
        rw [relTree_bin_lr conn hnd hal hcr, hOfEq _ _ (Option.some.inj hcd)]; exact .inl rfl
      · rw [relTree_bin_lr conn hnd hal hdr] at had; rw [relTree_bin_lr conn hnd hal hcr]; exact .inl had
      · rw [relTree_bin_lr conn hnd hal hbr] at hab
        rw [relTree_bin_rl conn hnd hbr hcl, hOfEq _ _ (Option.some.inj hab), flipOf]; exact .inr (.inl rfl)
      · rw [relTree_bin_lr conn hnd hal hdr] at had
        rw [relTree_bin_rl conn hnd hbr hcl, hOfEq _ _ (Option.some.inj had), flipOf]; exact .inr (.inl rfl)
      · rw [relTree_bin_lr conn hnd hal hbr] at hab; rw [relTree_bin_lr conn hnd hal hcr]; exact .inl hab
      · rw [relTree_bin_lr conn hnd hal hbr] at hab; rw [relTree_bin_lr conn hnd hal hcr]; exact .inl hab
      · rw [relTree_bin_rl conn hnd har hbl] at hab; rw [relTree_bin_rl conn hnd har hcl]; exact .inl hab
      · rw [relTree_bin_rl conn hnd har hbl] at hab; rw [relTree_bin_rl conn hnd har hcl]; exact .inl hab
      · rw [relTree_bin_rl conn hnd har hdl] at had
        rw [relTree_bin_lr conn hnd hbl hcr, hOfEq _ _ (Option.some.inj had)]; exact .inr (.inl rfl)
      · rw [relTree_bin_rl conn hnd har hbl] at hab
        rw [relTree_bin_lr conn hnd hbl hcr, hOfEq _ _ (Option.some.inj hab)]; exact .inr (.inl rfl)
      · rw [relTree_bin_rl conn hnd har hdl] at had; rw [relTree_bin_rl conn hnd har hcl]; exact .inl had
      · rw [relTree_bin_lr conn hnd hcl hdr] at hcd
        rw [relTree_bin_rl conn hnd har hcl, hOfEq _ _ (Option.some.inj hcd), flipOf]; exact .inl rfl
      · rw [relTree_bin_rl conn hnd har hdl] at had; rw [relTree_bin_rl conn hnd hbr hdl]; exact .inr (.inr had)
      · rw [relTree_bin_rr conn hnd har hbr, relTree_bin_rr conn hnd har hdr, relTree_bin_rr conn hnd hcr hdr] at *
        rw [relTree_bin_rr conn hnd har hcr, relTree_bin_rr conn hnd hbr hcr, relTree_bin_rr conn hnd hbr hdr]
        exact ihr hnd'.2.1 hab had hcd
/-- **Theorem 5.2 (`s↓7`): Square property for `↓` (`par`)**. -/
theorem relTree_square_par {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {a b c d : α} (hab : t.relTree a b = some .par) (had : t.relTree a d = some .par)
    (hcd : t.relTree c d = some .par) :
    t.relTree a c = some .par ∨ t.relTree b c = some .par ∨ t.relTree b d = some .par :=
  square_symm_aux .par (by decide) hnd hab had hcd
/-- **Theorem 5.2 (`s↑7`): Square property for `↑` (`copar`)**. -/
theorem relTree_square_copar {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {a b c d : α} (hab : t.relTree a b = some .copar) (had : t.relTree a d = some .copar)
    (hcd : t.relTree c d = some .copar) :
    t.relTree a c = some .copar ∨ t.relTree b c = some .copar ∨ t.relTree b d = some .copar :=
  square_symm_aux .copar (by decide) hnd hab had hcd
/-- **Theorem 5.2 (`s⊳7`): Square property for `⊳` (`seqL`)**. -/
theorem relTree_square_seqL {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {a b c d : α} (hab : t.relTree a b = some .seqL) (had : t.relTree a d = some .seqL)
    (hcd : t.relTree c d = some .seqL) :
    t.relTree a c = some .seqL ∨ t.relTree b c = some .seqL ∨ t.relTree b d = some .seqL ∨
    t.relTree c a = some .seqL ∨ t.relTree c b = some .seqL ∨ t.relTree d b = some .seqL := by
  induction t with
  | leaf _ => simp [relTree] at hab
  | bin conn l r ihl ihr =>
      have hnd' := noDup_bin_iff.mp hnd
      obtain ⟨ha, hb, _⟩ := mem_of_relTree_eq_some hab; obtain ⟨hcM, hd, _⟩ := mem_of_relTree_eq_some hcd
      rw [leaves, List.mem_append] at ha hb hcM hd
      have no_rl : ∀ {u v}, u ∈ r.leaves → v ∈ l.leaves → (NNFTree.bin conn l r).relTree u v = some .seqL → False :=
        fun hu hv hEq => by rw [relTree_bin_rl conn hnd hu hv] at hEq; cases conn <;> simp [RelKind.ofConn] at hEq
      have seq_lr : ∀ {u v}, u ∈ l.leaves → v ∈ r.leaves →
          (NNFTree.bin conn l r).relTree u v = some .seqL → conn = .seq := fun hu hv hEq => by
        rw [relTree_bin_lr conn hnd hu hv] at hEq; cases conn <;> simp [RelKind.ofConn] at hEq; rfl
      have mk_seq : ∀ {u v}, conn = .seq → u ∈ l.leaves → v ∈ r.leaves →
          (NNFTree.bin conn l r).relTree u v = some .seqL :=
        fun hc hu hv => by subst hc; rw [relTree_bin_lr .seq hnd hu hv]; rfl
      rcases ha with hal | har <;> rcases hb with hbl | hbr <;>
        rcases hcM with hcl | hcr <;> rcases hd with hdl | hdr
      · rw [relTree_bin_ll conn l r hal hbl] at hab; rw [relTree_bin_ll conn l r hal hdl] at had
        rw [relTree_bin_ll conn l r hcl hdl] at hcd
        rw [relTree_bin_ll conn l r hal hcl, relTree_bin_ll conn l r hbl hcl, relTree_bin_ll conn l r hbl hdl,
          relTree_bin_ll conn l r hcl hal, relTree_bin_ll conn l r hcl hbl, relTree_bin_ll conn l r hdl hbl]
        exact ihl hnd'.1 hab had hcd
      · exact .inr (.inr (.inl (mk_seq (seq_lr hal hdr had) hbl hdr)))
      · exact False.elim (no_rl hcr hdl hcd)
      · exact .inl (mk_seq (seq_lr hal hdr had) hal hcr)
      · exact .inr (.inr (.inr (.inr (.inl (mk_seq (seq_lr hal hbr hab) hcl hbr)))))
      · exact .inr (.inr (.inr (.inr (.inl (mk_seq (seq_lr hal hdr had) hcl hbr)))))
      · exact .inl (mk_seq (seq_lr hal hbr hab) hal hcr)
      · exact .inl (mk_seq (seq_lr hal hbr hab) hal hcr)
      all_goals first
        | exact False.elim (no_rl har hbl hab)
        | exact False.elim (no_rl har hdl had)
        | exact .inr (.inr (.inr (.inl (mk_seq (seq_lr hcl hdr hcd) hcl har))))
        | (rw [relTree_bin_rr conn hnd har hbr] at hab; rw [relTree_bin_rr conn hnd har hdr] at had
           rw [relTree_bin_rr conn hnd hcr hdr] at hcd
           rw [relTree_bin_rr conn hnd har hcr, relTree_bin_rr conn hnd hbr hcr, relTree_bin_rr conn hnd hbr hdr,
             relTree_bin_rr conn hnd hcr har, relTree_bin_rr conn hnd hcr hbr, relTree_bin_rr conn hnd hdr hbr]
           exact ihr hnd'.2.1 hab had hcd)
/-- **Corollary 5.3 (1): Inverse square property for `↓` (`par`)**. -/
theorem relTree_inv_square_par {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {a b c d : α} (hnab : t.relTree a b ≠ some .par) (hnad : t.relTree a d ≠ some .par)
    (hncd : t.relTree c d ≠ some .par) (hac : t.relTree a c = some .par)
    (hbd : t.relTree b d = some .par) : t.relTree b c ≠ some .par := fun hbc => by
  exact (relTree_square_par hnd (by simpa [RelKind.flip] using relTree_flip_eq hnd hac)
    (by simpa [RelKind.flip] using relTree_flip_eq hnd hbc)
    (by simpa [RelKind.flip] using relTree_flip_eq hnd hbd)).elim hncd fun h => h.elim hnad hnab
/-- **Corollary 5.3 (2): Inverse square property for `↑` (`copar`)**. -/
theorem relTree_inv_square_copar {α : Type} [DecidableEq α] {t : NNFTree α} (hnd : t.NoDup)
    {a b c d : α} (hnab : t.relTree a b ≠ some .copar) (hnad : t.relTree a d ≠ some .copar)
    (hncd : t.relTree c d ≠ some .copar) (hac : t.relTree a c = some .copar)
    (hbd : t.relTree b d = some .copar) : t.relTree b c ≠ some .copar := fun hbc => by
  exact (relTree_square_copar hnd (by simpa [RelKind.flip] using relTree_flip_eq hnd hac)
    (by simpa [RelKind.flip] using relTree_flip_eq hnd hbc)
    (by simpa [RelKind.flip] using relTree_flip_eq hnd hbd)).elim hncd fun h => h.elim hnad hnab
/-- **Proposition 5.1 (Homogeneity)** for any context `ctx` and non-unit `NNFTree` `r`. -/
theorem relTree_fill_homog {α : Type} [DecidableEq α] (dualLeaf : α → α) (ctx : RawCtx α) (r : NNFTree α)
    {t : NNFTree α} (ht : ofRaw dualLeaf (ctx.fill r.toRaw) = some t) (hnd : t.NoDup)
    {a b c : α} (ha : a ∈ t.leaves) (ha_out : a ∉ r.leaves)
    (hb : b ∈ r.leaves) (hc : c ∈ r.leaves) : t.relTree a b = t.relTree a c := by
  induction ctx generalizing t with
  | hole => simp only [RawCtx.fill, ofRaw_toRaw] at ht; cases ht; exact absurd ha ha_out
  | connL conn ctx' rhs ih =>
      obtain ⟨tL, hL, hsub⟩ := ofRaw_fill_nonempty dualLeaf ctx' r; dsimp only [RawCtx.fill, ofRaw, normOfRaw] at ht
      change combineOpt conn (ofRaw dualLeaf (ctx'.fill r.toRaw)) (normOfRaw dualLeaf true rhs) = some t at ht
      rw [hL] at ht; cases hR : normOfRaw dualLeaf true rhs with
      | none => rw [hR] at ht; cases ht; exact ih hL hnd ha
      | some tR =>
          rw [hR] at ht; cases ht; have hnd' := noDup_bin_iff.mp hnd; rw [leaves, List.mem_append] at ha
          rcases ha with hal | har
          · rw [relTree_bin_ll conn tL tR hal (hsub b hb), relTree_bin_ll conn tL tR hal (hsub c hc)]
            exact ih hL hnd'.1 hal
          · rw [relTree_bin_rl conn hnd har (hsub b hb), relTree_bin_rl conn hnd har (hsub c hc)]
  | connR conn lhs ctx' ih =>
      obtain ⟨tR, hR, hsub⟩ := ofRaw_fill_nonempty dualLeaf ctx' r; dsimp only [RawCtx.fill, ofRaw, normOfRaw] at ht
      change combineOpt conn (normOfRaw dualLeaf true lhs) (ofRaw dualLeaf (ctx'.fill r.toRaw)) = some t at ht
      rw [hR] at ht; cases hL : normOfRaw dualLeaf true lhs with
      | none => rw [hL] at ht; cases ht; exact ih hR hnd ha
      | some tL =>
          rw [hL] at ht; cases ht; have hnd' := noDup_bin_iff.mp hnd; rw [leaves, List.mem_append] at ha
          rcases ha with hal | har
          · rw [relTree_bin_lr conn hnd hal (hsub b hb), relTree_bin_lr conn hnd hal (hsub c hc)]
          · rw [relTree_bin_rr conn hnd har (hsub b hb), relTree_bin_rr conn hnd har (hsub c hc)]
            exact ih hR hnd'.2.1 har
/-- `mapLeaves` along an injective function on `t.leaves` of a `NoDup` tree preserves `relTree`. -/
theorem relTree_mapLeaves_of_nodup {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    {t : NNFTree α} (hnd : t.NoDup) (hinj : ∀ x ∈ t.leaves, ∀ y ∈ t.leaves, f x = f y → x = y)
    {x y : α} (hx : x ∈ t.leaves) (hy : y ∈ t.leaves) : (t.mapLeaves f).relTree (f x) (f y) = t.relTree x y := by
  induction t with
  | leaf _ => rfl
  | bin c l r ihl ihr =>
      have hnd' := noDup_bin_iff.mp hnd
      have hinjL : ∀ u ∈ l.leaves, ∀ v ∈ l.leaves, f u = f v → u = v := fun u hu v hv =>
        hinj u (List.mem_append_left _ hu) v (List.mem_append_left _ hv)
      have hinjR : ∀ u ∈ r.leaves, ∀ v ∈ r.leaves, f u = f v → u = v := fun u hu v hv =>
        hinj u (List.mem_append_right _ hu) v (List.mem_append_right _ hv)
      have hndMap : (NNFTree.bin c (l.mapLeaves f) (r.mapLeaves f)).NoDup :=
        noDup_bin_iff.mpr ⟨by rw [NoDup, leaves_mapLeaves]; exact nodup_map_on hinjL hnd'.1,
          by rw [NoDup, leaves_mapLeaves]; exact nodup_map_on hinjR hnd'.2.1, fun u hu v hv heq => by
            rw [leaves_mapLeaves, List.mem_map] at hu hv; obtain ⟨a, ha, rfl⟩ := hu; obtain ⟨b, hb, rfl⟩ := hv
            exact absurd (hinj a (List.mem_append_left _ ha) b (List.mem_append_right _ hb) heq) (hnd'.2.2 a ha b hb)⟩
      have mL : ∀ {u}, u ∈ l.leaves → f u ∈ (l.mapLeaves f).leaves := fun hu =>
        leaves_mapLeaves f l ▸ List.mem_map.mpr ⟨_, hu, rfl⟩
      have mR : ∀ {u}, u ∈ r.leaves → f u ∈ (r.mapLeaves f).leaves := fun hu =>
        leaves_mapLeaves f r ▸ List.mem_map.mpr ⟨_, hu, rfl⟩
      rw [leaves, List.mem_append] at hx hy; dsimp only [mapLeaves]
      rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
      · rw [relTree_bin_ll c _ _ (mL hxl) (mL hyl), relTree_bin_ll c l r hxl hyl]; exact ihl hnd'.1 hinjL hxl hyl
      · rw [relTree_bin_lr c hndMap (mL hxl) (mR hyr), relTree_bin_lr c hnd hxl hyr]
      · rw [relTree_bin_rl c hndMap (mR hxr) (mL hyl), relTree_bin_rl c hnd hxr hyl]
      · rw [relTree_bin_rr c hndMap (mR hxr) (mR hyr), relTree_bin_rr c hnd hxr hyr]; exact ihr hnd'.2.1 hinjR hxr hyr
private theorem relTree_assoc {α : Type} [DecidableEq α] (c : Conn) (a b d : NNFTree α)
    (hnd : (NNFTree.bin c (NNFTree.bin c a b) d).NoDup) (x y : α) :
    (NNFTree.bin c (NNFTree.bin c a b) d).relTree x y = (NNFTree.bin c a (NNFTree.bin c b d)).relTree x y := by
  have h1 := noDup_bin_iff.mp hnd; have hAB' := noDup_bin_iff.mp h1.1
  have hBD : (NNFTree.bin c b d).NoDup :=
    noDup_bin_iff.mpr ⟨hAB'.2.1, h1.2.1, fun u hu v hv => h1.2.2 u (List.mem_append.mpr (.inr hu)) v hv⟩
  have h2 : (NNFTree.bin c a (NNFTree.bin c b d)).NoDup := noDup_bin_iff.mpr ⟨hAB'.1, hBD, fun u hu v hv =>
    (List.mem_append.mp (by rw [leaves] at hv; exact hv)).elim
      (hAB'.2.2 u hu v) (h1.2.2 u (List.mem_append.mpr (.inl hu)) v)⟩
  by_cases hx : x ∈ (NNFTree.bin c (NNFTree.bin c a b) d).leaves
  · by_cases hy : y ∈ (NNFTree.bin c (NNFTree.bin c a b) d).leaves
    · simp only [leaves, List.mem_append] at hx hy
      rcases hx with (hxa | hxb) | hxd <;> rcases hy with (hya | hyb) | hyd
      · rw [relTree_bin_ll c _ d (List.mem_append_left _ hxa) (List.mem_append_left _ hya),
          relTree_bin_ll c a b hxa hya, relTree_bin_ll c a _ hxa hya]
      · rw [relTree_bin_ll c _ d (List.mem_append_left _ hxa) (List.mem_append_right _ hyb),
          relTree_bin_lr c h1.1 hxa hyb, relTree_bin_lr c h2 hxa (List.mem_append_left _ hyb)]
      · rw [relTree_bin_lr c hnd (List.mem_append_left _ hxa) hyd,
          relTree_bin_lr c h2 hxa (List.mem_append_right _ hyd)]
      · rw [relTree_bin_ll c _ d (List.mem_append_right _ hxb) (List.mem_append_left _ hya),
          relTree_bin_rl c h1.1 hxb hya, relTree_bin_rl c h2 (List.mem_append_left _ hxb) hya]
      · rw [relTree_bin_ll c _ d (List.mem_append_right _ hxb) (List.mem_append_right _ hyb),
          relTree_bin_rr c h1.1 hxb hyb, relTree_bin_rr c h2 (List.mem_append_left _ hxb) (List.mem_append_left _ hyb),
          relTree_bin_ll c b d hxb hyb]
      · rw [relTree_bin_lr c hnd (List.mem_append_right _ hxb) hyd,
          relTree_bin_rr c h2 (List.mem_append_left _ hxb) (List.mem_append_right _ hyd), relTree_bin_lr c hBD hxb hyd]
      · rw [relTree_bin_rl c hnd hxd (List.mem_append_left _ hya),
          relTree_bin_rl c h2 (List.mem_append_right _ hxd) hya]
      · rw [relTree_bin_rl c hnd hxd (List.mem_append_right _ hyb),
          relTree_bin_rr c h2 (List.mem_append_right _ hxd) (List.mem_append_left _ hyb), relTree_bin_rl c hBD hxd hyb]
      · rw [relTree_bin_rr c hnd hxd hyd, relTree_bin_rr c h2 (List.mem_append_right _ hxd)
          (List.mem_append_right _ hyd), relTree_bin_rr c hBD hxd hyd]
    · have hy2 : y ∉ (NNFTree.bin c a (NNFTree.bin c b d)).leaves := by
        simp only [leaves, List.mem_append, not_or] at hy ⊢; exact ⟨hy.1.1, hy.1.2, hy.2⟩
      rw [relTree_eq_none_of_not_mem _ (.inr hy), relTree_eq_none_of_not_mem _ (.inr hy2)]
  · have hx2 : x ∉ (NNFTree.bin c a (NNFTree.bin c b d)).leaves := by
      simp only [leaves, List.mem_append, not_or] at hx ⊢; exact ⟨hx.1.1, hx.1.2, hx.2⟩
    rw [relTree_eq_none_of_not_mem _ (.inl hx), relTree_eq_none_of_not_mem _ (.inl hx2)]
private theorem relTree_comm {α : Type} [DecidableEq α] {c : Conn} (hc : c ≠ .seq)
    (a b : NNFTree α) (hnd : (NNFTree.bin c a b).NoDup) (x y : α) :
    (NNFTree.bin c a b).relTree x y = (NNFTree.bin c b a).relTree x y := by
  have h1 := noDup_bin_iff.mp hnd
  have h2 : (NNFTree.bin c b a).NoDup :=
    noDup_bin_iff.mpr ⟨h1.2.1, h1.1, fun u hu v hv heq => h1.2.2 v hv u hu heq.symm⟩
  by_cases hm : x ∈ (NNFTree.bin c a b).leaves ∧ y ∈ (NNFTree.bin c a b).leaves
  · have hx := hm.1; have hy := hm.2; simp only [leaves, List.mem_append] at hx hy
    rcases hx with hxa | hxb <;> rcases hy with hya | hyb
    · rw [relTree_bin_ll c a b hxa hya, relTree_bin_rr c h2 hxa hya]
    · rw [relTree_bin_lr c hnd hxa hyb, relTree_bin_rl c h2 hxa hyb]; cases c <;> first | rfl | exact absurd rfl hc
    · rw [relTree_bin_rl c hnd hxb hya, relTree_bin_lr c h2 hxb hya]; cases c <;> first | rfl | exact absurd rfl hc
    · rw [relTree_bin_rr c hnd hxb hyb, relTree_bin_ll c b a hxb hyb]
  · have o1 : x ∉ (NNFTree.bin c a b).leaves ∨ y ∉ (NNFTree.bin c a b).leaves :=
      if hx : x ∈ (NNFTree.bin c a b).leaves then .inr fun hy => hm ⟨hx, hy⟩ else .inl hx
    have hSwap : ∀ z, z ∈ (NNFTree.bin c b a).leaves → z ∈ (NNFTree.bin c a b).leaves := fun z h => by
      simp only [leaves, List.mem_append] at h ⊢; exact h.elim .inr .inl
    rw [relTree_eq_none_of_not_mem _ o1,
      relTree_eq_none_of_not_mem _ (o1.elim (fun hx => .inl fun m => hx (hSwap _ m))
        (fun hy => .inr fun m => hy (hSwap _ m)))]
private theorem normOfRaw_none_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {q : Bool} {a b : RawTree α}
    (hab : RawEquiv dualLeaf a b) (ha : normOfRaw dualLeaf q a = none) : normOfRaw dualLeaf q b = none := by
  cases hb : normOfRaw dualLeaf q b with
  | none => rfl
  | some tb =>
      exfalso; obtain ⟨z, hz⟩ := tb.exists_mem_leaves
      have hp := mem_leaves_iff_countLeaf_pos.mp hz; have hc := normCount_equiv (p := q) hInv hab z
      dsimp only [normCount] at hc; rw [ha, hb] at hc; dsimp only at hc; omega
private theorem nodup_of_norm_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {q : Bool} {a b : RawTree α} (hab : RawEquiv dualLeaf a b)
    {ta tb : NNFTree α} (ha : normOfRaw dualLeaf q a = some ta) (hb : normOfRaw dualLeaf q b = some tb)
    (hta : ta.NoDup) : tb.NoDup := by
  rw [NoDup, nodup_iff_count_le_one]; intro z
  have hc := normCount_equiv (p := q) hInv hab z; dsimp only [normCount] at hc; rw [ha, hb] at hc; dsimp only at hc
  rw [← countLeaf_eq_count, ← hc, countLeaf_eq_count]; exact (nodup_iff_count_le_one _).mp hta z
private theorem relOpt_combineOpt_cong {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {q : Bool} {u₁ u₂ v₁ v₂ : RawTree α} (cu : Conn)
    (hu : RawEquiv dualLeaf u₁ u₂) (hv : RawEquiv dualLeaf v₁ v₂) (x y : α)
    (ihu : (match normOfRaw dualLeaf q u₁ with | none => True | some w => w.NoDup) →
      relOpt (normOfRaw dualLeaf q u₁) x y = relOpt (normOfRaw dualLeaf q u₂) x y)
    (ihv : (match normOfRaw dualLeaf q v₁ with | none => True | some w => w.NoDup) →
      relOpt (normOfRaw dualLeaf q v₁) x y = relOpt (normOfRaw dualLeaf q v₂) x y)
    (hnd0 : match combineOpt cu (normOfRaw dualLeaf q u₁) (normOfRaw dualLeaf q v₁) with
      | none => True | some w => w.NoDup) :
    relOpt (combineOpt cu (normOfRaw dualLeaf q u₁) (normOfRaw dualLeaf q v₁)) x y =
    relOpt (combineOpt cu (normOfRaw dualLeaf q u₂) (normOfRaw dualLeaf q v₂)) x y := by
  cases hu₁ : normOfRaw dualLeaf q u₁ with
  | none =>
      rw [normOfRaw_none_equiv hInv hu hu₁]; rw [hu₁] at hnd0; dsimp only [combineOpt] at hnd0 ⊢; exact ihv hnd0
  | some tu₁ => cases hu₂ : normOfRaw dualLeaf q u₂ with
    | none => exact absurd (normOfRaw_none_equiv hInv (.symm hu) hu₂) (by rw [hu₁]; simp)
    | some tu₂ => cases hv₁ : normOfRaw dualLeaf q v₁ with
      | none =>
          rw [normOfRaw_none_equiv hInv hv hv₁]; dsimp only [combineOpt]
          have h := ihu (by simpa [hu₁, hv₁, combineOpt] using hnd0); simpa [relOpt, hu₁, hu₂] using h
      | some tv₁ => cases hv₂ : normOfRaw dualLeaf q v₂ with
        | none => exact absurd (normOfRaw_none_equiv hInv (.symm hv) hv₂) (by rw [hv₁]; simp)
        | some tv₂ =>
            dsimp only [combineOpt, relOpt]
            have hnd1' : (NNFTree.bin cu tu₁ tv₁).NoDup := by simpa [combineOpt, hu₁, hv₁] using hnd0
            have hnd1'' := noDup_bin_iff.mp hnd1'
            have hnd2' : (NNFTree.bin cu tu₂ tv₂).NoDup := noDup_bin_iff.mpr
              ⟨nodup_of_norm_equiv hInv hu hu₁ hu₂ hnd1''.1, nodup_of_norm_equiv hInv hv hv₁ hv₂ hnd1''.2.1,
                fun a ha b hb heq => hnd1''.2.2 a ((mem_norm_equiv hInv hu hu₁ hu₂ a).mpr ha)
                  b ((mem_norm_equiv hInv hv hv₁ hv₂ b).mpr hb) heq⟩
            have mx := mem_norm_equiv hInv hu hu₁ hu₂ x; have my := mem_norm_equiv hInv hu hu₁ hu₂ y
            have nx := mem_norm_equiv hInv hv hv₁ hv₂ x; have ny := mem_norm_equiv hInv hv hv₁ hv₂ y
            have hSub : ∀ z, z ∈ (NNFTree.bin cu tu₁ tv₁).leaves ↔ z ∈ (NNFTree.bin cu tu₂ tv₂).leaves := fun z => by
              simp only [leaves, List.mem_append, mem_norm_equiv hInv hu hu₁ hu₂ z, mem_norm_equiv hInv hv hv₁ hv₂ z]
            by_cases hm : x ∈ (NNFTree.bin cu tu₁ tv₁).leaves ∧ y ∈ (NNFTree.bin cu tu₁ tv₁).leaves
            · simp only [leaves, List.mem_append] at hm
              rcases hm.1 with hxu | hxv <;> rcases hm.2 with hyu | hyv
              · rw [relTree_bin_ll cu tu₁ tv₁ hxu hyu, relTree_bin_ll cu tu₂ tv₂ (mx.mp hxu) (my.mp hyu)]
                have h := ihu (by rw [hu₁]; exact hnd1''.1); simpa [relOpt, hu₁, hu₂] using h
              · rw [relTree_bin_lr cu hnd1' hxu hyv, relTree_bin_lr cu hnd2' (mx.mp hxu) (ny.mp hyv)]
              · rw [relTree_bin_rl cu hnd1' hxv hyu, relTree_bin_rl cu hnd2' (nx.mp hxv) (my.mp hyu)]
              · rw [relTree_bin_rr cu hnd1' hxv hyv, relTree_bin_rr cu hnd2' (nx.mp hxv) (ny.mp hyv)]
                have h := ihv (by rw [hv₁]; exact hnd1''.2.1); simpa [relOpt, hv₁, hv₂] using h
            · have out1 : x ∉ (NNFTree.bin cu tu₁ tv₁).leaves ∨ y ∉ (NNFTree.bin cu tu₁ tv₁).leaves :=
                if hx : x ∈ (NNFTree.bin cu tu₁ tv₁).leaves then .inr fun hy => hm ⟨hx, hy⟩ else .inl hx
              rw [relTree_eq_none_of_not_mem _ out1, relTree_eq_none_of_not_mem _
                (out1.elim (fun hx => .inl fun h => hx ((hSub x).mpr h))
                  (fun hy => .inr fun h => hy ((hSub y).mpr h)))]
private theorem relOpt_assoc {α : Type} [DecidableEq α] (c : Conn) (a b d : Option (NNFTree α))
    (hnd : match combineOpt c (combineOpt c a b) d with | none => True | some t => t.NoDup) (x y : α) :
    relOpt (combineOpt c (combineOpt c a b) d) x y = relOpt (combineOpt c a (combineOpt c b d)) x y := by
  cases a <;> cases b <;> cases d <;> try rfl
  exact relTree_assoc c _ _ _ hnd x y
private theorem relOpt_comm {α : Type} [DecidableEq α] {c : Conn} (hc : c ≠ .seq)
    (a b : Option (NNFTree α)) (hnd : match combineOpt c a b with | none => True | some t => t.NoDup) (x y : α) :
    relOpt (combineOpt c a b) x y = relOpt (combineOpt c b a) x y := by
  cases a <;> cases b <;> try rfl
  exact relTree_comm hc _ _ hnd x y
/-- Figure 1 equivalence `RawEquiv` preserves `relOpt` at every polarity when `NoDup` holds. -/
theorem relOpt_norm_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {p : Bool} {s t : RawTree α} (h : RawEquiv dualLeaf s t)
    (hnd : match normOfRaw dualLeaf p s with | none => True | some w => w.NoDup) (x y : α) :
    relOpt (normOfRaw dualLeaf p s) x y = relOpt (normOfRaw dualLeaf p t) x y := by
  induction h generalizing p with
  | refl _ => rfl
  | symm h' ih => exact (ih (p := p) (noDup_norm_equiv hInv (.symm h') hnd)).symm
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ (p := p) hnd).trans (ih₂ (p := p) (noDup_norm_equiv hInv h₁ hnd))
  | assoc _ _ _ _ => cases p <;> exact relOpt_assoc _ _ _ _ hnd x y
  | commPar _ _ | commCopar _ _ => cases p <;> exact relOpt_comm (by decide) _ _ hnd x y
  | unitL _ _ => cases p <;> dsimp only [normOfRaw] <;> cases normOfRaw _ _ _ <;> rfl
  | unitR _ a => cases p <;> dsimp only [normOfRaw] <;> cases normOfRaw _ _ a <;> rfl
  | negUnit | negNeg _ | negLeaf _ => cases p <;> rfl
  | negConn c _ _ => cases p <;> cases c <;> rfl
  | @congConn c _ _ _ _ hu hv ihl ihr =>
      cases p <;> exact relOpt_combineOpt_cong hInv (q := _) _ hu hv x y (ihl (p := _)) (ihr (p := _)) hnd
  | congNeg _ ih => exact ih (p := !p) hnd
/-- **Theorem 5.4 invariant direction:** `BVEquiv` / `RawEquiv` preserves `relRaw` identically. -/
theorem relRaw_equiv {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {s t : RawTree α} (h : RawEquiv dualLeaf s t)
    (hnd : NoDupRaw dualLeaf s) (x y : α) : relRaw dualLeaf s x y = relRaw dualLeaf t x y :=
  relOpt_norm_equiv hInv h hnd x y
end NNFTree

/-! ## Section 4: Flattened Canonical Trees (`CanonBV`), Depth, and Theorem 5.4 (Web Injectivity) -/

namespace CanonBV
/-- Multi-way flattened normal-form tree over leaf type `α` (non-unit). -/
inductive CanonBV (α : Type) where | leaf (x : α) | node (c : Conn) (cs : List (CanonBV α))
  deriving Repr
/-- Root connective of a `CanonBV`, or `none` if it is a single leaf. -/
def rootConn {α : Type} : CanonBV α → Option Conn | .leaf _ => none | .node c _ => some c
mutual
  /-- AST node count of a `CanonBV α`. -/
  def astSize {α : Type} : CanonBV α → Nat | .leaf _ => 1 | .node _ cs => 1 + listAstSize cs
  /-- Sum of `astSize` over a child list. -/
  def listAstSize {α : Type} : List (CanonBV α) → Nat | [] => 0 | c :: cs => astSize c + listAstSize cs
end
private theorem astSize_pos {α : Type} : ∀ t : CanonBV α, 1 ≤ astSize t
  | .leaf _ => Nat.le_refl 1 | .node _ _ => by dsimp only [astSize]; omega
/-- Every member of `cs` has strictly smaller `astSize` than `.node c cs`. -/
theorem mem_astSize_lt {α : Type} {c : Conn} {cs : List (CanonBV α)} {ch : CanonBV α}
    (h : ch ∈ cs) : astSize ch < astSize (.node c cs) := by
  dsimp only [astSize]
  have hle : astSize ch ≤ listAstSize cs := by
    induction cs with
    | nil => contradiction
    | cons _ _ ih =>
        rcases List.mem_cons.mp h with rfl | hds
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih hds) (Nat.le_add_left _ _)
  omega
mutual
  /-- Ordered list of leaves of a `CanonBV α`. -/
  def leaves {α : Type} : CanonBV α → List α | .leaf x => [x] | .node _ cs => listLeaves cs
  /-- Concatenated leaves of a child list. -/
  def listLeaves {α : Type} : List (CanonBV α) → List α | [] => [] | c :: cs => leaves c ++ listLeaves cs
end
/-- `listLeaves (xs ++ ys) = listLeaves xs ++ listLeaves ys`. -/
theorem listLeaves_append {α : Type} (xs ys : List (CanonBV α)) :
    listLeaves (xs ++ ys) = listLeaves xs ++ listLeaves ys := by
  induction xs with | nil => rfl | cons _ _ ih => simp [listLeaves, ih]
/-- Any child `ch ∈ cs` has `leaves ch ⊆ listLeaves cs`. -/
theorem mem_listLeaves_of_mem {α : Type} {cs : List (CanonBV α)} {ch : CanonBV α}
    (hch : ch ∈ cs) {x : α} (hx : x ∈ leaves ch) : x ∈ listLeaves cs := by
  induction cs with
  | nil => contradiction
  | cons _ _ ih =>
      exact (List.mem_cons.mp hch).elim (fun e => e ▸ List.mem_append_left _ hx)
        (fun hds => List.mem_append_right _ (ih hds))
/-- Every `x ∈ listLeaves cs` belongs to some child `ch ∈ cs`. -/
theorem exists_mem_of_mem_listLeaves {α : Type} {cs : List (CanonBV α)} {x : α}
    (hx : x ∈ listLeaves cs) : ∃ ch ∈ cs, x ∈ leaves ch := by
  induction cs with
  | nil => contradiction
  | cons d _ ih =>
      rw [listLeaves, List.mem_append] at hx
      exact hx.elim (fun hd => ⟨d, List.mem_cons_self, hd⟩)
        (fun hds => let ⟨ch, hch, hxch⟩ := ih hds; ⟨ch, List.mem_cons_of_mem _ hch, hxch⟩)
/-- If `(listLeaves cs).Nodup`, every child `ch ∈ cs` has `(leaves ch).Nodup`. -/
theorem nodup_child_of_listLeaves {α : Type} {cs : List (CanonBV α)}
    (hnd : (listLeaves cs).Nodup) {ch : CanonBV α} (hch : ch ∈ cs) : (leaves ch).Nodup := by
  induction cs with
  | nil => contradiction
  | cons _ _ ih =>
      dsimp only [listLeaves] at hnd; rw [List.nodup_append] at hnd
      exact (List.mem_cons.mp hch).elim (fun h => h ▸ hnd.1) (ih hnd.2.1)
mutual
  /-- Canonical flattened tree validity: every internal node has `≥ 2` children, no child has
  the same root connective, and all children are recursively valid. -/
  def Valid {α : Type} : CanonBV α → Prop | .leaf _ => True | .node c cs => 2 ≤ cs.length ∧ validList c cs
  /-- Child-list validity for parent connective `c`. -/
  def validList {α : Type} (c : Conn) : List (CanonBV α) → Prop
    | [] => True | ch :: cs => rootConn ch ≠ some c ∧ Valid ch ∧ validList c cs
end
/-- `validList c cs` unpacks cleanly to `∀ ch ∈ cs`. -/
theorem validList_iff {α : Type} (c : Conn) (cs : List (CanonBV α)) :
    validList c cs ↔ ∀ ch ∈ cs, rootConn ch ≠ some c ∧ Valid ch := by
  induction cs with
  | nil => simp [validList]
  | cons d _ ih =>
      dsimp only [validList]; rw [ih]
      exact ⟨fun ⟨a, b, r⟩ ch h => (List.mem_cons.mp h).elim (fun e => e ▸ ⟨a, b⟩) (r ch),
        fun h => ⟨(h d List.mem_cons_self).1, (h d List.mem_cons_self).2,
          fun ch hch => h ch (List.mem_cons_of_mem _ hch)⟩⟩
/-- Every valid `CanonBV α` has at least one leaf. -/
theorem exists_mem_leaves {α : Type} : ∀ t : CanonBV α, Valid t → ∃ x, x ∈ leaves t
  | .leaf x, _ => ⟨x, List.mem_cons_self⟩
  | .node _ [], hv => by simp [Valid] at hv
  | .node c (ch :: _), hv => by
      have hc := (validList_iff c (ch :: _)).mp hv.2 ch List.mem_cons_self
      obtain ⟨x, hx⟩ := exists_mem_leaves ch hc.2; exact ⟨x, mem_listLeaves_of_mem List.mem_cons_self hx⟩
termination_by t _ => astSize t
decreasing_by exact mem_astSize_lt List.mem_cons_self
private theorem mem_listLeaves_le {α : Type} {cs : List (CanonBV α)} {ch : CanonBV α}
    (hch : ch ∈ cs) : (leaves ch).length ≤ (listLeaves cs).length := by
  induction cs with
  | nil => contradiction
  | cons _ _ ih =>
      dsimp only [listLeaves]; rw [List.length_append]
      exact (List.mem_cons.mp hch).elim (fun e => e ▸ Nat.le_add_right _ _)
        (fun h => Nat.le_trans (ih h) (Nat.le_add_left _ _))
/-- For any child `ch ∈ cs` of a valid `.node c cs`, `(leaves ch).length < (leaves (.node c cs)).length`. -/
theorem length_leaves_child_lt {α : Type} {c : Conn} {cs : List (CanonBV α)}
    (hv : Valid (.node c cs)) {ch : CanonBV α} (hch : ch ∈ cs) :
    (leaves ch).length < (leaves (.node c cs)).length := by
  dsimp only [Valid] at hv
  match cs with
  | [] | [_] => simp at hv
  | d :: e :: fs =>
      have hVd := ((validList_iff c _).mp hv.2 d List.mem_cons_self).2
      have hVe := ((validList_iff c _).mp hv.2 e (List.mem_cons_of_mem _ List.mem_cons_self)).2
      obtain ⟨_, hxd⟩ := exists_mem_leaves d hVd; obtain ⟨_, hxe⟩ := exists_mem_leaves e hVe
      have hdPos := List.length_pos_of_mem hxd; have hePos := List.length_pos_of_mem hxe
      simp only [leaves, listLeaves, List.length_append]
      rcases List.mem_cons.mp hch with rfl | hmem
      · omega
      · have hle := mem_listLeaves_le hmem; simp only [listLeaves, List.length_append] at hle; omega
private theorem node_not_nodup_of_single_image {α : Type} {c : Conn} {cs : List (CanonBV α)}
    (hv : Valid (.node c cs)) (hnd : (leaves (.node c cs)).Nodup) {f : α → α} {y : α}
    (hMap : ∀ x ∈ leaves (.node c cs), f x = y)
    (hInj : ∀ a ∈ leaves (.node c cs), ∀ b ∈ leaves (.node c cs), f a = f b → a = b) : False := by
  have h0 : 0 < cs.length := by have := hv.1; omega
  have h1 : 1 < cs.length := by have := hv.1; omega
  obtain ⟨a, ha⟩ := exists_mem_leaves cs[0] ((validList_iff c cs).mp hv.2 cs[0] (List.getElem_mem h0)).2
  obtain ⟨b, hb⟩ := exists_mem_leaves cs[1] ((validList_iff c cs).mp hv.2 cs[1] (List.getElem_mem h1)).2
  have haT := mem_listLeaves_of_mem (List.getElem_mem h0) ha
  have hbT := mem_listLeaves_of_mem (List.getElem_mem h1) hb
  have hab := hInj a haT b hbT ((hMap a haT).trans (hMap b hbT).symm); subst hab
  match cs with
  | [] | [_] => simp at h1
  | _ :: _ :: _ =>
      dsimp only [leaves, listLeaves] at hnd; rw [List.nodup_append] at hnd
      exact hnd.2.2 a ha a (List.mem_append.mpr (.inl hb)) rfl
/-- If `(listLeaves cs).Nodup`, distinct indices in `cs` have disjoint leaf sets. -/
theorem child_disjoint_of_nodup {α : Type} {cs : List (CanonBV α)}
    (hnd : (listLeaves cs).Nodup) {i j : Nat} (hi : i < cs.length) (hj : j < cs.length)
    (hij : i ≠ j) {x : α} (hxi : x ∈ leaves cs[i]) (hxj : x ∈ leaves cs[j]) : False := by
  induction cs generalizing i j with
  | nil => simp at hi
  | cons _ _ ih =>
      dsimp only [listLeaves] at hnd; rw [List.nodup_append] at hnd
      cases i <;> cases j
      · exact hij rfl
      · exact hnd.2.2 x hxi x (mem_listLeaves_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hxj) rfl
      · exact hnd.2.2 x hxj x (mem_listLeaves_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hxi) rfl
      · exact ih hnd.2.1 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (fun h => hij (congrArg Nat.succ h)) hxi hxj
mutual
  /-- Canonical tree depth (`leaf ↦ 0`, `node _ cs ↦ 1 + max child depth`), matching Tiu06
  Definition 2.3 / Definition 6.3. -/
  def depth {α : Type} : CanonBV α → Nat | .leaf _ => 0 | .node _ cs => 1 + listDepth cs
  /-- Max depth over a child list. -/
  def listDepth {α : Type} : List (CanonBV α) → Nat | [] => 0 | c :: cs => max (depth c) (listDepth cs)
end
/-- Every child `ch ∈ cs` satisfies `depth ch + 1 ≤ depth (.node c cs)`. -/
theorem child_depth_lt {α : Type} {c : Conn} {cs : List (CanonBV α)} {ch : CanonBV α}
    (h : ch ∈ cs) : depth ch + 1 ≤ depth (.node c cs) := by
  dsimp only [depth]
  have hle : depth ch ≤ listDepth cs := by
    induction cs with
    | nil => contradiction
    | cons _ _ ih =>
        exact (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_max_left _ _)
          (fun hds => Nat.le_trans (ih hds) (Nat.le_max_right _ _))
  omega
mutual
  /-- Convert a `CanonBV α` into `RawTree α`. -/
  def toRaw {α : Type} : CanonBV α → RawTree α | .leaf x => .leaf x | .node c cs => listToRaw c cs
  /-- Right-associated fold of a child list into `RawTree α`. -/
  def listToRaw {α : Type} (c : Conn) : List (CanonBV α) → RawTree α
    | [] => .unit | [ch] => toRaw ch | ch :: d :: ds => .conn c (toRaw ch) (listToRaw c (d :: ds))
end
/-- `listToRaw c` commutes with `List.Perm` modulo `RawEquiv` when `c ≠ .seq`. -/
theorem rawEquiv_listToRaw_perm {α : Type} {dualLeaf : α → α} {c : Conn} (hc : c ≠ .seq)
    {xs ys : List (CanonBV α)} (hp : List.Perm xs ys) : RawEquiv dualLeaf (listToRaw c xs) (listToRaw c ys) := by
  induction hp with
  | nil => exact .refl _
  | @cons x l₁ l₂ hpl ih =>
      cases l₁ <;> cases l₂
      · exact .refl _
      · exact False.elim (by have he := List.Perm.length_eq hpl; cases he)
      · exact False.elim (by have he := List.Perm.length_eq hpl; cases he)
      · exact .congConn (.refl _) ih
  | @swap x y l => cases l with
    | nil => exact RawEquiv.commOf hc _ _
    | cons h t =>
        dsimp only [listToRaw]
        exact .trans (.symm (.assoc c (toRaw y) (toRaw x) (listToRaw c (h :: t))))
          (.trans (.congConn (RawEquiv.commOf hc (toRaw y) (toRaw x)) (.refl _))
            (.assoc c (toRaw x) (toRaw y) (listToRaw c (h :: t))))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
/-- Elementwise `RawEquiv` on child lists implies `RawEquiv` on `listToRaw c`. -/
theorem rawEquiv_listToRaw_map {α β : Type} {dualLeaf : β → β} (c : Conn) (f : α → β) :
    ∀ {xs : List (CanonBV α)} {ys : List (CanonBV β)}, xs.length = ys.length →
      (∀ i (hi : i < xs.length) (hj : i < ys.length),
        RawEquiv dualLeaf ((toRaw xs[i]).mapLeaves f) (toRaw ys[i])) →
      RawEquiv dualLeaf ((listToRaw c xs).mapLeaves f) (listToRaw c ys)
  | [], [], _, _ => .refl _ | [_], [_], _, h => h 0 (by simp) (by simp)
  | _ :: _ :: _, _ :: _ :: _, hlen, h => by
      dsimp only [listToRaw, RawTree.mapLeaves]
      exact .congConn (h 0 (by simp) (by simp))
        (rawEquiv_listToRaw_map c f (Nat.succ_inj.mp hlen) fun i hi hj =>
          h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj))
mutual
  /-- Flatten an `NNFTree α` into a valid `CanonBV α`. -/
  def ofNNF {α : Type} : NNFTree α → CanonBV α
    | .leaf x => .leaf x | .bin c l r => .node c (flattenKids c l ++ flattenKids c r)
  /-- Flatten associative children of connective `c`. -/
  def flattenKids {α : Type} (c : Conn) : NNFTree α → List (CanonBV α)
    | .leaf x => [.leaf x]
    | .bin c' l r => if c' = c then flattenKids c l ++ flattenKids c r else [ofNNF (.bin c' l r)]
end
private theorem ofNNF_valid_all {α : Type} (t : NNFTree α) :
    Valid (ofNNF t) ∧ (∀ c, 1 ≤ (flattenKids c t).length ∧ ∀ ch ∈ flattenKids c t, rootConn ch ≠ some c ∧ Valid ch) ∧
    leaves (ofNNF t) = t.leaves ∧ (∀ c, listLeaves (flattenKids c t) = t.leaves) := by
  induction t with
  | leaf x =>
      exact ⟨by simp [ofNNF, Valid], fun c => ⟨by simp [flattenKids], fun ch hch => by
          simp only [flattenKids, List.mem_singleton] at hch; subst hch; exact ⟨by simp [rootConn], trivial⟩⟩,
        by simp [ofNNF, leaves, NNFTree.leaves], fun c => by simp [flattenKids, listLeaves, leaves, NNFTree.leaves]⟩
  | bin c' l r ihl ihr =>
      have hKL := ihl.2.1 c'; have hKR := ihr.2.1 c'
      have hNode : Valid (ofNNF (.bin c' l r)) := by
        simp only [ofNNF, Valid]
        exact ⟨by rw [List.length_append]; have := hKL.1; omega,
          (validList_iff _ _).mpr fun ch h => (List.mem_append.mp h).elim (hKL.2 ch) (hKR.2 ch)⟩
      have hLNode : leaves (ofNNF (.bin c' l r)) = (NNFTree.bin c' l r).leaves := by
        simp only [ofNNF, leaves, listLeaves_append, NNFTree.leaves, ihl.2.2.2 c', ihr.2.2.2 c']
      refine ⟨hNode, fun c => ?_, hLNode, fun c => ?_⟩
      · simp only [flattenKids]; by_cases hc : c' = c
        · subst hc; simp only [↓reduceIte, List.length_append]
          exact ⟨by have := hKL.1; omega, fun ch h => (List.mem_append.mp h).elim (hKL.2 ch) (hKR.2 ch)⟩
        · simp only [hc, ↓reduceIte, List.length_singleton, List.mem_singleton]
          exact ⟨Nat.le_refl 1, fun ch h => h ▸ ⟨by simp [ofNNF, rootConn]; exact hc, hNode⟩⟩
      · simp only [flattenKids]; by_cases hc : c' = c
        · subst hc; simp only [↓reduceIte, listLeaves_append, ihl.2.2.2 c', ihr.2.2.2 c', NNFTree.leaves]
        · simp only [hc, ↓reduceIte, listLeaves, List.append_nil]; exact hLNode
/-- Every `ofNNF t` satisfies `Valid`. -/
theorem ofNNF_valid {α : Type} (t : NNFTree α) : Valid (ofNNF t) := (ofNNF_valid_all t).1
/-- `leaves (ofNNF t) = t.leaves`. -/
@[simp] theorem leaves_ofNNF {α : Type} (t : NNFTree α) : leaves (ofNNF t) = t.leaves := (ofNNF_valid_all t).2.2.1
/-- `listToRaw c (xs ++ ys)` is `RawEquiv` to `.conn c (listToRaw c xs) (listToRaw c ys)`. -/
theorem rawEquiv_listToRaw_append {α : Type} (dualLeaf : α → α) (c : Conn) :
    ∀ {xs ys : List (CanonBV α)}, xs ≠ [] → ys ≠ [] →
      RawEquiv dualLeaf (listToRaw c (xs ++ ys)) (.conn c (listToRaw c xs) (listToRaw c ys))
  | [], _, hxs, _ => absurd rfl hxs | [_], _ :: _, _, _ => by simp [listToRaw]; exact .refl _
  | _ :: x' :: xs, y :: ys, _, hys => by
      have ih := rawEquiv_listToRaw_append dualLeaf c (xs := x' :: xs) (ys := y :: ys) (by simp) hys
      dsimp only [List.cons_append, listToRaw]; exact .trans (.congConn (.refl _) ih) (.symm (.assoc c _ _ _))
/-- `toRaw (ofNNF t)` is `RawEquiv` to `t.toRaw` for every `NNFTree α`. -/
theorem rawEquiv_toRaw_ofNNF {α : Type} (dualLeaf : α → α) :
    ∀ t : NNFTree α, RawEquiv dualLeaf (toRaw (ofNNF t)) t.toRaw := by
  have hMain : ∀ t : NNFTree α, RawEquiv dualLeaf (toRaw (ofNNF t)) t.toRaw ∧
      ∀ c, RawEquiv dualLeaf (listToRaw c (flattenKids c t)) t.toRaw := fun t => by
    induction t with
    | leaf x => exact ⟨by simp [ofNNF, toRaw, NNFTree.toRaw]; exact .refl _,
        fun _ => by simp [flattenKids, listToRaw, toRaw, NNFTree.toRaw]; exact .refl _⟩
    | bin c' l r ihl ihr =>
        have hneL : flattenKids c' l ≠ [] := fun h => by have := ((ofNNF_valid_all l).2.1 c').1; simp [h] at this
        have hneR : flattenKids c' r ≠ [] := fun h => by have := ((ofNNF_valid_all r).2.1 c').1; simp [h] at this
        have hNode : RawEquiv dualLeaf (toRaw (ofNNF (.bin c' l r))) (NNFTree.bin c' l r).toRaw := by
          simp only [ofNNF, toRaw, NNFTree.toRaw]
          exact .trans (rawEquiv_listToRaw_append dualLeaf c' hneL hneR) (.congConn (ihl.2 c') (ihr.2 c'))
        refine ⟨hNode, fun c => ?_⟩; simp only [flattenKids]; by_cases hc : c' = c
        · subst hc; simp only [↓reduceIte, NNFTree.toRaw]
          exact .trans (rawEquiv_listToRaw_append dualLeaf c' hneL hneR) (.congConn (ihl.2 c') (ihr.2 c'))
        · simp only [hc, ↓reduceIte, listToRaw]; exact hNode
  exact fun t => (hMain t).1
mutual
  /-- Structural relation between two leaves directly on a `CanonBV α`. -/
  def relCanon {α : Type} [DecidableEq α] : CanonBV α → α → α → Option RelKind
    | .leaf _, _, _ => none | .node c cs, x, y => relList c cs x y
  /-- Structural relation across a sibling list under connective `c`. -/
  def relList {α : Type} [DecidableEq α] (c : Conn) : List (CanonBV α) → α → α → Option RelKind
    | [], _, _ => none
    | ch :: cs, x, y =>
        if x ∈ leaves ch ∧ y ∈ leaves ch then relCanon ch x y
        else if x ∈ listLeaves cs ∧ y ∈ listLeaves cs then relList c cs x y
        else if x ∈ leaves ch ∧ y ∈ listLeaves cs then some (.ofConn c true)
        else if x ∈ listLeaves cs ∧ y ∈ leaves ch then some (.ofConn c false)
        else none
end
private theorem relCanon_not_mem_all {α : Type} [DecidableEq α] :
    (∀ (t : CanonBV α) (x y : α), x ∉ leaves t ∨ y ∉ leaves t → relCanon t x y = none) ∧
    (∀ (c : Conn) (cs : List (CanonBV α)) (x y : α),
      x ∉ listLeaves cs ∨ y ∉ listLeaves cs → relList c cs x y = none) := by
  have hMain : ∀ (n : Nat),
      (∀ (t : CanonBV α), astSize t ≤ n → ∀ x y, x ∉ leaves t ∨ y ∉ leaves t → relCanon t x y = none) ∧
      (∀ (cs : List (CanonBV α)), listAstSize cs ≤ n → ∀ c x y,
        x ∉ listLeaves cs ∨ y ∉ listLeaves cs → relList c cs x y = none) := fun n => by
    induction n with
    | zero => exact ⟨fun t ht => by cases t with | leaf _ => simp [relCanon] | node _ _ => simp [astSize] at ht,
        fun cs hcs => by cases cs with
          | nil => simp [relList] | cons h _ => dsimp only [listAstSize] at hcs; have := astSize_pos h; omega⟩
    | succ n ih =>
        refine ⟨fun t ht x y hxy => by
            cases t with | leaf _ => rfl | node c cs => exact ih.2 cs (by dsimp only [astSize] at ht; omega) c x y hxy,
          fun cs _ c x y hxy => by
            cases cs with
            | nil => rfl
            | cons d ds =>
                dsimp only [listLeaves] at hxy; simp only [List.mem_append] at hxy; dsimp only [relList]
                rcases hxy with hx | hy
                · simp [show x ∉ leaves d from fun m => hx (.inl m), show x ∉ listLeaves ds from fun m => hx (.inr m)]
                · simp [show y ∉ leaves d from fun m => hy (.inl m), show y ∉ listLeaves ds from fun m => hy (.inr m)]⟩
  exact ⟨fun t => (hMain (astSize t)).1 t (Nat.le_refl _), fun c cs => (hMain (listAstSize cs)).2 cs (Nat.le_refl _) c⟩
private theorem relList_cons_ll {α : Type} [DecidableEq α] (c : Conn) (d : CanonBV α)
    (ds : List (CanonBV α)) {x y : α} (hx : x ∈ leaves d) (hy : y ∈ leaves d) :
    relList c (d :: ds) x y = relCanon d x y := by dsimp only [relList]; simp only [hx, hy, and_self, ↓reduceIte]
private theorem relList_cons_rr {α : Type} [DecidableEq α] (c : Conn) {d : CanonBV α}
    {ds : List (CanonBV α)} (hnd : (listLeaves (d :: ds)).Nodup) {x y : α}
    (hx : x ∈ listLeaves ds) (hy : y ∈ listLeaves ds) : relList c (d :: ds) x y = relList c ds x y := by
  have hnd' := List.nodup_append.mp (by dsimp only [listLeaves] at hnd; exact hnd)
  have h1 : ¬(x ∈ leaves d ∧ y ∈ leaves d) := fun m => hnd'.2.2 x m.1 x hx rfl
  dsimp only [relList]; simp only [h1, ↓reduceIte]; simp only [hx, hy, and_self, ↓reduceIte]
private theorem relList_cons_lr {α : Type} [DecidableEq α] (c : Conn) {d : CanonBV α}
    {ds : List (CanonBV α)} (hnd : (listLeaves (d :: ds)).Nodup) {x y : α}
    (hx : x ∈ leaves d) (hy : y ∈ listLeaves ds) : relList c (d :: ds) x y = some (.ofConn c true) := by
  have hnd' := List.nodup_append.mp (by dsimp only [listLeaves] at hnd; exact hnd)
  have h1 : ¬(x ∈ leaves d ∧ y ∈ leaves d) := fun m => hnd'.2.2 y m.2 y hy rfl
  have h2 : ¬(x ∈ listLeaves ds ∧ y ∈ listLeaves ds) := fun m => hnd'.2.2 x hx x m.1 rfl
  dsimp only [relList]; simp only [h1, h2, ↓reduceIte]; simp only [hx, hy, and_self, ↓reduceIte]
private theorem relList_cons_rl {α : Type} [DecidableEq α] (c : Conn) {d : CanonBV α}
    {ds : List (CanonBV α)} (hnd : (listLeaves (d :: ds)).Nodup) {x y : α}
    (hx : x ∈ listLeaves ds) (hy : y ∈ leaves d) : relList c (d :: ds) x y = some (.ofConn c false) := by
  have hnd' := List.nodup_append.mp (by dsimp only [listLeaves] at hnd; exact hnd)
  have h1 : ¬(x ∈ leaves d ∧ y ∈ leaves d) := fun m => hnd'.2.2 x m.1 x hx rfl
  have h2 : ¬(x ∈ listLeaves ds ∧ y ∈ listLeaves ds) := fun m => hnd'.2.2 y hy y m.2 rfl
  have h3 : ¬(x ∈ leaves d ∧ y ∈ listLeaves ds) := fun m => hnd'.2.2 x m.1 x hx rfl
  dsimp only [relList]; simp only [h1, h2, h3, ↓reduceIte]; simp only [hx, hy, and_self, ↓reduceIte]
private theorem nodup_cons_append {α : Type} {d : CanonBV α} {rest ys : List (CanonBV α)}
    (hnd : (listLeaves ((d :: rest) ++ ys)).Nodup) :
    (listLeaves (d :: rest)).Nodup ∧ (listLeaves (rest ++ ys)).Nodup ∧ (listLeaves (d :: (rest ++ ys))).Nodup := by
  rw [List.cons_append] at hnd; have hnd' := List.nodup_append.mp (by dsimp only [listLeaves] at hnd; exact hnd)
  have hA := List.nodup_append.mp (by rw [← listLeaves_append]; exact hnd'.2.1)
  refine ⟨?_, hnd'.2.1, hnd⟩
  dsimp only [listLeaves]; rw [List.nodup_append]
  exact ⟨hnd'.1, hA.1, fun a ha b hb => hnd'.2.2 a ha b (listLeaves_append rest ys ▸ List.mem_append_left _ hb)⟩
private theorem relList_append_all {α : Type} [DecidableEq α] (c : Conn) :
    ∀ {xs ys : List (CanonBV α)}, (listLeaves (xs ++ ys)).Nodup →
      (∀ {x y : α}, x ∈ listLeaves xs → y ∈ listLeaves xs → relList c (xs ++ ys) x y = relList c xs x y) ∧
      (∀ {x y : α}, x ∈ listLeaves ys → y ∈ listLeaves ys → relList c (xs ++ ys) x y = relList c ys x y) ∧
      (∀ {x y : α}, x ∈ listLeaves xs → y ∈ listLeaves ys → relList c (xs ++ ys) x y = some (.ofConn c true)) ∧
      (∀ {x y : α}, x ∈ listLeaves ys → y ∈ listLeaves xs → relList c (xs ++ ys) x y = some (.ofConn c false))
  | [], _, _ => ⟨fun _ => by contradiction, fun _ _ => rfl, fun _ => by contradiction, fun _ _ => by contradiction⟩
  | d :: rest, ys, hnd => by
      obtain ⟨hndL, hndT, hndC⟩ := nodup_cons_append hnd; have ih := relList_append_all c hndT
      have mL : ∀ {u}, u ∈ listLeaves rest → u ∈ listLeaves (rest ++ ys) :=
        fun h => listLeaves_append rest ys ▸ List.mem_append_left _ h
      have mR : ∀ {u}, u ∈ listLeaves ys → u ∈ listLeaves (rest ++ ys) :=
        fun h => listLeaves_append rest ys ▸ List.mem_append_right _ h
      refine ⟨fun hx hy => by
          dsimp only [listLeaves] at hx hy; rw [List.mem_append] at hx hy; dsimp only [List.cons_append]
          rcases hx with hxd | hxr <;> rcases hy with hyd | hyr
          · rw [relList_cons_ll c d _ hxd hyd, relList_cons_ll c d _ hxd hyd]
          · rw [relList_cons_lr c hndC hxd (mL hyr), relList_cons_lr c hndL hxd hyr]
          · rw [relList_cons_rl c hndC (mL hxr) hyd, relList_cons_rl c hndL hxr hyd]
          · rw [relList_cons_rr c hndC (mL hxr) (mL hyr), relList_cons_rr c hndL hxr hyr]; exact ih.1 hxr hyr,
        fun hx hy => by dsimp only [List.cons_append]; rw [relList_cons_rr c hndC (mR hx) (mR hy)]; exact ih.2.1 hx hy,
        fun hx hy => by
          dsimp only [listLeaves] at hx; rw [List.mem_append] at hx; dsimp only [List.cons_append]
          rcases hx with hxd | hxr
          · exact relList_cons_lr c hndC hxd (mR hy)
          · rw [relList_cons_rr c hndC (mL hxr) (mR hy)]; exact ih.2.2.1 hxr hy,
        fun hx hy => by
          dsimp only [listLeaves] at hy; rw [List.mem_append] at hy; dsimp only [List.cons_append]
          rcases hy with hyd | hyr
          · exact relList_cons_rl c hndC (mR hx) hyd
          · rw [relList_cons_rr c hndC (mR hx) (mL hyr)]; exact ih.2.2.2 hx hyr⟩
/-- `ofNNF` preserves relation webs identically (`relCanon (ofNNF t) = t.relTree`). -/
theorem relCanon_ofNNF {α : Type} [DecidableEq α] :
    ∀ (t : NNFTree α), t.NoDup → ∀ x y, relCanon (ofNNF t) x y = t.relTree x y := by
  have hMain : ∀ (t : NNFTree α), t.NoDup → (∀ x y, relCanon (ofNNF t) x y = t.relTree x y) ∧
      (∀ c x y, relList c (flattenKids c t) x y = t.relTree x y) := fun t hnd => by
    induction t with
    | leaf a =>
        exact ⟨fun _ _ => by simp [ofNNF, relCanon, NNFTree.relTree], fun c x y => by
          simp only [flattenKids, relList, leaves, listLeaves, NNFTree.relTree]
          by_cases h : x = a ∧ y = a <;> simp [h, relCanon, leaves]⟩
    | bin c' l r ihl ihr =>
        have hnd' := NNFTree.noDup_bin_iff.mp hnd
        have hL := (ihl hnd'.1).2 c'; have hR := (ihr hnd'.2.1).2 c'
        have hLL := (ofNNF_valid_all l).2.2.2 c'; have hLR := (ofNNF_valid_all r).2.2.2 c'
        have hndFlat : (listLeaves (flattenKids c' l ++ flattenKids c' r)).Nodup := by
          rw [listLeaves_append, hLL, hLR]; exact hnd
        have hApp := relList_append_all c' hndFlat
        have hNode : ∀ x y, relCanon (ofNNF (.bin c' l r)) x y = (NNFTree.bin c' l r).relTree x y := fun x y => by
          simp only [ofNNF, relCanon]
          by_cases hm : x ∈ (NNFTree.bin c' l r).leaves ∧ y ∈ (NNFTree.bin c' l r).leaves
          · have hx := hm.1; have hy := hm.2; rw [NNFTree.leaves, List.mem_append] at hx hy
            rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
            · rw [hApp.1 (hLL ▸ hxl) (hLL ▸ hyl), NNFTree.relTree_bin_ll c' l r hxl hyl, hL]
            · rw [hApp.2.2.1 (hLL ▸ hxl) (hLR ▸ hyr), NNFTree.relTree_bin_lr c' hnd hxl hyr]
            · rw [hApp.2.2.2 (hLR ▸ hxr) (hLL ▸ hyl), NNFTree.relTree_bin_rl c' hnd hxr hyl]
            · rw [hApp.2.1 (hLR ▸ hxr) (hLR ▸ hyr), NNFTree.relTree_bin_rr c' hnd hxr hyr, hR]
          · have hOut : x ∉ (NNFTree.bin c' l r).leaves ∨ y ∉ (NNFTree.bin c' l r).leaves :=
              if hx : x ∈ (NNFTree.bin c' l r).leaves then .inr fun hy => hm ⟨hx, hy⟩ else .inl hx
            rw [relCanon_not_mem_all.2 c' _ x y (by rw [listLeaves_append, hLL, hLR]; exact hOut),
              NNFTree.relTree_eq_none_of_not_mem _ hOut]
        refine ⟨hNode, fun c x y => by
          simp only [flattenKids]; by_cases hc : c' = c
          · subst hc; simp only [↓reduceIte]; simpa [ofNNF, relCanon] using hNode x y
          · simp only [hc, ↓reduceIte, relList, listLeaves, List.not_mem_nil, false_and, and_false]
            by_cases hm : x ∈ (NNFTree.bin c' l r).leaves ∧ y ∈ (NNFTree.bin c' l r).leaves
            · simp only [show x ∈ leaves (ofNNF (.bin c' l r)) ∧ y ∈ leaves (ofNNF (.bin c' l r)) from by
                rw [leaves_ofNNF]; exact hm, ↓reduceIte]; exact hNode x y
            · simp only [show ¬(x ∈ leaves (ofNNF (.bin c' l r)) ∧ y ∈ leaves (ofNNF (.bin c' l r))) from by
                rw [leaves_ofNNF]; exact hm, ↓reduceIte]
              rw [NNFTree.relTree_eq_none_of_not_mem _
                (if hx : x ∈ (NNFTree.bin c' l r).leaves then .inr fun hy => hm ⟨hx, hy⟩ else .inl hx)]⟩
  exact fun t hnd => (hMain t hnd).1
/-- Direct `relCanon` characterization on `.node c cs`. -/
theorem relCanon_node_props {α : Type} [DecidableEq α]
    {c : Conn} {cs : List (CanonBV α)} (hnd : (leaves (.node c cs)).Nodup) :
    (∀ ch ∈ cs, ∀ x ∈ leaves ch, ∀ y ∈ leaves ch, relCanon (.node c cs) x y = relCanon ch x y) ∧
    (∀ i j, (hi : i < cs.length) → (hj : j < cs.length) → i ≠ j →
      ∀ x ∈ leaves cs[i], ∀ y ∈ leaves cs[j], relCanon (.node c cs) x y = some (.ofConn c (decide (i < j)))) := by
  dsimp only [leaves, relCanon] at hnd ⊢
  have h1 : ∀ (us : List (CanonBV α)), (listLeaves us).Nodup → ∀ ch ∈ us, ∀ x ∈ leaves ch, ∀ y ∈ leaves ch,
      relList c us x y = relCanon ch x y := fun us hu ch hch x hx y hy => by
    induction us with
    | nil => contradiction
    | cons _ _ ih =>
        have hu' := List.nodup_append.mp (by dsimp only [listLeaves] at hu; exact hu)
        rcases List.mem_cons.mp hch with rfl | hds
        · exact relList_cons_ll c ch _ hx hy
        · rw [relList_cons_rr c hu (mem_listLeaves_of_mem hds hx) (mem_listLeaves_of_mem hds hy)]; exact ih hu'.2.1 hds
  have h2 : ∀ (us : List (CanonBV α)), (listLeaves us).Nodup → ∀ i j, (hi : i < us.length) → (hj : j < us.length) →
      i ≠ j → ∀ x ∈ leaves us[i], ∀ y ∈ leaves us[j], relList c us x y = some (.ofConn c (decide (i < j))) :=
    fun us hu i j hi hj hij x hx y hy => by
      induction us generalizing i j with
      | nil => simp at hi
      | cons _ _ ih =>
          have hu' := List.nodup_append.mp (by dsimp only [listLeaves] at hu; exact hu)
          cases i <;> cases j
          · exact absurd rfl hij
          · exact relList_cons_lr c hu hx (mem_listLeaves_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hy)
          · exact relList_cons_rl c hu (mem_listLeaves_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hx) hy
          · have hi' := Nat.lt_of_succ_lt_succ hi; have hj' := Nat.lt_of_succ_lt_succ hj
            rw [relList_cons_rr c hu (mem_listLeaves_of_mem (List.getElem_mem hi') hx)
              (mem_listLeaves_of_mem (List.getElem_mem hj') hy)]
            simpa [Nat.succ_lt_succ_iff] using ih hu'.2.1 _ _ hi' hj' (fun h => hij (congrArg Nat.succ h)) hx hy
  exact ⟨h1 cs hnd, h2 cs hnd⟩
/-- Helper predicate: non-root connective edge between `x` and `y` for connective `c`. -/
def isNonRootRel (c : Conn) : Option RelKind → Bool
  | none => false
  | some r => match c with | .par => r != .par | .copar => r != .copar | .seq => r == .par || r == .copar
/-- `isNonRootRel c (some (.ofConn c' b))` is `true` iff `c ≠ c'`. -/
theorem isNonRootRel_ofConn (c c' : Conn) (b : Bool) : isNonRootRel c (some (.ofConn c' b)) = true ↔ c ≠ c' := by
  cases c <;> cases c' <;> cases b <;> simp [isNonRootRel, RelKind.ofConn]
private theorem isNonRootRel_ofConn_false (c : Conn) (b : Bool) : isNonRootRel c (some (.ofConn c b)) = false := by
  cases c <;> cases b <;> simp [isNonRootRel, RelKind.ofConn]
/-- **2-step `SameChild` predicate** characterizing when two leaves lie in the same child. -/
def SameChild {α : Type} [DecidableEq α] (c : Conn) (t : CanonBV α) (u v : α) : Prop :=
  u = v ∨ isNonRootRel c (relCanon t u v) = true ∨
  ∃ w ∈ leaves t, isNonRootRel c (relCanon t u w) = true ∧ isNonRootRel c (relCanon t w v) = true
private theorem two_step_sameChild {α : Type} [DecidableEq α]
    {c c' : Conn} (hne : c ≠ c') {ds : List (CanonBV α)} (hv : Valid (.node c' ds))
    (hnd : (leaves (.node c' ds)).Nodup) {u v : α}
    (hu : u ∈ leaves (.node c' ds)) (hvMem : v ∈ leaves (.node c' ds)) :
    SameChild c (.node c' ds) u v := by
  have hProps := relCanon_node_props hnd
  obtain ⟨d₁, hd₁, hud₁⟩ := exists_mem_of_mem_listLeaves hu
  obtain ⟨d₂, hd₂, hvd₂⟩ := exists_mem_of_mem_listLeaves hvMem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd₁; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd₂
  by_cases hij : i = j
  · subst hij; have hLen : 2 ≤ ds.length := hv.1; let k : Nat := if i = 0 then 1 else 0
    have hk : k < ds.length := by dsimp only [k]; split <;> omega
    have hki : k ≠ i := by dsimp only [k]; split <;> omega
    obtain ⟨w, hw⟩ := exists_mem_leaves ds[k] ((validList_iff c' ds).mp hv.2 ds[k] (List.getElem_mem hk)).2
    refine .inr (.inr ⟨w, mem_listLeaves_of_mem (List.getElem_mem hk) hw, ?_, ?_⟩)
    · rw [hProps.2 i k hi hk hki.symm u hud₁ w hw]; exact (isNonRootRel_ofConn c c' _).mpr hne
    · rw [hProps.2 k i hk hi hki w hw v hvd₂]; exact (isNonRootRel_ofConn c c' _).mpr hne
  · refine .inr (.inl ?_); rw [hProps.2 i j hi hj hij u hud₁ v hvd₂]; exact (isNonRootRel_ofConn c c' _).mpr hne
/-- Inside `.node c cs`, `SameChild c (.node c cs) u v` holds iff `u, v` share a child `ch ∈ cs`. -/
theorem sameChild_node_iff {α : Type} [DecidableEq α]
    {c : Conn} {cs : List (CanonBV α)} (hv : Valid (.node c cs)) (hnd : (leaves (.node c cs)).Nodup)
    {u v : α} (hu : u ∈ leaves (.node c cs)) (hvMem : v ∈ leaves (.node c cs)) :
    SameChild c (.node c cs) u v ↔ ∃ ch ∈ cs, u ∈ leaves ch ∧ v ∈ leaves ch := by
  have hProps := relCanon_node_props hnd; constructor
  · intro hsc
    obtain ⟨ch₁, hch₁, hu₁⟩ := exists_mem_of_mem_listLeaves hu
    obtain ⟨ch₂, hch₂, hv₂⟩ := exists_mem_of_mem_listLeaves hvMem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hch₁; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hch₂
    suffices hij : i = j by subst hij; exact ⟨cs[i], List.getElem_mem hi, hu₁, hv₂⟩
    by_cases hij : i = j
    · exact hij
    · exfalso
      have hNR : ∀ (p q : Nat) (hp : p < cs.length) (hq : q < cs.length), p ≠ q →
          ∀ a ∈ leaves cs[p], ∀ b ∈ leaves cs[q], isNonRootRel c (relCanon (.node c cs) a b) = false :=
        fun p q hp hq hpq a ha b hb => by rw [hProps.2 p q hp hq hpq a ha b hb]; exact isNonRootRel_ofConn_false c _
      rcases hsc with rfl | huv | ⟨w, hw, huw, hwv⟩
      · exact child_disjoint_of_nodup hnd hi hj hij hu₁ hv₂
      · exact absurd (hNR i j hi hj hij u hu₁ v hv₂ ▸ huv) (by decide)
      · obtain ⟨chw, hchw, hwin⟩ := exists_mem_of_mem_listLeaves hw; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hchw
        by_cases hki : k = i
        · subst hki; exact absurd (hNR k j hk hj hij w hwin v hv₂ ▸ hwv) (by decide)
        · exact absurd (hNR i k hi hk (fun h => hki h.symm) u hu₁ w hwin ▸ huw) (by decide)
  · rintro ⟨ch, hch, hu', hv'⟩; by_cases huv : u = v
    · exact .inl huv
    · have hChInfo := (validList_iff c cs).mp hv.2 ch hch
      cases hCh : ch with
      | leaf _ => simp only [hCh, leaves, List.mem_singleton] at hu' hv'; exact absurd (hu'.trans hv'.symm) huv
      | node c' ds =>
          rw [hCh] at hChInfo
          have hne : c ≠ c' := fun h => hChInfo.1 (by simp [rootConn, h])
          rcases two_step_sameChild hne hChInfo.2
              (hCh ▸ nodup_child_of_listLeaves hnd hch) (hCh ▸ hu') (hCh ▸ hv') with rfl | huv' | ⟨w, hw, huw, hwv⟩
          · exact .inl rfl
          · exact .inr (.inl (by rwa [hProps.1 ch hch u hu' v hv', hCh]))
          · have hwCh : w ∈ leaves ch := hCh ▸ hw
            exact .inr (.inr ⟨w, mem_listLeaves_of_mem hch hwCh,
              by rwa [hProps.1 ch hch u hu' w hwCh, hCh], by rwa [hProps.1 ch hch w hwCh v hv', hCh]⟩)
/-- If `c₁ ≠ c₂`, every pair of leaves in `.node c₂ cs₂` satisfies `SameChild c₁`. -/
theorem sameChild_of_ne_conn {α : Type} [DecidableEq α]
    {c₁ c₂ : Conn} (hne : c₁ ≠ c₂) {cs₂ : List (CanonBV α)} (hv : Valid (.node c₂ cs₂))
    (hnd : (leaves (.node c₂ cs₂)).Nodup) {u v : α}
    (hu : u ∈ leaves (.node c₂ cs₂)) (hvMem : v ∈ leaves (.node c₂ cs₂)) :
    SameChild c₁ (.node c₂ cs₂) u v := two_step_sameChild hne hv hnd hu hvMem
private theorem eqIdx_of_sameChild {α : Type} [DecidableEq α] {c : Conn} {cs : List (CanonBV α)}
    (hv : Valid (.node c cs)) (hnd : (leaves (.node c cs)).Nodup)
    {i k : Nat} (hi : i < cs.length) (hk : k < cs.length) {x y : α}
    (hx : x ∈ leaves cs[i]) (hy : y ∈ leaves cs[k]) (hsc : SameChild c (.node c cs) x y) : i = k := by
  have hxT := mem_listLeaves_of_mem (List.getElem_mem hi) hx
  have hyT := mem_listLeaves_of_mem (List.getElem_mem hk) hy
  rw [sameChild_node_iff hv hnd hxT hyT] at hsc
  obtain ⟨ch, hch, hxch, hych⟩ := hsc; obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hch
  by_cases hmi : m = i
  · subst hmi; by_cases hmk : m = k
    · exact hmk
    · exact False.elim (child_disjoint_of_nodup hnd hm hk hmk hych hy)
  · exact False.elim (child_disjoint_of_nodup hnd hi hm (fun h => hmi h.symm) hx hxch)
/-- Computable child index lookup (`0`-choice). -/
def findChildIdx {α : Type} [DecidableEq α] (cs : List (CanonBV α)) (y : α) : Nat :=
  cs.findIdx (fun d => decide (y ∈ leaves d))
/-- If `y ∈ listLeaves cs`, `findChildIdx cs y < cs.length` and `y ∈ leaves cs[findChildIdx cs y]`. -/
theorem findChildIdx_spec {α : Type} [DecidableEq α] (cs : List (CanonBV α)) (y : α) (hy : y ∈ listLeaves cs) :
    ∃ h : findChildIdx cs y < cs.length, y ∈ leaves cs[findChildIdx cs y] := by
  induction cs with
  | nil => contradiction
  | cons d ds ih =>
      dsimp only [listLeaves] at hy; by_cases hyd : y ∈ leaves d
      · have h0 : findChildIdx (d :: ds) y = 0 := by dsimp only [findChildIdx]; simp [List.findIdx_cons, hyd]
        rw [h0]; exact ⟨Nat.zero_lt_succ _, hyd⟩
      · obtain ⟨h1, h2⟩ := ih ((List.mem_append.mp hy).resolve_left hyd)
        have hs : findChildIdx (d :: ds) y = findChildIdx ds y + 1 := by
          dsimp only [findChildIdx]; simp [List.findIdx_cons, hyd]
        rw [hs]; exact ⟨Nat.succ_lt_succ h1, h2⟩
private theorem perm_strictMono_eq_id :
    ∀ (m : Nat) (g : Nat → Nat), (∀ i, i < m → g i < m) → (∀ i j, i < j → j < m → g i < g j) →
      ∀ i, i < m → g i = i := by
  intro m g hBound hMono
  have hGe : ∀ i, i < m → i ≤ g i := fun i hi => by
    induction i with
    | zero => exact Nat.zero_le _
    | succ k ih => have := ih (by omega); have := hMono k (k + 1) (by omega) hi; omega
  have hLe : ∀ k, k < m → g (m - 1 - k) ≤ m - 1 - k := fun k hk => by
    induction k with
    | zero => simp only [Nat.sub_zero]; exact Nat.le_pred_of_lt (hBound (m - 1) (by omega))
    | succ r ih => have h1 := ih (by omega); have h2 := hMono (m - 1 - (r + 1)) (m - 1 - r) (by omega) (by omega); omega
  intro i hi; have h1 := hGe i hi; have h2 := hLe (m - 1 - i) (by omega)
  have heq : m - 1 - (m - 1 - i) = i := by omega
  rw [heq] at h2; omega
/-- **Theorem 5.4 (Canonical Web Injectivity, constructive core):** any leaf bijection between
two valid `NoDup` `CanonBV` trees preserving `relCanon` induces `RawEquiv` modulo `f`. -/
theorem canon_equiv_of_relBij {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) :
    ∀ (n : Nat) (t₁ t₂ : CanonBV α) (f : α → α),
      (leaves t₁).length ≤ n → Valid t₁ → Valid t₂ → (leaves t₁).Nodup → (leaves t₂).Nodup →
      (∀ x ∈ leaves t₁, f x ∈ leaves t₂) → (∀ y ∈ leaves t₂, ∃ x ∈ leaves t₁, f x = y) →
      (∀ x ∈ leaves t₁, ∀ x' ∈ leaves t₁, f x = f x' → x = x') →
      (∀ x ∈ leaves t₁, ∀ x' ∈ leaves t₁, relCanon t₂ (f x) (f x') = relCanon t₁ x x') →
      RawEquiv dualLeaf ((toRaw t₁).mapLeaves f) (toRaw t₂)
  | 0, t₁, _, _, hlen, hv₁, _, _, _, _, _, _, _ => by
      exfalso; obtain ⟨x, hx⟩ := exists_mem_leaves t₁ hv₁; have := List.length_pos_of_mem hx; omega
  | n + 1, .leaf x, t₂, f, _, _, hv₂, _, hnd₂, hFwd, hSurj, _, _ => by
      cases t₂ with
      | leaf _ =>
          have hy := hFwd x List.mem_cons_self; simp only [leaves, List.mem_singleton] at hy
          subst hy; exact .refl _
      | node _ _ =>
          exfalso; refine node_not_nodup_of_single_image hv₂ hnd₂ (f := id) (y := f x) ?_ (fun _ _ _ _ h => h)
          intro y hy; obtain ⟨z, hz, hfz⟩ := hSurj y hy
          simp only [leaves, List.mem_singleton] at hz; subst hz; exact hfz.symm
  | n + 1, .node c₁ cs₁, t₂, f, _, hv₁, hv₂, hnd₁, hnd₂, hFwd, hSurj, hInj, hRel => by
      cases t₂ with
      | leaf y =>
          exfalso; refine node_not_nodup_of_single_image hv₁ hnd₁ (f := f) (y := y) ?_ hInj
          intro z hz; simpa [leaves] using hFwd z hz
      | node c₂ cs₂ =>
          have hvCh₁ : ∀ {i} (hi : i < cs₁.length), Valid cs₁[i] := fun {i} hi =>
            ((validList_iff c₁ cs₁).mp hv₁.2 cs₁[i] (List.getElem_mem hi)).2
          have hvCh₂ : ∀ {j} (hj : j < cs₂.length), Valid cs₂[j] := fun {j} hj =>
            ((validList_iff c₂ cs₂).mp hv₂.2 cs₂[j] (List.getElem_mem hj)).2
          have inT₁ : ∀ {k} (hk : k < cs₁.length) {u}, u ∈ leaves cs₁[k] → u ∈ leaves (.node c₁ cs₁) := fun hk =>
            mem_listLeaves_of_mem (List.getElem_mem hk)
          have hscRev : ∀ {u v : α}, u ∈ leaves (.node c₁ cs₁) → v ∈ leaves (.node c₁ cs₁) →
              SameChild c₁ (.node c₂ cs₂) (f u) (f v) → SameChild c₁ (.node c₁ cs₁) u v := fun {u v} hu hv hsc => by
            rcases hsc with heq | huv | ⟨w', hw', huw', hwv'⟩
            · exact .inl (hInj u hu v hv heq)
            · exact .inr (.inl (by rw [← hRel u hu v hv]; exact huv))
            · obtain ⟨w, hw, rfl⟩ := hSurj w' hw'
              exact .inr (.inr ⟨w, hw, by rwa [← hRel u hu w hw], by rwa [← hRel w hw v hv]⟩)
          have hscFwd : ∀ {u v : α}, u ∈ leaves (.node c₁ cs₁) → v ∈ leaves (.node c₁ cs₁) →
              SameChild c₁ (.node c₁ cs₁) u v → SameChild c₁ (.node c₂ cs₂) (f u) (f v) := fun {u v} hu hv hsc => by
            rcases hsc with rfl | huv | ⟨w, hw, huw, hwv⟩
            · exact .inl rfl
            · exact .inr (.inl (by rw [hRel u hu v hv]; exact huv))
            · exact .inr (.inr ⟨f w, hFwd w hw, by rwa [hRel u hu w hw], by rwa [hRel w hw v hv]⟩)
          have hcEq : c₁ = c₂ := by
            by_cases hcEq' : c₁ = c₂
            · exact hcEq'
            · exfalso; have h0 : 0 < cs₁.length := by have := hv₁.1; omega
              have h1 : 1 < cs₁.length := by have := hv₁.1; omega
              obtain ⟨u, hu⟩ := exists_mem_leaves cs₁[0] (hvCh₁ h0)
              obtain ⟨v, hv⟩ := exists_mem_leaves cs₁[1] (hvCh₁ h1)
              have hsc := hscRev (inT₁ h0 hu) (inT₁ h1 hv)
                (sameChild_of_ne_conn hcEq' hv₂ hnd₂ (hFwd u (inT₁ h0 hu)) (hFwd v (inT₁ h1 hv)))
              exact absurd (eqIdx_of_sameChild hv₁ hnd₁ h0 h1 hu hv hsc) (by decide)
          subst hcEq
          have inT₂ : ∀ {k} (hk : k < cs₂.length) {u}, u ∈ leaves cs₂[k] → u ∈ leaves (.node c₁ cs₂) := fun hk =>
            mem_listLeaves_of_mem (List.getElem_mem hk)
          let idxAt (i : Nat) : Nat :=
            if hi : i < cs₁.length then match leaves cs₁[i] with | [] => 0 | u :: _ => findChildIdx cs₂ (f u) else 0
          have hIdxSpec : ∀ i (hi : i < cs₁.length), ∃ (hj : idxAt i < cs₂.length),
              (∀ x ∈ leaves cs₁[i], f x ∈ leaves cs₂[idxAt i]) ∧
              (∀ y ∈ leaves cs₂[idxAt i], ∃ x ∈ leaves cs₁[i], f x = y) ∧
              RawEquiv dualLeaf ((toRaw cs₁[i]).mapLeaves f) (toRaw cs₂[idxAt i]) := by
            intro i hi; obtain ⟨u0, hu0⟩ := exists_mem_leaves cs₁[i] (hvCh₁ hi)
            cases hL : leaves cs₁[i] with
            | nil => rw [hL] at hu0; contradiction
            | cons u _ =>
                have hu : u ∈ leaves cs₁[i] := hL ▸ List.mem_cons_self
                have huTop := inT₁ hi hu
                have hIdxEq : idxAt i = findChildIdx cs₂ (f u) := by dsimp only [idxAt]; simp only [hi, ↓reduceDIte, hL]
                obtain ⟨hjRaw, hfuRaw⟩ := findChildIdx_spec cs₂ (f u) (hFwd u huTop)
                have hj : idxAt i < cs₂.length := hIdxEq ▸ hjRaw
                have hfuMem : f u ∈ leaves cs₂[idxAt i] := by simp only [hIdxEq]; exact hfuRaw
                have hFwdCh : ∀ x ∈ leaves cs₁[i], f x ∈ leaves cs₂[idxAt i] := fun x hx => by
                  have hsc2 := hscFwd huTop (inT₁ hi hx)
                    ((sameChild_node_iff hv₁ hnd₁ huTop (inT₁ hi hx)).mpr ⟨cs₁[i], List.getElem_mem hi, hu, hx⟩)
                  rw [sameChild_node_iff hv₂ hnd₂ (hFwd u huTop) (hFwd x (inT₁ hi hx))] at hsc2
                  obtain ⟨ch', hch', hfuch', hfxch'⟩ := hsc2; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hch'
                  have := eqIdx_of_sameChild hv₂ hnd₂ hj hk hfuMem hfuch' (.inl rfl); subst this; exact hfxch'
                have hSurjCh : ∀ y ∈ leaves cs₂[idxAt i], ∃ x ∈ leaves cs₁[i], f x = y := fun y hy => by
                  obtain ⟨x, hxTop, hfx⟩ := hSurj y (inT₂ hj hy)
                  have hsc1 := hscRev huTop hxTop ((sameChild_node_iff hv₂ hnd₂ (hFwd u huTop)
                    (hfx ▸ inT₂ hj hy)).mpr ⟨cs₂[idxAt i], List.getElem_mem hj, hfuMem, hfx ▸ hy⟩)
                  obtain ⟨ch, hch, hxch⟩ := exists_mem_of_mem_listLeaves hxTop
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hch
                  have := eqIdx_of_sameChild hv₁ hnd₁ hi hk hu hxch hsc1; subst this; exact ⟨x, hxch, hfx⟩
                have hRelCh : ∀ x ∈ leaves cs₁[i], ∀ x' ∈ leaves cs₁[i],
                    relCanon cs₂[idxAt i] (f x) (f x') = relCanon cs₁[i] x x' := fun x hx x' hx' => by
                  rw [← (relCanon_node_props hnd₁).1 cs₁[i] (List.getElem_mem hi) x hx x' hx',
                    ← (relCanon_node_props hnd₂).1 cs₂[idxAt i] (List.getElem_mem hj)
                      (f x) (hFwdCh x hx) (f x') (hFwdCh x' hx')]
                  exact hRel x (inT₁ hi hx) x' (inT₁ hi hx')
                have hRec := canon_equiv_of_relBij hInv n cs₁[i] (cs₂[idxAt i]'hj) f
                  (by have := length_leaves_child_lt hv₁ (List.getElem_mem hi); omega) (hvCh₁ hi) (hvCh₂ hj)
                  (nodup_child_of_listLeaves hnd₁ (List.getElem_mem hi))
                  (nodup_child_of_listLeaves hnd₂ (List.getElem_mem hj)) hFwdCh hSurjCh
                  (fun x hx x' hx' => hInj x (inT₁ hi hx) x' (inT₁ hi hx')) hRelCh
                exact ⟨hj, fun x hx => hFwdCh x (hL.symm ▸ hx),
                  fun y hy => let ⟨x, hx, hfx⟩ := hSurjCh y hy; ⟨x, hL ▸ hx, hfx⟩, hRec⟩
          have hIdxInj : ∀ i₁ i₂ (h1 : i₁ < cs₁.length) (h2 : i₂ < cs₁.length),
              idxAt i₁ = idxAt i₂ → i₁ = i₂ := fun i₁ i₂ h1 h2 heq => by
            obtain ⟨u1, hu1⟩ := exists_mem_leaves cs₁[i₁] (hvCh₁ h1)
            obtain ⟨u2, hu2⟩ := exists_mem_leaves cs₁[i₂] (hvCh₁ h2)
            have s1 := hIdxSpec i₁ h1; have s2 := hIdxSpec i₂ h2
            have hEqCh : cs₂[idxAt i₁]'(s1.1) = cs₂[idxAt i₂]'(s2.1) := by congr 1
            exact eqIdx_of_sameChild hv₁ hnd₁ h1 h2 hu1 hu2 (hscRev (inT₁ h1 hu1) (inT₁ h2 hu2)
              ((sameChild_node_iff hv₂ hnd₂ (hFwd u1 (inT₁ h1 hu1)) (hFwd u2 (inT₁ h2 hu2))).mpr
                ⟨cs₂[idxAt i₁]'(s1.1), List.getElem_mem s1.1, s1.2.1 u1 hu1, hEqCh ▸ s2.2.1 u2 hu2⟩))
          have hIdxPerm : List.Perm ((List.range cs₁.length).map idxAt) (List.range cs₂.length) := by
            refine perm_of_nodup_subset (nodup_map_on (fun a ha b hb =>
                hIdxInj a b (List.mem_range.mp ha) (List.mem_range.mp hb)) (nodup_range_pure _))
              (nodup_range_pure _)
              (fun _ hy => let ⟨i, hi, he⟩ := List.mem_map.mp hy
                he ▸ List.mem_range.mpr (hIdxSpec i (List.mem_range.mp hi)).1)
              (fun j hj => by
                have hj' := List.mem_range.mp hj
                obtain ⟨y, hy⟩ := exists_mem_leaves cs₂[j] (hvCh₂ hj')
                obtain ⟨x, hxTop, hfx⟩ := hSurj y (inT₂ hj' hy)
                obtain ⟨ch, hch, hxch⟩ := exists_mem_of_mem_listLeaves hxTop
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hch; have s1 := hIdxSpec i hi
                exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi,
                  eqIdx_of_sameChild hv₂ hnd₂ s1.1 hj' (s1.2.1 x hxch) (hfx ▸ hy) (.inl rfl)⟩)
          have h02 : 0 < cs₂.length := by have := hv₂.1; omega
          let getCh (j : Nat) : CanonBV α := if hj : j < cs₂.length then cs₂[j] else cs₂[0]
          let ds₂ : List (CanonBV α) := (List.range cs₁.length).map (fun i => getCh (idxAt i))
          have hDsLen : ds₂.length = cs₁.length := by simp [ds₂]
          have hStep1 : RawEquiv dualLeaf ((listToRaw c₁ cs₁).mapLeaves f) (listToRaw c₁ ds₂) :=
            rawEquiv_listToRaw_map c₁ f hDsLen.symm fun i hi _ => by
              have s1 := hIdxSpec i hi
              dsimp only [ds₂, getCh]; simp only [List.getElem_map, List.getElem_range, s1.1, ↓reduceDIte]
              exact s1.2.2.2
          dsimp only [toRaw]; cases hc1 : c₁ with
          | seq =>
              have hLenEq : cs₁.length = cs₂.length := by simpa using List.Perm.length_eq hIdxPerm
              have hMono : ∀ a b, a < b → b < cs₁.length → idxAt a < idxAt b := fun a b hab hb => by
                have ha : a < cs₁.length := by omega
                have sa := hIdxSpec a ha; have sb := hIdxSpec b hb
                obtain ⟨ua, hua⟩ := exists_mem_leaves cs₁[a] (hvCh₁ ha)
                obtain ⟨ub, hub⟩ := exists_mem_leaves cs₁[b] (hvCh₁ hb)
                have hR2 := hRel ua (inT₁ ha hua) ub (inT₁ hb hub)
                rw [(relCanon_node_props hnd₁).2 a b ha hb (by omega) ua hua ub hub] at hR2
                rcases Nat.lt_trichotomy (idxAt a) (idxAt b) with hlt | heq | hgt
                · exact hlt
                · exact absurd (hIdxInj a b ha hb heq) (by omega)
                · rw [(relCanon_node_props hnd₂).2 (idxAt a) (idxAt b) sa.1 sb.1
                    (by omega) (f ua) (sa.2.1 ua hua) (f ub) (sb.2.1 ub hub)] at hR2
                  simp [hc1, RelKind.ofConn,
                    show decide (idxAt a < idxAt b) = false from decide_eq_false (by omega), hab] at hR2
              have hId := perm_strictMono_eq_id cs₁.length idxAt (fun i hi => hLenEq ▸ (hIdxSpec i hi).1) hMono
              have hDsEq : ds₂ = cs₂ := List.ext_getElem (hDsLen.trans hLenEq) fun i hi1 _ => by
                have hi : i < cs₁.length := hDsLen ▸ hi1; have s1 := hIdxSpec i hi
                dsimp only [ds₂, getCh]; simp only [List.getElem_map, List.getElem_range, s1.1, ↓reduceDIte]
                congr 1; exact hId i hi
              rw [hc1] at hStep1; rwa [hDsEq] at hStep1
          | par | copar =>
              have hcNe : c₁ ≠ .seq := by rw [hc1]; decide
              have hPermCh : List.Perm ds₂ cs₂ := by
                have h1 : ds₂ = ((List.range cs₁.length).map idxAt).map getCh := by simp only [ds₂, List.map_map]; rfl
                have h2 : cs₂ = (List.range cs₂.length).map getCh :=
                  List.ext_getElem (by simp) fun j hj1 _ => by simp [getCh, hj1]
                rw [h1, h2]; exact hIdxPerm.map getCh
              rw [hc1] at hStep1 hcNe; exact .trans hStep1 (rawEquiv_listToRaw_perm hcNe hPermCh)
/-- **Theorem 5.4 (Web Isomorphism Injectivity):** any duality-commuting leaf bijection between
`NoDupRaw` structures preserving `relRaw` induces `RawEquiv` modulo `f`. -/
theorem bvEquiv_of_webIso {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {s₁ s₂ : RawTree α}
    (hnd₁ : NNFTree.NoDupRaw dualLeaf s₁) (hnd₂ : NNFTree.NoDupRaw dualLeaf s₂)
    (f : α → α) (hDual : ∀ x, f (dualLeaf x) = dualLeaf (f x))
    (hFwd : ∀ x, 1 ≤ NNFTree.rawCount dualLeaf x s₁ → 1 ≤ NNFTree.rawCount dualLeaf (f x) s₂)
    (hSurj : ∀ y, 1 ≤ NNFTree.rawCount dualLeaf y s₂ → ∃ x, 1 ≤ NNFTree.rawCount dualLeaf x s₁ ∧ f x = y)
    (hInj : ∀ x x', 1 ≤ NNFTree.rawCount dualLeaf x s₁ → 1 ≤ NNFTree.rawCount dualLeaf x' s₁ →
      f x = f x' → x = x')
    (hRel : ∀ x x', 1 ≤ NNFTree.rawCount dualLeaf x s₁ → 1 ≤ NNFTree.rawCount dualLeaf x' s₁ →
      NNFTree.relRaw dualLeaf s₂ (f x) (f x') = NNFTree.relRaw dualLeaf s₁ x x') :
    RawEquiv dualLeaf (s₁.mapLeaves f) s₂ := by
  have hCnt : ∀ s t, NNFTree.ofRaw dualLeaf s = some t →
      ∀ x, (x ∈ leaves (ofNNF t)) ↔ 1 ≤ NNFTree.rawCount dualLeaf x s := fun s t ho x => by
    rw [leaves_ofNNF, NNFTree.mem_leaves_iff_countLeaf_pos]
    dsimp only [NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw] at *; rw [ho]
  cases ho1 : NNFTree.ofRaw dualLeaf s₁ with
  | none =>
      have ho2 : NNFTree.ofRaw dualLeaf s₂ = none := by
        cases h2 : NNFTree.ofRaw dualLeaf s₂ with
        | none => rfl
        | some t2 =>
            exfalso; obtain ⟨y, hy⟩ := t2.exists_mem_leaves
            obtain ⟨x, hx, _⟩ := hSurj y ((hCnt s₂ t2 h2 y).mp (by rw [leaves_ofNNF]; exact hy))
            simp only [NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw] at hx ho1
            rw [ho1] at hx; dsimp only at hx; omega
      exact .trans (RawEquiv.mapLeaves f hDual ((NNFTree.ofRaw_eq_none_iff_equiv_unit hInv s₁).mp ho1))
        (.symm ((NNFTree.ofRaw_eq_none_iff_equiv_unit hInv s₂).mp ho2))
  | some t1 =>
      cases ho2 : NNFTree.ofRaw dualLeaf s₂ with
      | none =>
          exfalso; obtain ⟨x, hx⟩ := t1.exists_mem_leaves
          have h2 := hFwd x ((hCnt s₁ t1 ho1 x).mp (by rw [leaves_ofNNF]; exact hx))
          simp only [NNFTree.rawCount, NNFTree.normCount, NNFTree.ofRaw] at h2 ho2
          rw [ho2] at h2; dsimp only at h2; omega
      | some t2 =>
          dsimp only [NNFTree.NoDupRaw] at hnd₁ hnd₂; rw [ho1] at hnd₁; rw [ho2] at hnd₂
          have hEq := canon_equiv_of_relBij hInv (leaves (ofNNF t1)).length (ofNNF t1) (ofNNF t2) f
            (Nat.le_refl _) (ofNNF_valid t1) (ofNNF_valid t2) (by rw [leaves_ofNNF]; exact hnd₁)
            (by rw [leaves_ofNNF]; exact hnd₂)
            (fun x hx => (hCnt s₂ t2 ho2 (f x)).mpr (hFwd x ((hCnt s₁ t1 ho1 x).mp hx)))
            (fun y hy => let ⟨x, hx, hfx⟩ := hSurj y ((hCnt s₂ t2 ho2 y).mp hy)
              ⟨x, (hCnt s₁ t1 ho1 x).mpr hx, hfx⟩)
            (fun x hx x' hx' => hInj x x' ((hCnt s₁ t1 ho1 x).mp hx) ((hCnt s₁ t1 ho1 x').mp hx'))
            (fun x hx x' hx' => by
              rw [relCanon_ofNNF t1 hnd₁, relCanon_ofNNF t2 hnd₂]
              have hr := hRel x x' ((hCnt s₁ t1 ho1 x).mp hx) ((hCnt s₁ t1 ho1 x').mp hx')
              dsimp only [NNFTree.relRaw, NNFTree.relOpt] at hr; rwa [ho1, ho2] at hr)
          have hs1 : RawEquiv dualLeaf (s₁.mapLeaves f) ((toRaw (ofNNF t1)).mapLeaves f) := RawEquiv.mapLeaves f hDual
            (.trans (.symm (by simpa [NNFTree.optToRaw, ho1] using NNFTree.optToRaw_ofRaw hInv s₁))
              (.symm (rawEquiv_toRaw_ofNNF dualLeaf t1)))
          have hs2 : RawEquiv dualLeaf (toRaw (ofNNF t2)) s₂ := .trans (rawEquiv_toRaw_ofNNF dualLeaf t2)
            (by simpa [NNFTree.optToRaw, ho2] using NNFTree.optToRaw_ofRaw hInv s₂)
          exact .trans hs1 (.trans hEq hs2)
/-- **Theorem 5.4 (Ground Web Injectivity for Distinct-Atom Structures):** two `NoDupRaw`
structures with identical atom occurrence sets and identical `relRaw` are `BVEquiv` (`=`). -/
theorem bvEquiv_of_sameRelRaw {α : Type} [DecidableEq α] {dualLeaf : α → α}
    (hInv : ∀ y, dualLeaf (dualLeaf y) = y) {s₁ s₂ : RawTree α}
    (hnd₁ : NNFTree.NoDupRaw dualLeaf s₁) (hnd₂ : NNFTree.NoDupRaw dualLeaf s₂)
    (hMem : ∀ x : α, (1 ≤ NNFTree.rawCount dualLeaf x s₁) ↔ (1 ≤ NNFTree.rawCount dualLeaf x s₂))
    (hRel : ∀ x y : α, NNFTree.relRaw dualLeaf s₁ x y = NNFTree.relRaw dualLeaf s₂ x y) : RawEquiv dualLeaf s₁ s₂ := by
  have h := bvEquiv_of_webIso hInv hnd₁ hnd₂ id (fun _ => rfl) (fun x hx => (hMem x).mp hx)
    (fun y hy => ⟨y, (hMem y).mpr hy, rfl⟩) (fun _ _ _ _ he => he) (fun x y _ _ => (hRel x y).symm)
  rwa [RawTree.mapLeaves_id] at h
end CanonBV

/-! ## Section 5: System `BV`, Proposition 3.5, and `KSForm` MLL Embedding -/

/-- Local inference rules of System `BV` (Figure 3): `ai↓`, `s` (switch), `q↓` (seq-switch). -/
inductive BVRule where | aiDown (a : BVAtom) | switch (R T U : BVStruct) | qDown (R T R' T' : BVStruct)
  deriving DecidableEq, Repr
namespace BVRule
/-- Premise structure of a `BVRule`. -/
@[simp] def prem : BVRule → BVStruct
  | .aiDown _ => .unit | .switch R T U => .mkCopar (.mkPar R T) U
  | .qDown R T R' T' => .mkSeq (.mkPar R T) (.mkPar R' T')
/-- Conclusion structure of a `BVRule`. -/
@[simp] def concl : BVRule → BVStruct
  | .aiDown a => .mkPar (.leaf a) (.leaf a.dual) | .switch R T U => .mkPar (.mkCopar R U) T
  | .qDown R T R' T' => .mkPar (.mkSeq R R') (.mkSeq T T')
end BVRule
/-- Explicit derivation in System `BV` (`A ⊢_{BV} B`), interleaving `BVEquiv` and deep `ai↓, s, q↓`. -/
inductive BVDeriv : BVStruct → BVStruct → Type where
  | refl (s : BVStruct) : BVDeriv s s
  | eqStep {s t u : BVStruct} (h : BVEquiv s t) (rest : BVDeriv t u) : BVDeriv s u
  | step {s t u : BVStruct} (ctx : BVCtx) (r : BVRule)
      (hs : s = ctx.fill r.prem) (ht : t = ctx.fill r.concl) (rest : BVDeriv t u) : BVDeriv s u
/-- Provability in System `BV` (`◦↓` axiom at the top). -/
def BVProvable (s : BVStruct) : Prop := Nonempty (BVDeriv .unit s)
namespace BVDeriv
/-- Number of non-equality inference steps (`ai↓, s, q↓`) in a `BVDeriv`. -/
@[simp] def stepCount : {A B : BVStruct} → BVDeriv A B → Nat
  | _, _, .refl _ => 0 | _, _, .eqStep _ rest => rest.stepCount | _, _, .step _ _ _ _ rest => rest.stepCount + 1
/-- Vertical composition of `BVDeriv` derivations. -/
def trans {A B C : BVStruct} : BVDeriv A B → BVDeriv B C → BVDeriv A C
  | .refl _, d₂ => d₂ | .eqStep h rest, d₂ => .eqStep h (rest.trans d₂)
  | .step ctx r hs ht rest, d₂ => .step ctx r hs ht (rest.trans d₂)
/-- Lift a `BVDeriv` into an outer deep context `ctx : BVCtx`. -/
def inCtx (ctx : BVCtx) {A B : BVStruct} : BVDeriv A B → BVDeriv (ctx.fill A) (ctx.fill B)
  | .refl _ => .refl _ | .eqStep h rest => .eqStep (RawEquiv.inCtx ctx h) (rest.inCtx ctx)
  | .step c r hs ht rest =>
      .step (ctx.comp c) r (by rw [RawCtx.fill_comp, hs]) (by rw [RawCtx.fill_comp, ht]) (rest.inCtx ctx)
/-- Single local rule step `r.prem ⊢_{BV} r.concl`. -/
def single (r : BVRule) : BVDeriv r.prem r.concl := .step .hole r rfl rfl (.refl _)
end BVDeriv
/-- Erase all occurrences of atom IDs outside `keep` (`keep a.id = false ↦ ◦`). -/
def eraseAtomById (keep : Nat → Bool) : BVStruct → BVStruct
  | .unit => .unit | .leaf a => if keep a.id then .leaf a else .unit
  | .conn c l r => .conn c (eraseAtomById keep l) (eraseAtomById keep r) | .neg s => .neg (eraseAtomById keep s)
/-- Lift `eraseAtomById` to `BVCtx`. -/
def eraseCtxById (keep : Nat → Bool) : BVCtx → BVCtx
  | .hole => .hole | .connL c ctx r => .connL c (eraseCtxById keep ctx) (eraseAtomById keep r)
  | .connR c l ctx => .connR c (eraseAtomById keep l) (eraseCtxById keep ctx)
/-- `eraseAtomById` commutes with `BVCtx.fill`. -/
@[simp] theorem eraseAtomById_fill (keep : Nat → Bool) (ctx : BVCtx) (s : BVStruct) :
    eraseAtomById keep (ctx.fill s) = (eraseCtxById keep ctx).fill (eraseAtomById keep s) := by
  induction ctx with
  | hole => rfl | connL _ _ _ ih | connR _ _ _ ih => simp only [RawCtx.fill, eraseAtomById, eraseCtxById, ih]
/-- `eraseAtomById` preserves Figure 1 `BVEquiv`. -/
theorem eraseAtomById_equiv (keep : Nat → Bool) {s t : BVStruct} (h : BVEquiv s t) :
    BVEquiv (eraseAtomById keep s) (eraseAtomById keep t) := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact .symm ih | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | assoc c _ _ _ => exact .assoc c _ _ _ | commPar _ _ => exact .commPar _ _ | commCopar _ _ => exact .commCopar _ _
  | unitL c _ => exact .unitL c _ | unitR c _ => exact .unitR c _ | negUnit => exact .negUnit
  | negLeaf a =>
      dsimp only [eraseAtomById]; have hid : a.dual.id = a.id := rfl
      by_cases hk : keep a.id <;> simp only [hk, hid, Bool.false_eq_true, ↓reduceIte]
      · exact .negLeaf a
      · exact .negUnit
  | negConn c _ _ => exact .negConn c _ _ | negNeg _ => exact .negNeg _
  | congConn _ _ ihl ihr => exact .congConn ihl ihr | congNeg _ ih => exact .congNeg ih
/-- **Proposition 3.5 (`BVDeriv.eraseById`):** replacing dual atom pairs with units preserves `BVDeriv`. -/
def BVDeriv.eraseById (keep : Nat → Bool) {A B : BVStruct} :
    BVDeriv A B → BVDeriv (eraseAtomById keep A) (eraseAtomById keep B)
  | .refl _ => .refl _ | .eqStep h rest => .eqStep (eraseAtomById_equiv keep h) (rest.eraseById keep)
  | .step ctx r hs ht rest =>
      let rest' := rest.eraseById keep
      match r with
      | .aiDown a =>
          if hk : keep a.id then
            .step (eraseCtxById keep ctx) (.aiDown a) (by rw [hs, eraseAtomById_fill]; rfl)
              (by rw [ht, eraseAtomById_fill]; simp [BVRule.concl, eraseAtomById, hk, BVAtom.dual]) rest'
          else .eqStep (by rw [hs, ht, eraseAtomById_fill, eraseAtomById_fill]
                           exact RawEquiv.inCtx (eraseCtxById keep ctx) (by
                             simp [BVRule.prem, BVRule.concl, eraseAtomById, hk, BVAtom.dual]
                             exact .symm (.unitL .par .unit))) rest'
      | .switch R T U =>
          .step (eraseCtxById keep ctx) (.switch (eraseAtomById keep R) (eraseAtomById keep T)
            (eraseAtomById keep U)) (by rw [hs, eraseAtomById_fill]; rfl) (by rw [ht, eraseAtomById_fill]; rfl) rest'
      | .qDown R T R' T' =>
          .step (eraseCtxById keep ctx) (.qDown (eraseAtomById keep R) (eraseAtomById keep T)
            (eraseAtomById keep R') (eraseAtomById keep T'))
            (by rw [hs, eraseAtomById_fill]; rfl) (by rw [ht, eraseAtomById_fill]; rfl) rest'
/-- Proposition 3.5 at the provability level: `BVProvable s → BVProvable (eraseAtomById keep s)`. -/
theorem bvProvable_eraseById (keep : Nat → Bool) {s : BVStruct} (h : BVProvable s) :
    BVProvable (eraseAtomById keep s) := let ⟨d⟩ := h; ⟨d.eraseById keep⟩
/-- Filter leaves of an `NNFTree BVAtom` by `keep : Nat → Bool`. -/
def eraseNNF (keep : Nat → Bool) : NNFTree BVAtom → Option (NNFTree BVAtom)
  | .leaf a => if keep a.id then some (.leaf a) else none
  | .bin c l r => NNFTree.combineOpt c (eraseNNF keep l) (eraseNNF keep r)
private theorem combineOpt_bind_erase (keep : Nat → Bool) (c : Conn) (o₁ o₂ : Option (NNFTree BVAtom)) :
    (NNFTree.combineOpt c o₁ o₂).bind (eraseNNF keep) =
    NNFTree.combineOpt c (o₁.bind (eraseNNF keep)) (o₂.bind (eraseNNF keep)) := by
  cases o₁ with
  | none => cases o₂ <;> rfl
  | some a => cases o₂ with
    | none => simp only [NNFTree.combineOpt, Option.bind]; cases eraseNNF keep a <;> rfl
    | some b => rfl
/-- `normOfRaw` commutes with `eraseAtomById` via `eraseNNF`. -/
theorem normOfRaw_eraseAtomById (keep : Nat → Bool) :
    ∀ (p : Bool) (s : BVStruct),
      NNFTree.normOfRaw BVAtom.dual p (eraseAtomById keep s) = (NNFTree.normOfRaw BVAtom.dual p s).bind (eraseNNF keep)
  | _, .unit => rfl
  | true, .leaf a => by dsimp only [eraseAtomById]; by_cases h : keep a.id <;> simp [h, NNFTree.normOfRaw, eraseNNF]
  | false, .leaf a => by
      dsimp only [eraseAtomById]; have hid : a.dual.id = a.id := rfl
      by_cases h : keep a.id <;> simp [h, hid, NNFTree.normOfRaw, eraseNNF]
  | true, .conn _ l r => by
      dsimp only [eraseAtomById, NNFTree.normOfRaw]
      rw [normOfRaw_eraseAtomById keep true l, normOfRaw_eraseAtomById keep true r, ← combineOpt_bind_erase]
  | false, .conn _ l r => by
      dsimp only [eraseAtomById, NNFTree.normOfRaw]
      rw [normOfRaw_eraseAtomById keep false l, normOfRaw_eraseAtomById keep false r, ← combineOpt_bind_erase]
  | p, .neg s => normOfRaw_eraseAtomById keep (!p) s
private theorem eraseNNF_none_mem (keep : Nat → Bool) :
    ∀ {t : NNFTree BVAtom}, eraseNNF keep t = none → ∀ z ∈ t.leaves, keep z.id = false
  | .leaf a, h, z, hz => by
      simp [NNFTree.leaves] at hz; subst hz; dsimp only [eraseNNF] at h
      by_cases hk : keep z.id
      · simp [hk] at h
      · exact Bool.eq_false_iff.mpr hk
  | .bin _ l r, h, z, hz => by
      dsimp only [eraseNNF] at h; dsimp only [NNFTree.leaves] at hz; rw [List.mem_append] at hz
      cases hl : eraseNNF keep l <;> cases hr : eraseNNF keep r <;> rw [hl, hr, NNFTree.combineOpt] at h
      · exact hz.elim (eraseNNF_none_mem keep hl z) (eraseNNF_none_mem keep hr z)
      all_goals contradiction
private theorem eraseNNF_proj (keep : Nat → Bool) {t₁ t' tP : NNFTree BVAtom}
    (hM : ∀ x, x ∈ t'.leaves ↔ x ∈ t₁.leaves ∧ keep x.id = true) (hN : t₁.NoDup → t'.NoDup)
    (hR : t₁.NoDup → ∀ x y, keep x.id = true → keep y.id = true → t'.relTree x y = t₁.relTree x y)
    (hK : ∀ x, keep x.id = true → (x ∈ tP.leaves ↔ x ∈ t₁.leaves)) (hNd : tP.NoDup → t₁.NoDup)
    (hSub : tP.NoDup → ∀ x y, x ∈ t₁.leaves → y ∈ t₁.leaves → tP.relTree x y = t₁.relTree x y) :
    (∀ x, x ∈ t'.leaves ↔ x ∈ tP.leaves ∧ keep x.id = true) ∧ (tP.NoDup → t'.NoDup) ∧
    (tP.NoDup → ∀ x y, keep x.id = true → keep y.id = true → t'.relTree x y = tP.relTree x y) := by
  have hMem : ∀ x, x ∈ t'.leaves ↔ x ∈ tP.leaves ∧ keep x.id = true := fun x =>
    ⟨fun h => let ⟨h1, h2⟩ := (hM x).mp h; ⟨(hK x h2).mpr h1, h2⟩,
     fun ⟨h1, h2⟩ => (hM x).mpr ⟨(hK x h2).mp h1, h2⟩⟩
  refine ⟨hMem, fun hp => hN (hNd hp), fun hp x y hkx hky => ?_⟩
  by_cases hm : x ∈ t₁.leaves ∧ y ∈ t₁.leaves
  · rw [hSub hp x y hm.1 hm.2, hR (hNd hp) x y hkx hky]
  · have o1 : x ∉ t'.leaves ∨ y ∉ t'.leaves :=
      if hx : x ∈ t₁.leaves then .inr fun m => hm ⟨hx, ((hM y).mp m).1⟩ else .inl fun m => hx ((hM x).mp m).1
    have o2 : x ∉ tP.leaves ∨ y ∉ tP.leaves :=
      o1.elim (fun hx => .inl fun m => hx ((hMem x).mpr ⟨m, hkx⟩)) (fun hy => .inr fun m => hy ((hMem y).mpr ⟨m, hky⟩))
    rw [NNFTree.relTree_eq_none_of_not_mem _ o1, NNFTree.relTree_eq_none_of_not_mem _ o2]
private theorem eraseNNF_some_all (keep : Nat → Bool) :
    ∀ (t t' : NNFTree BVAtom), eraseNNF keep t = some t' →
      (∀ x, x ∈ t'.leaves ↔ x ∈ t.leaves ∧ keep x.id = true) ∧ (t.NoDup → t'.NoDup) ∧
      (t.NoDup → ∀ x y, keep x.id = true → keep y.id = true → t'.relTree x y = t.relTree x y)
  | .leaf a, t', h => by
      dsimp only [eraseNNF] at h; by_cases hk : keep a.id <;> simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      · cases h; refine ⟨fun x => by simp [NNFTree.leaves]; exact fun hx => hx ▸ hk, id, fun _ _ _ _ _ => rfl⟩
      · contradiction
  | .bin c l r, t', h => by
      dsimp only [eraseNNF] at h
      cases hl : eraseNNF keep l <;> cases hr : eraseNNF keep r <;>
        rw [hl, hr] at h <;> dsimp only [NNFTree.combineOpt] at h
      · contradiction
      · cases h; obtain ⟨hM, hN, hR⟩ := eraseNNF_some_all keep r t' hr
        exact eraseNNF_proj keep hM hN hR (fun x hkx => by
            simp only [NNFTree.leaves, List.mem_append]
            exact ⟨fun h => h.elim (fun m => by
              have := eraseNNF_none_mem keep hl x m; rw [this] at hkx; contradiction) id, .inr⟩)
          (fun h => (NNFTree.noDup_bin_iff.mp h).2.1) (fun h x y => NNFTree.relTree_bin_rr c h)
      · cases h; obtain ⟨hM, hN, hR⟩ := eraseNNF_some_all keep l t' hl
        exact eraseNNF_proj keep hM hN hR (fun x hkx => by
            simp only [NNFTree.leaves, List.mem_append]
            exact ⟨fun h => h.elim id (fun m => by
              have := eraseNNF_none_mem keep hr x m; rw [this] at hkx; contradiction), .inl⟩)
          (fun h => (NNFTree.noDup_bin_iff.mp h).1) (fun h x y => NNFTree.relTree_bin_ll c l r)
      · rename_i tl' tr'; cases h
        obtain ⟨hML, hNL, hRL⟩ := eraseNNF_some_all keep l tl' hl
        obtain ⟨hMR, hNR, hRR⟩ := eraseNNF_some_all keep r tr' hr
        have hNd : (NNFTree.bin c l r).NoDup → (NNFTree.bin c tl' tr').NoDup := fun hnd =>
          let d := NNFTree.noDup_bin_iff.mp hnd
          NNFTree.noDup_bin_iff.mpr ⟨hNL d.1, hNR d.2.1, fun a ha b hb => d.2.2 a ((hML a).mp ha).1 b ((hMR b).mp hb).1⟩
        have hMem : ∀ x, x ∈ (NNFTree.bin c tl' tr').leaves ↔ x ∈ (NNFTree.bin c l r).leaves ∧ keep x.id = true :=
          fun x => by
            dsimp only [NNFTree.leaves]; rw [List.mem_append, List.mem_append, hML x, hMR x]
            exact ⟨fun p => p.elim (fun a => ⟨.inl a.1, a.2⟩) (fun b => ⟨.inr b.1, b.2⟩),
              fun ⟨a, b⟩ => a.elim (fun l' => .inl ⟨l', b⟩) (fun r' => .inr ⟨r', b⟩)⟩
        refine ⟨hMem, hNd, fun hnd x y hkx hky => ?_⟩
        have hnd' := NNFTree.noDup_bin_iff.mp hnd; have hndSub := hNd hnd
        by_cases hm : x ∈ (NNFTree.bin c l r).leaves ∧ y ∈ (NNFTree.bin c l r).leaves
        · rcases hm with ⟨hx, hy⟩; dsimp only [NNFTree.leaves] at hx hy; rw [List.mem_append] at hx hy
          rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
          · rw [NNFTree.relTree_bin_ll c _ _ ((hML x).mpr ⟨hxl, hkx⟩) ((hML y).mpr ⟨hyl, hky⟩),
              NNFTree.relTree_bin_ll c l r hxl hyl]; exact hRL hnd'.1 x y hkx hky
          · rw [NNFTree.relTree_bin_lr c hndSub ((hML x).mpr ⟨hxl, hkx⟩) ((hMR y).mpr ⟨hyr, hky⟩),
              NNFTree.relTree_bin_lr c hnd hxl hyr]
          · rw [NNFTree.relTree_bin_rl c hndSub ((hMR x).mpr ⟨hxr, hkx⟩) ((hML y).mpr ⟨hyl, hky⟩),
              NNFTree.relTree_bin_rl c hnd hxr hyl]
          · rw [NNFTree.relTree_bin_rr c hndSub ((hMR x).mpr ⟨hxr, hkx⟩) ((hMR y).mpr ⟨hyr, hky⟩),
              NNFTree.relTree_bin_rr c hnd hxr hyr]; exact hRR hnd'.2.1 x y hkx hky
        · have o1 : x ∉ (NNFTree.bin c l r).leaves ∨ y ∉ (NNFTree.bin c l r).leaves :=
            if hx : x ∈ (NNFTree.bin c l r).leaves then .inr fun hy => hm ⟨hx, hy⟩ else .inl hx
          rw [NNFTree.relTree_eq_none_of_not_mem _ (o1.elim (fun hx => .inl fun m => hx ((hMem x).mp m).1)
            (fun hy => .inr fun m => hy ((hMem y).mp m).1)), NNFTree.relTree_eq_none_of_not_mem _ o1]
/-- Proposition 3.5 preserves `NoDupRaw`. -/
theorem noDupRaw_eraseById (keep : Nat → Bool) {s : BVStruct}
    (hnd : NNFTree.NoDupRaw BVAtom.dual s) : NNFTree.NoDupRaw BVAtom.dual (eraseAtomById keep s) := by
  dsimp only [NNFTree.NoDupRaw, NNFTree.ofRaw] at hnd ⊢; rw [normOfRaw_eraseAtomById]
  cases hn : NNFTree.normOfRaw BVAtom.dual true s with
  | none => trivial
  | some t => rw [hn] at hnd; simp only [Option.bind]; cases he : eraseNNF keep t with
    | none => trivial | some t' => exact (eraseNNF_some_all keep t t' he).2.1 hnd
/-- **Proposition 3.5 (`relRaw_eraseById`):** erasing atom IDs outside `keep` preserves the
relation web `relRaw` identically on all retained atoms. -/
theorem relRaw_eraseById (keep : Nat → Bool) {s : BVStruct} (hnd : NNFTree.NoDupRaw BVAtom.dual s)
    {x y : BVAtom} (hkx : keep x.id = true) (hky : keep y.id = true) :
    NNFTree.relRaw BVAtom.dual (eraseAtomById keep s) x y = NNFTree.relRaw BVAtom.dual s x y := by
  dsimp only [NNFTree.relRaw, NNFTree.ofRaw] at *; rw [normOfRaw_eraseAtomById]
  dsimp only [NNFTree.NoDupRaw, NNFTree.ofRaw] at hnd
  cases hn : NNFTree.normOfRaw BVAtom.dual true s with
  | none => rfl
  | some t =>
      rw [hn] at hnd; simp only [Option.bind]; cases he : eraseNNF keep t with
      | none =>
          dsimp only [NNFTree.relOpt]; symm; exact NNFTree.relTree_eq_none_of_not_mem t
            (.inl fun hx => by have := eraseNNF_none_mem keep he x hx; rw [this] at hkx; contradiction)
      | some t' => exact (eraseNNF_some_all keep t t' he).2.2 hnd x y hkx hky

/-! ### `KSForm` MLL Embedding (`PNP.DeepInference`) and Boolean Soundness -/

/-- Embed `KSForm` (multiplicative linear logic NNF formula) into `BVStruct` (`tt/ff ↦ ◦`). -/
def ksToBV : KSForm → BVStruct
  | .tt | .ff => .unit | .pos v => .leaf (.pos v) | .neg v => .leaf (.neg v)
  | .and φ ψ => .mkCopar (ksToBV φ) (ksToBV ψ) | .or φ ψ => .mkPar (ksToBV φ) (ksToBV ψ)
/-- Embed `KSCtx` deep formula contexts into `BVCtx`. -/
def ksCtxToBV : KSCtx → BVCtx
  | .hole => .hole | .andL C R => .connL .copar (ksCtxToBV C) (ksToBV R)
  | .andR L C => .connR .copar (ksToBV L) (ksCtxToBV C)
  | .orL C R => .connL .par (ksCtxToBV C) (ksToBV R) | .orR L C => .connR .par (ksToBV L) (ksCtxToBV C)
/-- `ksToBV` commutes with deep context filling. -/
@[simp] theorem ksToBV_fill (C : KSCtx) (φ : KSForm) : ksToBV (C.fill φ) = (ksCtxToBV C).fill (ksToBV φ) := by
  induction C with
  | hole => rfl | andL _ _ ih | andR _ _ ih | orL _ _ ih | orR _ _ ih => simp [KSCtx.fill, ksToBV, ksCtxToBV, ih]
/-- De Morgan dual of `KSForm` maps under `ksToBV` to `.neg (ksToBV φ)` modulo `BVEquiv`. -/
theorem ksToBV_dual (φ : KSForm) : BVEquiv (ksToBV φ.dual) (.neg (ksToBV φ)) := by
  induction φ with
  | tt | ff => exact .symm .negUnit | pos v => exact .symm (.negLeaf (BVAtom.pos v))
  | neg v => exact .symm (.negLeaf (BVAtom.neg v))
  | and _ _ ih₁ ih₂ => exact .trans (.congConn ih₁ ih₂) (.symm (.negConn .copar _ _))
  | or _ _ ih₁ ih₂ => exact .trans (.congConn ih₁ ih₂) (.symm (.negConn .par _ _))
/-- Predicate identifying the Multiplicative Linear Logic (with unit collapse) rules inside `CoSLocalRule`. -/
def isMLLRule : CoSLocalRule → Bool
  | .orComm _ _ | .andComm _ _ | .orAssocL _ _ _ | .orAssocR _ _ _ | .andAssocL _ _ _ | .andAssocR _ _ _
  | .orUnitIntro _ | .orUnitElim _ | .andUnitIntro _ | .andUnitElim _ | .ttOrIntro | .ttOrElim
  | .ffAndIntro | .ffAndElim | .switch _ _ _ | .aiDown _ => true
  | _ => false
/-- Predicate that every step in a `CoSDeriv` uses only MLL rules. -/
inductive CoSMLL {frag : CoSFrag} : {A B : KSForm} → CoSDeriv frag A B → Prop where
  | refl (A : KSForm) : CoSMLL (.refl A)
  | step {A B C : KSForm} (ctx : KSCtx) (r : CoSLocalRule) (hf : r.inFrag frag = true)
      (hp : A = ctx.fill r.prem) (hm : B = ctx.fill r.concl) (rest : CoSDeriv frag B C) :
      isMLLRule r = true → CoSMLL rest → CoSMLL (.step ctx r hf hp hm rest)
/-- Sound compilation of any MLL `CoSDeriv` into an explicit `BVDeriv`. -/
def mllDerivToBV {frag : CoSFrag} {A B : KSForm} : (d : CoSDeriv frag A B) → CoSMLL d → BVDeriv (ksToBV A) (ksToBV B)
  | .refl _, _ => .refl _
  | .step ctx r _ hp hm rest, hM =>
      let hr : isMLLRule r = true := by cases hM; assumption
      let dRest := mllDerivToBV rest (by cases hM; assumption)
      let dLocal : BVDeriv (ksToBV r.prem) (ksToBV r.concl) := match r, hr with
        | .orComm _ _, _ => .eqStep (.commPar _ _) (.refl _) | .andComm _ _, _ => .eqStep (.commCopar _ _) (.refl _)
        | .orAssocL _ _ _, _ => .eqStep (.assoc .par _ _ _) (.refl _)
        | .orAssocR _ _ _, _ => .eqStep (.symm (.assoc .par _ _ _)) (.refl _)
        | .andAssocL _ _ _, _ => .eqStep (.assoc .copar _ _ _) (.refl _)
        | .andAssocR _ _ _, _ => .eqStep (.symm (.assoc .copar _ _ _)) (.refl _)
        | .orUnitIntro _, _ => .eqStep (.symm (.unitR .par _)) (.refl _)
        | .orUnitElim _, _ => .eqStep (.unitR .par _) (.refl _)
        | .andUnitIntro _, _ => .eqStep (.symm (.unitR .copar _)) (.refl _)
        | .andUnitElim _, _ => .eqStep (.unitR .copar _) (.refl _)
        | .ttOrIntro, _ => .eqStep (.symm (.unitR .par .unit)) (.refl _)
        | .ttOrElim, _ => .eqStep (.unitR .par .unit) (.refl _)
        | .ffAndIntro, _ => .eqStep (.symm (.unitR .copar .unit)) (.refl _)
        | .ffAndElim, _ => .eqStep (.unitR .copar .unit) (.refl _)
        | .switch X Y Z, _ => BVDeriv.single (.switch (ksToBV X) (ksToBV Y) (ksToBV Z))
        | .aiDown v, _ => BVDeriv.single (.aiDown (.pos v))
      .eqStep (by rw [hp, ksToBV_fill]; exact .refl _)
        ((dLocal.inCtx (ksCtxToBV ctx)).trans (.eqStep (by rw [hm, ksToBV_fill]; exact .refl _) dRest))
/-- Forgetful projection from unit-free `NNFTree BVAtom` to `KSForm` (`seq ↦ or`). -/
def nnfToKS : NNFTree BVAtom → KSForm
  | .leaf a => if a.pol then .pos a.id else .neg a.id
  | .bin .par l r | .bin .seq l r => .or (nnfToKS l) (nnfToKS r)
  | .bin .copar l r => .and (nnfToKS l) (nnfToKS r)
/-- Forgetful projection from normalized `Option (NNFTree BVAtom)` to `KSForm` (`none ↦ .tt`). -/
def optToKS : Option (NNFTree BVAtom) → KSForm | none => .tt | some t => nnfToKS t
/-- Classical Boolean evaluation of a normalized `BVStruct` via `optToKS`. -/
def bvEval (α : Nat → Bool) (s : BVStruct) : Bool := (optToKS (NNFTree.ofRaw BVAtom.dual s)).eval α
private theorem bvEquiv_preserves_none_iff {s t : BVStruct} (h : BVEquiv s t) {p : Bool} :
    NNFTree.normOfRaw BVAtom.dual p s = none ↔ NNFTree.normOfRaw BVAtom.dual p t = none :=
  ⟨NNFTree.normOfRaw_none_equiv BVAtom.dual_dual h, NNFTree.normOfRaw_none_equiv BVAtom.dual_dual (.symm h)⟩
private theorem eval_opt_assoc (α : Nat → Bool) (c : Conn) (a b d : Option (NNFTree BVAtom)) :
    (optToKS (NNFTree.combineOpt c (NNFTree.combineOpt c a b) d)).eval α =
    (optToKS (NNFTree.combineOpt c a (NNFTree.combineOpt c b d))).eval α := by
  cases a <;> cases b <;> cases d <;> cases c <;>
    simp [NNFTree.combineOpt, optToKS, nnfToKS, KSForm.eval, Bool.and_assoc, Bool.or_assoc]
private theorem eval_opt_comm (α : Nat → Bool) {c : Conn} (hc : c ≠ .seq) (a b : Option (NNFTree BVAtom)) :
    (optToKS (NNFTree.combineOpt c a b)).eval α = (optToKS (NNFTree.combineOpt c b a)).eval α := by
  cases a <;> cases b <;> cases c <;>
    first | exact absurd rfl hc | simp [NNFTree.combineOpt, optToKS, nnfToKS, KSForm.eval, Bool.or_comm, Bool.and_comm]
private theorem eval_combineOpt_congr (α : Nat → Bool) (c : Conn) {o₁ o₁' o₂ o₂' : Option (NNFTree BVAtom)}
    (hn₁ : o₁ = none ↔ o₁' = none) (hn₂ : o₂ = none ↔ o₂' = none)
    (he₁ : (optToKS o₁).eval α = (optToKS o₁').eval α) (he₂ : (optToKS o₂).eval α = (optToKS o₂').eval α) :
    (optToKS (NNFTree.combineOpt c o₁ o₂)).eval α = (optToKS (NNFTree.combineOpt c o₁' o₂')).eval α := by
  cases o₁ with
  | none =>
      rw [hn₁.mp rfl]; cases o₂ with
      | none => rw [hn₂.mp rfl]
      | some t₂ => cases o₂' with
        | none => exact absurd (hn₂.mpr rfl) (by simp) | some t₂' => exact he₂
  | some t₁ => cases o₁' with
    | none => exact absurd (hn₁.mpr rfl) (by simp)
    | some t₁' => cases o₂ with
      | none => rw [hn₂.mp rfl]; exact he₁
      | some t₂ => cases o₂' with
        | none => exact absurd (hn₂.mpr rfl) (by simp)
        | some t₂' => cases c <;> simp_all [NNFTree.combineOpt, optToKS, nnfToKS, KSForm.eval]
/-- Figure 1 equivalence preserves `(optToKS (normOfRaw BVAtom.dual p s)).eval α`. -/
theorem bvEquiv_preserves_norm_eval (α : Nat → Bool) {p : Bool} {s t : BVStruct} (h : BVEquiv s t) :
    (optToKS (NNFTree.normOfRaw BVAtom.dual p s)).eval α =
    (optToKS (NNFTree.normOfRaw BVAtom.dual p t)).eval α := by
  induction h generalizing p with
  | refl _ => rfl | symm _ ih => exact (ih (p := p)).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ (p := p)).trans (ih₂ (p := p))
  | assoc _ _ _ _ => cases p <;> exact eval_opt_assoc α _ _ _ _
  | commPar _ _ | commCopar _ _ => cases p <;> exact eval_opt_comm α (by decide) _ _
  | unitL _ _ | unitR _ _ => cases p <;> dsimp only [NNFTree.normOfRaw] <;> cases NNFTree.normOfRaw _ _ _ <;> rfl
  | negUnit | negNeg _ => cases p <;> rfl
  | negLeaf a =>
      cases p <;> cases ha : a.pol <;> simp [NNFTree.normOfRaw, optToKS, nnfToKS, BVAtom.dual, ha, KSForm.eval]
  | negConn c _ _ => cases p <;> cases c <;> rfl
  | @congConn c _ _ _ _ hu hv ihl ihr =>
      cases p <;> exact eval_combineOpt_congr α _
        (bvEquiv_preserves_none_iff hu) (bvEquiv_preserves_none_iff hv) (ihl (p := _)) (ihr (p := _))
  | congNeg _ ih => exact ih (p := !p)
private theorem eval_combineOpt_mono_l (α : Nat → Bool) (c : Conn) {o₁ o₁' o₂ : Option (NNFTree BVAtom)}
    (hNE : o₁.isSome → o₁'.isSome) (hEv : (optToKS o₁).eval α = true → (optToKS o₁').eval α = true) :
    (optToKS (NNFTree.combineOpt c o₁ o₂)).eval α = true → (optToKS (NNFTree.combineOpt c o₁' o₂)).eval α = true := by
  cases o₁ <;> cases o₁' <;> cases o₂ <;> cases c <;>
    simp [NNFTree.combineOpt, optToKS, nnfToKS, KSForm.eval] at hNE hEv ⊢ <;>
    try simp_all <;> try (intro h; rcases h with h1 | h2 <;> simp_all)
private theorem eval_combineOpt_mono_r (α : Nat → Bool) (c : Conn) {o₁ o₂ o₂' : Option (NNFTree BVAtom)}
    (hNE : o₂.isSome → o₂'.isSome) (hEv : (optToKS o₂).eval α = true → (optToKS o₂').eval α = true) :
    (optToKS (NNFTree.combineOpt c o₁ o₂)).eval α = true → (optToKS (NNFTree.combineOpt c o₁ o₂')).eval α = true := by
  cases o₁ <;> cases o₂ <;> cases o₂' <;> cases c <;>
    simp [NNFTree.combineOpt, optToKS, nnfToKS, KSForm.eval] at hNE hEv ⊢ <;>
    try simp_all <;> try (intro h; rcases h with h1 | h2 <;> simp_all)
private theorem eval_qdown_local (α : Nat → Bool) (r t r' t' : Option (NNFTree BVAtom)) :
    (optToKS (NNFTree.combineOpt .seq (NNFTree.combineOpt .par r t) (NNFTree.combineOpt .par r' t'))).eval α =
    (optToKS (NNFTree.combineOpt .par (NNFTree.combineOpt .seq r r') (NNFTree.combineOpt .seq t t'))).eval α := by
  cases r <;> cases t <;> cases r' <;> cases t' <;>
    simp [NNFTree.combineOpt, optToKS, nnfToKS, KSForm.eval, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
private theorem isSome_combineOpt (c : Conn) (a b : Option (NNFTree BVAtom)) :
    (NNFTree.combineOpt c a b).isSome = (a.isSome || b.isSome) := by cases a <;> cases b <;> rfl
/-- Boolean soundness of `BVDeriv` via `KSForm` evaluation (`bvProvable_ks_eval`). -/
theorem bvDeriv_ks_eval {A B : BVStruct} (d : BVDeriv A B) (α : Nat → Bool) :
    bvEval α A = true → bvEval α B = true := by
  have hJoint : ∀ {X Y : BVStruct}, BVDeriv X Y →
      ((NNFTree.ofRaw BVAtom.dual X).isSome → (NNFTree.ofRaw BVAtom.dual Y).isSome) ∧
      (bvEval α X = true → bvEval α Y = true) := by
    intro X Y dXY
    have hCtxMono : ∀ (ctx : BVCtx) {u v : BVStruct},
        ((NNFTree.ofRaw BVAtom.dual u).isSome → (NNFTree.ofRaw BVAtom.dual v).isSome) →
        (bvEval α u = true → bvEval α v = true) →
        ((NNFTree.ofRaw BVAtom.dual (ctx.fill u)).isSome → (NNFTree.ofRaw BVAtom.dual (ctx.fill v)).isSome) ∧
        (bvEval α (ctx.fill u) = true → bvEval α (ctx.fill v) = true) := fun ctx _ _ hNE hEv => by
      induction ctx with
      | hole => exact ⟨hNE, hEv⟩
      | connL c _ rhs ih => exact ⟨fun hm => by
          simp only [RawCtx.fill, NNFTree.ofRaw, NNFTree.normOfRaw, isSome_combineOpt, Bool.or_eq_true] at hm ⊢
          exact hm.elim (fun h => .inl (ih.1 h)) .inr, eval_combineOpt_mono_l α c ih.1 ih.2⟩
      | connR c lhs _ ih => exact ⟨fun hm => by
          simp only [RawCtx.fill, NNFTree.ofRaw, NNFTree.normOfRaw, isSome_combineOpt, Bool.or_eq_true] at hm ⊢
          exact hm.elim .inl (fun h => .inr (ih.1 h)), eval_combineOpt_mono_r α c ih.1 ih.2⟩
    induction dXY with
    | refl _ => exact ⟨id, id⟩
    | eqStep h _ ih => exact ⟨fun hX => ih.1 (by
          cases hn : NNFTree.ofRaw BVAtom.dual _ with
          | none => have h1 := (bvEquiv_preserves_none_iff h).mpr hn; simp [NNFTree.ofRaw, h1] at hX
          | some _ => rfl),
        fun hX => ih.2 (by dsimp only [bvEval, NNFTree.ofRaw] at hX ⊢; rwa [← bvEquiv_preserves_norm_eval α h])⟩
    | step ctx r hs ht _ ih =>
        subst hs; subst ht
        have hLocal : ((NNFTree.ofRaw BVAtom.dual r.prem).isSome → (NNFTree.ofRaw BVAtom.dual r.concl).isSome) ∧
            (bvEval α r.prem = true → bvEval α r.concl = true) := by
          cases r with
          | aiDown a =>
              dsimp only [bvEval, BVRule.prem, BVRule.concl, NNFTree.ofRaw, NNFTree.normOfRaw, NNFTree.combineOpt]
              exact ⟨fun _ => rfl, fun _ => by
                cases a with | mk _ ap => cases ap <;> simp [optToKS, nnfToKS, KSForm.eval, BVAtom.dual]⟩
          | switch _ _ _ =>
              dsimp only [bvEval, BVRule.prem, BVRule.concl, NNFTree.ofRaw, NNFTree.normOfRaw]
              refine ⟨fun hm => by
                  simp only [isSome_combineOpt, Bool.or_eq_true] at hm ⊢; rcases hm with (h | h) | h <;> simp [h],
                fun hm => ?_⟩
              cases hR : NNFTree.normOfRaw BVAtom.dual true _ <;> cases hT : NNFTree.normOfRaw BVAtom.dual true _ <;>
                cases hU : NNFTree.normOfRaw BVAtom.dual true _ <;>
                simp_all [NNFTree.combineOpt, optToKS, nnfToKS, KSForm.eval] <;>
                (rcases hm with ⟨h1, h2⟩ | h3 <;> simp_all)
          | qDown _ _ _ _ =>
              dsimp only [bvEval, BVRule.prem, BVRule.concl, NNFTree.ofRaw, NNFTree.normOfRaw]
              exact ⟨fun hm => by
                  simp only [isSome_combineOpt, Bool.or_eq_true] at hm ⊢; rcases hm with (h | h) | (h | h) <;> simp [h],
                fun hm => by rwa [← eval_qdown_local α]⟩
        have hStep := hCtxMono ctx hLocal.1 hLocal.2; exact ⟨fun hm => ih.1 (hStep.1 hm), fun hm => ih.2 (hStep.2 hm)⟩
  exact (hJoint d).2
/-- Every `BVProvable` structure evaluates to `true` under `optToKS (NNFTree.ofRaw _)`. -/
theorem bvProvable_ks_eval {S : BVStruct} (h : BVProvable S) (α : Nat → Bool) :
    (optToKS (NNFTree.ofRaw BVAtom.dual S)).eval α = true := let ⟨d⟩ := h; bvDeriv_ks_eval d α rfl

end PNP.Tiu06

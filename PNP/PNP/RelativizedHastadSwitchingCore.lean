/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.BussHierarchyConservationBB

/-!
# Constructive Håstad `R⁺` / `R⁻` Block-Projection Switching & Multi-Level Collapse

This module formalizes the constructive combinatorial engine underlying the unconditional
relativized strict separation of the single-sorted Buss bounded arithmetic hierarchy
(`Sⁱ₂(α) ⊊ Tⁱ₂(α) ⊊ Sⁱ⁺¹₂(α)` for all `i ≥ 1`):

1. **Boolean Block Decision Trees, Bounded-Width DNFs, & Skewed Block Projections:**
   - Defines binary decision trees `BlockDT n α`, consistent normalized `w`-DNFs `BlockDNF`,
     DNF flattening from `BlockDT`, and skewed Håstad block projections `ProjOutcome D B Q P`
     in both `R⁺` (bottom-`OR`) and `R⁻` (bottom-`AND`) polarities.
2. **Constructive `R⁺` / `R⁻` Håstad Switching Lemma (Pure `Nat` Double-Counting):**
   - Defines Razborov's canonical decision-tree builder `buildCDT` and proves the injective
     encoding bound (`hastad_pos_switching_family` and dual `hastad_neg_switching_family`)
     with polynomial parameters `Q = 32 * w + 1`, `P = 8 * w + 1`.
3. **Uniform Chunk Collapse Across `d` Sipser Layers:**
   - Proves that every `d`-layer Sipser quantifier tree (`d ≥ 0`) collapses layer by layer under
     alternating `R⁺` / `R⁻` projections while preserving `≥ M_next` live blocks per parent
     chunk and collapsing any `2^{poly}` family of `Σ^b_k` / `Π^b_k` (`k ≤ d`) formulas and
     stratified `RelOraclePV1Func_i k` oracle computations into low-height `BlockDT`s.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedHastadSwitchingCore

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.RelativizedS22AndT22Calculi
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra
open PNP.BussHierarchyWitnessing

/-! ## Section 1: Decision Trees, Consistent `w`-DNFs, & Skewed Block Projections -/

/-- Boolean literal over `n` variables `(var : Fin n, pos : Bool)` representing `x_var` when
`pos = true` and `¬ x_var` when `pos = false`. -/
abbrev BlockLit (n : Nat) := Fin n × Bool

/-- Conjunction term of literals over `n` Boolean variables. -/
abbrev BlockTerm (n : Nat) := List (BlockLit n)

/-- Disjunction (`DNF`) of conjunction terms over `n` Boolean variables. -/
abbrev BlockDNF (n : Nat) := List (BlockTerm n)

/-- Evaluate a literal `l : BlockLit n` under Boolean assignment `v : Fin n → Bool`. -/
def evalBlockLit {n : Nat} (v : Fin n → Bool) (l : BlockLit n) : Bool :=
  if l.2 then v l.1 else !(v l.1)

/-- Evaluate a conjunction term `T : BlockTerm n` under `v : Fin n → Bool`. -/
def evalBlockTerm {n : Nat} (v : Fin n → Bool) (T : BlockTerm n) : Bool :=
  T.all (evalBlockLit v)

/-- Evaluate a `BlockDNF n` under `v : Fin n → Bool`. -/
def evalBlockDNF {n : Nat} (v : Fin n → Bool) (F : BlockDNF n) : Bool :=
  F.any (evalBlockTerm v)

/-- Evaluation of `evalBlockTerm` in terms of `List.all` / membership. -/
theorem evalBlockTerm_eq_true_iff {n : Nat} (v : Fin n → Bool) (T : BlockTerm n) :
    evalBlockTerm v T = true ↔ ∀ l ∈ T, evalBlockLit v l = true := by
  simp [evalBlockTerm, List.all_eq_true]

/-- Evaluation of `evalBlockDNF` in terms of membership. -/
theorem evalBlockDNF_eq_true_iff {n : Nat} (v : Fin n → Bool) (F : BlockDNF n) :
    evalBlockDNF v F = true ↔ ∃ T ∈ F, evalBlockTerm v T = true := by
  simp [evalBlockDNF, List.any_eq_true]

/-- Variable-disjointness predicate for a term `T : BlockTerm n` (at most one literal per variable). -/
def TermVarsNodup {n : Nat} (T : BlockTerm n) : Prop :=
  (T.map Prod.fst).Nodup

/-- Bounded width and variable-nodup invariant for a `BlockDNF n`. -/
def IsWidthDNF {n : Nat} (w : Nat) (F : BlockDNF n) : Prop :=
  ∀ T ∈ F, T.length ≤ w ∧ TermVarsNodup T

/-- Binary decision tree over `n` Boolean variables returning a value in `α`. -/
inductive BlockDT (n : Nat) (α : Type) : Type
  | leaf : α → BlockDT n α
  | node : Fin n → BlockDT n α → BlockDT n α → BlockDT n α
  deriving DecidableEq

/-- Evaluate a `BlockDT n α` on Boolean assignment `v : Fin n → Bool`. -/
def BlockDT.eval {n : Nat} {α : Type} (v : Fin n → Bool) : BlockDT n α → α
  | .leaf a => a
  | .node i l r => if v i then r.eval v else l.eval v

/-- Decision-tree height (maximum number of variable queries on any root-to-leaf path). -/
def BlockDT.height {n : Nat} {α : Type} : BlockDT n α → Nat
  | .leaf _ => 0
  | .node _ l r => 1 + max l.height r.height

/-- Compose a decision tree `dt : BlockDT n α` with continuation `k : α → BlockDT n β`. -/
def BlockDT.bind {n : Nat} {α β : Type} (k : α → BlockDT n β) : BlockDT n α → BlockDT n β
  | .leaf a => k a
  | .node i l r => .node i (l.bind k) (r.bind k)

/-- Semantics of `BlockDT.bind`. -/
@[simp] theorem BlockDT.eval_bind {n : Nat} {α β : Type} (v : Fin n → Bool)
    (k : α → BlockDT n β) :
    ∀ dt : BlockDT n α, (dt.bind k).eval v = (k (dt.eval v)).eval v
  | .leaf _ => rfl
  | .node i l r => by
      dsimp only [BlockDT.bind, BlockDT.eval]
      cases v i <;> simp [BlockDT.eval_bind]

/-- Height bound for `BlockDT.bind`. -/
theorem BlockDT.height_bind_le {n : Nat} {α β : Type} (k : α → BlockDT n β) (hK : Nat)
    (hk : ∀ a, (k a).height ≤ hK) :
    ∀ dt : BlockDT n α, (dt.bind k).height ≤ dt.height + hK
  | .leaf a => by simpa [BlockDT.bind, BlockDT.height] using hk a
  | .node _ l r => by
      have hl := BlockDT.height_bind_le k hK hk l
      have hr := BlockDT.height_bind_le k hK hk r
      dsimp only [BlockDT.bind, BlockDT.height]
      omega

/-- Map a function over the leaves of a `BlockDT n α`. -/
def BlockDT.map {n : Nat} {α β : Type} (f : α → β) : BlockDT n α → BlockDT n β
  | .leaf a => .leaf (f a)
  | .node i l r => .node i (l.map f) (r.map f)

/-- Semantics of `BlockDT.map`. -/
@[simp] theorem BlockDT.eval_map {n : Nat} {α β : Type} (v : Fin n → Bool) (f : α → β) :
    ∀ dt : BlockDT n α, (dt.map f).eval v = f (dt.eval v)
  | .leaf _ => rfl
  | .node i l r => by
      dsimp only [BlockDT.map, BlockDT.eval]
      cases v i <;> simp [BlockDT.eval_map]

/-- Height invariance of `BlockDT.map`. -/
@[simp] theorem BlockDT.height_map {n : Nat} {α β : Type} (f : α → β) :
    ∀ dt : BlockDT n α, (dt.map f).height = dt.height
  | .leaf _ => rfl
  | .node _ l r => by simp [BlockDT.map, BlockDT.height, BlockDT.height_map]

/-- Boolean negation of a `BlockDT n Bool`. -/
def BlockDT.not {n : Nat} (dt : BlockDT n Bool) : BlockDT n Bool :=
  dt.map Bool.not

/-- Semantics of `BlockDT.not`. -/
@[simp] theorem BlockDT.eval_not {n : Nat} (v : Fin n → Bool) (dt : BlockDT n Bool) :
    dt.not.eval v = !(dt.eval v) := by
  simp [BlockDT.not]

/-- Conjunction of two `BlockDT n Bool` trees. -/
def BlockDT.and {n : Nat} (d₁ d₂ : BlockDT n Bool) : BlockDT n Bool :=
  d₁.bind (fun b => if b then d₂ else .leaf false)

/-- Semantics of `BlockDT.and`. -/
@[simp] theorem BlockDT.eval_and {n : Nat} (v : Fin n → Bool) (d₁ d₂ : BlockDT n Bool) :
    (d₁.and d₂).eval v = (d₁.eval v && d₂.eval v) := by
  simp only [BlockDT.and, BlockDT.eval_bind]
  cases d₁.eval v <;> rfl

/-- Height bound for `BlockDT.and`. -/
theorem BlockDT.height_and_le {n : Nat} (d₁ d₂ : BlockDT n Bool) :
    (d₁.and d₂).height ≤ d₁.height + d₂.height :=
  BlockDT.height_bind_le _ d₂.height (fun b => by cases b <;> simp [BlockDT.height]) d₁

/-- Disjunction of two `BlockDT n Bool` trees. -/
def BlockDT.or {n : Nat} (d₁ d₂ : BlockDT n Bool) : BlockDT n Bool :=
  d₁.bind (fun b => if b then .leaf true else d₂)

/-- Semantics of `BlockDT.or`. -/
@[simp] theorem BlockDT.eval_or {n : Nat} (v : Fin n → Bool) (d₁ d₂ : BlockDT n Bool) :
    (d₁.or d₂).eval v = (d₁.eval v || d₂.eval v) := by
  simp only [BlockDT.or, BlockDT.eval_bind]
  cases d₁.eval v <;> rfl

/-- Height bound for `BlockDT.or`. -/
theorem BlockDT.height_or_le {n : Nat} (d₁ d₂ : BlockDT n Bool) :
    (d₁.or d₂).height ≤ d₁.height + d₂.height :=
  BlockDT.height_bind_le _ d₂.height (fun b => by cases b <;> simp [BlockDT.height]) d₁

/-- Re-index the query variables of a `BlockDT n α` along a map `f : Fin n → Option (Fin m ⊕ Bool)`.
Variables mapped to `Sum.inr b` are immediately fixed to Boolean `b`, while variables mapped to
`Sum.inl j` query residual variable `j`. -/
def BlockDT.reIndex {n m : Nat} {α : Type} (f : Fin n → Fin m ⊕ Bool) :
    BlockDT n α → BlockDT m α
  | .leaf a => .leaf a
  | .node i l r =>
      match f i with
      | .inl j => .node j (l.reIndex f) (r.reIndex f)
      | .inr true => r.reIndex f
      | .inr false => l.reIndex f

private theorem eval_reIndex_step {n m : Nat} {α : Type} (f : Fin n → Fin m ⊕ Bool)
    (v : Fin m → Bool) (i : Fin n) (l r : BlockDT n α)
    (hl : (l.reIndex f).eval v =
      l.eval (fun k => match f k with | .inl j => v j | .inr b => b))
    (hr : (r.reIndex f).eval v =
      r.eval (fun k => match f k with | .inl j => v j | .inr b => b)) :
    ∀ (x : Fin m ⊕ Bool), f i = x →
      (match x with
        | .inl j => BlockDT.node j (l.reIndex f) (r.reIndex f)
        | .inr true => r.reIndex f
        | .inr false => l.reIndex f).eval v =
      if (match f i with | .inl j => v j | .inr b => b) then
        r.eval (fun k => match f k with | .inl j => v j | .inr b => b)
      else
        l.eval (fun k => match f k with | .inl j => v j | .inr b => b)
  | .inl j, hx => by simp [BlockDT.eval, hx, hl, hr]
  | .inr true, hx => by simp [hx, hr]
  | .inr false, hx => by simp [hx, hl]

/-- Semantics of `BlockDT.reIndex`. -/
@[simp] theorem BlockDT.eval_reIndex {n m : Nat} {α : Type} (f : Fin n → Fin m ⊕ Bool)
    (v : Fin m → Bool) :
    ∀ dt : BlockDT n α,
      (dt.reIndex f).eval v =
        dt.eval (fun i => match f i with | .inl j => v j | .inr b => b)
  | .leaf _ => rfl
  | .node i l r =>
      eval_reIndex_step f v i l r
        (BlockDT.eval_reIndex f v l) (BlockDT.eval_reIndex f v r) (f i) rfl

/-- Height never increases under `BlockDT.reIndex`. -/
theorem BlockDT.height_reIndex_le {n m : Nat} {α : Type} (f : Fin n → Fin m ⊕ Bool) :
    ∀ dt : BlockDT n α, (dt.reIndex f).height ≤ dt.height
  | .leaf _ => Nat.le_refl 0
  | .node i l r => by
      have hl := BlockDT.height_reIndex_le f l
      have hr := BlockDT.height_reIndex_le f r
      dsimp only [BlockDT.reIndex, BlockDT.height]
      split
      · simp only [BlockDT.height]; omega
      · omega
      · omega

private def flattenAux {n : Nat} (acc : BlockTerm n) : BlockDT n Bool → BlockDNF n
  | .leaf true => [acc.reverse]
  | .leaf false => []
  | .node i l r =>
      match acc.find? (fun p => decide (p.1 = i)) with
      | some (_, false) => flattenAux acc l
      | some (_, true) => flattenAux acc r
      | none => flattenAux ((i, false) :: acc) l ++ flattenAux ((i, true) :: acc) r

/-- Convert any `BlockDT n Bool` into an equivalent normalized `IsWidthDNF dt.height` `BlockDNF`. -/
def BlockDT.toDNF {n : Nat} (dt : BlockDT n Bool) : BlockDNF n :=
  flattenAux [] dt

private theorem flattenAux_spec {n : Nat} :
    ∀ (dt : BlockDT n Bool) (acc : BlockTerm n),
      (acc.map Prod.fst).Nodup →
      ∀ T ∈ flattenAux acc dt,
        (∀ p ∈ acc, p ∈ T) ∧ T.length ≤ acc.length + dt.height ∧ TermVarsNodup T
  | .leaf false, _, _ => fun _ h => by simp [flattenAux] at h
  | .leaf true, acc, hnd => fun T h => by
      simp only [flattenAux, List.mem_singleton] at h
      subst h
      refine ⟨fun p hp => List.mem_reverse.mpr hp, ?_, ?_⟩
      · simp [BlockDT.height]
      · dsimp only [TermVarsNodup]
        rw [List.map_reverse]
        exact List.nodup_reverse.mpr hnd
  | .node i l r, acc, hnd => fun T hT => by
      dsimp only [flattenAux] at hT
      cases hf : acc.find? (fun p => decide (p.1 = i)) with
      | some q =>
          rw [hf] at hT
          rcases q with ⟨i₀, b₀⟩
          cases b₀
          · obtain ⟨hm, hlen, hnd'⟩ := flattenAux_spec l acc hnd T hT
            refine ⟨hm, Nat.le_trans hlen ?_, hnd'⟩
            simp only [BlockDT.height]; omega
          · obtain ⟨hm, hlen, hnd'⟩ := flattenAux_spec r acc hnd T hT
            refine ⟨hm, Nat.le_trans hlen ?_, hnd'⟩
            simp only [BlockDT.height]; omega
      | none =>
          rw [hf] at hT
          have hnot : i ∉ acc.map Prod.fst := by
            intro hm
            obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hm
            have hne := List.find?_eq_none.mp hf p hp
            simp [hpi] at hne
          rcases List.mem_append.mp hT with hl | hr
          · obtain ⟨hm, hlen, hnd'⟩ := flattenAux_spec l ((i, false) :: acc)
              (List.nodup_cons.mpr ⟨hnot, hnd⟩) T hl
            refine ⟨fun p hp => hm p (List.mem_cons_of_mem _ hp), Nat.le_trans hlen ?_, hnd'⟩
            simp only [List.length_cons, BlockDT.height]; omega
          · obtain ⟨hm, hlen, hnd'⟩ := flattenAux_spec r ((i, true) :: acc)
              (List.nodup_cons.mpr ⟨hnot, hnd⟩) T hr
            refine ⟨fun p hp => hm p (List.mem_cons_of_mem _ hp), Nat.le_trans hlen ?_, hnd'⟩
            simp only [List.length_cons, BlockDT.height]; omega

private theorem flattenAux_eval {n : Nat} (v : Fin n → Bool) :
    ∀ (dt : BlockDT n Bool) (acc : BlockTerm n),
      (∀ p ∈ acc, evalBlockLit v p = true) →
      (acc.map Prod.fst).Nodup →
      evalBlockDNF v (flattenAux acc dt) = dt.eval v
  | .leaf b, acc, hacc, _ => by
      cases b
      · simp [flattenAux, evalBlockDNF, BlockDT.eval]
      · simp only [flattenAux, evalBlockDNF, List.any_cons, List.any_nil, Bool.or_false,
          BlockDT.eval, evalBlockTerm, List.all_eq_true, List.mem_reverse]
        exact fun p hp => hacc p hp
  | .node i l r, acc, hacc, hnd => by
      dsimp only [flattenAux, BlockDT.eval]
      cases hf : acc.find? (fun p => decide (p.1 = i)) with
      | some q =>
          have hmem : q ∈ acc := List.mem_of_find?_eq_some hf
          have hqi : q.1 = i := of_decide_eq_true
            (List.find?_some (p := fun (p : BlockLit n) => decide (p.1 = i)) hf)
          have hsat : evalBlockLit v q = true := hacc q hmem
          rcases q with ⟨i₀, b₀⟩
          dsimp only at hqi
          subst hqi
          cases b₀ with
          | false =>
              have hvi : v i₀ = false := by simpa [evalBlockLit] using hsat
              simp only [hvi]
              exact flattenAux_eval v l acc hacc hnd
          | true =>
              have hvi : v i₀ = true := by simpa [evalBlockLit] using hsat
              simp only [hvi]
              exact flattenAux_eval v r acc hacc hnd
      | none =>
          have hnot : i ∉ acc.map Prod.fst := by
            intro hm
            obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hm
            have hne := List.find?_eq_none.mp hf p hp
            simp [hpi] at hne
          have hndl : (((i, false) :: acc).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hndr : (((i, true) :: acc).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          simp only [evalBlockDNF, List.any_append]
          change (evalBlockDNF v (flattenAux ((i, false) :: acc) l) ||
            evalBlockDNF v (flattenAux ((i, true) :: acc) r)) =
            if v i then r.eval v else l.eval v
          cases hvi : v i with
          | false =>
              have hl := flattenAux_eval v l ((i, false) :: acc) (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · simp [evalBlockLit, hvi]
                · exact hacc p hp') hndl
              have hr0 : evalBlockDNF v (flattenAux ((i, true) :: acc) r) = false := by
                rw [Bool.eq_false_iff]; intro ht
                obtain ⟨T, hT, hTv⟩ := (evalBlockDNF_eq_true_iff v _).mp ht
                have hmem := (flattenAux_spec r ((i, true) :: acc) hndr T hT).1 (i, true)
                  List.mem_cons_self
                have hlit := (evalBlockTerm_eq_true_iff v T).mp hTv (i, true) hmem
                simp [evalBlockLit, hvi] at hlit
              simp only [hr0, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; exact hl
          | true =>
              have hr := flattenAux_eval v r ((i, true) :: acc) (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp'
                · simp [evalBlockLit, hvi]
                · exact hacc p hp') hndr
              have hl0 : evalBlockDNF v (flattenAux ((i, false) :: acc) l) = false := by
                rw [Bool.eq_false_iff]; intro ht
                obtain ⟨T, hT, hTv⟩ := (evalBlockDNF_eq_true_iff v _).mp ht
                have hmem := (flattenAux_spec l ((i, false) :: acc) hndl T hT).1 (i, false)
                  List.mem_cons_self
                have hlit := (evalBlockTerm_eq_true_iff v T).mp hTv (i, false) hmem
                simp [evalBlockLit, hvi] at hlit
              simp only [hl0, Bool.false_or, ↓reduceIte]; exact hr

/-- `BlockDT.toDNF dt` has width `≤ dt.height` and deduplicated literals in every term. -/
theorem BlockDT.toDNF_isWidthDNF {n : Nat} (dt : BlockDT n Bool) :
    IsWidthDNF dt.height dt.toDNF := by
  intro T hT
  have hsp := flattenAux_spec dt [] List.nodup_nil T hT
  exact ⟨by simpa using hsp.2.1, hsp.2.2⟩

/-- `BlockDT.toDNF dt` evaluates identically to `dt` on every input `v : Fin n → Bool`. -/
@[simp] theorem BlockDT.eval_toDNF {n : Nat} (v : Fin n → Bool) (dt : BlockDT n Bool) :
    evalBlockDNF v dt.toDNF = dt.eval v :=
  flattenAux_eval v dt [] (fun _ h => nomatch h) List.nodup_nil

/-! ## Section 2: Constructive Counting, Block Projections, & Håstad `R⁺`/`R⁻` Switching -/

/-- Enumerate all functions `Fin D → α` drawn from `xs : List α`. -/
def enumFun {α : Type} : (D : Nat) → List α → List (Fin D → α)
  | 0, _ => [Fin.elim0]
  | D + 1, xs => xs.flatMap fun a => (enumFun D xs).map (Fin.cases a)

private theorem sum_map_const' {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ rest ih => simp [List.map_cons, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Length of `enumFun D xs` is `xs.length ^ D`. -/
theorem enumFun_length {α : Type} (xs : List α) :
    ∀ D : Nat, (enumFun D xs).length = xs.length ^ D
  | 0 => rfl
  | D + 1 => by
      dsimp only [enumFun]
      rw [List.length_flatMap]
      have hconst : (xs.map fun (a : α) =>
          (List.map (Fin.cases (motive := fun _ => α) a) (enumFun D xs)).length) =
          xs.map (fun _ => xs.length ^ D) := by
        apply List.map_congr_left
        intro a _
        rw [List.length_map, enumFun_length xs D]
      rw [hconst, sum_map_const', Nat.pow_succ, Nat.mul_comm]

/-- Membership characterization of `enumFun D xs`. -/
theorem mem_enumFun {α : Type} (xs : List α) :
    ∀ (D : Nat) (f : Fin D → α), f ∈ enumFun D xs ↔ ∀ i, f i ∈ xs
  | 0, f => by
      simp only [enumFun, List.mem_singleton]
      constructor
      · intro hf i; exact i.elim0
      · intro _; funext i; exact i.elim0
  | D + 1, f => by
      simp only [enumFun, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨a, ha, g, hg, rfl⟩ i
        cases i using Fin.cases with
        | zero => exact ha
        | succ j => exact (mem_enumFun xs D g).mp hg j
      · intro hf
        refine ⟨f 0, hf 0, fun j => f j.succ, (mem_enumFun xs D _).mpr (fun j => hf j.succ), ?_⟩
        funext i; cases i using Fin.cases <;> rfl

private theorem finCases_inj {α : Type} {D : Nat} {a₁ a₂ : α} {g₁ g₂ : Fin D → α}
    (h : Fin.cases (motive := fun _ => α) a₁ g₁ = Fin.cases a₂ g₂) : a₁ = a₂ ∧ g₁ = g₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrFun h 0
  · funext j; simpa using congrFun h j.succ

/-- Disjoint `flatMap` over a `Nodup` list preserves `Nodup`. -/
theorem nodup_flatMap_of_disjoint {α β : Type} {L : List α} {g : α → List β}
    (hL : L.Nodup) (hg : ∀ a ∈ L, (g a).Nodup)
    (hdisj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, a₁ ≠ a₂ → ∀ y ∈ g a₁, y ∉ g a₂) :
    (L.flatMap g).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rcases List.nodup_cons.mp hL with ⟨ha_not, hrest⟩
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hg a List.mem_cons_self,
        ih hrest (fun x hx => hg x (List.mem_cons_of_mem _ hx))
          (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)), ?_⟩
      intro y hy₁ y₂ hy₂ heq
      subst heq
      rw [List.mem_flatMap] at hy₂
      rcases hy₂ with ⟨a', ha', hya'⟩
      have hne : a ≠ a' := fun he => ha_not (he ▸ ha')
      exact hdisj a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') hne y hy₁ hya'

/-- `enumFun D xs` is `Nodup` whenever `xs` is `Nodup`. -/
theorem enumFun_nodup {α : Type} {xs : List α} (hxs : xs.Nodup) :
    ∀ D : Nat, (enumFun D xs).Nodup
  | 0 => List.nodup_singleton _
  | D + 1 => by
      dsimp only [enumFun]
      apply nodup_flatMap_of_disjoint hxs
      · intro a _
        exact (enumFun_nodup hxs D).map (fun g₁ g₂ h => (finCases_inj h).2)
      · intro a₁ _ a₂ _ hne y hy₁ hy₂
        rw [List.mem_map] at hy₁ hy₂
        rcases hy₁ with ⟨g₁, _, rfl⟩
        rcases hy₂ with ⟨g₂, _, heq⟩
        exact hne (finCases_inj heq).1.symm

/-- Pigeonhole bound: an injection from a `Nodup` list `L₁` into a `Nodup` list `L₂` gives
`L₁.length ≤ L₂.length`. -/
theorem nodup_length_le_of_inj {α β : Type} [DecidableEq β]
    {L₁ : List α} {L₂ : List β} (h₁ : L₁.Nodup) (h₂ : L₂.Nodup)
    (f : α → β) (hmem : ∀ a ∈ L₁, f a ∈ L₂)
    (hinj : ∀ a₁ ∈ L₁, ∀ a₂ ∈ L₁, f a₁ = f a₂ → a₁ = a₂) :
    L₁.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => simp
  | cons a rest ih =>
      rcases List.nodup_cons.mp h₁ with ⟨ha_not, hrest⟩
      have hfa : f a ∈ L₂ := hmem a List.mem_cons_self
      have hlen : (L₂.erase (f a)).length + 1 = L₂.length := by
        rw [List.length_erase_of_mem hfa]
        have hp : 0 < L₂.length := List.length_pos_of_mem hfa
        omega
      have hstep := ih hrest (h₂.erase (f a))
        (fun x hx => by
          have hfx : f x ∈ L₂ := hmem x (List.mem_cons_of_mem _ hx)
          have hne : f x ≠ f a := fun he => ha_not ((hinj x (List.mem_cons_of_mem _ hx) a
            List.mem_cons_self he) ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr hfx)
        (fun x hx y hy he => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) he)
      simp only [List.length_cons]
      omega

/-- Disjointness-based `flatMap` length sum equality. -/
theorem flatMap_length_sum {α β : Type} (L : List α) (g : α → List β) :
    (L.flatMap g).length = (L.map (fun a => (g a).length)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]

/-- Bijection between `Fin (D * B)` and `Fin D × Fin B` for positive block size `0 < B`. -/
def splitBlockIdx {D B : Nat} (hB : 0 < B) (i : Fin (D * B)) : Fin D × Fin B :=
  (⟨i.1 / B, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (Nat.mul_comm D B))⟩,
   ⟨i.1 % B, Nat.mod_lt i.1 hB⟩)

/-- Inverse of `splitBlockIdx`: packs `(b, j) : Fin D × Fin B` into `Fin (D * B)`. -/
def joinBlockIdx {D B : Nat} (b : Fin D) (j : Fin B) : Fin (D * B) :=
  ⟨b.1 * B + j.1, by
    have h1 : b.1 + 1 ≤ D := b.2
    calc b.1 * B + j.1 < b.1 * B + B := Nat.add_lt_add_left j.2 _
      _ = (b.1 + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ D * B := Nat.mul_le_mul_right B h1⟩

/-- Left inverse `splitBlockIdx (joinBlockIdx b j) = (b, j)`. -/
@[simp] theorem splitBlockIdx_joinBlockIdx {D B : Nat} (hB : 0 < B) (b : Fin D) (j : Fin B) :
    splitBlockIdx hB (joinBlockIdx b j) = (b, j) := by
  apply Prod.ext
  · apply Fin.ext
    simp only [splitBlockIdx, joinBlockIdx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt j.2, Nat.zero_add]
  · apply Fin.ext
    simp only [splitBlockIdx, joinBlockIdx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Right inverse `joinBlockIdx (splitBlockIdx i).1 (splitBlockIdx i).2 = i`. -/
@[simp] theorem joinBlockIdx_splitBlockIdx {D B : Nat} (hB : 0 < B) (i : Fin (D * B)) :
    joinBlockIdx (splitBlockIdx hB i).1 (splitBlockIdx hB i).2 = i := by
  apply Fin.ext
  simp only [joinBlockIdx, splitBlockIdx]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Split-indexed literal `(block : Fin D, coord : Fin B, pos : Bool)`. -/
abbrev SplitLit (D B : Nat) := (Fin D × Fin B) × Bool

/-- Split-indexed conjunction term. -/
abbrev SplitTerm (D B : Nat) := List (SplitLit D B)

/-- Split-indexed DNF over `D` blocks of size `B`. -/
abbrev SplitDNF (D B : Nat) := List (SplitTerm D B)

/-- Evaluate a `SplitLit D B` under Boolean assignment `v : Fin D → Fin B → Bool`. -/
def evalSplitLit {D B : Nat} (v : Fin D → Fin B → Bool) (l : SplitLit D B) : Bool :=
  if l.2 then v l.1.1 l.1.2 else !(v l.1.1 l.1.2)

/-- Evaluate a `SplitTerm D B`. -/
def evalSplitTerm {D B : Nat} (v : Fin D → Fin B → Bool) (T : SplitTerm D B) : Bool :=
  T.all (evalSplitLit v)

/-- Evaluate a `SplitDNF D B`. -/
def evalSplitDNF {D B : Nat} (v : Fin D → Fin B → Bool) (F : SplitDNF D B) : Bool :=
  F.any (evalSplitTerm v)

/-- Variable-disjointness and width `≤ w` for a `SplitDNF D B`. -/
def IsSplitWidthDNF {D B : Nat} (w : Nat) (F : SplitDNF D B) : Prop :=
  ∀ T ∈ F, T.length ≤ w ∧ (T.map Prod.fst).Nodup

/-- Convert a flat `BlockDNF (D * B)` to `SplitDNF D B` preserving width and `Nodup`. -/
def toSplitDNF {D B : Nat} (hB : 0 < B) (F : BlockDNF (D * B)) : SplitDNF D B :=
  F.map (List.map fun l => (splitBlockIdx hB l.1, l.2))

/-- `toSplitDNF` preserves evaluation. -/
theorem evalSplitDNF_toSplitDNF {D B : Nat} (hB : 0 < B) (F : BlockDNF (D * B))
    (v : Fin D → Fin B → Bool) :
    evalSplitDNF v (toSplitDNF hB F) =
      evalBlockDNF (fun idx => v (splitBlockIdx hB idx).1 (splitBlockIdx hB idx).2) F := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalSplitDNF, toSplitDNF, evalBlockDNF, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, hTv⟩
    refine ⟨T, hT, ?_⟩
    simpa [evalSplitTerm, evalBlockTerm, evalSplitLit, evalBlockLit] using hTv
  · rintro ⟨T, hT, hTv⟩
    refine ⟨_, ⟨T, hT, rfl⟩, ?_⟩
    simpa [evalSplitTerm, evalBlockTerm, evalSplitLit, evalBlockLit] using hTv

/-- `toSplitDNF` preserves `IsWidthDNF`. -/
theorem isSplitWidthDNF_toSplitDNF {D B w : Nat} (hB : 0 < B) {F : BlockDNF (D * B)}
    (hF : IsWidthDNF w F) : IsSplitWidthDNF w (toSplitDNF hB F) := by
  intro T' hT'
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hT'
  obtain ⟨hlen, hnd⟩ := hF T hT
  refine ⟨by simpa using hlen, ?_⟩
  rw [List.map_map]
  have hnd' : ((T.map Prod.fst).map (splitBlockIdx hB)).Nodup :=
    hnd.map (fun x₁ x₂ hx => by
      have h2 := congrArg (fun p : Fin D × Fin B => joinBlockIdx p.1 p.2) hx
      simpa [joinBlockIdx_splitBlockIdx hB] using h2)
  simpa [List.map_map, Function.comp_def] using hnd'

/-- Single-block Håstad skewed projection outcome `(s_b : Fin Q, c_b : Fin B → Fin P)`. -/
abbrev SingleBlockProj (B Q P : Nat) := Fin Q × (Fin B → Fin P)

/-- Global `D`-block Håstad skewed projection outcome `Fin D → SingleBlockProj B Q P`. -/
abbrev ProjOutcome (D B Q P : Nat) := Fin D → SingleBlockProj B Q P

/-- Enumerate all single-block projection outcomes `SingleBlockProj B Q P` without duplicates. -/
def allSingleBlockProjs (B Q P : Nat) : List (SingleBlockProj B Q P) :=
  (List.finRange Q).flatMap fun q => (enumFun B (List.finRange P)).map (q, ·)

/-- Cardinality of `allSingleBlockProjs B Q P` equals `Q * P ^ B`. -/
theorem allSingleBlockProjs_length (B Q P : Nat) :
    (allSingleBlockProjs B Q P).length = Q * P ^ B := by
  dsimp only [allSingleBlockProjs]
  rw [flatMap_length_sum]
  have hc : ((List.finRange Q).map fun (q : Fin Q) =>
      ((enumFun B (List.finRange P)).map (q, ·)).length) =
      (List.finRange Q).map (fun _ => P ^ B) := by
    apply List.map_congr_left
    intro q _
    rw [List.length_map, enumFun_length, List.length_finRange]
  rw [hc, sum_map_const', List.length_finRange]

/-- `allSingleBlockProjs B Q P` contains every element of `SingleBlockProj B Q P`. -/
theorem mem_allSingleBlockProjs (B Q P : Nat) (o : SingleBlockProj B Q P) :
    o ∈ allSingleBlockProjs B Q P := by
  simp only [allSingleBlockProjs, List.mem_flatMap, List.mem_map, List.mem_finRange]
  exact ⟨o.1, trivial, o.2, (mem_enumFun _ B o.2).mpr (fun _ => List.mem_finRange _), Prod.mk.eta⟩

/-- `allSingleBlockProjs B Q P` is duplicate-free. -/
theorem allSingleBlockProjs_nodup (B Q P : Nat) : (allSingleBlockProjs B Q P).Nodup := by
  apply nodup_flatMap_of_disjoint (List.nodup_finRange Q)
  · intro q _
    exact (enumFun_nodup (List.nodup_finRange P) B).map (fun _ _ h => (Prod.mk.inj h).2)
  · intro q₁ _ q₂ _ hne o h₁ h₂
    rw [List.mem_map] at h₁ h₂
    rcases h₁ with ⟨c₁, _, rfl⟩
    rcases h₂ with ⟨c₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Enumerate all `D`-block projection outcomes `ProjOutcome D B Q P`. -/
def allProjOutcomes (D B Q P : Nat) : List (ProjOutcome D B Q P) :=
  enumFun D (allSingleBlockProjs B Q P)

/-- Cardinality of `allProjOutcomes D B Q P` equals `(Q * P ^ B) ^ D`. -/
theorem allProjOutcomes_length (D B Q P : Nat) :
    (allProjOutcomes D B Q P).length = (Q * P ^ B) ^ D := by
  rw [allProjOutcomes, enumFun_length, allSingleBlockProjs_length]

/-- Every `π : ProjOutcome D B Q P` belongs to `allProjOutcomes D B Q P`. -/
theorem mem_allProjOutcomes (D B Q P : Nat) (π : ProjOutcome D B Q P) :
    π ∈ allProjOutcomes D B Q P :=
  (mem_enumFun _ D π).mpr (fun _ => mem_allSingleBlockProjs B Q P _)

/-- `allProjOutcomes D B Q P` is duplicate-free. -/
theorem allProjOutcomes_nodup (D B Q P : Nat) : (allProjOutcomes D B Q P).Nodup :=
  enumFun_nodup (allSingleBlockProjs_nodup B Q P) D

/-- Evaluate original variable `(b, j)` under projection `π : ProjOutcome D B Q P`
(`isPos = true` for `R⁺` with `0` background and `1` block-fill; `isPos = false` for `R⁻` with
`1` background and `0` block-fill) and residual assignment `y : Fin D → Bool`. -/
def evalProjVar {D B Q P : Nat} (isPos : Bool) (π : ProjOutcome D B Q P)
    (y : Fin D → Bool) (b : Fin D) (j : Fin B) : Bool :=
  if isPos then
    if ((π b).2 j).1 ≠ 0 then false
    else if ((π b).1).1 ≠ 0 then true
    else y b
  else
    if ((π b).2 j).1 ≠ 0 then true
    else if ((π b).1).1 ≠ 0 then false
    else y b

/-- Exact Boolean duality relating `R⁻` (`isPos = false`) and `R⁺` (`isPos = true`). -/
theorem evalProjVar_neg_eq {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (y : Fin D → Bool) (b : Fin D) (j : Fin B) :
    evalProjVar false π y b j = !(evalProjVar true π (fun b' => !(y b')) b j) := by
  by_cases hc : ((π b).2 j).1 ≠ 0 <;> by_cases hs : ((π b).1).1 ≠ 0 <;>
    simp [evalProjVar, hc, hs]

/-- Exact behavior of `evalProjVar true` on an `OR` over block `b` when at least one coordinate
in block `b` hits `0`. -/
theorem evalProjVar_pos_or {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (y : Fin D → Bool) (b : Fin D) (hhit : ∃ j : Fin B, ((π b).2 j).1 = 0) :
    (∃ j : Fin B, evalProjVar true π y b j = true) ↔
      if ((π b).1).1 ≠ 0 then True else y b = true := by
  obtain ⟨j₀, hj₀⟩ := hhit
  by_cases hs : ((π b).1).1 ≠ 0
  · rw [ite_eq_left hs]
    refine ⟨fun _ => trivial, fun _ => ⟨j₀, ?_⟩⟩
    simp [evalProjVar, hj₀, hs]
  · rw [ite_eq_right hs]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hcj : ((π b).2 j).1 ≠ 0
      · simp [evalProjVar, hcj] at hj
      · simp [evalProjVar, hcj, hs] at hj
        exact hj
    · intro hy
      exact ⟨j₀, by simp [evalProjVar, hj₀, hs, hy]⟩

/-- Exact dual behavior of `evalProjVar false` on an `AND` over block `b` when at least one
coordinate in block `b` hits `0`. -/
theorem evalProjVar_neg_and {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (y : Fin D → Bool) (b : Fin D) (hhit : ∃ j : Fin B, ((π b).2 j).1 = 0) :
    (∀ j : Fin B, evalProjVar false π y b j = true) ↔
      if ((π b).1).1 ≠ 0 then False else y b = true := by
  have hdual : (∀ j : Fin B, evalProjVar false π y b j = true) ↔
      ¬ ∃ j : Fin B, evalProjVar true π (fun b' => !(y b')) b j = true := by
    constructor
    · intro h ⟨j, hj⟩
      have := h j
      rw [evalProjVar_neg_eq, hj] at this; cases this
    · intro h j
      rw [evalProjVar_neg_eq]
      cases hb : evalProjVar true π (fun b' => !(y b')) b j with
      | false => rfl
      | true => exact False.elim (h ⟨j, hb⟩)
  rw [hdual, evalProjVar_pos_or π (fun b' => !(y b')) b hhit]
  split_ifs <;> cases y b <;> simp

/-! ### Section 2B: Fuel-Bounded Canonical Block Decision Tree & Soundness -/

/-- Set entry `b` in partial block assignment `dom : Fin D → Option Bool` to `val`. -/
def setBlockDom {D : Nat} (dom : Fin D → Option Bool) (b : Fin D) (val : Bool) :
    Fin D → Option Bool :=
  fun b' => if b' = b then some val else dom b'

private def dedupFinAux {D : Nat} (seen : List (Fin D)) : List (Fin D) → List (Fin D)
  | [] => []
  | b :: bs => if b ∈ seen then dedupFinAux seen bs else b :: dedupFinAux (b :: seen) bs

private theorem mem_dedupFinAux {D : Nat} (b : Fin D) :
    ∀ (seen bs : List (Fin D)), b ∈ dedupFinAux seen bs ↔ b ∈ bs ∧ b ∉ seen
  | seen, [] => by simp [dedupFinAux]
  | seen, x :: xs => by
      dsimp only [dedupFinAux]
      by_cases hxs : x ∈ seen
      · simp only [hxs, ↓reduceIte, mem_dedupFinAux b seen xs, List.mem_cons]
        constructor
        · rintro ⟨hmem, hnot⟩; exact ⟨Or.inr hmem, hnot⟩
        · rintro ⟨rfl | hmem, hnot⟩
          · exact False.elim (hnot hxs)
          · exact ⟨hmem, hnot⟩
      · simp only [hxs, ↓reduceIte, List.mem_cons, mem_dedupFinAux b (x :: seen) xs]
        constructor
        · rintro (rfl | ⟨hmem, hnot⟩)
          · exact ⟨Or.inl rfl, hxs⟩
          · exact ⟨Or.inr hmem, fun h => hnot (Or.inr h)⟩
        · rintro ⟨rfl | hmem, hnot⟩
          · exact Or.inl rfl
          · by_cases hbx : b = x
            · exact Or.inl hbx
            · refine Or.inr ⟨hmem, fun hm => ?_⟩
              rcases hm with rfl | hs'
              · exact hbx rfl
              · exact hnot hs'

private theorem nodup_dedupFinAux {D : Nat} :
    ∀ (seen bs : List (Fin D)), (dedupFinAux seen bs).Nodup
  | _, [] => List.nodup_nil
  | seen, x :: xs => by
      dsimp only [dedupFinAux]
      split_ifs with hxs
      · exact nodup_dedupFinAux seen xs
      · rw [List.nodup_cons]
        refine ⟨fun hm => ?_, nodup_dedupFinAux (x :: seen) xs⟩
        have hn := ((mem_dedupFinAux x (x :: seen) xs).mp hm).2
        exact hn List.mem_cons_self

private theorem length_dedupFinAux_le {D : Nat} :
    ∀ (seen bs : List (Fin D)), (dedupFinAux seen bs).length ≤ bs.length
  | _, [] => Nat.le_refl 0
  | seen, x :: xs => by
      dsimp only [dedupFinAux]
      split_ifs
      · exact Nat.le_trans (length_dedupFinAux_le seen xs) (Nat.le_succ _)
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (length_dedupFinAux_le (x :: seen) xs)

/-- Deduplicate a list of `Fin D` preserving first-occurrence order. -/
def dedupFin {D : Nat} (bs : List (Fin D)) : List (Fin D) :=
  dedupFinAux [] bs

/-- Membership preservation for `dedupFin`. -/
theorem mem_dedupFin {D : Nat} (b : Fin D) (bs : List (Fin D)) :
    b ∈ dedupFin bs ↔ b ∈ bs := by
  simpa [dedupFin] using mem_dedupFinAux b [] bs

/-- Duplicate-freeness of `dedupFin`. -/
theorem nodup_dedupFin {D : Nat} (bs : List (Fin D)) : (dedupFin bs).Nodup :=
  nodup_dedupFinAux [] bs

/-- Length bound `≤ bs.length` for `dedupFin bs`. -/
theorem length_dedupFin_le {D : Nat} (bs : List (Fin D)) : (dedupFin bs).length ≤ bs.length :=
  length_dedupFinAux_le [] bs

private def polBool (pos val : Bool) : Bool :=
  if pos then val else !val

private theorem polBool_eq_evalSplitLit {D B : Nat} (v : Fin D → Fin B → Bool) (l : SplitLit D B) :
    evalSplitLit v l = polBool l.2 (v l.1.1 l.1.2) := rfl

/-- Evaluate split literal `l` under `R⁺` projection `π` and partial block map `dom`. -/
def litStatusPos {D B Q P : Nat} (π : ProjOutcome D B Q P) (dom : Fin D → Option Bool)
    (l : SplitLit D B) : Option Bool :=
  let b := l.1.1
  let j := l.1.2
  if ((π b).2 j).1 ≠ 0 then some (polBool l.2 false)
  else if ((π b).1).1 ≠ 0 then some (polBool l.2 true)
  else
    match dom b with
    | some yv => some (polBool l.2 yv)
    | none => none

/-- Soundness and characterization of `litStatusPos`. -/
theorem litStatusPos_spec {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (y : Fin D → Bool)
    (hdom : ∀ b v, dom b = some v → y b = v) (l : SplitLit D B) :
    (∀ bv, litStatusPos π dom l = some bv → evalSplitLit (evalProjVar true π y) l = bv) ∧
    (litStatusPos π dom l = none →
      ((π l.1.1).2 l.1.2).1 = 0 ∧ ((π l.1.1).1).1 = 0 ∧ dom l.1.1 = none ∧
      evalSplitLit (evalProjVar true π y) l = polBool l.2 (y l.1.1)) := by
  dsimp only [litStatusPos]
  split_ifs with hc hs
  · refine ⟨fun bv h => ?_, fun h => by cases h⟩
    injection h with hbv; subst hbv
    simp [evalSplitLit, evalProjVar, hc, polBool]
  · refine ⟨fun bv h => ?_, fun h => by cases h⟩
    injection h with hbv; subst hbv
    simp [evalSplitLit, evalProjVar, hc, hs, polBool]
  · have hc0 : ((π l.1.1).2 l.1.2).1 = 0 := Classical.byContradiction hc
    have hs0 : ((π l.1.1).1).1 = 0 := Classical.byContradiction hs
    cases hdl : dom l.1.1 with
    | some yv =>
        refine ⟨fun bv h => ?_, fun h => by cases h⟩
        injection h with hbv; subst hbv
        have hy := hdom l.1.1 yv hdl
        simp [evalSplitLit, evalProjVar, hc, hs, hy, polBool]
    | none =>
        constructor
        · intro bv h; cases h
        · intro _; refine ⟨hc0, hs0, rfl, ?_⟩
          simp [evalSplitLit, evalProjVar, hc, hs, polBool]

/-- Term liveness under `litStatusPos`: no literal evaluates to `some false`. -/
def termAlivePos {D B Q P : Nat} (π : ProjOutcome D B Q P) (dom : Fin D → Option Bool)
    (T : SplitTerm D B) : Bool :=
  T.all (fun l => litStatusPos π dom l != some false)

/-- First non-killed term in `F` under `(π, dom)`. -/
def firstLiveTermPos {D B Q P : Nat} (F : SplitDNF D B) (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) : Option (SplitTerm D B) :=
  F.find? (termAlivePos π dom)

/-- Residual live blocks (deduped) appearing in `T` under `(π, dom)`. -/
def termLiveBlocksPos {D B Q P : Nat} (π : ProjOutcome D B Q P) (dom : Fin D → Option Bool)
    (T : SplitTerm D B) : List (Fin D) :=
  dedupFin (T.filterMap fun l => match litStatusPos π dom l with | none => some l.1.1 | some _ => none)

/-- Query every block in `bs` sequentially before running continuation `k`. -/
def buildQueryBranch {D : Nat} (bs : List (Fin D)) (dom : Fin D → Option Bool)
    (k : (Fin D → Option Bool) → Option (BlockDT D Bool)) : Option (BlockDT D Bool) :=
  match bs with
  | [] => k dom
  | b :: rem =>
      match buildQueryBranch rem (setBlockDom dom b false) k,
            buildQueryBranch rem (setBlockDom dom b true) k with
      | some l, some r => some (.node b l r)
      | _, _ => none

/-- Fuel-bounded Razborov canonical block decision tree builder under `R⁺` projection `π`. -/
def buildCDT {D B Q P : Nat} (F : SplitDNF D B) (π : ProjOutcome D B Q P)
    (fuel : Nat) (dom : Fin D → Option Bool) : Option (BlockDT D Bool) :=
  match firstLiveTermPos F π dom with
  | none => some (.leaf false)
  | some T =>
      let bs := termLiveBlocksPos π dom T
      match bs with
      | [] => some (.leaf true)
      | b :: rem =>
          if fuel < (b :: rem).length then none
          else buildQueryBranch (b :: rem) dom
            (fun dom' => buildCDT F π (fuel - (b :: rem).length) dom')
termination_by fuel
decreasing_by
  have h1 : ¬ (fuel < (b :: rem).length) := by assumption
  exact Nat.sub_lt (Nat.lt_of_lt_of_le (List.length_pos_of_mem List.mem_cons_self)
    (Nat.le_of_not_lt h1)) (List.length_pos_of_mem List.mem_cons_self)

private theorem buildQueryBranch_height {D : Nat} (k : (Fin D → Option Bool) → Option (BlockDT D Bool))
    (hk : Nat) (hhk : ∀ dom dt, k dom = some dt → dt.height ≤ hk) :
    ∀ (bs : List (Fin D)) (dom : Fin D → Option Bool) (dt : BlockDT D Bool),
      buildQueryBranch bs dom k = some dt → dt.height ≤ bs.length + hk
  | [], dom, dt, h => by simpa [buildQueryBranch] using hhk dom dt h
  | b :: rem, dom, dt, h => by
      dsimp only [buildQueryBranch] at h
      cases hl : buildQueryBranch rem (setBlockDom dom b false) k with
      | none => simp [hl] at h
      | some dtl =>
          cases hr : buildQueryBranch rem (setBlockDom dom b true) k with
          | none => simp [hl, hr] at h
          | some dtr =>
              simp only [hl, hr] at h
              injection h with hdt; subst hdt
              have h1 := buildQueryBranch_height k hk hhk rem _ dtl hl
              have h2 := buildQueryBranch_height k hk hhk rem _ dtr hr
              simp only [BlockDT.height, List.length_cons]
              omega

/-- Any successful `buildCDT F π fuel dom = some dt` produces a tree of height `≤ fuel`. -/
theorem buildCDT_height {D B Q P : Nat} (F : SplitDNF D B) (π : ProjOutcome D B Q P) :
    ∀ (fuel : Nat) (dom : Fin D → Option Bool) (dt : BlockDT D Bool),
      buildCDT F π fuel dom = some dt → dt.height ≤ fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro dom dt h
      rw [buildCDT] at h
      cases hf : firstLiveTermPos F π dom with
      | none =>
          simp only [hf] at h
          injection h with hdt; subst hdt; simp [BlockDT.height]
      | some T =>
          simp only [hf] at h
          cases hbs : termLiveBlocksPos π dom T with
          | nil =>
              simp only [hbs] at h
              injection h with hdt; subst hdt; simp [BlockDT.height]
          | cons b rem =>
              simp only [hbs] at h
              split_ifs at h with hlt
              have hstep : ∀ dom' dt',
                  buildCDT F π (fuel - (b :: rem).length) dom' = some dt' →
                  dt'.height ≤ fuel - (b :: rem).length :=
                fun dom' dt' h' => ih _ (Nat.sub_lt
                  (Nat.lt_of_lt_of_le (List.length_pos_of_mem List.mem_cons_self)
                    (Nat.le_of_not_lt hlt))
                  (List.length_pos_of_mem List.mem_cons_self)) dom' dt' h'
              have hqb := buildQueryBranch_height _ _ hstep (b :: rem) dom dt h
              omega

private theorem buildQueryBranch_eval {D : Nat} (y : Fin D → Bool)
    (k : (Fin D → Option Bool) → Option (BlockDT D Bool)) (target : Bool)
    (hk : ∀ dom dt, (∀ b v, dom b = some v → y b = v) → k dom = some dt → dt.eval y = target) :
    ∀ (bs : List (Fin D)) (dom : Fin D → Option Bool) (dt : BlockDT D Bool),
      (∀ b v, dom b = some v → y b = v) →
      buildQueryBranch bs dom k = some dt → dt.eval y = target
  | [], dom, dt, hdom, h => hk dom dt hdom h
  | b :: rem, dom, dt, hdom, h => by
      dsimp only [buildQueryBranch] at h
      cases hl : buildQueryBranch rem (setBlockDom dom b false) k with
      | none => simp [hl] at h
      | some dtl =>
          cases hr : buildQueryBranch rem (setBlockDom dom b true) k with
          | none => simp [hl, hr] at h
          | some dtr =>
              simp only [hl, hr] at h
              injection h with hdt; subst hdt
              dsimp only [BlockDT.eval]
              cases hy : y b with
              | false =>
                  refine buildQueryBranch_eval y k target hk rem _ dtl (fun b' v hb => ?_) hl
                  dsimp only [setBlockDom] at hb
                  split_ifs at hb with heq
                  · injection hb with hv; subst hv; subst heq; exact hy
                  · exact hdom b' v hb
              | true =>
                  refine buildQueryBranch_eval y k target hk rem _ dtr (fun b' v hb => ?_) hr
                  dsimp only [setBlockDom] at hb
                  split_ifs at hb with heq
                  · injection hb with hv; subst hv; subst heq; exact hy
                  · exact hdom b' v hb

/-- Soundness of `buildCDT`: whenever `buildCDT F π s (fun _ => none) = some dt`, `dt`
computes `evalSplitDNF (evalProjVar true π y) F` identically across all `y : Fin D → Bool`. -/
theorem buildCDT_eval {D B Q P : Nat} (F : SplitDNF D B) (π : ProjOutcome D B Q P) (y : Fin D → Bool) :
    ∀ (fuel : Nat) (dom : Fin D → Option Bool) (dt : BlockDT D Bool),
      (∀ b v, dom b = some v → y b = v) →
      buildCDT F π fuel dom = some dt →
      dt.eval y = evalSplitDNF (evalProjVar true π y) F := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro dom dt hdom h
      rw [buildCDT] at h
      cases hf : firstLiveTermPos F π dom with
      | none =>
          simp only [hf] at h
          injection h with hdt; subst hdt
          dsimp only [BlockDT.eval]
          symm
          rw [Bool.eq_false_iff]; intro htr
          obtain ⟨T, hTF, hTv⟩ := (List.any_eq_true.mp htr)
          have hal : termAlivePos π dom T = true := by
            rw [termAlivePos, List.all_eq_true]
            intro l hl; rw [bne_iff_ne]; intro hbad
            have hle := (litStatusPos_spec π dom y hdom l).1 false hbad
            have hlT := List.all_eq_true.mp hTv l hl
            rw [hle] at hlT; cases hlT
          have hnone := List.find?_eq_none.mp hf T hTF
          exact hnone hal
      | some T =>
          simp only [hf] at h
          have hTF : T ∈ F := List.mem_of_find?_eq_some hf
          have hTal : termAlivePos π dom T = true := List.find?_some (p := termAlivePos π dom) hf
          cases hbs : termLiveBlocksPos π dom T with
          | nil =>
              simp only [hbs] at h
              injection h with hdt; subst hdt
              dsimp only [BlockDT.eval]
              symm
              rw [evalSplitDNF, List.any_eq_true]
              refine ⟨T, hTF, List.all_eq_true.mpr fun l hl => ?_⟩
              cases hst : litStatusPos π dom l with
              | some bv =>
                  have hbt : bv = true := by
                    have hne := List.all_eq_true.mp hTal l hl
                    rw [hst, bne_iff_ne] at hne
                    cases bv <;> simp_all
                  subst hbt
                  exact (litStatusPos_spec π dom y hdom l).1 true hst
              | none =>
                  have hm : l.1.1 ∈ termLiveBlocksPos π dom T := by
                    rw [termLiveBlocksPos, mem_dedupFin, List.mem_filterMap]
                    exact ⟨l, hl, by simp [hst]⟩
                  rw [hbs] at hm; cases hm
          | cons b rem =>
              simp only [hbs] at h
              split_ifs at h with hlt
              exact buildQueryBranch_eval y _ (evalSplitDNF (evalProjVar true π y) F)
                (fun dom' dt' hdom' h' => ih _ (Nat.sub_lt
                  (Nat.lt_of_lt_of_le (List.length_pos_of_mem List.mem_cons_self)
                    (Nat.le_of_not_lt hlt))
                  (List.length_pos_of_mem List.mem_cons_self)) dom' dt' hdom' h')
                (b :: rem) dom dt hdom h

/-! ### Section 2C: Failing Trace Extraction, Razborov Encoding, & Switching Lemmas -/

/-- One step of a failing `buildCDT` path: chosen term `term`, its residual live blocks
`blocks` (`Nodup`, non-empty), and the branch assignment `vals` of matching length. -/
structure CDTTraceStep (D B : Nat) where
  term : SplitTerm D B
  blocks : List (Fin D)
  vals : List Bool
  deriving DecidableEq

/-- Apply a list of `(b, v)` assignments sequentially to a partial block map `dom`. -/
def applyBlockVals {D : Nat} (dom : Fin D → Option Bool) :
    List (Fin D) → List Bool → Fin D → Option Bool
  | b :: bs, v :: vs => applyBlockVals (setBlockDom dom b v) bs vs
  | _, _ => dom

private theorem applyBlockVals_none_of_not_mem {D : Nat} :
    ∀ (bs : List (Fin D)) (vs : List Bool) (dom : Fin D → Option Bool) (x : Fin D),
      x ∉ bs → applyBlockVals dom bs vs x = dom x
  | [], _, dom, x, _ => rfl
  | _ :: _, [], dom, x, _ => rfl
  | b :: bs, v :: vs, dom, x, hnot => by
      have hxb : x ≠ b := fun he => hnot (he ▸ List.mem_cons_self)
      have hxs : x ∉ bs := fun hm => hnot (List.mem_cons_of_mem b hm)
      dsimp only [applyBlockVals]
      rw [applyBlockVals_none_of_not_mem bs vs _ x hxs]
      simp [setBlockDom, hxb]

private theorem applyBlockVals_mem_of_nodup {D : Nat} :
    ∀ (bs : List (Fin D)) (vs : List Bool) (dom : Fin D → Option Bool),
      bs.Nodup → (hlen : vs.length = bs.length) → ∀ (i : Fin bs.length),
      applyBlockVals dom bs vs bs[i.1] = some (vs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))
  | [], _, _, _, _, i => i.elim0
  | b :: bs, [], _, _, hlen, _ => by simp at hlen
  | b :: bs, v :: vs, dom, hnd, hlen, ⟨0, _⟩ => by
      rcases List.nodup_cons.mp hnd with ⟨hbnot, _⟩
      dsimp only [applyBlockVals]
      simp only [List.getElem_cons_zero]
      rw [applyBlockVals_none_of_not_mem bs vs _ b hbnot]
      simp [setBlockDom]
  | b :: bs, v :: vs, dom, hnd, hlen, ⟨k + 1, hk⟩ => by
      rcases List.nodup_cons.mp hnd with ⟨_, hrest⟩
      dsimp only [applyBlockVals]
      exact applyBlockVals_mem_of_nodup bs vs (setBlockDom dom b v) hrest
        (by simp_all) ⟨k, by simp only [List.length_cons] at hk; omega⟩

/-- Extract a concrete failing `(blocks, vals)` trace from `buildQueryBranch bs dom k = none`. -/
def extractQueryFail {D : Nat} (bs : List (Fin D)) (dom : Fin D → Option Bool)
    (k : (Fin D → Option Bool) → Option (BlockDT D Bool)) : List Bool :=
  match bs with
  | [] => []
  | b :: rem =>
      match buildQueryBranch rem (setBlockDom dom b false) k with
      | none => false :: extractQueryFail rem (setBlockDom dom b false) k
      | some _ => true :: extractQueryFail rem (setBlockDom dom b true) k

/-- Specification of `extractQueryFail`: when `buildQueryBranch` fails, it produces a witness
assignment vector of length `bs.length` under which the continuation `k` fails. -/
theorem extractQueryFail_spec {D : Nat}
    (k : (Fin D → Option Bool) → Option (BlockDT D Bool)) :
    ∀ (bs : List (Fin D)) (dom : Fin D → Option Bool),
      buildQueryBranch bs dom k = none →
      (extractQueryFail bs dom k).length = bs.length ∧
      k (applyBlockVals dom bs (extractQueryFail bs dom k)) = none
  | [], dom, h => ⟨rfl, h⟩
  | b :: rem, dom, h => by
      dsimp only [buildQueryBranch] at h
      dsimp only [extractQueryFail]
      cases hl : buildQueryBranch rem (setBlockDom dom b false) k with
      | none =>
          have ih := extractQueryFail_spec k rem (setBlockDom dom b false) hl
          exact ⟨by simp [ih.1], ih.2⟩
      | some ldt =>
          have hr : buildQueryBranch rem (setBlockDom dom b true) k = none := by
            cases hr' : buildQueryBranch rem (setBlockDom dom b true) k with
            | none => rfl
            | some rdt => simp [hl, hr'] at h
          have ih := extractQueryFail_spec k rem (setBlockDom dom b true) hr
          exact ⟨by simp [ih.1], ih.2⟩

/-- Extract the failing trace of `buildCDT F π fuel dom = none` aligned with `termLiveBlocksPos`. -/
def extractCDTFailTrace {D B Q P : Nat} (F : SplitDNF D B) (π : ProjOutcome D B Q P)
    (fuel : Nat) (dom : Fin D → Option Bool) : List (CDTTraceStep D B) :=
  match firstLiveTermPos F π dom with
  | none => []
  | some T =>
      let bs := termLiveBlocksPos π dom T
      match bs with
      | [] => []
      | b :: rem =>
          let bsList := b :: rem
          if fuel < bsList.length then
            [⟨T, bsList, List.replicate bsList.length false⟩]
          else
            let vs := extractQueryFail bsList dom
              (fun dom' => buildCDT F π (fuel - bsList.length) dom')
            ⟨T, bsList, vs⟩ ::
              extractCDTFailTrace F π (fuel - bsList.length) (applyBlockVals dom bsList vs)
termination_by fuel
decreasing_by
  have h1 : ¬ (fuel < (b :: rem).length) := by assumption
  have hpos : 0 < (b :: rem).length := by simp
  exact Nat.sub_lt (Nat.lt_of_lt_of_le hpos (Nat.le_of_not_lt h1)) hpos

/-- Validity predicate for a `List (CDTTraceStep D B)` relative to `(F, π)` starting at `dom`. -/
def ValidFailTrace {D B Q P : Nat} (F : SplitDNF D B) (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) : List (CDTTraceStep D B) → Prop
  | [] => False
  | [st] =>
      firstLiveTermPos F π dom = some st.term ∧
      st.blocks = termLiveBlocksPos π dom st.term ∧
      st.blocks ≠ [] ∧ st.vals.length = st.blocks.length
  | st :: st' :: rest =>
      firstLiveTermPos F π dom = some st.term ∧
      st.blocks = termLiveBlocksPos π dom st.term ∧
      st.blocks ≠ [] ∧ st.vals.length = st.blocks.length ∧
      ValidFailTrace F π (applyBlockVals dom st.blocks st.vals) (st' :: rest)

/-- Total number of block queries across a failing trace. -/
def traceBlockCount {D B : Nat} (tr : List (CDTTraceStep D B)) : Nat :=
  (tr.map (fun st => st.blocks.length)).sum

/-- Specification of `extractCDTFailTrace`: every failing `buildCDT` call produces a valid
failing trace whose total queried block count exceeds `fuel`. -/
theorem extractCDTFailTrace_spec {D B Q P : Nat} (F : SplitDNF D B)
    (π : ProjOutcome D B Q P) :
    ∀ (fuel : Nat) (dom : Fin D → Option Bool),
      buildCDT F π fuel dom = none →
      ValidFailTrace F π dom (extractCDTFailTrace F π fuel dom) ∧
      fuel < traceBlockCount (extractCDTFailTrace F π fuel dom) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro dom hnone
      rw [buildCDT] at hnone
      rw [extractCDTFailTrace]
      cases hf : firstLiveTermPos F π dom with
      | none => simp [hf] at hnone
      | some T =>
          simp only [hf] at hnone ⊢
          cases hbs : termLiveBlocksPos π dom T with
          | nil => simp [hbs] at hnone
          | cons b rem =>
              simp only [hbs] at hnone ⊢
              by_cases hlt : fuel < (b :: rem).length
              · rw [ite_eq_left hlt]
                refine ⟨⟨hf, hbs.symm, by simp, by simp⟩, ?_⟩
                simpa [traceBlockCount] using hlt
              · rw [ite_eq_right hlt] at hnone
                rw [ite_eq_right hlt]
                have hfail := extractQueryFail_spec
                  (fun dom' => buildCDT F π (fuel - (b :: rem).length) dom')
                  (b :: rem) dom hnone
                have hpos : 0 < (b :: rem).length := by simp
                have hsub : fuel - (b :: rem).length < fuel :=
                  Nat.sub_lt (Nat.lt_of_lt_of_le hpos (Nat.le_of_not_lt hlt)) hpos
                have ihrec := ih _ hsub (applyBlockVals dom (b :: rem) _) hfail.2
                cases htr : extractCDTFailTrace F π (fuel - (b :: rem).length)
                    (applyBlockVals dom (b :: rem)
                      (extractQueryFail (b :: rem) dom
                        (fun dom' => buildCDT F π (fuel - (b :: rem).length) dom'))) with
                | nil => rw [htr] at ihrec; cases ihrec.1
                | cons st' rest =>
                    rw [htr] at ihrec
                    have hcnt : traceBlockCount (⟨T, b :: rem, extractQueryFail (b :: rem) dom
                        (fun dom' => buildCDT F π (fuel - (b :: rem).length) dom')⟩ :: st' :: rest) =
                        (b :: rem).length + traceBlockCount (st' :: rest) := by
                      simp [traceBlockCount]
                    refine ⟨⟨hf, hbs.symm, by simp, hfail.1, ihrec.1⟩, ?_⟩
                    rw [hcnt]
                    omega

/-! ### Section 2D: Auxiliary Stream Enumeration & Cardinality Bounds -/

/-- Auxiliary stream tokens for Razborov's block-by-block encoding at width `w ≥ 1`:
- `.blockEnd u₀ val eot`: block witness `u₀ : Fin w`, branch value `val : Bool`, end-of-term
  marker `eot : Bool`, with empty negative-coordinate tail (`S = []`).
- `.blockCont u₀ val eot`: same block header followed by one or more `.negCont`/`.negEnd` tokens.
- `.negEnd u`: final negative literal index `u : Fin w` in `S` for this block.
- `.negCont u`: non-final negative literal index `u : Fin w` in `S`, followed by more tail items. -/
inductive AuxTok (w : Nat) : Type
  | blockEnd (u0 : Fin w) (val eot : Bool) : AuxTok w
  | blockCont (u0 : Fin w) (val eot : Bool) : AuxTok w
  | negEnd (u : Fin w) : AuxTok w
  | negCont (u : Fin w) : AuxTok w
  deriving DecidableEq

private def allBlockHeaderPairs (w : Nat) : List (Fin w × Bool × Bool) :=
  (List.finRange w).flatMap fun u =>
    [false, true].flatMap fun v => [false, true].map fun e => (u, v, e)

private theorem allBlockHeaderPairs_length (w : Nat) :
    (allBlockHeaderPairs w).length = 4 * w := by
  dsimp only [allBlockHeaderPairs]
  rw [flatMap_length_sum]
  have hc : ((List.finRange w).map fun (u : Fin w) =>
      ([false, true].flatMap fun v => [false, true].map fun e => (u, v, e)).length) =
      (List.finRange w).map (fun _ => 4) := by
    apply List.map_congr_left; intro u _; simp [flatMap_length_sum]
  rw [hc, sum_map_const', List.length_finRange]; omega

private theorem allBlockHeaderPairs_nodup (w : Nat) : (allBlockHeaderPairs w).Nodup := by
  dsimp only [allBlockHeaderPairs]
  apply nodup_flatMap_of_disjoint (List.nodup_finRange w)
  · intro u _
    apply nodup_flatMap_of_disjoint (by decide : ([false, true] : List Bool).Nodup)
    · intro v _
      exact (by decide : ([false, true] : List Bool).Nodup).map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
    · intro v₁ _ v₂ _ hne _ h1 h2
      simp only [List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro u₁ _ u₂ _ hne _ h1 h2
    simp only [List.mem_flatMap, List.mem_map] at h1 h2
    rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem mem_allBlockHeaderPairs (w : Nat) (p : Fin w × Bool × Bool) :
    p ∈ allBlockHeaderPairs w := by
  rcases p with ⟨u, v, e⟩
  simp only [allBlockHeaderPairs, List.mem_flatMap, List.mem_map, List.mem_finRange]
  exact ⟨u, trivial, v, by cases v <;> simp, e, by cases e <;> simp, rfl⟩

mutual
  /-- Enumerate valid auxiliary streams with `k` block headers and `m` negative-tail items. -/
  def enumAuxBlocks (w : Nat) : Nat → Nat → List (List (AuxTok w))
    | 0, 0 => [[]]
    | 0, _ + 1 => []
    | k + 1, m =>
        let noTail := (allBlockHeaderPairs w).flatMap fun ⟨u, v, e⟩ =>
          (enumAuxBlocks w k m).map (.blockEnd u v e :: ·)
        let withTail := match m with
          | 0 => []
          | m' + 1 => (allBlockHeaderPairs w).flatMap fun ⟨u, v, e⟩ =>
              (enumAuxNegTail w k m').map (.blockCont u v e :: ·)
        noTail ++ withTail

  /-- Enumerate negative-tail continuations with `m + 1` total tail items (`m` remaining after
  the head) followed by `k` more block headers. -/
  def enumAuxNegTail (w : Nat) (k : Nat) : Nat → List (List (AuxTok w))
    | 0 => (List.finRange w).flatMap fun u =>
        (enumAuxBlocks w k 0).map (.negEnd u :: ·)
    | m' + 1 =>
        let stopHere := (List.finRange w).flatMap fun u =>
          (enumAuxBlocks w k (m' + 1)).map (.negEnd u :: ·)
        let contTail := (List.finRange w).flatMap fun u =>
          (enumAuxNegTail w k m').map (.negCont u :: ·)
        stopHere ++ contTail
end

private theorem enumAuxBlocks_nodup (w : Nat) :
    ∀ (s : Nat),
      (∀ k m, 2 * k + 2 * m = s → (enumAuxBlocks w k m).Nodup) ∧
      (∀ k m, 2 * k + 2 * m + 1 = s → (enumAuxNegTail w k m).Nodup) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      constructor
      · intro k m hkm
        cases k with
        | zero =>
            cases m with
            | zero => simp [enumAuxBlocks]
            | succ m' => simp [enumAuxBlocks]
        | succ k' =>
            unfold enumAuxBlocks
            rw [List.nodup_append]
            refine ⟨?_, ?_, ?_⟩
            · apply nodup_flatMap_of_disjoint (allBlockHeaderPairs_nodup w)
              · intro p _
                have hnd := (ih (2 * k' + 2 * m) (by omega)).1 k' m rfl
                exact hnd.map (fun _ _ h => (List.cons.inj h).2)
              · intro p₁ _ p₂ _ hne _ h1 h2
                rw [List.mem_map] at h1 h2
                rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
                have hhd := (List.cons.inj heq).1
                injection hhd with hu hv he
                exact hne (Prod.ext hu (Prod.ext hv he)).symm
            · cases m with
              | zero => exact List.nodup_nil
              | succ m' =>
                  apply nodup_flatMap_of_disjoint (allBlockHeaderPairs_nodup w)
                  · intro p _
                    have hnd := (ih (2 * k' + 2 * m' + 1) (by omega)).2 k' m' rfl
                    exact hnd.map (fun _ _ h => (List.cons.inj h).2)
                  · intro p₁ _ p₂ _ hne _ h1 h2
                    rw [List.mem_map] at h1 h2
                    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
                    have hhd := (List.cons.inj heq).1
                    injection hhd with hu hv he
                    exact hne (Prod.ext hu (Prod.ext hv he)).symm
            · intro x hx y hy heq
              subst heq
              cases m with
              | zero => simp at hy
              | succ m' =>
                  rw [List.mem_flatMap] at hx hy
                  rcases hx with ⟨_, _, h1⟩; rw [List.mem_map] at h1; rcases h1 with ⟨_, _, rfl⟩
                  rcases hy with ⟨_, _, h2⟩; rw [List.mem_map] at h2; rcases h2 with ⟨_, _, heq2⟩
                  cases heq2
      · intro k m hkm
        cases m with
        | zero =>
            unfold enumAuxNegTail
            apply nodup_flatMap_of_disjoint (List.nodup_finRange w)
            · intro u _
              have hnd := (ih (2 * k) (by omega)).1 k 0 rfl
              exact hnd.map (fun _ _ h => (List.cons.inj h).2)
            · intro u₁ _ u₂ _ hne _ h1 h2
              rw [List.mem_map] at h1 h2
              rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
              have hhd := (List.cons.inj heq).1; injection hhd with hu
              exact hne hu.symm
        | succ m' =>
            unfold enumAuxNegTail
            rw [List.nodup_append]
            refine ⟨?_, ?_, ?_⟩
            · apply nodup_flatMap_of_disjoint (List.nodup_finRange w)
              · intro u _
                have hnd := (ih (2 * k + 2 * (m' + 1)) (by omega)).1 k (m' + 1) rfl
                exact hnd.map (fun _ _ h => (List.cons.inj h).2)
              · intro u₁ _ u₂ _ hne _ h1 h2
                rw [List.mem_map] at h1 h2
                rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
                have hhd := (List.cons.inj heq).1; injection hhd with hu
                exact hne hu.symm
            · apply nodup_flatMap_of_disjoint (List.nodup_finRange w)
              · intro u _
                have hnd := (ih (2 * k + 2 * m' + 1) (by omega)).2 k m' rfl
                exact hnd.map (fun _ _ h => (List.cons.inj h).2)
              · intro u₁ _ u₂ _ hne _ h1 h2
                rw [List.mem_map] at h1 h2
                rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
                have hhd := (List.cons.inj heq).1; injection hhd with hu
                exact hne hu.symm
            · intro x hx y hy heq
              subst heq
              rw [List.mem_flatMap] at hx hy
              rcases hx with ⟨_, _, h1⟩; rw [List.mem_map] at h1; rcases h1 with ⟨_, _, rfl⟩
              rcases hy with ⟨_, _, h2⟩; rw [List.mem_map] at h2; rcases h2 with ⟨_, _, heq2⟩
              cases heq2

private theorem enumAuxBlocks_length_le (w : Nat) :
    ∀ (s : Nat),
      (∀ k m, 2 * k + 2 * m = s → (enumAuxBlocks w k m).length ≤ (8 * w) ^ k * (4 * w) ^ m) ∧
      (∀ k m, 2 * k + 2 * m + 1 = s →
        (enumAuxNegTail w k m).length ≤ (8 * w) ^ k * (4 * w) ^ (m + 1)) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      constructor
      · intro k m hkm
        cases k with
        | zero =>
            cases m with
            | zero => simp [enumAuxBlocks]
            | succ m' => simp [enumAuxBlocks]
        | succ k' =>
            unfold enumAuxBlocks
            rw [List.length_append, flatMap_length_sum]
            have ih1 := (ih (2 * k' + 2 * m) (by omega)).1 k' m rfl
            have hc1 : ((allBlockHeaderPairs w).map fun p =>
                ((enumAuxBlocks w k' m).map (.blockEnd p.1 p.2.1 p.2.2 :: ·)).length) =
                (allBlockHeaderPairs w).map (fun _ => (enumAuxBlocks w k' m).length) := by
              apply List.map_congr_left; intro p _; simp
            rw [hc1, sum_map_const', allBlockHeaderPairs_length]
            cases m with
            | zero =>
                simp only [List.length_nil, Nat.add_zero, Nat.pow_zero, Nat.mul_one] at ih1 ⊢
                calc 4 * w * (enumAuxBlocks w k' 0).length
                    ≤ 4 * w * (8 * w) ^ k' := Nat.mul_le_mul_left _ ih1
                  _ ≤ 8 * w * (8 * w) ^ k' := Nat.mul_le_mul_right _ (by omega)
                  _ = (8 * w) ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            | succ m' =>
                rw [flatMap_length_sum]
                have ih2 := (ih (2 * k' + 2 * m' + 1) (by omega)).2 k' m' rfl
                have hc2 : ((allBlockHeaderPairs w).map fun p =>
                    ((enumAuxNegTail w k' m').map (.blockCont p.1 p.2.1 p.2.2 :: ·)).length) =
                    (allBlockHeaderPairs w).map (fun _ => (enumAuxNegTail w k' m').length) := by
                  apply List.map_congr_left; intro p _; simp
                rw [hc2, sum_map_const', allBlockHeaderPairs_length]
                calc 4 * w * (enumAuxBlocks w k' (m' + 1)).length +
                      4 * w * (enumAuxNegTail w k' m').length
                    ≤ 4 * w * ((8 * w) ^ k' * (4 * w) ^ (m' + 1)) +
                      4 * w * ((8 * w) ^ k' * (4 * w) ^ (m' + 1)) :=
                      Nat.add_le_add (Nat.mul_le_mul_left _ ih1) (Nat.mul_le_mul_left _ ih2)
                  _ = (8 * w) ^ (k' + 1) * (4 * w) ^ (m' + 1) := by
                      rw [Nat.pow_succ]; ring
      · intro k m hkm
        cases m with
        | zero =>
            unfold enumAuxNegTail
            rw [flatMap_length_sum]
            have ih0 : (enumAuxBlocks w k 0).length ≤ (8 * w) ^ k := by
              simpa using (ih (2 * k) (by omega)).1 k 0 rfl
            have hc : ((List.finRange w).map fun u =>
                ((enumAuxBlocks w k 0).map (.negEnd u :: ·)).length) =
                (List.finRange w).map (fun _ => (enumAuxBlocks w k 0).length) := by
              apply List.map_congr_left; intro u _; simp
            rw [hc, sum_map_const', List.length_finRange]
            calc w * (enumAuxBlocks w k 0).length
                ≤ w * (8 * w) ^ k := Nat.mul_le_mul_left _ ih0
              _ ≤ (4 * w) * (8 * w) ^ k := Nat.mul_le_mul_right _ (by omega)
              _ = (8 * w) ^ k * (4 * w) ^ 1 := by ring
        | succ m' =>
            unfold enumAuxNegTail
            rw [List.length_append, flatMap_length_sum, flatMap_length_sum]
            have ih1 := (ih (2 * k + 2 * (m' + 1)) (by omega)).1 k (m' + 1) rfl
            have ih2 := (ih (2 * k + 2 * m' + 1) (by omega)).2 k m' rfl
            have hc1 : ((List.finRange w).map fun u =>
                ((enumAuxBlocks w k (m' + 1)).map (.negEnd u :: ·)).length) =
                (List.finRange w).map (fun _ => (enumAuxBlocks w k (m' + 1)).length) := by
              apply List.map_congr_left; intro u _; simp
            have hc2 : ((List.finRange w).map fun u =>
                ((enumAuxNegTail w k m').map (.negCont u :: ·)).length) =
                (List.finRange w).map (fun _ => (enumAuxNegTail w k m').length) := by
              apply List.map_congr_left; intro u _; simp
            rw [hc1, hc2, sum_map_const', sum_map_const', List.length_finRange]
            calc w * (enumAuxBlocks w k (m' + 1)).length + w * (enumAuxNegTail w k m').length
                ≤ w * ((8 * w) ^ k * (4 * w) ^ (m' + 1)) +
                  w * ((8 * w) ^ k * (4 * w) ^ (m' + 1)) :=
                  Nat.add_le_add (Nat.mul_le_mul_left _ ih1) (Nat.mul_le_mul_left _ ih2)
              _ = (8 * w) ^ k * (2 * w * (4 * w) ^ (m' + 1)) := by ring
              _ ≤ (8 * w) ^ k * (4 * w * (4 * w) ^ (m' + 1)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
              _ = (8 * w) ^ k * (4 * w) ^ (m' + 2) := by
                  rw [Nat.pow_succ]; ring

/-! ### Section 2E: Håstad-Razborov Block-Projection Switching Lemma -/

private theorem bernoulli_add_one (a : Nat) :
    ∀ n : Nat, 1 ≤ n → a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := bernoulli_add_one a (n + 1) (by omega)
      have hpow : (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) ≤ (a + 1) ^ (n + 2) := by
        simpa [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (a + 1) ih
      have hp : a ^ (n + 2) = a * a ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub : (n + 1) * a ^ (n + 1) = (n + 1) * (a * a ^ n) := by
        rw [Nat.pow_succ]; ring
      have hmain : a ^ (n + 2) + (n + 2) * a ^ (n + 1) ≤
          (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) := by
        calc a ^ (n + 2) + (n + 2) * a ^ (n + 1)
            = a * a ^ (n + 1) + (a ^ (n + 1) + (n + 1) * a ^ (n + 1)) := by
                rw [hp]; ring
          _ = (a + 1) * a ^ (n + 1) + (n + 1) * a * a ^ n := by
                rw [hsub]; ring
          _ ≤ (a + 1) * a ^ (n + 1) + (a + 1) * ((n + 1) * a ^ n) := by
                have hle : (n + 1) * a * a ^ n ≤ (a + 1) * ((n + 1) * a ^ n) := by
                  have := Nat.mul_le_mul_right ((n + 1) * a ^ n) (by omega : a ≤ a + 1)
                  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
                omega
          _ = (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) := by ring
      exact Nat.le_trans hmain hpow

/-- Bernoulli lower bound: `(a + 1) ^ B ≥ 2 ^ t * a ^ B` whenever `1 ≤ a` and `a * t ≤ B`. -/
theorem pow2_mul_pow_le_succ_pow {a t B : Nat} (ha : 1 ≤ a) (hB : a * t ≤ B) :
    2 ^ t * a ^ B ≤ (a + 1) ^ B := by
  have hbase : 2 * a ^ a ≤ (a + 1) ^ a := by
    have h1 := bernoulli_add_one a a ha
    have haa : a * a ^ (a - 1) = a ^ a := by
      cases a with
      | zero => omega
      | succ a' => rw [Nat.pow_succ, Nat.mul_comm]; simp
    omega
  have hpow : 2 ^ t * a ^ (a * t) ≤ (a + 1) ^ (a * t) := by
    have := Nat.pow_le_pow_left hbase t
    simpa [Nat.mul_pow, Nat.pow_mul] using this
  have hrest : a ^ (B - a * t) ≤ (a + 1) ^ (B - a * t) :=
    Nat.pow_le_pow_left (by omega) _
  have hmul := Nat.mul_le_mul hpow hrest
  have hadd : a * t + (B - a * t) = B := Nat.add_sub_cancel' hB
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, hadd] at hmul
  exact hmul

private def sumPow4 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow4 n + 4 ^ n

private theorem sumPow4_spec (n : Nat) : 3 * sumPow4 n + 1 = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [sumPow4]
      rw [Nat.mul_add, Nat.pow_succ]
      omega

private theorem sumPow4_mul_three_le (n : Nat) : 3 * sumPow4 (n + 1) ≤ 4 * 4 ^ n := by
  have h := sumPow4_spec (n + 1)
  rw [Nat.pow_succ, Nat.mul_comm] at h
  omega

private def allNonZeroFin (M : Nat) (hM : 1 ≤ M) : List (Fin M) :=
  (List.finRange (M - 1)).map fun q => ⟨q.1 + 1, by omega⟩

private theorem mem_allNonZeroFin {M : Nat} (hM : 1 ≤ M) (q : Fin M) :
    q ∈ allNonZeroFin M hM ↔ q.1 ≠ 0 := by
  dsimp only [allNonZeroFin]
  rw [List.mem_map]
  constructor
  · rintro ⟨q', _, rfl⟩; simp
  · intro hne
    refine ⟨⟨q.1 - 1, by omega⟩, List.mem_finRange _, ?_⟩
    apply Fin.ext; simp; omega

private theorem allNonZeroFin_nodup (M : Nat) (hM : 1 ≤ M) :
    (allNonZeroFin M hM).Nodup := by
  refine (List.nodup_finRange (M - 1)).map ?_
  intro a b h
  apply Fin.ext
  have := Fin.mk.inj h
  omega

private theorem allNonZeroFin_length (M : Nat) (hM : 1 ≤ M) :
    (allNonZeroFin M hM).length = M - 1 := by
  simp [allNonZeroFin]

private def setBlockHeadZero {D B Q P : Nat} (hQ : 1 ≤ Q) (π : ProjOutcome D B Q P)
    (b : Fin D) : ProjOutcome D B Q P :=
  fun x => if x = b then (⟨0, hQ⟩, (π x).2) else π x

private def setCoordZero {D B Q P : Nat} (hP : 1 ≤ P) (π : ProjOutcome D B Q P)
    (b : Fin D) (j : Fin B) : ProjOutcome D B Q P :=
  fun x => if x = b then ((π x).1, fun j' => if j' = j then ⟨0, hP⟩ else (π x).2 j') else π x

private def blocksOfTrace {D B : Nat} : List (CDTTraceStep D B) → List (Fin D)
  | [] => []
  | st :: rest => st.blocks ++ blocksOfTrace rest

private theorem blocksOfTrace_length {D B : Nat} :
    ∀ tr : List (CDTTraceStep D B), (blocksOfTrace tr).length = traceBlockCount tr
  | [] => rfl
  | st :: rest => by simp [blocksOfTrace, traceBlockCount, blocksOfTrace_length rest]

private theorem applyBlockVals_some_preserve {D : Nat} :
    ∀ (bs : List (Fin D)) (vs : List Bool) (dom : Fin D → Option Bool) (x : Fin D) (v : Bool),
      x ∉ bs → dom x = some v → applyBlockVals dom bs vs x = some v := by
  intro bs vs dom x v hx hdom
  rw [applyBlockVals_none_of_not_mem bs vs dom x hx, hdom]

private theorem applyBlockVals_mem_none_false {D : Nat} :
    ∀ (bs : List (Fin D)) (vs : List Bool) (dom : Fin D → Option Bool) (x : Fin D),
      vs.length = bs.length → x ∈ bs → applyBlockVals dom bs vs x ≠ none
  | [], _, _, _, _, hx => by simp at hx
  | b :: bs, v :: vs, dom, x, hlen, hx => by
      dsimp only [applyBlockVals]
      rw [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · by_cases hxb : x ∈ bs
        · exact applyBlockVals_mem_none_false bs vs (setBlockDom dom x v) x
            (by simpa using hlen) hxb
        · rw [applyBlockVals_none_of_not_mem bs vs (setBlockDom dom x v) x hxb]
          simp [setBlockDom]
      · exact applyBlockVals_mem_none_false bs vs (setBlockDom dom b v) x
          (by simpa using hlen) hmem

/-- Predicate asserting no term in `F : SplitDNF D B` contains complementary literals `(v, true)`
and `(v, false)`. -/
def NoContradictoryLits {D B : Nat} (F : SplitDNF D B) : Prop :=
  ∀ T ∈ F, ∀ x : Fin D × Fin B, (x, true) ∈ T → (x, false) ∉ T

/-- Remove contradictory terms containing both `(x, true)` and `(x, false)`. -/
def cleanSplitDNF {D B : Nat} (F : SplitDNF D B) : SplitDNF D B :=
  F.filter fun T => !(T.any fun l => decide ((l.1, !l.2) ∈ T))

/-- Cleaning contradictory terms preserves evaluation of `SplitDNF`. -/
theorem cleanSplitDNF_eval {D B : Nat} (v : Fin D → Fin B → Bool) (F : SplitDNF D B) :
    evalSplitDNF v (cleanSplitDNF F) = evalSplitDNF v F := by
  dsimp only [cleanSplitDNF, evalSplitDNF]
  induction F with
  | nil => rfl
  | cons T Fs ih =>
      simp only [List.filter_cons, List.any_cons]
      by_cases hc : T.any (fun l => decide ((l.1, !l.2) ∈ T)) = true
      · have hex : ∃ l ∈ T, (l.1, !l.2) ∈ T := by
          simpa [List.any_eq_true] using hc
        rcases hex with ⟨⟨x, pol⟩, h1, h2⟩
        have hfalse : evalSplitTerm v T = false := by
          cases hte : evalSplitTerm v T with
          | false => rfl
          | true =>
              rw [evalSplitTerm] at hte
              have hall := List.all_eq_true.mp hte
              have ht1 : evalSplitLit v (x, pol) = true := hall (x, pol) h1
              have ht2 : evalSplitLit v (x, !pol) = true := hall (x, !pol) h2
              cases pol <;> simp [evalSplitLit] at ht1 ht2 <;> rw [ht1] at ht2 <;> cases ht2
        rw [hc]; simp [hfalse, ih]
      · have hcf : (!(T.any fun l => decide ((l.1, !l.2) ∈ T))) = true := by
          cases h : T.any (fun l => decide ((l.1, !l.2) ∈ T)) <;> simp_all
        simp [hcf, ih]

/-- Cleaning contradictory terms preserves width and duplicate-freeness bounds. -/
theorem cleanSplitDNF_width {D B w : Nat} {F : SplitDNF D B}
    (hF : IsSplitWidthDNF w F) : IsSplitWidthDNF w (cleanSplitDNF F) := by
  intro T hT
  dsimp only [cleanSplitDNF] at hT
  exact hF T (List.mem_of_mem_filter hT)

/-- `cleanSplitDNF F` always satisfies `NoContradictoryLits`. -/
theorem cleanSplitDNF_noContradictory {D B : Nat} (F : SplitDNF D B) :
    NoContradictoryLits (cleanSplitDNF F) := by
  intro T hT x h1 h2
  dsimp only [cleanSplitDNF] at hT
  have hnot := (List.mem_filter.mp hT).2
  have hany : (T.any fun l => decide ((l.1, !l.2) ∈ T)) = false := by
    cases h : T.any (fun l => decide ((l.1, !l.2) ∈ T)) <;> simp_all
  have := List.any_eq_true.not.mp (by rw [hany]; decide)
  exact this ⟨(x, true), h1, decide_eq_true h2⟩

private theorem firstLiveTermPos_mem {D B Q P : Nat} {F : SplitDNF D B}
    {π : ProjOutcome D B Q P} {dom : Fin D → Option Bool} {T : SplitTerm D B}
    (h : firstLiveTermPos F π dom = some T) : T ∈ F :=
  List.mem_of_find?_eq_some h

private theorem firstLiveTermPos_alive {D B Q P : Nat} {F : SplitDNF D B}
    {π : ProjOutcome D B Q P} {dom : Fin D → Option Bool} {T : SplitTerm D B}
    (h : firstLiveTermPos F π dom = some T) : termAlivePos π dom T = true := by
  simpa using List.find?_some h

private theorem firstLiveTermPos_eq_of_alive_before {D B Q P : Nat} {π π' : ProjOutcome D B Q P}
    {dom : Fin D → Option Bool} {T : SplitTerm D B} :
    ∀ F : SplitDNF D B,
      firstLiveTermPos F π dom = some T →
      (∀ T' ∈ F, termAlivePos π dom T' = false → termAlivePos π' dom T' = false) →
      termAlivePos π' dom T = true →
      firstLiveTermPos F π' dom = some T
  | [], h, _, _ => by simp [firstLiveTermPos] at h
  | T' :: Fs, h, hkill, hal => by
      dsimp only [firstLiveTermPos] at h ⊢
      rw [List.find?_cons] at h ⊢
      cases ha : termAlivePos π dom T' with
      | true =>
          simp [ha] at h
          subst h
          simp [hal]
      | false =>
          simp [ha] at h
          have hk := hkill T' List.mem_cons_self ha
          simp [hk]
          exact firstLiveTermPos_eq_of_alive_before Fs h
            (fun U hU hu => hkill U (List.mem_cons_of_mem _ hU) hu) hal

private def termBlockFirstIdx {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (b : Fin D) : List (SplitLit D B) → Option Nat
  | [] => none
  | l :: ls =>
      if l.1.1 = b ∧ litStatusPos π dom l = none then some 0
      else (termBlockFirstIdx π dom b ls).map (· + 1)

private theorem termBlockFirstIdx_spec {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (b : Fin D) :
    ∀ (ls : List (SplitLit D B)) (u : Nat),
      termBlockFirstIdx π dom b ls = some u →
      ∃ hu : u < ls.length, ls[u].1.1 = b ∧ litStatusPos π dom ls[u] = none
  | [], _, h => by simp [termBlockFirstIdx] at h
  | l :: ls, u, h => by
      dsimp only [termBlockFirstIdx] at h
      split_ifs at h with cond
      · injection h with hu; subst hu
        exact ⟨by simp, cond.1, cond.2⟩
      · cases hr : termBlockFirstIdx π dom b ls with
        | none => simp [hr] at h
        | some u' =>
            simp [hr] at h; subst h
            rcases termBlockFirstIdx_spec π dom b ls u' hr with ⟨hu', hb, hs⟩
            exact ⟨by simp; omega, hb, hs⟩

private theorem termBlockFirstIdx_exists {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (b : Fin D) :
    ∀ ls : List (SplitLit D B),
      (∃ l ∈ ls, l.1.1 = b ∧ litStatusPos π dom l = none) →
      ∃ u, termBlockFirstIdx π dom b ls = some u
  | [], ⟨_, hmem, _⟩ => by simp at hmem
  | l :: ls, hex => by
      dsimp only [termBlockFirstIdx]
      split_ifs with cond
      · exact ⟨0, rfl⟩
      · have hex' : ∃ l' ∈ ls, l'.1.1 = b ∧ litStatusPos π dom l' = none := by
          rcases hex with ⟨l', hl', hb, hs⟩
          rcases List.mem_cons.mp hl' with rfl | hmem
          · exact False.elim (cond ⟨hb, hs⟩)
          · exact ⟨l', hmem, hb, hs⟩
        rcases termBlockFirstIdx_exists π dom b ls hex' with ⟨u', hu'⟩
        exact ⟨u' + 1, by simp [hu']⟩

private def termBlockNegIdxsAux {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (b : Fin D) (offset : Nat) (seen : List (Fin B)) :
    List (SplitLit D B) → List (Nat × Fin B)
  | [] => []
  | l :: ls =>
      if l.1.1 = b ∧ l.2 = false ∧ litStatusPos π dom l = none ∧ l.1.2 ∉ seen then
        (offset, l.1.2) :: termBlockNegIdxsAux π dom b (offset + 1) (l.1.2 :: seen) ls
      else
        termBlockNegIdxsAux π dom b (offset + 1) seen ls

private theorem termBlockNegIdxsAux_sound {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (b : Fin D) :
    ∀ (ls : List (SplitLit D B)) (offset : Nat) (seen : List (Fin B)),
      ((termBlockNegIdxsAux π dom b offset seen ls).map Prod.snd).Nodup ∧
      (∀ p ∈ termBlockNegIdxsAux π dom b offset seen ls, p.2 ∉ seen) ∧
      (∀ p ∈ termBlockNegIdxsAux π dom b offset seen ls,
        ∃ h : p.1 - offset < ls.length, offset ≤ p.1 ∧
          ls[p.1 - offset] = ((b, p.2), false) ∧ litStatusPos π dom ls[p.1 - offset] = none)
  | [], _, _ => ⟨List.nodup_nil,
      fun p hp => (by dsimp only [termBlockNegIdxsAux] at hp; cases hp),
      fun p hp => (by dsimp only [termBlockNegIdxsAux] at hp; cases hp)⟩
  | l :: ls, offset, seen => by
      dsimp only [termBlockNegIdxsAux]
      split_ifs with cond
      · have ih := termBlockNegIdxsAux_sound π dom b ls (offset + 1) (l.1.2 :: seen)
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih.1⟩
          rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
          exact ih.2.1 p hp (hpeq ▸ List.mem_cons_self)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact cond.2.2.2
          · exact fun hseen => ih.2.1 p hp' (List.mem_cons_of_mem _ hseen)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨by simp, Nat.le_refl _, ?_, ?_⟩
            · simp only [Nat.sub_self, List.getElem_cons_zero]
              rcases l with ⟨⟨lb, lj⟩, lp⟩
              dsimp only at cond
              rw [cond.1, cond.2.1]
            · simpa only [Nat.sub_self, List.getElem_cons_zero] using cond.2.2.1
          · rcases ih.2.2 p hp' with ⟨hlen, hle, heq, hstat⟩
            have hsub : p.1 - offset = (p.1 - (offset + 1)) + 1 := by omega
            refine ⟨by simp; omega, by omega, ?_, ?_⟩
            · simp only [hsub, List.getElem_cons_succ]; exact heq
            · simp only [hsub, List.getElem_cons_succ]; exact hstat
      · have ih := termBlockNegIdxsAux_sound π dom b ls (offset + 1) seen
        refine ⟨ih.1, ih.2.1, ?_⟩
        intro p hp
        rcases ih.2.2 p hp with ⟨hlen, hle, heq, hstat⟩
        have hsub : p.1 - offset = (p.1 - (offset + 1)) + 1 := by omega
        refine ⟨by simp; omega, by omega, ?_, ?_⟩
        · simp only [hsub, List.getElem_cons_succ]; exact heq
        · simp only [hsub, List.getElem_cons_succ]; exact hstat

private theorem termBlockNegIdxsAux_complete {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (b : Fin D) :
    ∀ (ls : List (SplitLit D B)) (offset : Nat) (seen : List (Fin B)) (j : Fin B),
      j ∉ seen →
      (∃ l ∈ ls, l = ((b, j), false) ∧ litStatusPos π dom l = none) →
      ∃ u, (u, j) ∈ termBlockNegIdxsAux π dom b offset seen ls
  | [], _, _, _, _, ⟨_, hm, _⟩ => by simp at hm
  | l :: ls, offset, seen, j, hjseen, hex => by
      dsimp only [termBlockNegIdxsAux]
      split_ifs with cond
      · by_cases hlj : l.1.2 = j
        · exact ⟨offset, hlj ▸ List.mem_cons_self⟩
        · have hex' : ∃ l' ∈ ls, l' = ((b, j), false) ∧ litStatusPos π dom l' = none := by
            rcases hex with ⟨l', hl', hle, hls⟩
            rcases List.mem_cons.mp hl' with rfl | hmem
            · exact False.elim (hlj (by simp [hle]))
            · exact ⟨l', hmem, hle, hls⟩
          rcases termBlockNegIdxsAux_complete π dom b ls (offset + 1) (l.1.2 :: seen) j
              (fun h => by
                rcases List.mem_cons.mp h with he | h'
                · exact hlj he.symm
                · exact hjseen h') hex' with ⟨u, hu⟩
          exact ⟨u, List.mem_cons_of_mem _ hu⟩
      · have hex' : ∃ l' ∈ ls, l' = ((b, j), false) ∧ litStatusPos π dom l' = none := by
          rcases hex with ⟨l', hl', hle, hls⟩
          rcases List.mem_cons.mp hl' with rfl | hmem
          · exact False.elim (cond ⟨by simp [hle], by simp [hle], hls, by simp [hle, hjseen]⟩)
          · exact ⟨l', hmem, hle, hls⟩
        exact termBlockNegIdxsAux_complete π dom b ls (offset + 1) seen j hjseen hex'

private def termBlockNegIdxs {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (b : Fin D) (T : SplitTerm D B) : List (Nat × Fin B) :=
  termBlockNegIdxsAux π dom b 0 [] T

private def blockTailAux {B w : Nat} (hw : 1 ≤ w) : List (Nat × Fin B) → List (AuxTok w)
  | [] => []
  | [p] =>
      let u : Fin w := ⟨if p.1 < w then p.1 else 0, by split_ifs <;> omega⟩
      [.negEnd u]
  | p :: q :: rest =>
      let u : Fin w := ⟨if p.1 < w then p.1 else 0, by split_ifs <;> omega⟩
      .negCont u :: blockTailAux hw (q :: rest)

private def blockStepAuxToks {D B Q P : Nat} (w : Nat) (hw : 1 ≤ w) (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (T : SplitTerm D B)
    (b : Fin D) (val eot : Bool) : List (AuxTok w) × List (Fin D × Fin B) :=
  let u0n := (termBlockFirstIdx π dom b T).getD 0
  let u0 : Fin w := ⟨if u0n < w then u0n else 0, by split_ifs <;> omega⟩
  let negPairs := termBlockNegIdxs π dom b T
  let cs := negPairs.map fun p => (b, p.2)
  match negPairs with
  | [] => ([.blockEnd u0 val eot], [])
  | p :: rest => (.blockCont u0 val eot :: blockTailAux hw (p :: rest), cs)

private def traceStepAuxToks {D B Q P : Nat} (w : Nat) (hw : 1 ≤ w) (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (T : SplitTerm D B) :
    List (Fin D) → List Bool → List (AuxTok w) × List (Fin D × Fin B)
  | [], _ => ([], [])
  | [b], [v] => blockStepAuxToks w hw π dom T b v true
  | [b], _ => blockStepAuxToks w hw π dom T b false true
  | b :: b' :: bs, v :: vs =>
      let (t1, c1) := blockStepAuxToks w hw π dom T b v false
      let (t2, c2) := traceStepAuxToks w hw π dom T (b' :: bs) vs
      (t1 ++ t2, c1 ++ c2)
  | b :: b' :: bs, [] =>
      let (t1, c1) := blockStepAuxToks w hw π dom T b false false
      let (t2, c2) := traceStepAuxToks w hw π dom T (b' :: bs) []
      (t1 ++ t2, c1 ++ c2)

private def traceAuxToks {D B Q P : Nat} (w : Nat) (hw : 1 ≤ w) (π : ProjOutcome D B Q P) :
    (dom : Fin D → Option Bool) → List (CDTTraceStep D B) → List (AuxTok w) × List (Fin D × Fin B)
  | _, [] => ([], [])
  | dom, st :: rest =>
      let (t1, c1) := traceStepAuxToks w hw π dom st.term st.blocks st.vals
      let (t2, c2) := traceAuxToks w hw π (applyBlockVals dom st.blocks st.vals) rest
      (t1 ++ t2, c1 ++ c2)

mutual
  private def decodeAuxStream {D B Q P w : Nat} (hQ : 1 ≤ Q) (hP : 1 ≤ P) (F : SplitDNF D B) :
      ProjOutcome D B Q P → (Fin D → Option Bool) → Option (SplitTerm D B) → List (AuxTok w) →
        Option (ProjOutcome D B Q P)
    | π, _, _, [] => some π
    | π, dom, curTerm, tok :: rest =>
        let optT := match curTerm with
          | some T => some T
          | none => firstLiveTermPos F π dom
        match optT with
        | none => none
        | some T =>
            match tok with
            | .blockEnd u0 val eot =>
                if h : u0.1 < T.length then
                  let b := T[u0.1].1.1
                  let π1 := setBlockHeadZero hQ π b
                  let dom1 := setBlockDom dom b val
                  let cur1 := if eot then none else some T
                  decodeAuxStream hQ hP F π1 dom1 cur1 rest
                else none
            | .blockCont u0 val eot =>
                if h : u0.1 < T.length then
                  let b := T[u0.1].1.1
                  let π1 := setBlockHeadZero hQ π b
                  let dom1 := setBlockDom dom b val
                  let cur1 := if eot then none else some T
                  decodeAuxNegTail hQ hP F T π1 dom1 cur1 rest
                else none
            | .negEnd _ => none
            | .negCont _ => none

  private def decodeAuxNegTail {D B Q P w : Nat} (hQ : 1 ≤ Q) (hP : 1 ≤ P) (F : SplitDNF D B)
      (T : SplitTerm D B) (π : ProjOutcome D B Q P)
      (dom1 : Fin D → Option Bool) (cur1 : Option (SplitTerm D B)) :
      List (AuxTok w) → Option (ProjOutcome D B Q P)
    | [] => none
    | .negEnd u :: rest =>
        if h : u.1 < T.length then
          let l := T[u.1]
          decodeAuxStream hQ hP F (setCoordZero hP π l.1.1 l.1.2) dom1 cur1 rest
        else none
    | .negCont u :: rest =>
        if h : u.1 < T.length then
          let l := T[u.1]
          decodeAuxNegTail hQ hP F T (setCoordZero hP π l.1.1 l.1.2) dom1 cur1 rest
        else none
    | .blockEnd _ _ _ :: _ => none
    | .blockCont _ _ _ :: _ => none
end

private theorem setBlockHeadZero_eq {D B Q P : Nat} (hQ : 1 ≤ Q) (π : ProjOutcome D B Q P)
    (b x : Fin D) :
    setBlockHeadZero hQ π b x = if x = b then (⟨0, hQ⟩, (π x).2) else π x := rfl

private theorem setCoordZero_eq {D B Q P : Nat} (hP : 1 ≤ P) (π : ProjOutcome D B Q P)
    (b : Fin D) (j : Fin B) (x : Fin D) :
    setCoordZero hP π b j x =
      if x = b then ((π x).1, fun j' => if j' = j then ⟨0, hP⟩ else (π x).2 j') else π x := rfl

private theorem fin_val_eq_zero_iff {M : Nat} (hM : 1 ≤ M) (x : Fin M) :
    x.1 = 0 ↔ x = ⟨0, hM⟩ :=
  ⟨fun h => Fin.ext h, fun h => by rw [h]⟩

private theorem termLiveBlocksPos_props {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (T : SplitTerm D B) (b : Fin D)
    (hb : b ∈ termLiveBlocksPos π dom T) :
    dom b = none ∧ (π b).1.1 = 0 ∧ ∃ l ∈ T, l.1.1 = b ∧ litStatusPos π dom l = none := by
  dsimp only [termLiveBlocksPos] at hb
  rw [mem_dedupFin, List.mem_filterMap] at hb
  rcases hb with ⟨l, hlT, hl⟩
  cases hs : litStatusPos π dom l with
  | some _ => simp [hs] at hl
  | none =>
      simp only [hs, Option.some.injEq] at hl
      subst hl
      have hspec := (litStatusPos_spec π dom (fun x => (dom x).getD false)
        (fun x v h => by simp [h]) l).2 hs
      rcases hspec with ⟨_, hq0, hd0, _⟩
      exact ⟨hd0, hq0, l, hlT, rfl, hs⟩

private theorem termBlockFirstIdx_eq_of_mem {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (T : SplitTerm D B) (b : Fin D)
    (hb : b ∈ termLiveBlocksPos π dom T) :
    ∃ (u : Nat) (hu : u < T.length),
      termBlockFirstIdx π dom b T = some u ∧
      T[u].1.1 = b ∧ litStatusPos π dom T[u] = none := by
  have hex : ∃ l ∈ T, l.1.1 = b ∧ litStatusPos π dom l = none :=
    (termLiveBlocksPos_props π dom T b hb).2.2
  rcases termBlockFirstIdx_exists π dom b T hex with ⟨u, hu⟩
  rcases termBlockFirstIdx_spec π dom b T u hu with ⟨hlt, hlb, hls⟩
  exact ⟨u, hlt, hu, hlb, hls⟩

private theorem termBlockNegIdxs_props {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (dom : Fin D → Option Bool) (b : Fin D) (T : SplitTerm D B) :
    ((termBlockNegIdxs π dom b T).map Prod.snd).Nodup ∧
    (∀ p ∈ termBlockNegIdxs π dom b T,
      ∃ h : p.1 < T.length, T[p.1] = ((b, p.2), false) ∧ litStatusPos π dom T[p.1] = none) ∧
    (∀ j : Fin B, (∃ l ∈ T, l = ((b, j), false) ∧ litStatusPos π dom l = none) →
      ∃ u, (u, j) ∈ termBlockNegIdxs π dom b T) := by
  have hs := termBlockNegIdxsAux_sound π dom b T 0 []
  have hc := termBlockNegIdxsAux_complete π dom b T 0 []
  refine ⟨hs.1, ?_, fun j hj => hc j (by simp) hj⟩
  intro p hp
  rcases hs.2.2 p hp with ⟨hlt, _, heq, hstat⟩
  exact ⟨by simpa using hlt, by simpa using heq, by simpa using hstat⟩

private theorem blockTailAux_prepend_enum {B w : Nat} (hw : 1 ≤ w) (kRest mRest : Nat)
    (tailToks : List (AuxTok w)) (htail : tailToks ∈ enumAuxBlocks w kRest mRest) :
    ∀ (p : Nat × Fin B) (ps : List (Nat × Fin B)),
      blockTailAux hw (p :: ps) ++ tailToks ∈ enumAuxNegTail w kRest (ps.length + mRest)
  | p, [] => by
      dsimp only [blockTailAux, List.length_nil]
      rw [Nat.zero_add]
      cases mRest with
      | zero =>
          rw [enumAuxNegTail, List.mem_flatMap]
          let u : Fin w := ⟨if p.1 < w then p.1 else 0, by split_ifs <;> omega⟩
          exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨tailToks, htail, rfl⟩⟩
      | succ m' =>
          rw [enumAuxNegTail, List.mem_append]; left; rw [List.mem_flatMap]
          let u : Fin w := ⟨if p.1 < w then p.1 else 0, by split_ifs <;> omega⟩
          exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨tailToks, htail, rfl⟩⟩
  | p, q :: rest => by
      dsimp only [blockTailAux, List.length_cons]
      have hm : rest.length + 1 + mRest = rest.length + mRest + 1 := by omega
      rw [hm, enumAuxNegTail]
      rw [List.mem_append]; right; rw [List.mem_flatMap]
      let u : Fin w := ⟨if p.1 < w then p.1 else 0, by split_ifs <;> omega⟩
      exact ⟨u, List.mem_finRange u,
        List.mem_map.mpr ⟨_, blockTailAux_prepend_enum hw kRest mRest tailToks htail q rest, rfl⟩⟩

private theorem blockStepAuxToks_prepend_enum {D B Q P w : Nat} (hw : 1 ≤ w)
    (π : ProjOutcome D B Q P) (dom : Fin D → Option Bool) (T : SplitTerm D B)
    (b : Fin D) (val eot : Bool) (kRest mRest : Nat) (tailToks : List (AuxTok w))
    (htail : tailToks ∈ enumAuxBlocks w kRest mRest) :
    (blockStepAuxToks w hw π dom T b val eot).1 ++ tailToks ∈
      enumAuxBlocks w (1 + kRest) ((blockStepAuxToks w hw π dom T b val eot).2.length + mRest) := by
  dsimp only [blockStepAuxToks]
  cases hneg : termBlockNegIdxs π dom b T with
  | nil =>
      simp only [List.length_map, List.length_nil, Nat.zero_add]
      have h1 : 1 + kRest = kRest + 1 := by omega
      rw [h1, enumAuxBlocks.eq_def]
      rw [List.mem_append]; left; rw [List.mem_flatMap]
      let u0n := (termBlockFirstIdx π dom b T).getD 0
      let u0 : Fin w := ⟨if u0n < w then u0n else 0, by split_ifs <;> omega⟩
      exact ⟨(u0, val, eot), mem_allBlockHeaderPairs w _, List.mem_map.mpr ⟨tailToks, htail, rfl⟩⟩
  | cons p ps =>
      simp only [List.length_map, List.length_cons]
      have hadd : ps.length + 1 + mRest = ps.length + mRest + 1 := by omega
      have h1 : 1 + kRest = kRest + 1 := by omega
      rw [h1, hadd, enumAuxBlocks.eq_def]
      rw [List.mem_append]; right; rw [List.mem_flatMap]
      let u0n := (termBlockFirstIdx π dom b T).getD 0
      let u0 : Fin w := ⟨if u0n < w then u0n else 0, by split_ifs <;> omega⟩
      exact ⟨(u0, val, eot), mem_allBlockHeaderPairs w _,
        List.mem_map.mpr ⟨_, blockTailAux_prepend_enum hw kRest mRest tailToks htail p ps, rfl⟩⟩

private theorem traceStepAuxToks_enum {D B Q P w : Nat} (hw : 1 ≤ w)
    (π : ProjOutcome D B Q P) (dom : Fin D → Option Bool) (T : SplitTerm D B) :
    ∀ (bs : List (Fin D)) (vs : List Bool) (kRest mRest : Nat)
      (tailToks : List (AuxTok w)),
      tailToks ∈ enumAuxBlocks w kRest mRest →
      (traceStepAuxToks w hw π dom T bs vs).1 ++ tailToks ∈
        enumAuxBlocks w (bs.length + kRest) ((traceStepAuxToks w hw π dom T bs vs).2.length + mRest)
  | [], _, _, _, tailToks, htail => by simpa [traceStepAuxToks] using htail
  | [b], [v], kRest, mRest, tailToks, htail =>
      blockStepAuxToks_prepend_enum hw π dom T b v true kRest mRest tailToks htail
  | [b], [], kRest, mRest, tailToks, htail =>
      blockStepAuxToks_prepend_enum hw π dom T b false true kRest mRest tailToks htail
  | [b], _ :: _ :: _, kRest, mRest, tailToks, htail =>
      blockStepAuxToks_prepend_enum hw π dom T b false true kRest mRest tailToks htail
  | b :: b' :: bs, v :: vs, kRest, mRest, tailToks, htail => by
      have ih := traceStepAuxToks_enum hw π dom T (b' :: bs) vs kRest mRest tailToks htail
      have hp := blockStepAuxToks_prepend_enum hw π dom T b v false _ _ _ ih
      have hlen : (b :: b' :: bs).length + kRest = 1 + ((b' :: bs).length + kRest) := by
        simp; omega
      rw [traceStepAuxToks]; dsimp only
      rw [List.append_assoc, List.length_append, Nat.add_assoc, hlen]
      exact hp
  | b :: b' :: bs, [], kRest, mRest, tailToks, htail => by
      have ih := traceStepAuxToks_enum hw π dom T (b' :: bs) [] kRest mRest tailToks htail
      have hp := blockStepAuxToks_prepend_enum hw π dom T b false false _ _ _ ih
      have hlen : (b :: b' :: bs).length + kRest = 1 + ((b' :: bs).length + kRest) := by
        simp; omega
      rw [traceStepAuxToks]; dsimp only
      rw [List.append_assoc, List.length_append, Nat.add_assoc, hlen]
      exact hp

private def AgreeOutside {D B Q P : Nat} (pi1 pi2 : ProjOutcome D B Q P)
    (bs : List (Fin D)) (cs : List (Fin D × Fin B)) : Prop :=
  (∀ x, x ∉ bs → (pi1 x).1 = (pi2 x).1) ∧
  (∀ x j, (x, j) ∉ cs → (pi1 x).2 j = (pi2 x).2 j) ∧
  (∀ x ∈ bs, (pi1 x).1.1 ≠ 0 ∧ (pi2 x).1.1 = 0) ∧
  (∀ p ∈ cs, ((pi1 p.1).2 p.2).1 ≠ 0 ∧ ((pi2 p.1).2 p.2).1 = 0)

private theorem agreeOutside_eq {D B Q P : Nat} {pi1 pi2 : ProjOutcome D B Q P}
    (h : AgreeOutside pi1 pi2 [] []) : pi1 = pi2 := by
  funext x
  apply Prod.ext
  · exact h.1 x (by simp)
  · funext j; exact h.2.1 x j (by simp)

private theorem agreeOutside_setBlockHeadZero {D B Q P : Nat} (hQ : 1 ≤ Q)
    {pi1 pi2 : ProjOutcome D B Q P} {b : Fin D} {bs : List (Fin D)} {cs : List (Fin D × Fin B)}
    (h : AgreeOutside pi1 pi2 (b :: bs) cs) (hb : b ∉ bs) :
    AgreeOutside (setBlockHeadZero hQ pi1 b) pi2 bs cs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [setBlockHeadZero]
    split_ifs with hxb
    · subst hxb; exact Fin.ext (h.2.2.1 x List.mem_cons_self).2.symm
    · exact h.1 x (fun hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hxb rfl
        · exact hx hmem')
  · intro x j hx
    dsimp only [setBlockHeadZero]
    split_ifs <;> exact h.2.1 x j hx
  · intro x hx
    dsimp only [setBlockHeadZero]
    split_ifs with hxb
    · subst hxb; exact False.elim (hb hx)
    · exact h.2.2.1 x (List.mem_cons_of_mem _ hx)
  · intro p hp
    dsimp only [setBlockHeadZero]
    split_ifs <;> exact h.2.2.2 p hp

private theorem agreeOutside_setCoordZero {D B Q P : Nat} (hP : 1 ≤ P)
    {pi1 pi2 : ProjOutcome D B Q P} {bs : List (Fin D)} {p : Fin D × Fin B} {cs : List (Fin D × Fin B)}
    (h : AgreeOutside pi1 pi2 bs (p :: cs)) (hp : p ∉ cs) :
    AgreeOutside (setCoordZero hP pi1 p.1 p.2) pi2 bs cs := by
  rcases p with ⟨px, pj⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [setCoordZero]
    split_ifs <;> exact h.1 x hx
  · intro x j hxj
    by_cases hxb : x = px
    · subst hxb
      by_cases hjj : j = pj
      · subst hjj
        simpa [setCoordZero] using Fin.ext (h.2.2.2 (x, j) List.mem_cons_self).2.symm
      · simp only [setCoordZero, ↓reduceIte, hjj]
        exact h.2.1 x j (fun hm => by
          rcases List.mem_cons.mp hm with hpe | hm'
          · exact hjj (Prod.mk.inj hpe).2
          · exact hxj hm')
    · simp only [setCoordZero, hxb, ↓reduceIte]
      exact h.2.1 x j (fun hm => by
        rcases List.mem_cons.mp hm with hpe | hm'
        · exact hxb (Prod.mk.inj hpe).1
        · exact hxj hm')
  · intro x hx
    dsimp only [setCoordZero]
    split_ifs <;> exact h.2.2.1 x hx
  · intro q hq
    rcases q with ⟨qx, qj⟩
    by_cases hqb : qx = px
    · subst hqb
      by_cases hqj : qj = pj
      · subst hqj; exact False.elim (hp hq)
      · simp only [setCoordZero, ↓reduceIte, hqj]
        exact h.2.2.2 (qx, qj) (List.mem_cons_of_mem _ hq)
    · simp only [setCoordZero, hqb, ↓reduceIte]
      exact h.2.2.2 (qx, qj) (List.mem_cons_of_mem _ hq)

private theorem litStatusPos_agree_killed {D B Q P : Nat}
    {pi1 pi2 : ProjOutcome D B Q P} {bs : List (Fin D)} {cs : List (Fin D × Fin B)}
    {dom : Fin D → Option Bool}
    (hagree : AgreeOutside pi1 pi2 bs cs)
    (hdomB : ∀ b ∈ bs, dom b = none)
    (hdomC : ∀ p ∈ cs, dom p.1 = none)
    (hπ2C : ∀ p ∈ cs, (pi2 p.1).1.1 = 0)
    {l : SplitLit D B} (hk : litStatusPos pi2 dom l = some false) :
    litStatusPos pi1 dom l = some false := by
  dsimp only [litStatusPos] at hk ⊢
  by_cases hc2 : ((pi2 l.1.1).2 l.1.2).1 ≠ 0
  · have hnc : l.1 ∉ cs := fun hm => hc2 (hagree.2.2.2 l.1 hm).2
    rw [hagree.2.1 l.1.1 l.1.2 hnc]
    simpa [hc2] using hk
  · have hc0 : ((pi2 l.1.1).2 l.1.2).1 = 0 := Classical.byContradiction hc2
    simp only [hc2, ↓reduceIte] at hk
    by_cases hq2 : ((pi2 l.1.1).1).1 ≠ 0
    · have hnb : l.1.1 ∉ bs := fun hm => hq2 (hagree.2.2.1 l.1.1 hm).2
      have hnc : l.1 ∉ cs := fun hm => hq2 (hπ2C l.1 hm)
      have hq1 : ((pi1 l.1.1).1).1 ≠ 0 := by rw [hagree.1 l.1.1 hnb]; exact hq2
      have hc1 : ((pi1 l.1.1).2 l.1.2).1 = 0 := by rw [hagree.2.1 l.1.1 l.1.2 hnc]; exact hc0
      simp [hc1, hq1]
      simpa [hq2] using hk
    · have hq0 : ((pi2 l.1.1).1).1 = 0 := Classical.byContradiction hq2
      simp only [hq2, ↓reduceIte] at hk
      cases hd : dom l.1.1 with
      | none => simp [hd] at hk
      | some yv =>
          have hnb : l.1.1 ∉ bs := fun hm => by have := hdomB l.1.1 hm; rw [hd] at this; cases this
          have hnc : l.1 ∉ cs := fun hm => by have := hdomC l.1 hm; rw [hd] at this; cases this
          rw [hagree.2.1 l.1.1 l.1.2 hnc, hagree.1 l.1.1 hnb]
          simpa [hc2, hq2, hd] using hk

private theorem termAlivePos_agree_pos {D B Q P : Nat} {F : SplitDNF D B}
    (_hNoCon : NoContradictoryLits F)
    {pi1 pi2 : ProjOutcome D B Q P} {bs : List (Fin D)} {cs : List (Fin D × Fin B)}
    {dom : Fin D → Option Bool}
    (hagree : AgreeOutside pi1 pi2 bs cs)
    (hdomB : ∀ b ∈ bs, dom b = none)
    (hdomC : ∀ p ∈ cs, dom p.1 = none)
    (hπ2C : ∀ p ∈ cs, (pi2 p.1).1.1 = 0)
    {T : SplitTerm D B} (_hTF : T ∈ F) (hAlive : termAlivePos pi2 dom T = true)
    (hSubB : ∀ b ∈ termLiveBlocksPos pi2 dom T, b ∈ bs)
    (hNegC : ∀ b ∈ termLiveBlocksPos pi2 dom T, ∀ j,
      (((b, j), false) ∈ T ∧ litStatusPos pi2 dom ((b, j), false) = none) → (b, j) ∈ cs)
    (hPosC : ∀ b ∈ termLiveBlocksPos pi2 dom T, ∀ j,
      ((b, j), true) ∈ T → (b, j) ∉ cs) :
    termAlivePos pi1 dom T = true := by
  dsimp only [termAlivePos] at hAlive ⊢
  rw [List.all_eq_true] at hAlive ⊢
  intro l hlT
  have hl2 := hAlive l hlT
  have hlNe : litStatusPos pi2 dom l ≠ some false := by
    cases h : litStatusPos pi2 dom l <;> simp_all
  cases hs2 : litStatusPos pi2 dom l with
  | some bv =>
      have hbv : bv = true := by cases bv <;> simp_all
      subst hbv
      dsimp only [litStatusPos] at hs2 ⊢
      by_cases hc2 : ((pi2 l.1.1).2 l.1.2).1 ≠ 0
      · have hnc : l.1 ∉ cs := fun hm => hc2 (hagree.2.2.2 l.1 hm).2
        rw [hagree.2.1 l.1.1 l.1.2 hnc]
        simpa [hc2] using hs2
      · have hc0 : ((pi2 l.1.1).2 l.1.2).1 = 0 := Classical.byContradiction hc2
        simp only [hc2, ↓reduceIte] at hs2
        by_cases hq2 : ((pi2 l.1.1).1).1 ≠ 0
        · have hnb : l.1.1 ∉ bs := fun hm => hq2 (hagree.2.2.1 l.1.1 hm).2
          have hnc : l.1 ∉ cs := fun hm => hq2 (hπ2C l.1 hm)
          rw [hagree.2.1 l.1.1 l.1.2 hnc, hagree.1 l.1.1 hnb]
          simpa [hc2, hq2] using hs2
        · simp only [hq2, ↓reduceIte] at hs2
          cases hd : dom l.1.1 with
          | none => simp [hd] at hs2
          | some yv =>
              have hnb : l.1.1 ∉ bs := fun hm => by
                have := hdomB l.1.1 hm; rw [hd] at this; cases this
              have hnc : l.1 ∉ cs := fun hm => by
                have := hdomC l.1 hm; rw [hd] at this; cases this
              rw [hagree.2.1 l.1.1 l.1.2 hnc, hagree.1 l.1.1 hnb]
              simpa [hc2, hq2, hd] using hs2
  | none =>
      have hbMem : l.1.1 ∈ termLiveBlocksPos pi2 dom T := by
        dsimp only [termLiveBlocksPos]
        rw [mem_dedupFin, List.mem_filterMap]
        exact ⟨l, hlT, by simp [hs2]⟩
      have hbBs : l.1.1 ∈ bs := hSubB l.1.1 hbMem
      have hq1 : ((pi1 l.1.1).1).1 ≠ 0 := (hagree.2.2.1 l.1.1 hbBs).1
      rcases l with ⟨⟨lb, lj⟩, pol⟩
      cases pol with
      | true =>
          have hnc : (lb, lj) ∉ cs := hPosC lb hbMem lj hlT
          have hc02 : ((pi2 lb).2 lj).1 = 0 := by
            cases h : ((pi2 lb).2 lj).1 with
            | zero => rfl
            | succ k => simp [litStatusPos, h] at hs2
          have hc1 : ((pi1 lb).2 lj).1 = 0 := by
            rw [hagree.2.1 lb lj hnc]; exact hc02
          have hst : litStatusPos pi1 dom ((lb, lj), true) = some true := by
            simp [litStatusPos, hc1, hq1, polBool]
          rw [hst]; decide
      | false =>
          have hcs : (lb, lj) ∈ cs := hNegC lb hbMem lj ⟨hlT, hs2⟩
          have hc1 : ((pi1 lb).2 lj).1 ≠ 0 := (hagree.2.2.2 (lb, lj) hcs).1
          have hst : litStatusPos pi1 dom ((lb, lj), false) = some true := by
            simp [litStatusPos, hc1, polBool]
          rw [hst]; decide

private theorem blockStepAuxToks_props {D B Q P w : Nat} (hw : 1 ≤ w)
    (π : ProjOutcome D B Q P) (dom : Fin D → Option Bool) (T : SplitTerm D B)
    (b : Fin D) (val eot : Bool) :
    (∀ p ∈ (blockStepAuxToks w hw π dom T b val eot).2,
      p.1 = b ∧ (π p.1).1.1 = 0 ∧ ((π p.1).2 p.2).1 = 0 ∧ dom p.1 = none ∧
      ((p.1, p.2), false) ∈ T ∧ litStatusPos π dom ((p.1, p.2), false) = none) ∧
    ((blockStepAuxToks w hw π dom T b val eot).2).Nodup ∧
    (∀ j : Fin B, (((b, j), false) ∈ T ∧ litStatusPos π dom ((b, j), false) = none) →
      (b, j) ∈ (blockStepAuxToks w hw π dom T b val eot).2) := by
  dsimp only [blockStepAuxToks]
  have hpr := termBlockNegIdxs_props π dom b T
  cases hneg : termBlockNegIdxs π dom b T with
  | nil =>
      refine ⟨(fun _ h => by cases h), List.nodup_nil, ?_⟩
      intro j hj
      rcases hpr.2.2 j ⟨_, hj.1, rfl, hj.2⟩ with ⟨u, hu⟩
      rw [hneg] at hu; cases hu
  | cons p ps =>
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rw [List.mem_map] at hq
        rcases hq with ⟨r, hr, rfl⟩
        have hr' : r ∈ termBlockNegIdxs π dom b T := hneg ▸ hr
        rcases hpr.2.1 r hr' with ⟨hlt, hTeq, hstat⟩
        have hspec := (litStatusPos_spec π dom (fun x => (dom x).getD false)
          (fun x v h => by simp [h]) T[r.1]).2 hstat
        rw [hTeq] at hspec
        refine ⟨rfl, hspec.2.1, hspec.1, hspec.2.2.1, ?_, ?_⟩
        · rw [← hTeq]; exact List.getElem_mem hlt
        · rw [← hTeq]; exact hstat
      · have hnd : ((termBlockNegIdxs π dom b T).map Prod.snd).Nodup := hpr.1
        rw [hneg] at hnd
        have hinj : Function.Injective (fun x : Fin B => (b, x)) :=
          fun _ _ h => (Prod.mk.inj h).2
        have hnd2 := hnd.map hinj
        rw [List.map_map] at hnd2
        exact hnd2
      · intro j hj
        rcases hpr.2.2 j ⟨_, hj.1, rfl, hj.2⟩ with ⟨u, hu⟩
        rw [hneg] at hu
        exact List.mem_map.mpr ⟨(u, j), hu, rfl⟩

private theorem traceStepAuxToks_props {D B Q P w : Nat} (hw : 1 ≤ w)
    (π : ProjOutcome D B Q P) (dom : Fin D → Option Bool) (T : SplitTerm D B) :
    ∀ (bs : List (Fin D)) (vs : List Bool),
      (∀ p ∈ (traceStepAuxToks w hw π dom T bs vs).2,
        p.1 ∈ bs ∧ (π p.1).1.1 = 0 ∧ ((π p.1).2 p.2).1 = 0 ∧ dom p.1 = none ∧
        ((p.1, p.2), false) ∈ T ∧ litStatusPos π dom ((p.1, p.2), false) = none) ∧
      (bs.Nodup → ((traceStepAuxToks w hw π dom T bs vs).2).Nodup) ∧
      (∀ b ∈ bs, ∀ j : Fin B, (((b, j), false) ∈ T ∧ litStatusPos π dom ((b, j), false) = none) →
        (b, j) ∈ (traceStepAuxToks w hw π dom T bs vs).2)
  | [], _ => ⟨(fun _ h => by cases h), (fun _ => List.nodup_nil), (fun _ h => by cases h)⟩
  | [b], [v] => by
      have hp := blockStepAuxToks_props hw π dom T b v true
      exact ⟨fun q hq => let h := hp.1 q hq; ⟨h.1 ▸ List.mem_singleton.mpr rfl, h.2⟩,
        fun _ => hp.2.1, fun x hx j hj => by
          simp only [List.mem_singleton] at hx; subst hx; exact hp.2.2 j hj⟩
  | [b], [] => by
      have hp := blockStepAuxToks_props hw π dom T b false true
      exact ⟨fun q hq => let h := hp.1 q hq; ⟨h.1 ▸ List.mem_singleton.mpr rfl, h.2⟩,
        fun _ => hp.2.1, fun x hx j hj => by
          simp only [List.mem_singleton] at hx; subst hx; exact hp.2.2 j hj⟩
  | [b], _ :: _ :: _ => by
      have hp := blockStepAuxToks_props hw π dom T b false true
      exact ⟨fun q hq => let h := hp.1 q hq; ⟨h.1 ▸ List.mem_singleton.mpr rfl, h.2⟩,
        fun _ => hp.2.1, fun x hx j hj => by
          simp only [List.mem_singleton] at hx; subst hx; exact hp.2.2 j hj⟩
  | b :: b' :: bs, v :: vs => by
      have ih := traceStepAuxToks_props hw π dom T (b' :: bs) vs
      have h1 := blockStepAuxToks_props hw π dom T b v false
      dsimp only [traceStepAuxToks] at ih ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rw [List.mem_append] at hq
        rcases hq with hq1 | hq2
        · rcases h1.1 q hq1 with ⟨hb, hp⟩
          exact ⟨hb ▸ List.mem_cons_self, hp⟩
        · rcases ih.1 q hq2 with ⟨hb, hp⟩
          exact ⟨List.mem_cons_of_mem _ hb, hp⟩
      · intro hnd
        have hnd' := List.nodup_cons.mp hnd
        rw [List.nodup_append]
        refine ⟨h1.2.1, ih.2.1 hnd'.2, ?_⟩
        intro q hq1 r hq2 heq
        subst heq
        have hqb : q.1 = b := (h1.1 q hq1).1
        have hqr := (ih.1 q hq2).1
        rw [hqb] at hqr
        exact hnd'.1 hqr
      · intro x hx j hj
        rw [List.mem_append]
        rcases List.mem_cons.mp hx with rfl | hx'
        · left; exact h1.2.2 j hj
        · right; exact ih.2.2 x hx' j hj
  | b :: b' :: bs, [] => by
      have ih := traceStepAuxToks_props hw π dom T (b' :: bs) []
      have h1 := blockStepAuxToks_props hw π dom T b false false
      dsimp only [traceStepAuxToks] at ih ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rw [List.mem_append] at hq
        rcases hq with hq1 | hq2
        · rcases h1.1 q hq1 with ⟨hb, hp⟩
          exact ⟨hb ▸ List.mem_cons_self, hp⟩
        · rcases ih.1 q hq2 with ⟨hb, hp⟩
          exact ⟨List.mem_cons_of_mem _ hb, hp⟩
      · intro hnd
        have hnd' := List.nodup_cons.mp hnd
        rw [List.nodup_append]
        refine ⟨h1.2.1, ih.2.1 hnd'.2, ?_⟩
        intro q hq1 r hq2 heq
        subst heq
        have hqb : q.1 = b := (h1.1 q hq1).1
        have hqr := (ih.1 q hq2).1
        rw [hqb] at hqr
        exact hnd'.1 hqr
      · intro x hx j hj
        rw [List.mem_append]
        rcases List.mem_cons.mp hx with rfl | hx'
        · left; exact h1.2.2 j hj
        · right; exact ih.2.2 x hx' j hj

private theorem traceAuxToks_enum {D B Q P w : Nat} (hw : 1 ≤ w)
    (π : ProjOutcome D B Q P) :
    ∀ (tr : List (CDTTraceStep D B)) (dom : Fin D → Option Bool),
      (traceAuxToks w hw π dom tr).1 ∈
        enumAuxBlocks w (blocksOfTrace tr).length (traceAuxToks w hw π dom tr).2.length
  | [], _ => by simp [traceAuxToks, blocksOfTrace, enumAuxBlocks]
  | st :: rest, dom => by
      have ih := traceAuxToks_enum hw π rest (applyBlockVals dom st.blocks st.vals)
      dsimp only [traceAuxToks, blocksOfTrace]
      rw [List.length_append, List.length_append]
      exact traceStepAuxToks_enum hw π dom st.term st.blocks st.vals _ _ _ ih

private theorem traceAuxToks_props {D B Q P w : Nat} (hw : 1 ≤ w)
    (F : SplitDNF D B) (π : ProjOutcome D B Q P) :
    ∀ (tr : List (CDTTraceStep D B)) (dom : Fin D → Option Bool),
      ValidFailTrace F π dom tr →
      (blocksOfTrace tr).Nodup ∧
      (∀ b ∈ blocksOfTrace tr, dom b = none ∧ (π b).1.1 = 0) ∧
      ((traceAuxToks w hw π dom tr).2).Nodup ∧
      (∀ p ∈ (traceAuxToks w hw π dom tr).2,
        p.1 ∈ blocksOfTrace tr ∧ dom p.1 = none ∧ (π p.1).1.1 = 0 ∧ ((π p.1).2 p.2).1 = 0)
  | [], _, hv => by cases hv
  | [st], dom, hv => by
      rcases hv with ⟨_, hbs, _, _⟩
      dsimp only [traceAuxToks, blocksOfTrace]
      rw [List.append_nil, List.append_nil]
      have hnd : st.blocks.Nodup := hbs ▸ nodup_dedupFin _
      have hpr := traceStepAuxToks_props hw π dom st.term st.blocks st.vals
      refine ⟨hnd, ?_, hpr.2.1 hnd, ?_⟩
      · intro b hb
        have htl := termLiveBlocksPos_props π dom st.term b (hbs ▸ hb)
        exact ⟨htl.1, htl.2.1⟩
      · intro p hp
        rcases hpr.1 p hp with ⟨hb, hq0, hc0, hd0, _, _⟩
        exact ⟨hb, hd0, hq0, hc0⟩
  | st :: st' :: rest, dom, hv => by
      rcases hv with ⟨_, hbs, _, hlen, hvrest⟩
      have ih := traceAuxToks_props hw F π (st' :: rest) (applyBlockVals dom st.blocks st.vals) hvrest
      dsimp only [traceAuxToks, blocksOfTrace]
      have hndSt : st.blocks.Nodup := hbs ▸ nodup_dedupFin _
      have hpr := traceStepAuxToks_props hw π dom st.term st.blocks st.vals
      have hdisj : ∀ b ∈ st.blocks, b ∉ blocksOfTrace (st' :: rest) := by
        intro b hb hbrest
        have hdomNone := (ih.2.1 b hbrest).1
        exact applyBlockVals_mem_none_false st.blocks st.vals dom b hlen hb hdomNone
      have hndAll : (st.blocks ++ blocksOfTrace (st' :: rest)).Nodup := by
        rw [List.nodup_append]
        exact ⟨hndSt, ih.1, fun b₁ h1 b₂ h2 he => hdisj b₁ h1 (he ▸ h2)⟩
      refine ⟨hndAll, ?_, ?_, ?_⟩
      · intro b hb
        rw [List.mem_append] at hb
        rcases hb with h1 | h2
        · have htl := termLiveBlocksPos_props π dom st.term b (hbs ▸ h1)
          exact ⟨htl.1, htl.2.1⟩
        · have htl := ih.2.1 b h2
          have hbNot : b ∉ st.blocks := fun h1 => hdisj b h1 h2
          rw [applyBlockVals_none_of_not_mem st.blocks st.vals dom b hbNot] at htl
          exact htl
      · rw [List.nodup_append]
        refine ⟨hpr.2.1 hndSt, ih.2.2.1, ?_⟩
        intro p₁ hp₁ p₂ hp₂ heq
        subst heq
        have hb1 := (hpr.1 p₁ hp₁).1
        have hb2 := (ih.2.2.2 p₁ hp₂).1
        exact hdisj p₁.1 hb1 hb2
      · intro p hp
        rw [List.mem_append] at hp
        rcases hp with h1 | h2
        · rcases hpr.1 p h1 with ⟨hb, hq0, hc0, hd0, _, _⟩
          exact ⟨List.mem_append_left _ hb, hd0, hq0, hc0⟩
        · rcases ih.2.2.2 p h2 with ⟨hb, hdom, hq0, hc0⟩
          have hbNot : p.1 ∉ st.blocks := fun h1 => hdisj p.1 h1 hb
          rw [applyBlockVals_none_of_not_mem st.blocks st.vals dom p.1 hbNot] at hdom
          exact ⟨List.mem_append_right _ hb, hdom, hq0, hc0⟩

private theorem decodeAuxNegTail_block {D B Q P w : Nat} (hQ : 1 ≤ Q) (hP : 1 ≤ P)
    (hw : 1 ≤ w) (F : SplitDNF D B) (T : SplitTerm D B) (hTw : T.length ≤ w)
    (b : Fin D) (pi2 : ProjOutcome D B Q P) (dom1 : Fin D → Option Bool)
    (cur1 : Option (SplitTerm D B)) (bs_rem : List (Fin D)) (cs_rem : List (Fin D × Fin B))
    (tailToks : List (AuxTok w)) :
    ∀ (p : Nat × Fin B) (ps : List (Nat × Fin B)),
      (∀ q ∈ p :: ps, ∃ h : q.1 < T.length, T[q.1] = ((b, q.2), false)) →
      ((p :: ps).map Prod.snd).Nodup →
      (∀ q ∈ p :: ps, (b, q.2) ∉ cs_rem) →
      ∀ (pi1 : ProjOutcome D B Q P),
        AgreeOutside pi1 pi2 bs_rem (((p :: ps).map fun r => (b, r.2)) ++ cs_rem) →
        ∃ pi_after, AgreeOutside pi_after pi2 bs_rem cs_rem ∧
          decodeAuxNegTail hQ hP F T pi1 dom1 cur1
            (blockTailAux hw (p :: ps) ++ tailToks) =
          decodeAuxStream hQ hP F pi_after dom1 cur1 tailToks
  | p, [], hpT, _, hpNot, pi1, hagree => by
      dsimp only [blockTailAux, List.cons_append, List.nil_append, decodeAuxNegTail]
      rcases hpT p List.mem_cons_self with ⟨hlt, hTeq⟩
      have hpw : p.1 < w := Nat.lt_of_lt_of_le hlt hTw
      simp only [hpw, ↓reduceIte, hlt, ↓reduceDIte, hTeq]
      have hagr' := agreeOutside_setCoordZero hP (by simpa using hagree) (hpNot p List.mem_cons_self)
      exact ⟨setCoordZero hP pi1 b p.2, hagr', rfl⟩
  | p, q :: rest, hpT, hnd, hpNot, pi1, hagree => by
      dsimp only [blockTailAux, List.cons_append, decodeAuxNegTail]
      rcases hpT p List.mem_cons_self with ⟨hlt, hTeq⟩
      have hpw : p.1 < w := Nat.lt_of_lt_of_le hlt hTw
      simp only [hpw, ↓reduceIte, hlt, ↓reduceDIte, hTeq]
      have hnd' := List.nodup_cons.mp (by simpa using hnd : (p.2 :: (q :: rest).map Prod.snd).Nodup)
      have hpOut : (b, p.2) ∉ (((q :: rest).map fun r => (b, r.2)) ++ cs_rem) := by
        intro hm
        rw [List.mem_append] at hm
        rcases hm with h1 | h2
        · rw [List.mem_map] at h1
          rcases h1 with ⟨r, hr, heq⟩
          have hr2 := (Prod.mk.inj heq).2
          exact hnd'.1 (hr2 ▸ List.mem_map_of_mem hr)
        · exact hpNot p List.mem_cons_self h2
      have hagr' := agreeOutside_setCoordZero hP (by simpa [List.map_cons] using hagree) hpOut
      exact decodeAuxNegTail_block hQ hP hw F T hTw b pi2 dom1 cur1 bs_rem cs_rem tailToks q rest
        (fun r hr => hpT r (List.mem_cons_of_mem _ hr)) hnd'.2
        (fun r hr => hpNot r (List.mem_cons_of_mem _ hr))
        (setCoordZero hP pi1 b p.2) hagr'

private theorem decodeAuxStream_blockStep {D B Q P w : Nat} (hQ : 1 ≤ Q) (hP : 1 ≤ P)
    (hw : 1 ≤ w) (F : SplitDNF D B) (pi2 : ProjOutcome D B Q P) (domTerm domCur : Fin D → Option Bool)
    (T : SplitTerm D B) (hTw : T.length ≤ w) (b : Fin D) (val eot : Bool)
    (hbLive : b ∈ termLiveBlocksPos pi2 domTerm T)
    (bs_rem : List (Fin D)) (cs_rem : List (Fin D × Fin B))
    (tailToks : List (AuxTok w)) (pi1 : ProjOutcome D B Q P)
    (hbNot : b ∉ bs_rem)
    (hcsNot : ∀ p ∈ (blockStepAuxToks w hw pi2 domTerm T b val eot).2, p ∉ cs_rem)
    (hagree : AgreeOutside pi1 pi2 (b :: bs_rem) ((blockStepAuxToks w hw pi2 domTerm T b val eot).2 ++ cs_rem))
    (curTerm : Option (SplitTerm D B))
    (hcur : curTerm = some T ∨ (curTerm = none ∧ firstLiveTermPos F pi1 domCur = some T)) :
    ∃ pi_after, AgreeOutside pi_after pi2 bs_rem cs_rem ∧
      decodeAuxStream hQ hP F pi1 domCur curTerm
        ((blockStepAuxToks w hw pi2 domTerm T b val eot).1 ++ tailToks) =
      decodeAuxStream hQ hP F pi_after (setBlockDom domCur b val) (if eot then none else some T) tailToks := by
  rcases termBlockFirstIdx_eq_of_mem pi2 domTerm T b hbLive with ⟨u0n, hu0lt, hu0eq, hu0b, _⟩
  have hu0w : u0n < w := Nat.lt_of_lt_of_le hu0lt hTw
  have hpr := termBlockNegIdxs_props pi2 domTerm b T
  dsimp only [blockStepAuxToks] at hcsNot hagree ⊢
  cases hneg : termBlockNegIdxs pi2 domTerm b T with
  | nil =>
      dsimp only [List.cons_append]
      rcases hcur with rfl | ⟨rfl, hfl⟩
      · rw [decodeAuxStream.eq_def]
        simp only [hu0eq, Option.getD_some, hu0w, ↓reduceIte, hu0lt, ↓reduceDIte, hu0b]
        exact ⟨setBlockHeadZero hQ pi1 b,
          agreeOutside_setBlockHeadZero hQ (by simpa [hneg] using hagree) hbNot, rfl⟩
      · rw [decodeAuxStream.eq_def]
        simp only [hfl, hu0eq, Option.getD_some, hu0w, ↓reduceIte, hu0lt, ↓reduceDIte, hu0b]
        exact ⟨setBlockHeadZero hQ pi1 b,
          agreeOutside_setBlockHeadZero hQ (by simpa [hneg] using hagree) hbNot, rfl⟩
  | cons p ps =>
      dsimp only [List.cons_append]
      have hagr1 := agreeOutside_setBlockHeadZero hQ (by simpa [hneg] using hagree) hbNot
      have hpT : ∀ q ∈ p :: ps, ∃ h : q.1 < T.length, T[q.1] = ((b, q.2), false) := by
        intro q hq
        rcases hpr.2.1 q (hneg ▸ hq) with ⟨hl, he, _⟩
        exact ⟨hl, he⟩
      have hnd : ((p :: ps).map Prod.snd).Nodup := hneg ▸ hpr.1
      have hpNot : ∀ q ∈ p :: ps, (b, q.2) ∉ cs_rem := fun q hq =>
        hcsNot (b, q.2) (by rw [hneg]; exact List.mem_map.mpr ⟨q, hq, rfl⟩)
      rcases hcur with rfl | ⟨rfl, hfl⟩
      · rw [decodeAuxStream.eq_def]
        simp only [hu0eq, Option.getD_some, hu0w, ↓reduceIte, hu0lt, ↓reduceDIte, hu0b]
        exact decodeAuxNegTail_block hQ hP hw F T hTw b pi2 (setBlockDom domCur b val)
          (if eot then none else some T) bs_rem cs_rem tailToks p ps hpT hnd hpNot
          (setBlockHeadZero hQ pi1 b) (by simpa [List.map_cons] using hagr1)
      · rw [decodeAuxStream.eq_def]
        simp only [hfl, hu0eq, Option.getD_some, hu0w, ↓reduceIte, hu0lt, ↓reduceDIte, hu0b]
        exact decodeAuxNegTail_block hQ hP hw F T hTw b pi2 (setBlockDom domCur b val)
          (if eot then none else some T) bs_rem cs_rem tailToks p ps hpT hnd hpNot
          (setBlockHeadZero hQ pi1 b) (by simpa [List.map_cons] using hagr1)

private theorem decodeAuxStream_traceStep_core {D B Q P w : Nat} (hQ : 1 ≤ Q) (hP : 1 ≤ P)
    (hw : 1 ≤ w) (F : SplitDNF D B) (pi2 : ProjOutcome D B Q P) (domTerm : Fin D → Option Bool)
    (T : SplitTerm D B) (hTw : T.length ≤ w) :
    ∀ (bs : List (Fin D)) (vs : List Bool) (domCur : Fin D → Option Bool)
      (bs_rem : List (Fin D)) (cs_rem : List (Fin D × Fin B))
      (tailToks : List (AuxTok w)) (pi1 : ProjOutcome D B Q P)
      (curTerm : Option (SplitTerm D B)),
      bs ≠ [] → vs.length = bs.length → bs.Nodup →
      (∀ b ∈ bs, b ∈ termLiveBlocksPos pi2 domTerm T) →
      (∀ b ∈ bs, b ∉ bs_rem) →
      (∀ p ∈ (traceStepAuxToks w hw pi2 domTerm T bs vs).2, p ∉ cs_rem) →
      AgreeOutside pi1 pi2 (bs ++ bs_rem) ((traceStepAuxToks w hw pi2 domTerm T bs vs).2 ++ cs_rem) →
      (curTerm = some T ∨ (curTerm = none ∧ firstLiveTermPos F pi1 domCur = some T)) →
      ∃ pi_after, AgreeOutside pi_after pi2 bs_rem cs_rem ∧
        decodeAuxStream hQ hP F pi1 domCur curTerm
          ((traceStepAuxToks w hw pi2 domTerm T bs vs).1 ++ tailToks) =
        decodeAuxStream hQ hP F pi_after (applyBlockVals domCur bs vs) none tailToks
  | [], _, _, _, _, _, _, _, hne, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | [b], [v], domCur, bs_rem, cs_rem, tailToks, pi1, curTerm, _, _, _, hLive, hNot, hcsNot, hagree, hcur => by
      dsimp only [traceStepAuxToks, applyBlockVals] at hcsNot hagree ⊢
      exact decodeAuxStream_blockStep hQ hP hw F pi2 domTerm domCur T hTw b v true
        (hLive b List.mem_cons_self) bs_rem cs_rem tailToks pi1
        (hNot b List.mem_cons_self) hcsNot (by simpa using hagree) curTerm hcur
  | [b], [], _, _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | [b], _ :: _ :: _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | b :: b' :: bs, [], _, _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | b :: b' :: bs, v :: vs, domCur, bs_rem, cs_rem, tailToks, pi1, curTerm,
      _, hlen, hnd, hLive, hNot, hcsNot, hagree, hcur => by
      dsimp only [traceStepAuxToks, applyBlockVals] at hcsNot hagree ⊢
      have hnd' := List.nodup_cons.mp hnd
      have hbNotRest : b ∉ (b' :: bs) ++ bs_rem := by
        intro hm
        rw [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact hnd'.1 h1
        · exact hNot b List.mem_cons_self h2
      have hcsNot1 : ∀ p ∈ (blockStepAuxToks w hw pi2 domTerm T b v false).2,
          p ∉ (traceStepAuxToks w hw pi2 domTerm T (b' :: bs) vs).2 ++ cs_rem := by
        intro p hp hm
        rw [List.mem_append] at hm
        rcases hm with h1 | h2
        · have hb1 := (blockStepAuxToks_props hw pi2 domTerm T b v false).1 p hp
          have hb2 := (traceStepAuxToks_props hw pi2 domTerm T (b' :: bs) vs).1 p h1
          exact hnd'.1 (hb1.1 ▸ hb2.1)
        · exact hcsNot p (List.mem_append_left _ hp) h2
      have hagr' : AgreeOutside pi1 pi2 (b :: ((b' :: bs) ++ bs_rem))
          ((blockStepAuxToks w hw pi2 domTerm T b v false).2 ++
            ((traceStepAuxToks w hw pi2 domTerm T (b' :: bs) vs).2 ++ cs_rem)) := by
        simpa [List.cons_append, List.append_assoc] using hagree
      rcases decodeAuxStream_blockStep hQ hP hw F pi2 domTerm domCur T hTw b v false
          (hLive b List.mem_cons_self) ((b' :: bs) ++ bs_rem)
          ((traceStepAuxToks w hw pi2 domTerm T (b' :: bs) vs).2 ++ cs_rem)
          ((traceStepAuxToks w hw pi2 domTerm T (b' :: bs) vs).1 ++ tailToks)
          pi1 hbNotRest hcsNot1 hagr' curTerm hcur with ⟨pi_mid, hagrMid, heq1⟩
      rw [List.append_assoc, heq1]
      exact decodeAuxStream_traceStep_core hQ hP hw F pi2 domTerm T hTw
        (b' :: bs) vs (setBlockDom domCur b v) bs_rem cs_rem tailToks pi_mid (some T)
        (by simp) (by simpa using hlen) hnd'.2
        (fun x hx => hLive x (List.mem_cons_of_mem _ hx))
        (fun x hx => hNot x (List.mem_cons_of_mem _ hx))
        (fun p hp => hcsNot p (List.mem_append_right _ hp))
        hagrMid (Or.inl rfl)

private theorem decodeAuxStream_traceAuxToks {D B Q P w : Nat} (hQ : 1 ≤ Q) (hP : 1 ≤ P)
    (hw : 1 ≤ w) (F : SplitDNF D B) (hF : IsSplitWidthDNF w F) (hNoCon : NoContradictoryLits F)
    (pi2 : ProjOutcome D B Q P) :
    ∀ (tr : List (CDTTraceStep D B)) (dom : Fin D → Option Bool) (pi1 : ProjOutcome D B Q P),
      ValidFailTrace F pi2 dom tr →
      AgreeOutside pi1 pi2 (blocksOfTrace tr) (traceAuxToks w hw pi2 dom tr).2 →
      decodeAuxStream hQ hP F pi1 dom none (traceAuxToks w hw pi2 dom tr).1 = some pi2
  | [], _, _, hv, _ => by cases hv
  | st :: rest, dom, pi1, hv, hagree => by
      have hpr := traceAuxToks_props hw F pi2 (st :: rest) dom hv
      have hdomB : ∀ b ∈ blocksOfTrace (st :: rest), dom b = none := fun b hb => (hpr.2.1 b hb).1
      have hdomC : ∀ p ∈ (traceAuxToks w hw pi2 dom (st :: rest)).2, dom p.1 = none :=
        fun p hp => (hpr.2.2.2 p hp).2.1
      have hπ2C : ∀ p ∈ (traceAuxToks w hw pi2 dom (st :: rest)).2, (pi2 p.1).1.1 = 0 :=
        fun p hp => (hpr.2.2.2 p hp).2.2.1
      have hfl2 : firstLiveTermPos F pi2 dom = some st.term := by
        cases rest with
        | nil => exact hv.1
        | cons _ _ => exact hv.1
      have hbsEq : st.blocks = termLiveBlocksPos pi2 dom st.term := by
        cases rest with
        | nil => exact hv.2.1
        | cons _ _ => exact hv.2.1
      have hne : st.blocks ≠ [] := by
        cases rest with
        | nil => exact hv.2.2.1
        | cons _ _ => exact hv.2.2.1
      have hlen : st.vals.length = st.blocks.length := by
        cases rest with
        | nil => exact hv.2.2.2
        | cons _ _ => exact hv.2.2.2.1
      have hTF : st.term ∈ F := firstLiveTermPos_mem hfl2
      have hTw : st.term.length ≤ w := (hF st.term hTF).1
      have hAlive2 : termAlivePos pi2 dom st.term = true := firstLiveTermPos_alive hfl2
      have hstProps := traceStepAuxToks_props hw pi2 dom st.term st.blocks st.vals
      have hndAll : (blocksOfTrace (st :: rest)).Nodup := hpr.1
      have hdisjB : ∀ b ∈ st.blocks, b ∉ blocksOfTrace rest := by
        cases rest with
        | nil => intro b _ hm; simp [blocksOfTrace] at hm
        | cons _ _ =>
            intro b hb hm
            dsimp only [blocksOfTrace] at hndAll
            exact ((List.nodup_append.mp hndAll).2.2 b hb b hm rfl)
      have hcsNdAll : ((traceAuxToks w hw pi2 dom (st :: rest)).2).Nodup := hpr.2.2.1
      have hdisjC : ∀ p ∈ (traceStepAuxToks w hw pi2 dom st.term st.blocks st.vals).2,
          p ∉ (traceAuxToks w hw pi2 (applyBlockVals dom st.blocks st.vals) rest).2 := by
        intro p hp hm
        dsimp only [traceAuxToks] at hcsNdAll
        exact ((List.nodup_append.mp hcsNdAll).2.2 p hp p hm rfl)
      have hPosC : ∀ b ∈ termLiveBlocksPos pi2 dom st.term, ∀ j,
          ((b, j), true) ∈ st.term → (b, j) ∉ (traceAuxToks w hw pi2 dom (st :: rest)).2 := by
        intro b hb j hpos hmem
        dsimp only [traceAuxToks] at hmem
        rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · have hneg := (hstProps.1 (b, j) h1).2.2.2.2.1
          exact hNoCon st.term hTF (b, j) hpos hneg
        · have hrestP := traceAuxToks_props hw F pi2 rest (applyBlockVals dom st.blocks st.vals)
          cases rest with
          | nil => simp [traceAuxToks] at h2
          | cons st' r' =>
              have hbRest := ((hrestP hv.2.2.2.2).2.2.2 (b, j) h2).1
              exact hdisjB b (hbsEq ▸ hb) hbRest
      have hAlive1 : termAlivePos pi1 dom st.term = true := by
        refine termAlivePos_agree_pos hNoCon hagree hdomB hdomC hπ2C hTF hAlive2
          (fun b hb => List.mem_append_left _ (hbsEq ▸ hb))
          (fun b hb j hj => List.mem_append_left _ (hstProps.2.2 b (hbsEq ▸ hb) j hj))
          hPosC
      have hfl1 : firstLiveTermPos F pi1 dom = some st.term := by
        refine firstLiveTermPos_eq_of_alive_before F hfl2 (fun T' hT' hkill => ?_) hAlive1
        dsimp only [termAlivePos] at hkill ⊢
        have hex : ∃ l ∈ T', litStatusPos pi2 dom l = some false := by
          by_contra hno
          have hall : T'.all (fun l => litStatusPos pi2 dom l != some false) = true := by
            rw [List.all_eq_true]
            intro l hl
            cases hs : litStatusPos pi2 dom l with
            | none => rfl
            | some bv =>
                cases bv with
                | true => rfl
                | false => exact False.elim (hno ⟨l, hl, hs⟩)
          rw [hall] at hkill; cases hkill
        rcases hex with ⟨l, hlT', hlk⟩
        have hlk1 := litStatusPos_agree_killed hagree hdomB hdomC hπ2C hlk
        cases hall : T'.all (fun l => litStatusPos pi1 dom l != some false) with
        | false => rfl
        | true =>
            have := List.all_eq_true.mp hall l hlT'
            rw [hlk1] at this; cases this
      have hndSt : st.blocks.Nodup := hbsEq ▸ nodup_dedupFin _
      dsimp only [traceAuxToks] at hagree ⊢
      rcases decodeAuxStream_traceStep_core hQ hP hw F pi2 dom st.term hTw st.blocks st.vals dom
          (blocksOfTrace rest) (traceAuxToks w hw pi2 (applyBlockVals dom st.blocks st.vals) rest).2
          (traceAuxToks w hw pi2 (applyBlockVals dom st.blocks st.vals) rest).1
          pi1 none hne hlen hndSt (fun b hb => hbsEq ▸ hb) hdisjB hdisjC hagree
          (Or.inr ⟨rfl, hfl1⟩) with ⟨pi_after, hagrAfter, heq⟩
      rw [heq]
      cases rest with
      | nil =>
          dsimp only [traceAuxToks, blocksOfTrace] at hagrAfter ⊢
          rw [decodeAuxStream.eq_def]
          exact congrArg some (agreeOutside_eq hagrAfter)
      | cons st' r' =>
          exact decodeAuxStream_traceAuxToks hQ hP hw F hF hNoCon pi2 (st' :: r')
            (applyBlockVals dom st.blocks st.vals) pi_after hv.2.2.2.2 hagrAfter

/-! #### Counting Bad Projections via Razborov's Injection -/

private theorem nodup_product {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (xs.product ys).Nodup := by
  dsimp only [List.product]
  apply nodup_flatMap_of_disjoint hx
  · intro a _
    exact hy.map (fun _ _ h => (Prod.mk.inj h).2)
  · intro a₁ _ a₂ _ hne p h1 h2
    rw [List.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem product_length {α β : Type} (xs : List α) (ys : List β) :
    (xs.product ys).length = xs.length * ys.length := by
  dsimp only [List.product]
  rw [flatMap_length_sum]
  have hc : (xs.map fun x => (ys.map (x, ·)).length) = xs.map fun _ => ys.length := by
    apply List.map_congr_left; intro x _; simp
  rw [hc, sum_map_const']

private theorem mem_product {α β : Type} (xs : List α) (ys : List β) (a : α) (b : β) :
    (a, b) ∈ xs.product ys ↔ a ∈ xs ∧ b ∈ ys := by
  dsimp only [List.product]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, heq⟩
    cases heq
    exact ⟨hx, hy⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private theorem filter_sum_partition {α : Type} :
    ∀ (n : Nat) (xs : List α) (key : α → Nat),
      (∀ x ∈ xs, key x ≤ n) →
      xs.length = ((List.range (n + 1)).map fun k => (xs.filter fun x => decide (key x = k)).length).sum
  | 0, xs, key, hle => by
      simp only [Nat.zero_add, List.range_one, List.map_singleton, List.sum_singleton]
      have hall : xs.filter (fun x => decide (key x = 0)) = xs := by
        rw [List.filter_eq_self]
        intro x hx; have := hle x hx; exact decide_eq_true (by omega)
      rw [hall]
  | n' + 1, xs, key, hle => by
      have hsplit : xs.length = (xs.filter fun x => decide (key x ≤ n')).length +
          (xs.filter fun x => decide (key x = n' + 1)).length := by
        induction xs with
        | nil => rfl
        | cons x rest ihx =>
            have hle' : key x ≤ n' + 1 := hle x List.mem_cons_self
            have ihr := ihx (fun y hy => hle y (List.mem_cons_of_mem _ hy))
            simp only [List.filter_cons, List.length_cons]
            by_cases hk : key x ≤ n'
            · have hne : key x ≠ n' + 1 := by omega
              simp [hk, hne]; omega
            · have heq : key x = n' + 1 := by omega
              simp [hk, heq]; omega
      have ih' := filter_sum_partition n' (xs.filter fun x => decide (key x ≤ n')) key (fun x hx => by
        simpa using (List.mem_filter.mp hx).2)
      have hfilt : (List.range (n' + 1)).map (fun k =>
          ((xs.filter fun x => decide (key x ≤ n')).filter fun x => decide (key x = k)).length) =
          (List.range (n' + 1)).map (fun k => (xs.filter fun x => decide (key x = k)).length) := by
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        congr 1
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases he : key x = k
        · have hkLe : k ≤ n' := by omega
          simp [he, hkLe]
        · simp [he]
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      rw [← hfilt, ← ih']
      exact hsplit

private def enumVec {α : Type} : (n : Nat) → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, xs => xs.flatMap fun a => (enumVec n xs).map (a :: ·)

private theorem enumVec_length {α : Type} (xs : List α) :
    ∀ n : Nat, (enumVec n xs).length = xs.length ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [enumVec]
      rw [flatMap_length_sum]
      have hc : (xs.map fun a => ((enumVec n xs).map (a :: ·)).length) =
          xs.map fun _ => (enumVec n xs).length := by
        apply List.map_congr_left; intro a _; simp
      rw [hc, sum_map_const', enumVec_length xs n, Nat.pow_succ, Nat.mul_comm]

private theorem enumVec_nodup {α : Type} {xs : List α} (hxs : xs.Nodup) :
    ∀ n : Nat, (enumVec n xs).Nodup
  | 0 => List.nodup_singleton []
  | n + 1 => by
      dsimp only [enumVec]
      apply nodup_flatMap_of_disjoint hxs
      · intro a _
        exact (enumVec_nodup hxs n).map (fun _ _ h => (List.cons.inj h).2)
      · intro a₁ _ a₂ _ hne l h1 h2
        rw [List.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

private theorem mem_enumVec {α : Type} (xs : List α) :
    ∀ (n : Nat) (vs : List α), vs ∈ enumVec n xs ↔ vs.length = n ∧ ∀ a ∈ vs, a ∈ xs
  | 0, vs => by
      cases vs with
      | nil => simp [enumVec]
      | cons _ _ => simp [enumVec]
  | n + 1, vs => by
      cases vs with
      | nil => simp [enumVec]
      | cons a rest =>
          dsimp only [enumVec]
          rw [List.mem_flatMap]
          constructor
          · rintro ⟨a', ha', hm⟩
            rw [List.mem_map] at hm
            rcases hm with ⟨r', hr', heq⟩
            cases heq
            have ihr := (mem_enumVec xs n rest).mp hr'
            refine ⟨by simp [ihr.1], fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha'
            · exact ihr.2 x hx'
          · rintro ⟨hlen, hall⟩
            have ha := hall a List.mem_cons_self
            have hr := (mem_enumVec xs n rest).mpr
              ⟨by simpa using hlen, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
            exact ⟨a, ha, List.mem_map.mpr ⟨rest, hr, rfl⟩⟩

private def patchHeadsPairs {D B Q P : Nat} (π : ProjOutcome D B Q P) :
    List (Fin D × Fin Q) → Fin D → Fin Q
  | [], x => (π x).1
  | (b, q) :: rest, x => if x = b then q else patchHeadsPairs π rest x

private theorem patchHeadsPairs_not_mem {D B Q P : Nat} (π : ProjOutcome D B Q P) :
    ∀ (ps : List (Fin D × Fin Q)) (x : Fin D),
      (∀ p ∈ ps, p.1 ≠ x) → patchHeadsPairs π ps x = (π x).1
  | [], _, _ => rfl
  | (b, q) :: rest, x, h => by
      have hxb : x ≠ b := (h (b, q) List.mem_cons_self).symm
      simpa [patchHeadsPairs, hxb] using
        patchHeadsPairs_not_mem π rest x (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem patchHeadsPairs_mem {D B Q P : Nat} (π : ProjOutcome D B Q P) :
    ∀ (ps : List (Fin D × Fin Q)) (b : Fin D) (q : Fin Q),
      (ps.map Prod.fst).Nodup → (b, q) ∈ ps → patchHeadsPairs π ps b = q
  | [], _, _, _, hm => by cases hm
  | (b', q') :: rest, b, q, hnd, hm => by
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with hpe | hm'
      · cases hpe; simp [patchHeadsPairs]
      · have hne : b ≠ b' := by
          intro he; subst he
          exact hnd'.1 (List.mem_map.mpr ⟨(b, q), hm', rfl⟩)
        simpa [patchHeadsPairs, hne] using patchHeadsPairs_mem π rest b q hnd'.2 hm'

private def patchCoordsPairs {D B Q P : Nat} (π : ProjOutcome D B Q P) :
    List ((Fin D × Fin B) × Fin P) → Fin D → Fin B → Fin P
  | [], x, j => (π x).2 j
  | ((b, j₀), p) :: rest, x, j =>
      if (x, j) = (b, j₀) then p else patchCoordsPairs π rest x j

private theorem patchCoordsPairs_not_mem {D B Q P : Nat} (π : ProjOutcome D B Q P) :
    ∀ (ps : List ((Fin D × Fin B) × Fin P)) (x : Fin D) (j : Fin B),
      (∀ q ∈ ps, q.1 ≠ (x, j)) → patchCoordsPairs π ps x j = (π x).2 j
  | [], _, _, _ => rfl
  | ((b, j₀), p) :: rest, x, j, h => by
      have hne : (x, j) ≠ (b, j₀) := (h ((b, j₀), p) List.mem_cons_self).symm
      simpa [patchCoordsPairs, hne] using
        patchCoordsPairs_not_mem π rest x j (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem patchCoordsPairs_mem {D B Q P : Nat} (π : ProjOutcome D B Q P) :
    ∀ (ps : List ((Fin D × Fin B) × Fin P)) (b : Fin D) (j : Fin B) (p : Fin P),
      (ps.map Prod.fst).Nodup → ((b, j), p) ∈ ps → patchCoordsPairs π ps b j = p
  | [], _, _, _, _, hm => by cases hm
  | ((b', j'), p') :: rest, b, j, p, hnd, hm => by
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with hpe | hm'
      · cases hpe; simp [patchCoordsPairs]
      · have hne : (b, j) ≠ (b', j') := by
          intro he
          exact hnd'.1 (he ▸ List.mem_map.mpr ⟨((b, j), p), hm', rfl⟩)
        simpa [patchCoordsPairs, hne] using patchCoordsPairs_mem π rest b j p hnd'.2 hm'

private def patchProjVec {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (bs : List (Fin D)) (qs : List (Fin Q))
    (cs : List (Fin D × Fin B)) (ps : List (Fin P)) : ProjOutcome D B Q P :=
  fun b => (patchHeadsPairs π (bs.zip qs) b, patchCoordsPairs π (cs.zip ps) b)

private theorem map_fst_zip_eq {α β : Type} :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
      simp [List.zip_cons_cons, map_fst_zip_eq xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem agreeOutside_patchProjVec {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (bs : List (Fin D)) (qs : List (Fin Q)) (hbs : bs.Nodup) (hqlen : qs.length = bs.length)
    (hqs : ∀ q ∈ qs, q.1 ≠ 0) (hπb : ∀ b ∈ bs, (π b).1.1 = 0)
    (cs : List (Fin D × Fin B)) (ps : List (Fin P)) (hcs : cs.Nodup) (hplen : ps.length = cs.length)
    (hps : ∀ p ∈ ps, p.1 ≠ 0) (hπc : ∀ p ∈ cs, ((π p.1).2 p.2).1 = 0) :
    AgreeOutside (patchProjVec π bs qs cs ps) π bs cs := by
  have hndB : ((bs.zip qs).map Prod.fst).Nodup := by
    rw [map_fst_zip_eq bs qs hqlen]; exact hbs
  have hndC : ((cs.zip ps).map Prod.fst).Nodup := by
    rw [map_fst_zip_eq cs ps hplen]; exact hcs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact patchHeadsPairs_not_mem π (bs.zip qs) x (fun p hp he => by
      have := List.of_mem_zip hp
      exact hx (he ▸ this.1))
  · intro x j hx
    exact patchCoordsPairs_not_mem π (cs.zip ps) x j (fun q hq he => by
      have := List.of_mem_zip hq
      exact hx (he ▸ this.1))
  · intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hzipLen : (bs.zip qs).length = bs.length := by simp [List.length_zip, hqlen]
    have hmem : (bs[i], qs[i]'(Nat.lt_of_lt_of_eq hi hqlen.symm)) ∈ bs.zip qs := by
      have hm := List.getElem_mem (l := bs.zip qs) (n := i) (by omega)
      rwa [List.getElem_zip] at hm
    have hm := patchHeadsPairs_mem π (bs.zip qs) bs[i] (qs[i]'(Nat.lt_of_lt_of_eq hi hqlen.symm)) hndB hmem
    refine ⟨?_, hπb _ hx⟩
    dsimp only [patchProjVec]; rw [hm]
    exact hqs _ (List.getElem_mem _)
  · intro p hp
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    have hzipLen : (cs.zip ps).length = cs.length := by simp [List.length_zip, hplen]
    have hmem : (cs[i], ps[i]'(Nat.lt_of_lt_of_eq hi hplen.symm)) ∈ cs.zip ps := by
      have hm := List.getElem_mem (l := cs.zip ps) (n := i) (by omega)
      rwa [List.getElem_zip] at hm
    have hm := patchCoordsPairs_mem π (cs.zip ps) cs[i].1 cs[i].2
      (ps[i]'(Nat.lt_of_lt_of_eq hi hplen.symm)) hndC hmem
    refine ⟨?_, hπc _ hp⟩
    dsimp only [patchProjVec]; rw [hm]
    exact hps _ (List.getElem_mem _)

private theorem patchProjVec_recover_qs {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (bs : List (Fin D)) (qs : List (Fin Q)) (hbs : bs.Nodup) (hqlen : qs.length = bs.length)
    (cs : List (Fin D × Fin B)) (ps : List (Fin P)) :
    qs = bs.map (fun b => (patchProjVec π bs qs cs ps b).1) := by
  have hndB : ((bs.zip qs).map Prod.fst).Nodup := by
    rw [map_fst_zip_eq bs qs hqlen]; exact hbs
  apply List.ext_getElem (by simp [hqlen])
  intro i hi1 hi2
  have hiB : i < bs.length := by simpa [hqlen] using hi1
  have hzipLen : (bs.zip qs).length = bs.length := by simp [List.length_zip, hqlen]
  have hmem : (bs[i], qs[i]) ∈ bs.zip qs := by
    have hm := List.getElem_mem (l := bs.zip qs) (n := i) (by omega)
    rwa [List.getElem_zip] at hm
  have hm := patchHeadsPairs_mem π (bs.zip qs) bs[i] qs[i] hndB hmem
  simpa [patchProjVec] using hm.symm

private theorem patchProjVec_recover_ps {D B Q P : Nat} (π : ProjOutcome D B Q P)
    (bs : List (Fin D)) (qs : List (Fin Q))
    (cs : List (Fin D × Fin B)) (ps : List (Fin P)) (hcs : cs.Nodup) (hplen : ps.length = cs.length) :
    ps = cs.map (fun p => (patchProjVec π bs qs cs ps p.1).2 p.2) := by
  have hndC : ((cs.zip ps).map Prod.fst).Nodup := by
    rw [map_fst_zip_eq cs ps hplen]; exact hcs
  apply List.ext_getElem (by simp [hplen])
  intro i hi1 hi2
  have hiC : i < cs.length := by simpa [hplen] using hi1
  have hzipLen : (cs.zip ps).length = cs.length := by simp [List.length_zip, hplen]
  have hmem : (cs[i], ps[i]) ∈ cs.zip ps := by
    have hm := List.getElem_mem (l := cs.zip ps) (n := i) (by omega)
    rwa [List.getElem_zip] at hm
  have hm := patchCoordsPairs_mem π (cs.zip ps) cs[i].1 cs[i].2 ps[i] hndC hmem
  simpa [patchProjVec] using hm.symm

private theorem badKM_length_le {D B w s k m : Nat} (hw : 1 ≤ w)
    (F : SplitDNF D B) (hF : IsSplitWidthDNF w F) :
    let Q := 32 * w + 1
    let P := 16 * w + 1
    let F' := cleanSplitDNF F
    let badKM := (allProjOutcomes D B Q P).filter fun π =>
      (buildCDT F' π s (fun _ => none)).isNone &&
      decide ((blocksOfTrace (extractCDTFailTrace F' π s (fun _ => none))).length = k) &&
      decide ((traceAuxToks w hw π (fun _ => none) (extractCDTFailTrace F' π s (fun _ => none))).2.length = m)
    badKM.length * 4 ^ k * 4 ^ m ≤ (allProjOutcomes D B Q P).length := by
  intro Q P F' badKM
  have hQ : 1 ≤ Q := by omega
  have hP : 1 ≤ P := by omega
  have hF' : IsSplitWidthDNF w F' := cleanSplitDNF_width hF
  have hNoCon : NoContradictoryLits F' := cleanSplitDNF_noContradictory F
  let qList := allNonZeroFin Q hQ
  let pList := allNonZeroFin P hP
  let expand : ProjOutcome D B Q P → List (ProjOutcome D B Q P × List (AuxTok w)) := fun π =>
    let tr := extractCDTFailTrace F' π s (fun _ => none)
    let bs := blocksOfTrace tr
    let cs := (traceAuxToks w hw π (fun _ => none) tr).2
    let toks := (traceAuxToks w hw π (fun _ => none) tr).1
    (enumVec k qList).flatMap fun qs =>
      (enumVec m pList).map fun ps => (patchProjVec π bs qs cs ps, toks)
  let lhs := badKM.flatMap expand
  let rhs := (allProjOutcomes D B Q P).product (enumAuxBlocks w k m)
  have hBadNd : badKM.Nodup := (allProjOutcomes_nodup D B Q P).filter _
  have hExpandLen : ∀ π ∈ badKM, (expand π).length = (32 * w) ^ k * (16 * w) ^ m := by
    intro π _
    dsimp only [expand]
    rw [flatMap_length_sum]
    have hc : ((enumVec k qList).map fun qs =>
        ((enumVec m pList).map fun ps =>
          (patchProjVec π (blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)) qs
            (traceAuxToks w hw π (fun _ => none)
              (extractCDTFailTrace F' π s fun _ => none)).2 ps,
            (traceAuxToks w hw π (fun _ => none)
              (extractCDTFailTrace F' π s fun _ => none)).1)).length) =
        (enumVec k qList).map fun _ => (16 * w) ^ m := by
      apply List.map_congr_left
      intro qs _
      rw [List.length_map, enumVec_length, allNonZeroFin_length]
      have hPm : P - 1 = 16 * w := by omega
      rw [hPm]
    rw [hc, sum_map_const', enumVec_length, allNonZeroFin_length]
    have hQm : Q - 1 = 32 * w := by omega
    rw [hQm]
  have hLhsLen : lhs.length = badKM.length * ((32 * w) ^ k * (16 * w) ^ m) := by
    dsimp only [lhs]
    rw [flatMap_length_sum]
    have hc : (badKM.map fun π => (expand π).length) = badKM.map fun _ => (32 * w) ^ k * (16 * w) ^ m := by
      apply List.map_congr_left; exact hExpandLen
    rw [hc, sum_map_const']
  have hSpecπ : ∀ π ∈ badKM,
      let tr := extractCDTFailTrace F' π s (fun _ => none)
      ValidFailTrace F' π (fun _ => none) tr ∧
      (blocksOfTrace tr).length = k ∧
      (traceAuxToks w hw π (fun _ => none) tr).2.length = m := by
    intro π hπ
    have hf := (List.mem_filter.mp hπ).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    have hnone : buildCDT F' π s (fun _ => none) = none := by
      cases h : buildCDT F' π s (fun _ => none) with
      | none => rfl
      | some _ => simp [h] at hf
    exact ⟨(extractCDTFailTrace_spec F' π s (fun _ => none) hnone).1, hf.1.2, hf.2⟩
  have hDecode : ∀ π ∈ badKM, ∀ qs ∈ enumVec k qList, ∀ ps ∈ enumVec m pList,
      let tr := extractCDTFailTrace F' π s (fun _ => none)
      let bs := blocksOfTrace tr
      let cs := (traceAuxToks w hw π (fun _ => none) tr).2
      let toks := (traceAuxToks w hw π (fun _ => none) tr).1
      decodeAuxStream hQ hP F' (patchProjVec π bs qs cs ps) (fun _ => none) none toks = some π := by
    intro π hπ qs hqs ps hps
    rcases hSpecπ π hπ with ⟨hv, hbk, hcm⟩
    have hpr := traceAuxToks_props hw F' π _ (fun _ => none) hv
    have hqs' := (mem_enumVec qList k qs).mp hqs
    have hps' := (mem_enumVec pList m ps).mp hps
    refine decodeAuxStream_traceAuxToks hQ hP hw F' hF' hNoCon π _ (fun _ => none) _ hv ?_
    refine agreeOutside_patchProjVec π _ qs hpr.1 (hqs'.1.trans hbk.symm)
      (fun q hq => ((mem_allNonZeroFin hQ q).mp (hqs'.2 q hq)))
      (fun b hb => (hpr.2.1 b hb).2)
      _ ps hpr.2.2.1 (hps'.1.trans hcm.symm)
      (fun p hp => ((mem_allNonZeroFin hP p).mp (hps'.2 p hp)))
      (fun p hp => (hpr.2.2.2 p hp).2.2.2)
  have hExpandNd : ∀ π ∈ badKM, (expand π).Nodup := by
    intro π hπ
    rcases hSpecπ π hπ with ⟨hv, hbk, hcm⟩
    have hpr := traceAuxToks_props hw F' π _ (fun _ => none) hv
    dsimp only [expand]
    apply nodup_flatMap_of_disjoint (enumVec_nodup (allNonZeroFin_nodup Q hQ) k)
    · intro qs hqs
      have hqs' := (mem_enumVec qList k qs).mp hqs
      refine (enumVec_nodup (allNonZeroFin_nodup P hP) m).map_on ?_
      intro ps1 hps1 ps2 hps2 heq
      have hps1' := (mem_enumVec pList m ps1).mp hps1
      have hps2' := (mem_enumVec pList m ps2).mp hps2
      have hpi : patchProjVec π (blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)) qs
          (traceAuxToks w hw π (fun _ => none) (extractCDTFailTrace F' π s fun _ => none)).2 ps1 =
          patchProjVec π (blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)) qs
          (traceAuxToks w hw π (fun _ => none) (extractCDTFailTrace F' π s fun _ => none)).2 ps2 :=
        (Prod.mk.inj heq).1
      have hr1 := patchProjVec_recover_ps π (blocksOfTrace (extractCDTFailTrace F' π s fun _ => none))
        qs _ ps1 hpr.2.2.1 (hps1'.1.trans hcm.symm)
      have hr2 := patchProjVec_recover_ps π (blocksOfTrace (extractCDTFailTrace F' π s fun _ => none))
        qs _ ps2 hpr.2.2.1 (hps2'.1.trans hcm.symm)
      rw [hr1, hr2, hpi]
    · intro qs1 hqs1 qs2 hqs2 hne pair h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨ps1, _, rfl⟩; rcases h2 with ⟨ps2, _, heq⟩
      have hpi := (Prod.mk.inj heq).1
      have hqs1' := (mem_enumVec qList k qs1).mp hqs1
      have hqs2' := (mem_enumVec qList k qs2).mp hqs2
      have hr1 := patchProjVec_recover_qs π _ qs1 hpr.1 (hqs1'.1.trans hbk.symm)
        (traceAuxToks w hw π (fun _ => none) (extractCDTFailTrace F' π s fun _ => none)).2 ps1
      have hr2 := patchProjVec_recover_qs π _ qs2 hpr.1 (hqs2'.1.trans hbk.symm)
        (traceAuxToks w hw π (fun _ => none) (extractCDTFailTrace F' π s fun _ => none)).2 ps2
      exact hne (by rw [hr1, hr2, hpi])
  have hLhsNd : lhs.Nodup := by
    dsimp only [lhs]
    apply nodup_flatMap_of_disjoint hBadNd hExpandNd
    intro π1 hπ1 π2 hπ2 hne pair h1 h2
    dsimp only [expand] at h1 h2
    rw [List.mem_flatMap] at h1 h2
    rcases h1 with ⟨qs1, hqs1, hm1⟩; rcases h2 with ⟨qs2, hqs2, hm2⟩
    rw [List.mem_map] at hm1 hm2
    rcases hm1 with ⟨ps1, hps1, rfl⟩; rcases hm2 with ⟨ps2, hps2, heq⟩
    have hpiEq := (Prod.mk.inj heq).1
    have htokEq := (Prod.mk.inj heq).2
    have hd1 := hDecode π1 hπ1 qs1 hqs1 ps1 hps1
    have hd2 := hDecode π2 hπ2 qs2 hqs2 ps2 hps2
    dsimp only at hd1 hd2
    rw [hpiEq, htokEq, hd1] at hd2
    exact hne (Option.some.inj hd2)
  have hRhsNd : rhs.Nodup :=
    nodup_product (allProjOutcomes_nodup D B Q P) ((enumAuxBlocks_nodup w (2 * k + 2 * m)).1 k m rfl)
  have hSub : ∀ x ∈ lhs, x ∈ rhs := by
    intro x hx
    dsimp only [lhs, expand] at hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨π, hπ, hx'⟩
    rw [List.mem_flatMap] at hx'
    rcases hx' with ⟨qs, _, hm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨ps, _, rfl⟩
    rcases hSpecπ π hπ with ⟨_, hbk, hcm⟩
    rw [mem_product]
    refine ⟨mem_allProjOutcomes D B Q P _, ?_⟩
    rw [← hbk, ← hcm]
    exact traceAuxToks_enum hw π _ _
  have hLe := nodup_length_le_of_inj hLhsNd hRhsNd id hSub (fun _ _ _ _ h => h)
  have hRhsLen : rhs.length ≤ (allProjOutcomes D B Q P).length * ((8 * w) ^ k * (4 * w) ^ m) := by
    dsimp only [rhs]
    rw [product_length]
    exact Nat.mul_le_mul_left _ ((enumAuxBlocks_length_le w (2 * k + 2 * m)).1 k m rfl)
  have hChain : badKM.length * ((32 * w) ^ k * (16 * w) ^ m) ≤
      (allProjOutcomes D B Q P).length * ((8 * w) ^ k * (4 * w) ^ m) := by
    rw [← hLhsLen]; exact Nat.le_trans hLe hRhsLen
  have hSplit : (32 * w) ^ k * (16 * w) ^ m = (4 ^ k * 4 ^ m) * ((8 * w) ^ k * (4 * w) ^ m) := by
    have h32 : 32 * w = 4 * (8 * w) := by omega
    have h16 : 16 * w = 4 * (4 * w) := by omega
    have p1 : (4 * (8 * w)) ^ k = 4 ^ k * (8 * w) ^ k := Nat.mul_pow 4 (8 * w) k
    have p2 : (4 * (4 * w)) ^ m = 4 ^ m * (4 * w) ^ m := Nat.mul_pow 4 (4 * w) m
    rw [h32, h16, p1, p2]; ring
  rw [hSplit, ← Nat.mul_assoc] at hChain
  have hPos : 0 < (8 * w) ^ k * (4 * w) ^ m := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hFin := Nat.le_of_mul_le_mul_right hChain hPos
  simpa [Nat.mul_assoc] using hFin

private theorem sum_map_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    ∀ xs : List α, (xs.map fun x => c * f x).sum = c * (xs.map f).sum
  | [] => by simp
  | x :: xs => by
      simp [sum_map_mul_left c f xs, Nat.mul_add]

private theorem sum_map_le {α : Type} (f g : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h =>
      Nat.add_le_add (h x List.mem_cons_self)
        (sum_map_le f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem sum_range_pow4_rev :
    ∀ n : Nat, ((List.range (n + 1)).map fun j => 4 ^ (n - j)).sum = sumPow4 (n + 1)
  | 0 => by simp [sumPow4]
  | n + 1 => by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]
      simp only [Nat.sub_zero, List.map_map, Function.comp_def, Nat.succ_sub_succ_eq_sub]
      rw [sum_range_pow4_rev n, Nat.add_comm]
      rfl

private theorem sum_range_tail_pow4_rev (s : Nat) :
    ∀ D : Nat, s < D →
      ((List.range (D + 1)).map fun k => if s < k then 4 ^ (D - k) else 0).sum =
        sumPow4 (D - s)
  | 0, h => by omega
  | D + 1, h => by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, List.map_map, Function.comp_def]
      by_cases hs0 : s = 0
      · subst hs0
        have heq : (List.range (D + 1)).map (fun x => if 0 < x + 1 then 4 ^ (D + 1 - (x + 1)) else 0) =
            (List.range (D + 1)).map (fun x => 4 ^ (D - x)) := by
          apply List.map_congr_left
          intro x _; simp [Nat.succ_sub_succ_eq_sub]
        rw [heq, sum_range_pow4_rev D]
        rfl
      · have hsD : s - 1 < D := by omega
        have heq : (List.range (D + 1)).map (fun x => if s < x + 1 then 4 ^ (D + 1 - (x + 1)) else 0) =
            (List.range (D + 1)).map (fun x => if s - 1 < x then 4 ^ (D - x) else 0) := by
          apply List.map_congr_left
          intro x _
          have hiff : s < x + 1 ↔ s - 1 < x := by omega
          simp [hiff, Nat.succ_sub_succ_eq_sub]
        rw [heq, sum_range_tail_pow4_rev (s - 1) D hsD]
        have hsub : D - (s - 1) = D + 1 - s := by omega
        rw [hsub]

/-- Total bad projections `π : ProjOutcome D B (32*w+1) (16*w+1)` for a width-`w` `SplitDNF`
with `2 ≤ s`: `9 * 2 ^ s * badCount ≤ (allProjOutcomes D B (32*w+1) (16*w+1)).length`. -/
theorem badPos_length_le {D B w s : Nat} (hw : 1 ≤ w) (hs : 2 ≤ s)
    (F : SplitDNF D B) (hF : IsSplitWidthDNF w F) :
    let Q := 32 * w + 1
    let P := 16 * w + 1
    let bad := (allProjOutcomes D B Q P).filter fun π =>
      (buildCDT (cleanSplitDNF F) π s (fun _ => none)).isNone
    9 * 2 ^ s * bad.length ≤ (allProjOutcomes D B Q P).length := by
  intro Q P bad
  let F' := cleanSplitDNF F
  have hBadProps : ∀ π ∈ bad,
      let tr := extractCDTFailTrace F' π s (fun _ => none)
      s < (blocksOfTrace tr).length ∧
      (blocksOfTrace tr).length ≤ D ∧
      (traceAuxToks w hw π (fun _ => none) tr).2.length ≤ D * B := by
    intro π hπ
    have hf := (List.mem_filter.mp hπ).2
    have hnone : buildCDT F' π s (fun _ => none) = none := by
      cases h : buildCDT F' π s (fun _ => none) with
      | none => rfl
      | some val =>
          dsimp only [F'] at h
          rw [h] at hf
          simp at hf
    have hspec := extractCDTFailTrace_spec F' π s (fun _ => none) hnone
    have hpr := traceAuxToks_props hw F' π _ (fun _ => none) hspec.1
    have hlenB : (blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)).length ≤ D := by
      simpa using nodup_length_le_of_inj hpr.1 (List.nodup_finRange D) id
        (fun b _ => List.mem_finRange b) (fun _ _ _ _ h => h)
    have hlenC : (traceAuxToks w hw π (fun _ => none)
        (extractCDTFailTrace F' π s fun _ => none)).2.length ≤ D * B := by
      have hndProd := nodup_product (List.nodup_finRange D) (List.nodup_finRange B)
      have hle := nodup_length_le_of_inj hpr.2.2.1 hndProd id
        (fun p _ => (mem_product _ _ _ _).mpr ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩)
        (fun _ _ _ _ h => h)
      simpa [product_length] using hle
    exact ⟨by rw [blocksOfTrace_length]; exact hspec.2, hlenB, hlenC⟩
  by_cases hDs : D ≤ s
  · have hEmpty : bad = [] := by
      cases h : bad with
      | nil => rfl
      | cons π _ =>
          have hbp := hBadProps π (h ▸ List.mem_cons_self)
          omega
    simp [hEmpty]
  · have hSD : s < D := by omega
    let N := (allProjOutcomes D B Q P).length
    have hKBound : ∀ k : Nat, 3 * 4 ^ k *
        (bad.filter fun π => decide ((blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)).length = k)).length ≤
        if s < k then 4 * N else 0 := by
      intro k
      let badK := bad.filter fun π =>
        decide ((blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)).length = k)
      by_cases hsk : s < k
      · simp only [hsk, ↓reduceIte]
        have hpart := filter_sum_partition (D * B) badK
          (fun π => (traceAuxToks w hw π (fun _ => none)
            (extractCDTFailTrace F' π s fun _ => none)).2.length)
          (fun π hπ => (hBadProps π (List.mem_of_mem_filter hπ)).2.2)
        have hTerm : ∀ m ∈ List.range (D * B + 1),
            (4 ^ (D * B) * 4 ^ k) *
              (badK.filter fun π => decide ((traceAuxToks w hw π (fun _ => none)
                (extractCDTFailTrace F' π s fun _ => none)).2.length = m)).length ≤
            N * 4 ^ (D * B - m) := by
          intro m hm
          have hmLe : m ≤ D * B := by rw [List.mem_range] at hm; omega
          have hkm := badKM_length_le (D := D) (B := B) (s := s) (k := k) (m := m) hw F hF
          have hfiltEq : badK.filter (fun π => decide ((traceAuxToks w hw π (fun _ => none)
                (extractCDTFailTrace F' π s (fun _ => none))).2.length = m)) =
              (allProjOutcomes D B Q P).filter fun π =>
                (buildCDT F' π s (fun _ => none)).isNone &&
                decide ((blocksOfTrace (extractCDTFailTrace F' π s (fun _ => none))).length = k) &&
                decide ((traceAuxToks w hw π (fun _ => none)
                  (extractCDTFailTrace F' π s (fun _ => none))).2.length = m) := by
            dsimp only [badK, bad, F']
            rw [List.filter_filter, List.filter_filter]
            apply List.filter_congr
            intro π _
            cases (buildCDT (cleanSplitDNF F) π s fun _ => none).isNone <;>
              cases decide ((blocksOfTrace (extractCDTFailTrace (cleanSplitDNF F) π s fun _ => none)).length = k) <;>
              cases decide ((traceAuxToks w hw π (fun _ => none)
                (extractCDTFailTrace (cleanSplitDNF F) π s fun _ => none)).2.length = m) <;> rfl
          have hm1 : 4 ^ k * 4 ^ m * (badK.filter fun π => decide ((traceAuxToks w hw π (fun _ => none)
                (extractCDTFailTrace F' π s (fun _ => none))).2.length = m)).length ≤ N := by
            rw [hfiltEq]
            dsimp only [N]
            calc 4 ^ k * 4 ^ m * _ = _ * 4 ^ k * 4 ^ m := by ring
              _ ≤ _ := hkm
          have hpowEq : 4 ^ (D * B) = 4 ^ (D * B - m) * 4 ^ m := by
            rw [← Nat.pow_add, Nat.sub_add_cancel hmLe]
          have hmul := Nat.mul_le_mul_left (4 ^ (D * B - m)) hm1
          calc (4 ^ (D * B) * 4 ^ k) * _
              = 4 ^ (D * B - m) * (4 ^ k * 4 ^ m * _) := by rw [hpowEq]; ring
            _ ≤ 4 ^ (D * B - m) * N := hmul
            _ = N * 4 ^ (D * B - m) := Nat.mul_comm _ _
        have hSumM := sum_map_le _ _ (List.range (D * B + 1)) hTerm
        rw [sum_map_mul_left, sum_map_mul_left, ← hpart, sum_range_pow4_rev (D * B)] at hSumM
        have hMul3 : 4 ^ (D * B) * (3 * 4 ^ k * badK.length) ≤ (4 * N) * 4 ^ (D * B) := by
          calc 4 ^ (D * B) * (3 * 4 ^ k * badK.length)
              = 3 * ((4 ^ (D * B) * 4 ^ k) * badK.length) := by ring
            _ ≤ 3 * (N * sumPow4 (D * B + 1)) := Nat.mul_le_mul_left 3 hSumM
            _ = N * (3 * sumPow4 (D * B + 1)) := by ring
            _ ≤ N * (4 * 4 ^ (D * B)) := Nat.mul_le_mul_left N (sumPow4_mul_three_le (D * B))
            _ = (4 * N) * 4 ^ (D * B) := by ring
        exact Nat.le_of_mul_le_mul_left
          (by rw [Nat.mul_comm (4 * N)] at hMul3; exact hMul3) (Nat.pow_pos (by decide : 0 < 4))
      · simp only [hsk, ↓reduceIte]
        have hEmpty : badK = [] := by
          cases h : badK with
          | nil => rfl
          | cons π _ =>
              have hm := List.mem_filter.mp (h ▸ List.mem_cons_self)
              have hbp := hBadProps π hm.1
              have hkEq := decide_eq_true_eq.mp hm.2
              omega
        change 3 * 4 ^ k * badK.length ≤ _
        rw [hEmpty]; simp
    have hPartK := filter_sum_partition D bad
      (fun π => (blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)).length)
      (fun π hπ => (hBadProps π hπ).2.1)
    have hTermK : ∀ k ∈ List.range (D + 1),
        (3 * 4 ^ D) * (bad.filter fun π =>
          decide ((blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)).length = k)).length ≤
        (4 * N) * (if s < k then 4 ^ (D - k) else 0) := by
      intro k hk
      have hkLe : k ≤ D := by rw [List.mem_range] at hk; omega
      have hkb := hKBound k
      by_cases hsk : s < k
      · simp only [hsk, ↓reduceIte] at hkb ⊢
        have hpowEq : 4 ^ D = 4 ^ (D - k) * 4 ^ k := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hkLe]
        calc (3 * 4 ^ D) * _
            = 4 ^ (D - k) * (3 * 4 ^ k * _) := by rw [hpowEq]; ring
          _ ≤ 4 ^ (D - k) * (4 * N) := Nat.mul_le_mul_left _ hkb
          _ = (4 * N) * 4 ^ (D - k) := Nat.mul_comm _ _
      · simp only [hsk, ↓reduceIte] at hkb ⊢
        have hz : (bad.filter fun π =>
            decide ((blocksOfTrace (extractCDTFailTrace F' π s fun _ => none)).length = k)).length = 0 := by
          have := Nat.le_zero.mp hkb
          have hp : 0 < 3 * 4 ^ k := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          cases hlen : (bad.filter _).length <;> simp_all
        simp [hz]
    have hSumK := sum_map_le _ _ (List.range (D + 1)) hTermK
    rw [sum_map_mul_left, sum_map_mul_left, ← hPartK, sum_range_tail_pow4_rev s D hSD] at hSumK
    have hDsSub : D - s = (D - (s + 1)) + 1 := by omega
    rw [hDsSub] at hSumK
    have hMul9 : 9 * 4 ^ D * bad.length ≤ 16 * N * 4 ^ (D - (s + 1)) := by
      calc 9 * 4 ^ D * bad.length
          = 3 * (3 * 4 ^ D * bad.length) := by ring
        _ ≤ 3 * ((4 * N) * sumPow4 (D - (s + 1) + 1)) := Nat.mul_le_mul_left 3 hSumK
        _ = (4 * N) * (3 * sumPow4 (D - (s + 1) + 1)) := by ring
        _ ≤ (4 * N) * (4 * 4 ^ (D - (s + 1))) :=
            Nat.mul_le_mul_left (4 * N) (sumPow4_mul_three_le (D - (s + 1)))
        _ = 16 * N * 4 ^ (D - (s + 1)) := by ring
    have hDsplit : 4 ^ D = 4 * 4 ^ s * 4 ^ (D - (s + 1)) := by
      have h2 : D = (s + 1) + (D - (s + 1)) := by omega
      conv_lhs => rw [h2, Nat.pow_add, Nat.pow_succ]
      ring
    rw [hDsplit] at hMul9
    have hPosTail : 0 < 4 * 4 ^ (D - (s + 1)) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hCancel : 9 * 4 ^ s * bad.length * (4 * 4 ^ (D - (s + 1))) ≤
        (4 * N) * (4 * 4 ^ (D - (s + 1))) := by
      calc 9 * 4 ^ s * bad.length * (4 * 4 ^ (D - (s + 1)))
          = 9 * (4 * 4 ^ s * 4 ^ (D - (s + 1))) * bad.length := by ring
        _ ≤ 16 * N * 4 ^ (D - (s + 1)) := hMul9
        _ = (4 * N) * (4 * 4 ^ (D - (s + 1))) := by ring
    have h4s : 9 * 4 ^ s * bad.length ≤ 4 * N := Nat.le_of_mul_le_mul_right hCancel hPosTail
    have h2vs4 : 4 * 2 ^ s ≤ 4 ^ s := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
      have hle : 2 ^ s' ≤ 4 ^ s' := Nat.pow_le_pow_left (by omega) s'
      have hp2 : 2 ^ (s' + 2) = 4 * 2 ^ s' := by rw [Nat.pow_add]; ring
      have hp4 : 4 ^ (s' + 2) = 16 * 4 ^ s' := by rw [Nat.pow_add]; ring
      omega
    have hFin : (9 * 2 ^ s * bad.length) * 4 ≤ N * 4 := by
      calc (9 * 2 ^ s * bad.length) * 4
          = 9 * (4 * 2 ^ s) * bad.length := by ring
        _ ≤ 9 * 4 ^ s * bad.length := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 h2vs4)
        _ ≤ 4 * N := h4s
        _ = N * 4 := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hFin (by omega)

end PNP.RelativizedHastadSwitchingCore

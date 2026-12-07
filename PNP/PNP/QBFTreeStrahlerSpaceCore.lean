/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import PNP.QBFBlackboardSpaceCore
import PNP.EstebanToranStrahlerTreeSpace

/-!
# Tree-Like `Tree-Q-Res` Horton–Strahler Space and Linear-Time Compilation

Formalizes tree-like quantified resolution (`Tree-Q-Res`) proof space complexity via generalized
Horton–Strahler register rank over ternary-constructor derivation trees (`QDerivTree`: axiom
leaves, unary universal reduction, binary existential resolution), using only
standard Lean 4 axioms (zero `sorry`, zero custom axioms):

1. **Unary–Binary Strahler Rank & Logarithmic Leaf Bound:**
   - `QDerivTree`, `qStrahlerRank`, `two_pow_qStrahlerRank_sub_one_le_leaves`, and
     `qStrahlerRank_le_log_leaves` (`qStrahlerRank t ≤ Nat.log2 t.leaves + 1`).
2. **Exact Horton–Strahler Equivalence for Consumptive Blackboard Machines:**
   - `TreeQBBStep`, `TreeQBBDeriv`, `scheduleQTree`, `qStrahler_lower_bound_treeQBB`, and
     `treeLike_qbf_space_eq_strahler`.
3. **`Tree-Q-Res` Specialization & `Q-Res` Blackboard Compilation:**
   - `TreeQResProof`, `TreeQResBBProof`, `treeQRes_space_eq_strahler`, and
     `TreeQResProof.toQResSpace` (`clauseSpace ≤ strahlerSpace + 1 ≤ Nat.log2 leaves + 2`,
     `length ≤ 3 * nodeSize`, plus `treeQRes_sound`).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.QBFTreeStrahlerSpaceCore

open PNP.EstebanToranStrahlerTreeSpace
open PNP.QBFProofComplexityCore
open PNP.QBFBlackboardSpaceCore

private theorem foldl_max_le_qbb {α : Type} (f : α → Nat) (xs : List α) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      apply ih _ (Nat.max_le.mpr ⟨hinit, hall x List.mem_cons_self⟩)
      intro y hy; exact hall y (List.mem_cons_of_mem x hy)

private theorem mem_le_foldl_max_qbb {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  have mono : ∀ (ys : List α) (a : Nat), a ≤ ys.foldl (fun acc y => max acc (f y)) a := by
    intro ys
    induction ys with
    | nil => intro a; exact Nat.le_refl a
    | cons y ys ih => intro a; exact Nat.le_trans (Nat.le_max_left a (f y)) (ih _)
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hy
      · exact Nat.le_trans (Nat.le_max_right init (f x)) (mono ys _)
      · exact ih hy _

/-! ## Section 3: Tree-Like `Tree-Q-Res` Horton–Strahler Space & Log-Size Bound -/

/-- Polymorphic derivation tree with axiom leaves, unary steps (such as universal reduction
`∀-Red`), and binary resolution nodes. -/
inductive QDerivTree (α : Type) where
  | leaf (val : α)
  | unary (val : α) (child : QDerivTree α)
  | binary (val : α) (left right : QDerivTree α)
  deriving DecidableEq, Repr

/-- Root conclusion label stored at a `QDerivTree`. -/
def QDerivTree.root {α : Type} : QDerivTree α → α
  | .leaf v => v
  | .unary v _ => v
  | .binary v _ _ => v

/-- Relabel every node of a `QDerivTree` via `f`. -/
def QDerivTree.map {α β : Type} (f : α → β) : QDerivTree α → QDerivTree β
  | .leaf v => .leaf (f v)
  | .unary v c => .unary (f v) (c.map f)
  | .binary v l r => .binary (f v) (l.map f) (r.map f)

/-- Mapping commutes with taking the root label. -/
@[simp] theorem QDerivTree.map_root {α β : Type} (f : α → β) (t : QDerivTree α) :
    (t.map f).root = f t.root := by
  cases t <;> rfl

/-- Number of axiom leaves in a `QDerivTree`. -/
def QDerivTree.leaves {α : Type} : QDerivTree α → Nat
  | .leaf _ => 1
  | .unary _ c => c.leaves
  | .binary _ l r => l.leaves + r.leaves

/-- Total node count (leaves plus unary and binary nodes) of a `QDerivTree`. -/
def QDerivTree.nodeCount {α : Type} : QDerivTree α → Nat
  | .leaf _ => 1
  | .unary _ c => 1 + c.nodeCount
  | .binary _ l r => 1 + l.nodeCount + r.nodeCount

/-- Every `QDerivTree` has at least one leaf. -/
theorem QDerivTree.leaves_pos {α : Type} : ∀ t : QDerivTree α, 1 ≤ t.leaves
  | .leaf _ => Nat.le_refl 1
  | .unary _ c => leaves_pos c
  | .binary _ l _ => Nat.le_trans (leaves_pos l) (Nat.le_add_right _ _)

/-- Leaf count never exceeds total node count of a `QDerivTree`. -/
theorem QDerivTree.leaves_le_nodeCount {α : Type} : ∀ t : QDerivTree α, t.leaves ≤ t.nodeCount
  | .leaf _ => Nat.le_refl 1
  | .unary _ c => Nat.le_trans (leaves_le_nodeCount c) (Nat.le_add_left _ _)
  | .binary _ l r => by
      have h1 := leaves_le_nodeCount l
      have h2 := leaves_le_nodeCount r
      dsimp only [QDerivTree.leaves, QDerivTree.nodeCount]
      omega

/-- Local validity of a `QDerivTree` under predicates `(isLeaf, isUnary, isBinary)`. -/
def QDerivTree.isValid {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) : QDerivTree α → Bool
  | .leaf v => isLeaf v
  | .unary v c => c.isValid isLeaf isUnary isBinary && isUnary c.root v
  | .binary v l r =>
      l.isValid isLeaf isUnary isBinary && r.isValid isLeaf isUnary isBinary &&
      isBinary l.root r.root v

/-- Generalized Horton–Strahler register rank of a unary–binary `QDerivTree`: unary
inferences consume one active slot and emit one conclusion in-place, preserving rank. -/
def qStrahlerRank {α : Type} : QDerivTree α → Nat
  | .leaf _ => 1
  | .unary _ c => qStrahlerRank c
  | .binary _ l r =>
      if qStrahlerRank l = qStrahlerRank r then qStrahlerRank l + 1
      else max (qStrahlerRank l) (qStrahlerRank r)

/-- Strahler rank is invariant under relabeling nodes via `QDerivTree.map`. -/
@[simp] theorem qStrahlerRank_map {α β : Type} (f : α → β) :
    ∀ t : QDerivTree α, qStrahlerRank (t.map f) = qStrahlerRank t
  | .leaf _ => rfl
  | .unary _ c => qStrahlerRank_map f c
  | .binary _ l r => by
      simp only [QDerivTree.map, qStrahlerRank, qStrahlerRank_map f l, qStrahlerRank_map f r]

/-- Every `QDerivTree` has Strahler rank at least `1`. -/
theorem qStrahlerRank_pos {α : Type} : ∀ t : QDerivTree α, 1 ≤ qStrahlerRank t
  | .leaf _ => Nat.le_refl 1
  | .unary _ c => qStrahlerRank_pos c
  | .binary _ l _ => by
      have hl := qStrahlerRank_pos l
      dsimp only [qStrahlerRank]
      split
      · omega
      · exact Nat.le_trans hl (Nat.le_max_left _ _)

/-- Exponential leaf lower bound: `2 ^ (qStrahlerRank t - 1) ≤ t.leaves`. -/
theorem two_pow_qStrahlerRank_sub_one_le_leaves {α : Type} :
    ∀ t : QDerivTree α, 2 ^ (qStrahlerRank t - 1) ≤ t.leaves
  | .leaf _ => by simp [qStrahlerRank, QDerivTree.leaves]
  | .unary _ c => two_pow_qStrahlerRank_sub_one_le_leaves c
  | .binary _ l r => by
      have hl := two_pow_qStrahlerRank_sub_one_le_leaves l
      have hr := two_pow_qStrahlerRank_sub_one_le_leaves r
      have hlp := qStrahlerRank_pos l
      have hrp := qStrahlerRank_pos r
      dsimp only [qStrahlerRank, QDerivTree.leaves]
      split
      case isTrue heq =>
        have hsub : qStrahlerRank l + 1 - 1 = (qStrahlerRank l - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_two]
        rw [← heq] at hr
        omega
      case isFalse hne =>
        by_cases hle : qStrahlerRank l ≤ qStrahlerRank r
        · have hmax : max (qStrahlerRank l) (qStrahlerRank r) = qStrahlerRank r :=
            Nat.max_eq_right hle
          rw [hmax]; omega
        · have hmax : max (qStrahlerRank l) (qStrahlerRank r) = qStrahlerRank l :=
            Nat.max_eq_left (by omega)
          rw [hmax]; omega

/-- Logarithmic Horton–Strahler bound: `qStrahlerRank t ≤ Nat.log2 t.leaves + 1`. -/
private theorem nat_lt_two_pow_succ_log2 (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.log2_def]
    split
    · next h =>
      have hdiv : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have ih2 := ih (n / 2) hdiv
      rw [Nat.pow_succ]; omega
    · next h =>
      simp only [Nat.not_le] at h
      omega

/-- Horton–Strahler rank upper bound: `qStrahlerRank t ≤ Nat.log2 t.leaves + 1`. -/
theorem qStrahlerRank_le_log_leaves {α : Type} (t : QDerivTree α) :
    qStrahlerRank t ≤ Nat.log2 t.leaves + 1 := by
  have hpow := two_pow_qStrahlerRank_sub_one_le_leaves t
  have hpos := t.leaves_pos
  have hrank := qStrahlerRank_pos t
  by_contra hgt
  have hlt : Nat.log2 t.leaves + 1 ≤ qStrahlerRank t - 1 := by omega
  have hpow2 : 2 ^ (Nat.log2 t.leaves + 1) ≤ t.leaves :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hlt) hpow
  have hltPow : t.leaves < 2 ^ (Nat.log2 t.leaves + 1) := nat_lt_two_pow_succ_log2 t.leaves
  omega

/-- Single consumptive step in a tree-like QBF blackboard machine: download a leaf,
consumptively apply a unary inference at `idx`, consumptively apply a binary inference on
distinct `iL ≠ iR`, or drop slot `idx`. -/
inductive TreeQBBStep (α : Type) where
  | download (val : α)
  | unary (idx : Nat) (concl : α)
  | binary (iL iR : Nat) (concl : α)
  | drop (idx : Nat)
  deriving DecidableEq, Repr

/-- Apply a `TreeQBBStep` to active consumptive blackboard configuration `cfg`. -/
def TreeQBBStep.next {α : Type} (cfg : List α) : TreeQBBStep α → List α
  | .download v => cfg ++ [v]
  | .unary idx v => listRemoveIdx idx cfg ++ [v]
  | .binary iL iR v => listDropTwo iL iR cfg ++ [v]
  | .drop idx => listRemoveIdx idx cfg

/-- Decidable local validity of a `TreeQBBStep` under `(isLeaf, isUnary, isBinary)`. -/
def TreeQBBStep.isValid {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (cfg : List α) : TreeQBBStep α → Bool
  | .download v => isLeaf v
  | .unary idx v => if h : idx < cfg.length then isUnary (cfg[idx]'h) v else false
  | .binary iL iR v =>
      if h : iL < cfg.length ∧ iR < cfg.length ∧ iL ≠ iR then
        isBinary (cfg[iL]'h.1) (cfg[iR]'h.2.1) v
      else false
  | .drop idx => decide (idx < cfg.length)

/-- Final configuration after executing a `TreeQBBStep` sequence from `cfg`. -/
def treeQBBRun {α : Type} (cfg : List α) : List (TreeQBBStep α) → List α
  | [] => cfg
  | s :: ss => treeQBBRun (s.next cfg) ss

/-- Trace of all configurations `[𝕄₀, ..., 𝕄_T]` along a `TreeQBBStep` sequence. -/
def treeQBBTrace {α : Type} (cfg : List α) : List (TreeQBBStep α) → List (List α)
  | [] => [cfg]
  | s :: ss => cfg :: treeQBBTrace (s.next cfg) ss

/-- Sequential validity checker for a `TreeQBBStep` sequence. -/
def treeQBBValid {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (cfg : List α) : List (TreeQBBStep α) → Bool
  | [] => true
  | s :: ss => s.isValid isLeaf isUnary isBinary cfg &&
      treeQBBValid isLeaf isUnary isBinary (s.next cfg) ss

/-- Complete consumptive tree-like blackboard derivation reaching `goal` from `[]`. -/
structure TreeQBBDeriv {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (goal : α) where
  steps : List (TreeQBBStep α)
  valid : treeQBBValid isLeaf isUnary isBinary [] steps = true
  derives_goal : goal ∈ treeQBBRun [] steps

/-- Maximum formula/clause slot count along a `TreeQBBDeriv`. -/
def TreeQBBDeriv.formulaSpace {α : Type} {isLeaf : α → Bool} {isUnary : α → α → Bool}
    {isBinary : α → α → α → Bool} {goal : α}
    (π : TreeQBBDeriv isLeaf isUnary isBinary goal) : Nat :=
  (treeQBBTrace [] π.steps).foldl (fun acc m => max acc m.length) 0

/-- Step count (time) of a `TreeQBBDeriv`. -/
def TreeQBBDeriv.stepTime {α : Type} {isLeaf : α → Bool} {isUnary : α → α → Bool}
    {isBinary : α → α → α → Bool} {goal : α}
    (π : TreeQBBDeriv isLeaf isUnary isBinary goal) : Nat :=
  π.steps.length

private theorem treeQBBRun_append {α : Type} (cfg : List α) (s₁ s₂ : List (TreeQBBStep α)) :
    treeQBBRun cfg (s₁ ++ s₂) = treeQBBRun (treeQBBRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, treeQBBRun, ih]

private theorem treeQBBValid_append {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (cfg : List α) (s₁ s₂ : List (TreeQBBStep α)) :
    treeQBBValid isLeaf isUnary isBinary cfg (s₁ ++ s₂) =
      (treeQBBValid isLeaf isUnary isBinary cfg s₁ &&
       treeQBBValid isLeaf isUnary isBinary (treeQBBRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, treeQBBValid, treeQBBRun, ih, Bool.and_assoc]

private theorem mem_treeQBBTrace_append {α : Type} (cfg : List α)
    (s₁ s₂ : List (TreeQBBStep α)) {m : List α}
    (hm : m ∈ treeQBBTrace cfg (s₁ ++ s₂)) :
    m ∈ treeQBBTrace cfg s₁ ∨ m ∈ treeQBBTrace (treeQBBRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, treeQBBTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Compile any `QDerivTree α` into a Strahler-optimal `TreeQBBStep` schedule at slot offset
`off`, placing the heavier subtree first at every binary branch. -/
def scheduleQTree {α : Type} (off : Nat) : QDerivTree α → List (TreeQBBStep α)
  | .leaf v => [.download v]
  | .unary v c => scheduleQTree off c ++ [.unary off v]
  | .binary v l r =>
      if qStrahlerRank l < qStrahlerRank r then
        scheduleQTree off r ++ scheduleQTree (off + 1) l ++ [.binary (off + 1) off v]
      else
        scheduleQTree off l ++ scheduleQTree (off + 1) r ++ [.binary off (off + 1) v]

private theorem scheduleQTree_length {α : Type} :
    ∀ (off : Nat) (t : QDerivTree α), (scheduleQTree off t).length = t.nodeCount
  | _, .leaf _ => rfl
  | off, .unary _ c => by
      simp only [scheduleQTree, QDerivTree.nodeCount, List.length_append, List.length_singleton,
        scheduleQTree_length off c]; omega
  | off, .binary _ l r => by
      dsimp only [scheduleQTree, QDerivTree.nodeCount]
      split <;> simp only [List.length_append, List.length_singleton, scheduleQTree_length] <;> omega

private theorem scheduleQTree_spec {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) :
    ∀ (t : QDerivTree α) (p : List α), t.isValid isLeaf isUnary isBinary = true →
      treeQBBValid isLeaf isUnary isBinary p (scheduleQTree p.length t) = true ∧
      treeQBBRun p (scheduleQTree p.length t) = p ++ [t.root] ∧
      ∀ m ∈ treeQBBTrace p (scheduleQTree p.length t), m.length ≤ p.length + qStrahlerRank t
  | .leaf v, p, ht => by
      dsimp only [QDerivTree.isValid] at ht
      refine ⟨by simp [scheduleQTree, treeQBBValid, TreeQBBStep.isValid, ht],
        by simp [scheduleQTree, treeQBBRun, TreeQBBStep.next, QDerivTree.root], fun m hm => ?_⟩
      simp only [scheduleQTree, treeQBBTrace, TreeQBBStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp [qStrahlerRank]
  | .unary v c, p, ht => by
      simp only [QDerivTree.isValid, Bool.and_eq_true] at ht
      have ihc := scheduleQTree_spec isLeaf isUnary isBinary c p ht.1
      let sc := scheduleQTree p.length c; let step := TreeQBBStep.unary p.length v; let xs := p ++ [c.root]
      have hxs : treeQBBRun p sc = xs := ihc.2.1
      have hstepVal : step.isValid isLeaf isUnary isBinary xs = true := by
        have hlt : p.length < xs.length := by simp [xs]
        dsimp only [step, TreeQBBStep.isValid]; simp only [hlt, ↓reduceDIte]
        simpa [xs, List.getElem_append_right] using ht.2
      have hvalAll : treeQBBValid isLeaf isUnary isBinary p (sc ++ [step]) = true := by
        rw [treeQBBValid_append, ihc.1, hxs, Bool.true_and]; exact Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩
      have hrunAll : treeQBBRun p (sc ++ [step]) = p ++ [v] := by
        rw [treeQBBRun_append, hxs]
        simp [treeQBBRun, TreeQBBStep.next, step, xs, listRemoveIdx_append_cons p c.root []]
      refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
      dsimp only [qStrahlerRank]; have hcp := qStrahlerRank_pos c
      rcases mem_treeQBBTrace_append p sc [step] hm with h1 | h2
      · exact ihc.2.2 m h1
      · rw [hxs] at h2
        simp only [treeQBBTrace, TreeQBBStep.next, step, xs, listRemoveIdx_append_cons p c.root [],
          List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> simp <;> omega
  | .binary v l r, p, ht => by
      simp only [QDerivTree.isValid, Bool.and_eq_true] at ht; rcases ht with ⟨⟨hlv, hrv⟩, hnd⟩
      dsimp only [scheduleQTree]; split
      case isTrue hlt =>
        have ihr := scheduleQTree_spec isLeaf isUnary isBinary r p hrv
        have hlen1 : (p ++ [r.root]).length = p.length + 1 := by simp
        have ihl := scheduleQTree_spec isLeaf isUnary isBinary l (p ++ [r.root]) hlv; rw [hlen1] at ihl
        let sR := scheduleQTree p.length r; let sL := scheduleQTree (p.length + 1) l
        let step := TreeQBBStep.binary (p.length + 1) p.length v; let xs := p ++ [r.root, l.root]
        have hrun12 : treeQBBRun p (sR ++ sL) = xs := by
          rw [treeQBBRun_append, ihr.2.1, ihl.2.1, List.append_assoc]; rfl
        have hstepVal : step.isValid isLeaf isUnary isBinary xs = true := by
          have hcond : p.length + 1 < xs.length ∧ p.length < xs.length ∧ p.length + 1 ≠ p.length :=
            ⟨by simp [xs], by simp [xs], by omega⟩
          have hgL : xs[p.length + 1]'hcond.1 = l.root := by
            have h' : xs = (p ++ [r.root]) ++ [l.root] := by simp [xs]
            simp [h', List.getElem_append_right]
          have hgR : xs[p.length]'hcond.2.1 = r.root := by simp [xs, List.getElem_append_right]
          dsimp only [step, TreeQBBStep.isValid]; split
          case isFalse h => exact absurd hcond h
          case isTrue h =>
            have hgL' : xs[p.length + 1]'h.1 = l.root := hgL
            have hgR' : xs[p.length]'h.2.1 = r.root := hgR
            rw [hgL', hgR']; exact hnd
        have hvalAll : treeQBBValid isLeaf isUnary isBinary p (sR ++ sL ++ [step]) = true := by
          have heq12 : treeQBBRun (p ++ [r.root]) sL = xs := by rw [ihl.2.1]; simp [xs]
          rw [treeQBBValid_append, treeQBBValid_append, treeQBBRun_append, ihr.1, ihr.2.1, ihl.1, heq12]
          exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩, Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩⟩
        have hrunAll : treeQBBRun p (sR ++ sL ++ [step]) = p ++ [v] := by
          rw [treeQBBRun_append, hrun12]; simp [treeQBBRun, TreeQBBStep.next, step, xs, listDropTwo_prefix_two_swap]
        refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
        have hstr : qStrahlerRank (.binary v l r) = qStrahlerRank r := by
          simp only [qStrahlerRank, Nat.ne_of_lt hlt, ↓reduceIte, Nat.max_eq_right (Nat.le_of_lt hlt)]
        rw [hstr]; have hlPos := qStrahlerRank_pos l; have hrPos := qStrahlerRank_pos r
        rcases mem_treeQBBTrace_append p (sR ++ sL) [step] hm with h12 | h3
        · rcases mem_treeQBBTrace_append p sR sL h12 with h1 | h2
          · exact ihr.2.2 m h1
          · rw [ihr.2.1] at h2; have hm2 := ihl.2.2 m h2; omega
        · rw [hrun12] at h3
          simp only [treeQBBTrace, TreeQBBStep.next, step, xs, listDropTwo_prefix_two_swap,
            List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl | rfl <;> simp <;> omega
      case isFalse hlt =>
        have ihl := scheduleQTree_spec isLeaf isUnary isBinary l p hlv
        have hlen1 : (p ++ [l.root]).length = p.length + 1 := by simp
        have ihr := scheduleQTree_spec isLeaf isUnary isBinary r (p ++ [l.root]) hrv; rw [hlen1] at ihr
        let sL := scheduleQTree p.length l; let sR := scheduleQTree (p.length + 1) r
        let step := TreeQBBStep.binary p.length (p.length + 1) v; let xs := p ++ [l.root, r.root]
        have hrun12 : treeQBBRun p (sL ++ sR) = xs := by
          rw [treeQBBRun_append, ihl.2.1, ihr.2.1, List.append_assoc]; rfl
        have hstepVal : step.isValid isLeaf isUnary isBinary xs = true := by
          have hcond : p.length < xs.length ∧ p.length + 1 < xs.length ∧ p.length ≠ p.length + 1 :=
            ⟨by simp [xs], by simp [xs], by omega⟩
          have hgL : xs[p.length]'hcond.1 = l.root := by simp [xs, List.getElem_append_right]
          have hgR : xs[p.length + 1]'hcond.2.1 = r.root := by
            have h' : xs = (p ++ [l.root]) ++ [r.root] := by simp [xs]
            simp [h', List.getElem_append_right]
          dsimp only [step, TreeQBBStep.isValid]; split
          case isFalse h => exact absurd hcond h
          case isTrue h =>
            have hgL' : xs[p.length]'h.1 = l.root := hgL
            have hgR' : xs[p.length + 1]'h.2.1 = r.root := hgR
            rw [hgL', hgR']; exact hnd
        have hvalAll : treeQBBValid isLeaf isUnary isBinary p (sL ++ sR ++ [step]) = true := by
          have heq12 : treeQBBRun (p ++ [l.root]) sR = xs := by rw [ihr.2.1]; simp [xs]
          rw [treeQBBValid_append, treeQBBValid_append, treeQBBRun_append, ihl.1, ihl.2.1, ihr.1, heq12]
          exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩, Bool.and_eq_true_iff.mpr ⟨hstepVal, rfl⟩⟩
        have hrunAll : treeQBBRun p (sL ++ sR ++ [step]) = p ++ [v] := by
          rw [treeQBBRun_append, hrun12]; simp [treeQBBRun, TreeQBBStep.next, step, xs, listDropTwo_prefix_two]
        refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
        have hlPos := qStrahlerRank_pos l; have hrPos := qStrahlerRank_pos r
        rcases mem_treeQBBTrace_append p (sL ++ sR) [step] hm with h12 | h3
        · rcases mem_treeQBBTrace_append p sL sR h12 with h1 | h2
          · have hm1 := ihl.2.2 m h1; dsimp only [qStrahlerRank]; split
            · omega
            · exact Nat.le_trans hm1 (by simp only [Nat.add_le_add_iff_left]; exact Nat.le_max_left _ _)
          · rw [ihl.2.1] at h2; have hm2 := ihr.2.2 m h2; dsimp only [qStrahlerRank]; split
            · omega
            · have : qStrahlerRank r < qStrahlerRank l := by omega
              rw [Nat.max_eq_left (Nat.le_of_lt this)]; omega
        · rw [hrun12] at h3
          simp only [treeQBBTrace, TreeQBBStep.next, step, xs, listDropTwo_prefix_two,
            List.mem_cons, List.not_mem_nil, or_false] at h3
          have hrk : 2 ≤ qStrahlerRank (.binary v l r) := by dsimp only [qStrahlerRank]; split <;> omega
          rcases h3 with rfl | rfl <;> simp <;> omega

private theorem mem_treeQBBTrace_append_left_q {β : Type} (p : List β) (s₁ s₂ : List (TreeQBBStep β))
    {m : List β} (hm : m ∈ treeQBBTrace p s₁) : m ∈ treeQBBTrace p (s₁ ++ s₂) := by
  induction s₁ generalizing p with
  | nil =>
      simp only [treeQBBTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; cases s₂ <;> simp [treeQBBTrace]
  | cons s ss ih =>
      simp only [List.cons_append, treeQBBTrace, List.mem_cons] at hm ⊢
      rcases hm with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (ih (s.next p) hrest)

private theorem mem_treeQBBTrace_append_right_q {β : Type} (p : List β) (s₁ s₂ : List (TreeQBBStep β))
    {m : List β} (hm : m ∈ treeQBBTrace (treeQBBRun p s₁) s₂) :
    m ∈ treeQBBTrace p (s₁ ++ s₂) := by
  induction s₁ generalizing p with
  | nil => exact hm
  | cons s ss ih =>
      simp only [List.cons_append, treeQBBTrace, List.mem_cons]
      exact Or.inr (ih (s.next p) hm)

private theorem scheduleQTree_peak {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) :
    ∀ (t : QDerivTree α) (p : List α), t.isValid isLeaf isUnary isBinary = true →
      ∃ m ∈ treeQBBTrace p (scheduleQTree p.length t), m.length = p.length + qStrahlerRank t
  | .leaf v, p, _ =>
      ⟨p ++ [v], by simp [scheduleQTree, treeQBBTrace, TreeQBBStep.next], by simp [qStrahlerRank]⟩
  | .unary v c, p, ht => by
      simp only [QDerivTree.isValid, Bool.and_eq_true] at ht
      obtain ⟨m, hm, hlen⟩ := scheduleQTree_peak isLeaf isUnary isBinary c p ht.1
      exact ⟨m, mem_treeQBBTrace_append_left_q p _ [.unary p.length v] hm, hlen⟩
  | .binary v l r, p, ht => by
      simp only [QDerivTree.isValid, Bool.and_eq_true] at ht
      rcases ht with ⟨⟨hlv, hrv⟩, _⟩
      dsimp only [scheduleQTree]
      split
      case isTrue hlt =>
        obtain ⟨m, hm, hlen⟩ := scheduleQTree_peak isLeaf isUnary isBinary r p hrv
        have hmAll : m ∈ treeQBBTrace p (scheduleQTree p.length r ++
            scheduleQTree (p.length + 1) l ++ [.binary (p.length + 1) p.length v]) := by
          rw [List.append_assoc]
          exact mem_treeQBBTrace_append_left_q p _ _ hm
        have hstr : qStrahlerRank (.binary v l r) = qStrahlerRank r := by
          simp only [qStrahlerRank, Nat.ne_of_lt hlt, ↓reduceIte, Nat.max_eq_right (Nat.le_of_lt hlt)]
        exact ⟨m, hmAll, hlen.trans (by rw [hstr])⟩
      case isFalse hlt =>
        have hspecL := scheduleQTree_spec isLeaf isUnary isBinary l p hlv
        by_cases heq : qStrahlerRank l = qStrahlerRank r
        · have hlen1 : (p ++ [l.root]).length = p.length + 1 := by simp
          obtain ⟨m, hm, hlen⟩ := scheduleQTree_peak isLeaf isUnary isBinary r (p ++ [l.root]) hrv
          rw [hlen1] at hm hlen
          rw [← hspecL.2.1] at hm
          have hmAll : m ∈ treeQBBTrace p (scheduleQTree p.length l ++
              scheduleQTree (p.length + 1) r ++ [.binary p.length (p.length + 1) v]) :=
            mem_treeQBBTrace_append_left_q p _ _ (mem_treeQBBTrace_append_right_q p _ _ hm)
          have hstr : qStrahlerRank (.binary v l r) = qStrahlerRank r + 1 := by
            simp only [qStrahlerRank, heq, ↓reduceIte]
          exact ⟨m, hmAll, by rw [hlen, hstr]; omega⟩
        · have hgt : qStrahlerRank r < qStrahlerRank l := by omega
          obtain ⟨m, hm, hlen⟩ := scheduleQTree_peak isLeaf isUnary isBinary l p hlv
          have hmAll : m ∈ treeQBBTrace p (scheduleQTree p.length l ++
              scheduleQTree (p.length + 1) r ++ [.binary p.length (p.length + 1) v]) := by
            rw [List.append_assoc]
            exact mem_treeQBBTrace_append_left_q p _ _ hm
          have hstr : qStrahlerRank (.binary v l r) = qStrahlerRank l := by
            simp only [qStrahlerRank, heq, ↓reduceIte, Nat.max_eq_left (Nat.le_of_lt hgt)]
          exact ⟨m, hmAll, hlen.trans (by rw [hstr])⟩

private theorem qListRemoveIdx_map {α β : Type} (f : α → β) :
    ∀ (i : Nat) (xs : List α), listRemoveIdx i (xs.map f) = (listRemoveIdx i xs).map f
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i' + 1, x :: xs => by simp [listRemoveIdx, qListRemoveIdx_map f i' xs]

private theorem qListDropTwo_map {α β : Type} (f : α → β) (i j : Nat) (xs : List α) :
    listDropTwo i j (xs.map f) = (listDropTwo i j xs).map f := by
  dsimp only [listDropTwo]; split <;> simp only [qListRemoveIdx_map]

private theorem qListTake_snoc {α : Type} : ∀ (xs : List α) {k : Nat} (hk : k < xs.length),
    xs.take (k + 1) = xs.take k ++ [xs[k]'hk]
  | [], _, hk => nomatch hk
  | x :: xs, 0, _ => rfl
  | x :: xs, k + 1, hk => by
      rw [List.take_succ_cons, List.take_succ_cons, qListTake_snoc xs (Nat.lt_of_succ_lt_succ hk)]
      rfl

private theorem treeQBBValid_take_at {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) :
    ∀ (cfg : List α) (ss : List (TreeQBBStep α)) (k : Nat) (hk : k < ss.length),
      treeQBBValid isLeaf isUnary isBinary cfg ss = true →
      (ss[k]'hk).isValid isLeaf isUnary isBinary (treeQBBRun cfg (ss.take k)) = true ∧
      treeQBBValid isLeaf isUnary isBinary cfg (ss.take k) = true
  | _, [], _, hk, _ => nomatch hk
  | cfg, s :: ss, 0, _, hv => by simp only [treeQBBValid, Bool.and_eq_true] at hv; exact ⟨hv.1, rfl⟩
  | cfg, s :: ss, k + 1, hk, hv => by
      simp only [treeQBBValid, Bool.and_eq_true] at hv
      have ih := treeQBBValid_take_at isLeaf isUnary isBinary (s.next cfg) ss k
        (Nat.lt_of_succ_lt_succ hk) hv.2
      simp only [List.getElem_cons_succ, List.take_succ_cons, treeQBBRun, treeQBBValid, Bool.and_eq_true]
      exact ⟨ih.1, hv.1, ih.2⟩

private theorem treeQBBRun_take_mem_trace {α : Type} :
    ∀ (cfg : List α) (ss : List (TreeQBBStep α)) (k : Nat), k ≤ ss.length →
      treeQBBRun cfg (ss.take k) ∈ treeQBBTrace cfg ss
  | cfg, [], 0, _ => by simp [treeQBBRun, treeQBBTrace]
  | cfg, _ :: _, 0, _ => by simp [treeQBBRun, treeQBBTrace]
  | cfg, [], k + 1, hk => by simp at hk
  | cfg, s :: ss, k + 1, hk => by
      simp only [List.take_succ_cons, treeQBBRun, treeQBBTrace, List.mem_cons]
      exact Or.inr (treeQBBRun_take_mem_trace (s.next cfg) ss k (Nat.le_of_lt_succ hk))

private def idQTreeSubIds {α : Type} : QDerivTree (α × Nat) → List Nat
  | .leaf (_, id) => [id]
  | .unary (_, id) c => id :: idQTreeSubIds c
  | .binary (_, id) l r => id :: (idQTreeSubIds l ++ idQTreeSubIds r)

private theorem list_sublist_flatMap_of_mem {α β : Type} (f : α → List β) {a : α} :
    ∀ {l : List α}, a ∈ l → (f a).Sublist (l.flatMap f)
  | [], h => nomatch h
  | _ :: _, h => by
      simp only [List.flatMap_cons]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact List.sublist_append_left _ _
      · exact (list_sublist_flatMap_of_mem f hxs).trans (List.sublist_append_right _ _)

private theorem mem_idQTreeSubIds_root {α : Type} (t : QDerivTree (α × Nat)) :
    t.root.2 ∈ idQTreeSubIds t := by
  cases t <;> simp [idQTreeSubIds, QDerivTree.root]

private def qForestStep {α : Type} (stepId : Nat) (f : List (QDerivTree (α × Nat))) :
    TreeQBBStep α → List (QDerivTree (α × Nat))
  | .download v => f ++ [.leaf (v, stepId)]
  | .unary idx v => listRemoveIdx idx f ++ [.unary (v, stepId) (f.getD idx (.leaf (v, 0)))]
  | .binary iL iR v =>
      listDropTwo iL iR f ++
        [.binary (v, stepId) (f.getD iL (.leaf (v, 0))) (f.getD iR (.leaf (v, 0)))]
  | .drop idx => listRemoveIdx idx f

private def qForestState {α : Type} (ss : List (TreeQBBStep α)) :
    Nat → List (QDerivTree (α × Nat))
  | 0 => []
  | k + 1 =>
      match ss[k]? with
      | none => qForestState ss k
      | some s => qForestStep (k + 1) (qForestState ss k) s

private theorem nodup_flatMap_listRemoveIdx_q {α : Type} (idx : Nat)
    (xs : List (QDerivTree (α × Nat))) (hnd : (xs.flatMap idQTreeSubIds).Nodup) :
    ((listRemoveIdx idx xs).flatMap idQTreeSubIds).Nodup ∧
      ∀ (hidx : idx < xs.length) z, z ∈ idQTreeSubIds (xs[idx]'hidx) →
        z ∉ (listRemoveIdx idx xs).flatMap idQTreeSubIds := by
  induction xs generalizing idx with
  | nil => cases idx <;> exact ⟨List.nodup_nil, fun h => nomatch h⟩
  | cons y ys ihy =>
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      cases idx with
      | zero =>
          dsimp only [listRemoveIdx]
          exact ⟨hnd.2.1, fun _ z hz hmem => hnd.2.2 z hz z hmem rfl⟩
      | succ idx' =>
          have ih := ihy idx' hnd.2.1
          let ys1 := y :: ys
          change ((y :: listRemoveIdx idx' ys).flatMap idQTreeSubIds).Nodup ∧
            ∀ (hidx : idx' + 1 < ys1.length) z, z ∈ idQTreeSubIds (ys1[idx' + 1]'hidx) →
              z ∉ (y :: listRemoveIdx idx' ys).flatMap idQTreeSubIds
          refine ⟨?_, ?_⟩
          · simp only [List.flatMap_cons, List.nodup_append]
            refine ⟨hnd.1, ih.1, fun a ha b hb heq => ?_⟩
            subst heq
            obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.mp hb
            exact hnd.2.2 a ha a
              (List.mem_flatMap.mpr ⟨t, mem_of_mem_listRemoveIdx idx' ys ht, hzt⟩) rfl
          · intro hidx z hz1 hz2
            simp only [List.flatMap_cons, List.mem_append] at hz2
            have hlt' : idx' < ys.length := Nat.lt_of_succ_lt_succ hidx
            rcases hz2 with hyz | hrest
            · exact hnd.2.2 z hyz z
                (List.mem_flatMap.mpr ⟨ys[idx']'hlt', List.getElem_mem _, hz1⟩) rfl
            · exact ih.2 hlt' z hz1 hrest

private theorem listRemoveIdx_getElem_lt_q {α : Type} (a b : Nat) (xs : List α)
    (ha : a < xs.length) (hb : b < xs.length) (hab : a < b) :
    ∃ _ : a < (listRemoveIdx b xs).length, (listRemoveIdx b xs).getD a (xs[a]'ha) = xs[a] := by
  have hlen := listRemoveIdx_length b xs hb
  have ha' : a < (listRemoveIdx b xs).length := by omega
  refine ⟨ha', ?_⟩
  induction xs generalizing a b with
  | nil => nomatch ha
  | cons y ys ihy =>
      cases b with
      | zero => omega
      | succ b' =>
          cases a with
          | zero => rfl
          | succ a' =>
              have ha1 : a' < ys.length := Nat.lt_of_succ_lt_succ ha
              have hb1 : b' < ys.length := Nat.lt_of_succ_lt_succ hb
              have hlen' := listRemoveIdx_length b' ys hb1
              simpa [listRemoveIdx] using
                ihy a' b' ha1 hb1 (Nat.lt_of_succ_lt_succ hab) hlen' (by omega)

private theorem listDropTwo_subIds_spec_q {α : Type} (i j : Nat)
    (xs : List (QDerivTree (α × Nat))) (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j)
    (hnd : (xs.flatMap idQTreeSubIds).Nodup) :
    ((listDropTwo i j xs).flatMap idQTreeSubIds).Nodup ∧
    (∀ z ∈ idQTreeSubIds (xs[i]'hi), z ∉ (listDropTwo i j xs).flatMap idQTreeSubIds) ∧
    (∀ z ∈ idQTreeSubIds (xs[j]'hj), z ∉ (listDropTwo i j xs).flatMap idQTreeSubIds) ∧
    (∀ z ∈ idQTreeSubIds (xs[i]'hi), z ∉ idQTreeSubIds (xs[j]'hj)) := by
  have hordered : ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length), a < b →
      ((listRemoveIdx a (listRemoveIdx b xs)).flatMap idQTreeSubIds).Nodup ∧
      (∀ z ∈ idQTreeSubIds (xs[a]'ha), z ∉ (listRemoveIdx a (listRemoveIdx b xs)).flatMap idQTreeSubIds) ∧
      (∀ z ∈ idQTreeSubIds (xs[b]'hb), z ∉ (listRemoveIdx a (listRemoveIdx b xs)).flatMap idQTreeSubIds) ∧
      (∀ z ∈ idQTreeSubIds (xs[a]'ha), z ∉ idQTreeSubIds (xs[b]'hb)) := by
    intro a b ha hb hab
    have hb1 := nodup_flatMap_listRemoveIdx_q b xs hnd
    have hlt := listRemoveIdx_getElem_lt_q a b xs ha hb hab
    let ys := listRemoveIdx b xs
    have ha' : a < ys.length := hlt.1
    have ha1 := nodup_flatMap_listRemoveIdx_q a ys hb1.1
    have hget : ys[a]'ha' = xs[a]'ha := by
      have hg := hlt.2
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha', Option.getD_some] at hg
    refine ⟨ha1.1, fun z hz => by have := ha1.2 ha' z (by rw [hget]; exact hz); exact this,
      fun z hz hmem => ?_, fun z hzA hzB => ?_⟩
    · obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.mp hmem
      exact hb1.2 hb z hz (List.mem_flatMap.mpr ⟨t, mem_of_mem_listRemoveIdx a ys ht, hzt⟩)
    · exact hb1.2 hb z hzB (List.mem_flatMap.mpr
        ⟨ys[a]'ha', List.getElem_mem ha', hget.symm ▸ hzA⟩)
  dsimp only [listDropTwo]
  split
  case isTrue hij => exact hordered i j hi hj hij
  case isFalse hji =>
    have hr := hordered j i hj hi (by omega)
    exact ⟨hr.1, hr.2.2.1, hr.2.1, fun z hz1 hz2 => hr.2.2.2 z hz2 hz1⟩

private theorem qForestState_spec {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (ss : List (TreeQBBStep α))
    (hv : treeQBBValid isLeaf isUnary isBinary [] ss = true) :
    ∀ (k : Nat), k ≤ ss.length → (qForestState ss k).map (fun t => t.root.1) = treeQBBRun [] (ss.take k) ∧
      (∀ t ∈ qForestState ss k, (t.map Prod.fst).isValid isLeaf isUnary isBinary = true) ∧
      (∀ t ∈ qForestState ss k, ∀ x ∈ idQTreeSubIds t, 1 ≤ x ∧ x ≤ k) ∧
      ((qForestState ss k).flatMap idQTreeSubIds).Nodup
  | 0, _ => ⟨rfl, fun _ h => absurd h (List.not_mem_nil),
      fun _ h => absurd h (List.not_mem_nil), List.nodup_nil⟩
  | k + 1, hk => by
      have hkLt : k < ss.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      rcases qForestState_spec isLeaf isUnary isBinary ss hv k (Nat.le_of_lt hkLt) with
        ⟨hmap, hval, hlt, hnd⟩
      have htake := treeQBBValid_take_at isLeaf isUnary isBinary [] ss k hkLt hv
      have hsValid : ss[k].isValid isLeaf isUnary isBinary
          ((qForestState ss k).map (fun t => t.root.1)) = true := by
        rw [hmap]; exact htake.1
      have hnextEq : treeQBBRun [] (ss.take (k + 1)) =
          (ss[k]).next ((qForestState ss k).map (fun t => t.root.1)) := by
        rw [qListTake_snoc ss hkLt, treeQBBRun_append, ← hmap]; rfl
      dsimp only [qForestState]
      rw [List.getElem?_eq_getElem hkLt, hnextEq]
      cases hs : ss[k] with
      | download x =>
          rw [hs] at hsValid
          refine ⟨by simp [qForestStep, TreeQBBStep.next, QDerivTree.root], ?_, ?_, ?_⟩
          · intro t ht
            simp only [qForestStep, List.mem_append, List.mem_singleton] at ht
            rcases ht with h1 | rfl
            · exact hval t h1
            · simpa [QDerivTree.map, QDerivTree.isValid, TreeQBBStep.isValid] using hsValid
          · intro t ht cid hc
            simp only [qForestStep, List.mem_append, List.mem_singleton] at ht
            rcases ht with h1 | rfl
            · have h1' := hlt t h1 cid hc; omega
            · simp only [idQTreeSubIds, List.mem_singleton] at hc; subst hc; omega
          · simp only [qForestStep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, idQTreeSubIds, List.nodup_append, List.nodup_cons, List.not_mem_nil,
              not_false_eq_true, and_true, List.nodup_nil]
            refine ⟨hnd, trivial, fun a ha b hb heq => ?_⟩
            subst heq
            simp only [List.mem_singleton] at hb; subst hb
            obtain ⟨t, ht, hzc⟩ := List.mem_flatMap.mp ha
            have := (hlt t ht (k + 1) hzc).2; omega
      | drop i =>
          refine ⟨by simp [qForestStep, TreeQBBStep.next, qListRemoveIdx_map],
            fun t ht => hval t (mem_of_mem_listRemoveIdx i _ ht),
            fun t ht cid hc => ⟨(hlt t (mem_of_mem_listRemoveIdx i _ ht) cid hc).1,
              Nat.le_trans (hlt t (mem_of_mem_listRemoveIdx i _ ht) cid hc).2 (Nat.le_succ _)⟩,
            (nodup_flatMap_listRemoveIdx_q i _ hnd).1⟩
      | unary i z =>
          rw [hs] at hsValid
          dsimp only [TreeQBBStep.isValid] at hsValid
          have hlenEq : (qForestState ss k).length =
              ((qForestState ss k).map (fun t => t.root.1)).length := (List.length_map _).symm
          split at hsValid
          case isFalse => cases hsValid
          case isTrue hi =>
            have hiLt : i < (qForestState ss k).length := by rw [hlenEq]; exact hi
            let F := qForestState ss k
            let C := F[i]'hiLt
            have hCget : F.getD i (.leaf (z, 0)) = C := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            have hds := nodup_flatMap_listRemoveIdx_q i F hnd
            refine ⟨by simp [qForestStep, TreeQBBStep.next, qListRemoveIdx_map, QDerivTree.root], ?_, ?_, ?_⟩
            · intro t ht
              simp only [qForestStep, List.mem_append, List.mem_singleton] at ht
              rcases ht with h1 | rfl
              · exact hval t (mem_of_mem_listRemoveIdx i F h1)
              · rw [hCget]
                simp only [QDerivTree.map, QDerivTree.isValid, Bool.and_eq_true, QDerivTree.map_root]
                refine ⟨hval C (List.getElem_mem hiLt), ?_⟩
                simpa [C, F, List.getElem_map] using hsValid
            · intro t ht cid hc
              simp only [qForestStep, List.mem_append, List.mem_singleton] at ht
              rcases ht with h1 | rfl
              · have h1' := hlt t (mem_of_mem_listRemoveIdx i F h1) cid hc; omega
              · rw [hCget] at hc
                simp only [idQTreeSubIds, List.mem_cons] at hc
                rcases hc with rfl | hC'
                · omega
                · have h1 := hlt C (List.getElem_mem hiLt) cid hC'; omega
            · simp only [qForestStep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.nodup_append]
              rw [hCget]
              refine ⟨hds.1, ?_, fun a ha b hb heq => ?_⟩
              · simp only [idQTreeSubIds, List.nodup_cons]
                refine ⟨fun h => ?_, ?_⟩
                · have := (hlt C (List.getElem_mem hiLt) (k + 1) h).2; omega
                · exact (list_sublist_flatMap_of_mem idQTreeSubIds (List.getElem_mem hiLt)).nodup hnd
              · simp only [idQTreeSubIds, List.mem_cons] at hb
                rcases hb with htop | hC'
                · obtain ⟨t, ht, hta⟩ := List.mem_flatMap.mp ha
                  rw [heq, htop] at hta
                  have := (hlt t (mem_of_mem_listRemoveIdx i F ht) (k + 1) hta).2
                  omega
                · subst heq; exact hds.2 hiLt a hC' ha
      | binary i j z =>
          rw [hs] at hsValid
          dsimp only [TreeQBBStep.isValid] at hsValid
          have hlenEq : (qForestState ss k).length =
              ((qForestState ss k).map (fun t => t.root.1)).length := (List.length_map _).symm
          split at hsValid
          case isFalse => cases hsValid
          case isTrue hbounds =>
            have hiLt : i < (qForestState ss k).length := by rw [hlenEq]; exact hbounds.1
            have hjLt : j < (qForestState ss k).length := by rw [hlenEq]; exact hbounds.2.1
            let F := qForestState ss k
            let L := F[i]'hiLt; let R := F[j]'hjLt
            have hLget : F.getD i (.leaf (z, 0)) = L := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            have hRget : F.getD j (.leaf (z, 0)) = R := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
            have hds := listDropTwo_subIds_spec_q i j F hiLt hjLt hbounds.2.2 hnd
            refine ⟨by simp [qForestStep, TreeQBBStep.next, qListDropTwo_map, QDerivTree.root], ?_, ?_, ?_⟩
            · intro t ht
              simp only [qForestStep, List.mem_append, List.mem_singleton] at ht
              rcases ht with h1 | rfl
              · exact hval t (mem_of_mem_listDropTwo i j F h1)
              · rw [hLget, hRget]
                simp only [QDerivTree.map, QDerivTree.isValid, Bool.and_eq_true, QDerivTree.map_root]
                refine ⟨⟨hval L (List.getElem_mem hiLt), hval R (List.getElem_mem hjLt)⟩, ?_⟩
                simpa [L, R, F, List.getElem_map] using hsValid
            · intro t ht cid hc
              simp only [qForestStep, List.mem_append, List.mem_singleton] at ht
              rcases ht with h1 | rfl
              · have h1' := hlt t (mem_of_mem_listDropTwo i j F h1) cid hc; omega
              · rw [hLget, hRget] at hc
                simp only [idQTreeSubIds, List.mem_cons, List.mem_append] at hc
                rcases hc with rfl | hL | hR
                · omega
                · have h1 := hlt L (List.getElem_mem hiLt) cid hL; omega
                · have h1 := hlt R (List.getElem_mem hjLt) cid hR; omega
            · simp only [qForestStep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.nodup_append]
              rw [hLget, hRget]
              refine ⟨hds.1, ?_, fun a ha b hb heq => ?_⟩
              · simp only [idQTreeSubIds, List.nodup_cons, List.nodup_append, List.mem_append]
                have hndL : (idQTreeSubIds L).Nodup :=
                  (list_sublist_flatMap_of_mem idQTreeSubIds (List.getElem_mem hiLt)).nodup hnd
                have hndR : (idQTreeSubIds R).Nodup :=
                  (list_sublist_flatMap_of_mem idQTreeSubIds (List.getElem_mem hjLt)).nodup hnd
                refine ⟨fun h => ?_, hndL, hndR, fun x hxL y hy heq => hds.2.2.2 x hxL (heq ▸ hy)⟩
                rcases h with hL | hR
                · have := (hlt L (List.getElem_mem hiLt) (k + 1) hL).2; omega
                · have := (hlt R (List.getElem_mem hjLt) (k + 1) hR).2; omega
              · simp only [idQTreeSubIds, List.mem_cons, List.mem_append] at hb
                rcases hb with htop | hL' | hR'
                · obtain ⟨t, ht, hta⟩ := List.mem_flatMap.mp ha
                  rw [heq, htop] at hta
                  have := (hlt t (mem_of_mem_listDropTwo i j F ht) (k + 1) hta).2
                  omega
                · subst heq; exact hds.2.1 a hL' ha
                · subst heq; exact hds.2.2.1 a hR' ha

private theorem qForest_children_subIds {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (ss : List (TreeQBBStep α))
    (hv : treeQBBValid isLeaf isUnary isBinary [] ss = true) (k : Nat) (hk : k < ss.length) :
    ∀ t (ht : t ≤ ss.length), k < t → ∀ w ∈ qForestState ss t,
      (∀ i (hi : i < (qForestState ss k).length), ss[k] = .drop i →
        let F := qForestState ss k; (F[i]'hi).root.2 ∉ idQTreeSubIds w) ∧
      (∀ i c (hi : i < (qForestState ss k).length), ss[k] = .unary i c →
        let F := qForestState ss k; ((k + 1) ∈ idQTreeSubIds w ↔ (F[i]'hi).root.2 ∈ idQTreeSubIds w)) ∧
      (∀ i j c (hi : i < (qForestState ss k).length) (hj : j < (qForestState ss k).length),
        ss[k] = .binary i j c → i ≠ j →
        let F := qForestState ss k
        ((k + 1) ∈ idQTreeSubIds w ↔
          (F[i]'hi).root.2 ∈ idQTreeSubIds w ∨ (F[j]'hj).root.2 ∈ idQTreeSubIds w)) := by
  intro t ht hlt
  induction t with
  | zero => cases hlt
  | succ t' ih =>
      have hltK := (qForestState_spec isLeaf isUnary isBinary ss hv k (Nat.le_of_lt hk)).2.2.1
      have hndK := (qForestState_spec isLeaf isUnary isBinary ss hv k (Nat.le_of_lt hk)).2.2.2
      by_cases heq : k = t'
      · subst heq
        intro w hw
        dsimp only [qForestState] at hw; rw [List.getElem?_eq_getElem hk] at hw
        cases hs : ss[k] with
        | download _ =>
            exact ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ _ _ h _ => by cases h)⟩
        | drop i =>
            rw [hs] at hw; dsimp only [qForestStep] at hw
            refine ⟨fun i' hi' heq' hzIn => ?_, (fun _ _ _ h => by cases h), (fun _ _ _ _ _ h _ => by cases h)⟩
            cases heq'; let F := qForestState ss k
            exact (nodup_flatMap_listRemoveIdx_q i F hndK).2 hi' (F[i]'hi').root.2
              (mem_idQTreeSubIds_root _) (List.mem_flatMap.mpr ⟨w, hw, hzIn⟩)
        | unary i c =>
            rw [hs] at hw; dsimp only [qForestStep] at hw
            refine ⟨(fun _ _ h => by cases h), fun i' c' hi' heq' => ?_, (fun _ _ _ _ _ h _ => by cases h)⟩
            cases heq'; let F := qForestState ss k
            have hCget : F.getD i (.leaf (c, 0)) = F[i]'hi' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hwRem | rfl
            · have hkNot : (k + 1) ∉ idQTreeSubIds w := fun hm => by
                have := (hltK w (mem_of_mem_listRemoveIdx i F hwRem) (k + 1) hm).2; omega
              have hCNot : (F[i]'hi').root.2 ∉ idQTreeSubIds w := fun hm =>
                (nodup_flatMap_listRemoveIdx_q i F hndK).2 hi' _ (mem_idQTreeSubIds_root _)
                  (List.mem_flatMap.mpr ⟨w, hwRem, hm⟩)
              exact ⟨fun h => absurd h hkNot, fun h => absurd h hCNot⟩
            · rw [hCget]; simp only [idQTreeSubIds, List.mem_cons]
              exact ⟨fun _ => Or.inr (mem_idQTreeSubIds_root _), fun _ => Or.inl trivial⟩
        | binary i j c =>
            rw [hs] at hw; dsimp only [qForestStep] at hw
            refine ⟨(fun _ _ h => by cases h), (fun _ _ _ h => by cases h),
              fun i' j' c' hi' hj' heq' hne' => ?_⟩
            cases heq'; let F := qForestState ss k
            have hLget : F.getD i (.leaf (c, 0)) = F[i]'hi' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
            have hRget : F.getD j (.leaf (c, 0)) = F[j]'hj' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hwDrop | rfl
            · have hkNot : (k + 1) ∉ idQTreeSubIds w := fun hm => by
                have := (hltK w (mem_of_mem_listDropTwo i j F hwDrop) (k + 1) hm).2; omega
              have hds := listDropTwo_subIds_spec_q i j F hi' hj' hne' hndK
              have hLNot : (F[i]'hi').root.2 ∉ idQTreeSubIds w := fun hmem =>
                hds.2.1 _ (mem_idQTreeSubIds_root _) (List.mem_flatMap.mpr ⟨w, hwDrop, hmem⟩)
              have hRNot : (F[j]'hj').root.2 ∉ idQTreeSubIds w := fun hmem =>
                hds.2.2.1 _ (mem_idQTreeSubIds_root _) (List.mem_flatMap.mpr ⟨w, hwDrop, hmem⟩)
              exact ⟨fun h => absurd h hkNot, fun h => by rcases h with h | h <;> contradiction⟩
            · rw [hLget, hRget]; simp only [idQTreeSubIds, List.mem_cons, List.mem_append]
              exact ⟨fun _ => Or.inl (Or.inr (Or.inl (mem_idQTreeSubIds_root _))), fun _ => Or.inl trivial⟩
      · have hkLt' : k < t' := by omega
        have ht' : t' < ss.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self t') ht
        have ih' := ih (Nat.le_of_lt ht') hkLt'
        have hspecT := qForestState_spec isLeaf isUnary isBinary ss hv t' (Nat.le_of_lt ht')
        intro w hw; dsimp only [qForestState] at hw; rw [List.getElem?_eq_getElem ht'] at hw
        have hfrom : w ∈ qForestState ss t' ∨ w = .leaf (w.root.1, t' + 1) ∨
            (∃ C ∈ qForestState ss t', w = .unary (w.root.1, t' + 1) C) ∨
            (∃ A ∈ qForestState ss t', ∃ B ∈ qForestState ss t', w = .binary (w.root.1, t' + 1) A B) := by
          cases hs' : ss[t'] with
          | download _ =>
              rw [hs'] at hw; simp only [qForestStep, List.mem_append, List.mem_singleton] at hw
              rcases hw with h1 | rfl <;> [exact Or.inl h1; exact Or.inr (Or.inl rfl)]
          | drop idx => rw [hs'] at hw; exact Or.inl (mem_of_mem_listRemoveIdx idx _ hw)
          | unary idx z =>
              rw [hs'] at hw; simp only [qForestStep, List.mem_append, List.mem_singleton] at hw
              rcases hw with h1 | rfl
              · exact Or.inl (mem_of_mem_listRemoveIdx idx _ h1)
              · have hsVal := (treeQBBValid_take_at isLeaf isUnary isBinary [] ss t' ht' hv).1
                rw [hs', ← hspecT.1] at hsVal; dsimp only [TreeQBBStep.isValid] at hsVal
                split at hsVal
                case isFalse => cases hsVal
                case isTrue hidx =>
                  let Ft := qForestState ss t'
                  have hidx' : idx < Ft.length :=
                    (List.length_map (f := fun t : QDerivTree (α × Nat) => t.root.1)) ▸ hidx
                  have hC : Ft.getD idx (.leaf (z, 0)) = Ft[idx]'hidx' := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
                  rw [hC]; exact Or.inr (Or.inr (Or.inl ⟨Ft[idx]'hidx', List.getElem_mem hidx', rfl⟩))
          | binary a b z =>
              rw [hs'] at hw; simp only [qForestStep, List.mem_append, List.mem_singleton] at hw
              rcases hw with h1 | rfl
              · exact Or.inl (mem_of_mem_listDropTwo a b _ h1)
              · have hsVal := (treeQBBValid_take_at isLeaf isUnary isBinary [] ss t' ht' hv).1
                rw [hs', ← hspecT.1] at hsVal; dsimp only [TreeQBBStep.isValid] at hsVal
                split at hsVal
                case isFalse => cases hsVal
                case isTrue hbd =>
                  let Ft := qForestState ss t'
                  have hlenFt : (Ft.map (fun t => t.root.1)).length = Ft.length := List.length_map _
                  have haLt : a < Ft.length := hlenFt ▸ hbd.1
                  have hbLt : b < Ft.length := hlenFt ▸ hbd.2.1
                  have hA : Ft.getD a (.leaf (z, 0)) = Ft[a]'haLt := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haLt, Option.getD_some]
                  have hB : Ft.getD b (.leaf (z, 0)) = Ft[b]'hbLt := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbLt, Option.getD_some]
                  rw [hA, hB]; exact Or.inr (Or.inr (Or.inr ⟨Ft[a]'haLt, List.getElem_mem haLt,
                    Ft[b]'hbLt, List.getElem_mem hbLt, rfl⟩))
        rcases hfrom with hprev | hleaf | ⟨C, hC, hwEq⟩ | ⟨A, hA, B, hB, hwEq⟩
        · exact ih' w hprev
        · rw [hleaf]; simp only [idQTreeSubIds, List.mem_singleton]
          refine ⟨fun i hi' _ hEq => ?_, fun i c hi' _ => ?_, fun i j c hi' hj' _ _ => ?_⟩
          · have := (hltK _ (List.getElem_mem hi') (t' + 1) (hEq ▸ mem_idQTreeSubIds_root _)).2; omega
          · refine ⟨fun h => by omega, fun h => ?_⟩
            have := (hltK _ (List.getElem_mem hi') (t' + 1) (h ▸ mem_idQTreeSubIds_root _)).2; omega
          · refine ⟨fun h => by omega, fun h => by
              rcases h with h | h <;>
                have := (hltK _ (List.getElem_mem ‹_›) (t' + 1) (h ▸ mem_idQTreeSubIds_root _)).2 <;> omega⟩
        · rw [hwEq]; have ihC := ih' C hC; simp only [idQTreeSubIds, List.mem_cons]
          refine ⟨fun i hi' heq' hMem => ?_, fun i c hi' heq' => ?_, fun i j c hi' hj' heq' hne' => ?_⟩
          · rcases hMem with hTop | hC'
            · have := (hltK _ (List.getElem_mem hi') (t' + 1) (hTop ▸ mem_idQTreeSubIds_root _)).2; omega
            · exact ihC.1 i hi' heq' hC'
          · have cC := ihC.2.1 i c hi' heq'; have hkNe : k + 1 ≠ t' + 1 := by omega
            let F := qForestState ss k
            have hCNe : (F[i]'hi').root.2 ≠ t' + 1 := fun h => by
              have := (hltK _ (List.getElem_mem hi') (t' + 1) (h ▸ mem_idQTreeSubIds_root _)).2; omega
            exact ⟨(by rintro (hTop | hInC) <;> [exact absurd hTop hkNe; exact Or.inr (cC.mp hInC)]),
              (by rintro (hTop | hInC) <;> [exact absurd hTop hCNe; exact Or.inr (cC.mpr hInC)])⟩
          · have cC := ihC.2.2 i j c hi' hj' heq' hne'; have hkNe : k + 1 ≠ t' + 1 := by omega
            let F := qForestState ss k
            have hLNe : (F[i]'hi').root.2 ≠ t' + 1 := fun h => by
              have := (hltK _ (List.getElem_mem hi') (t' + 1) (h ▸ mem_idQTreeSubIds_root _)).2; omega
            have hRNe : (F[j]'hj').root.2 ≠ t' + 1 := fun h => by
              have := (hltK _ (List.getElem_mem hj') (t' + 1) (h ▸ mem_idQTreeSubIds_root _)).2; omega
            refine ⟨(by rintro (hTop | hInC)
                        · exact absurd hTop hkNe
                        · rcases cC.mp hInC with hL | hR <;> [exact Or.inl (Or.inr hL); exact Or.inr (Or.inr hR)]),
              (by rintro ((hTop | hInC) | (hTop | hInC))
                  · exact absurd hTop hLNe
                  · exact Or.inr (cC.mpr (Or.inl hInC))
                  · exact absurd hTop hRNe
                  · exact Or.inr (cC.mpr (Or.inr hInC)))⟩
        · rw [hwEq]; have ihA := ih' A hA; have ihB := ih' B hB
          simp only [idQTreeSubIds, List.mem_cons, List.mem_append]
          refine ⟨fun i hi' heq' hMem => ?_, fun i c hi' heq' => ?_, fun i j c hi' hj' heq' hne' => ?_⟩
          · rcases hMem with hTop | hA' | hB'
            · have := (hltK _ (List.getElem_mem hi') (t' + 1) (hTop ▸ mem_idQTreeSubIds_root _)).2; omega
            · exact ihA.1 i hi' heq' hA'
            · exact ihB.1 i hi' heq' hB'
          · have cA := ihA.2.1 i c hi' heq'; have cB := ihB.2.1 i c hi' heq'
            have hkNe : k + 1 ≠ t' + 1 := by omega
            let F := qForestState ss k
            have hCNe : (F[i]'hi').root.2 ≠ t' + 1 := fun h => by
              have := (hltK _ (List.getElem_mem hi') (t' + 1) (h ▸ mem_idQTreeSubIds_root _)).2; omega
            exact ⟨(by rintro (hTop | hInA | hInB) <;>
                    [exact absurd hTop hkNe; exact Or.inr (Or.inl (cA.mp hInA)); exact Or.inr (Or.inr (cB.mp hInB))]),
              (by rintro (hTop | hInA | hInB) <;>
                    [exact absurd hTop hCNe; exact Or.inr (Or.inl (cA.mpr hInA)); exact Or.inr (Or.inr (cB.mpr hInB))])⟩
          · have cA := ihA.2.2 i j c hi' hj' heq' hne'; have cB := ihB.2.2 i j c hi' hj' heq' hne'
            have hkNe : k + 1 ≠ t' + 1 := by omega
            let F := qForestState ss k
            have hLNe : (F[i]'hi').root.2 ≠ t' + 1 := fun h => by
              have := (hltK _ (List.getElem_mem hi') (t' + 1) (h ▸ mem_idQTreeSubIds_root _)).2; omega
            have hRNe : (F[j]'hj').root.2 ≠ t' + 1 := fun h => by
              have := (hltK _ (List.getElem_mem hj') (t' + 1) (h ▸ mem_idQTreeSubIds_root _)).2; omega
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases h with hTop | hInA | hInB
              · exact absurd hTop hkNe
              · rcases cA.mp hInA with hL | hR <;>
                  [exact Or.inl (Or.inr (Or.inl hL)); exact Or.inr (Or.inr (Or.inl hR))]
              · rcases cB.mp hInB with hL | hR <;>
                  [exact Or.inl (Or.inr (Or.inr hL)); exact Or.inr (Or.inr (Or.inr hR))]
            · rcases h with (hTop | hInA | hInB) | (hTop | hInA | hInB)
              · exact absurd hTop hLNe
              · exact Or.inr (Or.inl (cA.mpr (Or.inl hInA)))
              · exact Or.inr (Or.inr (cB.mpr (Or.inl hInB)))
              · exact absurd hTop hRNe
              · exact Or.inr (Or.inl (cA.mpr (Or.inr hInA)))
              · exact Or.inr (Or.inr (cB.mpr (Or.inr hInB)))

/-- Number of active trees in consumptive blackboard forest `f` belonging to target `u`. -/
def liveInQTree {α : Type} (u : QDerivTree (α × Nat)) (f : List (QDerivTree (α × Nat))) : Nat :=
  (f.filter (fun x => decide (x.root.2 ∈ idQTreeSubIds u))).length

private theorem liveInQTree_le_length {α : Type} (u : QDerivTree (α × Nat))
    (f : List (QDerivTree (α × Nat))) : liveInQTree u f ≤ f.length :=
  List.length_filter_le _ _

private theorem liveInQTree_pos_of_mem {α : Type} {u : QDerivTree (α × Nat)}
    {f : List (QDerivTree (α × Nat))} (hu : u ∈ f) : 1 ≤ liveInQTree u f :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hu, decide_eq_true (mem_idQTreeSubIds_root u)⟩)

private theorem qFilter_listRemoveIdx_false {β : Type} (p : β → Bool) (idx : Nat) (xs : List β)
    (hfalse : ∀ h : idx < xs.length, p (xs[idx]'h) = false) :
    (listRemoveIdx idx xs).filter p = xs.filter p := by
  induction xs generalizing idx with
  | nil => cases idx <;> rfl
  | cons y ys ih =>
      cases idx with
      | zero =>
          have hy : p y = false := hfalse (by simp)
          simp [listRemoveIdx, hy]
      | succ idx' =>
          simp only [listRemoveIdx, List.filter_cons]
          cases hpy : p y <;> simp [ih idx' (fun h' => hfalse (Nat.succ_lt_succ h'))]

private theorem liveInQTree_eq_zero_iff {α : Type} {w : QDerivTree (α × Nat)}
    {f : List (QDerivTree (α × Nat))} :
    liveInQTree w f = 0 ↔ ∀ t ∈ f, t.root.2 ∉ idQTreeSubIds w := by
  simp only [liveInQTree, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]

private theorem liveInQTree_zero_preserved {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (ss : List (TreeQBBStep α))
    (hv : treeQBBValid isLeaf isUnary isBinary [] ss = true) (c : Nat) (hc : c ≤ ss.length)
    (w : QDerivTree (α × Nat)) (hw : w ∈ qForestState ss c) (k : Nat) (hk : k < c)
    (hzero : liveInQTree w (qForestState ss k) = 0) :
    match ss[k]'(Nat.lt_of_lt_of_le hk hc) with
    | .download _ => True
    | .unary _ _ => liveInQTree w (qForestState ss (k + 1)) = 0
    | .binary _ _ _ => liveInQTree w (qForestState ss (k + 1)) = 0
    | .drop _ => liveInQTree w (qForestState ss (k + 1)) = 0 := by
  have hkLt : k < ss.length := Nat.lt_of_lt_of_le hk hc
  let F := qForestState ss k
  have hall0 := liveInQTree_eq_zero_iff.mp hzero
  have hspecK := qForestState_spec isLeaf isUnary isBinary ss hv k (Nat.le_of_lt hkLt)
  have htake := treeQBBValid_take_at isLeaf isUnary isBinary [] ss k hkLt hv
  have hsVal : ss[k].isValid isLeaf isUnary isBinary (F.map (fun t => t.root.1)) = true := by
    rw [hspecK.1]; exact htake.1
  have hch := qForest_children_subIds isLeaf isUnary isBinary ss hv k hkLt c hc hk w hw
  have hlenEq : F.length = (F.map (fun t => t.root.1)).length := (List.length_map _).symm
  cases hs : ss[k] with
  | download _ => trivial
  | drop i =>
      dsimp only [qForestState]; rw [List.getElem?_eq_getElem hkLt, hs]
      apply liveInQTree_eq_zero_iff.mpr
      intro t ht; exact hall0 t (mem_of_mem_listRemoveIdx i F ht)
  | unary i z =>
      rw [hs] at hsVal; dsimp only [TreeQBBStep.isValid] at hsVal
      split at hsVal
      case isFalse => cases hsVal
      case isTrue hi =>
        have hiLt : i < F.length := by rw [hlenEq]; exact hi
        have hCn : (F[i]'hiLt).root.2 ∉ idQTreeSubIds w := hall0 _ (List.getElem_mem hiLt)
        have hkOut : (k + 1) ∉ idQTreeSubIds w := fun h => hCn ((hch.2.1 i z hiLt hs).mp h)
        dsimp only [qForestState]; rw [List.getElem?_eq_getElem hkLt, hs]
        apply liveInQTree_eq_zero_iff.mpr; intro t ht
        simp only [qForestStep, List.mem_append, List.mem_singleton] at ht
        rcases ht with h1 | rfl
        · exact hall0 t (mem_of_mem_listRemoveIdx i F h1)
        · exact hkOut
  | binary i j z =>
      rw [hs] at hsVal; dsimp only [TreeQBBStep.isValid] at hsVal
      split at hsVal
      case isFalse => cases hsVal
      case isTrue hbd =>
        have hiLt : i < F.length := by rw [hlenEq]; exact hbd.1
        have hjLt : j < F.length := by rw [hlenEq]; exact hbd.2.1
        have hLn : (F[i]'hiLt).root.2 ∉ idQTreeSubIds w := hall0 _ (List.getElem_mem hiLt)
        have hRn : (F[j]'hjLt).root.2 ∉ idQTreeSubIds w := hall0 _ (List.getElem_mem hjLt)
        have hkOut : (k + 1) ∉ idQTreeSubIds w := fun h => by
          rcases (hch.2.2 i j z hiLt hjLt hs hbd.2.2).mp h with h1 | h2
          · exact hLn h1
          · exact hRn h2
        dsimp only [qForestState]; rw [List.getElem?_eq_getElem hkLt, hs]
        apply liveInQTree_eq_zero_iff.mpr; intro t ht
        simp only [qForestStep, List.mem_append, List.mem_singleton] at ht
        rcases ht with h1 | rfl
        · exact hall0 t (mem_of_mem_listDropTwo i j F h1)
        · exact hkOut

private theorem qFirst_entry_download {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (ss : List (TreeQBBStep α))
    (hv : treeQBBValid isLeaf isUnary isBinary [] ss = true) (c : Nat) (hc : c ≤ ss.length)
    (w : QDerivTree (α × Nat)) (hw : w ∈ qForestState ss c) :
    ∀ k ≤ c, 1 ≤ liveInQTree w (qForestState ss k) →
      ∃ e < k, (∃ (x : α) (he' : e < ss.length), ss[e]'he' = .download x) ∧ liveInQTree w (qForestState ss e) = 0 ∧
        ∀ t, e < t → t ≤ k → 1 ≤ liveInQTree w (qForestState ss t)
  | 0, _, hpos => by simp [qForestState, liveInQTree] at hpos
  | k + 1, hk, hpos => by
      have hkLt : k < c := by omega
      have hkSS : k < ss.length := Nat.lt_of_lt_of_le hkLt hc
      by_cases hprev : 1 ≤ liveInQTree w (qForestState ss k)
      · obtain ⟨e, he, hdl, hz, hall⟩ :=
          qFirst_entry_download isLeaf isUnary isBinary ss hv c hc w hw k (Nat.le_of_lt hkLt) hprev
        exact ⟨e, Nat.lt_trans he (Nat.lt_succ_self k), hdl, hz, fun t ht1 ht2 => by
          by_cases htk : t = k + 1
          · subst htk; exact hpos
          · exact hall t ht1 (by omega)⟩
      · have hzero : liveInQTree w (qForestState ss k) = 0 := by omega
        have hzp := liveInQTree_zero_preserved isLeaf isUnary isBinary ss hv c hc w hw k hkLt hzero
        cases hs : ss[k]'hkSS with
        | download x =>
            exact ⟨k, Nat.lt_succ_self k, ⟨x, hkSS, hs⟩, hzero, fun t ht1 ht2 => by
              have htk : t = k + 1 := by omega
              subst htk; exact hpos⟩
        | unary _ _ => rw [hs] at hzp; omega
        | binary _ _ _ => rw [hs] at hzp; omega
        | drop _ => rw [hs] at hzp; omega

private def QCreatedSpec {α : Type} (ss : List (TreeQBBStep α)) : QDerivTree (α × Nat) → Prop
  | .leaf (_, id) => 1 ≤ id ∧ id ≤ ss.length
  | .unary (_, id) ch => 1 ≤ id ∧ id ≤ ss.length ∧
      ch ∈ qForestState ss (id - 1) ∧ QCreatedSpec ss ch
  | .binary (_, id) l r => 1 ≤ id ∧ id ≤ ss.length ∧
      l ∈ qForestState ss (id - 1) ∧ r ∈ qForestState ss (id - 1) ∧
      QCreatedSpec ss l ∧ QCreatedSpec ss r

private theorem qForest_created {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (ss : List (TreeQBBStep α))
    (hv : treeQBBValid isLeaf isUnary isBinary [] ss = true) :
    ∀ k ≤ ss.length, ∀ w ∈ qForestState ss k, QCreatedSpec ss w
  | 0, _, _, hw => by cases hw
  | k + 1, hk, w, hw => by
      have ih := qForest_created isLeaf isUnary isBinary ss hv k (Nat.le_of_lt hk)
      have hspecK := qForestState_spec isLeaf isUnary isBinary ss hv k (Nat.le_of_lt hk)
      have htake := treeQBBValid_take_at isLeaf isUnary isBinary [] ss k hk hv
      let F := qForestState ss k
      have hsVal : ss[k].isValid isLeaf isUnary isBinary (F.map (fun t => t.root.1)) = true := by
        rw [hspecK.1]; exact htake.1
      unfold qForestState at hw
      rw [List.getElem?_eq_getElem hk] at hw
      cases hs : ss[k] with
      | download x =>
          rw [hs] at hw; simp only [qForestStep, List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · exact ih w h1
          · exact ⟨by omega, hk⟩
      | drop i =>
          rw [hs] at hw; dsimp only [qForestStep] at hw
          exact ih w (mem_of_mem_listRemoveIdx i F hw)
      | unary i z =>
          rw [hs] at hw hsVal
          dsimp only [TreeQBBStep.isValid] at hsVal
          have hlenEq : F.length = (F.map (fun t => t.root.1)).length := (List.length_map _).symm
          split at hsVal
          case isFalse => cases hsVal
          case isTrue hi =>
            have hiLt : i < F.length := by rw [hlenEq]; exact hi
            have hCget : F.getD i (.leaf (z, 0)) = F[i]'hiLt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            simp only [qForestStep, List.mem_append, List.mem_singleton] at hw
            rcases hw with h1 | rfl
            · exact ih w (mem_of_mem_listRemoveIdx i F h1)
            · rw [hCget]
              exact ⟨by omega, hk, List.getElem_mem hiLt, ih _ (List.getElem_mem hiLt)⟩
      | binary i j z =>
          rw [hs] at hw hsVal
          dsimp only [TreeQBBStep.isValid] at hsVal
          have hlenEq : F.length = (F.map (fun t => t.root.1)).length := (List.length_map _).symm
          split at hsVal
          case isFalse => cases hsVal
          case isTrue hbd =>
            have hiLt : i < F.length := by rw [hlenEq]; exact hbd.1
            have hjLt : j < F.length := by rw [hlenEq]; exact hbd.2.1
            have hLget : F.getD i (.leaf (z, 0)) = F[i]'hiLt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            have hRget : F.getD j (.leaf (z, 0)) = F[j]'hjLt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
            simp only [qForestStep, List.mem_append, List.mem_singleton] at hw
            rcases hw with h1 | rfl
            · exact ih w (mem_of_mem_listDropTwo i j F h1)
            · rw [hLget, hRget]
              exact ⟨by omega, hk, List.getElem_mem hiLt, List.getElem_mem hjLt,
                ih _ (List.getElem_mem hiLt), ih _ (List.getElem_mem hjLt)⟩

private theorem qFilter_listDropTwo_false {α : Type} (p : α → Bool) (i j : Nat) (xs : List α)
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j)
    (hpi : p (xs[i]'hi) = false) (hpj : p (xs[j]'hj) = false) :
    (listDropTwo i j xs).filter p = xs.filter p := by
  dsimp only [listDropTwo]
  split
  case isTrue hij =>
    let xj := listRemoveIdx j xs
    have hfb := qFilter_listRemoveIdx_false p j xs (fun _ => hpj)
    have hlt := listRemoveIdx_getElem_lt_q i j xs hi hj hij
    have hget : xj[i]'hlt.1 = xs[i]'hi := by
      have hg := hlt.2
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt.1, Option.getD_some] at hg
    rw [← hfb]
    exact qFilter_listRemoveIdx_false p i xj (fun _ => by dsimp only [xj]; rw [hget]; exact hpi)
  case isFalse hji =>
    have hij' : j < i := by omega
    let xi := listRemoveIdx i xs
    have hfa := qFilter_listRemoveIdx_false p i xs (fun _ => hpi)
    have hlt := listRemoveIdx_getElem_lt_q j i xs hj hi hij'
    have hget : xi[j]'hlt.1 = xs[j]'hj := by
      have hg := hlt.2
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt.1, Option.getD_some] at hg
    rw [← hfa]
    exact qFilter_listRemoveIdx_false p j xi (fun _ => by dsimp only [xi]; rw [hget]; exact hpj)

private theorem liveInQTree_step_pos {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (ss : List (TreeQBBStep α))
    (hv : treeQBBValid isLeaf isUnary isBinary [] ss = true) (c : Nat) (hc : c ≤ ss.length)
    (w : QDerivTree (α × Nat)) (hw : w ∈ qForestState ss c) (k : Nat) (hk : k < c)
    (hpos : 1 ≤ liveInQTree w (qForestState ss k)) :
    1 ≤ liveInQTree w (qForestState ss (k + 1)) := by
  have hkLt : k < ss.length := Nat.lt_of_lt_of_le hk hc
  let F := qForestState ss k
  have hspecK := qForestState_spec isLeaf isUnary isBinary ss hv k (Nat.le_of_lt hkLt)
  have htake := treeQBBValid_take_at isLeaf isUnary isBinary [] ss k hkLt hv
  have hsVal : ss[k].isValid isLeaf isUnary isBinary (F.map (fun t => t.root.1)) = true := by
    rw [hspecK.1]; exact htake.1
  have hch := qForest_children_subIds isLeaf isUnary isBinary ss hv k hkLt c hc hk w hw
  have hlenEq : F.length = (F.map (fun t => t.root.1)).length := (List.length_map _).symm
  dsimp only [qForestState]; rw [List.getElem?_eq_getElem hkLt]
  cases hs : ss[k] with
  | download x =>
      dsimp only [qForestStep, liveInQTree]; rw [List.filter_append, List.length_append]
      exact Nat.le_trans hpos (Nat.le_add_right _ _)
  | drop i =>
      dsimp only [qForestStep, liveInQTree]
      rw [qFilter_listRemoveIdx_false _ i F (fun hi => decide_eq_false (hch.1 i hi hs))]
      exact hpos
  | unary i z =>
      dsimp only [qForestStep, liveInQTree]; rw [List.filter_append, List.length_append]
      by_cases hkIn : (k + 1) ∈ idQTreeSubIds w
      · have hlast : ([@QDerivTree.unary (α × Nat) (z, k + 1)
            (F.getD i (.leaf (z, 0)))].filter
            (fun x => decide (x.root.2 ∈ idQTreeSubIds w))).length = 1 := by simp [QDerivTree.root, hkIn]
        rw [hlast]; omega
      · rw [hs] at hsVal; dsimp only [TreeQBBStep.isValid] at hsVal
        split at hsVal
        case isFalse => cases hsVal
        case isTrue hi =>
          have hiLt : i < F.length := by rw [hlenEq]; exact hi
          have hOut : (F[i]'hiLt).root.2 ∉ idQTreeSubIds w := fun h => hkIn ((hch.2.1 i z hiLt hs).mpr h)
          rw [qFilter_listRemoveIdx_false _ i F (fun _ => decide_eq_false hOut)]
          exact Nat.le_trans hpos (Nat.le_add_right _ _)
  | binary i j z =>
      dsimp only [qForestStep, liveInQTree]; rw [List.filter_append, List.length_append]
      by_cases hkIn : (k + 1) ∈ idQTreeSubIds w
      · have hlast : ([@QDerivTree.binary (α × Nat) (z, k + 1)
            (F.getD i (.leaf (z, 0))) (F.getD j (.leaf (z, 0)))].filter
            (fun x => decide (x.root.2 ∈ idQTreeSubIds w))).length = 1 := by simp [QDerivTree.root, hkIn]
        rw [hlast]; omega
      · rw [hs] at hsVal; dsimp only [TreeQBBStep.isValid] at hsVal
        split at hsVal
        case isFalse => cases hsVal
        case isTrue hbd =>
          have hiLt : i < F.length := by rw [hlenEq]; exact hbd.1
          have hjLt : j < F.length := by rw [hlenEq]; exact hbd.2.1
          have hchB := hch.2.2 i j z hiLt hjLt hs hbd.2.2
          have hLOut : (F[i]'hiLt).root.2 ∉ idQTreeSubIds w := fun h => hkIn (hchB.mpr (Or.inl h))
          have hROut : (F[j]'hjLt).root.2 ∉ idQTreeSubIds w := fun h => hkIn (hchB.mpr (Or.inr h))
          rw [qFilter_listDropTwo_false _ i j F hiLt hjLt hbd.2.2
            (decide_eq_false hLOut) (decide_eq_false hROut)]
          exact Nat.le_trans hpos (Nat.le_add_right _ _)

private theorem liveInQTree_ge_one_mono {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (ss : List (TreeQBBStep α))
    (hv : treeQBBValid isLeaf isUnary isBinary [] ss = true) (c : Nat) (hc : c ≤ ss.length)
    (w : QDerivTree (α × Nat)) (hw : w ∈ qForestState ss c) (a : Nat) :
    ∀ b, a ≤ b → b ≤ c → 1 ≤ liveInQTree w (qForestState ss a) → 1 ≤ liveInQTree w (qForestState ss b)
  | 0, hab, _, ha => by
      have ha0 : a = 0 := by omega
      subst ha0; exact ha
  | b + 1, hab, hbc, ha => by
      by_cases heq : a = b + 1
      · subst heq; exact ha
      · have ih := liveInQTree_ge_one_mono isLeaf isUnary isBinary ss hv c hc w hw a
          b (by omega) (by omega) ha
        exact liveInQTree_step_pos isLeaf isUnary isBinary ss hv c hc w hw b (by omega) ih

private theorem liveInQTree_mono_subIds {α : Type} {u v : QDerivTree (α × Nat)}
    (hsub : ∀ x ∈ idQTreeSubIds u, x ∈ idQTreeSubIds v) (f : List (QDerivTree (α × Nat))) :
    liveInQTree u f ≤ liveInQTree v f := by
  induction f with
  | nil => simp [liveInQTree]
  | cons x xs ih =>
      simp only [liveInQTree, List.filter_cons]
      by_cases hx : x.root.2 ∈ idQTreeSubIds u
      · have hv := hsub _ hx
        simp only [decide_eq_true hx, decide_eq_true hv, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ ih
      · by_cases hv : x.root.2 ∈ idQTreeSubIds v
        · simp only [decide_eq_false hx, decide_eq_true hv, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          exact Nat.le_trans ih (Nat.le_succ _)
        · simp only [decide_eq_false hx, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
          exact ih

private theorem liveInQTree_disjoint_add {α : Type} (l r u : QDerivTree (α × Nat))
    (hdisj : ∀ x ∈ idQTreeSubIds l, x ∉ idQTreeSubIds r)
    (hsubL : ∀ x ∈ idQTreeSubIds l, x ∈ idQTreeSubIds u)
    (hsubR : ∀ x ∈ idQTreeSubIds r, x ∈ idQTreeSubIds u) :
    ∀ f : List (QDerivTree (α × Nat)), liveInQTree l f + liveInQTree r f ≤ liveInQTree u f
  | [] => by simp [liveInQTree]
  | x :: xs => by
      have ih := liveInQTree_disjoint_add l r u hdisj hsubL hsubR xs
      simp only [liveInQTree, List.filter_cons] at ih ⊢
      by_cases hl : x.root.2 ∈ idQTreeSubIds l <;> by_cases hr : x.root.2 ∈ idQTreeSubIds r
      · exact absurd hr (hdisj _ hl)
      · have hu := hsubL _ hl
        simp only [decide_eq_true hl, decide_eq_false hr, decide_eq_true hu, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        omega
      · have hu := hsubR _ hr
        simp only [decide_eq_false hl, decide_eq_true hr, decide_eq_true hu, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]
        omega
      · by_cases hu : x.root.2 ∈ idQTreeSubIds u
        · simp only [decide_eq_false hl, decide_eq_false hr, decide_eq_true hu, Bool.false_eq_true,
            ↓reduceIte, List.length_cons]
          omega
        · simp only [decide_eq_false hl, decide_eq_false hr, decide_eq_false hu, Bool.false_eq_true,
            ↓reduceIte]
          omega

private theorem qStrahler_le_max_liveIn {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (ss : List (TreeQBBStep α))
    (hv : treeQBBValid isLeaf isUnary isBinary [] ss = true) :
    ∀ (u : QDerivTree (α × Nat)) (cu : Nat), cu ≤ ss.length → u ∈ qForestState ss cu → QCreatedSpec ss u →
      ∃ t ≤ cu, qStrahlerRank u ≤ liveInQTree u (qForestState ss t)
  | .leaf (_, uid), cu, _, hu, _ =>
      ⟨cu, Nat.le_refl cu, liveInQTree_pos_of_mem hu⟩
  | .unary (z, uid) ch, cu, hcu, hu, hcr => by
      have hspec := qForestState_spec isLeaf isUnary isBinary ss hv cu hcu
      have huid : 1 ≤ uid ∧ uid ≤ cu :=
        hspec.2.2.1 _ hu uid (mem_idQTreeSubIds_root (.unary (z, uid) ch))
      rcases hcr with ⟨_, _, hchMem, hchSpec⟩
      obtain ⟨t, ht, hbound⟩ :=
        qStrahler_le_max_liveIn isLeaf isUnary isBinary ss hv ch (uid - 1) (by omega) hchMem hchSpec
      refine ⟨t, by omega, Nat.le_trans hbound ?_⟩
      exact liveInQTree_mono_subIds (fun x hx => by
        simp only [idQTreeSubIds, List.mem_cons]; exact Or.inr hx) _
  | .binary (z, uid) l r, cu, hcu, hu, hcr => by
      have hspec := qForestState_spec isLeaf isUnary isBinary ss hv cu hcu
      have huid : 1 ≤ uid ∧ uid ≤ cu :=
        hspec.2.2.1 _ hu uid (mem_idQTreeSubIds_root (.binary (z, uid) l r))
      have hndU : (idQTreeSubIds (.binary (z, uid) l r)).Nodup :=
        (list_sublist_flatMap_of_mem idQTreeSubIds hu).nodup hspec.2.2.2
      simp only [idQTreeSubIds, List.nodup_cons, List.nodup_append] at hndU
      have hdisj : ∀ x ∈ idQTreeSubIds l, x ∉ idQTreeSubIds r :=
        fun x hx hrx => hndU.2.2.2 x hx x hrx rfl
      have hsubL : ∀ x ∈ idQTreeSubIds l, x ∈ idQTreeSubIds (.binary (z, uid) l r) :=
        fun x hx => by simp only [idQTreeSubIds, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hx)
      have hsubR : ∀ x ∈ idQTreeSubIds r, x ∈ idQTreeSubIds (.binary (z, uid) l r) :=
        fun x hx => by simp only [idQTreeSubIds, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hx)
      rcases hcr with ⟨_, _, hlMem, hrMem, hlSpec, hrSpec⟩
      obtain ⟨tL, htL, hlB⟩ :=
        qStrahler_le_max_liveIn isLeaf isUnary isBinary ss hv l (uid - 1) (by omega) hlMem hlSpec
      obtain ⟨tR, htR, hrB⟩ :=
        qStrahler_le_max_liveIn isLeaf isUnary isBinary ss hv r (uid - 1) (by omega) hrMem hrSpec
      have hltRank := Nat.lt_trichotomy (qStrahlerRank l) (qStrahlerRank r)
      rcases hltRank with hLR | hEq | hRL
      · refine ⟨tR, by omega, ?_⟩
        have hstr : qStrahlerRank (.binary (z, uid) l r) = qStrahlerRank r := by
          simp only [qStrahlerRank, Nat.ne_of_lt hLR, ↓reduceIte, Nat.max_eq_right (Nat.le_of_lt hLR)]
        rw [hstr]
        exact Nat.le_trans hrB (liveInQTree_mono_subIds hsubR _)
      · have hstr : qStrahlerRank (.binary (z, uid) l r) = qStrahlerRank l + 1 := by
          simp only [qStrahlerRank, hEq, ↓reduceIte]
        obtain ⟨eL, heL, _, hzL, hallL⟩ := qFirst_entry_download isLeaf isUnary isBinary ss hv
          (uid - 1) (by omega) l hlMem (uid - 1) (Nat.le_refl _) (liveInQTree_pos_of_mem hlMem)
        obtain ⟨eR, heR, _, hzR, hallR⟩ := qFirst_entry_download isLeaf isUnary isBinary ss hv
          (uid - 1) (by omega) r hrMem (uid - 1) (Nat.le_refl _) (liveInQTree_pos_of_mem hrMem)
        have hetL : eL < tL := by
          by_contra hle
          have hposL : 1 ≤ liveInQTree l (qForestState ss tL) :=
            Nat.le_trans (qStrahlerRank_pos l) hlB
          have := liveInQTree_ge_one_mono isLeaf isUnary isBinary ss hv
            (uid - 1) (by omega) l hlMem tL eL (by omega) (by omega) hposL
          omega
        have hetR : eR < tR := by
          by_contra hle
          have hposR : 1 ≤ liveInQTree r (qForestState ss tR) :=
            Nat.le_trans (qStrahlerRank_pos r) hrB
          have := liveInQTree_ge_one_mono isLeaf isUnary isBinary ss hv
            (uid - 1) (by omega) r hrMem tR eR (by omega) (by omega) hposR
          omega
        by_cases horder : eL ≤ eR
        · have hlPosTR : 1 ≤ liveInQTree l (qForestState ss tR) :=
            hallL tR (by omega) htR
          have hsum := liveInQTree_disjoint_add l r (.binary (z, uid) l r) hdisj hsubL hsubR
            (qForestState ss tR)
          refine ⟨tR, by omega, ?_⟩
          rw [hstr]; omega
        · have hrPosTL : 1 ≤ liveInQTree r (qForestState ss tL) :=
            hallR tL (by omega) htL
          have hsum := liveInQTree_disjoint_add l r (.binary (z, uid) l r) hdisj hsubL hsubR
            (qForestState ss tL)
          refine ⟨tL, by omega, ?_⟩
          rw [hstr]; omega
      · refine ⟨tL, by omega, ?_⟩
        have hstr : qStrahlerRank (.binary (z, uid) l r) = qStrahlerRank l := by
          simp only [qStrahlerRank, Nat.ne_of_gt hRL, ↓reduceIte, Nat.max_eq_left (Nat.le_of_lt hRL)]
        rw [hstr]
        exact Nat.le_trans hlB (liveInQTree_mono_subIds hsubL _)

private theorem treeQBBTrace_length_le_formulaSpace {α : Type} {isLeaf : α → Bool}
    {isUnary : α → α → Bool} {isBinary : α → α → α → Bool} {goal : α}
    (D : TreeQBBDeriv isLeaf isUnary isBinary goal) {m : List α}
    (hm : m ∈ treeQBBTrace [] D.steps) : m.length ≤ D.formulaSpace :=
  mem_le_foldl_max_qbb List.length hm 0

/-- **Generalized Horton–Strahler Space Lower Bound for Consumptive QBF Tree Machines:**
every valid `TreeQBBDeriv` reaching `goal` realizes an explicit `QDerivTree` deriving `goal`
with `qStrahlerRank t ≤ D.formulaSpace`. -/
theorem qStrahler_lower_bound_treeQBB {α : Type} {isLeaf : α → Bool} {isUnary : α → α → Bool}
    {isBinary : α → α → α → Bool} {goal : α}
    (D : TreeQBBDeriv isLeaf isUnary isBinary goal) :
    ∃ t : QDerivTree α, t.isValid isLeaf isUnary isBinary = true ∧
      t.root = goal ∧ qStrahlerRank t ≤ D.formulaSpace := by
  have hspec := qForestState_spec isLeaf isUnary isBinary D.steps D.valid
    D.steps.length (Nat.le_refl _)
  have hmem : goal ∈ (qForestState D.steps D.steps.length).map (fun t => t.root.1) := by
    rw [hspec.1, List.take_length]; exact D.derives_goal
  obtain ⟨w, hwMem, hroot⟩ := List.mem_map.mp hmem
  have hwSpec := qForest_created isLeaf isUnary isBinary D.steps D.valid
    D.steps.length (Nat.le_refl _) w hwMem
  obtain ⟨t, ht, hstr⟩ := qStrahler_le_max_liveIn isLeaf isUnary isBinary D.steps D.valid
    w D.steps.length (Nat.le_refl _) hwMem hwSpec
  have hspecT := qForestState_spec isLeaf isUnary isBinary D.steps D.valid t ht
  have htrMem : treeQBBRun [] (D.steps.take t) ∈ treeQBBTrace [] D.steps :=
    treeQBBRun_take_mem_trace [] D.steps t ht
  have hlenB : (qForestState D.steps t).length ≤ D.formulaSpace := by
    have h1 := treeQBBTrace_length_le_formulaSpace D htrMem
    rw [← hspecT.1, List.length_map] at h1
    exact h1
  have hliveB : liveInQTree w (qForestState D.steps t) ≤ (qForestState D.steps t).length :=
    liveInQTree_le_length w _
  refine ⟨w.map Prod.fst, hspec.2.1 w hwMem, ?_, ?_⟩
  · simpa [QDerivTree.map_root] using hroot
  · rw [qStrahlerRank_map]; exact Nat.le_trans hstr (Nat.le_trans hliveB hlenB)

/-- **Exact Strahler Characterization of Tree-Like QBF Blackboard Space:**
deriving `goal` with Strahler rank `≤ S` is equivalent to deriving `goal` on a consumptive
tree-like QBF blackboard machine with `formulaSpace ≤ S`. -/
theorem treeLike_qbf_space_eq_strahler {α : Type} (isLeaf : α → Bool) (isUnary : α → α → Bool)
    (isBinary : α → α → α → Bool) (goal : α) (S : Nat) :
    (∃ t : QDerivTree α, t.isValid isLeaf isUnary isBinary = true ∧ t.root = goal ∧ qStrahlerRank t ≤ S) ↔
    (∃ D : TreeQBBDeriv isLeaf isUnary isBinary goal, D.formulaSpace ≤ S) := by
  constructor
  · rintro ⟨t, htVal, htRoot, htStr⟩
    have hspec := scheduleQTree_spec isLeaf isUnary isBinary t [] htVal
    simp only [List.length_nil] at hspec
    refine ⟨⟨scheduleQTree 0 t, hspec.1, by rw [hspec.2.1, htRoot]; exact List.mem_singleton.mpr rfl⟩, ?_⟩
    dsimp only [TreeQBBDeriv.formulaSpace]
    exact foldl_max_le_qbb List.length _ 0 S (Nat.zero_le S) fun m hm => by
      have hmLen := hspec.2.2 m hm
      simp only [List.length_nil, Nat.zero_add] at hmLen
      exact Nat.le_trans hmLen htStr
  · rintro ⟨D, hDS⟩
    obtain ⟨t, htVal, htRoot, htStr⟩ := qStrahler_lower_bound_treeQBB D
    exact ⟨t, htVal, htRoot, Nat.le_trans htStr hDS⟩

/-- Rule metadata tagging each vertex of a tree-like `Q-Res` derivation. -/
inductive TreeQResRule where
  | axiomClause
  | univRed (u : Nat)
  | resolve (piv : Nat)
  deriving DecidableEq, Repr

/-- Node payload `(clause, rule)` in a tree-like `Q-Res` derivation tree. -/
abbrev TreeQResVal := QClause × TreeQResRule

/-- Leaf validity predicate for `Tree-Q-Res` (`c ∈ Φ.matrix` and `isNonTaut c`). -/
def isLeafQRes (Φ : PCNF) (v : TreeQResVal) : Bool :=
  (v.2 == .axiomClause) && decide (v.1 ∈ Φ.matrix) && isNonTaut v.1

/-- Unary reduction validity predicate for `Tree-Q-Res`. -/
def isUnaryQRes (Φ : PCNF) (ch parent : TreeQResVal) : Bool :=
  match parent.2 with
  | .univRed u =>
      decide (parent.1 = univReduceClause u ch.1) &&
      (quantOf Φ.qprefix u == some .univ) &&
      ch.1.all (fun l => !(quantOf Φ.qprefix l.var == some .exist) ||
        decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) &&
      isNonTaut parent.1
  | _ => false

/-- Binary resolution validity predicate for `Tree-Q-Res` on existential pivot `piv`. -/
def isBinaryQRes (Φ : PCNF) (l r parent : TreeQResVal) : Bool :=
  match parent.2 with
  | .resolve piv =>
      decide (parent.1 = exactQResolvent l.1 r.1 piv) &&
      (quantOf Φ.qprefix piv == some .exist) &&
      decide (({ var := piv, sign := true } : QLit) ∈ l.1) &&
      decide (({ var := piv, sign := false } : QLit) ∈ r.1) &&
      isNonTaut parent.1
  | _ => false

/-- Explicit tree-like `Q-Res` refutation of `Φ` as a valid unary–binary derivation tree
reaching the empty clause `[]`. -/
structure TreeQResProof (Φ : PCNF) where
  tree : QDerivTree TreeQResVal
  valid : tree.isValid (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) = true
  concl : tree.root.1 = []

/-- Generalized Horton–Strahler register space of a `TreeQResProof`. -/
def TreeQResProof.strahlerSpace {Φ : PCNF} (π : TreeQResProof Φ) : Nat :=
  qStrahlerRank π.tree

/-- Total tree node size of a `TreeQResProof`. -/
def TreeQResProof.nodeSize {Φ : PCNF} (π : TreeQResProof Φ) : Nat :=
  π.tree.nodeCount

/-- Leaf count of a `TreeQResProof`. -/
def TreeQResProof.leaves {Φ : PCNF} (π : TreeQResProof Φ) : Nat :=
  π.tree.leaves

/-- Consumptive blackboard representation of a tree-like `Q-Res` refutation. -/
structure TreeQResBBProof (Φ : PCNF) where
  rootRule : TreeQResRule
  deriv : TreeQBBDeriv (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) ([], rootRule)

/-- Active clause-slot space of a consumptive `TreeQResBBProof`. -/
def TreeQResBBProof.slotSpace {Φ : PCNF} (π : TreeQResBBProof Φ) : Nat :=
  π.deriv.formulaSpace

/-- Step count (time) of a consumptive `TreeQResBBProof`. -/
def TreeQResBBProof.length {Φ : PCNF} (π : TreeQResBBProof Φ) : Nat :=
  π.deriv.stepTime

private theorem scheduleQTree_length_eq {α : Type} :
    ∀ (t : QDerivTree α) (n : Nat), (scheduleQTree n t).length = t.nodeCount
  | .leaf _, _ => rfl
  | .unary v c, n => by
      simp [scheduleQTree, QDerivTree.nodeCount, scheduleQTree_length_eq c n, Nat.add_comm]
  | .binary v l r, n => by
      dsimp only [scheduleQTree, QDerivTree.nodeCount]
      split <;> simp [scheduleQTree_length_eq l, scheduleQTree_length_eq r] <;> omega

/-- Compile any `TreeQResProof Φ` into a consumptive `TreeQResBBProof Φ` with
`slotSpace ≤ π.strahlerSpace` and `length = π.nodeSize`. -/
def TreeQResProof.toTreeQResBB {Φ : PCNF} (π : TreeQResProof Φ) : TreeQResBBProof Φ where
  rootRule := π.tree.root.2
  deriv := {
    steps := scheduleQTree 0 π.tree
    valid := (scheduleQTree_spec (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) π.tree [] π.valid).1
    derives_goal := by
      have hrun := (scheduleQTree_spec (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) π.tree [] π.valid).2.1
      simp only [List.length_nil] at hrun
      have hrt : π.tree.root = ([], π.tree.root.2) := Prod.ext π.concl rfl
      rw [hrun, hrt]; exact List.mem_singleton.mpr rfl
  }

/-- `TreeQResProof.toTreeQResBB` achieves slot space at most `π.strahlerSpace` and exact node time. -/
theorem treeQRes_to_treeQResBB_spec {Φ : PCNF} (π : TreeQResProof Φ) :
    π.toTreeQResBB.slotSpace ≤ π.strahlerSpace ∧
    π.toTreeQResBB.length = π.nodeSize := by
  have hspec := scheduleQTree_spec (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) π.tree [] π.valid
  refine ⟨foldl_max_le_qbb List.length _ 0 _ (Nat.zero_le _) (fun m hm => ?_), scheduleQTree_length_eq π.tree 0⟩
  have hlen := hspec.2.2 m hm
  dsimp only [TreeQResProof.strahlerSpace]
  simp only [List.length_nil, Nat.zero_add] at hlen
  exact hlen

/-- Extract a tree-like `TreeQResProof Φ` from any `TreeQResBBProof Φ` with
`strahlerSpace ≤ π.slotSpace`. -/
theorem treeQResBB_to_treeQRes {Φ : PCNF} (π : TreeQResBBProof Φ) :
    ∃ π' : TreeQResProof Φ, π'.strahlerSpace ≤ π.slotSpace := by
  obtain ⟨t, htVal, htRoot, htStr⟩ := qStrahler_lower_bound_treeQBB π.deriv
  exact ⟨⟨t, htVal, congrArg Prod.fst htRoot⟩, htStr⟩

/-- **Exact Equivalence Between Tree-Like `Q-Res` Blackboard Slot Space and Strahler Rank:** -/
theorem treeQRes_space_eq_strahler (Φ : PCNF) (S : Nat) :
    (∃ π : TreeQResProof Φ, π.strahlerSpace ≤ S) ↔
    (∃ π : TreeQResBBProof Φ, π.slotSpace ≤ S) := by
  constructor
  · rintro ⟨π, hS⟩
    exact ⟨π.toTreeQResBB, Nat.le_trans (treeQRes_to_treeQResBB_spec π).1 hS⟩
  · rintro ⟨π, hS⟩
    obtain ⟨π', hstr⟩ := treeQResBB_to_treeQRes π
    exact ⟨π', Nat.le_trans hstr hS⟩

private theorem filter_range_ne_nodup (n idx : Nat) :
    ((List.range n).filter (fun k => decide (k ≠ idx))).Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem map_getD_listRemoveIdx_q {α β : Type} (f : α → β) :
    ∀ (i : Nat) (xs : List α), (listRemoveIdx i xs).map f = listRemoveIdx i (xs.map f)
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, x :: xs => by
      simp [listRemoveIdx, map_getD_listRemoveIdx_q f i xs]

private theorem listRemoveIdx_append_left_q {α : Type} :
    ∀ (i : Nat) (xs ys : List α), i < xs.length → listRemoveIdx i (xs ++ ys) = listRemoveIdx i xs ++ ys
  | _, [], _, hi => nomatch hi
  | 0, _ :: _, _, _ => rfl
  | i + 1, x :: xs, ys, hi => by
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp [listRemoveIdx, listRemoveIdx_append_left_q i xs ys hi']

private theorem map_getD_range_id {α : Type} :
    ∀ (xs : List α) (d : α), (List.range xs.length).map (fun k => xs.getD k d) = xs
  | [], _ => rfl
  | x :: xs, d => by
      have ih := map_getD_range_id xs d
      have hsucc : (List.range (x :: xs).length).map (fun k => (x :: xs).getD k d) =
          x :: (List.range xs.length).map (fun k => xs.getD k d) := by
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [hsucc, ih]

private theorem filter_range_map_eq_listRemoveIdx {α : Type} :
    ∀ (xs : List α) (i : Nat) (d : α), i < xs.length →
      ((List.range xs.length).filter (fun k => decide (k ≠ i))).map (fun k => xs.getD k d) =
      listRemoveIdx i xs
  | [], _, _, hi => nomatch hi
  | x :: xs, 0, d, _ => by
      have hfilt : (List.range (x :: xs).length).filter (fun k => decide (k ≠ 0)) =
          (List.range xs.length).map Nat.succ := by
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, show decide (0 ≠ 0) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map]
        have hself : (List.range xs.length).filter ((fun k => decide (k ≠ 0)) ∘ Nat.succ) =
            List.range xs.length := List.filter_eq_self.mpr (fun k _ => by simp)
        rw [hself]
      rw [hfilt, List.map_map]
      exact map_getD_range_id xs d
  | x :: xs, i + 1, d, hi => by
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have ih := filter_range_map_eq_listRemoveIdx xs i d hi'
      have hfilt : (List.range (x :: xs).length).filter (fun k => decide (k ≠ i + 1)) =
          0 :: ((List.range xs.length).filter (fun k => decide (k ≠ i))).map Nat.succ := by
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, show decide (0 ≠ i + 1) = true by simp]
        simp only [↓reduceIte, List.filter_map]
        have hpred : (fun k => decide (k ≠ i + 1)) ∘ Nat.succ = (fun k => decide (k ≠ i)) :=
          funext (fun k => by simp)
        rw [hpred]
      rw [hfilt, List.map_cons, List.map_map]
      exact congrArg (x :: ·) ih

private def treeQBBStepToQRes (n : Nat) : TreeQBBStep TreeQResVal → List QResSpaceStep
  | .download (c, _) => [.download c]
  | .drop idx => [.erase ((List.range n).filter (fun k => decide (k ≠ idx)))]
  | .unary idx (_, .univRed u) =>
      [.univRed u idx, .erase ((List.range (n + 1)).filter (fun k => decide (k ≠ idx)))]
  | .unary _ _ => []
  | .binary i j (_, .resolve piv) =>
      if i < j then
        [.resolve piv i j, .erase ((List.range (n + 1)).filter (fun k => decide (k ≠ j))),
         .erase ((List.range n).filter (fun k => decide (k ≠ i)))]
      else
        [.resolve piv i j, .erase ((List.range (n + 1)).filter (fun k => decide (k ≠ i))),
         .erase ((List.range n).filter (fun k => decide (k ≠ j)))]
  | .binary _ _ _ => []

private def treeQBBListToQRes (cfgT : List TreeQResVal) :
    List (TreeQBBStep TreeQResVal) → List QResSpaceStep
  | [] => []
  | s :: ss => treeQBBStepToQRes cfgT.length s ++ treeQBBListToQRes (s.next cfgT) ss

private theorem treeQBBListToQRes_spec (Φ : PCNF) (B : Nat) :
    ∀ (ss : List (TreeQBBStep TreeQResVal)) (cfgT : List TreeQResVal),
      treeQBBValid (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) cfgT ss = true →
      (∀ m ∈ treeQBBTrace cfgT ss, m.length ≤ B) →
      let qss := treeQBBListToQRes cfgT ss
      let cfgQ := cfgT.map Prod.fst
      qResSpaceValid false Φ cfgQ qss = true ∧
      qResSpaceRun cfgQ qss = (treeQBBRun cfgT ss).map Prod.fst ∧
      (∀ c ∈ qResSpaceTrace cfgQ qss, c.length ≤ B + 1) ∧
      qss.length ≤ 3 * ss.length
  | [], cfgT, _, htr => by
      have hlen : cfgT.length ≤ B := htr cfgT (by simp [treeQBBTrace])
      refine ⟨rfl, rfl, fun c hc => ?_, by simp [treeQBBListToQRes]⟩
      simp only [treeQBBListToQRes, qResSpaceTrace, List.mem_singleton] at hc
      subst hc; simp; omega
  | s :: ss, cfgT, hv, htr => by
      simp only [treeQBBValid, Bool.and_eq_true] at hv
      have hcfgLen : cfgT.length ≤ B := htr cfgT (by simp [treeQBBTrace])
      have htrRest : ∀ m ∈ treeQBBTrace (s.next cfgT) ss, m.length ≤ B :=
        fun m hm => htr m (by simp only [treeQBBTrace, List.mem_cons]; exact Or.inr hm)
      have hnextLen : (s.next cfgT).length ≤ B := by
        apply htrRest (s.next cfgT)
        cases ss <;> simp [treeQBBTrace]
      have ih := treeQBBListToQRes_spec Φ B ss (s.next cfgT) hv.2 htrRest
      let q1 := treeQBBStepToQRes cfgT.length s
      let q2 := treeQBBListToQRes (s.next cfgT) ss
      let cfgQ := cfgT.map Prod.fst
      have hstep : qResSpaceValid false Φ cfgQ q1 = true ∧ qResSpaceRun cfgQ q1 = (s.next cfgT).map Prod.fst ∧
          (∀ c ∈ qResSpaceTrace cfgQ q1, c.length ≤ B + 1) ∧
          q1.length ≤ 3 := by
        cases s with
        | download v =>
            rcases v with ⟨c, rule⟩
            have hv1 := hv.1
            simp only [TreeQBBStep.isValid, isLeafQRes, Bool.and_eq_true] at hv1
            refine ⟨by simp [q1, treeQBBStepToQRes, qResSpaceValid, QResSpaceStep.isValid, hv1.1.2, hv1.2],
              by simp [q1, treeQBBStepToQRes, qResSpaceRun, QResSpaceStep.next, TreeQBBStep.next, cfgQ],
              fun c' hc' => ?_, by simp [q1, treeQBBStepToQRes]⟩
            simp only [q1, treeQBBStepToQRes, qResSpaceTrace, QResSpaceStep.next, List.mem_cons,
              List.not_mem_nil, or_false] at hc'
            rcases hc' with rfl | rfl <;> simp [cfgQ] <;> omega
        | drop idx =>
            have hi : idx < cfgT.length := by simpa [TreeQBBStep.isValid] using hv.1
            have hiQ : idx < cfgQ.length := by simp [cfgQ, hi]
            let keep := (List.range cfgT.length).filter (fun k => decide (k ≠ idx))
            have hkeepAll : keep.all (fun k => decide (k < cfgQ.length)) = true := by
              apply List.all_eq_true.mpr; intro k hk
              simp only [keep, List.mem_filter, List.mem_range] at hk
              exact decide_eq_true (by simp [cfgQ, hk.1])
            have hsVal : (QResSpaceStep.erase keep).isValid false Φ cfgQ = true := by
              dsimp only [QResSpaceStep.isValid]
              exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (filter_range_ne_nodup _ _), hkeepAll⟩
            have hnext : (QResSpaceStep.erase keep).next cfgQ = (listRemoveIdx idx cfgT).map Prod.fst := by
              dsimp only [QResSpaceStep.next, keep]
              rw [show cfgT.length = cfgQ.length from (List.length_map _).symm,
                filter_range_map_eq_listRemoveIdx cfgQ idx [] hiQ,
                map_getD_listRemoveIdx_q]
            refine ⟨(by
                dsimp only [q1, treeQBBStepToQRes, qResSpaceValid]
                exact Bool.and_eq_true_iff.mpr ⟨hsVal, rfl⟩),
              (by
                dsimp only [q1, treeQBBStepToQRes, qResSpaceRun, TreeQBBStep.next]
                dsimp only [keep] at hnext; exact hnext),
              fun c' hc' => ?_, (by simp [q1, treeQBBStepToQRes])⟩
            dsimp only [keep] at hnext
            simp only [q1, treeQBBStepToQRes, qResSpaceTrace, hnext, List.mem_cons, List.not_mem_nil, or_false] at hc'
            rcases hc' with rfl | rfl
            · dsimp only [cfgQ]; rw [List.length_map]; omega
            · dsimp only [TreeQBBStep.next] at hnextLen; rw [List.length_map]; omega
        | unary idx v =>
            rcases v with ⟨c, rule⟩
            have hv1 := hv.1
            dsimp only [TreeQBBStep.isValid] at hv1
            split at hv1
            case isFalse => cases hv1
            case isTrue hi =>
              have hiQ : idx < cfgQ.length := by simp [cfgQ, hi]
              cases rule with
              | axiomClause => simp [isUnaryQRes] at hv1
              | resolve _ => simp [isUnaryQRes] at hv1
              | univRed u =>
                  simp only [isUnaryQRes, Bool.and_eq_true, decide_eq_true_eq] at hv1
                  rcases hv1 with ⟨⟨⟨hcEq, huQ⟩, hall⟩, hnt⟩
                  have hgetQ : cfgQ[idx]? = some (cfgT[idx]'hi).1 := by simp [cfgQ, List.getElem?_eq_getElem hi]
                  have hgetD : cfgQ.getD idx [] = (cfgT[idx]'hi).1 := by
                    rw [List.getD_eq_getElem?_getD, hgetQ, Option.getD_some]
                  have hs1Val : (QResSpaceStep.univRed u idx).isValid false Φ cfgQ = true := by
                    simp [QResSpaceStep.isValid, hgetQ, huQ, hall, ← hcEq, hnt]
                  let cfgQ1 := cfgQ ++ [c]
                  have hnext1 : (QResSpaceStep.univRed u idx).next cfgQ = cfgQ1 := by
                    dsimp only [QResSpaceStep.next]; rw [hgetD, ← hcEq]
                  let keep := (List.range (cfgT.length + 1)).filter (fun k => decide (k ≠ idx))
                  have hkeepAll : keep.all (fun k => decide (k < cfgQ1.length)) = true := by
                    apply List.all_eq_true.mpr; intro k hk
                    simp only [keep, List.mem_filter, List.mem_range] at hk
                    exact decide_eq_true (by simp [cfgQ1, cfgQ, hk.1])
                  have hs2Val : (QResSpaceStep.erase keep).isValid false Φ cfgQ1 = true := by
                    dsimp only [QResSpaceStep.isValid]
                    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (filter_range_ne_nodup _ _), hkeepAll⟩
                  have hlen1 : cfgT.length + 1 = cfgQ1.length := by simp [cfgQ1, cfgQ]
                  have hi1 : idx < cfgQ1.length := by rw [← hlen1]; omega
                  have hnext2 : (QResSpaceStep.erase keep).next cfgQ1 =
                      (listRemoveIdx idx cfgT ++ [(c, TreeQResRule.univRed u)]).map Prod.fst := by
                    dsimp only [QResSpaceStep.next, keep]
                    rw [hlen1, filter_range_map_eq_listRemoveIdx cfgQ1 idx [] hi1]
                    dsimp only [cfgQ1]
                    rw [listRemoveIdx_append_left_q idx cfgQ [c] hiQ, List.map_append, map_getD_listRemoveIdx_q]
                    rfl
                  refine ⟨(by dsimp only [q1, treeQBBStepToQRes, qResSpaceValid]
                              dsimp only [keep] at hs2Val hnext2
                              rw [hs1Val, hnext1, hs2Val]; rfl),
                    (by dsimp only [q1, treeQBBStepToQRes, qResSpaceRun]; rw [hnext1, hnext2]; rfl),
                    fun c' hc' => ?_, (by simp [q1, treeQBBStepToQRes])⟩
                  dsimp only [keep] at hnext2
                  simp only [q1, treeQBBStepToQRes, qResSpaceTrace, hnext1, hnext2, List.mem_cons,
                    List.not_mem_nil, or_false] at hc'
                  rcases hc' with rfl | rfl | rfl
                  · dsimp only [cfgQ]; rw [List.length_map]; omega
                  · dsimp only [cfgQ1, cfgQ]; rw [List.length_append, List.length_map, List.length_singleton]; omega
                  · dsimp only [TreeQBBStep.next] at hnextLen; rw [List.length_map]; omega
        | binary i j v =>
            rcases v with ⟨c, rule⟩
            have hv1 := hv.1
            dsimp only [TreeQBBStep.isValid] at hv1
            split at hv1
            case isFalse => cases hv1
            case isTrue hbd =>
              rcases hbd with ⟨hi, hj, hne⟩
              have hiQ : i < cfgQ.length := by simp [cfgQ, hi]
              have hjQ : j < cfgQ.length := by simp [cfgQ, hj]
              cases rule with
              | axiomClause => simp [isBinaryQRes] at hv1
              | univRed _ => simp [isBinaryQRes] at hv1
              | resolve piv =>
                  simp only [isBinaryQRes, Bool.and_eq_true, decide_eq_true_eq] at hv1
                  rcases hv1 with ⟨⟨⟨⟨hcEq, hpiv⟩, hL⟩, hR⟩, hnt⟩
                  have hgetQL : cfgQ[i]? = some (cfgT[i]'hi).1 := by simp [cfgQ, List.getElem?_eq_getElem hi]
                  have hgetQR : cfgQ[j]? = some (cfgT[j]'hj).1 := by simp [cfgQ, List.getElem?_eq_getElem hj]
                  have hgetDL : cfgQ.getD i [] = (cfgT[i]'hi).1 := by
                    rw [List.getD_eq_getElem?_getD, hgetQL, Option.getD_some]
                  have hgetDR : cfgQ.getD j [] = (cfgT[j]'hj).1 := by
                    rw [List.getD_eq_getElem?_getD, hgetQR, Option.getD_some]
                  have hs1Val : (QResSpaceStep.resolve piv i j).isValid false Φ cfgQ = true := by
                    simp [QResSpaceStep.isValid, hgetQL, hgetQR, hpiv, hL, hR, ← hcEq, hnt]
                  let cfgQ1 := cfgQ ++ [c]
                  have hnext1 : (QResSpaceStep.resolve piv i j).next cfgQ = cfgQ1 := by
                    dsimp only [QResSpaceStep.next]; rw [hgetDL, hgetDR, ← hcEq]
                  have hlen1 : cfgT.length + 1 = cfgQ1.length := by simp [cfgQ1, cfgQ]
                  have hstepPair : ∀ (a b : Nat) (ha : a < cfgT.length) (hb : b < cfgT.length)
                      (_ : a < b),
                      let rem1 := listRemoveIdx b cfgQ ++ [c]
                      let rem2 := listRemoveIdx a (listRemoveIdx b cfgQ) ++ [c]
                      let s2 := QResSpaceStep.erase ((List.range (cfgT.length + 1)).filter (fun k => decide (k ≠ b)))
                      let s3 := QResSpaceStep.erase ((List.range cfgT.length).filter (fun k => decide (k ≠ a)))
                      s2.isValid false Φ cfgQ1 = true ∧
                      s2.next cfgQ1 = rem1 ∧
                      s3.isValid false Φ rem1 = true ∧
                      s3.next rem1 = rem2 ∧
                      rem1.length = cfgT.length ∧
                      rem2.length ≤ B + 1 := by
                    intro a b ha hb hab rem1 rem2 s2 s3
                    have haQ : a < cfgQ.length := by simp [cfgQ, ha]
                    have hbQ : b < cfgQ.length := by simp [cfgQ, hb]
                    have hb1 : b < cfgQ1.length := by rw [← hlen1]; omega
                    have hs2All : ((List.range (cfgT.length + 1)).filter (fun k => decide (k ≠ b))).all
                        (fun k => decide (k < cfgQ1.length)) = true := by
                      apply List.all_eq_true.mpr; intro k hk
                      simp only [List.mem_filter, List.mem_range] at hk
                      exact decide_eq_true (by simp [cfgQ1, cfgQ, hk.1])
                    have hn2 : s2.next cfgQ1 = rem1 := by
                      dsimp only [s2, QResSpaceStep.next]
                      rw [hlen1, filter_range_map_eq_listRemoveIdx cfgQ1 b [] hb1]
                      dsimp only [cfgQ1, rem1]
                      rw [listRemoveIdx_append_left_q b cfgQ [c] hbQ]
                    have hlenRem1 : rem1.length = cfgT.length := by
                      have := listRemoveIdx_length b cfgQ hbQ
                      dsimp only [rem1]; simp [cfgQ] at this ⊢; omega
                    have haRem1 : a < rem1.length := by rw [hlenRem1]; exact ha
                    have hs3All : ((List.range cfgT.length).filter (fun k => decide (k ≠ a))).all
                        (fun k => decide (k < rem1.length)) = true := by
                      apply List.all_eq_true.mpr; intro k hk
                      simp only [List.mem_filter, List.mem_range] at hk
                      exact decide_eq_true (by rw [hlenRem1]; exact hk.1)
                    have haSubLen : a < (listRemoveIdx b cfgQ).length := by
                      have := listRemoveIdx_length b cfgQ hbQ
                      dsimp only [cfgQ] at this ⊢; rw [List.length_map] at this; omega
                    have hn3 : s3.next rem1 = rem2 := by
                      dsimp only [s3, QResSpaceStep.next]
                      rw [← hlenRem1, filter_range_map_eq_listRemoveIdx rem1 a [] haRem1]
                      dsimp only [rem1, rem2]
                      rw [listRemoveIdx_append_left_q a (listRemoveIdx b cfgQ) [c] haSubLen]
                    refine ⟨(by dsimp only [s2, QResSpaceStep.isValid]
                                exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (filter_range_ne_nodup _ _), hs2All⟩),
                      hn2,
                      (by dsimp only [s3, QResSpaceStep.isValid]
                          exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (filter_range_ne_nodup _ _), hs3All⟩),
                      hn3, hlenRem1, ?_⟩
                    have hlenSub := listRemoveIdx_length a (listRemoveIdx b cfgQ) haSubLen
                    have hlenB := listRemoveIdx_length b cfgQ hbQ
                    dsimp only [rem2]
                    simp only [List.length_append, List.length_singleton]
                    dsimp only [cfgQ] at hlenSub hlenB ⊢
                    rw [List.length_map] at hlenB
                    omega
                  let a := if i < j then i else j
                  let b := if i < j then j else i
                  have hab : a < b := by dsimp only [a, b]; split <;> omega
                  have ha : a < cfgT.length := by dsimp only [a]; split <;> assumption
                  have hb : b < cfgT.length := by dsimp only [b]; split <;> assumption
                  obtain ⟨h2V, h2N, h3V, h3N, hl1, hl2⟩ := hstepPair a b ha hb hab
                  have hdrop : (listDropTwo i j cfgT ++ [(c, TreeQResRule.resolve piv)]).map Prod.fst =
                      listRemoveIdx a (listRemoveIdx b cfgQ) ++ [c] := by
                    dsimp only [a, b, listDropTwo, cfgQ]
                    split <;> simp [map_getD_listRemoveIdx_q]
                  have hq1eq : q1 = [.resolve piv i j,
                      .erase ((List.range (cfgT.length + 1)).filter (fun k => decide (k ≠ b))),
                      .erase ((List.range cfgT.length).filter (fun k => decide (k ≠ a)))] := by
                    dsimp only [q1, treeQBBStepToQRes, a, b]; split <;> rfl
                  refine ⟨(by rw [hq1eq]; dsimp only [qResSpaceValid]; rw [hs1Val, hnext1, h2V, h2N, h3V]; rfl),
                    (by rw [hq1eq]; dsimp only [qResSpaceRun]; rw [hnext1, h2N, h3N]
                        dsimp only [qResSpaceRun, TreeQBBStep.next]; exact hdrop.symm),
                    fun c' hc' => ?_, (by rw [hq1eq]; simp)⟩
                  rw [hq1eq] at hc'
                  simp only [qResSpaceTrace, hnext1, h2N, h3N, List.mem_cons, List.not_mem_nil, or_false] at hc'
                  rcases hc' with rfl | rfl | rfl | rfl
                  · dsimp only [cfgQ]; rw [List.length_map]; omega
                  · dsimp only [cfgQ1, cfgQ]; rw [List.length_append, List.length_map, List.length_singleton]; omega
                  · omega
                  · exact hl2
      have hrun1 : qResSpaceRun cfgQ q1 = (s.next cfgT).map Prod.fst := hstep.2.1
      refine ⟨(by dsimp only [treeQBBListToQRes]; rw [qResSpaceValid_append, hstep.1, hrun1]; exact ih.1),
        (by dsimp only [treeQBBListToQRes]; rw [qResSpaceRun_append, hrun1]; exact ih.2.1),
        fun c' hc' => ?_,
        (by dsimp only [treeQBBListToQRes]; dsimp only [q1, q2] at hstep ih; rw [List.length_append, List.length_cons]
            have := hstep.2.2.2; have := ih.2.2.2; omega)⟩
      dsimp only [treeQBBListToQRes] at hc'
      rcases mem_qResSpaceTrace_append cfgQ q1 q2 hc' with hc1 | hc2
      · exact hstep.2.2.1 c' hc1
      · rw [hrun1] at hc2; exact ih.2.2.1 c' hc2

/-- Compile any `TreeQResProof Φ` into a `QResSpaceProof Φ` via Strahler pebbling. -/
def TreeQResProof.toQResSpace {Φ : PCNF} (π : TreeQResProof Φ) : QResSpaceProof Φ where
  steps := treeQBBListToQRes [] (scheduleQTree 0 π.tree)
  valid := by
    have hsp := scheduleQTree_spec (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) π.tree [] π.valid
    simp only [List.length_nil] at hsp
    exact (treeQBBListToQRes_spec Φ (qStrahlerRank π.tree) (scheduleQTree 0 π.tree) [] hsp.1
      (fun m hm => by have := hsp.2.2 m hm; simp only [List.length_nil, Nat.zero_add] at this; exact this)).1
  derives_nil := by
    have hsp := scheduleQTree_spec (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) π.tree [] π.valid
    simp only [List.length_nil] at hsp
    have hcomp := treeQBBListToQRes_spec Φ (qStrahlerRank π.tree) (scheduleQTree 0 π.tree) [] hsp.1
      (fun m hm => by have := hsp.2.2 m hm; simp only [List.length_nil, Nat.zero_add] at this; exact this)
    dsimp only [List.map] at hcomp
    rw [hcomp.2.1, hsp.2.1]
    simp [π.concl]

/-- `TreeQResProof.toQResSpace` preserves Strahler clause space within `+ 1`, achieves the
logarithmic leaf-count clause-space bound `≤ Nat.log2 π.leaves + 2`, and runs in time
`≤ 3 * π.nodeSize`. -/
theorem treeQRes_to_qResSpace_spec {Φ : PCNF} (π : TreeQResProof Φ) :
    π.toQResSpace.clauseSpace ≤ π.strahlerSpace + 1 ∧
    π.toQResSpace.clauseSpace ≤ Nat.log2 π.leaves + 2 ∧
    π.toQResSpace.length ≤ 3 * π.nodeSize := by
  have hsp := scheduleQTree_spec (isLeafQRes Φ) (isUnaryQRes Φ) (isBinaryQRes Φ) π.tree [] π.valid
  have hcomp := treeQBBListToQRes_spec Φ (qStrahlerRank π.tree) (scheduleQTree 0 π.tree) [] hsp.1
    (fun m hm => by simpa using hsp.2.2 m hm)
  have hcs : π.toQResSpace.clauseSpace ≤ π.strahlerSpace + 1 := by
    dsimp only [TreeQResProof.toQResSpace, QResSpaceProof.clauseSpace]
    exact qResSpaceTraceClauseSpace_le [] _ (π.strahlerSpace + 1) (fun m hm =>
      Nat.le_trans (qCfgClauseSpace_le_length m) (hcomp.2.2.1 m hm))
  have hlog : π.strahlerSpace ≤ Nat.log2 π.leaves + 1 := qStrahlerRank_le_log_leaves π.tree
  have hlen : π.toQResSpace.length ≤ 3 * π.nodeSize := by
    dsimp only [TreeQResProof.toQResSpace, QResSpaceProof.length, TreeQResProof.nodeSize]
    have hsl := scheduleQTree_length_eq π.tree 0
    have := hcomp.2.2.2
    omega
  exact ⟨hcs, by omega, hlen⟩

/-- Soundness of tree-like `Tree-Q-Res`: every `TreeQResProof Φ` certifies `evalPCNF Φ = false`. -/
theorem treeQRes_sound {Φ : PCNF} (π : TreeQResProof Φ) : evalPCNF Φ = false :=
  qResSpace_sound π.toQResSpace



end PNP.QBFTreeStrahlerSpaceCore

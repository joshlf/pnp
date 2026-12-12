/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
/-!
# Multi-Output Layered Branching Programs, Dummy-Card Padding, & `Find1` Tradeoffs (`CC18`)
Formalizes Amit Chakrabarti & Yining Chen, *"Time-Space Tradeoffs for the Memory Game"*, Dartmouth CS
`TR2018-860`, `arXiv:1712.01330v2` (`https://arxiv.org/abs/1712.01330`, `https://doi.org/10.48550/arXiv.1712.01330`):
`MultiOutQBP` stage decomposition, `StageDT` deduplication/dummy-card padding (`X_tree ≤_st Y_r`),
`W(π)` injectivity, zero-black-box falling-factorial `Find1` tails, small-`S` threshold repair
`t := S + ⌈log₂ n⌉ + 3` (`∀ S ≥ 0`), and `Theorem 1` (`T = Ω(n² / (S + log₂ n + 1))`).
-/
set_option autoImplicit false
namespace PNP.CC18MultiOutputBPAndFind1Core
open scoped BigOperators
open Finset
open Nat (factorial descFactorial choose clog)
/-! ## Section 1: Multi-Output Layered Branching Programs & Stage Decomposition -/

/-- Layered `D`-way multi-output branching program over `N` coordinates with state space `St`. -/
structure MultiOutQBP (N : ℕ) (D Out St : Type*) where
  start : St
  query : ℕ → St → Fin N
  next : ℕ → St → D → St
  emitList : ℕ → St → D → List Out
namespace MultiOutQBP
variable {N : ℕ} {D Out St : Type*}
/-- Space bound `|St| ≤ 2 ^ S`, matching layered branching-program width `≤ 2 ^ S`. -/
def HasSpace [Fintype St] (_P : MultiOutQBP N D Out St) (S : ℕ) : Prop := Fintype.card St ≤ 2 ^ S
/-- State reached after running `k` layers starting at `(t₀, v)` on input `x`. -/
def runFrom (P : MultiOutQBP N D Out St) (t₀ : ℕ) (v : St) (x : Fin N → D) : ℕ → St
  | 0 => v | k + 1 => let st := P.runFrom t₀ v x k; P.next (t₀ + k) st (x (P.query (t₀ + k) st))
/-- State of `P` at layer `t` starting from `(0, P.start)`. -/
def run (P : MultiOutQBP N D Out St) (x : Fin N → D) (t : ℕ) : St := P.runFrom 0 P.start x t
/-- One-step shift linking `runFrom (t₀ + 1)` to `runFrom t₀` at `k + 1`. -/
theorem runFrom_succ_shift (P : MultiOutQBP N D Out St) (t₀ : ℕ) (v : St) (x : Fin N → D) :
    ∀ k : ℕ, P.runFrom (t₀ + 1) (P.next t₀ v (x (P.query t₀ v))) x k = P.runFrom t₀ v x (k + 1)
  | 0 => rfl | k + 1 => by
      conv_lhs => rw [runFrom]
      conv_rhs => rw [runFrom]
      rw [P.runFrom_succ_shift t₀ v x k, show t₀ + 1 + k = t₀ + (k + 1) by omega]
/-- Ordered list of outputs emitted during `len` layers starting at `(t₀, v)` on input `x`. -/
def stageList (P : MultiOutQBP N D Out St) : ℕ → ℕ → St → (Fin N → D) → List Out
  | _, 0, _, _ => []
  | t₀, len + 1, v, x => let a := x (P.query t₀ v); P.emitList t₀ v a ++ P.stageList (t₀ + 1) len (P.next t₀ v a) x
/-- Concatenation law for `stageList` across adjacent intervals of lengths `a` and `b`. -/
theorem stageList_add (P : MultiOutQBP N D Out St) :
    ∀ (t₀ a b : ℕ) (v : St) (x : Fin N → D),
      P.stageList t₀ (a + b) v x = P.stageList t₀ a v x ++ P.stageList (t₀ + a) b (P.runFrom t₀ v x a) x
  | _, 0, _, _, _ => by simp [stageList, runFrom]
  | t₀, a + 1, b, v, x => by
      rw [Nat.succ_add]; dsimp only [stageList]; rw [P.stageList_add (t₀ + 1) a b _ x, List.append_assoc,
        show t₀ + 1 + a = t₀ + (a + 1) by omega, P.runFrom_succ_shift t₀ v x a]
/-- Complete ordered list of outputs emitted during layers `[0, T)` on input `x`. -/
def outputsList (P : MultiOutQBP N D Out St) (T : ℕ) (x : Fin N → D) : List Out := P.stageList 0 T P.start x
/-- Partitioning `[0, T)` into `L` stages of length `≤ r` (`T ≤ L * r`) decomposes `outputsList`. -/
theorem outputsList_eq_flatMap_stages (P : MultiOutQBP N D Out St) (T r L : ℕ) (hTL : T ≤ L * r) (x : Fin N → D) :
    P.outputsList T x =
      (List.range L).flatMap fun j => P.stageList (j * r) (min r (T - j * r)) (P.run x (j * r)) x := by
  induction L generalizing T with
  | zero => cases (by simpa using hTL : T = 0); rfl
  | succ L ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hle : T ≤ L * r
      · rw [ih T hle, show min r (T - L * r) = 0 by omega]; simp [stageList]
      · have : (L + 1) * r = L * r + r := by ring
        unfold outputsList; conv_lhs => rw [show T = L * r + (T - L * r) by omega]
        rw [P.stageList_add 0 (L * r) (T - L * r) P.start x, Nat.zero_add, min_eq_right (by omega : T - L * r ≤ r),
          ← List.flatMap_congr (l := List.range L)
            (f := fun j => P.stageList (j * r) (min r (L * r - j * r)) (P.run x (j * r)) x) fun j hj => by
              have : j * r + r ≤ L * r := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right r (List.mem_range.mp hj)
              rw [min_eq_left (by omega : r ≤ L * r - j * r), min_eq_left (by omega : r ≤ T - j * r)]]
        exact congrArg (· ++ _) (ih (L * r) le_rfl)
end MultiOutQBP
/-! ## Section 2: Adaptive Stage Trees, Dummy-Card Path Padding, & `W(π)` Injectivity -/

/-- Adaptive `D`-ary query decision tree over `N` coordinates storing path output `α` at leaves. -/
inductive StageDT (N : ℕ) (D α : Type*) where
  | leaf : α → StageDT N D α | branch : Fin N → (D → StageDT N D α) → StageDT N D α
namespace StageDT
variable {N : ℕ} {D α : Type*}
/-- Evaluate a `StageDT` on input `x : Fin N → D`. -/
def eval : StageDT N D α → (Fin N → D) → α | .leaf out, _ => out | .branch q k, x => eval (k (x q)) x
/-- Syntactic height bound `HasDepthLe d T`. -/
inductive HasDepthLe : ℕ → StageDT N D α → Prop where
  | leaf (d : ℕ) (out : α) : HasDepthLe d (.leaf out)
  | branch {d : ℕ} (q : Fin N) (k : D → StageDT N D α) (hk : ∀ a, HasDepthLe d (k a)) :
      HasDepthLe (d + 1) (.branch q k)
/-- Monotonicity of `HasDepthLe` in the depth bound. -/
theorem HasDepthLe.mono {d₁ : ℕ} {T : StageDT N D α} (h : HasDepthLe d₁ T) :
    ∀ {d₂ : ℕ}, d₁ ≤ d₂ → HasDepthLe d₂ T := by
  induction h with
  | leaf _ out => exact fun _ => .leaf _ out
  | branch q k _ ih => intro d₂ hd; rcases d₂ with _ | d₂; · omega
                       exact .branch q k fun a => ih a (by omega)
/-- Ordered list of coordinates queried along the path of `x`. -/
def queriedList : StageDT N D α → (Fin N → D) → List (Fin N)
  | .leaf _, _ => [] | .branch q k, x => q :: queriedList (k (x q)) x
/-- Ordered list of values observed along the path of `x` (`W(π)` path word). -/
def queriedValues : StageDT N D α → (Fin N → D) → List D
  | .leaf _, _ => [] | .branch q k, x => x q :: queriedValues (k (x q)) x
/-- Finite set of distinct coordinates queried on input `x`. -/
def queriedSet (T : StageDT N D α) (x : Fin N → D) : Finset (Fin N) := (T.queriedList x).toFinset
/-- Path word `queriedValues` equals `queriedList` mapped through `x`. -/
theorem queriedValues_eq_map_queriedList : ∀ (T : StageDT N D α) (x : Fin N → D),
    T.queriedValues x = (T.queriedList x).map x
  | .leaf _, _ => rfl | .branch q k, x => congrArg (x q :: ·) (queriedValues_eq_map_queriedList (k (x q)) x)
/-- Unfold `len` layers of a `MultiOutQBP` from `(t₀, v)` with output accumulator `acc`. -/
def unfoldStageList {Out St : Type*} (P : MultiOutQBP N D Out St) : ℕ → ℕ → St → List Out → StageDT N D (List Out)
  | _, 0, _, acc => .leaf acc
  | t₀, len + 1, v, acc =>
      .branch (P.query t₀ v) fun a => unfoldStageList P (t₀ + 1) len (P.next t₀ v a) (acc ++ P.emitList t₀ v a)
/-- `unfoldStageList` has syntactic depth at most `len`. -/
theorem unfoldStageList_hasDepthLe {Out St : Type*} (P : MultiOutQBP N D Out St) :
    ∀ (t₀ len : ℕ) (v : St) (acc : List Out), HasDepthLe len (unfoldStageList P t₀ len v acc)
  | _, 0, _, acc => .leaf 0 acc
  | t₀, len + 1, _, _ => .branch _ _ fun _ => unfoldStageList_hasDepthLe P (t₀ + 1) len _ _
/-- `unfoldStageList` evaluates to `acc ++ P.stageList t₀ len v x` on every input `x`. -/
theorem unfoldStageList_eval {Out St : Type*} (P : MultiOutQBP N D Out St) :
    ∀ (t₀ len : ℕ) (v : St) (acc : List Out) (x : Fin N → D),
      (unfoldStageList P t₀ len v acc).eval x = acc ++ P.stageList t₀ len v x
  | _, 0, _, _, _ => by simp [unfoldStageList, eval, MultiOutQBP.stageList]
  | t₀, len + 1, _, _, x => by
      dsimp only [unfoldStageList, eval, MultiOutQBP.stageList]
      rw [unfoldStageList_eval P (t₀ + 1) len _ _ x, List.append_assoc]
/-- Uniform depth-`r` tree with zero repeated or `seen`-colliding queries. -/
inductive IsUniformNoRepeat : ℕ → Finset (Fin N) → StageDT N D α → Prop where
  | leaf (seen : Finset (Fin N)) (out : α) : IsUniformNoRepeat 0 seen (.leaf out)
  | branch {r : ℕ} {seen : Finset (Fin N)} (q : Fin N) (hq : q ∉ seen) (k : D → StageDT N D α)
      (hk : ∀ a : D, IsUniformNoRepeat r (insert q seen) (k a)) : IsUniformNoRepeat (r + 1) seen (.branch q k)
/-- Pad a leaf with `rem` dummy queries chosen deterministically from `univ \ seen`. -/
def padLeaf {D : Type*} (seen : Finset (Fin N)) : ℕ → α → StageDT N D α
  | 0, out => .leaf out | rem + 1, out => if h : (univ \ seen).Nonempty then
      let q := (univ \ seen).min' h; .branch q fun _ => padLeaf (insert q seen) rem out else .leaf out
private theorem padLeaf_spec {D : Type*} : ∀ {rem : ℕ} {seen : Finset (Fin N)} (out : α), seen.card + rem ≤ N →
    IsUniformNoRepeat rem seen (padLeaf (D := D) seen rem out) ∧
      ∀ x : Fin N → D, (padLeaf (D := D) seen rem out).eval x = out
  | 0, seen, out, _ => ⟨.leaf seen out, fun _ => rfl⟩ | rem + 1, seen, out, hc => by
      have hne : (univ \ seen).Nonempty :=
        card_pos.mp (by rw [card_sdiff_of_subset (subset_univ seen), card_univ, Fintype.card_fin]; omega)
      dsimp only [padLeaf]; simp only [hne, ↓reduceDIte]; let q := (univ \ seen).min' hne
      have hq : q ∉ seen := (mem_sdiff.mp (min'_mem (univ \ seen) hne)).2
      have ⟨hu, he⟩ := padLeaf_spec (D := D) (rem := rem) (seen := insert q seen) out
        (by rw [card_insert_of_notMem hq]; omega); exact ⟨.branch q hq _ fun _ => hu, he⟩
/-- Fused deduplication and dummy-card path padding to uniform no-repeat depth `rem`. -/
def dedupPad (seen : Finset (Fin N)) (known : Fin N → Option D) (rem : ℕ) : StageDT N D α → StageDT N D α
  | .leaf out => padLeaf seen rem out | .branch q k => match known q with
      | some a => dedupPad seen known rem (k a) | none => match rem with
          | 0 => .branch q k
          | rem' + 1 => .branch q fun a => dedupPad (insert q seen) (Function.update known q (some a)) rem' (k a)
private theorem dedupPad_spec {d : ℕ} {T : StageDT N D α} (hd : HasDepthLe d T) :
    ∀ {rem : ℕ} (seen : Finset (Fin N)) (known : Fin N → Option D), d ≤ rem → seen.card + rem ≤ N →
      (∀ i : Fin N, i ∈ seen ↔ (known i).isSome) → IsUniformNoRepeat rem seen (dedupPad seen known rem T) ∧
      ∀ x : Fin N → D, (∀ i a, known i = some a → x i = a) → (dedupPad seen known rem T).eval x = T.eval x ∧
        T.queriedSet x ⊆ (dedupPad seen known rem T).queriedSet x ∪ seen := by
  induction hd with
  | leaf _ out =>
      intro rem seen _ _ hc _; have ⟨hu, he⟩ := padLeaf_spec (D := D) (rem := rem) (seen := seen) out hc
      exact ⟨hu, fun x _ => ⟨he x, by simp [queriedSet, queriedList]⟩⟩
  | branch q k _ ih =>
      intro rem seen known hle hc hdom; unfold dedupPad; cases hkq : known q with
      | some a₀ =>
          have ⟨hu, hex⟩ := ih a₀ seen known (by omega) hc hdom
          exact ⟨hu, fun x hx => let ⟨hev, hqs⟩ := hex x hx; ⟨by simp only [eval, hx q a₀ hkq, hev], by
            simp only [queriedSet, queriedList, hx q a₀ hkq, List.toFinset_cons]
            exact insert_subset (mem_union_right _ ((hdom q).mpr (by simp [hkq]))) hqs⟩⟩
      | none =>
          rcases rem with _ | rem'; · omega
          have hq : q ∉ seen := fun h => by have := (hdom q).mp h; rw [hkq] at this; simp at this
          have hc' : (insert q seen).card + rem' ≤ N := by rw [card_insert_of_notMem hq]; omega
          have hd' : ∀ a i, i ∈ insert q seen ↔ (Function.update known q (some a) i).isSome := fun a i => by
            by_cases hi : i = q <;> simp [hi, hdom i]
          refine ⟨.branch q hq _ fun a => (ih a _ _ (by omega) hc' (hd' a)).1, fun x hx => ?_⟩
          have ⟨hev, hqs⟩ := (ih (x q) _ _ (by omega) hc' (hd' (x q))).2 x fun i a hu => by
            by_cases hi : i = q; · subst hi; simpa using hu
            · simp [hi] at hu; exact hx i a hu
          simp only [eval, queriedSet, queriedList, List.toFinset_cons]
          exact ⟨hev, insert_subset (mem_union_left _ (mem_insert_self _ _)) (hqs.trans fun i hi =>
            (mem_union.mp hi).elim (fun h1 => mem_union_left _ (mem_insert_of_mem h1)) fun h2 =>
              (mem_insert.mp h2).elim (fun h => h ▸ mem_union_left _ (mem_insert_self _ _)) (mem_union_right _))⟩
/-- Deduplicate and dummy-pad a `StageDT` of depth `≤ r` (`r ≤ N`) to uniform no-repeat depth `r`. -/
def padStageDT (r : ℕ) (T : StageDT N D α) : StageDT N D α := dedupPad ∅ (fun _ => none) r T
/-- `padStageDT r T` has uniform no-repeat depth `r`, preserves `eval`, and covers `T.queriedSet x`. -/
theorem padStageDT_spec {r : ℕ} {T : StageDT N D α} (hd : HasDepthLe r T) (hr : r ≤ N) :
    IsUniformNoRepeat r ∅ (padStageDT r T) ∧
      ∀ x : Fin N → D, (padStageDT r T).eval x = T.eval x ∧ T.queriedSet x ⊆ (padStageDT r T).queriedSet x :=
  let ⟨hu, hex⟩ := dedupPad_spec hd ∅ (fun _ => none) le_rfl (by simpa using hr) (fun _ => by simp)
  ⟨hu, fun x => by simpa [padStageDT] using hex x (fun _ _ h => by simp at h)⟩
/-- Cardinality `l.toFinset.card = l.length` for any duplicate-free list `l`. -/
theorem nodup_card_toFinset {β : Type*} [DecidableEq β] : ∀ {l : List β}, l.Nodup → l.toFinset.card = l.length
  | [], _ => by simp | _ :: _, h => let ⟨ha, hl⟩ := List.nodup_cons.mp h
      by rw [List.toFinset_cons, List.length_cons,
        card_insert_of_notMem (mt List.mem_toFinset.mp ha), nodup_card_toFinset hl]
/-- Uniform-depth query-list length, no-repeat (`Nodup`), and `seen`-disjointness invariants. -/
theorem IsUniformNoRepeat.queriedList_props : ∀ {r : ℕ} {seen : Finset (Fin N)} {T : StageDT N D α},
    IsUniformNoRepeat r seen T → ∀ x : Fin N → D,
      (T.queriedList x).length = r ∧ (T.queriedList x).Nodup ∧ ∀ q ∈ T.queriedList x, q ∉ seen
  | 0, _, _, .leaf _ _, _ => by simp [queriedList]
  | _ + 1, _, _, .branch q hq _ hk, x => let ⟨hl, hnd, hdisj⟩ := (hk (x q)).queriedList_props x
      ⟨by simp [queriedList, hl], List.nodup_cons.mpr ⟨fun hm => hdisj q hm (mem_insert_self q _), hnd⟩,
        fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ hq) fun hu' h => hdisj u hu' (mem_insert_of_mem h)⟩
/-- **`W(π)` Path-to-Word Injectivity (`CC18 Lemma 5`):** Equal `queriedValues` force equal path, output, and values. -/
theorem samePath_props : ∀ (T : StageDT N D α) (x y : Fin N → D),
    T.queriedValues x = T.queriedValues y →
      T.queriedList x = T.queriedList y ∧ T.eval x = T.eval y ∧ ∀ q ∈ T.queriedSet x, x q = y q
  | .leaf _, _, _, _ => ⟨rfl, rfl, fun _ h => by simp [queriedSet, queriedList] at h⟩ | .branch q k, x, y, h => by
      obtain ⟨hxq, htl⟩ := List.cons.inj h; rw [← hxq] at htl
      obtain ⟨hql, hev, hag⟩ := samePath_props (k (x q)) x y htl
      exact ⟨by simp [queriedList, ← hxq, hql], by simp [eval, ← hxq, hev], fun u hu => by
        simp only [queriedSet, queriedList, List.toFinset_cons, mem_insert] at hu; exact hu.elim (· ▸ hxq) (hag u)⟩
/-- Two inputs share the same path word `queriedValues` iff they agree on `T.queriedSet x₀`. -/
theorem samePath_iff_agree_on_queriedSet : ∀ (T : StageDT N D α) (x x₀ : Fin N → D),
    T.queriedValues x = T.queriedValues x₀ ↔ ∀ i ∈ T.queriedSet x₀, x i = x₀ i
  | .leaf _, _, _ => by simp [queriedValues, queriedSet, queriedList] | .branch q k, x, x₀ => ⟨fun h i hi =>
      let hsp := samePath_props (.branch q k) x x₀ h
      hsp.2.2 i (by unfold queriedSet; rw [hsp.1]; exact hi), fun h => by
      have hxq : x q = x₀ q := h q (by simp [queriedSet, queriedList])
      simp only [queriedValues, hxq, List.cons.injEq, true_and]
      exact (samePath_iff_agree_on_queriedSet (k (x₀ q)) x x₀).mpr fun i hi =>
        h i (by simp [queriedSet, queriedList]; exact Or.inr (List.mem_toFinset.mp hi))⟩
/-- Path-fiber counting principle: uniform leaf-fiber ratios `c · |S_π| ≤ |X_π|` sum to `c · |S| ≤ |X|`. -/
theorem card_mul_le_of_path_fiber [DecidableEq D] (c : ℕ) (T : StageDT N D α) (S X : Finset (Fin N → D))
    (h : ∀ x₀ ∈ S, c * (S.filter fun x => T.queriedValues x = T.queriedValues x₀).card ≤
      (X.filter fun x => T.queriedValues x = T.queriedValues x₀).card) : c * S.card ≤ X.card := by
  let W := S.image T.queriedValues
  rw [card_eq_sum_card_fiberwise (f := T.queriedValues) (t := W) (fun x hx => mem_image_of_mem _ hx), mul_sum]
  exact ((sum_le_sum fun w hw => let ⟨x₀, hx₀, he⟩ := mem_image.mp hw; he ▸ h x₀ hx₀).trans_eq
    (card_biUnion fun _ _ _ _ hne => disjoint_left.mpr fun _ h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)).symm).trans
    (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _))
/-- Invariance of an input set `X` under coordinate permutations fixing `seen` pointwise. -/
def FixedPermInv (seen : Finset (Fin N)) (X : Finset (Fin N → D)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), (∀ i ∈ seen, σ i = i) → ∀ x ∈ X, (x ∘ σ) ∈ X
/-- First `r` coordinate indices `{0, ..., r - 1}` inside `Fin N`. -/
def firstRSet (N r : ℕ) : Finset (Fin N) := univ.filter fun i : Fin N => i.1 < r
/-- Ordered list `[0, ..., r - 1]` of the first `r` coordinates in `Fin N` (`r ≤ N`). -/
def firstRCoords (r : ℕ) (hr : r ≤ N) : List (Fin N) := (List.finRange r).map fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩
/-- Length, `Nodup`, and `toFinset = firstRSet N r` properties of `firstRCoords`. -/
theorem firstRCoords_props {N r : ℕ} (hr : r ≤ N) :
    (firstRCoords r hr).length = r ∧ (firstRCoords r hr).Nodup ∧ (firstRCoords r hr).toFinset = firstRSet N r := by
  refine ⟨by simp [firstRCoords], (List.nodup_finRange r).map fun _ _ h => Fin.ext (Fin.mk.inj h), ?_⟩
  ext i; simp only [firstRCoords, firstRSet, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, mem_filter,
    mem_univ]; exact ⟨fun ⟨j, hj⟩ => hj ▸ j.2, fun hi => ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
/-- Cardinality `(firstRSet N r).card = r` whenever `r ≤ N`. -/
theorem card_firstRSet {N r : ℕ} (hr : r ≤ N) : (firstRSet N r).card = r :=
  let ⟨hl, hnd, hfs⟩ := firstRCoords_props hr; by rw [← hfs, nodup_card_toFinset hnd, hl]
/-- Predicate count on `l.toFinset` equals filtered list length on `l.map x` when `l.Nodup`. -/
theorem count_pred_list_eq (pred : D → Bool) (x : Fin N → D) :
    ∀ {l : List (Fin N)}, l.Nodup → (l.toFinset.filter fun i => pred (x i) = true).card = ((l.map x).filter pred).length
  | [], _ => by simp | q :: l, hnd => by
      obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.toFinset_cons, filter_insert, List.map_cons]; cases hpx : pred (x q)
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [List.filter_cons_of_neg (by rw [hpx]; decide)]
        exact count_pred_list_eq pred x hnd'
      · simp only [↓reduceIte, card_insert_of_notMem (fun h => mt List.mem_toFinset.mp hq (mem_filter.mp h).1),
          List.filter_cons_of_pos hpx, List.length_cons]; exact congrArg (· + 1) (count_pred_list_eq pred x hnd')
/-- **Uniform `r`-Subset Exchangeability (`CC18 Lemma 5`):** `IsUniformNoRepeat r seen` matches any fixed list `qs`. -/
theorem uniform_noRepeat_word_dist_eq [DecidableEq D] :
    ∀ {r : ℕ} {seen : Finset (Fin N)} {T' : StageDT N D α}, IsUniformNoRepeat r seen T' →
      ∀ (qs : List (Fin N)), qs.length = r → qs.Nodup → (∀ u ∈ qs, u ∉ seen) →
      ∀ (X : Finset (Fin N → D)), FixedPermInv seen X → ∀ (pred : List D → Bool),
        (X.filter fun x => pred (T'.queriedValues x) = true).card = (X.filter fun x => pred (qs.map x) = true).card
  | 0, _, _, .leaf _ _, [], _, _, _, _, _, _ => rfl
  | 0, _, _, .leaf _ _, _ :: _, hlen, _, _, _, _, _
  | _ + 1, _, _, .branch _ _ _ _, [], hlen, _, _, _, _, _ => by simp at hlen
  | r + 1, seen, _, .branch q hq k hk, q₀ :: qs', hlen, hnd, hdisj, X, hInv, pred => by
      obtain ⟨hq₀_not, hnd'⟩ := List.nodup_cons.mp hnd; let τ : Equiv.Perm (Fin N) := Equiv.swap q q₀
      have hτ_fix : ∀ i ∈ seen, τ i = i := fun i hi =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hq (h ▸ hi)) (fun h => hdisj q₀ List.mem_cons_self (h ▸ hi))
      let A : Finset D := (X.image fun x => x q) ∪ (X.image fun x => x q₀)
      rw [card_eq_sum_card_fiberwise (f := fun x => x q) (t := A)
          (fun _ hx => mem_union_left _ (mem_image_of_mem _ (mem_filter.mp hx).1)),
        card_eq_sum_card_fiberwise (f := fun x => x q₀) (t := A)
          (fun _ hx => mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hx).1))]
      refine sum_congr rfl fun a _ => ?_; let X_a := X.filter fun x => x q = a; let qs'' := qs'.map τ
      rw [show ((X.filter fun x => pred ((.branch q k : StageDT N D α).queriedValues x) = true).filter
          fun x => x q = a) = (X_a.filter fun x => pred (a :: (k a).queriedValues x) = true) by
          ext x; dsimp only [X_a]; rw [mem_filter, mem_filter, mem_filter, mem_filter]; dsimp only [queriedValues]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h3 ▸ h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h3.symm ▸ h2⟩, h3⟩⟩,
        uniform_noRepeat_word_dist_eq (hk a) qs'' (by simp [qs'']; simpa using hlen) (hnd'.map τ.injective)
          (fun u hu hm => by
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            exact (mem_insert.mp hm).elim
              (fun hqe => hq₀_not ((τ.injective (hqe.trans (Equiv.swap_apply_right q q₀).symm)) ▸ hv))
              (fun hvs => hdisj v (List.mem_cons_of_mem _ hv)
                (((Equiv.swap_apply_self q q₀ v) ▸ hτ_fix (τ v) hvs) ▸ hvs)))
          X_a (fun σ hσ x hx => by
            rw [mem_filter] at hx ⊢; exact ⟨hInv σ (fun i hi => hσ i (mem_insert_of_mem hi)) x hx.1,
              by simp [hσ q (mem_insert_self q seen), hx.2]⟩) (fun l => pred (a :: l))]
      refine card_bij (fun x _ => x ∘ τ)
        (fun x hx => by
          rw [mem_filter, mem_filter] at hx ⊢
          have hc : (q₀ :: qs').map (x ∘ τ) = a :: qs''.map x := by
            simp [τ, qs'', List.map_map, Function.comp_def, hx.1.2]
          exact ⟨⟨hInv τ hτ_fix x hx.1.1, hc.symm ▸ hx.2⟩, by simp [τ, hx.1.2]⟩)
        (fun _ _ _ _ heq => funext fun j => by simpa [τ] using congrFun heq (τ j))
        (fun y hy => by
          rw [mem_filter, mem_filter] at hy
          have hc : a :: qs''.map (y ∘ τ) = (q₀ :: qs').map y := by
            simp [τ, qs'', List.map_map, Function.comp_def, hy.2]
          exact ⟨y ∘ τ, mem_filter.mpr ⟨mem_filter.mpr ⟨hInv τ hτ_fix y hy.1.1, by simp [τ, hy.2]⟩, hc.symm ▸ hy.1.2⟩,
            funext fun j => by simp [τ]⟩)
/-- Exact `r`-subset hit equality for any `IsUniformNoRepeat r ∅` tree on a permutation-invariant set. -/
theorem unif_hit_card_eq_firstR [DecidableEq D] {r t : ℕ} (hr : r ≤ N) {T' : StageDT N D α}
    (hunif : IsUniformNoRepeat r ∅ T') (X : Finset (Fin N → D)) (hInv : FixedPermInv ∅ X) (pred : D → Bool) :
    (X.filter fun x => t ≤ ((T'.queriedSet x).filter fun i => pred (x i) = true).card).card =
      (X.filter fun x => t ≤ ((firstRSet N r).filter fun i => pred (x i) = true).card).card := by
  obtain ⟨hlc, hndc, hfsc⟩ := firstRCoords_props hr
  let bp : List D → Bool := fun l => decide (t ≤ (l.filter pred).length)
  rw [show (X.filter fun x => t ≤ ((T'.queriedSet x).filter fun i => pred (x i) = true).card) =
        X.filter fun x => bp (T'.queriedValues x) = true by
        ext x; simp only [mem_filter, bp, decide_eq_true_eq]
        rw [queriedValues_eq_map_queriedList, ← count_pred_list_eq pred x (hunif.queriedList_props x).2.1]; rfl,
      uniform_noRepeat_word_dist_eq hunif _ hlc hndc (fun _ _ => by simp) X hInv bp,
      show (X.filter fun x => bp ((firstRCoords r hr).map x) = true) =
        X.filter fun x => t ≤ ((firstRSet N r).filter fun i => pred (x i) = true).card by
        ext x; simp only [mem_filter, bp, decide_eq_true_eq]; rw [← count_pred_list_eq pred x hndc, hfsc]]
/-- **Dummy-Padded Dominance (`X_tree ≤_st Y_r`):** Depth `≤ r` hits `≤` as many `≥ t` inputs as `firstRSet`. -/
theorem pad_hit_card_le_firstR [DecidableEq D] {r t : ℕ} (hr : r ≤ N) (T : StageDT N D α) (hd : HasDepthLe r T)
    (X : Finset (Fin N → D)) (hInv : FixedPermInv ∅ X) (pred : D → Bool) :
    (X.filter fun x => t ≤ ((T.queriedSet x).filter fun i => pred (x i) = true).card).card ≤
      (X.filter fun x => t ≤ ((firstRSet N r).filter fun i => pred (x i) = true).card).card :=
  have ⟨hunif, hpad⟩ := padStageDT_spec hd hr
  (card_le_card fun x hx => by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans (card_le_card (filter_subset_filter _ (hpad x).2))⟩).trans_eq
    (unif_hit_card_eq_firstR hr hunif X hInv pred)
end StageDT
open StageDT
/-- Fixed-weight Boolean input universe `WeightKInputs n k = {x ∈ {0, 1}^n : |x| = k}`. -/
def WeightKInputs (n k : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun x => (univ.filter fun i : Fin n => x i = true).card = k
/-- **Repeated-Query Witness:** On `N = 4, k = 2`, repeating `0` hits `≥ 2` ones on `0` inputs vs `1` on `firstRSet`. -/
theorem cc18_e7_repeated_query_refutation :
    let T_rep : StageDT 4 Bool Unit := .branch 0 fun _ => .branch 0 fun _ => .leaf ()
    HasDepthLe 2 T_rep ∧
      ((WeightKInputs 4 2).filter fun x => 2 ≤ ((T_rep.queriedSet x).filter fun i => x i = true).card).card = 0 ∧
      ((WeightKInputs 4 2).filter fun x => 2 ≤ ((firstRSet 4 2).filter fun i => x i = true).card).card = 1 :=
  ⟨.branch 0 _ fun _ => .branch 0 _ fun _ => .leaf 0 (), by decide, by decide⟩
/-! ## Section 3: Zero-Black-Box Falling-Factorial `Find1` Tail Bound -/
private theorem two_pow_pred_le_fact : ∀ j : ℕ, 2 ^ (j - 1) ≤ factorial j
  | 0 | 1 => by simp | j + 2 => (show 2 ^ (j + 2 - 1) = 2 * 2 ^ (j + 1 - 1) by simp [pow_succ']) ▸
      Nat.mul_le_mul (by omega : 2 ≤ j + 2) (two_pow_pred_le_fact (j + 1))
private theorem sum_pow_rev : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ (m - j) = 2 ^ (m + 1) - 2
  | 0 => by simp | m + 1 => by
      rw [sum_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, sum_pow_rev m]
      have := le_self_pow₀ (a := 2) (by omega) (by omega : m + 1 ≠ 0); have := pow_succ' 2 (m + 1); omega
/-- Elementary pure-`ℕ` inequality `(t + 1) ^ t < 3 · t ^ t` for all `t ≥ 1` (`0` `Real.exp`). -/
theorem add_one_pow_lt_three_mul_pow {t : ℕ} (ht : 1 ≤ t) : (t + 1) ^ t < 3 * t ^ t := by
  rcases eq_or_lt_of_le ht with rfl | ht2; · decide
  refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ t) ?_
  rw [add_comm t 1, add_pow]; simp only [Nat.cast_id, one_pow, one_mul]
  rw [mul_sum, show t + 1 = (t - 1) + 1 + 1 by omega, sum_range_succ', sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one, Nat.zero_add, Nat.choose_one_right,
    show t ^ (t - 1) * t = t ^ t by rw [← pow_succ, Nat.sub_add_cancel ht]]
  have htail : ∑ j ∈ Finset.range (t - 1), 2 ^ t * (t ^ (t - (j + 1 + 1)) * choose t (j + 1 + 1)) ≤
      (2 ^ t - 2) * t ^ t :=
    (sum_le_sum (g := fun j => 2 ^ (t - 1 - j) * t ^ t) fun j hj => by
      rw [mem_range] at hj
      have hch : choose t (j + 2) * 2 ^ (j + 1) ≤ t ^ (j + 2) :=
        (Nat.mul_le_mul_left _ (two_pow_pred_le_fact (j + 2))).trans
          (((mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose t (j + 2)).symm).le.trans
            (Nat.descFactorial_le_pow t (j + 2)))
      calc 2 ^ t * (t ^ (t - (j + 1 + 1)) * choose t (j + 1 + 1))
          = 2 ^ (t - 1 - j) * (choose t (j + 2) * 2 ^ (j + 1)) * t ^ (t - (j + 2)) := by
            rw [show 2 ^ t = 2 ^ (t - 1 - j) * 2 ^ (j + 1) by rw [← pow_add]; congr 1; omega]; ring
        _ ≤ 2 ^ (t - 1 - j) * t ^ (j + 2) * t ^ (t - (j + 2)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
        _ = 2 ^ (t - 1 - j) * t ^ t := by
            rw [mul_assoc, show t ^ (j + 2) * t ^ (t - (j + 2)) = t ^ t by rw [← pow_add]; congr 1; omega]).trans_eq
      (by rw [← sum_mul, sum_pow_rev (t - 1), show t - 1 + 1 = t by omega])
  have : 0 < t ^ t := Nat.pow_pos (by omega)
  have : (2 ^ t - 2) * t ^ t + 2 ^ t * t ^ t + 2 ^ t * t ^ t + 2 * t ^ t = 2 ^ t * (3 * t ^ t) := by
    zify [le_self_pow₀ (a := 2) (by omega) (by omega : t ≠ 0)]; ring
  omega
/-- Induction corollary `t ^ t < 3 ^ t · t!` for all `t ≥ 1`. -/
theorem pow_self_lt_three_pow_mul_factorial : ∀ {t : ℕ}, 1 ≤ t → t ^ t < 3 ^ t * factorial t
  | 1, _ => by decide
  | t + 2, _ =>
      ((pow_succ' (t + 2) (t + 1)).le.trans_lt (Nat.mul_lt_mul_of_pos_left
        ((add_one_pow_lt_three_mul_pow (by omega)).trans (Nat.mul_lt_mul_of_pos_left
          (pow_self_lt_three_pow_mul_factorial (by omega)) (by omega))) (by omega))).trans_eq
        (by rw [show 3 ^ (t + 2) = 3 * 3 ^ (t + 1) from pow_succ' 3 (t + 1), Nat.factorial_succ (t + 1)]; ring)
/-- Rational tail inequality `t ^ t / (12 ^ t · t!) < (1 / 4) ^ t` for all `t ≥ 1`. -/
theorem t_pow_div_12_fact_lt_quarter_pow {t : ℕ} (ht : 1 ≤ t) :
    ((t : ℚ) ^ t) / ((12 : ℚ) ^ t * (factorial t : ℚ)) < (1 / 4 : ℚ) ^ t := by
  have hrat : (t : ℚ) ^ t * (4 : ℚ) ^ t < (12 : ℚ) ^ t * (factorial t : ℚ) := by
    exact_mod_cast (Nat.mul_lt_mul_of_pos_right (pow_self_lt_three_pow_mul_factorial ht) (by positivity)).trans_eq
      (by rw [mul_right_comm, ← mul_pow, show 3 * 4 = 12 from rfl])
  have hf : (0 : ℚ) < (factorial t : ℚ) := by exact_mod_cast Nat.factorial_pos t
  rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
/-- Falling-factorial identity `(n)_k · (n - k)! = n!` whenever `k ≤ n`. -/
theorem descFactorial_mul_factorial {n k : ℕ} (hk : k ≤ n) : descFactorial n k * factorial (n - k) = factorial n := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (factorial k), Nat.choose_mul_factorial_mul_factorial hk]
/-- Elementary falling-factorial lower bound `b ^ k ≤ (m)_k` whenever `b ≤ m - j` for all `j < k`. -/
theorem pow_le_descFactorial {m b : ℕ} : ∀ {k : ℕ}, (∀ j < k, b ≤ m - j) → b ^ k ≤ descFactorial m k
  | 0, _ => by simp
  | k + 1, h => (pow_succ' b k).symm ▸ (Nat.descFactorial_succ m k).symm ▸
      Nat.mul_le_mul (h k (Nat.lt_succ_self k)) (pow_le_descFactorial fun j hj => h j (Nat.lt_succ_of_lt hj))
private theorem firstRSet_hit_tail_of_superset {n r k t : ℕ} {D : Type*} (hr : r ≤ n) (X : Finset (Fin n → D))
    (pred : D → Bool) (hSup : ∀ A : Finset (Fin n), A.card = t →
      (X.filter fun x => ∀ i ∈ A, pred (x i) = true).card * descFactorial n t ≤ descFactorial k t * X.card) :
    (X.filter fun x => t ≤ ((firstRSet n r).filter fun i => pred (x i) = true).card).card * descFactorial n t ≤
      choose r t * descFactorial k t * X.card := by
  classical
  have hfr := card_firstRSet hr; by_cases htr : t ≤ r
  · calc _ ≤ (∑ A ∈ (firstRSet n r).powersetCard t,
          (X.filter fun x => ∀ i ∈ A, pred (x i) = true).card) * descFactorial n t :=
        Nat.mul_le_mul_right _ ((card_le_card fun x hx => by
          rw [mem_filter] at hx; obtain ⟨A, hAs, hAc⟩ := exists_subset_card_eq hx.2
          exact mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨hAs.trans (filter_subset _ _), hAc⟩,
            mem_filter.mpr ⟨hx.1, fun i hi => (mem_filter.mp (hAs hi)).2⟩⟩).trans card_biUnion_le)
      _ ≤ ∑ _A ∈ (firstRSet n r).powersetCard t, descFactorial k t * X.card := by
        rw [sum_mul]; exact sum_le_sum fun A hA => hSup A (mem_powersetCard.mp hA).2
      _ = choose r t * descFactorial k t * X.card := by
        rw [sum_const_nat (fun _ _ => rfl), card_powersetCard, hfr, mul_assoc]
  · rw [filter_eq_empty_iff.mpr fun _ _ hle => by
      have := (hle.trans (card_le_card (filter_subset _ _))).trans_eq hfr; omega,
      Nat.choose_eq_zero_of_lt (by omega : r < t)]; simp
private theorem card_weightKInputs_superset {n k : ℕ} {B : Finset (Fin n)} (hBt : B.card ≤ k) :
    ((WeightKInputs n k).filter fun x => ∀ i ∈ B, x i = true).card = choose (n - B.card) (k - B.card) :=
  (card_bij (fun x _ => (univ.filter fun i => x i = true) \ B)
    (fun x hx => by
      simp only [WeightKInputs, mem_filter, mem_univ, true_and] at hx
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
        by rw [card_sdiff_of_subset (fun i hi => by simp [hx.2 i hi]), hx.1]⟩)
    (fun x₁ hx₁ x₂ hx₂ heq => funext fun i => by
      simp only [WeightKInputs, mem_filter] at hx₁ hx₂
      by_cases hi : i ∈ B; · rw [hx₁.2 i hi, hx₂.2 i hi]
      · have hm := Finset.ext_iff.mp heq i
        simp only [mem_sdiff, mem_filter, mem_univ, true_and, hi, not_false_eq_true, and_true] at hm
        cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all)
    (fun T hT => by
      rw [mem_powersetCard] at hT
      have hd : Disjoint B T := disjoint_iff_ne.mpr fun a ha b hb h => (mem_sdiff.mp (hT.1 hb)).2 (h ▸ ha)
      refine ⟨fun i => decide (i ∈ B ∪ T), by
        simp only [WeightKInputs, mem_filter, mem_univ, true_and, decide_eq_true_eq]
        rw [show (univ.filter fun i => i ∈ B ∪ T) = B ∪ T by ext i; simp,
          card_union_of_disjoint hd, hT.2, Nat.add_sub_of_le hBt]; exact ⟨rfl, fun i hi => mem_union_left T hi⟩, by
        ext i; simp only [mem_sdiff, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_union]
        exact ⟨fun ⟨h, hnb⟩ => h.resolve_left hnb, fun hiT => ⟨Or.inr hiT, (mem_sdiff.mp (hT.1 hiT)).2⟩⟩⟩)).trans
    (by rw [card_powersetCard, card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin])
private theorem descFact_prod_bound {t : ℕ} : ∀ {m a b c : ℕ}, m ≤ a → a ≤ c → m ≤ b → 12 * a * b ≤ c * t →
    12 ^ m * (descFactorial a m * descFactorial b m) ≤ t ^ m * descFactorial c m
  | 0, _, _, _, _, _, _, _ => by simp
  | m + 1, a + 1, b + 1, c + 1, hma, hac, hmb, hc => by
      simp only [Nat.succ_descFactorial_succ]
      calc 12 ^ (m + 1) * ((a + 1) * descFactorial a m * ((b + 1) * descFactorial b m))
          = (12 * (a + 1) * (b + 1)) * (12 ^ m * (descFactorial a m * descFactorial b m)) := by rw [pow_succ']; ring
        _ ≤ ((c + 1) * t) * (t ^ m * descFactorial c m) :=
            Nat.mul_le_mul hc (descFact_prod_bound (by omega) (by omega) (by omega) (by nlinarith))
        _ = t ^ (m + 1) * ((c + 1) * descFactorial c m) := by rw [pow_succ']; ring
  | _ + 1, 0, _, _, h, _, _, _ | _ + 1, _, 0, _, _, _, h, _ | _ + 1, _, _, 0, _, _, _, _ => by omega
/-- Pure algebraic falling-factorial step `C(r, t) · (k)_t / (n)_t ≤ t^t / (12^t · t!)`. -/
theorem find1_falling_ratio_le {n k r t : ℕ} (hr : r ≤ n) (hk : k ≤ n) (_ht : 1 ≤ t) (h12 : 12 * r * k ≤ n * t) :
    (choose r t : ℚ) * (descFactorial k t : ℚ) / (descFactorial n t : ℚ) ≤
      (t : ℚ) ^ t / ((12 : ℚ) ^ t * (factorial t : ℚ)) := by
  have hf : (0 : ℚ) < (factorial t : ℚ) := by exact_mod_cast Nat.factorial_pos t
  have hrhs : (0 : ℚ) ≤ (t : ℚ) ^ t / ((12 : ℚ) ^ t * (factorial t : ℚ)) :=
    div_nonneg (by positivity) (mul_nonneg (by positivity) hf.le)
  by_cases htr : t ≤ r
  · by_cases htk : t ≤ k
    · have hdf : (0 : ℚ) < (descFactorial n t : ℚ) := by exact_mod_cast Nat.descFactorial_pos.mpr (htk.trans hk)
      rw [div_le_div_iff₀ hdf (by positivity)]
      exact_mod_cast ((by rw [Nat.descFactorial_eq_factorial_mul_choose r t]; ring :
        choose r t * descFactorial k t * (12 ^ t * factorial t) =
          12 ^ t * (descFactorial r t * descFactorial k t)).le.trans (descFact_prod_bound htr hr htk h12))
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < t)]; simpa using hrhs
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < t)]; simpa using hrhs
/-- **Zero-Black-Box Falling-Factorial `Find1` Tail:** `Pr[Y_r ≥ t] ≤ C(r,t)(k)_t/(n)_t ≤ t^t/(12^t t!) < 4^{-t}`. -/
theorem cc18_find1_falling_factorial_tail {n k r t : ℕ} (hr : r ≤ n) (hk : k ≤ n) (ht : 1 ≤ t)
    (h12 : 12 * r * k ≤ n * t) :
    ((((WeightKInputs n k).filter fun x => t ≤ ((firstRSet n r).filter fun i => x i = true).card).card : ℚ) /
      ((WeightKInputs n k).card : ℚ) ≤ (choose r t : ℚ) * (descFactorial k t : ℚ) / (descFactorial n t : ℚ)) ∧
    ((choose r t : ℚ) * (descFactorial k t : ℚ) / (descFactorial n t : ℚ) ≤
      (t : ℚ) ^ t / ((12 : ℚ) ^ t * (factorial t : ℚ))) ∧
    ((t : ℚ) ^ t / ((12 : ℚ) ^ t * (factorial t : ℚ)) < (1 / 4 : ℚ) ^ t) := by
  refine ⟨?_, find1_falling_ratio_le hr hk ht h12, t_pow_div_12_fact_lt_quarter_pow ht⟩
  have hcw : (WeightKInputs n k).card = choose n k := by
    simpa using card_weightKInputs_superset (B := (∅ : Finset (Fin n))) (Nat.zero_le k)
  by_cases htk : t ≤ k
  · have hcnk : (0 : ℚ) < ((WeightKInputs n k).card : ℚ) := by rw [hcw]; exact_mod_cast Nat.choose_pos hk
    have hdf : (0 : ℚ) < (descFactorial n t : ℚ) := by exact_mod_cast Nat.descFactorial_pos.mpr (htk.trans hk)
    rw [div_le_div_iff₀ hcnk hdf]
    exact_mod_cast firstRSet_hit_tail_of_superset hr (WeightKInputs n k) id fun A hAc => by
      simp only [id_eq]; rw [card_weightKInputs_superset (hAc.symm ▸ htk), hAc, hcw,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      exact (calc choose (n - t) (k - t) * (factorial t * choose n t)
          = factorial t * (choose n t * choose (n - t) (k - t)) := by ring
        _ = factorial t * (choose n k * choose k t) := by rw [← Nat.choose_mul (n := n) htk]
        _ = factorial t * choose k t * choose n k := by ring).le
  · rw [filter_eq_empty_iff.mpr fun x hx hle => by
      have := (hle.trans (card_le_card (filter_subset_filter _ (subset_univ _)))).trans_eq (mem_filter.mp hx).2; omega,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < t)]; simp
/-! ## Section 4: Small-`S` Threshold Repair & `Theorem 1` (`Find1` Time-Space Lower Bound) -/
/-- **Small-Space `t = S` Refutation:** Setting `t = S` directly fails at `S = 0` and `S = 1, n = 100`. -/
theorem cc18_e1_small_S_refutation :
    ¬ ((1 / 4 : ℚ) ^ (0 : ℕ) < ((2 * 0 : ℚ) / 100) * (1 / 2 : ℚ) ^ (0 : ℕ)) ∧
    (((2 * 1 : ℚ) / 100) * (1 / 2 : ℚ) ^ (1 : ℕ) < (1 / 4 : ℚ) ^ (1 : ℕ)) := by norm_num
/-- Repaired small-`S`-safe stage threshold `t := S + ⌈log₂ n⌉ + 3`, valid for all `S ≥ 0`. -/
def cc18Threshold (n S : ℕ) : ℕ := S + clog 2 n + 3
/-- Shallow `Find1` stage length `r := ⌊n / (24 · t)⌋` paired with `cc18Threshold n S`. -/
def cc18Find1StageLen (n S : ℕ) : ℕ := n / (24 * cc18Threshold n S)
private theorem threshold_nat_lt {m c S : ℕ} (hmc : m ≤ 2 ^ c) :
    let t := S + c + 3; 10 * m * 2 ^ S < 9 * t * 4 ^ t := by
  intro t; have h2c : 1 ≤ 2 ^ c := Nat.one_le_two_pow; have h2S : 1 ≤ 2 ^ S := Nat.one_le_two_pow
  rw [show 4 ^ t = 2 ^ S * (2 ^ S * (64 * (2 ^ c * 2 ^ c))) by
    rw [show 4 ^ t = 2 ^ (2 * t) by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul],
      show 2 * t = S + S + (6 + (c + c)) by dsimp [t]; omega, pow_add, pow_add, pow_add, pow_add]; ring]
  calc 10 * m * 2 ^ S ≤ 10 * 2 ^ c * 2 ^ S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hmc)
    _ < 27 * (1 * (64 * (2 ^ c * 2 ^ c))) * 2 ^ S := Nat.mul_lt_mul_of_pos_right (by nlinarith) h2S
    _ ≤ 9 * t * (2 ^ S * (64 * (2 ^ c * 2 ^ c))) * 2 ^ S :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by dsimp [t]; omega) (Nat.mul_le_mul_right _ h2S))
    _ = 9 * t * (2 ^ S * (2 ^ S * (64 * (2 ^ c * 2 ^ c)))) := by ring
/-- **Repaired Small-Space Bound:** `n ≥ 1, S ≥ 0, t := cc18Threshold n S` gives `2·4^{-t} < (9/10)(2t/n)2^{-S}`. -/
theorem cc18_e1_threshold_two_mul_quarter_pow_lt {n : ℕ} (hn : 1 ≤ n) (S : ℕ) :
    let t := cc18Threshold n S
    2 * (1 / 4 : ℚ) ^ t < (9 / 10 : ℚ) * ((2 * t : ℚ) / (n : ℚ)) * (1 / 2 : ℚ) ^ S := by
  intro t; have hrat : (10 : ℚ) * n * (2 : ℚ) ^ S < 9 * t * (4 : ℚ) ^ t := by
    exact_mod_cast threshold_nat_lt (S := S) (Nat.le_pow_clog (by omega) n)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rw [one_div, one_div, inv_pow, inv_pow, show (2 : ℚ) * ((4 : ℚ) ^ t)⁻¹ = 2 / (4 : ℚ) ^ t by rw [div_eq_mul_inv],
    show (9 / 10 : ℚ) * (2 * (t : ℚ) / n) * ((2 : ℚ) ^ S)⁻¹ = (9 * (t : ℚ)) / (5 * (n : ℚ) * (2 : ℚ) ^ S) by ring,
    div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
/-- **Single-Stage `Find1` Bound:** At `r := ⌊n/(24t)⌋`, depth `≤ r` hits `≥ t` ones `< 4^{-t} < (2t/n)2^{-S}`. -/
theorem cc18_find1_shallow_stage_unproductive {n S k : ℕ} {α : Type*} (hn : 1 ≤ n) (hk : k ≤ n)
    (hkt : k ≤ cc18Threshold n S) (T : StageDT n Bool α) (hd : HasDepthLe (cc18Find1StageLen n S) T) :
    let t := cc18Threshold n S
    ((((WeightKInputs n k).filter fun x => t ≤ ((T.queriedSet x).filter fun i => x i = true).card).card : ℚ) /
      ((WeightKInputs n k).card : ℚ) < (1 / 4 : ℚ) ^ t) ∧
    ((1 / 4 : ℚ) ^ t < ((2 * t : ℚ) / (n : ℚ)) * (1 / 2 : ℚ) ^ S) := by
  intro t; let r := cc18Find1StageLen n S; have ht1 : 1 ≤ t := by dsimp [t, cc18Threshold]; omega
  have hr_le : r ≤ n := Nat.div_le_self n _
  have hdom := pad_hit_card_le_firstR (t := t) hr_le T hd (WeightKInputs n k) (fun σ _ x hx => by
    rw [WeightKInputs, mem_filter] at hx ⊢
    exact ⟨mem_univ _, hx.2 ▸ card_bij (fun i _ => σ i) (fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by simp [(mem_filter.mp hj).2]⟩, by simp⟩)⟩) id
  obtain ⟨hff1, hff2, hff3⟩ := cc18_find1_falling_factorial_tail hr_le hk ht1
    ((Nat.mul_le_mul_left _ hkt).trans ((by nlinarith : 12 * r * t ≤ 24 * t * r).trans
      ((Nat.mul_div_le n (24 * t)).trans (Nat.le_mul_of_pos_right n ht1))))
  have he1 := cc18_e1_threshold_two_mul_quarter_pow_lt hn S; have hp4 : (0 : ℚ) < (1 / 4 : ℚ) ^ t := by positivity
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hdom) (Nat.cast_nonneg _)).trans_lt
    ((hff1.trans hff2).trans_lt hff3), by linarith⟩
/-- Universe of permutation card decks `PermInputs n = {x : Fin n → Fin n | Function.Bijective x}`. -/
def PermInputs (n : ℕ) : Finset (Fin n → Fin n) := univ.filter fun x => decide (Function.Bijective x)
/-- Rank-ordered `Find1` correctness (`Theorem 1`): `(P.outputsList T x).map x = List.finRange n` on `PermInputs n`. -/
def SolvesOrderedFind1 {n : ℕ} {St : Type*} (P : MultiOutQBP n (Fin n) (Fin n) St) (T : ℕ) : Prop :=
  ∀ x ∈ PermInputs n, (P.outputsList T x).map x = List.finRange n
private theorem bij_perm {n : ℕ} {x : Fin n → Fin n} (hx : x ∈ PermInputs n) : Function.Bijective x := by
  rw [PermInputs, mem_filter] at hx; exact of_decide_eq_true hx.2
private theorem card_permInputs (n : ℕ) : (PermInputs n).card = factorial n :=
  (Fintype.card_coe (PermInputs n)).symm.trans <| (Fintype.card_congr
    { toFun := fun x => Equiv.ofBijective x.1 (bij_perm x.2)
      invFun := fun σ => ⟨σ, mem_filter.mpr ⟨mem_univ _, decide_eq_true σ.bijective⟩⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }).trans (by rw [Fintype.card_perm, Fintype.card_fin])
private theorem card_permInputs_extending {n : ℕ} (S : Finset (Fin n)) (g : S → Fin n) (hinj : Function.Injective g) :
    ((PermInputs n).filter fun x => ∀ i : S, x i.1 = g i).card = factorial (n - S.card) := by
  let T_img := univ.image g
  have hcS : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcT : Fintype.card {j : Fin n // j ∉ T_img} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, card_image_of_injective _ hinj,
      card_univ, Fintype.card_coe]
  let eqv := Fintype.equivOfCardEq (hcS.trans hcT.symm); rw [← Fintype.card_coe, ← hcS, ← Fintype.card_perm]
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ =>
        have hb := bij_perm (mem_filter.mp hx).1; have hxS := (mem_filter.mp hx).2
        let h : {i : Fin n // i ∉ S} → {j : Fin n // j ∉ T_img} := fun ⟨i, hi⟩ =>
          ⟨x i, fun hm => let ⟨s, _, hgs⟩ := mem_image.mp hm; hi (hb.1 ((hxS s).trans hgs) ▸ s.2)⟩
        (Equiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr
          ⟨fun _ _ h => Subtype.ext (hb.1 (Subtype.mk.inj h)), hcS.trans hcT.symm⟩)).trans eqv.symm
      invFun := fun π =>
        let e := π.trans eqv; let x : Fin n → Fin n := fun i => if hi : i ∈ S then g ⟨i, hi⟩ else (e ⟨i, hi⟩).1
        have hxi : Function.Injective x := fun i₁ i₂ he => by
          dsimp only [x] at he; by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S <;>
            simp only [h1, h2, ↓reduceDIte] at he
          · exact Subtype.mk.inj (hinj he)
          · exact ((e ⟨i₂, h2⟩).2 (he ▸ mem_image_of_mem g (mem_univ (⟨i₁, h1⟩ : S)))).elim
          · exact ((e ⟨i₁, h1⟩).2 (he.symm ▸ mem_image_of_mem g (mem_univ (⟨i₂, h2⟩ : S)))).elim
          · exact Subtype.mk.inj (e.injective (Subtype.ext he))
        ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          decide_eq_true ((Fintype.bijective_iff_injective_and_card x).mpr ⟨hxi, rfl⟩)⟩,
          fun ⟨_, hi⟩ => by simp [x, hi]⟩⟩
      left_inv := fun ⟨_, hx⟩ => by ext i; by_cases hi : i ∈ S; · simp [hi, (mem_filter.mp hx).2 ⟨i, hi⟩]
                                    · simp [hi]
      right_inv := fun _ => by ext ⟨_, hi⟩; simp [hi] }
private theorem card_perm_path_fiber {n r : ℕ} {α : Type*} {T' : StageDT n (Fin n) α}
    (hunif : IsUniformNoRepeat r ∅ T') {x₀ : Fin n → Fin n} (hx₀ : x₀ ∈ PermInputs n) :
    ((PermInputs n).filter fun x => T'.queriedValues x = T'.queriedValues x₀).card = factorial (n - r) := by
  rw [show ((PermInputs n).filter fun x => T'.queriedValues x = T'.queriedValues x₀) =
      ((PermInputs n).filter fun x => ∀ i : T'.queriedSet x₀, x i.1 = x₀ i.1) by
        ext x; simp [samePath_iff_agree_on_queriedSet],
    card_permInputs_extending (T'.queriedSet x₀) (fun i => x₀ i.1) (fun _ _ h => Subtype.ext ((bij_perm hx₀).1 h)),
    queriedSet, nodup_card_toFinset (hunif.queriedList_props x₀).2.1, (hunif.queriedList_props x₀).1]
/-- Read-floor lemma on `PermInputs n`: `(9 / 10) · n!` accuracy on `OrderedFind1` (`n ≥ 2`) forces `n - 1 ≤ T`. -/
theorem orderedFind1_nine_tenths_time_lb {n T : ℕ} {St : Type*} (hn : 2 ≤ n)
    (P : MultiOutQBP n (Fin n) (Fin n) St) (X'' : Finset (Fin n → Fin n)) (hSub : X'' ⊆ PermInputs n)
    (hAcc : 9 * (PermInputs n).card ≤ 10 * X''.card)
    (hCorr : ∀ x ∈ X'', (P.outputsList T x).map x = List.finRange n) : n - 1 ≤ T := by
  classical
  by_contra hlt
  have ⟨hunif, hpad⟩ := padStageDT_spec
    ((unfoldStageList_hasDepthLe P 0 T P.start []).mono (by omega : T ≤ n - 2)) (by omega)
  let T' := padStageDT (n - 2) (unfoldStageList P 0 T P.start [])
  have htot : 2 * X''.card ≤ (PermInputs n).card := card_mul_le_of_path_fiber 2 T' X'' (PermInputs n) fun x₀ hx₀ => by
    have hle1 : (X''.filter fun x => T'.queriedValues x = T'.queriedValues x₀).card ≤ 1 :=
      card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => by
        rw [mem_filter] at hx₁ hx₂
        have heq_o : P.outputsList T x₁ = P.outputsList T x₂ := by
          simpa [T', (hpad x₁).1, (hpad x₂).1, unfoldStageList_eval, MultiOutQBP.outputsList] using
            (samePath_props T' x₁ x₂ (hx₁.2.trans hx₂.2.symm)).2.1
        refine funext fun i => List.map_eq_map_iff.mp (by rw [hCorr x₁ hx₁.1, heq_o, hCorr x₂ hx₂.1]) i ?_
        obtain ⟨p, hp, hpx⟩ := List.mem_map.mp ((hCorr x₁ hx₁.1).symm ▸ List.mem_finRange (x₁ i))
        exact (bij_perm (hSub hx₁.1)).1 hpx ▸ hp
    rw [card_perm_path_fiber hunif (hSub hx₀), show n - (n - 2) = 2 by omega]; exact Nat.mul_le_mul_left 2 hle1
  rw [card_permInputs] at hAcc htot; have := Nat.factorial_pos n; omega
private theorem permInputs_block_hit_ub {n r t : ℕ} (hr : r ≤ n) (h2t : 2 * t ≤ n)
    (inB : Fin n → Bool) (hBc : (univ.filter fun v : Fin n => inB v = true).card = 2 * t) :
    ((PermInputs n).filter fun x => t ≤ ((firstRSet n r).filter fun i => inB (x i) = true).card).card *
      descFactorial n t ≤ choose r t * descFactorial (2 * t) t * factorial n := by
  classical
  rw [← card_permInputs]; refine firstRSet_hit_tail_of_superset hr (PermInputs n) inB fun A hAc => ?_
  rw [card_permInputs]; let Blk := univ.filter fun v : Fin n => inB v = true
  have hcnt : ((PermInputs n).filter fun x => ∀ i ∈ A, inB (x i) = true).card ≤
      descFactorial (2 * t) t * factorial (n - t) := by
    calc _ ≤ ((univ : Finset (A ↪ Blk)).biUnion fun g =>
            (PermInputs n).filter fun x => ∀ i : A, x i.1 = (g i).1).card := card_le_card fun x hx => by
          rw [mem_filter] at hx; have hbx := bij_perm hx.1
          exact mem_biUnion.mpr ⟨⟨fun i => ⟨x i.1, mem_filter.mpr ⟨mem_univ _, hx.2 i.1 i.2⟩⟩,
            fun _ _ h => Subtype.ext (hbx.1 (Subtype.mk.inj h))⟩, mem_univ _, mem_filter.mpr ⟨hx.1, fun _ => rfl⟩⟩
      _ ≤ ∑ g : A ↪ Blk, ((PermInputs n).filter fun x => ∀ i : A, x i.1 = (g i).1).card := card_biUnion_le
      _ = descFactorial (2 * t) t * factorial (n - t) := by
          rw [sum_const_nat fun g _ => by
                rw [card_permInputs_extending A (fun i => (g i).1) (fun _ _ h => g.injective (Subtype.ext h)), hAc],
              card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hBc, hAc]
  exact (Nat.mul_le_mul_right _ hcnt).trans_eq
    (by rw [mul_right_comm, mul_assoc, descFactorial_mul_factorial (by omega)])
private theorem range_flatMap_split_prefix {α : Type*} (f : ℕ → List α) :
    ∀ {L j : ℕ}, j < L → ∃ suff : List α, (List.range L).flatMap f = (List.range j).flatMap f ++ f j ++ suff
  | 0, _, _ => by omega | L + 1, j, hj => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
        (fun hlt => let ⟨s, hs⟩ := range_flatMap_split_prefix f hlt
          ⟨s ++ f L, by rw [hs, List.append_assoc, List.append_assoc]⟩) (fun he => he ▸ ⟨[], by simp⟩)
private theorem range_flatMap_exists_long {α : Type*} (f : ℕ → List α) {n L k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hLk : k * L ≤ n) (hlen : ((List.range L).flatMap f).length = n) : ∃ j < L, k ≤ (f j).length := by
  have hbd : ∀ xs : List ℕ, (∀ j ∈ xs, (f j).length < k) → (xs.flatMap f).length ≤ xs.length * (k - 1) := fun xs => by
    induction xs with | nil => simp | cons j xs ih =>
      intro ha; simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := ha j List.mem_cons_self; have := ih fun i hi => ha i (List.mem_cons_of_mem _ hi); omega
  by_contra hall; push Not at hall
  have hle := hbd (List.range L) fun j hj => hall j (List.mem_range.mp hj); rw [hlen, List.length_range] at hle
  have hL1 : 1 ≤ L := by rcases L with _ | L <;> [simp at hle; skip] <;> omega
  have : L * (k - 1) + L = k * L := by zify [hk]; ring
  omega
/-- **`Theorem 1` (`9/10`-Accuracy Core):** For `n ≥ 48`, `S ≥ 0`, solving `OrderedFind1` on `≥ (9/10)n!`
permutation inputs in space `S` and length `T` requires `(1 / 1000) · n ^ 2 ≤ (S + ⌈log₂ n⌉ + 1) · T`. -/
theorem cc18_thm1_orderedFind1_9_10_timespace_lb {n S T : ℕ} {St : Type*} [Fintype St]
    (hn : 48 ≤ n) (P : MultiOutQBP n (Fin n) (Fin n) St) (hSp : P.HasSpace S)
    (X'' : Finset (Fin n → Fin n)) (hSub : X'' ⊆ PermInputs n) (hAcc : 9 * (PermInputs n).card ≤ 10 * X''.card)
    (hCorr : ∀ x ∈ X'', (P.outputsList T x).map x = List.finRange n) :
    (1 / 1000 : ℚ) * (n : ℚ) ^ 2 ≤ ((S + clog 2 n + 1 : ℕ) : ℚ) * (T : ℚ) := by
  classical
  have hT_fl : n - 1 ≤ T := orderedFind1_nine_tenths_time_lb (by omega) P X'' hSub hAcc hCorr
  rw [card_permInputs] at hAcc; let t := S + 2 * clog 2 n + 3
  have ht1 : 1 ≤ t := by dsimp [t]; omega
  have ht_ub : t ≤ 3 * (S + clog 2 n + 1) := by dsimp [t]; omega
  by_cases hlarge : n < 8 * t
  · have hrat : (n : ℚ) ^ 2 ≤ 1000 * (((S + clog 2 n + 1 : ℕ) : ℚ) * T) := by
      exact_mod_cast ((sq n).symm ▸ Nat.mul_le_mul (by omega : n ≤ 24 * (S + clog 2 n + 1)) (by omega : n ≤ 2 * T)
        |>.trans_eq (by ring : 24 * (S + clog 2 n + 1) * (2 * T) = 48 * ((S + clog 2 n + 1) * T))
        |>.trans (Nat.mul_le_mul_right _ (by omega : 48 ≤ 1000)))
    linarith [sq_nonneg (n : ℚ)]
  · push Not at hlarge; let r : ℕ := n / 24; let L : ℕ := (T + (r - 1)) / r
    have hr_pos : 2 ≤ r := by dsimp [r]; omega
    have hTL : T ≤ L * r := by
      have := Nat.div_add_mod (T + (r - 1)) r; have := Nat.mod_lt (T + (r - 1)) (by omega : 0 < r)
      rw [Nat.mul_comm]; dsimp only [L]; omega
    have hL_gt : n < 2 * t * L := by
      by_contra hL_le; push Not at hL_le
      have hL_pos : 1 ≤ L := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by omega)
      let sl (x : Fin n → Fin n) (j : ℕ) : List (Fin n) := P.stageList (j * r) (min r (T - j * r)) (P.run x (j * r)) x
      let EmitsSlice (j a : ℕ) (v : St) (x : Fin n → Fin n) : Prop :=
        P.run x (j * r) = v ∧ ((List.range j).flatMap (sl x)).length = a ∧ 2 * t ≤ (sl x j).length
      let A_max := n + 1 - 2 * t; let idx3 := (Finset.range L ×ˢ Finset.range A_max) ×ˢ (univ : Finset St)
      let cnt3 : (ℕ × ℕ) × St → ℕ := fun p => (X''.filter fun x => EmitsSlice p.1.1 p.1.2 p.2 x).card
      rcases (card_pos.mp (by have := Nat.factorial_pos n; omega) : X''.Nonempty) with ⟨x_wit, _⟩
      obtain ⟨⟨⟨j₀, a₀⟩, v₀⟩, hmem3, hmax3⟩ := exists_max_image idx3 cnt3
        (Nonempty.product (Nonempty.product (nonempty_range_iff.mpr (by omega))
          (nonempty_range_iff.mpr (by dsimp [A_max]; omega))) ⟨P.run x_wit 0, mem_univ _⟩)
      have hj₀ : j₀ < L := mem_range.mp (mem_product.mp (mem_product.mp hmem3).1).1
      have ha₀ : a₀ + 2 * t ≤ n :=
        have h := mem_range.mp (mem_product.mp (mem_product.mp hmem3).1).2; by dsimp [A_max] at h; omega
      have hX_ub : X''.card ≤ L * n * 2 ^ S * cnt3 ((j₀, a₀), v₀) :=
        (((card_le_card fun x hx => by
            have hlen : ((List.range L).flatMap (sl x)).length = n := by
              have := congrArg List.length (hCorr x hx)
              rwa [List.length_map, List.length_finRange, P.outputsList_eq_flatMap_stages T r L hTL x] at this
            obtain ⟨j, hj, hjl⟩ := range_flatMap_exists_long (sl x) (by omega : 1 ≤ 2 * t) (by omega) hL_le hlen
            obtain ⟨suff, hsp⟩ := range_flatMap_split_prefix (sl x) hj
            have hplen : ((List.range j).flatMap (sl x)).length < A_max := by
              have := congrArg List.length hsp; rw [hlen, List.length_append, List.length_append] at this
              dsimp [A_max]; omega
            exact mem_biUnion.mpr ⟨((j, ((List.range j).flatMap (sl x)).length), P.run x (j * r)),
              mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj, mem_range.mpr hplen⟩, mem_univ _⟩,
              mem_filter.mpr ⟨hx, rfl, rfl, hjl⟩⟩).trans card_biUnion_le).trans
          ((sum_le_sum fun p hp => hmax3 p hp).trans_eq (sum_const_nat fun _ _ => rfl))).trans
          (by rw [show idx3.card = L * A_max * Fintype.card St by simp [idx3, card_product, mul_assoc]]
              exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hSp).trans
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L (by dsimp [A_max]; omega)))))
      have hlow_cnt : 18 * t * factorial n ≤ 10 * n ^ 2 * 2 ^ S * cnt3 ((j₀, a₀), v₀) :=
        calc 18 * t * factorial n = 2 * t * (9 * factorial n) := by ring
          _ ≤ 10 * ((2 * t * L) * n * 2 ^ S * cnt3 ((j₀, a₀), v₀)) :=
              (Nat.mul_le_mul_left _ hAcc).trans ((by ring : 2 * t * (10 * X''.card) = 10 * (2 * t * X''.card)) ▸
                Nat.mul_le_mul_left 10 ((Nat.mul_le_mul_left _ hX_ub).trans_eq (by ring)))
          _ ≤ 10 * (n * n * 2 ^ S * cnt3 ((j₀, a₀), v₀)) :=
              Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL_le)))
          _ = 10 * n ^ 2 * 2 ^ S * cnt3 ((j₀, a₀), v₀) := by ring
      let inBlk (v : Fin n) : Bool := decide (a₀ ≤ v.1 ∧ v.1 < a₀ + 2 * t)
      let len₀ := min r (T - j₀ * r); have hr_le_n : r ≤ n := Nat.div_le_self n 24
      have ⟨hunif_st, hpad_st⟩ := padStageDT_spec
        ((unfoldStageList_hasDepthLe P (j₀ * r) len₀ v₀ []).mono (Nat.min_le_left _ _)) hr_le_n
      let T_pad := padStageDT r (unfoldStageList P (j₀ * r) len₀ v₀ [])
      let X_good := (PermInputs n).filter fun x => t ≤ ((T_pad.queriedSet x).filter fun i => inBlk (x i) = true).card
      let X_bad := (X''.filter fun x => EmitsSlice j₀ a₀ v₀ x).filter fun x =>
        ((T_pad.queriedSet x).filter fun i => inBlk (x i) = true).card < t
      have hsplit_hit : cnt3 ((j₀, a₀), v₀) ≤ X_good.card + X_bad.card :=
        (card_le_card fun x hx => mem_union.mpr <|
          if hge : t ≤ ((T_pad.queriedSet x).filter fun i => inBlk (x i) = true).card then
            Or.inl (mem_filter.mpr ⟨hSub (mem_filter.mp hx).1, hge⟩)
          else Or.inr (mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hge⟩)).trans (card_union_le _ _)
      have hB_card : (univ.filter fun v : Fin n => inBlk v = true).card = 2 * t :=
        ((card_bij (fun (m : Fin (2 * t)) _ => (⟨a₀ + m.1, by omega⟩ : Fin n))
          (fun m _ => mem_filter.mpr ⟨mem_univ _, decide_eq_true (by dsimp; omega)⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun v hv => ⟨⟨v.1 - a₀, by have := of_decide_eq_true (mem_filter.mp hv).2; omega⟩, mem_univ _,
            Fin.ext (by have := of_decide_eq_true (mem_filter.mp hv).2; dsimp; omega)⟩)).symm.trans (by simp))
      have hgood_tot : 4 ^ t * X_good.card < factorial n := by
        have hge1 := unif_hit_card_eq_firstR (t := t) hr_le_n hunif_st (PermInputs n)
          (fun σ _ x hx => mem_filter.mpr ⟨mem_univ _, decide_eq_true ((bij_perm hx).comp σ.bijective)⟩) inBlk
        have hM' : (0 : ℚ) < (factorial n : ℚ) := by exact_mod_cast Nat.factorial_pos n
        have hdf : (0 : ℚ) < (descFactorial n t : ℚ) := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
        have h1 : (X_good.card : ℚ) / (factorial n : ℚ) ≤
            (choose r t : ℚ) * (descFactorial (2 * t) t : ℚ) / (descFactorial n t : ℚ) := by
          rw [div_le_div_iff₀ hM' hdf]; exact_mod_cast (hge1 ▸ permInputs_block_hit_ub hr_le_n (by omega) inBlk hB_card)
        have hlt := (h1.trans (find1_falling_ratio_le hr_le_n (by omega) ht1
          ((by ring : 12 * r * (2 * t) = 24 * r * t).le.trans
            (Nat.mul_le_mul_right t (Nat.mul_div_le n 24))))).trans_lt (t_pow_div_12_fact_lt_quarter_pow ht1)
        rw [one_div, inv_pow, ← one_div, div_lt_div_iff₀ hM' (by positivity)] at hlt
        exact_mod_cast (by linarith : (4 : ℚ) ^ t * X_good.card < factorial n)
      have hbad_tot : 4 ^ t * X_bad.card ≤ factorial n := by
        rw [← card_permInputs n]; refine card_mul_le_of_path_fiber (4 ^ t) T_pad X_bad (PermInputs n) fun x₀ hx₀ => ?_
        have hx₀_hit := (mem_filter.mp hx₀).1; have hx₀_in := (mem_filter.mp hx₀_hit).1
        have hx₀_em := (mem_filter.mp hx₀_hit).2; have hb₀ := bij_perm (hSub hx₀_in)
        let Q_fs := T_pad.queriedSet x₀; let out₀ := P.stageList (j₀ * r) len₀ v₀ x₀
        have hQ_card : Q_fs.card = r :=
          (nodup_card_toFinset (hunif_st.queriedList_props x₀).2.1).trans (hunif_st.queriedList_props x₀).1
        have hout_len : 2 * t ≤ out₀.length := by simpa [out₀, sl, hx₀_em.1] using hx₀_em.2.2
        have hval_at : ∀ x ∈ X'', EmitsSlice j₀ a₀ v₀ x → T_pad.queriedValues x = T_pad.queriedValues x₀ →
            ∀ m : Fin (2 * t), x (out₀[m.1]'(by omega)) = ⟨a₀ + m.1, by omega⟩ := fun x hx hem hm m => by
          obtain ⟨suff, hsp⟩ := range_flatMap_split_prefix (sl x) hj₀
          have hev : sl x j₀ = out₀ := by
            dsimp only [sl, out₀]; rw [hem.1]
            simpa [T_pad, (hpad_st x).1, (hpad_st x₀).1, unfoldStageList_eval] using (samePath_props T_pad x x₀ hm).2.1
          have htot := hCorr x hx; rw [P.outputsList_eq_flatMap_stages T r L hTL x, hsp, hev] at htot
          have hget := congrArg (fun l => l[a₀ + m.1]?) htot; have hlp := hem.2.1
          rw [List.getElem?_eq_getElem (by simp only [List.length_map, List.length_append, hlp]; omega),
            List.getElem_map, List.getElem_append_left (by simp only [List.length_append, hlp]; omega),
            List.getElem_append_right (by omega), List.getElem?_eq_getElem (by simp; omega),
            List.getElem_finRange] at hget
          have hres := Option.some.inj hget
          have hidx : a₀ + m.1 - ((List.range j₀).flatMap (sl x)).length = m.1 := by omega
          simp only [hidx, Fin.cast_mk] at hres; exact hres
        let B_cards : Finset (Fin n) := (univ : Finset (Fin (2 * t))).image fun m => out₀[m.1]'(by omega)
        have hBc_eq : B_cards.card = 2 * t := by
          rw [card_image_of_injective _ fun m₁ m₂ he => Fin.ext (by
            have h1 := hval_at x₀ hx₀_in hx₀_em rfl m₁; have h2 := hval_at x₀ hx₀_in hx₀_em rfl m₂
            rw [he] at h1; have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega),
            card_univ, Fintype.card_fin]
        have hinter : (B_cards ∩ Q_fs).card < t := lt_of_le_of_lt (card_le_card fun i hi => by
          rw [mem_inter] at hi; rw [mem_filter]; refine ⟨hi.2, ?_⟩; obtain ⟨m, _, rfl⟩ := mem_image.mp hi.1
          rw [hval_at x₀ hx₀_in hx₀_em rfl m]; simp only [inBlk, decide_eq_true_eq]; omega) (mem_filter.mp hx₀).2
        obtain ⟨U_cl, hU_sub, hUc⟩ := exists_subset_card_eq
          (by have := card_sdiff_add_card_inter B_cards Q_fs; omega : t + 1 ≤ (B_cards \ Q_fs).card)
        let QU : Finset (Fin n) := Q_fs ∪ U_cl
        have hQUc : QU.card = r + t + 1 := by
          rw [card_union_of_disjoint (disjoint_iff_ne.mpr fun a ha b hb he => (mem_sdiff.mp (hU_sub hb)).2 (he ▸ ha)),
            hQ_card, hUc]; ring
        have hsub_ext : (X_bad.filter fun x => T_pad.queriedValues x = T_pad.queriedValues x₀) ⊆
            (PermInputs n).filter fun x => ∀ i : QU, x i.1 = x₀ i.1 := fun x hx => by
          rw [mem_filter] at hx ⊢; have hx_hit := (mem_filter.mp hx.1).1; have hx_in := (mem_filter.mp hx_hit).1
          refine ⟨hSub hx_in, fun ⟨i, hi⟩ => (mem_union.mp hi).elim
            (fun hiQ => (samePath_iff_agree_on_queriedSet T_pad x x₀).mp hx.2 i hiQ) fun hiU => by
              obtain ⟨m, _, rfl⟩ := mem_image.mp (mem_sdiff.mp (hU_sub hiU)).1
              exact (hval_at x hx_in (mem_filter.mp hx_hit).2 hx.2 m).trans (hval_at x₀ hx₀_in hx₀_em rfl m).symm⟩
        rw [card_perm_path_fiber hunif_st (hSub hx₀_in)]
        calc 4 ^ t * (X_bad.filter fun x => T_pad.queriedValues x = T_pad.queriedValues x₀).card
            ≤ 4 ^ t * factorial (n - (r + t + 1)) := Nat.mul_le_mul_left _ <| (card_le_card hsub_ext).trans_eq <| by
              rw [card_permInputs_extending QU (fun i => x₀ i.1) (fun _ _ h => Subtype.ext (hb₀.1 h)), hQUc]
          _ ≤ descFactorial (n - r) (t + 1) * factorial ((n - r) - (t + 1)) := by
              rw [show (n - r) - (t + 1) = n - (r + t + 1) by dsimp [r]; omega]
              exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) (Nat.le_succ t)).trans
                (pow_le_descFactorial fun j hj => by dsimp [r]; omega))
          _ = factorial (n - r) := descFactorial_mul_factorial (by dsimp [r]; omega)
      have hcnt_lt : 4 ^ t * cnt3 ((j₀, a₀), v₀) < 2 * factorial n := by
        have := Nat.mul_le_mul_left (4 ^ t) hsplit_hit; rw [mul_add] at this; omega
      have hth_n2 : 10 * n ^ 2 * 2 ^ S < 9 * t * 4 ^ t :=
        threshold_nat_lt ((Nat.pow_le_pow_left (Nat.le_pow_clog (by omega : 1 < 2) n) 2).trans_eq
          (by rw [← pow_mul, mul_comm]))
      have hc1 : 18 * t * 4 ^ t * factorial n < 20 * n ^ 2 * 2 ^ S * factorial n :=
        calc 18 * t * 4 ^ t * factorial n = 4 ^ t * (18 * t * factorial n) := by ring
          _ ≤ (10 * n ^ 2 * 2 ^ S) * (4 ^ t * cnt3 ((j₀, a₀), v₀)) :=
              (Nat.mul_le_mul_left _ hlow_cnt).trans_eq (by ring)
          _ < (10 * n ^ 2 * 2 ^ S) * (2 * factorial n) := Nat.mul_lt_mul_of_pos_left hcnt_lt (by positivity)
          _ = 20 * n ^ 2 * 2 ^ S * factorial n := by ring
      have hc2 : 20 * n ^ 2 * 2 ^ S * factorial n < 18 * t * 4 ^ t * factorial n :=
        Nat.mul_lt_mul_of_pos_right ((by ring : 20 * n ^ 2 * 2 ^ S = 2 * (10 * n ^ 2 * 2 ^ S)) ▸
          (by ring : 18 * t * 4 ^ t = 2 * (9 * t * 4 ^ t)) ▸ Nat.mul_lt_mul_of_pos_left hth_n2 (by omega))
          (Nat.factorial_pos n)
      omega
    have hL5 : 5 ≤ L := by by_contra h; have : 2 * t * L ≤ 2 * t * 4 := Nat.mul_le_mul_left _ (by omega); omega
    have hT_ge : (L - 1) * r ≤ T := by
      have := Nat.div_mul_le_self (T + (r - 1)) r; rw [Nat.sub_mul, Nat.one_mul]; dsimp only [L] at this ⊢; omega
    have hr36 : n ≤ 36 * r := by
      have := Nat.div_add_mod n 24; have := Nat.mod_lt n (by omega : 0 < 24); dsimp only [r] at hr_pos ⊢; omega
    have hL2 : n ≤ 4 * t * (L - 1) :=
      hL_gt.le.trans ((Nat.mul_le_mul_left (2 * t) (by omega : L ≤ 2 * (L - 1))).trans_eq (by ring))
    have hrat : (n : ℚ) ^ 2 ≤ 432 * (((S + clog 2 n + 1 : ℕ) : ℚ) * T) := by
      exact_mod_cast (calc n ^ 2 = n * n := sq n
        _ ≤ (4 * t * (L - 1)) * (36 * r) := Nat.mul_le_mul hL2 hr36
        _ = 144 * t * ((L - 1) * r) := by ring
        _ ≤ 144 * (3 * (S + clog 2 n + 1)) * T := Nat.mul_le_mul (Nat.mul_le_mul_left 144 ht_ub) hT_ge
        _ = 432 * ((S + clog 2 n + 1) * T) := by ring)
    linarith [sq_nonneg (n : ℚ)]
/-- **`Theorem 1` Deterministic (`cc18_thm1_find1_det_timespace_lb`):** For `n ≥ 48`, `S ≥ 0`,
solving `OrderedFind1` in space `S` and length `T` requires `(1 / 1000) · n ^ 2 ≤ (S + ⌈log₂ n⌉ + 1) · T`. -/
theorem cc18_thm1_find1_det_timespace_lb {n S T : ℕ} {St : Type*} [Fintype St]
    (hn : 48 ≤ n) (P : MultiOutQBP n (Fin n) (Fin n) St) (hSp : P.HasSpace S) (hSol : SolvesOrderedFind1 P T) :
    (1 / 1000 : ℚ) * (n : ℚ) ^ 2 ≤ ((S + clog 2 n + 1 : ℕ) : ℚ) * (T : ℚ) :=
  cc18_thm1_orderedFind1_9_10_timespace_lb hn P hSp (PermInputs n) Subset.rfl (by omega) hSol
end PNP.CC18MultiOutputBPAndFind1Core

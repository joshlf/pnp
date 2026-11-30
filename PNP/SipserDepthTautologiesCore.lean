/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.ParisWilkieAC0FregeCore
import PNP.PigeonholeTreeResolution
import PNP.AC0FregeTseitinCore

/-!
# Alternating Sipser Formulas, `B`-ary Constant-Depth Exact Counting, & Depth-Budgeted `AC⁰`-Frege

Constructs the depth-calibrated formula and `B`-ary exact-counting derivability engine underlying
the strict infinite depth-by-depth hierarchy inside constant-depth `AC⁰`-Frege (following Krajíček
1994, Impagliazzo–Krajíček 2002, Pitassi–Rossman–Servedio–Tan *STOC* 2016 / *SIAM J. Comput.*, and
Håstad *JACM* 2020), completely constructively within `[propext, Quot.sound]`.

Prior-art attribution:
- `cslib-frontier` (`Boolean/Hastad.lean` for circuit switching, `Logics/Propositional/Frege.lean`).

## Main Components

1. **Alternating Sipser Formulas (`Section 1`):**
   - `sipserFormula d w topOr`: classical alternating read-once `⋁`/`⋀` Sipser tree of depth `d`
     and uniform fan-in `w` inside XOR-free `AC02Formula (w ^ d)`, with exact depth, size, and
     alternating quantifier evaluation lemmas.
2. **`B`-ary Constant-Depth Exact-Counting Formulas (`Section 2`):**
   - `tuplesWithSum k cap c` and `baryCount B leaves h off c`: height-`h`, branching-factor-`B`
     constant-depth exact-counting formulas of depth `≤ 2 * h + 1` and explicit closed-form AST
     size bound `(s₀ + 1) * (4 * B ^ h) ^ (h * B)` (`baryCount_size_le_pow`).
3. **Depth-Budgeted `AC⁰`-Frege Sequent Derivability (`Section 3`):**
   - `AC0DerivesL cnf d avail w Ss k` and `AC0Derives`: DAG-sharing derivability calculus enforcing
     simultaneous formula-depth (`≤ d`), per-sequent size (`≤ w`), and step-count (`≤ k`) budgets,
     with full Gentzen `PK` rules and constructive extraction `AC0Derives.toRefutation`.
4. **Depth-`(2 * K + 1)` `B`-ary Counting Derivation Combinators (`Section 4`):**
   - Proves `baryCount_totality`, `baryCount_exclusivity`, `baryCount_inc_single_leaf`,
     `baryCount_all_false`, and `baryCount_active_true` together with closed-form polynomial-in-`B^K`
     width and step budgets (`baryW_le_pow`, `totSteps_le_pow`, `exclSteps_le_pow`, `incSteps_le_pow`,
     `allFalseSteps_le_pow`, `activeTrueSteps_le_pow`), assembled in `PNP.SipserDepthPHPUpperBound`
     to obtain subexponential `PHP` refutations and polynomial-size `depthSepCNF` refutations.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SipserDepthTautologies

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregeTseitinCore

/-! ## Section 1: Formula Helpers & Alternating Sipser Formulas -/

private theorem evalAnd_eq_all_loc {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
    AC02Formula.eval.evalAnd a fs = fs.all (AC02Formula.eval a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [AC02Formula.eval.evalAnd, ih]

private theorem evalOr_eq_any_loc {n : Nat} (a : Assignment n) (fs : List (AC02Formula n)) :
    AC02Formula.eval.evalOr a fs = fs.any (AC02Formula.eval a) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [AC02Formula.eval.evalOr, ih]

private theorem allNoXor_eq_all_loc {n : Nat} (fs : List (AC02Formula n)) :
    AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [AC02Formula.hasNoXor.allNoXor, ih]

/-- Every element of `fs` has depth at most `maxDepth fs`. -/
theorem depth_le_maxDepth_loc {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (f : AC02Formula n),
      f ∈ fs → f.depth ≤ AC02Formula.depth.maxDepth fs
  | [], _, h => by cases h
  | g :: gs, f, h => by
      dsimp only [AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (depth_le_maxDepth_loc gs f hrest) (Nat.le_max_right _ _)

/-- `maxDepth fs ≤ b` iff every formula in `fs` has depth at most `b`. -/
theorem maxDepth_le_iff_loc {n : Nat} (fs : List (AC02Formula n)) (b : Nat) :
    AC02Formula.depth.maxDepth fs ≤ b ↔ ∀ f ∈ fs, f.depth ≤ b := by
  induction fs with
  | nil => simp [AC02Formula.depth.maxDepth]
  | cons f fs ih =>
      simp only [AC02Formula.depth.maxDepth, Nat.max_le, ih]
      constructor
      · rintro ⟨hf, hfs⟩ g hg
        rcases List.mem_cons.mp hg with rfl | hr
        · exact hf
        · exact hfs g hr
      · intro hall
        exact ⟨hall f List.mem_cons_self, fun g hg => hall g (List.mem_cons_of_mem _ hg)⟩

/-- `sumSize` is bounded by `fs.length * b` when every formula in `fs` has size at most `b`. -/
theorem sumSize_le_length_mul_loc {n : Nat} (fs : List (AC02Formula n)) (b : Nat)
    (h : ∀ f ∈ fs, f.size ≤ b) :
    AC02Formula.size.sumSize fs ≤ fs.length * b := by
  induction fs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons f fs ih =>
      simp only [AC02Formula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hf := h f List.mem_cons_self
      have hfs := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      omega

/-- `sumSize` distributes over list append. -/
theorem sumSize_append_loc {n : Nat} (xs ys : List (AC02Formula n)) :
    AC02Formula.size.sumSize (xs ++ ys) =
      AC02Formula.size.sumSize xs + AC02Formula.size.sumSize ys := by
  induction xs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons x xs ih =>
      simp only [List.cons_append, AC02Formula.size.sumSize, ih]
      omega

/-- Rename variables in an `AC02Formula n` via `f : Fin n → Fin m`. -/
def renameAC02 {n m : Nat} (f : Fin n → Fin m) (φ : AC02Formula n) : AC02Formula m :=
  substAC02 (fun v => .var (f v)) φ

/-- `renameAC02` preserves XOR-freeness. -/
theorem renameAC02_hasNoXor {n m : Nat} (f : Fin n → Fin m) {φ : AC02Formula n}
    (h : φ.hasNoXor = true) : (renameAC02 f φ).hasNoXor = true :=
  substAC02_hasNoXor _ (fun _ => rfl) φ h

/-- `renameAC02` preserves formula depth (`≤`). -/
theorem renameAC02_depth_le {n m : Nat} (f : Fin n → Fin m) (φ : AC02Formula n) :
    (renameAC02 f φ).depth ≤ φ.depth := by
  have h := substAC02_depth_le (fun v => (AC02Formula.var (f v) : AC02Formula m)) 0
    (fun _ => Nat.le_refl 0) φ
  simpa [renameAC02] using h

/-- `renameAC02` preserves exact formula depth. -/
theorem renameAC02_depth_eq {n m : Nat} (f : Fin n → Fin m) :
    ∀ φ : AC02Formula n, (renameAC02 f φ).depth = φ.depth
  | .var _ => rfl
  | .const _ => rfl
  | .neg ψ => by
      dsimp only [renameAC02, substAC02, AC02Formula.depth]
      exact renameAC02_depth_eq f ψ
  | .andList fs => by
      dsimp only [renameAC02, substAC02, AC02Formula.depth]
      congr 1
      exact maxDepth_substList_var f fs (fun g _ => renameAC02_depth_eq f g)
  | .orList fs => by
      dsimp only [renameAC02, substAC02, AC02Formula.depth]
      congr 1
      exact maxDepth_substList_var f fs (fun g _ => renameAC02_depth_eq f g)
  | .xorList fs => by
      dsimp only [renameAC02, substAC02, AC02Formula.depth]
      congr 1
      exact maxDepth_substList_var f fs (fun g _ => renameAC02_depth_eq f g)
where
  maxDepth_substList_var (f : Fin n → Fin m) :
      ∀ (fs : List (AC02Formula n)),
        (∀ g ∈ fs, (renameAC02 f g).depth = g.depth) →
        AC02Formula.depth.maxDepth (substAC02.substList (fun v => .var (f v)) fs) =
          AC02Formula.depth.maxDepth fs
    | [], _ => rfl
    | g :: gs, ih => by
        dsimp only [substAC02.substList, AC02Formula.depth.maxDepth]
        have hg : (substAC02 (fun v => AC02Formula.var (f v)) g).depth = g.depth :=
          ih g List.mem_cons_self
        rw [hg, maxDepth_substList_var f gs (fun x hx => ih x (List.mem_cons_of_mem _ hx))]

/-- `renameAC02` preserves formula size (`≤`). -/
theorem renameAC02_size_le {n m : Nat} (f : Fin n → Fin m) (φ : AC02Formula n) :
    (renameAC02 f φ).size ≤ φ.size := by
  have h := substAC02_size_le (fun v => (AC02Formula.var (f v) : AC02Formula m)) 1
    (Nat.le_refl 1) (fun _ => Nat.le_refl 1) φ
  simpa [renameAC02] using h

/-- Semantic pullback of `renameAC02`. -/
theorem renameAC02_eval {n m : Nat} (f : Fin n → Fin m) (a : Assignment m) (φ : AC02Formula n) :
    (renameAC02 f φ).eval a = φ.eval (fun v => a (f v)) :=
  substAC02_eval (fun v => .var (f v)) a φ

/-- Index embedding of child block `i : Fin w` and leaf `j : Fin (w ^ d)` into `Fin (w ^ (d + 1))`. -/
def sipserChildIdx (d w : Nat) (i : Fin w) (j : Fin (w ^ d)) : Fin (w ^ (d + 1)) :=
  ⟨i.val * w ^ d + j.val, by
    rw [Nat.pow_succ']
    have hi : (i.val + 1) * w ^ d ≤ w * w ^ d := Nat.mul_le_mul_right (w ^ d) i.isLt
    rw [Nat.add_mul, Nat.one_mul] at hi
    omega⟩

/-- Classical alternating read-once Sipser formula of depth `d` and uniform fan-in `w` over
`w ^ d` variables (`topOr = true` puts `⋁` at the root, `false` puts `⋀` at the root). -/
def sipserFormula : (d w : Nat) → Bool → AC02Formula (w ^ d)
  | 0, _, _ => .var ⟨0, by simp⟩
  | d + 1, w, true =>
      .orList ((List.finRange w).map fun i =>
        renameAC02 (sipserChildIdx d w i) (sipserFormula d w false))
  | d + 1, w, false =>
      .andList ((List.finRange w).map fun i =>
        renameAC02 (sipserChildIdx d w i) (sipserFormula d w true))

/-- Every alternating Sipser formula is XOR-free (`hasNoXor = true`). -/
theorem sipserFormula_hasNoXor : ∀ (d w : Nat) (b : Bool), (sipserFormula d w b).hasNoXor = true
  | 0, _, _ => rfl
  | d + 1, w, true => by
      dsimp only [sipserFormula, AC02Formula.hasNoXor]
      rw [allNoXor_eq_all_loc, List.all_map, List.all_eq_true]
      intro i _
      exact renameAC02_hasNoXor _ (sipserFormula_hasNoXor d w false)
  | d + 1, w, false => by
      dsimp only [sipserFormula, AC02Formula.hasNoXor]
      rw [allNoXor_eq_all_loc, List.all_map, List.all_eq_true]
      intro i _
      exact renameAC02_hasNoXor _ (sipserFormula_hasNoXor d w true)

/-- For `w ≥ 1`, `sipserFormula d w b` has exact alternation depth `d`. -/
theorem sipserFormula_depth (w : Nat) (hw : 1 ≤ w) :
    ∀ (d : Nat) (b : Bool), (sipserFormula d w b).depth = d
  | 0, _ => rfl
  | d + 1, b => by
      have hmax : ∀ (b' : Bool),
          AC02Formula.depth.maxDepth
            ((List.finRange w).map fun i =>
              renameAC02 (sipserChildIdx d w i) (sipserFormula d w b')) = d := by
        intro b'
        apply Nat.le_antisymm
        · refine (maxDepth_le_iff_loc _ d).mpr fun f hf => ?_
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
          rw [renameAC02_depth_eq, sipserFormula_depth w hw d b']
        · have hmem : renameAC02 (sipserChildIdx d w ⟨0, hw⟩) (sipserFormula d w b') ∈
              (List.finRange w).map fun i =>
                renameAC02 (sipserChildIdx d w i) (sipserFormula d w b') :=
            List.mem_map_of_mem (List.mem_finRange _)
          have hge := depth_le_maxDepth_loc _ _ hmem
          rwa [renameAC02_depth_eq, sipserFormula_depth w hw d b'] at hge
      cases b with
      | true =>
          dsimp only [sipserFormula, AC02Formula.depth]
          rw [hmax false]; omega
      | false =>
          dsimp only [sipserFormula, AC02Formula.depth]
          rw [hmax true]; omega

/-- Upper bound on the AST size of `sipserFormula d w b`: `≤ (w + 1) ^ d` for all `d, w`. -/
theorem sipserFormula_size_le : ∀ (d w : Nat) (b : Bool),
    (sipserFormula d w b).size ≤ (w + 1) ^ d
  | 0, _, _ => Nat.le_refl 1
  | d + 1, w, b => by
      have hsum : ∀ b' : Bool,
          AC02Formula.size.sumSize
            ((List.finRange w).map fun i =>
              renameAC02 (sipserChildIdx d w i) (sipserFormula d w b')) ≤
            w * (w + 1) ^ d := by
        intro b'
        have h := sumSize_le_length_mul_loc
          ((List.finRange w).map fun i =>
            renameAC02 (sipserChildIdx d w i) (sipserFormula d w b'))
          ((w + 1) ^ d)
          (fun f hf => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
            exact Nat.le_trans (renameAC02_size_le _ _) (sipserFormula_size_le d w b'))
        simpa [List.length_map, List.length_finRange] using h
      have hpow : 1 ≤ (w + 1) ^ d := Nat.one_le_pow d (w + 1) (Nat.succ_pos w)
      have hexp : (w + 1) ^ (d + 1) = w * (w + 1) ^ d + (w + 1) ^ d := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      cases b with
      | true =>
          dsimp only [sipserFormula, AC02Formula.size]
          have hs := hsum false
          omega
      | false =>
          dsimp only [sipserFormula, AC02Formula.size]
          have hs := hsum true
          omega

/-- Existential evaluation law for an OR-rooted Sipser formula. -/
theorem sipserFormula_eval_or (d w : Nat) (a : Assignment (w ^ (d + 1))) :
    (sipserFormula (d + 1) w true).eval a = true ↔
      ∃ i : Fin w, (sipserFormula d w false).eval (fun j => a (sipserChildIdx d w i j)) = true := by
  dsimp only [sipserFormula, AC02Formula.eval]
  rw [evalOr_eq_any_loc, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, by simpa [Function.comp_apply, renameAC02_eval] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, List.mem_finRange i, by simpa [Function.comp_apply, renameAC02_eval] using hi⟩

/-- Universal evaluation law for an AND-rooted Sipser formula. -/
theorem sipserFormula_eval_and (d w : Nat) (a : Assignment (w ^ (d + 1))) :
    (sipserFormula (d + 1) w false).eval a = true ↔
      ∀ i : Fin w, (sipserFormula d w true).eval (fun j => a (sipserChildIdx d w i j)) = true := by
  dsimp only [sipserFormula, AC02Formula.eval]
  rw [evalAnd_eq_all_loc, List.all_map, List.all_eq_true]
  constructor
  · intro h i
    simpa [Function.comp_apply, renameAC02_eval] using h i (List.mem_finRange i)
  · intro h i _
    simpa [Function.comp_apply, renameAC02_eval] using h i

/-! ## Section 2: `B`-ary Constant-Depth Exact-Counting Formulas (`baryCount`) -/

/-- Computable enumeration of all length-`k` natural-number lists with entries `≤ cap` whose sum
equals `c`. -/
def tuplesWithSum : (k cap c : Nat) → List (List Nat)
  | 0, _, c => if c = 0 then [[]] else []
  | k + 1, cap, c =>
      (List.range (min cap c + 1)).flatMap fun x =>
        (tuplesWithSum k cap (c - x)).map (x :: ·)

/-- Exact membership specification for `tuplesWithSum k cap c`. -/
theorem mem_tuplesWithSum_iff : ∀ (k cap c : Nat) (t : List Nat),
    t ∈ tuplesWithSum k cap c ↔
      t.length = k ∧ (∀ x ∈ t, x ≤ cap) ∧ t.sum = c
  | 0, cap, c, t => by
      dsimp only [tuplesWithSum]
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, (fun _ h => by cases h), rfl⟩
        · rintro ⟨hl, _, _⟩; exact List.eq_nil_of_length_eq_zero hl
      · simp only [hc, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨hl, _, hs⟩
        have hnil := List.eq_nil_of_length_eq_zero hl
        subst hnil
        exact hc hs.symm
  | k + 1, cap, c, t => by
      dsimp only [tuplesWithSum]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, hm⟩
        have hxle : x ≤ min cap c := by
          have := List.mem_range.mp hx
          omega
        obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hlen, hall, hsum⟩ := (mem_tuplesWithSum_iff k cap (c - x) rest).mp hrest
        refine ⟨by simp [hlen], fun y hy => ?_, by simp only [List.sum_cons]; omega⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact Nat.le_trans hxle (Nat.min_le_left _ _)
        · exact hall y hyr
      · rintro ⟨hlen, hall, hsum⟩
        cases t with
        | nil => simp at hlen
        | cons x rest =>
            simp only [List.length_cons, List.sum_cons] at hlen hsum
            have hxcap : x ≤ cap := hall x List.mem_cons_self
            have hxc : x ≤ c := by omega
            refine ⟨x, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨rest, ?_, rfl⟩⟩
            exact (mem_tuplesWithSum_iff k cap (c - x) rest).mpr
              ⟨by omega, fun y hy => hall y (List.mem_cons_of_mem _ hy), by omega⟩

private theorem flatMap_length_le_mul {α β : Type} (l : List α) (f : α → List β) (m : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ m) :
    (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

/-- Cardinality upper bound: `(tuplesWithSum k cap c).length ≤ (cap + 1) ^ k`. -/
theorem tuplesWithSum_length_le : ∀ (k cap c : Nat),
    (tuplesWithSum k cap c).length ≤ (cap + 1) ^ k
  | 0, _, c => by
      dsimp only [tuplesWithSum]
      split_ifs <;> simp
  | k + 1, cap, c => by
      dsimp only [tuplesWithSum]
      have h1 := flatMap_length_le_mul (List.range (min cap c + 1))
        (fun x => (tuplesWithSum k cap (c - x)).map (x :: ·)) ((cap + 1) ^ k)
        (fun x _ => by rw [List.length_map]; exact tuplesWithSum_length_le k cap (c - x))
      rw [List.length_range] at h1
      have hmin : min cap c + 1 ≤ cap + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1
      calc _ ≤ (min cap c + 1) * (cap + 1) ^ k := h1
        _ ≤ (cap + 1) * (cap + 1) ^ k := Nat.mul_le_mul_right _ hmin
        _ = (cap + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- `B`-ary constant-depth exact-counting tree formula asserting that exactly `c` formulas among
`leaves off, ..., leaves (off + B ^ h - 1)` evaluate to `true`. -/
def baryCount {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n) :
    (h off c : Nat) → AC02Formula n
  | 0, off, 0 => .neg (leaves off)
  | 0, off, 1 => leaves off
  | 0, _, _ + 2 => .const false
  | h + 1, off, c =>
      .orList ((tuplesWithSum B (B ^ h) c).map fun t =>
        .andList ((List.range B).map fun j =>
          baryCount B leaves h (off + j * B ^ h) (t.getD j 0)))

/-- Conjunction child formula of `baryCount` for a specific `B`-tuple `t` of sub-counts. -/
def baryTupleForm {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n) (h off : Nat)
    (t : List Nat) : AC02Formula n :=
  .andList ((List.range B).map fun j =>
    baryCount B leaves h (off + j * B ^ h) (t.getD j 0))

/-- Unfolding identity: `baryCount B leaves (h + 1) off c` is the disjunction of `baryTupleForm`
over `tuplesWithSum B (B ^ h) c`. -/
theorem baryCount_succ_eq {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n) (h off c : Nat) :
    baryCount B leaves (h + 1) off c =
      .orList ((tuplesWithSum B (B ^ h) c).map (baryTupleForm B leaves h off)) := rfl

/-- `baryCount` preserves XOR-freeness whenever every leaf formula is XOR-free. -/
theorem baryCount_hasNoXor {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n)
    (hleaves : ∀ i, (leaves i).hasNoXor = true) :
    ∀ (h off c : Nat), (baryCount B leaves h off c).hasNoXor = true
  | 0, off, 0 => hleaves off
  | 0, off, 1 => hleaves off
  | 0, _, _ + 2 => rfl
  | h + 1, off, c => by
      dsimp only [baryCount, AC02Formula.hasNoXor]
      rw [allNoXor_eq_all_loc, List.all_map, List.all_eq_true]
      intro t _
      dsimp only [Function.comp_apply, AC02Formula.hasNoXor]
      rw [allNoXor_eq_all_loc, List.all_map, List.all_eq_true]
      intro j _
      exact baryCount_hasNoXor B leaves hleaves h (off + j * B ^ h) (t.getD j 0)

/-- `baryTupleForm` is XOR-free whenever every leaf formula is XOR-free. -/
theorem baryTupleForm_hasNoXor {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n)
    (hleaves : ∀ i, (leaves i).hasNoXor = true) (h off : Nat) (t : List Nat) :
    (baryTupleForm B leaves h off t).hasNoXor = true := by
  dsimp only [baryTupleForm, AC02Formula.hasNoXor]
  rw [allNoXor_eq_all_loc, List.all_map, List.all_eq_true]
  intro j _
  exact baryCount_hasNoXor B leaves hleaves h (off + j * B ^ h) (t.getD j 0)

/-- Depth bound: if every leaf has depth `≤ 1`, then `(baryCount B leaves h off c).depth ≤ 2 * h + 1`. -/
theorem baryCount_depth_le {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n)
    (hleaves : ∀ i, (leaves i).depth ≤ 1) :
    ∀ (h off c : Nat), (baryCount B leaves h off c).depth ≤ 2 * h + 1
  | 0, off, 0 => by simpa [baryCount, AC02Formula.depth] using hleaves off
  | 0, off, 1 => by simpa [baryCount] using hleaves off
  | 0, _, _ + 2 => by simp [baryCount, AC02Formula.depth]
  | h + 1, off, c => by
      dsimp only [baryCount, AC02Formula.depth]
      have hm : AC02Formula.depth.maxDepth
          ((tuplesWithSum B (B ^ h) c).map fun t =>
            AC02Formula.andList ((List.range B).map fun j =>
              baryCount B leaves h (off + j * B ^ h) (t.getD j 0))) ≤ 2 * h + 2 := by
        refine (maxDepth_le_iff_loc _ _).mpr fun f hf => ?_
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
        dsimp only [AC02Formula.depth]
        have hm2 : AC02Formula.depth.maxDepth
            ((List.range B).map fun j =>
              baryCount B leaves h (off + j * B ^ h) (t.getD j 0)) ≤ 2 * h + 1 := by
          refine (maxDepth_le_iff_loc _ _).mpr fun g hg => ?_
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
          exact baryCount_depth_le B leaves hleaves h (off + j * B ^ h) (t.getD j 0)
        omega
      omega

/-- Depth bound for `baryTupleForm`: `≤ 2 * h + 2`. -/
theorem baryTupleForm_depth_le {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n)
    (hleaves : ∀ i, (leaves i).depth ≤ 1) (h off : Nat) (t : List Nat) :
    (baryTupleForm B leaves h off t).depth ≤ 2 * h + 2 := by
  dsimp only [baryTupleForm, AC02Formula.depth]
  have hm : AC02Formula.depth.maxDepth
      ((List.range B).map fun j =>
        baryCount B leaves h (off + j * B ^ h) (t.getD j 0)) ≤ 2 * h + 1 := by
    refine (maxDepth_le_iff_loc _ _).mpr fun g hg => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    exact baryCount_depth_le B leaves hleaves h (off + j * B ^ h) (t.getD j 0)
  omega

/-- Recursive AST size bound for `baryCount B leaves h off c`. -/
def barySizeBound (B s₀ : Nat) : Nat → Nat
  | 0 => s₀ + 1
  | h + 1 => 1 + (B ^ h + 1) ^ B * (1 + B * barySizeBound B s₀ h)

/-- Positivity: `1 ≤ barySizeBound B s₀ h`. -/
theorem barySizeBound_pos (B s₀ : Nat) : ∀ h : Nat, 1 ≤ barySizeBound B s₀ h
  | 0 => by dsimp only [barySizeBound]; omega
  | h + 1 => by dsimp only [barySizeBound]; omega

/-- Monotonicity of `barySizeBound` in height `h`. -/
theorem barySizeBound_mono (B s₀ : Nat) (hB : 1 ≤ B) :
    ∀ {h₁ h₂ : Nat}, h₁ ≤ h₂ → barySizeBound B s₀ h₁ ≤ barySizeBound B s₀ h₂ := by
  intro h₁ h₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      rename_i m _
      have h1 : 1 ≤ (B ^ m + 1) ^ B := Nat.one_le_pow B (B ^ m + 1) (Nat.succ_pos _)
      have h2 : barySizeBound B s₀ m ≤ 1 + B * barySizeBound B s₀ m := by
        have := Nat.le_mul_of_pos_left (barySizeBound B s₀ m) hB
        omega
      have h3 : 1 + B * barySizeBound B s₀ m ≤
          (B ^ m + 1) ^ B * (1 + B * barySizeBound B s₀ m) :=
        Nat.le_mul_of_pos_left _ h1
      dsimp only [barySizeBound]
      omega

/-- Exact structural AST size bound for `baryCount B leaves h off c`. -/
theorem baryCount_size_le {n : Nat} (B s₀ : Nat) (leaves : Nat → AC02Formula n)
    (hleaves : ∀ i, (leaves i).size ≤ s₀) :
    ∀ (h off c : Nat), (baryCount B leaves h off c).size ≤ barySizeBound B s₀ h
  | 0, off, 0 => by
      dsimp only [baryCount, AC02Formula.size, barySizeBound]
      have := hleaves off; omega
  | 0, off, 1 => by
      dsimp only [baryCount, barySizeBound]
      have := hleaves off; omega
  | 0, _, _ + 2 => by dsimp only [baryCount, AC02Formula.size, barySizeBound]; omega
  | h + 1, off, c => by
      dsimp only [baryCount, AC02Formula.size, barySizeBound]
      have hinner : ∀ t : List Nat,
          (AC02Formula.andList ((List.range B).map fun j =>
            baryCount B leaves h (off + j * B ^ h) (t.getD j 0))).size ≤
            1 + B * barySizeBound B s₀ h := by
        intro t
        dsimp only [AC02Formula.size]
        have hs := sumSize_le_length_mul_loc
          ((List.range B).map fun j =>
            baryCount B leaves h (off + j * B ^ h) (t.getD j 0))
          (barySizeBound B s₀ h)
          (fun g hg => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
            exact baryCount_size_le B s₀ leaves hleaves h (off + j * B ^ h) (t.getD j 0))
        rw [List.length_map, List.length_range] at hs
        omega
      have houter := sumSize_le_length_mul_loc
        ((tuplesWithSum B (B ^ h) c).map fun t =>
          AC02Formula.andList ((List.range B).map fun j =>
            baryCount B leaves h (off + j * B ^ h) (t.getD j 0)))
        (1 + B * barySizeBound B s₀ h)
        (fun f hf => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf; exact hinner t)
      rw [List.length_map] at houter
      have htlen := tuplesWithSum_length_le B (B ^ h) c
      have hmul := Nat.mul_le_mul_right (1 + B * barySizeBound B s₀ h) htlen
      omega

/-- AST size bound for `baryTupleForm`: `≤ barySizeBound B s₀ (h + 1)`. -/
theorem baryTupleForm_size_le {n : Nat} (B s₀ : Nat) (leaves : Nat → AC02Formula n)
    (hleaves : ∀ i, (leaves i).size ≤ s₀) (h off : Nat) (t : List Nat) :
    (baryTupleForm B leaves h off t).size ≤ barySizeBound B s₀ (h + 1) := by
  dsimp only [baryTupleForm, AC02Formula.size, barySizeBound]
  have hs := sumSize_le_length_mul_loc
    ((List.range B).map fun j =>
      baryCount B leaves h (off + j * B ^ h) (t.getD j 0))
    (barySizeBound B s₀ h)
    (fun g hg => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      exact baryCount_size_le B s₀ leaves hleaves h (off + j * B ^ h) (t.getD j 0))
  rw [List.length_map, List.length_range] at hs
  have h1 : 1 ≤ (B ^ h + 1) ^ B := Nat.one_le_pow B (B ^ h + 1) (Nat.succ_pos _)
  have h2 := Nat.le_mul_of_pos_left (1 + B * barySizeBound B s₀ h) h1
  omega

private theorem four_mul_le_two_pow_mul_pow (B : Nat) (hB : 2 ≤ B) :
    4 * B ≤ 2 ^ B * B ^ B := by
  have h2 : 4 ≤ 2 ^ B := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
  have hBpow : B ≤ B ^ B := by
    calc B = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ B := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul h2 hBpow

/-- Closed-form upper bound on `barySizeBound B s₀ h`:
for `2 ≤ B`, `barySizeBound B s₀ h ≤ (s₀ + 1) * (4 * B ^ h) ^ (h * B)`. -/
theorem barySizeBound_le_pow (B s₀ : Nat) (hB : 2 ≤ B) :
    ∀ h : Nat, barySizeBound B s₀ h ≤ (s₀ + 1) * (4 * B ^ h) ^ (h * B)
  | 0 => by simp [barySizeBound]
  | h + 1 => by
      have ih := barySizeBound_le_pow B s₀ hB h
      have hSpos : 1 ≤ barySizeBound B s₀ h := barySizeBound_pos B s₀ h
      have hBh_pos : 1 ≤ B ^ h := Nat.one_le_pow h B (by omega)
      have hstep1 : barySizeBound B s₀ (h + 1) ≤
          4 * B * (B ^ h + 1) ^ B * barySizeBound B s₀ h := by
        dsimp only [barySizeBound]
        have h1 : 1 + B * barySizeBound B s₀ h ≤ 2 * B * barySizeBound B s₀ h := by
          have hpos : 1 ≤ B * barySizeBound B s₀ h := Nat.mul_pos (by omega) hSpos
          rw [Nat.mul_assoc 2 B (barySizeBound B s₀ h), Nat.two_mul]
          omega
        have h2 : (B ^ h + 1) ^ B * (1 + B * barySizeBound B s₀ h) ≤
            (B ^ h + 1) ^ B * (2 * B * barySizeBound B s₀ h) :=
          Nat.mul_le_mul_left _ h1
        have h3 : 1 ≤ (B ^ h + 1) ^ B * (2 * B * barySizeBound B s₀ h) :=
          Nat.mul_pos (Nat.one_le_pow B _ (Nat.succ_pos _))
            (Nat.mul_pos (by omega) hSpos)
        have h4 : 2 * ((B ^ h + 1) ^ B * (2 * B * barySizeBound B s₀ h)) =
            4 * B * (B ^ h + 1) ^ B * barySizeBound B s₀ h := by
          have h22 : 2 * (2 * B) = 4 * B := by omega
          calc 2 * ((B ^ h + 1) ^ B * (2 * B * barySizeBound B s₀ h))
              = (2 * (2 * B)) * (B ^ h + 1) ^ B * barySizeBound B s₀ h := by ac_rfl
            _ = 4 * B * (B ^ h + 1) ^ B * barySizeBound B s₀ h := by rw [h22]
        omega
      have hfactor : 4 * B * (B ^ h + 1) ^ B ≤ (4 * B ^ (h + 1)) ^ B := by
        have hBh1 : B ^ h + 1 ≤ 2 * B ^ h := by omega
        have hpow1 : (B ^ h + 1) ^ B ≤ 2 ^ B * (B ^ h) ^ B := by
          calc (B ^ h + 1) ^ B ≤ (2 * B ^ h) ^ B := Nat.pow_le_pow_left hBh1 B
            _ = 2 ^ B * (B ^ h) ^ B := Nat.mul_pow 2 (B ^ h) B
        have h4B : 4 * B * 2 ^ B ≤ 4 ^ B * B ^ B := by
          have h4 := four_mul_le_two_pow_mul_pow B hB
          calc 4 * B * 2 ^ B ≤ (2 ^ B * B ^ B) * 2 ^ B := Nat.mul_le_mul_right _ h4
            _ = (2 ^ B * 2 ^ B) * B ^ B := by ac_rfl
            _ = 4 ^ B * B ^ B := by rw [← Nat.mul_pow]
        calc 4 * B * (B ^ h + 1) ^ B
            ≤ 4 * B * (2 ^ B * (B ^ h) ^ B) := Nat.mul_le_mul_left _ hpow1
          _ = (4 * B * 2 ^ B) * (B ^ h) ^ B := by ac_rfl
          _ ≤ (4 ^ B * B ^ B) * (B ^ h) ^ B := Nat.mul_le_mul_right _ h4B
          _ = 4 ^ B * (B ^ B * (B ^ h) ^ B) := by rw [Nat.mul_assoc]
          _ = 4 ^ B * (B ^ (h + 1)) ^ B := by
              rw [← Nat.mul_pow, Nat.pow_succ, Nat.mul_comm (B ^ h) B]
          _ = (4 * B ^ (h + 1)) ^ B := (Nat.mul_pow 4 (B ^ (h + 1)) B).symm
      have hmono_base : 4 * B ^ h ≤ 4 * B ^ (h + 1) := by
        have hle : B ^ h ≤ B ^ (h + 1) := by
          rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.mul_le_mul_left 4 hle
      have hih_up : (4 * B ^ h) ^ (h * B) ≤ (4 * B ^ (h + 1)) ^ (h * B) :=
        Nat.pow_le_pow_left hmono_base (h * B)
      calc barySizeBound B s₀ (h + 1)
          ≤ (4 * B * (B ^ h + 1) ^ B) * barySizeBound B s₀ h := hstep1
        _ ≤ (4 * B ^ (h + 1)) ^ B * ((s₀ + 1) * (4 * B ^ h) ^ (h * B)) :=
            Nat.mul_le_mul hfactor ih
        _ ≤ (4 * B ^ (h + 1)) ^ B * ((s₀ + 1) * (4 * B ^ (h + 1)) ^ (h * B)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hih_up)
        _ = (s₀ + 1) * ((4 * B ^ (h + 1)) ^ (h * B) * (4 * B ^ (h + 1)) ^ B) := by ac_rfl
        _ = (s₀ + 1) * (4 * B ^ (h + 1)) ^ ((h + 1) * B) := by
            rw [← Nat.pow_add, Nat.add_mul h 1 B, Nat.one_mul]

/-- Local congruence: `baryCount B leaves h off c` depends only on `leaves i` for
`off ≤ i < off + B ^ h`. -/
theorem baryCount_congr {n : Nat} (B : Nat) (leaves₁ leaves₂ : Nat → AC02Formula n) :
    ∀ (h off c : Nat),
      (∀ i, off ≤ i → i < off + B ^ h → leaves₁ i = leaves₂ i) →
      baryCount B leaves₁ h off c = baryCount B leaves₂ h off c
  | 0, off, 0, h => by
      dsimp only [baryCount]
      exact congrArg AC02Formula.neg (h off (Nat.le_refl _) (by simp))
  | 0, off, 1, h => by
      dsimp only [baryCount]
      exact h off (Nat.le_refl _) (by simp)
  | 0, _, _ + 2, _ => rfl
  | h + 1, off, c, heq => by
      dsimp only [baryCount]
      congr 1
      apply List.map_congr_left
      intro t _
      congr 1
      apply List.map_congr_left
      intro j hj
      have hjlt : j < B := List.mem_range.mp hj
      refine baryCount_congr B leaves₁ leaves₂ h (off + j * B ^ h) (t.getD j 0) fun i hi1 hi2 => ?_
      apply heq i (by omega)
      have hmul : (j + 1) * B ^ h ≤ B * B ^ h := Nat.mul_le_mul_right (B ^ h) hjlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Exact count of `true` formulas among `leaves off, ..., leaves (off + len - 1)` under `a`. -/
def countLeaves {n : Nat} (leaves : Nat → AC02Formula n) (off len : Nat) (a : Assignment n) :
    Nat :=
  ((List.range len).filter fun k => (leaves (off + k)).eval a).length

private theorem countLeaves_append {n : Nat} (leaves : Nat → AC02Formula n)
    (off len₁ len₂ : Nat) (a : Assignment n) :
    countLeaves leaves off (len₁ + len₂) a =
      countLeaves leaves off len₁ a + countLeaves leaves (off + len₁) len₂ a := by
  dsimp only [countLeaves]
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 2
  apply List.filter_congr
  intro k _
  simp only [Function.comp_apply, Nat.add_assoc]

private theorem countLeaves_blocks {n : Nat} (leaves : Nat → AC02Formula n) (block : Nat)
    (a : Assignment n) :
    ∀ (r off : Nat),
      countLeaves leaves off (r * block) a =
        ((List.range r).map fun j => countLeaves leaves (off + j * block) block a).sum
  | 0, _ => by simp [countLeaves]
  | r + 1, off => by
      rw [Nat.add_mul, Nat.one_mul, countLeaves_append, countLeaves_blocks leaves block a r off,
        List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private theorem countLeaves_le {n : Nat} (leaves : Nat → AC02Formula n) (off len : Nat)
    (a : Assignment n) : countLeaves leaves off len a ≤ len := by
  dsimp only [countLeaves]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])

/-- Exact semantic correctness of `baryCount`: it evaluates to `true` iff `countLeaves = c`. -/
theorem baryCount_eval {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n) (a : Assignment n) :
    ∀ (h off c : Nat),
      (baryCount B leaves h off c).eval a = decide (countLeaves leaves off (B ^ h) a = c)
  | 0, off, 0 => by
      dsimp only [baryCount, AC02Formula.eval, countLeaves]
      simp only [Nat.pow_zero, List.range_one, List.filter_cons, List.filter_nil, Nat.add_zero]
      cases (leaves off).eval a <;> rfl
  | 0, off, 1 => by
      dsimp only [baryCount, countLeaves]
      simp only [Nat.pow_zero, List.range_one, List.filter_cons, List.filter_nil, Nat.add_zero]
      cases (leaves off).eval a <;> rfl
  | 0, off, c + 2 => by
      dsimp only [baryCount, AC02Formula.eval]
      have hle : countLeaves leaves off (B ^ 0) a ≤ 1 := by
        simpa using countLeaves_le leaves off 1 a
      exact (decide_eq_false (by omega)).symm
  | h + 1, off, c => by
      apply Bool.eq_iff_iff.mpr
      dsimp only [baryCount, AC02Formula.eval]
      rw [evalOr_eq_any_loc, List.any_map, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, hte⟩
        obtain ⟨htlen, _, htsum⟩ := (mem_tuplesWithSum_iff B (B ^ h) c t).mp ht
        dsimp only [Function.comp_apply, AC02Formula.eval] at hte
        rw [evalAnd_eq_all_loc, List.all_map, List.all_eq_true] at hte
        have hblock : countLeaves leaves off (B ^ (h + 1)) a =
            ((List.range B).map fun j => countLeaves leaves (off + j * B ^ h) (B ^ h) a).sum := by
          rw [Nat.pow_succ, Nat.mul_comm]
          exact countLeaves_blocks leaves (B ^ h) a B off
        rw [hblock, ← htsum]
        have heq_list : ((List.range B).map fun j =>
            countLeaves leaves (off + j * B ^ h) (B ^ h) a) = t := by
          apply List.ext_getElem (by rw [List.length_map, List.length_range, htlen])
          intro j hj1 hj2
          rw [List.length_map, List.length_range] at hj1
          rw [List.getElem_map, List.getElem_range]
          have hj := hte j (List.mem_range.mpr hj1)
          dsimp only [Function.comp_apply] at hj
          rw [baryCount_eval B leaves a h (off + j * B ^ h) (t.getD j 0), decide_eq_true_eq] at hj
          rw [hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
        rw [heq_list]
      · intro hcnt
        let t := (List.range B).map fun j => countLeaves leaves (off + j * B ^ h) (B ^ h) a
        have ht_mem : t ∈ tuplesWithSum B (B ^ h) c := by
          refine (mem_tuplesWithSum_iff B (B ^ h) c t).mpr ⟨by simp [t], fun x hx => ?_, ?_⟩
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
            exact countLeaves_le leaves (off + j * B ^ h) (B ^ h) a
          · dsimp only [t]
            rw [← countLeaves_blocks leaves (B ^ h) a B off, Nat.mul_comm, ← Nat.pow_succ]
            exact hcnt
        refine ⟨t, ht_mem, ?_⟩
        dsimp only [Function.comp_apply, AC02Formula.eval]
        rw [evalAnd_eq_all_loc, List.all_map, List.all_eq_true]
        intro j hj
        have hjlt : j < B := List.mem_range.mp hj
        dsimp only [Function.comp_apply]
        rw [baryCount_eval B leaves a h (off + j * B ^ h) (t.getD j 0), decide_eq_true_eq]
        have hget : t.getD j 0 = countLeaves leaves (off + j * B ^ h) (B ^ h) a := by
          have hjlt' : j < t.length := by simp [t, hjlt]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt', Option.getD_some]
          simp [t]
        rw [hget]

/-! ## Section 3: Depth-Budgeted `AC⁰`-Frege Sequent Derivability (`AC0DerivesL`) -/

private theorem ac0FregeRun_eq_append_map {n : Nat} (prev : List (AC0Sequent n))
    (steps : List (AC0FregeStep n)) :
    ac0FregeRun prev steps = prev ++ steps.map AC0FregeStep.sequent := by
  induction steps generalizing prev with
  | nil => simp [ac0FregeRun]
  | cons s ss ih =>
      rw [ac0FregeRun, ih (prev ++ [s.sequent]), List.map_cons, List.append_assoc,
        List.singleton_append]

private theorem list_find_idx_of_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ i : Nat, l[i]? = some x
  | [], h => by cases h
  | a :: as, h => by
      by_cases hxa : a = x
      · subst hxa; exact ⟨0, rfl⟩
      · rcases List.mem_cons.mp h with rfl | hrest
        · exact absurd rfl hxa
        · obtain ⟨i, hi⟩ := list_find_idx_of_mem hrest
          exact ⟨i + 1, hi⟩

/-- `AC0DerivesL cnf d avail w Ss k`: every valid trace over `cnf` containing all sequents in
`avail` extends by at most `k` valid steps of depth `≤ d` and size `≤ w` so that the extended
trace contains every sequent in `Ss`. -/
def AC0DerivesL {n : Nat} (cnf : CNF n) (d : Nat) (avail : List (AC0Sequent n)) (w : Nat)
    (Ss : List (AC0Sequent n)) (k : Nat) : Prop :=
  ∀ pre : List (AC0FregeStep n), ac0FregeStepsValid cnf [] pre = true →
    (∀ A ∈ avail, A ∈ pre.map AC0FregeStep.sequent) →
    ∃ ext : List (AC0FregeStep n),
      ac0FregeStepsValid cnf [] (pre ++ ext) = true ∧
      ext.length ≤ k ∧
      (∀ s ∈ ext, s.sequent.depth ≤ d) ∧
      (∀ s ∈ ext, s.sequent.size ≤ w) ∧
      ∀ S ∈ Ss, S ∈ (pre ++ ext).map AC0FregeStep.sequent

/-- Single-sequent specialization of `AC0DerivesL`. -/
abbrev AC0Derives {n : Nat} (cnf : CNF n) (d : Nat) (avail : List (AC0Sequent n)) (w : Nat)
    (S : AC0Sequent n) (k : Nat) : Prop :=
  AC0DerivesL cnf d avail w [S] k

section AC0DerivesRules

variable {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}

/-- Empty target list is derivable in `0` steps. -/
theorem AC0DerivesL.nil : AC0DerivesL cnf d avail w [] 0 := by
  intro pre hpre _
  exact ⟨[], by rw [List.append_nil]; exact hpre, Nat.le_refl 0,
    (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- Monotonicity of `AC0DerivesL` in available lines, depth, size, and step budget. -/
theorem AC0DerivesL.mono {d' w' k k' : Nat} {avail' Ss : List (AC0Sequent n)}
    (h : AC0DerivesL cnf d avail w Ss k)
    (hav : ∀ A ∈ avail, A ∈ avail') (hd : d ≤ d') (hw : w ≤ w') (hk : k ≤ k') :
    AC0DerivesL cnf d' avail' w' Ss k' := by
  intro pre hpre hav'
  obtain ⟨ext, hv, hl, hdp, hsz, hm⟩ := h pre hpre (fun A hA => hav' A (hav A hA))
  exact ⟨ext, hv, Nat.le_trans hl hk,
    fun s hs => Nat.le_trans (hdp s hs) hd,
    fun s hs => Nat.le_trans (hsz s hs) hw, hm⟩

/-- Weakening of the step budget only. -/
theorem AC0DerivesL.steps_le {k k' : Nat} {Ss : List (AC0Sequent n)}
    (h : AC0DerivesL cnf d avail w Ss k) (hk : k ≤ k') :
    AC0DerivesL cnf d avail w Ss k' :=
  h.mono (fun _ hA => hA) (Nat.le_refl d) (Nat.le_refl w) hk

/-- Already-available sequents are derivable in `0` steps. -/
theorem AC0DerivesL.of_avail {Ss : List (AC0Sequent n)} (h : ∀ S ∈ Ss, S ∈ avail) :
    AC0DerivesL cnf d avail w Ss 0 := by
  intro pre hpre hav
  exact ⟨[], by rw [List.append_nil]; exact hpre, Nat.le_refl 0,
    (fun _ hs => by cases hs), (fun _ hs => by cases hs),
    (fun S hS => by rw [List.append_nil]; exact hav S (h S hS))⟩

/-- Sequential composition of two target lists. -/
theorem AC0DerivesL.append {k₁ k₂ : Nat} {Ss Ts : List (AC0Sequent n)}
    (h₁ : AC0DerivesL cnf d avail w Ss k₁) (h₂ : AC0DerivesL cnf d avail w Ts k₂) :
    AC0DerivesL cnf d avail w (Ss ++ Ts) (k₁ + k₂) := by
  intro pre hpre hav
  obtain ⟨e₁, hv₁, hl₁, hd₁, hs₁, hm₁⟩ := h₁ pre hpre hav
  obtain ⟨e₂, hv₂, hl₂, hd₂, hs₂, hm₂⟩ := h₂ (pre ++ e₁) hv₁ (fun A hA => by
    rw [List.map_append]; exact List.mem_append_left _ (hav A hA))
  refine ⟨e₁ ++ e₂, by rw [← List.append_assoc]; exact hv₂,
    by rw [List.length_append]; omega, ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hd₁ s h
    · exact hd₂ s h
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hs₁ s h
    · exact hs₂ s h
  · intro S hS
    rw [← List.append_assoc]
    rcases List.mem_append.mp hS with h | h
    · rw [List.map_append]; exact List.mem_append_left _ (hm₁ S h)
    · exact hm₂ S h

/-- Discarding unneeded targets. -/
theorem AC0DerivesL.subset {k : Nat} {Ss Ts : List (AC0Sequent n)}
    (h : AC0DerivesL cnf d avail w Ss k) (hsub : ∀ T ∈ Ts, T ∈ Ss) :
    AC0DerivesL cnf d avail w Ts k := by
  intro pre hpre hav
  obtain ⟨ext, hv, hl, hdp, hsz, hm⟩ := h pre hpre hav
  exact ⟨ext, hv, hl, hdp, hsz, fun T hT => hm T (hsub T hT)⟩

/-- Lemma sharing (keeping derived lemmas in the target list). -/
theorem AC0DerivesL.chain_keep {k₁ k₂ : Nat} {Ss Ts : List (AC0Sequent n)}
    (h₁ : AC0DerivesL cnf d avail w Ss k₁)
    (h₂ : AC0DerivesL cnf d (Ss ++ avail) w Ts k₂) :
    AC0DerivesL cnf d avail w (Ss ++ Ts) (k₁ + k₂) := by
  intro pre hpre hav
  obtain ⟨e₁, hv₁, hl₁, hd₁, hs₁, hm₁⟩ := h₁ pre hpre hav
  obtain ⟨e₂, hv₂, hl₂, hd₂, hs₂, hm₂⟩ := h₂ (pre ++ e₁) hv₁ (fun A hA => by
    rcases List.mem_append.mp hA with h | h
    · exact hm₁ A h
    · rw [List.map_append]; exact List.mem_append_left _ (hav A h))
  refine ⟨e₁ ++ e₂, by rw [← List.append_assoc]; exact hv₂,
    by rw [List.length_append]; omega, ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hd₁ s h
    · exact hd₂ s h
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact hs₁ s h
    · exact hs₂ s h
  · intro S hS
    rw [← List.append_assoc]
    rcases List.mem_append.mp hS with h | h
    · rw [List.map_append]; exact List.mem_append_left _ (hm₁ S h)
    · exact hm₂ S h

/-- Lemma sharing: derived sequents become available lines for subsequent derivations. -/
theorem AC0DerivesL.chain {k₁ k₂ : Nat} {Ss Ts : List (AC0Sequent n)}
    (h₁ : AC0DerivesL cnf d avail w Ss k₁)
    (h₂ : AC0DerivesL cnf d (Ss ++ avail) w Ts k₂) :
    AC0DerivesL cnf d avail w Ts (k₁ + k₂) :=
  (AC0DerivesL.chain_keep h₁ h₂).subset (fun _ hT => List.mem_append_right _ hT)

/-- Derive a list of targets by combining per-element derivations over an arbitrary index list `xs`. -/
theorem AC0DerivesL.flatMap_map {α : Type} (xs : List α) (f : α → List (AC0Sequent n))
    (k : Nat) (h : ∀ x ∈ xs, AC0DerivesL cnf d avail w (f x) k) :
    AC0DerivesL cnf d avail w (xs.flatMap f) (xs.length * k) := by
  induction xs with
  | nil => simpa using (AC0DerivesL.nil (cnf := cnf) (d := d) (avail := avail) (w := w))
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h x List.mem_cons_self
      have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact (AC0DerivesL.append h1 h2).steps_le (by omega)

/-- Derive a list of single-sequent targets mapped over `xs`. -/
theorem AC0DerivesL.map {α : Type} (xs : List α) (f : α → AC0Sequent n) (k : Nat)
    (h : ∀ x ∈ xs, AC0Derives cnf d avail w (f x) k) :
    AC0DerivesL cnf d avail w (xs.map f) (xs.length * k) := by
  have hfm := AC0DerivesL.flatMap_map xs (fun x => [f x]) k h
  have heq : ∀ l : List α, l.flatMap (fun x => [f x]) = l.map f := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rwa [heq xs] at hfm

private theorem AC0Derives.push_one (step : List (AC0Sequent n) → AC0FregeStep n) (S : AC0Sequent n)
    (hseq : ∀ prev, (step prev).sequent = S)
    (hval : ∀ prev, (∀ A ∈ avail, A ∈ prev) → (step prev).isValid cnf prev = true)
    (hd : S.depth ≤ d) (hw : S.size ≤ w) :
    AC0Derives cnf d avail w S 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  let st := step prev
  have hv1 : st.isValid cnf prev = true := hval prev (by rwa [hprev])
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]
    rw [hv1]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; rw [hseq prev]; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; rw [hseq prev]; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton, hseq prev]
    exact List.mem_append_right _ List.mem_cons_self

/-- Identity axiom `φ ⇒ φ`. -/
theorem AC0Derives.ax (φ : AC02Formula n) (hnx : φ.hasNoXor = true)
    (hd : (⟨[φ], [φ]⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨[φ], [φ]⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨[φ], [φ]⟩ 1 :=
  AC0Derives.push_one (fun _ => .ax φ) ⟨[φ], [φ]⟩ (fun _ => rfl) (fun _ _ => hnx) hd hw

/-- CNF clause hypothesis `⇒ clauseToAC02 c`. -/
theorem AC0Derives.hyp (c : Clause n) (hc : c ∈ cnf)
    (hd : (⟨[], [clauseToAC02 c]⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨[], [clauseToAC02 c]⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨[], [clauseToAC02 c]⟩ 1 :=
  AC0Derives.push_one (fun _ => .hyp c) ⟨[], [clauseToAC02 c]⟩
    (fun _ => rfl) (fun _ _ => decide_eq_true hc) hd hw

/-- Constant-false left axiom `⊥ ⇒`. -/
theorem AC0Derives.constFalseL (hw : (⟨[.const false], []⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨[.const false], []⟩ 1 :=
  AC0Derives.push_one (fun _ => .constFalseL) ⟨[.const false], []⟩ (fun _ => rfl)
    (fun _ _ => rfl) (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]) hw

/-- Constant-true right axiom `⇒ ⊤`. -/
theorem AC0Derives.constTrueR (hw : (⟨[], [.const true]⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨[], [.const true]⟩ 1 :=
  AC0Derives.push_one (fun _ => .constTrueR) ⟨[], [.const true]⟩ (fun _ => rfl)
    (fun _ _ => rfl) (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]) hw

/-- Structural weakening/contraction/exchange from an available sequent `S` to `⟨Γ', Δ'⟩`. -/
theorem AC0Derives.struct_of_avail (S : AC0Sequent n) (hS : S ∈ avail)
    (Γ' Δ' : List (AC02Formula n))
    (hL : ∀ φ ∈ S.lhs, φ ∈ Γ') (hR : ∀ ψ ∈ S.rhs, ψ ∈ Δ')
    (hnxL : ∀ φ ∈ Γ', φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ', ψ.hasNoXor = true)
    (hd : (⟨Γ', Δ'⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ', Δ'⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ', Δ'⟩ 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  have hSm : S ∈ prev := by rw [hprev]; exact hav S hS
  obtain ⟨i, hi⟩ := list_find_idx_of_mem hSm
  let st : AC0FregeStep n := .struct i Γ' Δ'
  have hv : st.isValid cnf prev = true := by
    dsimp only [st, AC0FregeStep.isValid]
    rw [hi]
    simp only [Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff, List.all_eq_true]
    exact ⟨⟨⟨hL, hR⟩, hnxL⟩, hnxR⟩
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hv]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Cut rule from two available sequents `⟨Γ, φ :: Δ⟩` and `⟨φ :: Γ, Δ⟩`. -/
theorem AC0Derives.cut_of_avail (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
    (h1 : (⟨Γ, φ :: Δ⟩ : AC0Sequent n) ∈ avail)
    (h2 : (⟨φ :: Γ, Δ⟩ : AC0Sequent n) ∈ avail)
    (hd : (⟨Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ, Δ⟩ 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  obtain ⟨i, hi⟩ := list_find_idx_of_mem (hprev ▸ hav _ h1)
  obtain ⟨j, hj⟩ := list_find_idx_of_mem (hprev ▸ hav _ h2)
  let st : AC0FregeStep n := .cut i j φ Γ Δ
  have hv : st.isValid cnf prev = true := by
    dsimp only [st, AC0FregeStep.isValid]
    rw [hi, hj]; simp
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hv]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Left negation rule `¬L` from an available sequent `⟨Γ, φ :: Δ⟩`. -/
theorem AC0Derives.negL_of_avail (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
    (h1 : (⟨Γ, φ :: Δ⟩ : AC0Sequent n) ∈ avail)
    (hd : (⟨.neg φ :: Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨.neg φ :: Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨.neg φ :: Γ, Δ⟩ 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  obtain ⟨i, hi⟩ := list_find_idx_of_mem (hprev ▸ hav _ h1)
  let st : AC0FregeStep n := .negL i φ Γ Δ
  have hv : st.isValid cnf prev = true := by
    dsimp only [st, AC0FregeStep.isValid]; rw [hi]; simp
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hv]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Right negation rule `¬R` from an available sequent `⟨φ :: Γ, Δ⟩`. -/
theorem AC0Derives.negR_of_avail (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
    (h1 : (⟨φ :: Γ, Δ⟩ : AC0Sequent n) ∈ avail)
    (hd : (⟨Γ, .neg φ :: Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, .neg φ :: Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ, .neg φ :: Δ⟩ 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  obtain ⟨i, hi⟩ := list_find_idx_of_mem (hprev ▸ hav _ h1)
  let st : AC0FregeStep n := .negR i φ Γ Δ
  have hv : st.isValid cnf prev = true := by
    dsimp only [st, AC0FregeStep.isValid]; rw [hi]; simp
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hv]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Left conjunction rule `⋀L` from an available sequent `⟨fs.getD k (.const false) :: Γ, Δ⟩`. -/
theorem AC0Derives.andL_of_avail (k : Nat) (fs Γ Δ : List (AC02Formula n))
    (hk : k < fs.length) (hnx : ∀ f ∈ fs, f.hasNoXor = true)
    (h1 : (⟨fs.getD k (.const false) :: Γ, Δ⟩ : AC0Sequent n) ∈ avail)
    (hd : (⟨.andList fs :: Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨.andList fs :: Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨.andList fs :: Γ, Δ⟩ 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  obtain ⟨i, hi⟩ := list_find_idx_of_mem (hprev ▸ hav _ h1)
  let st : AC0FregeStep n := .andL i k fs Γ Δ
  have hv : st.isValid cnf prev = true := by
    dsimp only [st, AC0FregeStep.isValid]
    rw [hi, decide_eq_true hk, List.all_eq_true.mpr hnx]; simp
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hv]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Right disjunction rule `⋁R` from an available sequent `⟨Γ, fs.getD k (.const false) :: Δ⟩`. -/
theorem AC0Derives.orR_of_avail (k : Nat) (fs Γ Δ : List (AC02Formula n))
    (hk : k < fs.length) (hnx : ∀ f ∈ fs, f.hasNoXor = true)
    (h1 : (⟨Γ, fs.getD k (.const false) :: Δ⟩ : AC0Sequent n) ∈ avail)
    (hd : (⟨Γ, .orList fs :: Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, .orList fs :: Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ, .orList fs :: Δ⟩ 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  obtain ⟨i, hi⟩ := list_find_idx_of_mem (hprev ▸ hav _ h1)
  let st : AC0FregeStep n := .orR i k fs Γ Δ
  have hv : st.isValid cnf prev = true := by
    dsimp only [st, AC0FregeStep.isValid]
    rw [hi, decide_eq_true hk, List.all_eq_true.mpr hnx]; simp
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hv]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

private theorem exists_idxs_for_list {α β : Type} [DecidableEq β] (prev : List β) (g : α → β) :
    ∀ (fs : List α), (∀ f ∈ fs, g f ∈ prev) →
      ∃ idxs : List Nat, idxs.length = fs.length ∧
        (idxs.zip fs).all (fun p => decide (prev[p.1]? = some (g p.2))) = true
  | [], _ => ⟨[], rfl, rfl⟩
  | f :: fs, h => by
      obtain ⟨i, hi⟩ := list_find_idx_of_mem (h f List.mem_cons_self)
      obtain ⟨idxs, hlen, hall⟩ := exists_idxs_for_list prev g fs
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨i :: idxs, by simp [hlen], ?_⟩
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hi, hall⟩

/-- Right conjunction rule `⋀R` from available premises `⟨Γ, f :: Δ⟩` for all `f ∈ fs`. -/
theorem AC0Derives.andR_of_avail (fs Γ Δ : List (AC02Formula n))
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hprems : ∀ f ∈ fs, (⟨Γ, f :: Δ⟩ : AC0Sequent n) ∈ avail)
    (hd : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨Γ, .andList fs :: Δ⟩ 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  obtain ⟨idxs, hlen, hall⟩ := exists_idxs_for_list prev (fun f => (⟨Γ, f :: Δ⟩ : AC0Sequent n))
    fs (fun f hf => hprev ▸ hav _ (hprems f hf))
  let st : AC0FregeStep n := .andR idxs fs Γ Δ
  have hv : st.isValid cnf prev = true := by
    dsimp only [st, AC0FregeStep.isValid]
    rw [decide_eq_true hlen, List.all_eq_true.mpr hnxL, List.all_eq_true.mpr hnxR, hall]; rfl
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hv]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Left disjunction rule `⋁L` from available premises `⟨f :: Γ, Δ⟩` for all `f ∈ fs`. -/
theorem AC0Derives.orL_of_avail (fs Γ Δ : List (AC02Formula n))
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hprems : ∀ f ∈ fs, (⟨f :: Γ, Δ⟩ : AC0Sequent n) ∈ avail)
    (hd : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    AC0Derives cnf d avail w ⟨.orList fs :: Γ, Δ⟩ 1 := by
  intro pre hpre hav
  let prev := ac0FregeRun [] pre
  have hprev : prev = pre.map AC0FregeStep.sequent := by
    dsimp only [prev]; rw [ac0FregeRun_eq_append_map, List.nil_append]
  obtain ⟨idxs, hlen, hall⟩ := exists_idxs_for_list prev (fun f => (⟨f :: Γ, Δ⟩ : AC0Sequent n))
    fs (fun f hf => hprev ▸ hav _ (hprems f hf))
  let st : AC0FregeStep n := .orL idxs fs Γ Δ
  have hv : st.isValid cnf prev = true := by
    dsimp only [st, AC0FregeStep.isValid]
    rw [decide_eq_true hlen, List.all_eq_true.mpr hnxL, List.all_eq_true.mpr hnxR, hall]; rfl
  refine ⟨[st], ?_, Nat.le_refl 1, ?_, ?_, ?_⟩
  · rw [ac0FregeStepsValid_append, hpre, Bool.true_and]
    dsimp only [ac0FregeStepsValid]; rw [hv]; rfl
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hd
  · intro s hs; obtain rfl := List.mem_singleton.mp hs; exact hw
  · intro T hT
    obtain rfl := List.mem_singleton.mp hT
    rw [List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Multi-cut rule: given available `⟨Γ, fs ++ Δ⟩` and available `⟨f :: Γ, Δ⟩` for every `f ∈ fs`,
derives `⟨Γ, Δ⟩` in `2 * fs.length` steps. -/
theorem AC0Derives.cutList_of_avail (Γ Δ : List (AC02Formula n))
    (hnxL : ∀ φ ∈ Γ, φ.hasNoXor = true) (hnxR : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hdL : ∀ φ ∈ Γ, φ.depth ≤ d) (hdR : ∀ ψ ∈ Δ, ψ.depth ≤ d) :
    ∀ (fs : List (AC02Formula n)) (av : List (AC0Sequent n)),
      (∀ f ∈ fs, f.hasNoXor = true) →
      (∀ f ∈ fs, f.depth ≤ d) →
      (⟨Γ, fs ++ Δ⟩ : AC0Sequent n) ∈ av →
      (∀ f ∈ fs, (⟨f :: Γ, Δ⟩ : AC0Sequent n) ∈ av) →
      (∀ f ∈ fs, (⟨f :: Γ, fs ++ Δ⟩ : AC0Sequent n).size ≤ w) →
      AC0Derives cnf d av w ⟨Γ, Δ⟩ (2 * fs.length)
  | [], av, _, _, hbase, _, _ => by
      simpa using (AC0DerivesL.of_avail (cnf := cnf) (d := d) (avail := av) (w := w)
        (Ss := [⟨Γ, Δ⟩]) (fun S hS => by obtain rfl := List.mem_singleton.mp hS; exact hbase))
  | f :: fs, av, hnxF, hdF, hbase, hbr, hsz => by
      have hf_nx : f.hasNoXor = true := hnxF f List.mem_cons_self
      have hfs_nx : ∀ g ∈ fs, g.hasNoXor = true := fun g hg => hnxF g (List.mem_cons_of_mem _ hg)
      have hf_d : f.depth ≤ d := hdF f List.mem_cons_self
      have hfs_d : ∀ g ∈ fs, g.depth ≤ d := fun g hg => hdF g (List.mem_cons_of_mem _ hg)
      have hw_w : (⟨f :: Γ, fs ++ Δ⟩ : AC0Sequent n).size ≤ w := by
        have h1 := hsz f List.mem_cons_self
        dsimp only [AC0Sequent.size, List.cons_append, AC02Formula.size.sumSize] at h1 ⊢
        omega
      have hw_c : (⟨Γ, fs ++ Δ⟩ : AC0Sequent n).size ≤ w := by
        have h1 := hsz f List.mem_cons_self
        dsimp only [AC0Sequent.size, List.cons_append, AC02Formula.size.sumSize] at h1 ⊢
        omega
      have hweak : AC0Derives cnf d av w ⟨f :: Γ, fs ++ Δ⟩ 1 :=
        AC0Derives.struct_of_avail ⟨f :: Γ, Δ⟩ (hbr f List.mem_cons_self)
          (f :: Γ) (fs ++ Δ) (fun x hx => hx) (fun ψ hψ => List.mem_append_right _ hψ)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr
            · exact hf_nx
            · exact hnxL x hr)
          (fun ψ hψ => by
            rcases List.mem_append.mp hψ with h1 | h2
            · exact hfs_nx ψ h1
            · exact hnxR ψ h2)
          (by
            dsimp only [AC0Sequent.depth]
            refine Nat.max_le.mpr ⟨(maxDepth_le_iff_loc _ d).mpr ?_,
              (maxDepth_le_iff_loc _ d).mpr ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hr
              · exact hf_d
              · exact hdL x hr
            · intro ψ hψ
              rcases List.mem_append.mp hψ with h1 | h2
              · exact hfs_d ψ h1
              · exact hdR ψ h2)
          hw_w
      have hcut : AC0Derives cnf d (⟨f :: Γ, fs ++ Δ⟩ :: av) w ⟨Γ, fs ++ Δ⟩ 1 :=
        AC0Derives.cut_of_avail f Γ (fs ++ Δ)
          (List.mem_cons_of_mem _ hbase) List.mem_cons_self
          (by
            dsimp only [AC0Sequent.depth]
            refine Nat.max_le.mpr ⟨(maxDepth_le_iff_loc _ d).mpr hdL,
              (maxDepth_le_iff_loc _ d).mpr fun ψ hψ => ?_⟩
            rcases List.mem_append.mp hψ with h1 | h2
            · exact hfs_d ψ h1
            · exact hdR ψ h2)
          hw_c
      have hstep : AC0Derives cnf d av w ⟨Γ, fs ++ Δ⟩ 2 :=
        AC0DerivesL.chain hweak hcut
      have hih : AC0Derives cnf d (⟨Γ, fs ++ Δ⟩ :: av) w ⟨Γ, Δ⟩ (2 * fs.length) :=
        AC0Derives.cutList_of_avail Γ Δ hnxL hnxR hdL hdR fs (⟨Γ, fs ++ Δ⟩ :: av) hfs_nx hfs_d
          List.mem_cons_self
          (fun g hg => List.mem_cons_of_mem _ (hbr g (List.mem_cons_of_mem _ hg)))
          (fun g hg => by
            have h1 := hsz g (List.mem_cons_of_mem _ hg)
            dsimp only [AC0Sequent.size, List.cons_append, AC02Formula.size.sumSize] at h1 ⊢
            omega)
      exact (AC0DerivesL.chain hstep hih).steps_le (by simp [List.length_cons]; omega)

private theorem foldl_max_depth_le_loc {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc d : Nat),
      acc ≤ d → (∀ S ∈ l, S.depth ≤ d) → l.foldl (fun a S => max a S.depth) acc ≤ d
  | [], _, _, hacc, _ => hacc
  | S :: ss, acc, d, hacc, hall =>
      foldl_max_depth_le_loc ss (max acc S.depth) d
        (Nat.max_le.mpr ⟨hacc, hall S List.mem_cons_self⟩)
        (fun T hT => hall T (List.mem_cons_of_mem _ hT))

private theorem foldl_sum_size_le_loc {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc w : Nat),
      (∀ S ∈ l, S.size ≤ w) →
      l.foldl (fun a S => a + S.size) acc ≤ acc + l.length * w
  | [], _, _, _ => by simp
  | S :: ss, acc, w, hall => by
      have ih := foldl_sum_size_le_loc ss (acc + S.size) w
        (fun T hT => hall T (List.mem_cons_of_mem _ hT))
      have hS := hall S List.mem_cons_self
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

private theorem ac0FregeStepsValid_hasNoXor_loc {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true →
      (∀ S ∈ prev, S.hasNoXor = true) →
      ∀ S ∈ ac0FregeRun prev steps, S.hasNoXor = true
  | [], _, _, hprev, S, hS => hprev S hS
  | s :: ss, prev, hv, hprev, S, hS => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      apply ac0FregeStepsValid_hasNoXor_loc cnf ss (prev ++ [s.sequent]) hv.2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · exact hprev T h1
        · obtain rfl := List.mem_singleton.mp h2
          exact AC0FregeStep.hasNoXor_of_valid hv.1 hprev
      · exact hS

/-- Extract a concrete `AC0FregeRefutation cnf d` of symbol size `≤ (k + 1) * w + 2` from a
depth-`d` empty-context derivation of the empty sequent `⟨[], []⟩`. -/
theorem AC0Derives.toRefutation {k : Nat} (hw1 : 1 ≤ w)
    (h : AC0Derives cnf d [] w ⟨[], []⟩ k) :
    ∃ π : AC0FregeRefutation cnf d, π.symbolSize ≤ (k + 1) * w + 2 := by
  obtain ⟨ext, hv, hlen, hdp, hsz, hm⟩ := h [] rfl (fun _ hA => by cases hA)
  simp only [List.nil_append] at hv hm
  have hempty : (⟨[], []⟩ : AC0Sequent n) ∈ ac0FregeRun [] ext := by
    rw [ac0FregeRun_eq_append_map, List.nil_append]
    exact hm ⟨[], []⟩ List.mem_cons_self
  obtain ⟨i, hi⟩ := list_find_idx_of_mem hempty
  let finStep : AC0FregeStep n := .struct i [] []
  let allSteps := ext ++ [finStep]
  have hfin_v : finStep.isValid cnf (ac0FregeRun [] ext) = true := by
    dsimp only [finStep, AC0FregeStep.isValid]
    rw [hi]; rfl
  have hv_all : ac0FregeStepsValid cnf [] allSteps = true := by
    dsimp only [allSteps]
    rw [ac0FregeStepsValid_append, hv, Bool.true_and]
    dsimp only [ac0FregeStepsValid]
    rw [hfin_v]; rfl
  have hne : allSteps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hrun : ac0FregeRun [] allSteps = allSteps.map AC0FregeStep.sequent := by
    rw [ac0FregeRun_eq_append_map, List.nil_append]
  have hlast : (ac0FregeRun [] allSteps).getD (allSteps.length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    rw [hrun]
    dsimp only [allSteps]
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.map_append, List.map_singleton, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [List.length_map]),
      List.length_map, Nat.sub_self, List.getElem?_cons_zero]
    rfl
  have hdep_all : ∀ S ∈ ac0FregeRun [] allSteps, S.depth ≤ d := by
    intro S hS
    rw [hrun] at hS
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS
    rcases List.mem_append.mp hs with h1 | h2
    · exact hdp s h1
    · obtain rfl := List.mem_singleton.mp h2
      exact Nat.zero_le d
  have hsz_all : ∀ S ∈ ac0FregeRun [] allSteps, S.size ≤ w := by
    intro S hS
    rw [hrun] at hS
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS
    rcases List.mem_append.mp hs with h1 | h2
    · exact hsz s h1
    · obtain rfl := List.mem_singleton.mp h2
      simpa [finStep, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] using hw1
  let π : AC0FregeRefutation cnf d :=
    { steps := allSteps
      valid := hv_all
      nonempty := hne
      last_eq := hlast
      depth_le := foldl_max_depth_le_loc _ 0 d (Nat.zero_le d) hdep_all
      no_xor := List.all_eq_true.mpr (ac0FregeStepsValid_hasNoXor_loc cnf allSteps [] hv_all
        (fun _ h => by cases h)) }
  refine ⟨π, ?_⟩
  dsimp only [AC0FregeDerivation.symbolSize, π]
  have hsum := foldl_sum_size_le_loc (ac0FregeRun [] allSteps) 0 w hsz_all
  rw [ac0FregeRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at hsum
  have hall_len : allSteps.length ≤ k + 1 := by
    dsimp only [allSteps]; rw [List.length_append, List.length_singleton]; omega
  have hmul : allSteps.length * w ≤ (k + 1) * w := Nat.mul_le_mul_right w hall_len
  omega

end AC0DerivesRules

/-! ## Section 4: `B`-ary Counting Derivations & Subexponential Depth-`(2 * K + 1)` `PHP` Refutation -/

section BaryCountDerivations

/-- Sequence of all exact-count formulas `[baryCount B leaves h off 0, ..., B ^ h]`. -/
def baryTotList {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n) (h off : Nat) :
    List (AC02Formula n) :=
  (List.range (B ^ h + 1)).map (baryCount B leaves h off)

/-- Totality sequent `⇒ baryCount B leaves h off 0, ..., B ^ h`. -/
def baryTotSeq {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n) (h off : Nat) :
    AC0Sequent n :=
  ⟨[], baryTotList B leaves h off⟩

/-- All exclusivity sequents `baryCount c₁, baryCount c₂ ⇒` for `c₁ ≠ c₂` in `{0, ..., B ^ h}`. -/
def baryExclSeqs {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n) (h off : Nat) :
    List (AC0Sequent n) :=
  (List.range (B ^ h + 1)).flatMap fun c₁ =>
    ((List.range (B ^ h + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).map fun c₂ =>
      ⟨[baryCount B leaves h off c₁, baryCount B leaves h off c₂], []⟩

/-- All single-leaf increment sequents `baryCount leaves₁ c₁, baryCount leaves₂ c₂ ⇒ [P?]`
for `c₁ ≠ c₂` in `{0, ..., B ^ h}` (RHS is `[P]` when `c₂ = c₁ + 1`, empty otherwise). -/
def baryIncSeqs {n : Nat} (B : Nat) (leaves₁ leaves₂ : Nat → AC02Formula n)
    (P : AC02Formula n) (h off : Nat) : List (AC0Sequent n) :=
  (List.range (B ^ h + 1)).flatMap fun c₁ =>
    ((List.range (B ^ h + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).map fun c₂ =>
      ⟨[baryCount B leaves₁ h off c₁, baryCount B leaves₂ h off c₂],
        if c₂ = c₁ + 1 then [P] else []⟩

/-- All-false refutation sequents `baryCount c ⇒` for `1 ≤ c ≤ B ^ h`. -/
def baryAllFalseSeqs {n : Nat} (B : Nat) (leaves : Nat → AC02Formula n) (h off : Nat) :
    List (AC0Sequent n) :=
  (List.range (B ^ h)).map fun c => ⟨[baryCount B leaves h off (c + 1)], []⟩

/-- Count of active indices `i ∈ [off, off + len)` satisfying `i < m`. -/
def activeCnt (m off len : Nat) : Nat :=
  min (off + len) m - min off m

/-- Active-true refutation sequents `baryCount c ⇒` for `c < activeCnt m off (B ^ h)`. -/
def baryActiveTrueSeqs {n : Nat} (B m : Nat) (leaves : Nat → AC02Formula n) (h off : Nat) :
    List (AC0Sequent n) :=
  (List.range (activeCnt m off (B ^ h))).map fun c => ⟨[baryCount B leaves h off c], []⟩

private theorem mem_baryExclSeqs {n : Nat} {B h off c₁ c₂ : Nat}
    {leaves : Nat → AC02Formula n}
    (h1 : c₁ ≤ B ^ h) (h2 : c₂ ≤ B ^ h) (hne : c₁ ≠ c₂) :
    (⟨[baryCount B leaves h off c₁, baryCount B leaves h off c₂], []⟩ : AC0Sequent n) ∈
      baryExclSeqs B leaves h off := by
  dsimp only [baryExclSeqs]
  refine List.mem_flatMap.mpr ⟨c₁, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨c₂, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hne⟩

private theorem mem_baryIncSeqs {n : Nat} {B h off c₁ c₂ : Nat}
    {leaves₁ leaves₂ : Nat → AC02Formula n} {P : AC02Formula n}
    (h1 : c₁ ≤ B ^ h) (h2 : c₂ ≤ B ^ h) (hne : c₁ ≠ c₂) :
    (⟨[baryCount B leaves₁ h off c₁, baryCount B leaves₂ h off c₂],
      if c₂ = c₁ + 1 then [P] else []⟩ : AC0Sequent n) ∈
      baryIncSeqs B leaves₁ leaves₂ P h off := by
  dsimp only [baryIncSeqs]
  refine List.mem_flatMap.mpr ⟨c₁, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨c₂, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hne⟩

private theorem seqDepth_le_of_parts {n d : Nat} {Γ Δ : List (AC02Formula n)}
    (hL : ∀ φ ∈ Γ, φ.depth ≤ d) (hR : ∀ ψ ∈ Δ, ψ.depth ≤ d) :
    (⟨Γ, Δ⟩ : AC0Sequent n).depth ≤ d := by
  dsimp only [AC0Sequent.depth]
  exact Nat.max_le.mpr ⟨(maxDepth_le_iff_loc Γ d).mpr hL, (maxDepth_le_iff_loc Δ d).mpr hR⟩

private theorem list_sum_eq_of_getD_eq :
    ∀ (t₁ t₂ : List Nat), t₁.length = t₂.length →
      (∀ j < t₁.length, t₁.getD j 0 = t₂.getD j 0) → t₁ = t₂
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hget => by
      have hxy : x = y := hget 0 (Nat.zero_lt_succ _)
      have hxs : xs = ys := list_sum_eq_of_getD_eq xs ys (by simp at hlen; exact hlen)
        (fun j hj => hget (j + 1) (Nat.succ_lt_succ hj))
      rw [hxy, hxs]

private theorem exists_diff_idx_of_sum_ne (B : Nat) {t₁ t₂ : List Nat}
    (hl1 : t₁.length = B) (hl2 : t₂.length = B) (hne : t₁.sum ≠ t₂.sum) :
    ∃ j < B, t₁.getD j 0 ≠ t₂.getD j 0 := by
  by_cases h : (List.range B).any (fun j => decide (t₁.getD j 0 ≠ t₂.getD j 0)) = true
  · obtain ⟨j, hj, hne'⟩ := List.any_eq_true.mp h
    exact ⟨j, List.mem_range.mp hj, of_decide_eq_true hne'⟩
  · exfalso
    apply hne
    have hall : ∀ j < t₁.length, t₁.getD j 0 = t₂.getD j 0 := by
      intro j hj
      by_contra hneq
      exact h (List.any_eq_true.mpr ⟨j, List.mem_range.mpr (by omega), decide_eq_true hneq⟩)
    rw [list_sum_eq_of_getD_eq t₁ t₂ (by omega) hall]

private theorem sum_eq_add_other_of_agree_except :
    ∀ (t₁ t₂ : List Nat) (j : Nat), t₁.length = t₂.length → j < t₁.length →
      (∀ i < t₁.length, i ≠ j → t₁.getD i 0 = t₂.getD i 0) →
      t₁.sum + t₂.getD j 0 = t₂.sum + t₁.getD j 0
  | [], _, _, _, hj, _ => by cases hj
  | x :: xs, y :: ys, 0, hlen, _, hagree => by
      have hxs : xs = ys := list_sum_eq_of_getD_eq xs ys (by simp at hlen; exact hlen)
        (fun i hi => hagree (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i))
      subst hxs
      simp only [List.sum_cons, List.getD_cons_zero]
      omega
  | x :: xs, y :: ys, j + 1, hlen, hj, hagree => by
      have hxy : x = y := hagree 0 (Nat.zero_lt_succ _) (Nat.zero_ne_add_one j)
      have ih := sum_eq_add_other_of_agree_except xs ys j (by simp at hlen; exact hlen)
        (by simp at hj; exact hj)
        (fun i hi hne => hagree (i + 1) (Nat.succ_lt_succ hi) (fun heq => hne (Nat.succ.inj heq)))
      simp only [List.sum_cons, List.getD_cons_succ, hxy]
      omega

private theorem exists_pos_idx_of_sum_pos (B : Nat) {t : List Nat}
    (hl : t.length = B) (hpos : 0 < t.sum) :
    ∃ j < B, 0 < t.getD j 0 := by
  by_cases h : (List.range B).any (fun j => decide (0 < t.getD j 0)) = true
  · obtain ⟨j, hj, hp⟩ := List.any_eq_true.mp h
    exact ⟨j, List.mem_range.mp hj, of_decide_eq_true hp⟩
  · exfalso
    have hzero : ∀ l : List Nat, (∀ j < l.length, l.getD j 0 = 0) → l.sum = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
          intro hall
          have hx : x = 0 := hall 0 (Nat.zero_lt_succ _)
          have hxs : xs.sum = 0 := ih fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)
          simp [hx, hxs]
    have h0 : t.sum = 0 := hzero t fun j hj => by
      by_contra hne
      exact h (List.any_eq_true.mpr ⟨j, List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩)
    omega

private theorem exists_lt_idx_of_sum_lt :
    ∀ (t b : List Nat), t.length = b.length → t.sum < b.sum →
      ∃ j < t.length, t.getD j 0 < b.getD j 0
  | [], [], _, hlt => by simp at hlt
  | x :: xs, y :: ys, hlen, hlt => by
      simp only [List.sum_cons] at hlt
      by_cases hxy : x < y
      · exact ⟨0, Nat.zero_lt_succ _, hxy⟩
      · obtain ⟨j, hj, hlt'⟩ := exists_lt_idx_of_sum_lt xs ys (by simp at hlen; exact hlen)
          (by omega)
        exact ⟨j + 1, Nat.succ_lt_succ hj, hlt'⟩

private theorem activeCnt_add (m off a b : Nat) :
    activeCnt m off (a + b) = activeCnt m off a + activeCnt m (off + a) b := by
  dsimp only [activeCnt]; omega

private theorem activeCnt_blocks (m block : Nat) :
    ∀ (r off : Nat),
      activeCnt m off (r * block) =
        ((List.range r).map fun j => activeCnt m (off + j * block) block).sum
  | 0, _ => by simp [activeCnt]
  | r + 1, off => by
      rw [Nat.add_mul, Nat.one_mul, activeCnt_add, activeCnt_blocks m block r off,
        List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private theorem exists_getD_eq_of_mem_loc {α : Type} [DecidableEq α] (a₀ : α) {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ k < l.length, l.getD k a₀ = x
  | [], h => by cases h
  | a :: as, h => by
      by_cases hxa : a = x
      · subst hxa; exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · rcases List.mem_cons.mp h with rfl | hrest
        · exact absurd rfl hxa
        · obtain ⟨k, hk, hget⟩ := exists_getD_eq_of_mem_loc a₀ hrest
          exact ⟨k + 1, Nat.succ_lt_succ hk, hget⟩

/-- Uniform per-sequent symbol-size budget for `B`-ary counting derivations of height `≤ K`. -/
def baryW (B s₀ K : Nat) : Nat :=
  (2 * B ^ K + B + 8) * barySizeBound B s₀ K + 2 * B ^ K + 16

private theorem baryW_eq_expanded (B s₀ K : Nat) :
    baryW B s₀ K = 2 * (B ^ K * barySizeBound B s₀ K) + B * barySizeBound B s₀ K +
      8 * barySizeBound B s₀ K + 2 * B ^ K + 16 := by
  dsimp only [baryW]
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]

/-- Auxiliary step-count budget for prefix-cutting in `baryCount_totality`. -/
def totAuxSteps (B h : Nat) : Nat → Nat
  | 0 => 2 * B + 3
  | r + 1 => (B ^ h + 1) * totAuxSteps B h r + 3 * (B ^ h + 1) + 1

/-- Total step-count budget for `baryCount_totality` at height `h`. -/
def totSteps (B : Nat) : Nat → Nat
  | 0 => 2
  | h + 1 => B * totSteps B h + totAuxSteps B h B

/-- Closed-form bound on `totAuxSteps`: for `B ≥ 2`, `totAuxSteps B h r + 7 ≤ (2 * B + 10) * (B ^ h + 1) ^ r`. -/
theorem totAuxSteps_le (B h : Nat) (hB : 2 ≤ B) :
    ∀ r : Nat, totAuxSteps B h r + 7 ≤ (2 * B + 10) * (B ^ h + 1) ^ r
  | 0 => by dsimp only [totAuxSteps]; simp
  | r + 1 => by
      have ih := totAuxSteps_le B h hB r
      have hBh : 2 ≤ B ^ h + 1 := by
        have : 1 ≤ B ^ h := Nat.one_le_pow h B (by omega)
        omega
      dsimp only [totAuxSteps]
      have h1 : (B ^ h + 1) * totAuxSteps B h r + 3 * (B ^ h + 1) + 8 ≤
          (B ^ h + 1) * (totAuxSteps B h r + 7) := by
        rw [Nat.mul_add (B ^ h + 1) (totAuxSteps B h r) 7]
        omega
      have h2 : (B ^ h + 1) * (totAuxSteps B h r + 7) ≤
          (B ^ h + 1) * ((2 * B + 10) * (B ^ h + 1) ^ r) :=
        Nat.mul_le_mul_left _ ih
      have h3 : (B ^ h + 1) * ((2 * B + 10) * (B ^ h + 1) ^ r) =
          (2 * B + 10) * (B ^ h + 1) ^ (r + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      omega

/-- **Totality Lemma (`baryCount_totality`):**
For any height `h ≤ K`, `baryTotSeq B leaves h off` is derivable in depth `2 * K + 1` with step
budget `totSteps B h` and uniform width budget `baryW B s₀ K`. -/
theorem baryCount_totality {n : Nat} (cnf : CNF n) (B s₀ K : Nat)
    (hB : 2 ≤ B) (hs₀ : 1 ≤ s₀)
    (leaves : Nat → AC02Formula n)
    (hleaves_nx : ∀ i, (leaves i).hasNoXor = true)
    (hleaves_d : ∀ i, (leaves i).depth ≤ 1)
    (hleaves_s : ∀ i, (leaves i).size ≤ s₀) :
    ∀ (h off : Nat), h ≤ K → ∀ (avail : List (AC0Sequent n)),
      AC0Derives cnf (2 * K + 1) avail (baryW B s₀ K) (baryTotSeq B leaves h off) (totSteps B h)
  | 0, off, _, avail => by
      dsimp only [totSteps, baryTotSeq, baryTotList]
      have hlist : (List.range (B ^ 0 + 1)).map (baryCount B leaves 0 off) =
          [.neg (leaves off), leaves off] := rfl
      rw [hlist]
      have hWexp := baryW_eq_expanded B s₀ K
      have hS_ge : s₀ + 1 ≤ barySizeBound B s₀ K :=
        barySizeBound_mono B s₀ (by omega) (Nat.zero_le K)
      have hlf_s : (leaves off).size ≤ barySizeBound B s₀ K :=
        Nat.le_trans (hleaves_s off) (by omega)
      have hax : AC0Derives cnf (2 * K + 1) avail (baryW B s₀ K)
          ⟨[leaves off], [leaves off]⟩ 1 :=
        AC0Derives.ax (leaves off) (hleaves_nx off)
          (seqDepth_le_of_parts
            (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; have := hleaves_d off; omega)
            (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; have := hleaves_d off; omega))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
      have hnr : AC0Derives cnf (2 * K + 1) (⟨[leaves off], [leaves off]⟩ :: avail) (baryW B s₀ K)
          ⟨[], [.neg (leaves off), leaves off]⟩ 1 :=
        AC0Derives.negR_of_avail (leaves off) [] [leaves off] List.mem_cons_self
          (seqDepth_le_of_parts (fun _ h => by cases h)
            (fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | h1
              · have := hleaves_d off; dsimp only [AC02Formula.depth]; omega
              · obtain rfl := List.mem_singleton.mp h1; have := hleaves_d off; omega))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      exact AC0DerivesL.chain hax hnr
  | h + 1, off, hh, avail => by
      dsimp only [totSteps]
      let d := 2 * K + 1
      let S := barySizeBound B s₀ K
      let W := baryW B s₀ K
      have hWexp : W = 2 * (B ^ K * S) + B * S + 8 * S + 2 * B ^ K + 16 :=
        baryW_eq_expanded B s₀ K
      have hS_h : barySizeBound B s₀ h ≤ S := barySizeBound_mono B s₀ (by omega) (by omega)
      have hS_h1 : barySizeBound B s₀ (h + 1) ≤ S := barySizeBound_mono B s₀ (by omega) hh
      have hpow_le : B ^ (h + 1) ≤ B ^ K := Nat.pow_le_pow_right (by omega) hh
      have hpow_h_le : B ^ h ≤ B ^ K := Nat.pow_le_pow_right (by omega) (by omega)
      have hchildren : AC0DerivesL cnf d avail W
          ((List.range B).map fun j => baryTotSeq B leaves h (off + j * B ^ h))
          (B * totSteps B h) := by
        simpa only [List.length_range] using AC0DerivesL.map (List.range B)
          (fun j => baryTotSeq B leaves h (off + j * B ^ h)) (totSteps B h)
          (fun j _ => baryCount_totality cnf B s₀ K hB hs₀ leaves hleaves_nx hleaves_d hleaves_s
            h (off + j * B ^ h) (by omega) avail)
      let childAv := ((List.range B).map fun j => baryTotSeq B leaves h (off + j * B ^ h)) ++ avail
      let allT := baryTotList B leaves (h + 1) off
      have hallT_nx : ∀ ψ ∈ allT, ψ.hasNoXor = true := fun ψ hψ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hψ
        exact baryCount_hasNoXor B leaves hleaves_nx (h + 1) off c
      have hallT_d : ∀ ψ ∈ allT, ψ.depth ≤ d := fun ψ hψ => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hψ
        have := baryCount_depth_le B leaves hleaves_d (h + 1) off c; omega
      have hallT_sum : AC02Formula.size.sumSize allT ≤ B ^ K * S + S := by
        have hs := sumSize_le_length_mul_loc allT S fun ψ hψ => by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hψ
          exact Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s (h + 1) off c) hS_h1
        have hlenT : allT.length = B ^ (h + 1) + 1 := by simp [allT, baryTotList]
        rw [hlenT] at hs
        have hmul := Nat.mul_le_mul_right S (by omega : B ^ (h + 1) + 1 ≤ B ^ K + 1)
        rw [Nat.add_mul (B ^ K) 1 S, Nat.one_mul] at hmul
        exact Nat.le_trans hs hmul
      let prefForms : List Nat → List (AC02Formula n) := fun pref =>
        (List.range pref.length).map fun j =>
          baryCount B leaves h (off + j * B ^ h) (pref.getD j 0)
      have haux : ∀ (r : Nat) (hr : r ≤ B) (pref : List Nat),
          pref.length = B - r → (∀ x ∈ pref, x ≤ B ^ h) →
          AC0Derives cnf d childAv W ⟨prefForms pref, allT⟩ (totAuxSteps B h r) := by
        intro r
        induction r with
        | zero =>
            intro _ pref hlen hcap
            have hplen : pref.length = B := by omega
            have hsum_le : pref.sum ≤ B ^ (h + 1) := by
              have hs : ∀ l : List Nat, (∀ x ∈ l, x ≤ B ^ h) → l.sum ≤ l.length * B ^ h := by
                intro l
                induction l with
                | nil => intro _; simp
                | cons x xs ihx =>
                    intro ha
                    have hx := ha x List.mem_cons_self
                    have hxs := ihx fun y hy => ha y (List.mem_cons_of_mem _ hy)
                    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                    omega
              have h1 := hs pref hcap
              rw [hplen, ← Nat.pow_succ'] at h1
              exact h1
            have hpf_nx : ∀ φ ∈ prefForms pref, φ.hasNoXor = true := fun φ hφ => by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
              exact baryCount_hasNoXor B leaves hleaves_nx h _ _
            have hpf_d : ∀ φ ∈ prefForms pref, φ.depth ≤ d := fun φ hφ => by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
              have := baryCount_depth_le B leaves hleaves_d h (off + j * B ^ h) (pref.getD j 0)
              omega
            have hpf_sum : AC02Formula.size.sumSize (prefForms pref) ≤ B * S := by
              have hs := sumSize_le_length_mul_loc (prefForms pref) S fun φ hφ => by
                obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
                exact Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s h _ _) hS_h
              rw [List.length_map, List.length_range, hplen] at hs
              exact hs
            let childFs : List (AC02Formula n) :=
              (List.range B).map fun j => baryCount B leaves h (off + j * B ^ h) (pref.getD j 0)
            have hprems : AC0DerivesL cnf d childAv W
                (childFs.map fun f => (⟨prefForms pref, [f]⟩ : AC0Sequent n)) (2 * B) := by
              have hm := AC0DerivesL.map (List.range B)
                (fun j => (⟨prefForms pref,
                  [baryCount B leaves h (off + j * B ^ h) (pref.getD j 0)]⟩ : AC0Sequent n)) 2
                fun j hj => by
                  have hjlt : j < B := List.mem_range.mp hj
                  let fj := baryCount B leaves h (off + j * B ^ h) (pref.getD j 0)
                  have hfj_mem : fj ∈ prefForms pref :=
                    List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
                  have hfj_s : fj.size ≤ S :=
                    Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s h _ _) hS_h
                  have hfj_d : fj.depth ≤ d := by
                    dsimp only [fj, d]
                    have := baryCount_depth_le B leaves hleaves_d h (off + j * B ^ h) (pref.getD j 0)
                    omega
                  have h1 : AC0Derives cnf d childAv W ⟨[fj], [fj]⟩ 1 :=
                    AC0Derives.ax fj (baryCount_hasNoXor B leaves hleaves_nx h _ _)
                      (seqDepth_le_of_parts
                        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hfj_d)
                        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hfj_d))
                      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                  have h2 : AC0Derives cnf d (⟨[fj], [fj]⟩ :: childAv) W ⟨prefForms pref, [fj]⟩ 1 :=
                    AC0Derives.struct_of_avail ⟨[fj], [fj]⟩ List.mem_cons_self
                      (prefForms pref) [fj]
                      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hfj_mem)
                      (fun x hx => hx) hpf_nx
                      (fun x hx => by
                        obtain rfl := List.mem_singleton.mp hx
                        exact baryCount_hasNoXor B leaves hleaves_nx h _ _)
                      (seqDepth_le_of_parts hpf_d
                        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hfj_d))
                      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                  exact AC0DerivesL.chain h1 h2
              have heq_map : childFs.map (fun f => (⟨prefForms pref, [f]⟩ : AC0Sequent n)) =
                  (List.range B).map fun j =>
                    ⟨prefForms pref, [baryCount B leaves h (off + j * B ^ h) (pref.getD j 0)]⟩ := by
                dsimp only [childFs]; rw [List.map_map]; rfl
              rw [heq_map]
              exact hm.steps_le (by rw [List.length_range, Nat.mul_comm])
            let tf := baryTupleForm B leaves h off pref
            have htf_s : tf.size ≤ S :=
              Nat.le_trans (baryTupleForm_size_le B s₀ leaves hleaves_s h off pref) hS_h1
            have htf_d : tf.depth ≤ d := by
              dsimp only [tf, d]
              have := baryTupleForm_depth_le B leaves hleaves_d h off pref; omega
            have hand : AC0Derives cnf d
                ((childFs.map fun f => ⟨prefForms pref, [f]⟩) ++ childAv) W
                ⟨prefForms pref, [tf]⟩ 1 :=
              AC0Derives.andR_of_avail childFs (prefForms pref) [] hpf_nx (fun _ hx => by cases hx)
                (fun f hf => List.mem_append_left _ (List.mem_map_of_mem hf))
                (seqDepth_le_of_parts hpf_d
                  (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact htf_d))
                (by
                  change AC02Formula.size.sumSize (prefForms pref) + (tf.size + 0) + 1 ≤ W
                  omega)
            let ts := tuplesWithSum B (B ^ h) pref.sum
            have hpref_mem : pref ∈ ts :=
              (mem_tuplesWithSum_iff B (B ^ h) pref.sum pref).mpr ⟨hplen, hcap, rfl⟩
            obtain ⟨k, hk_lt, hk_get⟩ := exists_getD_eq_of_mem_loc ([] : List Nat) hpref_mem
            let disjFs := ts.map (baryTupleForm B leaves h off)
            have hget_tf : disjFs.getD k (.const false) = tf := by
              dsimp only [disjFs]
              have hk' : k < (ts.map (baryTupleForm B leaves h off)).length := by
                rw [List.length_map]; exact hk_lt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
                List.getElem_map]
              have hget' : ts[k]'hk_lt = pref := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some] at hk_get
                exact hk_get
              rw [hget']
            have hbc_s : (baryCount B leaves (h + 1) off pref.sum).size ≤ S :=
              Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s (h + 1) off pref.sum) hS_h1
            have hbc_d : (baryCount B leaves (h + 1) off pref.sum).depth ≤ d := by
              have := baryCount_depth_le B leaves hleaves_d (h + 1) off pref.sum; omega
            have hor : AC0Derives cnf d (⟨prefForms pref, [tf]⟩ :: childAv) W
                ⟨prefForms pref, [baryCount B leaves (h + 1) off pref.sum]⟩ 1 := by
              rw [baryCount_succ_eq]
              refine AC0Derives.orR_of_avail k disjFs (prefForms pref) []
                (by dsimp only [disjFs]; rw [List.length_map]; exact hk_lt)
                (fun f hf => by
                  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                  exact baryTupleForm_hasNoXor B leaves hleaves_nx h off t)
                (by rw [hget_tf]; exact List.mem_cons_self)
                (seqDepth_le_of_parts hpf_d
                  (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact hbc_d))
                (by
                  change AC02Formula.size.sumSize (prefForms pref) +
                    ((baryCount B leaves (h + 1) off pref.sum).size + 0) + 1 ≤ W
                  omega)
            have hweak : AC0Derives cnf d
                (⟨prefForms pref, [baryCount B leaves (h + 1) off pref.sum]⟩ :: childAv) W
                ⟨prefForms pref, allT⟩ 1 :=
              AC0Derives.struct_of_avail _ List.mem_cons_self (prefForms pref) allT
                (fun x hx => hx)
                (fun ψ hψ => by
                  obtain rfl := List.mem_singleton.mp hψ
                  exact List.mem_map.mpr ⟨pref.sum, List.mem_range.mpr (by omega), rfl⟩)
                hpf_nx hallT_nx (seqDepth_le_of_parts hpf_d hallT_d)
                (by dsimp only [AC0Sequent.size]; omega)
            have h1 := AC0DerivesL.chain hprems hand
            have h2 := AC0DerivesL.chain h1 hor
            have h3 := AC0DerivesL.chain h2 hweak
            exact h3.steps_le (by dsimp only [totAuxSteps]; omega)
        | succ r ihr =>
            intro hr pref hlen hcap
            let j := B - (r + 1)
            have hj_lt : j < B := by dsimp only [j]; omega
            have hplen_eq : pref.length = j := hlen
            have hpf_nx : ∀ φ ∈ prefForms pref, φ.hasNoXor = true := fun φ hφ => by
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
              exact baryCount_hasNoXor B leaves hleaves_nx h _ _
            have hpf_d : ∀ φ ∈ prefForms pref, φ.depth ≤ d := fun φ hφ => by
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
              have := baryCount_depth_le B leaves hleaves_d h (off + i * B ^ h) (pref.getD i 0)
              omega
            have hpf_sum : AC02Formula.size.sumSize (prefForms pref) ≤ B * S := by
              have hs := sumSize_le_length_mul_loc (prefForms pref) S fun φ hφ => by
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
                exact Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s h _ _) hS_h
              rw [List.length_map, List.length_range] at hs
              exact Nat.le_trans hs (Nat.mul_le_mul_right S (by omega))
            let cjFs := baryTotList B leaves h (off + j * B ^ h)
            have hcj_nx : ∀ f ∈ cjFs, f.hasNoXor = true := fun f hf => by
              obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
              exact baryCount_hasNoXor B leaves hleaves_nx h _ _
            have hcj_d : ∀ f ∈ cjFs, f.depth ≤ d := fun f hf => by
              obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
              have := baryCount_depth_le B leaves hleaves_d h (off + j * B ^ h) x; omega
            have hcj_sum : AC02Formula.size.sumSize cjFs ≤ B ^ K * S + S := by
              have hs := sumSize_le_length_mul_loc cjFs S fun f hf => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
                exact Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s h _ _) hS_h
              have hlenC : cjFs.length = B ^ h + 1 := by simp [cjFs, baryTotList]
              rw [hlenC] at hs
              have hmul := Nat.mul_le_mul_right S (by omega : B ^ h + 1 ≤ B ^ K + 1)
              rw [Nat.add_mul (B ^ K) 1 S, Nat.one_mul] at hmul
              exact Nat.le_trans hs hmul
            have hbrs : AC0DerivesL cnf d childAv W
                (cjFs.map fun f => (⟨f :: prefForms pref, allT⟩ : AC0Sequent n))
                ((B ^ h + 1) * totAuxSteps B h r + (B ^ h + 1)) := by
              have hmap := AC0DerivesL.map (List.range (B ^ h + 1))
                (fun x => (⟨baryCount B leaves h (off + j * B ^ h) x :: prefForms pref,
                  allT⟩ : AC0Sequent n))
                (totAuxSteps B h r + 1) fun x hx => by
                  have hxle : x ≤ B ^ h := by have := List.mem_range.mp hx; omega
                  have hsub := ihr (by omega) (pref ++ [x])
                    (by rw [List.length_append, List.length_singleton]; omega)
                    (fun y hy => by
                      rcases List.mem_append.mp hy with h1 | h2
                      · exact hcap y h1
                      · obtain rfl := List.mem_singleton.mp h2; exact hxle)
                  have hpf_sub : ∀ φ ∈ prefForms (pref ++ [x]),
                      φ ∈ baryCount B leaves h (off + j * B ^ h) x :: prefForms pref := by
                    intro φ hφ
                    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
                    have hilt : i < pref.length + 1 := by
                      have := List.mem_range.mp hi
                      rw [List.length_append, List.length_singleton] at this; exact this
                    by_cases hil : i < pref.length
                    · have hget : (pref ++ [x]).getD i 0 = pref.getD i 0 := by
                        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                          List.getElem?_append_left hil]
                      rw [hget]
                      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hil, rfl⟩)
                    · have hieq : i = pref.length := by omega
                      subst hieq
                      have hget : (pref ++ [x]).getD pref.length 0 = x := by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                      rw [hget, hplen_eq]
                      exact List.mem_cons_self
                  have hfx_s : (baryCount B leaves h (off + j * B ^ h) x).size ≤ S :=
                    Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s h _ _) hS_h
                  have hfx_d : (baryCount B leaves h (off + j * B ^ h) x).depth ≤ d := by
                    have := baryCount_depth_le B leaves hleaves_d h (off + j * B ^ h) x; omega
                  have hsw : AC0Derives cnf d (⟨prefForms (pref ++ [x]), allT⟩ :: childAv) W
                      ⟨baryCount B leaves h (off + j * B ^ h) x :: prefForms pref, allT⟩ 1 :=
                    AC0Derives.struct_of_avail _ List.mem_cons_self _ allT hpf_sub (fun ψ hψ => hψ)
                      (fun φ hφ => by
                        rcases List.mem_cons.mp hφ with rfl | hr'
                        · exact baryCount_hasNoXor B leaves hleaves_nx h _ _
                        · exact hpf_nx φ hr')
                      hallT_nx
                      (seqDepth_le_of_parts (fun φ hφ => by
                        rcases List.mem_cons.mp hφ with rfl | hr'
                        · exact hfx_d
                        · exact hpf_d φ hr') hallT_d)
                      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                  exact AC0DerivesL.chain hsub hsw
              have heq_m : cjFs.map (fun f => (⟨f :: prefForms pref, allT⟩ : AC0Sequent n)) =
                  (List.range (B ^ h + 1)).map fun x =>
                    ⟨baryCount B leaves h (off + j * B ^ h) x :: prefForms pref, allT⟩ := by
                dsimp only [cjFs, baryTotList]; rw [List.map_map]; rfl
              rw [heq_m]
              exact hmap.steps_le (by rw [List.length_range, Nat.mul_add, Nat.mul_one])
            have hwk_tot : AC0Derives cnf d
                ((cjFs.map fun f => ⟨f :: prefForms pref, allT⟩) ++ childAv) W
                ⟨prefForms pref, cjFs ++ allT⟩ 1 :=
              AC0Derives.struct_of_avail (baryTotSeq B leaves h (off + j * B ^ h))
                (List.mem_append_right _ (List.mem_append_left _
                  (List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩)))
                (prefForms pref) (cjFs ++ allT)
                (fun _ h => by cases h)
                (fun ψ hψ => List.mem_append_left _ hψ)
                hpf_nx
                (fun ψ hψ => by
                  rcases List.mem_append.mp hψ with h1 | h2
                  · exact hcj_nx ψ h1
                  · exact hallT_nx ψ h2)
                (seqDepth_le_of_parts hpf_d fun ψ hψ => by
                  rcases List.mem_append.mp hψ with h1 | h2
                  · exact hcj_d ψ h1
                  · exact hallT_d ψ h2)
                (by
                  dsimp only [AC0Sequent.size]
                  rw [sumSize_append_loc]
                  omega)
            have hcut : AC0Derives cnf d
                (⟨prefForms pref, cjFs ++ allT⟩ ::
                  ((cjFs.map fun f => ⟨f :: prefForms pref, allT⟩) ++ childAv)) W
                ⟨prefForms pref, allT⟩ (2 * cjFs.length) :=
              AC0Derives.cutList_of_avail (prefForms pref) allT hpf_nx hallT_nx hpf_d hallT_d
                cjFs _ hcj_nx hcj_d List.mem_cons_self
                (fun f hf => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hf)))
                (fun f hf => by
                  have hfs : f.size ≤ S := by
                    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
                    exact Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s h _ _) hS_h
                  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                  rw [sumSize_append_loc]
                  omega)
            have hstep1 := AC0DerivesL.chain_keep hbrs hwk_tot
            have hstep2 : AC0Derives cnf d childAv W ⟨prefForms pref, allT⟩
                (((B ^ h + 1) * totAuxSteps B h r + (B ^ h + 1)) + 1 + 2 * cjFs.length) := by
              refine (AC0DerivesL.chain hstep1 (hcut.mono (fun A hA => ?_) (Nat.le_refl _)
                (Nat.le_refl _) (Nat.le_refl _))).steps_le (by omega)
              rcases List.mem_cons.mp hA with rfl | hrest
              · exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
              · rcases List.mem_append.mp hrest with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_right _ h2
            have hcj_len : cjFs.length = B ^ h + 1 := by simp [cjFs, baryTotList]
            rw [hcj_len] at hstep2
            exact hstep2.steps_le (by dsimp only [totAuxSteps]; omega)
      have hroot := haux B (Nat.le_refl B) [] (by simp) (fun _ h => by cases h)
      exact AC0DerivesL.chain hchildren hroot

/-- Shared double-`⋁L` combinator for pairs of `baryCount` formulas: given 4-step derivations of
`⟨[f₂, f₁], Δ⟩` for every `f₁ ∈ fs₁, f₂ ∈ fs₂`, derives `⟨[.orList fs₁, .orList fs₂], Δ⟩` in
`≤ 7 * M ^ 2` steps (where `fs₁.length, fs₂.length ≤ M` and `1 ≤ M`). -/
private theorem doubleOrL_bary {n : Nat} {cnf : CNF n} {d W S M : Nat}
    {avail : List (AC0Sequent n)} {fs₁ fs₂ Δ : List (AC02Formula n)}
    (hM : 1 ≤ M) (hl1 : fs₁.length ≤ M) (hl2 : fs₂.length ≤ M)
    (hW : 2 * S + 4 ≤ W)
    (hor1_s : (AC02Formula.orList fs₁).size ≤ S) (hor2_s : (AC02Formula.orList fs₂).size ≤ S)
    (hor1_d : (AC02Formula.orList fs₁).depth ≤ d) (hor2_d : (AC02Formula.orList fs₂).depth ≤ d)
    (hfs1_s : ∀ f ∈ fs₁, f.size ≤ S) (hfs1_d : ∀ f ∈ fs₁, f.depth ≤ d)
    (hfs1_nx : ∀ f ∈ fs₁, f.hasNoXor = true) (hfs2_nx : ∀ f ∈ fs₂, f.hasNoXor = true)
    (hΔ_nx : ∀ ψ ∈ Δ, ψ.hasNoXor = true) (hΔ_d : ∀ ψ ∈ Δ, ψ.depth ≤ d)
    (hΔ_s : AC02Formula.size.sumSize Δ ≤ 2)
    (hpair : ∀ f₁ ∈ fs₁, ∀ f₂ ∈ fs₂, AC0Derives cnf d avail W ⟨[f₂, f₁], Δ⟩ 4) :
    AC0Derives cnf d avail W ⟨[.orList fs₁, .orList fs₂], Δ⟩ (7 * M ^ 2) := by
  have hor2_nx : (AC02Formula.orList fs₂).hasNoXor = true := by
    dsimp only [AC02Formula.hasNoXor]
    rw [allNoXor_eq_all_loc, List.all_eq_true]
    exact hfs2_nx
  have houter : AC0DerivesL cnf d avail W
      (fs₁.map fun f₁ => (⟨[f₁, .orList fs₂], Δ⟩ : AC0Sequent n)) (fs₁.length * (4 * M + 2)) := by
    refine AC0DerivesL.map fs₁ (fun f₁ => ⟨[f₁, .orList fs₂], Δ⟩) (4 * M + 2) fun f₁ hf₁ => ?_
    have hf1_s := hfs1_s f₁ hf₁
    have hf1_d := hfs1_d f₁ hf₁
    have hf1_nx := hfs1_nx f₁ hf₁
    have hinner : AC0DerivesL cnf d avail W
        (fs₂.map fun f₂ => (⟨[f₂, f₁], Δ⟩ : AC0Sequent n)) (4 * M) := by
      have hm := AC0DerivesL.map fs₂ (fun f₂ => (⟨[f₂, f₁], Δ⟩ : AC0Sequent n)) 4
        (fun f₂ hf₂ => hpair f₁ hf₁ f₂ hf₂)
      exact hm.steps_le (by have := Nat.mul_le_mul_right 4 hl2; omega)
    have hor2 : AC0Derives cnf d ((fs₂.map fun f₂ => ⟨[f₂, f₁], Δ⟩) ++ avail) W
        ⟨[.orList fs₂, f₁], Δ⟩ 1 :=
      AC0Derives.orL_of_avail fs₂ [f₁] Δ
        (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact hf1_nx) hΔ_nx
        (fun f₂ hf₂ => List.mem_append_left _ (List.mem_map_of_mem hf₂))
        (seqDepth_le_of_parts
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | h1
            · exact hor2_d
            · obtain rfl := List.mem_singleton.mp h1; exact hf1_d) hΔ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    have hswap : AC0Derives cnf d (⟨[.orList fs₂, f₁], Δ⟩ :: avail) W
        ⟨[f₁, .orList fs₂], Δ⟩ 1 :=
      AC0Derives.struct_of_avail _ List.mem_cons_self [f₁, .orList fs₂] Δ
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp h1; exact List.mem_cons_self)
        (fun ψ hψ => hψ)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1
          · exact hf1_nx
          · obtain rfl := List.mem_singleton.mp h1; exact hor2_nx)
        hΔ_nx
        (seqDepth_le_of_parts
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | h1
            · exact hf1_d
            · obtain rfl := List.mem_singleton.mp h1; exact hor2_d) hΔ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
    exact (AC0DerivesL.chain (AC0DerivesL.chain hinner hor2) hswap).steps_le (by omega)
  have hor1 : AC0Derives cnf d ((fs₁.map fun f₁ => ⟨[f₁, .orList fs₂], Δ⟩) ++ avail) W
      ⟨[.orList fs₁, .orList fs₂], Δ⟩ 1 :=
    AC0Derives.orL_of_avail fs₁ [.orList fs₂] Δ
      (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact hor2_nx) hΔ_nx
      (fun f₁ hf₁ => List.mem_append_left _ (List.mem_map_of_mem hf₁))
      (seqDepth_le_of_parts
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1
          · exact hor1_d
          · obtain rfl := List.mem_singleton.mp h1; exact hor2_d) hΔ_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  refine (AC0DerivesL.chain houter hor1).steps_le ?_
  have h1 : fs₁.length * (4 * M + 2) ≤ M * (4 * M + 2) := Nat.mul_le_mul_right _ hl1
  have h2 : M * (4 * M + 2) = 4 * M ^ 2 + 2 * M := by
    rw [Nat.pow_two, Nat.mul_add]; ac_rfl
  have hMle : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left M hM
  have h1le : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM
  omega

/-- Lift an available child-pair sequent `⟨[child1, child2], Δ₀⟩` at index `j < B` to
`⟨[baryTupleForm B leaves₂ h off t₂, baryTupleForm B leaves₁ h off t₁], Δ⟩` in `4` steps. -/
private theorem andL_pair_from_avail {n : Nat} {cnf : CNF n} {B s₀ K h off j : Nat}
    {leaves₁ leaves₂ : Nat → AC02Formula n} {t₁ t₂ : List Nat}
    {avail : List (AC0Sequent n)} {Δ₀ Δ : List (AC02Formula n)}
    (hB : 2 ≤ B) (hh : h + 1 ≤ K) (hj : j < B)
    (hl1_nx : ∀ i, (leaves₁ i).hasNoXor = true) (hl2_nx : ∀ i, (leaves₂ i).hasNoXor = true)
    (hl1_d : ∀ i, (leaves₁ i).depth ≤ 1) (hl2_d : ∀ i, (leaves₂ i).depth ≤ 1)
    (hl1_s : ∀ i, (leaves₁ i).size ≤ s₀) (hl2_s : ∀ i, (leaves₂ i).size ≤ s₀)
    (hΔ_sub : ∀ ψ ∈ Δ₀, ψ ∈ Δ) (hΔ_nx : ∀ ψ ∈ Δ, ψ.hasNoXor = true)
    (hΔ_d : ∀ ψ ∈ Δ, ψ.depth ≤ 2 * K + 1) (hΔ_s : AC02Formula.size.sumSize Δ ≤ 2)
    (hav : (⟨[baryCount B leaves₁ h (off + j * B ^ h) (t₁.getD j 0),
              baryCount B leaves₂ h (off + j * B ^ h) (t₂.getD j 0)], Δ₀⟩ : AC0Sequent n) ∈ avail) :
    AC0Derives cnf (2 * K + 1) avail (baryW B s₀ K)
      ⟨[baryTupleForm B leaves₂ h off t₂, baryTupleForm B leaves₁ h off t₁], Δ⟩ 4 := by
  let d := 2 * K + 1
  let S := barySizeBound B s₀ K
  let W := baryW B s₀ K
  have hWexp : W = 2 * (B ^ K * S) + B * S + 8 * S + 2 * B ^ K + 16 := baryW_eq_expanded B s₀ K
  have hSh : barySizeBound B s₀ h ≤ S := barySizeBound_mono B s₀ (by omega) (by omega)
  have hSh1 : barySizeBound B s₀ (h + 1) ≤ S := barySizeBound_mono B s₀ (by omega) hh
  let c1 := baryCount B leaves₁ h (off + j * B ^ h) (t₁.getD j 0)
  let c2 := baryCount B leaves₂ h (off + j * B ^ h) (t₂.getD j 0)
  let f1 := baryTupleForm B leaves₁ h off t₁
  let f2 := baryTupleForm B leaves₂ h off t₂
  let ls1 := (List.range B).map fun i => baryCount B leaves₁ h (off + i * B ^ h) (t₁.getD i 0)
  let ls2 := (List.range B).map fun i => baryCount B leaves₂ h (off + i * B ^ h) (t₂.getD i 0)
  have hc1_nx : c1.hasNoXor = true := baryCount_hasNoXor B leaves₁ hl1_nx h _ _
  have hc2_nx : c2.hasNoXor = true := baryCount_hasNoXor B leaves₂ hl2_nx h _ _
  have hf1_nx : f1.hasNoXor = true := baryTupleForm_hasNoXor B leaves₁ hl1_nx h off t₁
  have hf2_nx : f2.hasNoXor = true := baryTupleForm_hasNoXor B leaves₂ hl2_nx h off t₂
  have hc1_d : c1.depth ≤ d := by
    dsimp only [c1, d]; have := baryCount_depth_le B leaves₁ hl1_d h (off + j * B ^ h) (t₁.getD j 0); omega
  have hc2_d : c2.depth ≤ d := by
    dsimp only [c2, d]; have := baryCount_depth_le B leaves₂ hl2_d h (off + j * B ^ h) (t₂.getD j 0); omega
  have hf1_d : f1.depth ≤ d := by
    dsimp only [f1, d]; have := baryTupleForm_depth_le B leaves₁ hl1_d h off t₁; omega
  have hf2_d : f2.depth ≤ d := by
    dsimp only [f2, d]; have := baryTupleForm_depth_le B leaves₂ hl2_d h off t₂; omega
  have hc1_s : c1.size ≤ S := Nat.le_trans (baryCount_size_le B s₀ leaves₁ hl1_s h _ _) hSh
  have hc2_s : c2.size ≤ S := Nat.le_trans (baryCount_size_le B s₀ leaves₂ hl2_s h _ _) hSh
  have hf1_s : f1.size ≤ S := Nat.le_trans (baryTupleForm_size_le B s₀ leaves₁ hl1_s h off t₁) hSh1
  have hf2_s : f2.size ≤ S := Nat.le_trans (baryTupleForm_size_le B s₀ leaves₂ hl2_s h off t₂) hSh1
  have hget1 : ls1.getD j (.const false) = c1 := by
    have hj' : j < ls1.length := by simp [ls1, hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    simp [ls1, c1]
  have hget2 : ls2.getD j (.const false) = c2 := by
    have hj' : j < ls2.length := by simp [ls2, hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    simp [ls2, c2]
  have h1 : AC0Derives cnf d avail W ⟨[c1, c2], Δ⟩ 1 :=
    AC0Derives.struct_of_avail ⟨[c1, c2], Δ₀⟩ hav [c1, c2] Δ (fun x hx => hx) hΔ_sub
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hc1_nx
        · obtain rfl := List.mem_singleton.mp hr; exact hc2_nx)
      hΔ_nx
      (seqDepth_le_of_parts (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hc1_d
        · obtain rfl := List.mem_singleton.mp hr; exact hc2_d) hΔ_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h2 : AC0Derives cnf d (⟨[c1, c2], Δ⟩ :: avail) W ⟨[f1, c2], Δ⟩ 1 :=
    AC0Derives.andL_of_avail j ls1 [c2] Δ (by simp [ls1, hj])
      (fun g hg => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact baryCount_hasNoXor B leaves₁ hl1_nx h _ _)
      (by rw [hget1]; exact List.mem_cons_self)
      (seqDepth_le_of_parts (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hf1_d
        · obtain rfl := List.mem_singleton.mp hr; exact hc2_d) hΔ_d)
      (by change f1.size + (c2.size + 0) + AC02Formula.size.sumSize Δ + 1 ≤ W; omega)
  have h3 : AC0Derives cnf d (⟨[f1, c2], Δ⟩ :: avail) W ⟨[c2, f1], Δ⟩ 1 :=
    AC0Derives.struct_of_avail _ List.mem_cons_self [c2, f1] Δ
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hr; exact List.mem_cons_self)
      (fun ψ hψ => hψ)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hc2_nx
        · obtain rfl := List.mem_singleton.mp hr; exact hf1_nx)
      hΔ_nx
      (seqDepth_le_of_parts (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hc2_d
        · obtain rfl := List.mem_singleton.mp hr; exact hf1_d) hΔ_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have h4 : AC0Derives cnf d (⟨[c2, f1], Δ⟩ :: avail) W ⟨[f2, f1], Δ⟩ 1 :=
    AC0Derives.andL_of_avail j ls2 [f1] Δ (by simp [ls2, hj])
      (fun g hg => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact baryCount_hasNoXor B leaves₂ hl2_nx h _ _)
      (by rw [hget2]; exact List.mem_cons_self)
      (seqDepth_le_of_parts (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hf2_d
        · obtain rfl := List.mem_singleton.mp hr; exact hf1_d) hΔ_d)
      (by change f2.size + (f1.size + 0) + AC02Formula.size.sumSize Δ + 1 ≤ W; omega)
  exact AC0DerivesL.chain (AC0DerivesL.chain (AC0DerivesL.chain h1 h2) h3) h4

/-- Step-count budget for `baryCount_exclusivity` at height `h`. -/
def exclSteps (B : Nat) : Nat → Nat
  | 0 => 6
  | h + 1 => B * exclSteps B h + (B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2)

/-- **Exclusivity Lemma (`baryCount_exclusivity`):**
For any height `h ≤ K`, every pair `c₁ ≠ c₂` in `{0, ..., B ^ h}` satisfies
`baryCount c₁, baryCount c₂ ⇒` within depth `2 * K + 1`, width `baryW B s₀ K`, and
`exclSteps B h` steps. -/
theorem baryCount_exclusivity {n : Nat} (cnf : CNF n) (B s₀ K : Nat)
    (hB : 2 ≤ B) (hs₀ : 1 ≤ s₀)
    (leaves : Nat → AC02Formula n)
    (hleaves_nx : ∀ i, (leaves i).hasNoXor = true)
    (hleaves_d : ∀ i, (leaves i).depth ≤ 1)
    (hleaves_s : ∀ i, (leaves i).size ≤ s₀) :
    ∀ (h off : Nat), h ≤ K → ∀ (avail : List (AC0Sequent n)),
      AC0DerivesL cnf (2 * K + 1) avail (baryW B s₀ K) (baryExclSeqs B leaves h off) (exclSteps B h)
  | 0, off, _, avail => by
      dsimp only [exclSteps, baryExclSeqs]
      have hWexp := baryW_eq_expanded B s₀ K
      have hS_ge : s₀ + 1 ≤ barySizeBound B s₀ K :=
        barySizeBound_mono B s₀ (by omega) (Nat.zero_le K)
      have hlf_s : (leaves off).size ≤ barySizeBound B s₀ K :=
        Nat.le_trans (hleaves_s off) (by omega)
      have hlf_d : (leaves off).depth ≤ 2 * K + 1 := by have := hleaves_d off; omega
      have hpair : ∀ c₁ ∈ List.range (B ^ 0 + 1),
          ∀ c₂ ∈ (List.range (B ^ 0 + 1)).filter (fun x => decide (c₁ ≠ x)),
            AC0Derives cnf (2 * K + 1) avail (baryW B s₀ K)
              ⟨[baryCount B leaves 0 off c₁, baryCount B leaves 0 off c₂], []⟩ 3 := by
        intro c₁ hc₁ c₂ hc₂
        have hc1 : c₁ < 2 := by simpa using List.mem_range.mp hc₁
        obtain ⟨hc2r, hne⟩ := List.mem_filter.mp hc₂
        have hc2 : c₂ < 2 := by simpa using List.mem_range.mp hc2r
        have hne' : c₁ ≠ c₂ := of_decide_eq_true hne
        have hax : AC0Derives cnf (2 * K + 1) avail (baryW B s₀ K)
            ⟨[leaves off], [leaves off]⟩ 1 :=
          AC0Derives.ax (leaves off) (hleaves_nx off)
            (seqDepth_le_of_parts
              (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact hlf_d)
              (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact hlf_d))
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
        have hnl : AC0Derives cnf (2 * K + 1) (⟨[leaves off], [leaves off]⟩ :: avail)
            (baryW B s₀ K) ⟨[.neg (leaves off), leaves off], []⟩ 1 :=
          AC0Derives.negL_of_avail (leaves off) [leaves off] [] List.mem_cons_self
            (seqDepth_le_of_parts
              (fun φ hφ => by
                rcases List.mem_cons.mp hφ with rfl | hr
                · simpa [AC02Formula.depth] using hlf_d
                · obtain rfl := List.mem_singleton.mp hr; exact hlf_d)
              (fun _ h => by cases h))
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
        have h01 := AC0DerivesL.chain hax hnl
        rcases (by omega : (c₁ = 0 ∧ c₂ = 1) ∨ (c₁ = 1 ∧ c₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h01.steps_le (by omega)
        · have hsw : AC0Derives cnf (2 * K + 1) (⟨[.neg (leaves off), leaves off], []⟩ :: avail)
              (baryW B s₀ K) ⟨[leaves off, .neg (leaves off)], []⟩ 1 :=
            AC0Derives.struct_of_avail _ List.mem_cons_self [leaves off, .neg (leaves off)] []
              (fun φ hφ => by
                rcases List.mem_cons.mp hφ with rfl | hr
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · obtain rfl := List.mem_singleton.mp hr; exact List.mem_cons_self)
              (fun _ h => by cases h)
              (fun φ hφ => by
                rcases List.mem_cons.mp hφ with rfl | hr
                · exact hleaves_nx off
                · obtain rfl := List.mem_singleton.mp hr; exact hleaves_nx off)
              (fun _ h => by cases h)
              (seqDepth_le_of_parts
                (fun φ hφ => by
                  rcases List.mem_cons.mp hφ with rfl | hr
                  · exact hlf_d
                  · obtain rfl := List.mem_singleton.mp hr; simpa [AC02Formula.depth] using hlf_d)
                (fun _ h => by cases h))
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
          exact AC0DerivesL.chain h01 hsw
      have hfm := AC0DerivesL.flatMap_map (List.range (B ^ 0 + 1))
        (fun c₁ => ((List.range (B ^ 0 + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).map fun c₂ =>
          ⟨[baryCount B leaves 0 off c₁, baryCount B leaves 0 off c₂], []⟩) 3
        fun c₁ hc₁ => by
          have hm := AC0DerivesL.map ((List.range (B ^ 0 + 1)).filter fun c₂ => decide (c₁ ≠ c₂))
            (fun c₂ => ⟨[baryCount B leaves 0 off c₁, baryCount B leaves 0 off c₂], []⟩) 3
            (fun c₂ hc₂ => hpair c₁ hc₁ c₂ hc₂)
          have hfl : ((List.range (B ^ 0 + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).length ≤ 1 := by
            have hc1 : c₁ < 2 := by simpa using List.mem_range.mp hc₁
            rw [Nat.pow_zero]
            rcases (by omega : c₁ = 0 ∨ c₁ = 1) with rfl | rfl <;> decide
          exact hm.steps_le (by omega)
      exact hfm.steps_le (by simp)
  | h + 1, off, hh, avail => by
      dsimp only [exclSteps]
      let d := 2 * K + 1
      let S := barySizeBound B s₀ K
      let W := baryW B s₀ K
      have hWexp : W = 2 * (B ^ K * S) + B * S + 8 * S + 2 * B ^ K + 16 := baryW_eq_expanded B s₀ K
      have hS_h1 : barySizeBound B s₀ (h + 1) ≤ S := barySizeBound_mono B s₀ (by omega) hh
      have hchildren : AC0DerivesL cnf d avail W
          ((List.range B).flatMap fun j => baryExclSeqs B leaves h (off + j * B ^ h))
          (B * exclSteps B h) := by
        simpa only [List.length_range] using AC0DerivesL.flatMap_map (List.range B)
          (fun j => baryExclSeqs B leaves h (off + j * B ^ h)) (exclSteps B h)
          (fun j _ => baryCount_exclusivity cnf B s₀ K hB hs₀ leaves hleaves_nx hleaves_d hleaves_s
            h (off + j * B ^ h) (by omega) avail)
      let childAv := ((List.range B).flatMap fun j => baryExclSeqs B leaves h (off + j * B ^ h)) ++ avail
      let M := (B ^ h + 1) ^ B
      have hM : 1 ≤ M := Nat.one_le_pow B (B ^ h + 1) (Nat.succ_pos _)
      have hbody : AC0DerivesL cnf d childAv W (baryExclSeqs B leaves (h + 1) off)
          ((B ^ (h + 1) + 1) ^ 2 * (7 * M ^ 2)) := by
        dsimp only [baryExclSeqs]
        have hfm : AC0DerivesL cnf d childAv W _ _ := AC0DerivesL.flatMap_map (List.range (B ^ (h + 1) + 1))
          (fun c₁ => ((List.range (B ^ (h + 1) + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).map fun c₂ =>
            ⟨[baryCount B leaves (h + 1) off c₁, baryCount B leaves (h + 1) off c₂], []⟩)
          ((B ^ (h + 1) + 1) * (7 * M ^ 2))
          fun c₁ _ => by
            have hm : AC0DerivesL cnf d childAv W _ _ := AC0DerivesL.map
              ((List.range (B ^ (h + 1) + 1)).filter fun c₂ => decide (c₁ ≠ c₂))
              (fun c₂ => ⟨[baryCount B leaves (h + 1) off c₁, baryCount B leaves (h + 1) off c₂], []⟩)
              (7 * M ^ 2) fun c₂ hc₂ => by
                have hne : c₁ ≠ c₂ := of_decide_eq_true (List.mem_filter.mp hc₂).2
                rw [baryCount_succ_eq B leaves h off c₁, baryCount_succ_eq B leaves h off c₂]
                refine doubleOrL_bary (S := S) hM
                  (by rw [List.length_map]; exact tuplesWithSum_length_le B (B ^ h) c₁)
                  (by rw [List.length_map]; exact tuplesWithSum_length_le B (B ^ h) c₂)
                  (by omega)
                  (Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s (h + 1) off c₁) hS_h1)
                  (Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s (h + 1) off c₂) hS_h1)
                  (by
                    rw [← baryCount_succ_eq]
                    have := baryCount_depth_le B leaves hleaves_d (h + 1) off c₁
                    dsimp only [d]; omega)
                  (by
                    rw [← baryCount_succ_eq]
                    have := baryCount_depth_le B leaves hleaves_d (h + 1) off c₂
                    dsimp only [d]; omega)
                  (fun f hf => by
                    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                    exact Nat.le_trans (baryTupleForm_size_le B s₀ leaves hleaves_s h off t) hS_h1)
                  (fun f hf => by
                    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                    have := baryTupleForm_depth_le B leaves hleaves_d h off t
                    dsimp only [d]; omega)
                  (fun f hf => by
                    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                    exact baryTupleForm_hasNoXor B leaves hleaves_nx h off t)
                  (fun f hf => by
                    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                    exact baryTupleForm_hasNoXor B leaves hleaves_nx h off t)
                  (fun _ h => by cases h) (fun _ h => by cases h) (Nat.zero_le 2)
                  fun f₁ hf₁ f₂ hf₂ => by
                    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hf₁
                    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hf₂
                    obtain ⟨hl1, hc1, hs1⟩ := (mem_tuplesWithSum_iff B (B ^ h) c₁ t₁).mp ht₁
                    obtain ⟨hl2, hc2, hs2⟩ := (mem_tuplesWithSum_iff B (B ^ h) c₂ t₂).mp ht₂
                    obtain ⟨j, hj, hjne⟩ := exists_diff_idx_of_sum_ne B hl1 hl2 (by omega)
                    have ht1j : t₁.getD j 0 ≤ B ^ h := by
                      have hj' : j < t₁.length := by omega
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                      exact hc1 _ (List.getElem_mem hj')
                    have ht2j : t₂.getD j 0 ≤ B ^ h := by
                      have hj' : j < t₂.length := by omega
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                      exact hc2 _ (List.getElem_mem hj')
                    have hav_j : (⟨[baryCount B leaves h (off + j * B ^ h) (t₁.getD j 0),
                        baryCount B leaves h (off + j * B ^ h) (t₂.getD j 0)], []⟩ : AC0Sequent n) ∈
                        childAv :=
                      List.mem_append_left _ (List.mem_flatMap.mpr
                        ⟨j, List.mem_range.mpr hj, mem_baryExclSeqs ht1j ht2j hjne⟩)
                    exact andL_pair_from_avail hB hh hj hleaves_nx hleaves_nx hleaves_d hleaves_d
                      hleaves_s hleaves_s (fun _ h => by cases h) (fun _ h => by cases h)
                      (fun _ h => by cases h) (Nat.zero_le 2) hav_j
            have hflen : ((List.range (B ^ (h + 1) + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).length ≤
                B ^ (h + 1) + 1 :=
              Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
            exact hm.steps_le (Nat.mul_le_mul_right _ hflen)
        rw [List.length_range] at hfm
        exact hfm.steps_le (by rw [Nat.pow_two (B ^ (h + 1) + 1), Nat.mul_assoc])
      exact AC0DerivesL.chain hchildren hbody

/-- Step-count budget for `baryCount_inc_single_leaf` at height `h`. -/
def incSteps (B : Nat) : Nat → Nat
  | 0 => 4
  | h + 1 => B * exclSteps B h + incSteps B h + (B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2)

/-- **Single-Leaf Monotone Increment Lemma (`baryCount_inc_single_leaf`):**
If `leaves₁` and `leaves₂` agree on `[off, off + B ^ h) \ {idx}` with `off ≤ idx < off + B ^ h`,
and `avail` contains `⟨[leaves₁ idx], [leaves₂ idx]⟩` and `⟨[leaves₂ idx], [leaves₁ idx, P]⟩`,
then `baryIncSeqs B leaves₁ leaves₂ P h off` is derivable in depth `2 * K + 1`, width
`baryW B s₀ K`, and `incSteps B h` steps. -/
theorem baryCount_inc_single_leaf {n : Nat} (cnf : CNF n) (B s₀ K : Nat)
    (hB : 2 ≤ B) (hs₀ : 1 ≤ s₀)
    (leaves₁ leaves₂ : Nat → AC02Formula n) (P : AC02Formula n) (idx : Nat)
    (hl1_nx : ∀ i, (leaves₁ i).hasNoXor = true) (hl2_nx : ∀ i, (leaves₂ i).hasNoXor = true)
    (hl1_d : ∀ i, (leaves₁ i).depth ≤ 1) (hl2_d : ∀ i, (leaves₂ i).depth ≤ 1)
    (hl1_s : ∀ i, (leaves₁ i).size ≤ s₀) (hl2_s : ∀ i, (leaves₂ i).size ≤ s₀)
    (hP_nx : P.hasNoXor = true) (hP_d : P.depth ≤ 1) (hP_s : P.size ≤ 2)
    (hagree : ∀ i, i ≠ idx → leaves₁ i = leaves₂ i) :
    ∀ (h off : Nat), h ≤ K → off ≤ idx → idx < off + B ^ h →
      ∀ (avail : List (AC0Sequent n)),
      (⟨[leaves₁ idx], [leaves₂ idx]⟩ : AC0Sequent n) ∈ avail →
      (⟨[leaves₂ idx], [leaves₁ idx, P]⟩ : AC0Sequent n) ∈ avail →
      AC0DerivesL cnf (2 * K + 1) avail (baryW B s₀ K)
        (baryIncSeqs B leaves₁ leaves₂ P h off) (incSteps B h)
  | 0, off, _, hlo, hhi, avail, hmono, hinc => by
      have hidx_eq : off = idx := by simp at hhi; omega
      subst hidx_eq
      dsimp only [incSteps, baryIncSeqs]
      have hWexp := baryW_eq_expanded B s₀ K
      have hS_ge : s₀ + 1 ≤ barySizeBound B s₀ K :=
        barySizeBound_mono B s₀ (by omega) (Nat.zero_le K)
      have hl1s : (leaves₁ off).size ≤ barySizeBound B s₀ K :=
        Nat.le_trans (hl1_s off) (by omega)
      have hl2s : (leaves₂ off).size ≤ barySizeBound B s₀ K :=
        Nat.le_trans (hl2_s off) (by omega)
      have hl1d : (leaves₁ off).depth ≤ 2 * K + 1 := by have := hl1_d off; omega
      have hl2d : (leaves₂ off).depth ≤ 2 * K + 1 := by have := hl2_d off; omega
      have hPd : P.depth ≤ 2 * K + 1 := by omega
      have hpair : ∀ c₁ ∈ List.range (B ^ 0 + 1),
          ∀ c₂ ∈ (List.range (B ^ 0 + 1)).filter (fun x => decide (c₁ ≠ x)),
            AC0Derives cnf (2 * K + 1) avail (baryW B s₀ K)
              ⟨[baryCount B leaves₁ 0 off c₁, baryCount B leaves₂ 0 off c₂],
                if c₂ = c₁ + 1 then [P] else []⟩ 2 := by
        intro c₁ hc₁ c₂ hc₂
        have hc1 : c₁ < 2 := by simpa using List.mem_range.mp hc₁
        obtain ⟨hc2r, hne⟩ := List.mem_filter.mp hc₂
        have hc2 : c₂ < 2 := by simpa using List.mem_range.mp hc2r
        have hne' : c₁ ≠ c₂ := of_decide_eq_true hne
        rcases (by omega : (c₁ = 0 ∧ c₂ = 1) ∨ (c₁ = 1 ∧ c₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [↓reduceIte, baryCount]
          have hnl : AC0Derives cnf (2 * K + 1) avail (baryW B s₀ K)
              ⟨[.neg (leaves₁ off), leaves₂ off], [P]⟩ 1 :=
            AC0Derives.negL_of_avail (leaves₁ off) [leaves₂ off] [P] hinc
              (seqDepth_le_of_parts
                (fun φ hφ => by
                  rcases List.mem_cons.mp hφ with rfl | hr
                  · simpa [AC02Formula.depth] using hl1d
                  · obtain rfl := List.mem_singleton.mp hr; exact hl2d)
                (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact hPd))
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
          exact hnl.steps_le (by omega)
        · simp only [show ¬(0 = 1 + 1) by decide, ↓reduceIte, baryCount]
          have hnl : AC0Derives cnf (2 * K + 1) avail (baryW B s₀ K)
              ⟨[.neg (leaves₂ off), leaves₁ off], []⟩ 1 :=
            AC0Derives.negL_of_avail (leaves₂ off) [leaves₁ off] [] hmono
              (seqDepth_le_of_parts
                (fun φ hφ => by
                  rcases List.mem_cons.mp hφ with rfl | hr
                  · simpa [AC02Formula.depth] using hl2d
                  · obtain rfl := List.mem_singleton.mp hr; exact hl1d)
                (fun _ h => by cases h))
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
          have hsw : AC0Derives cnf (2 * K + 1) (⟨[.neg (leaves₂ off), leaves₁ off], []⟩ :: avail)
              (baryW B s₀ K) ⟨[leaves₁ off, .neg (leaves₂ off)], []⟩ 1 :=
            AC0Derives.struct_of_avail _ List.mem_cons_self [leaves₁ off, .neg (leaves₂ off)] []
              (fun φ hφ => by
                rcases List.mem_cons.mp hφ with rfl | hr
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · obtain rfl := List.mem_singleton.mp hr; exact List.mem_cons_self)
              (fun _ h => by cases h)
              (fun φ hφ => by
                rcases List.mem_cons.mp hφ with rfl | hr
                · exact hl1_nx off
                · obtain rfl := List.mem_singleton.mp hr; exact hl2_nx off)
              (fun _ h => by cases h)
              (seqDepth_le_of_parts
                (fun φ hφ => by
                  rcases List.mem_cons.mp hφ with rfl | hr
                  · exact hl1d
                  · obtain rfl := List.mem_singleton.mp hr; simpa [AC02Formula.depth] using hl2d)
                (fun _ h => by cases h))
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
          exact AC0DerivesL.chain hnl hsw
      have hfm := AC0DerivesL.flatMap_map (List.range (B ^ 0 + 1))
        (fun c₁ => ((List.range (B ^ 0 + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).map fun c₂ =>
          ⟨[baryCount B leaves₁ 0 off c₁, baryCount B leaves₂ 0 off c₂],
            if c₂ = c₁ + 1 then [P] else []⟩) 2
        fun c₁ hc₁ => by
          have hm := AC0DerivesL.map ((List.range (B ^ 0 + 1)).filter fun c₂ => decide (c₁ ≠ c₂))
            (fun c₂ => ⟨[baryCount B leaves₁ 0 off c₁, baryCount B leaves₂ 0 off c₂],
              if c₂ = c₁ + 1 then [P] else []⟩) 2
            (fun c₂ hc₂ => hpair c₁ hc₁ c₂ hc₂)
          have hfl : ((List.range (B ^ 0 + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).length ≤ 1 := by
            have hc1 : c₁ < 2 := by simpa using List.mem_range.mp hc₁
            rw [Nat.pow_zero]
            rcases (by omega : c₁ = 0 ∨ c₁ = 1) with rfl | rfl <;> decide
          exact hm.steps_le (by omega)
      exact hfm.steps_le (by simp)
  | h + 1, off, hh, hlo, hhi, avail, hmono, hinc => by
      dsimp only [incSteps]
      let d := 2 * K + 1
      let S := barySizeBound B s₀ K
      let W := baryW B s₀ K
      have hWexp : W = 2 * (B ^ K * S) + B * S + 8 * S + 2 * B ^ K + 16 := baryW_eq_expanded B s₀ K
      have hS_h1 : barySizeBound B s₀ (h + 1) ≤ S := barySizeBound_mono B s₀ (by omega) hh
      have hBh_pos : 0 < B ^ h := Nat.pow_pos (by omega)
      let jStar := (idx - off) / B ^ h
      have hjStar_lt : jStar < B := by
        dsimp only [jStar]
        refine Nat.div_lt_of_lt_mul ?_
        rw [Nat.pow_succ] at hhi
        omega
      have hjStar_lo : off + jStar * B ^ h ≤ idx := by
        dsimp only [jStar]
        have hle := Nat.div_mul_le_self (idx - off) (B ^ h)
        omega
      have hjStar_hi : idx < off + jStar * B ^ h + B ^ h := by
        dsimp only [jStar]
        have hdm := Nat.div_add_mod (idx - off) (B ^ h)
        rw [Nat.mul_comm (B ^ h)] at hdm
        have hmod := Nat.mod_lt (idx - off) hBh_pos
        omega
      have hExclSibs : AC0DerivesL cnf d avail W
          ((List.range B).flatMap fun j => baryExclSeqs B leaves₁ h (off + j * B ^ h))
          (B * exclSteps B h) := by
        simpa only [List.length_range] using AC0DerivesL.flatMap_map (List.range B)
          (fun j => baryExclSeqs B leaves₁ h (off + j * B ^ h)) (exclSteps B h)
          (fun j _ => baryCount_exclusivity cnf B s₀ K hB hs₀ leaves₁ hl1_nx hl1_d hl1_s
            h (off + j * B ^ h) (by omega) avail)
      have hIncChild : AC0DerivesL cnf d avail W
          (baryIncSeqs B leaves₁ leaves₂ P h (off + jStar * B ^ h)) (incSteps B h) :=
        baryCount_inc_single_leaf cnf B s₀ K hB hs₀ leaves₁ leaves₂ P idx hl1_nx hl2_nx
          hl1_d hl2_d hl1_s hl2_s hP_nx hP_d hP_s hagree h (off + jStar * B ^ h) (by omega)
          hjStar_lo hjStar_hi avail hmono hinc
      have hprep := AC0DerivesL.append hExclSibs hIncChild
      let childAv := (((List.range B).flatMap fun j => baryExclSeqs B leaves₁ h (off + j * B ^ h)) ++
        baryIncSeqs B leaves₁ leaves₂ P h (off + jStar * B ^ h)) ++ avail
      let M := (B ^ h + 1) ^ B
      have hM : 1 ≤ M := Nat.one_le_pow B (B ^ h + 1) (Nat.succ_pos _)
      have hbody : AC0DerivesL cnf d childAv W (baryIncSeqs B leaves₁ leaves₂ P (h + 1) off)
          ((B ^ (h + 1) + 1) ^ 2 * (7 * M ^ 2)) := by
        dsimp only [baryIncSeqs]
        have hfm : AC0DerivesL cnf d childAv W _ _ := AC0DerivesL.flatMap_map (List.range (B ^ (h + 1) + 1))
          (fun c₁ => ((List.range (B ^ (h + 1) + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).map fun c₂ =>
            ⟨[baryCount B leaves₁ (h + 1) off c₁, baryCount B leaves₂ (h + 1) off c₂],
              if c₂ = c₁ + 1 then [P] else []⟩)
          ((B ^ (h + 1) + 1) * (7 * M ^ 2))
          fun c₁ _ => by
            have hm : AC0DerivesL cnf d childAv W _ _ := AC0DerivesL.map
              ((List.range (B ^ (h + 1) + 1)).filter fun c₂ => decide (c₁ ≠ c₂))
              (fun c₂ => ⟨[baryCount B leaves₁ (h + 1) off c₁, baryCount B leaves₂ (h + 1) off c₂],
                if c₂ = c₁ + 1 then [P] else []⟩)
              (7 * M ^ 2) fun c₂ hc₂ => by
                have hne : c₁ ≠ c₂ := of_decide_eq_true (List.mem_filter.mp hc₂).2
                let Δ : List (AC02Formula n) := if c₂ = c₁ + 1 then [P] else []
                have hΔ_nx : ∀ ψ ∈ Δ, ψ.hasNoXor = true := fun ψ hψ => by
                  dsimp only [Δ] at hψ; split_ifs at hψ
                  · obtain rfl := List.mem_singleton.mp hψ; exact hP_nx
                  · cases hψ
                have hΔ_d : ∀ ψ ∈ Δ, ψ.depth ≤ d := fun ψ hψ => by
                  dsimp only [Δ] at hψ; split_ifs at hψ
                  · obtain rfl := List.mem_singleton.mp hψ; dsimp only [d]; omega
                  · cases hψ
                have hΔ_s : AC02Formula.size.sumSize Δ ≤ 2 := by
                  dsimp only [Δ]; split_ifs
                  · dsimp only [AC02Formula.size.sumSize]; omega
                  · exact Nat.zero_le 2
                rw [baryCount_succ_eq B leaves₁ h off c₁, baryCount_succ_eq B leaves₂ h off c₂]
                refine doubleOrL_bary (S := S) hM
                  (by rw [List.length_map]; exact tuplesWithSum_length_le B (B ^ h) c₁)
                  (by rw [List.length_map]; exact tuplesWithSum_length_le B (B ^ h) c₂)
                  (by omega)
                  (Nat.le_trans (baryCount_size_le B s₀ leaves₁ hl1_s (h + 1) off c₁) hS_h1)
                  (Nat.le_trans (baryCount_size_le B s₀ leaves₂ hl2_s (h + 1) off c₂) hS_h1)
                  (by
                    rw [← baryCount_succ_eq]
                    have := baryCount_depth_le B leaves₁ hl1_d (h + 1) off c₁
                    dsimp only [d]; omega)
                  (by
                    rw [← baryCount_succ_eq]
                    have := baryCount_depth_le B leaves₂ hl2_d (h + 1) off c₂
                    dsimp only [d]; omega)
                  (fun f hf => by
                    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                    exact Nat.le_trans (baryTupleForm_size_le B s₀ leaves₁ hl1_s h off t) hS_h1)
                  (fun f hf => by
                    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                    have := baryTupleForm_depth_le B leaves₁ hl1_d h off t
                    dsimp only [d]; omega)
                  (fun f hf => by
                    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                    exact baryTupleForm_hasNoXor B leaves₁ hl1_nx h off t)
                  (fun f hf => by
                    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
                    exact baryTupleForm_hasNoXor B leaves₂ hl2_nx h off t)
                  hΔ_nx hΔ_d hΔ_s fun f₁ hf₁ f₂ hf₂ => by
                    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hf₁
                    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hf₂
                    obtain ⟨hl1, hc1, hs1⟩ := (mem_tuplesWithSum_iff B (B ^ h) c₁ t₁).mp ht₁
                    obtain ⟨hl2, hc2, hs2⟩ := (mem_tuplesWithSum_iff B (B ^ h) c₂ t₂).mp ht₂
                    by_cases hsib : (List.range B).any
                        (fun j => decide (j ≠ jStar ∧ t₁.getD j 0 ≠ t₂.getD j 0)) = true
                    · obtain ⟨j, hjr, hjp⟩ := List.any_eq_true.mp hsib
                      have hj : j < B := List.mem_range.mp hjr
                      obtain ⟨hjne_star, hjne⟩ := of_decide_eq_true hjp
                      have ht1j : t₁.getD j 0 ≤ B ^ h := by
                        have hj' : j < t₁.length := by omega
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                        exact hc1 _ (List.getElem_mem hj')
                      have ht2j : t₂.getD j 0 ≤ B ^ h := by
                        have hj' : j < t₂.length := by omega
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                        exact hc2 _ (List.getElem_mem hj')
                      have hcongr : baryCount B leaves₂ h (off + j * B ^ h) (t₂.getD j 0) =
                          baryCount B leaves₁ h (off + j * B ^ h) (t₂.getD j 0) := by
                        refine (baryCount_congr B leaves₁ leaves₂ h (off + j * B ^ h)
                          (t₂.getD j 0) fun i hi1 hi2 => hagree i ?_).symm
                        intro heq; subst heq
                        have hdiv : (i - off) / B ^ h = j := by
                          have h1 : i - off = B ^ h * j + (i - (off + j * B ^ h)) := by
                            have hc := Nat.mul_comm j (B ^ h); omega
                          rw [h1, Nat.mul_add_div hBh_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
                        exact hjne_star hdiv.symm
                      have hav_j : (⟨[baryCount B leaves₁ h (off + j * B ^ h) (t₁.getD j 0),
                          baryCount B leaves₂ h (off + j * B ^ h) (t₂.getD j 0)], []⟩ :
                          AC0Sequent n) ∈ childAv := by
                        rw [hcongr]
                        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
                          ⟨j, List.mem_range.mpr hj, mem_baryExclSeqs ht1j ht2j hjne⟩))
                      exact andL_pair_from_avail hB hh hj hl1_nx hl2_nx hl1_d hl2_d hl1_s hl2_s
                        (fun _ h => by cases h) hΔ_nx hΔ_d hΔ_s hav_j
                    · have hagree_t : ∀ i < t₁.length, i ≠ jStar → t₁.getD i 0 = t₂.getD i 0 := by
                        intro i hi hne_i
                        by_contra hneq
                        exact hsib (List.any_eq_true.mpr ⟨i, List.mem_range.mpr (by omega),
                          decide_eq_true ⟨hne_i, hneq⟩⟩)
                      have hsum_eq := sum_eq_add_other_of_agree_except t₁ t₂ jStar (by omega)
                        (by omega) hagree_t
                      have hne_star : t₁.getD jStar 0 ≠ t₂.getD jStar 0 := by omega
                      have hiff_plus : (t₂.getD jStar 0 = t₁.getD jStar 0 + 1) ↔ (c₂ = c₁ + 1) := by
                        omega
                      have hΔ_eq : (if t₂.getD jStar 0 = t₁.getD jStar 0 + 1 then [P] else []) = Δ := by
                        dsimp only [Δ]; split_ifs with h1 h2 h2
                        · rfl
                        · exact absurd (hiff_plus.mp h1) h2
                        · exact absurd (hiff_plus.mpr h2) h1
                        · rfl
                      have ht1s : t₁.getD jStar 0 ≤ B ^ h := by
                        have hj' : jStar < t₁.length := by omega
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                        exact hc1 _ (List.getElem_mem hj')
                      have ht2s : t₂.getD jStar 0 ≤ B ^ h := by
                        have hj' : jStar < t₂.length := by omega
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                        exact hc2 _ (List.getElem_mem hj')
                      have hav_star : (⟨[baryCount B leaves₁ h (off + jStar * B ^ h) (t₁.getD jStar 0),
                          baryCount B leaves₂ h (off + jStar * B ^ h) (t₂.getD jStar 0)], Δ⟩ :
                          AC0Sequent n) ∈ childAv := by
                        rw [← hΔ_eq]
                        exact List.mem_append_left _ (List.mem_append_right _
                          (mem_baryIncSeqs ht1s ht2s hne_star))
                      exact andL_pair_from_avail hB hh hjStar_lt hl1_nx hl2_nx hl1_d hl2_d hl1_s hl2_s
                        (fun ψ hψ => hψ) hΔ_nx hΔ_d hΔ_s hav_star
            have hflen : ((List.range (B ^ (h + 1) + 1)).filter fun c₂ => decide (c₁ ≠ c₂)).length ≤
                B ^ (h + 1) + 1 :=
              Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
            exact hm.steps_le (Nat.mul_le_mul_right _ hflen)
        rw [List.length_range] at hfm
        exact hfm.steps_le (by rw [Nat.pow_two (B ^ (h + 1) + 1), Nat.mul_assoc])
      exact AC0DerivesL.chain hprep hbody

/-- Step-count budget for `baryCount_all_false` at height `h`. -/
def allFalseSteps (B : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => B * allFalseSteps B h + B ^ (h + 1) * ((B ^ h + 1) ^ B + 1)

/-- **All-False Boundary Lemma (`baryCount_all_false`):**
If every leaf `leaves i` (`off ≤ i < off + B ^ h`) has `⟨[leaves i], []⟩ ∈ avail`, then
`baryCount B leaves h off c ⇒` is derivable for every `1 ≤ c ≤ B ^ h`. -/
theorem baryCount_all_false {n : Nat} (cnf : CNF n) (B s₀ K : Nat)
    (hB : 2 ≤ B) (hs₀ : 1 ≤ s₀)
    (leaves : Nat → AC02Formula n)
    (hleaves_nx : ∀ i, (leaves i).hasNoXor = true)
    (hleaves_d : ∀ i, (leaves i).depth ≤ 1)
    (hleaves_s : ∀ i, (leaves i).size ≤ s₀) :
    ∀ (h off : Nat), h ≤ K → ∀ (avail : List (AC0Sequent n)),
      (∀ i, off ≤ i → i < off + B ^ h → (⟨[leaves i], []⟩ : AC0Sequent n) ∈ avail) →
      AC0DerivesL cnf (2 * K + 1) avail (baryW B s₀ K)
        (baryAllFalseSeqs B leaves h off) (allFalseSteps B h)
  | 0, off, _, avail, hav => by
      dsimp only [allFalseSteps, baryAllFalseSeqs]
      refine AC0DerivesL.of_avail fun S hS => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hS
      have hc0 : c = 0 := by have := List.mem_range.mp hc; simp at this; omega
      subst hc0
      exact hav off (Nat.le_refl _) (by simp)
  | h + 1, off, hh, avail, hav => by
      dsimp only [allFalseSteps]
      let d := 2 * K + 1
      let S := barySizeBound B s₀ K
      let W := baryW B s₀ K
      have hWexp : W = 2 * (B ^ K * S) + B * S + 8 * S + 2 * B ^ K + 16 := baryW_eq_expanded B s₀ K
      have hS_h1 : barySizeBound B s₀ (h + 1) ≤ S := barySizeBound_mono B s₀ (by omega) hh
      have hchildren : AC0DerivesL cnf d avail W
          ((List.range B).flatMap fun j => baryAllFalseSeqs B leaves h (off + j * B ^ h))
          (B * allFalseSteps B h) := by
        simpa only [List.length_range] using AC0DerivesL.flatMap_map (List.range B)
          (fun j => baryAllFalseSeqs B leaves h (off + j * B ^ h)) (allFalseSteps B h)
          fun j hj => by
            have hjlt : j < B := List.mem_range.mp hj
            exact baryCount_all_false cnf B s₀ K hB hs₀ leaves hleaves_nx hleaves_d hleaves_s
              h (off + j * B ^ h) (by omega) avail fun i hi1 hi2 => by
                apply hav i (by omega)
                have hmul : (j + 1) * B ^ h ≤ B * B ^ h := Nat.mul_le_mul_right (B ^ h) hjlt
                rw [Nat.add_mul, Nat.one_mul] at hmul
                rw [Nat.pow_succ']; omega
      let childAv := ((List.range B).flatMap fun j => baryAllFalseSeqs B leaves h (off + j * B ^ h)) ++ avail
      have hbody : AC0DerivesL cnf d childAv W (baryAllFalseSeqs B leaves (h + 1) off)
          (B ^ (h + 1) * ((B ^ h + 1) ^ B + 1)) := by
        dsimp only [baryAllFalseSeqs]
        have hm : AC0DerivesL cnf d childAv W _ _ := AC0DerivesL.map (List.range (B ^ (h + 1)))
          (fun c => (⟨[baryCount B leaves (h + 1) off (c + 1)], []⟩ : AC0Sequent n))
          ((B ^ h + 1) ^ B + 1) fun c _ => by
            let ts := tuplesWithSum B (B ^ h) (c + 1)
            let fs := ts.map (baryTupleForm B leaves h off)
            have hprems : AC0DerivesL cnf d childAv W
                (fs.map fun f => (⟨[f], []⟩ : AC0Sequent n)) ((B ^ h + 1) ^ B) := by
              have hm2 : AC0DerivesL cnf d childAv W _ _ :=
                AC0DerivesL.map ts (fun t => (⟨[baryTupleForm B leaves h off t], []⟩ : AC0Sequent n)) 1
                fun t ht => by
                  obtain ⟨htlen, htcap, htsum⟩ := (mem_tuplesWithSum_iff B (B ^ h) (c + 1) t).mp ht
                  obtain ⟨j, hj, hjpos⟩ := exists_pos_idx_of_sum_pos B htlen (by omega)
                  have htjl : t.getD j 0 ≤ B ^ h := by
                    have hj' : j < t.length := by omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                    exact htcap _ (List.getElem_mem hj')
                  let ls := (List.range B).map fun i => baryCount B leaves h (off + i * B ^ h) (t.getD i 0)
                  have hget : ls.getD j (.const false) = baryCount B leaves h (off + j * B ^ h) (t.getD j 0) := by
                    have hj' : j < ls.length := by simp [ls, hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
                    simp [ls]
                  have hav_j : (⟨[baryCount B leaves h (off + j * B ^ h) (t.getD j 0)], []⟩ : AC0Sequent n) ∈
                      childAv := by
                    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩)
                    dsimp only [baryAllFalseSeqs]
                    refine List.mem_map.mpr ⟨t.getD j 0 - 1, List.mem_range.mpr (by omega), ?_⟩
                    rw [show t.getD j 0 - 1 + 1 = t.getD j 0 by omega]
                  exact AC0Derives.andL_of_avail (d := d) j ls [] [] (by simp [ls, hj])
                    (fun g hg => by
                      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
                      exact baryCount_hasNoXor B leaves hleaves_nx h _ _)
                    (by rw [hget]; exact hav_j)
                    (seqDepth_le_of_parts (fun φ hφ => by
                      obtain rfl := List.mem_singleton.mp hφ
                      change (baryTupleForm B leaves h off t).depth ≤ d
                      have := baryTupleForm_depth_le B leaves hleaves_d h off t
                      dsimp only [d]; omega) (fun _ h => by cases h))
                    (by
                      have hs := Nat.le_trans (baryTupleForm_size_le B s₀ leaves hleaves_s h off t) hS_h1
                      change (baryTupleForm B leaves h off t).size + 0 + 0 + 1 ≤ W; omega)
              have heq_f : fs.map (fun f => (⟨[f], []⟩ : AC0Sequent n)) =
                  ts.map (fun t => (⟨[baryTupleForm B leaves h off t], []⟩ : AC0Sequent n)) := by
                dsimp only [fs]; rw [List.map_map]; rfl
              rw [heq_f]
              exact hm2.steps_le (by rw [Nat.mul_one]; exact tuplesWithSum_length_le B (B ^ h) (c + 1))
            have hor : AC0Derives cnf d ((fs.map fun f => ⟨[f], []⟩) ++ childAv) W
                ⟨[baryCount B leaves (h + 1) off (c + 1)], []⟩ 1 := by
              rw [baryCount_succ_eq]
              refine AC0Derives.orL_of_avail (d := d) fs [] [] (fun _ h => by cases h)
                (fun _ h => by cases h)
                (fun f hf => List.mem_append_left _ (List.mem_map_of_mem hf))
                (seqDepth_le_of_parts (fun φ hφ => by
                  obtain rfl := List.mem_singleton.mp hφ
                  change (baryCount B leaves (h + 1) off (c + 1)).depth ≤ d
                  have := baryCount_depth_le B leaves hleaves_d (h + 1) off (c + 1)
                  dsimp only [d]; omega)
                  (fun _ h => by cases h))
                (by
                  have hs := Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s (h + 1) off (c + 1)) hS_h1
                  change (baryCount B leaves (h + 1) off (c + 1)).size + 0 + 0 + 1 ≤ W; omega)
            exact AC0DerivesL.chain hprems hor
        simpa only [List.length_range] using hm
      exact AC0DerivesL.chain hchildren hbody

/-- Step-count budget for `baryCount_active_true` at height `h`. -/
def activeTrueSteps (B : Nat) : Nat → Nat
  | 0 => 1
  | h + 1 => B * activeTrueSteps B h + B ^ (h + 1) * ((B ^ h + 1) ^ B + 1)

/-- **Active-True Boundary Lemma (`baryCount_active_true`):**
If every active leaf `i < m` inside `[off, off + B ^ h)` has `⟨[], [leaves i]⟩ ∈ avail`, then
`baryCount B leaves h off c ⇒` is derivable for every `c < activeCnt m off (B ^ h)`. -/
theorem baryCount_active_true {n : Nat} (cnf : CNF n) (B s₀ K m : Nat)
    (hB : 2 ≤ B) (hs₀ : 1 ≤ s₀)
    (leaves : Nat → AC02Formula n)
    (hleaves_nx : ∀ i, (leaves i).hasNoXor = true)
    (hleaves_d : ∀ i, (leaves i).depth ≤ 1)
    (hleaves_s : ∀ i, (leaves i).size ≤ s₀) :
    ∀ (h off : Nat), h ≤ K → ∀ (avail : List (AC0Sequent n)),
      (∀ i, off ≤ i → i < off + B ^ h → i < m → (⟨[], [leaves i]⟩ : AC0Sequent n) ∈ avail) →
      AC0DerivesL cnf (2 * K + 1) avail (baryW B s₀ K)
        (baryActiveTrueSeqs B m leaves h off) (activeTrueSteps B h)
  | 0, off, _, avail, hav => by
      dsimp only [activeTrueSteps, baryActiveTrueSeqs]
      have hWexp := baryW_eq_expanded B s₀ K
      have hS_ge : s₀ + 1 ≤ barySizeBound B s₀ K :=
        barySizeBound_mono B s₀ (by omega) (Nat.zero_le K)
      have hlf_s : (leaves off).size ≤ barySizeBound B s₀ K :=
        Nat.le_trans (hleaves_s off) (by omega)
      have hlf_d : (leaves off).depth ≤ 2 * K + 1 := by have := hleaves_d off; omega
      have hact : activeCnt m off (B ^ 0) ≤ 1 := by dsimp only [activeCnt]; simp; omega
      have hm : AC0DerivesL cnf (2 * K + 1) avail (baryW B s₀ K) _ _ :=
        AC0DerivesL.map (List.range (activeCnt m off (B ^ 0)))
        (fun c => (⟨[baryCount B leaves 0 off c], []⟩ : AC0Sequent n)) 1 fun c hc => by
          have hc0 : c = 0 := by have := List.mem_range.mp hc; omega
          have hoff_lt : off < m := by
            have := List.mem_range.mp hc; dsimp only [activeCnt] at this; simp at this; omega
          subst hc0
          exact AC0Derives.negL_of_avail (leaves off) [] [] (hav off (Nat.le_refl _) (by simp) hoff_lt)
            (seqDepth_le_of_parts (fun φ hφ => by
              obtain rfl := List.mem_singleton.mp hφ; simpa [AC02Formula.depth] using hlf_d)
              (fun _ h => by cases h))
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      rw [List.length_range, Nat.mul_one] at hm
      exact hm.steps_le hact
  | h + 1, off, hh, avail, hav => by
      dsimp only [activeTrueSteps]
      let d := 2 * K + 1
      let S := barySizeBound B s₀ K
      let W := baryW B s₀ K
      have hWexp : W = 2 * (B ^ K * S) + B * S + 8 * S + 2 * B ^ K + 16 := baryW_eq_expanded B s₀ K
      have hS_h1 : barySizeBound B s₀ (h + 1) ≤ S := barySizeBound_mono B s₀ (by omega) hh
      have hchildren : AC0DerivesL cnf d avail W
          ((List.range B).flatMap fun j => baryActiveTrueSeqs B m leaves h (off + j * B ^ h))
          (B * activeTrueSteps B h) := by
        simpa only [List.length_range] using AC0DerivesL.flatMap_map (List.range B)
          (fun j => baryActiveTrueSeqs B m leaves h (off + j * B ^ h)) (activeTrueSteps B h)
          fun j hj => by
            have hjlt : j < B := List.mem_range.mp hj
            exact baryCount_active_true cnf B s₀ K m hB hs₀ leaves hleaves_nx hleaves_d hleaves_s
              h (off + j * B ^ h) (by omega) avail fun i hi1 hi2 him => by
                apply hav i (by omega) _ him
                have hmul : (j + 1) * B ^ h ≤ B * B ^ h := Nat.mul_le_mul_right (B ^ h) hjlt
                rw [Nat.add_mul, Nat.one_mul] at hmul
                rw [Nat.pow_succ']; omega
      let childAv := ((List.range B).flatMap fun j => baryActiveTrueSeqs B m leaves h (off + j * B ^ h)) ++ avail
      have hact_le : activeCnt m off (B ^ (h + 1)) ≤ B ^ (h + 1) := by dsimp only [activeCnt]; omega
      have hbody : AC0DerivesL cnf d childAv W (baryActiveTrueSeqs B m leaves (h + 1) off)
          (B ^ (h + 1) * ((B ^ h + 1) ^ B + 1)) := by
        dsimp only [baryActiveTrueSeqs]
        have hm : AC0DerivesL cnf d childAv W _ _ := AC0DerivesL.map (List.range (activeCnt m off (B ^ (h + 1))))
          (fun c => (⟨[baryCount B leaves (h + 1) off c], []⟩ : AC0Sequent n))
          ((B ^ h + 1) ^ B + 1) fun c hc => by
            have hclt : c < activeCnt m off (B ^ (h + 1)) := List.mem_range.mp hc
            let ts := tuplesWithSum B (B ^ h) c
            let fs := ts.map (baryTupleForm B leaves h off)
            have hprems : AC0DerivesL cnf d childAv W
                (fs.map fun f => (⟨[f], []⟩ : AC0Sequent n)) ((B ^ h + 1) ^ B) := by
              have hm2 : AC0DerivesL cnf d childAv W _ _ :=
                AC0DerivesL.map ts (fun t => (⟨[baryTupleForm B leaves h off t], []⟩ : AC0Sequent n)) 1
                fun t ht => by
                  obtain ⟨htlen, _, htsum⟩ := (mem_tuplesWithSum_iff B (B ^ h) c t).mp ht
                  let bs := (List.range B).map fun j => activeCnt m (off + j * B ^ h) (B ^ h)
                  have hbs_sum : bs.sum = activeCnt m off (B ^ (h + 1)) := by
                    dsimp only [bs]
                    rw [← activeCnt_blocks m (B ^ h) B off, ← Nat.pow_succ']
                  obtain ⟨j, hj', hjlt_b⟩ := exists_lt_idx_of_sum_lt t bs
                    (by rw [htlen]; simp [bs]) (by omega)
                  have hj : j < B := by omega
                  have hget_b : bs.getD j 0 = activeCnt m (off + j * B ^ h) (B ^ h) := by
                    have hjb : j < bs.length := by simp [bs, hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb, Option.getD_some]
                    simp [bs]
                  rw [hget_b] at hjlt_b
                  let ls := (List.range B).map fun i => baryCount B leaves h (off + i * B ^ h) (t.getD i 0)
                  have hget : ls.getD j (.const false) = baryCount B leaves h (off + j * B ^ h) (t.getD j 0) := by
                    have hjl : j < ls.length := by simp [ls, hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
                    simp [ls]
                  have hav_j : (⟨[baryCount B leaves h (off + j * B ^ h) (t.getD j 0)], []⟩ : AC0Sequent n) ∈
                      childAv := by
                    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩)
                    exact List.mem_map.mpr ⟨t.getD j 0, List.mem_range.mpr hjlt_b, rfl⟩
                  exact AC0Derives.andL_of_avail (d := d) j ls [] [] (by simp [ls, hj])
                    (fun g hg => by
                      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
                      exact baryCount_hasNoXor B leaves hleaves_nx h _ _)
                    (by rw [hget]; exact hav_j)
                    (seqDepth_le_of_parts (fun φ hφ => by
                      obtain rfl := List.mem_singleton.mp hφ
                      change (baryTupleForm B leaves h off t).depth ≤ d
                      have := baryTupleForm_depth_le B leaves hleaves_d h off t
                      dsimp only [d]; omega) (fun _ h => by cases h))
                    (by
                      have hs := Nat.le_trans (baryTupleForm_size_le B s₀ leaves hleaves_s h off t) hS_h1
                      change (baryTupleForm B leaves h off t).size + 0 + 0 + 1 ≤ W; omega)
              have heq_f : fs.map (fun f => (⟨[f], []⟩ : AC0Sequent n)) =
                  ts.map (fun t => (⟨[baryTupleForm B leaves h off t], []⟩ : AC0Sequent n)) := by
                dsimp only [fs]; rw [List.map_map]; rfl
              rw [heq_f]
              exact hm2.steps_le (by rw [Nat.mul_one]; exact tuplesWithSum_length_le B (B ^ h) c)
            have hor : AC0Derives cnf d ((fs.map fun f => ⟨[f], []⟩) ++ childAv) W
                ⟨[baryCount B leaves (h + 1) off c], []⟩ 1 := by
              rw [baryCount_succ_eq]
              refine AC0Derives.orL_of_avail (d := d) fs [] [] (fun _ h => by cases h)
                (fun _ h => by cases h)
                (fun f hf => List.mem_append_left _ (List.mem_map_of_mem hf))
                (seqDepth_le_of_parts (fun φ hφ => by
                  obtain rfl := List.mem_singleton.mp hφ
                  change (baryCount B leaves (h + 1) off c).depth ≤ d
                  have := baryCount_depth_le B leaves hleaves_d (h + 1) off c
                  dsimp only [d]; omega)
                  (fun _ h => by cases h))
                (by
                  have hs := Nat.le_trans (baryCount_size_le B s₀ leaves hleaves_s (h + 1) off c) hS_h1
                  change (baryCount B leaves (h + 1) off c).size + 0 + 0 + 1 ≤ W; omega)
            exact AC0DerivesL.chain hprems hor
        rw [List.length_range] at hm
        exact hm.steps_le (Nat.mul_le_mul_right _ hact_le)
      exact AC0DerivesL.chain hchildren hbody

/-! ### Closed-Form Width and Step-Count Bounds -/

/-- Closed-form polynomial-in-`B ^ K` upper bound on the uniform sequent-width budget `baryW`:
for `2 ≤ B`, `1 ≤ K`, and `1 ≤ s₀`, `baryW B s₀ K ≤ (s₀ + 1) * (4 * B ^ K) ^ (K * B + 2)`. -/
theorem baryW_le_pow (B s₀ K : Nat) (hB : 2 ≤ B) (hK : 1 ≤ K) (hs₀ : 1 ≤ s₀) :
    baryW B s₀ K ≤ (s₀ + 1) * (4 * B ^ K) ^ (K * B + 2) := by
  have hBle : B ≤ B ^ K := by
    have := Nat.pow_le_pow_right (show 0 < B by omega) hK
    simpa only [Nat.pow_one] using this
  have hBK : 2 ≤ B ^ K := Nat.le_trans hB hBle
  have hS1 : 1 ≤ barySizeBound B s₀ K := by
    have := barySizeBound_mono B s₀ (by omega) (Nat.zero_le K)
    dsimp only [barySizeBound] at this
    omega
  have hWexp := baryW_eq_expanded B s₀ K
  have h1 : B * barySizeBound B s₀ K ≤ B ^ K * barySizeBound B s₀ K :=
    Nat.mul_le_mul_right _ hBle
  have h2 : B ^ K ≤ B ^ K * barySizeBound B s₀ K := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 2 * barySizeBound B s₀ K ≤ B ^ K * barySizeBound B s₀ K :=
    Nat.mul_le_mul_right _ hBK
  have hlin : baryW B s₀ K ≤ (17 * B ^ K) * barySizeBound B s₀ K := by
    rw [hWexp, Nat.mul_assoc]
    omega
  have h17 : 17 * B ^ K ≤ (4 * B ^ K) ^ 2 := by
    have hmul : 2 * B ^ K ≤ B ^ K * B ^ K := Nat.mul_le_mul_right (B ^ K) hBK
    have hsq : (4 * B ^ K) ^ 2 = 16 * (B ^ K * B ^ K) := by
      rw [Nat.pow_two]
      have h44 : (4 * B ^ K) * (4 * B ^ K) = 4 * (4 * (B ^ K * B ^ K)) := by ac_rfl
      omega
    omega
  have hcomb := Nat.mul_le_mul h17 (barySizeBound_le_pow B s₀ hB K)
  refine Nat.le_trans hlin (Nat.le_trans hcomb ?_)
  rw [Nat.pow_add (4 * B ^ K) (K * B) 2]
  exact Nat.le_of_eq (by ac_rfl)

/-- Arithmetic helper: `2 * (B + 1) * (4 * B ^ h) ^ (2 * B + 4) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4)`. -/
private theorem bary_step_half1 (B h : Nat) (hB : 2 ≤ B) :
    2 * (B + 1) * (4 * B ^ h) ^ (2 * B + 4) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4) := by
  have heq : 4 * B ^ (h + 1) = B * (4 * B ^ h) := by rw [Nat.pow_succ']; ac_rfl
  rw [heq, Nat.mul_pow B (4 * B ^ h)]
  refine Nat.mul_le_mul_right _ ?_
  have h3 : B ^ 3 ≤ B ^ (2 * B + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB2 : 2 * B ≤ B * B := Nat.mul_le_mul_right B hB
  have hB3 : (2 * B) * 2 ≤ B ^ 3 := by
    rw [show B ^ 3 = (B * B) * B by simp [Nat.pow_succ]]
    exact Nat.mul_le_mul hB2 hB
  omega

/-- Arithmetic helper: `6 ≤ (4 * B ^ 0) ^ (2 * B + 4)` for `2 ≤ B`. -/
private theorem bary_step_base (B : Nat) (hB : 2 ≤ B) : 6 ≤ (4 * B ^ 0) ^ (2 * B + 4) := by
  rw [Nat.pow_zero, Nat.mul_one]
  have : 4 ^ 2 ≤ 4 ^ (2 * B + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Arithmetic helper: the dominant quadratic pair-combinator term satisfies
`2 * ((B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2)) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4)`. -/
private theorem bary_step_dom_rhs (B h : Nat) (hB : 2 ≤ B) :
    2 * ((B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2)) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4) := by
  have hBh_pos : 1 ≤ B ^ h := Nat.one_le_pow h B (by omega)
  have hBh1 : B ^ h + 1 ≤ B ^ (h + 1) := by
    rw [Nat.pow_succ']
    have := Nat.mul_le_mul_right (B ^ h) hB
    omega
  have hpow1 : ((B ^ h + 1) ^ B) ^ 2 ≤ (B ^ (h + 1)) ^ (2 * B) := by
    rw [← Nat.pow_mul, Nat.mul_comm B 2]
    exact Nat.pow_le_pow_left hBh1 (2 * B)
  have hBh1_pos : 1 ≤ B ^ (h + 1) := Nat.one_le_pow (h + 1) B (by omega)
  have hsq : (B ^ (h + 1) + 1) ^ 2 ≤ 4 * (B ^ (h + 1)) ^ 2 := by
    have h4eq : 4 * (B ^ (h + 1)) ^ 2 = (2 * B ^ (h + 1)) ^ 2 := by rw [Nat.mul_pow]
    rw [h4eq]
    exact Nat.pow_le_pow_left (by omega) 2
  have hprod := Nat.mul_le_mul hsq (Nat.mul_le_mul_left 7 hpow1)
  have hlhs : 2 * ((B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2)) ≤
      56 * (B ^ (h + 1)) ^ (2 * B + 2) := by
    refine Nat.le_trans (Nat.mul_le_mul_left 2 hprod) ?_
    have hpow2 : (B ^ (h + 1)) ^ 2 * (B ^ (h + 1)) ^ (2 * B) = (B ^ (h + 1)) ^ (2 * B + 2) := by
      rw [← Nat.pow_add, Nat.add_comm 2 (2 * B)]
    have hcoeff : 2 * (4 * (B ^ (h + 1)) ^ 2 * (7 * (B ^ (h + 1)) ^ (2 * B))) =
        56 * ((B ^ (h + 1)) ^ 2 * (B ^ (h + 1)) ^ (2 * B)) := by
      have h247 : 2 * (4 * (B ^ (h + 1)) ^ 2 * (7 * (B ^ (h + 1)) ^ (2 * B))) =
          2 * 4 * 7 * ((B ^ (h + 1)) ^ 2 * (B ^ (h + 1)) ^ (2 * B)) := by ac_rfl
      simpa only [show 2 * 4 * 7 = 56 from rfl] using h247
    rw [hcoeff, hpow2]
  have h4 : 56 ≤ 4 ^ (2 * B + 4) := by
    have := Nat.pow_le_pow_right (show 0 < 4 by omega) (show 3 ≤ 2 * B + 4 by omega)
    omega
  have hbp : (B ^ (h + 1)) ^ (2 * B + 2) ≤ (B ^ (h + 1)) ^ (2 * B + 4) :=
    Nat.pow_le_pow_right hBh1_pos (by omega)
  rw [Nat.mul_pow]
  exact Nat.le_trans hlhs (Nat.mul_le_mul h4 hbp)

/-- Closed-form step bound for `baryCount_totality`:
`totSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)` for `2 ≤ B`. -/
theorem totSteps_le_pow (B : Nat) (hB : 2 ≤ B) :
    ∀ h, totSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)
  | 0 => Nat.le_trans (by dsimp only [totSteps]; omega) (bary_step_base B hB)
  | h + 1 => by
      dsimp only [totSteps]
      have ih := totSteps_le_pow B hB h
      have h1 : 2 * (B * totSteps B h) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4) :=
        Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B ih))
          (Nat.le_trans (by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega : 2 * B ≤ 2 * (B + 1)))
            (bary_step_half1 B h hB))
      have haux : totAuxSteps B h B ≤ (2 * B + 10) * (B ^ h + 1) ^ B :=
        Nat.le_trans (Nat.le_add_right _ 7) (totAuxSteps_le B h hB B)
      have hBh1_ge : B ≤ B ^ (h + 1) := by
        have := Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ h + 1 by omega)
        simpa only [Nat.pow_one] using this
      have h1sq : 2 * B + 10 ≤ 7 * (B ^ (h + 1) + 1) ^ 2 := by
        have hsq : B ^ (h + 1) + 1 ≤ (B ^ (h + 1) + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      have hpow_le : (B ^ h + 1) ^ B ≤ ((B ^ h + 1) ^ B) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow B (B ^ h + 1) (Nat.succ_pos _))
      have haux_dom : totAuxSteps B h B ≤
          (B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2) := by
        refine Nat.le_trans haux (Nat.le_trans (Nat.mul_le_mul h1sq hpow_le) ?_)
        have heq : 7 * (B ^ (h + 1) + 1) ^ 2 * ((B ^ h + 1) ^ B) ^ 2 =
            (B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2) := by ac_rfl
        omega
      have h2 : 2 * totAuxSteps B h B ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4) :=
        Nat.le_trans (Nat.mul_le_mul_left 2 haux_dom) (bary_step_dom_rhs B h hB)
      omega

/-- Closed-form step bound for `baryCount_exclusivity`:
`exclSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)` for `2 ≤ B`. -/
theorem exclSteps_le_pow (B : Nat) (hB : 2 ≤ B) :
    ∀ h, exclSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)
  | 0 => Nat.le_trans (by dsimp only [exclSteps]; omega) (bary_step_base B hB)
  | h + 1 => by
      dsimp only [exclSteps]
      have ih := exclSteps_le_pow B hB h
      have h1 : 2 * (B * exclSteps B h) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4) :=
        Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B ih))
          (Nat.le_trans (by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega : 2 * B ≤ 2 * (B + 1)))
            (bary_step_half1 B h hB))
      have h2 := bary_step_dom_rhs B h hB
      omega

/-- Closed-form step bound for `baryCount_inc_single_leaf`:
`incSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)` for `2 ≤ B`. -/
theorem incSteps_le_pow (B : Nat) (hB : 2 ≤ B) :
    ∀ h, incSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)
  | 0 => Nat.le_trans (by dsimp only [incSteps]; omega) (bary_step_base B hB)
  | h + 1 => by
      dsimp only [incSteps]
      have ihE := exclSteps_le_pow B hB h
      have ihI := incSteps_le_pow B hB h
      have hsum : B * exclSteps B h + incSteps B h ≤ (B + 1) * (4 * B ^ h) ^ (2 * B + 4) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left B ihE) ihI
      have h1 : 2 * (B * exclSteps B h + incSteps B h) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4) := by
        refine Nat.le_trans (Nat.mul_le_mul_left 2 hsum) ?_
        rw [← Nat.mul_assoc]
        exact bary_step_half1 B h hB
      have h2 := bary_step_dom_rhs B h hB
      omega

/-- Closed-form step bound for `baryCount_all_false`:
`allFalseSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)` for `2 ≤ B`. -/
theorem allFalseSteps_le_pow (B : Nat) (hB : 2 ≤ B) :
    ∀ h, allFalseSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)
  | 0 => Nat.le_trans (by dsimp only [allFalseSteps]; omega) (bary_step_base B hB)
  | h + 1 => by
      dsimp only [allFalseSteps]
      have ih := allFalseSteps_le_pow B hB h
      have h1 : 2 * (B * allFalseSteps B h) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4) :=
        Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B ih))
          (Nat.le_trans (by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega : 2 * B ≤ 2 * (B + 1)))
            (bary_step_half1 B h hB))
      have hdom : B ^ (h + 1) * ((B ^ h + 1) ^ B + 1) ≤
          (B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2) := by
        have hsq : B ^ (h + 1) ≤ (B ^ (h + 1) + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hp1 : 1 ≤ (B ^ h + 1) ^ B := Nat.one_le_pow B (B ^ h + 1) (Nat.succ_pos _)
        have hpow_le : (B ^ h + 1) ^ B + 1 ≤ 7 * ((B ^ h + 1) ^ B) ^ 2 := by
          have hsq2 : (B ^ h + 1) ^ B ≤ ((B ^ h + 1) ^ B) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hp1
          omega
        exact Nat.mul_le_mul hsq hpow_le
      have h2 := Nat.le_trans (Nat.mul_le_mul_left 2 hdom) (bary_step_dom_rhs B h hB)
      omega

/-- Closed-form step bound for `baryCount_active_true`:
`activeTrueSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)` for `2 ≤ B`. -/
theorem activeTrueSteps_le_pow (B : Nat) (hB : 2 ≤ B) :
    ∀ h, activeTrueSteps B h ≤ (4 * B ^ h) ^ (2 * B + 4)
  | 0 => Nat.le_trans (by dsimp only [activeTrueSteps]; omega) (bary_step_base B hB)
  | h + 1 => by
      dsimp only [activeTrueSteps]
      have ih := activeTrueSteps_le_pow B hB h
      have h1 : 2 * (B * activeTrueSteps B h) ≤ (4 * B ^ (h + 1)) ^ (2 * B + 4) :=
        Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B ih))
          (Nat.le_trans (by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega : 2 * B ≤ 2 * (B + 1)))
            (bary_step_half1 B h hB))
      have hdom : B ^ (h + 1) * ((B ^ h + 1) ^ B + 1) ≤
          (B ^ (h + 1) + 1) ^ 2 * (7 * ((B ^ h + 1) ^ B) ^ 2) := by
        have hsq : B ^ (h + 1) ≤ (B ^ (h + 1) + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hp1 : 1 ≤ (B ^ h + 1) ^ B := Nat.one_le_pow B (B ^ h + 1) (Nat.succ_pos _)
        have hpow_le : (B ^ h + 1) ^ B + 1 ≤ 7 * ((B ^ h + 1) ^ B) ^ 2 := by
          have hsq2 : (B ^ h + 1) ^ B ≤ ((B ^ h + 1) ^ B) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hp1
          omega
        exact Nat.mul_le_mul hsq hpow_le
      have h2 := Nat.le_trans (Nat.mul_le_mul_left 2 hdom) (bary_step_dom_rhs B h hB)
      omega

end BaryCountDerivations

end PNP.SipserDepthTautologies

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EstebanToranStrahlerTreeSpace

/-!
# Constant Formula Space (`≤ 5`) Completeness of Frege, Extended Frege & `AC⁰_{d+1}`-Frege

This module proves the classical conjunction-packing completeness theorems showing that
**formula count (`formulaSpace`, and even raw `slotFormulaSpace`) collapses to `O(1)` (`≤ 5`)**
in unrestricted propositional Frege, Extended Frege (`EF`), and depth-bumped bounded-depth
`AC⁰`-Frege:

1. **Left-Fold Rolling Conjunction (`packBlackboardConj`, `Section 1`):**
   - Represent any sequence of derived formulas `[φ₀, ..., φ_{t-1}]` in a single formula slot
     via the left-nested conjunction `(((⊤ ∧ φ₀) ∧ φ₁) ∧ ... ∧ φ_{t-1})` (`packRevConj`), so
     appending a new formula is a single `.and` at the root and extracting any past line takes
     a walk of `axAndEL` projections ending in one `axAndER`.
2. **Universal `≤ 5` Formula-Space Frege Simulation & Completeness (`Section 2`):**
   - `frege_constant_formula_space_simulation`: every `T`-line, size-`S` `DAGFregeDeriv hyps goal`
     compiles (`100%` choice-free `[propext, Quot.sound]`) to a `FregeBlackboardDeriv hyps goal`
     with `formulaSpace ≤ slotFormulaSpace ≤ 5`, `stepTime ≤ 6 * T ^ 2 + 12 * T + 7`, and
     `totalSymbolSpace ≤ 30 * S + 25` (`O(T · maxWidth)`).
   - `frege_constant_formula_space_completeness`: compiles arbitrary `FregeBlackboardDeriv`,
     `DAGFregeProof`, and `TreeFregeProof` derivations into `formulaSpace ≤ 5` (and proves the
     universal semantic/Hilbert completeness synthesis for `EF` and `Frege`).
3. **Universal `≤ 5` Formula-Space Extended Frege (`EF`) Simulation (`Section 3`):**
   - `ef_constant_formula_space_simulation`: directly packs any `EFBlackboardDeriv hyps goal`
     (including fresh extension definitions `ext D` and arbitrary `.erase keep` transitions) into
     an `EFBlackboardDeriv hyps goal` of `formulaSpace ≤ slotFormulaSpace ≤ 5`, `poly(T)` steps,
     and `O(rawTotalSymbolSpace)` total symbol space (`pef_constant_formula_space_simulation`).
4. **Depth-Bump `AC⁰_d → AC⁰_{d+1}` Constant Formula-Space Collapse (`Section 4`):**
   - `ac0Frege_depth_bump_constant_formula_space`: compiles any depth-`d` `AC0FregeBlackboardDeriv`
     of arbitrary formula space into a depth-`(d + 1)` `AC0FregeBlackboardDeriv` with
     `formulaSpace ≤ slotFormulaSpace ≤ 5`, using one unbounded-fan-in `.andList` accumulator
     together with incremental `andNil`/`andMerge` and sequential `orMapHeadRotate`/`orCollapse`.

## Prior-Art Attribution

Propositional Resolution clause space was formalized independently in
`cslib-community/cslib-frontier` (`Resolution/Space.lean`, `SpaceWidth.lean`, `TreeLikeSpace.lean`).
This module develops the Frege, Extended Frege, and `AC⁰_d → AC⁰_{d+1}` constant formula-space
packing simulations over `DAGFregeDeriv`, `FregeBlackboardDeriv`, `EFBlackboardDeriv`, and
`AC0FregeBlackboardDeriv`.

## References

- Carsten Lund, Lance Fortnow, Howard Karloff, and Noam Nisan (1992), *Algebraic methods for
  interactive proof systems*, J. ACM 39(4), 859–868.
- Jan Krajíček (1995), *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Cambridge University Press, Ch. 4–5.
- Yuval Filmus, Massimo Lauria, Jakob Nordström, Alexander Razborov, and Neil Thapen (2015),
  *Space complexity in polynomial calculus*, SIAM J. Comput. 44(4), 1119–1153 (§1).
-/

namespace PNP.ConstantFormulaSpaceFregeAndAC0

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.FregeTreeAndDepth
open PNP.ExtendedAndSubstitutionFrege
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardFregeSpaceCore
open PNP.AC02FregeWRPBarrier
open PNP.EstebanToranStrahlerTreeSpace

/-! ## Section 1: Left-Fold Rolling Conjunction & Blackboard List Utilities -/

/-- Reverse-list left-nested conjunction accumulator: `packRevConj [] = .top` and
`packRevConj (x :: xs) = .and (packRevConj xs) x`. -/
def packRevConj : List BForm → BForm
  | [] => .top
  | x :: xs => .and (packRevConj xs) x

/-- Pack any list of formulas `fs = [φ₀, ..., φ_{t-1}]` into the single left-nested conjunction
`(((⊤ ∧ φ₀) ∧ φ₁) ∧ ... ∧ φ_{t-1})`. -/
def packBlackboardConj (fs : List BForm) : BForm :=
  packRevConj fs.reverse

private theorem packBlackboardConj_nil : packBlackboardConj [] = .top := rfl

private theorem packBlackboardConj_append_singleton (fs : List BForm) (φ : BForm) :
    packBlackboardConj (fs ++ [φ]) = .and (packBlackboardConj fs) φ := by
  simp only [packBlackboardConj, List.reverse_append, List.reverse_singleton,
    List.singleton_append, packRevConj]

private theorem packRevConj_bSize (rev : List BForm) :
    (packRevConj rev).bSize = 1 + rev.length + (rev.map BForm.bSize).sum := by
  induction rev with
  | nil => rfl
  | cons x xs ih =>
      simp only [packRevConj, BForm.bSize, List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem list_length_le_sum_bSize (fs : List BForm) :
    fs.length ≤ (fs.map BForm.bSize).sum := by
  induction fs with
  | nil => exact le_refl 0
  | cons x xs ih =>
      have hx := x.bSize_pos
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem packRevConj_bSize_le (rev : List BForm) :
    (packRevConj rev).bSize ≤ 2 * (rev.map BForm.bSize).sum + 1 := by
  rw [packRevConj_bSize]
  have hle := list_length_le_sum_bSize rev
  omega

/-- Symbol size of `packBlackboardConj fs` is linearly bounded by `2 * ∑_{φ ∈ fs} φ.bSize + 1`. -/
theorem packBlackboardConj_bSize_le (fs : List BForm) :
    (packBlackboardConj fs).bSize ≤ 2 * (fs.map BForm.bSize).sum + 1 := by
  dsimp only [packBlackboardConj]
  have h := packRevConj_bSize_le fs.reverse
  have hsum : (fs.reverse.map BForm.bSize).sum = (fs.map BForm.bSize).sum := by
    rw [List.map_reverse, List.sum_reverse]
  omega

private theorem map_getD_range_prefix {α : Type} (p tail : List α) (d : α) :
    (List.range p.length).map (fun i => (p ++ tail).getD i d) = p := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range] at hk1
    simp only [List.getElem_map, List.getElem_range]
    rw [bb_list_getD_append_left p tail hk1 d, bb_list_getD_eq_getElem p hk1 d]

private theorem nodup_range_append_idx (n m : Nat) (hge : n ≤ m) :
    (List.range n ++ [m]).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
  subst heq
  simp only [List.mem_singleton] at hy
  rw [List.mem_range] at hx
  omega

private theorem erase_prefix_append_spec {α : Type} (p tail : List α) (d x : α)
    (hx : (p ++ tail).getD (p.length + tail.length - 1) d = x) :
    (List.range p.length ++ [p.length + tail.length - 1]).map (fun i => (p ++ tail).getD i d) =
      p ++ [x] := by
  rw [List.map_append, List.map_singleton, map_getD_range_prefix, hx]

private theorem bb_trace4_le {α : Type} (sz : α → Nat) (p : List α) (a b c d : α) (B M : Nat)
    (hp : ∀ x ∈ p, sz x ≤ B) (hBM : B ≤ M)
    (ha : sz a ≤ M) (hb : sz b ≤ M) (hc : sz c ≤ M) (hd : sz d ≤ M) :
    (∀ x ∈ p ++ [a], sz x ≤ M) ∧
    (∀ x ∈ (p ++ [a]) ++ [b], sz x ≤ M) ∧
    (∀ x ∈ ((p ++ [a]) ++ [b]) ++ [c], sz x ≤ M) ∧
    (∀ x ∈ p ++ [d], sz x ≤ M) := by
  have h1 : ∀ x ∈ p ++ [a], sz x ≤ M := fun x hx => by
    rcases List.mem_append.mp hx with hp' | h1'; exact Nat.le_trans (hp x hp') hBM
    obtain rfl := List.mem_singleton.mp h1'; exact ha
  have h2 : ∀ x ∈ (p ++ [a]) ++ [b], sz x ≤ M := fun x hx => by
    rcases List.mem_append.mp hx with h' | h1'; exact h1 x h'
    obtain rfl := List.mem_singleton.mp h1'; exact hb
  have h3 : ∀ x ∈ ((p ++ [a]) ++ [b]) ++ [c], sz x ≤ M := fun x hx => by
    rcases List.mem_append.mp hx with h' | h1'; exact h2 x h'
    obtain rfl := List.mem_singleton.mp h1'; exact hc
  have h4 : ∀ x ∈ p ++ [d], sz x ≤ M := fun x hx => by
    rcases List.mem_append.mp hx with hp' | h1'; exact Nat.le_trans (hp x hp') hBM
    obtain rfl := List.mem_singleton.mp h1'; exact hd
  exact ⟨h1, h2, h3, h4⟩

private theorem bb_trace3_le {α : Type} (sz : α → Nat) (p : List α) (b c d : α) (B M : Nat)
    (hp : ∀ x ∈ p, sz x ≤ B) (hBM : B ≤ M)
    (hb : sz b ≤ M) (hc : sz c ≤ M) (hd : sz d ≤ M) :
    (∀ x ∈ p, sz x ≤ M) ∧
    (∀ x ∈ p ++ [b], sz x ≤ M) ∧
    (∀ x ∈ (p ++ [b]) ++ [c], sz x ≤ M) ∧
    (∀ x ∈ p ++ [d], sz x ≤ M) := by
  have h0 : ∀ x ∈ p, sz x ≤ M := fun x hx => Nat.le_trans (hp x hx) hBM
  have h1 : ∀ x ∈ p ++ [b], sz x ≤ M := fun x hx => by
    rcases List.mem_append.mp hx with hp' | h1'; exact h0 x hp'
    obtain rfl := List.mem_singleton.mp h1'; exact hb
  have h2 : ∀ x ∈ (p ++ [b]) ++ [c], sz x ≤ M := fun x hx => by
    rcases List.mem_append.mp hx with h' | h1'; exact h1 x h'
    obtain rfl := List.mem_singleton.mp h1'; exact hc
  have h3 : ∀ x ∈ p ++ [d], sz x ≤ M := fun x hx => by
    rcases List.mem_append.mp hx with hp' | h1'; exact h0 x hp'
    obtain rfl := List.mem_singleton.mp h1'; exact hd
  exact ⟨h0, h1, h2, h3⟩

private theorem list_sum_le_mul_of_mem {α : Type} (sz : α → Nat) (M : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, sz x ≤ M) → (xs.map sz).sum ≤ xs.length * M
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := h x List.mem_cons_self
      have ih := list_sum_le_mul_of_mem sz M xs fun y hy => h y (List.mem_cons_of_mem x hy)
      nlinarith

private def bbListForall {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ bbListForall P xs

private theorem forall_mem_iff_bbListForall {α : Type} (P : α → Prop) :
    ∀ xs : List α, (∀ x ∈ xs, P x) ↔ bbListForall P xs
  | [] => by simp [bbListForall]
  | _ :: xs => by simp [bbListForall, forall_mem_iff_bbListForall P xs]

/-! ## Section 2: Constant `≤ 5` Formula-Space Frege Simulation & Completeness -/

/-- Cursor projection inside `packRevConj`: given `p ++ [packRevConj rev]` at slot `p.length`,
walk `d` left-conjunct steps (`axAndEL`) down the spine and finally extract `rev[d]` via
`axAndER`, erasing intermediate scratch formulas so active slot count stays `≤ p.length + 3`. -/
def fregeCursorProject (base : Nat) : List BForm → Nat → List FregeBBStep
  | [], _ => []
  | y :: ys, 0 =>
      [.ax (.axAndER (packRevConj ys) y),
       .mp (base + 1) base y,
       .erase (List.range base ++ [base + 2])]
  | y :: ys, d + 1 =>
      [.ax (.axAndEL (packRevConj ys) y),
       .mp (base + 1) base (packRevConj ys),
       .erase (List.range base ++ [base + 2])] ++ fregeCursorProject base ys d

private theorem fregeCursorProject_length_le (base : Nat) :
    ∀ (cur : List BForm) (d : Nat), (fregeCursorProject base cur d).length ≤ 3 * (d + 1)
  | [], _ => Nat.zero_le _
  | _ :: _, 0 => by simp [fregeCursorProject]
  | _ :: ys, d + 1 => by
      have ih := fregeCursorProject_length_le base ys d
      simp only [fregeCursorProject, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem frege_erase_three_ok (p : List BForm) (a b c : BForm) :
    (FregeBBStep.erase (List.range p.length ++ [p.length + 2])).isValid [] (((p ++ [a]) ++ [b]) ++ [c]) =
      true ∧
    (FregeBBStep.erase (List.range p.length ++ [p.length + 2])).next (((p ++ [a]) ++ [b]) ++ [c]) =
      p ++ [c] := by
  have hnd : (List.range p.length ++ [p.length + 2]).Nodup :=
    nodup_range_append_idx p.length (p.length + 2) (by omega)
  have hlen : (p ++ [a, b, c]).length = p.length + 3 := by simp
  have hall : (List.range p.length ++ [p.length + 2]).all
      (fun i => decide (i < (p ++ [a, b, c]).length)) = true := by
    rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_append, List.mem_range, List.mem_singleton] at hi
    rw [decide_eq_true_eq, hlen]
    rcases hi with hi | rfl <;> omega
  have hx : (p ++ [a, b, c]).getD ((p.length + 3) - 1) .bot = c := by
    have h' : p ++ [a, b, c] = (p ++ [a, b]) ++ [c] := by simp
    rw [h', show p.length + 3 - 1 = (p ++ [a, b]).length by simp,
      bb_list_getD_append_self_nil (p ++ [a, b]) c BForm.bot]
  have hnext : (List.range p.length ++ [p.length + 2]).map
      (fun i => (p ++ [a, b, c]).getD i .bot) = p ++ [c] := by
    have h0 := erase_prefix_append_spec p [a, b, c] BForm.bot c hx
    simpa [List.length_cons] using h0
  refine ⟨?_, ?_⟩
  · dsimp only [FregeBBStep.isValid]
    rw [List.append_assoc, List.append_assoc, decide_eq_true hnd]
    simpa using hall
  · dsimp only [FregeBBStep.next]
    rw [List.append_assoc, List.append_assoc]
    exact hnext

private theorem frege_mp_pair_valid (hyps p : List BForm) (A B : BForm) :
    (FregeBBStep.mp (p.length + 1) p.length B).isValid hyps (p ++ [A, .imp A B]) = true := by
  let xs := p ++ [A, A.imp B]
  have h1 : xs[p.length + 1]? = some (A.imp B) := by
    have h' : xs = (p ++ [A]) ++ [A.imp B] := by simp [xs]
    rw [h', List.getElem?_append_right (by simp)]; simp
  have h2 : xs[p.length]? = some A := by
    dsimp only [xs]; rw [List.getElem?_append_right (by simp)]; simp
  change (match xs[p.length + 1]?, xs[p.length]? with
    | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = B)
    | _, _ => false) = true
  rw [h1, h2]; simp

private theorem fregeCursorProject_spec (hyps : List BForm) (B : Nat) :
    ∀ (cur : List BForm) (d : Nat) (hd : d < cur.length) (p : List BForm),
      (∀ φ ∈ p, φ.bSize ≤ B) →
      (packRevConj cur).bSize ≤ B →
      fregeBBValid hyps (p ++ [packRevConj cur]) (fregeCursorProject p.length cur d) = true ∧
      fregeBBRun (p ++ [packRevConj cur]) (fregeCursorProject p.length cur d) =
        p ++ [cur[d]'hd] ∧
      ∀ m ∈ fregeBBTrace (p ++ [packRevConj cur]) (fregeCursorProject p.length cur d),
        m.length ≤ p.length + 3 ∧ ∀ ψ ∈ m, ψ.bSize ≤ 2 * B + 1
  | [], d, hd, _, _, _ => nomatch hd
  | y :: ys, 0, _, p, hpB, hcurB => by
      let ax := FregeAxiom.axAndER (packRevConj ys) y
      let s1 := FregeBBStep.ax ax
      let s2 := FregeBBStep.mp (p.length + 1) p.length y
      let s3 := FregeBBStep.erase (List.range p.length ++ [p.length + 2])
      have hcurSz : (packRevConj ys).bSize + y.bSize + 1 ≤ B := by
        simpa [packRevConj, BForm.bSize] using hcurB
      have haxSz : ax.formula.bSize ≤ 2 * B + 1 := by
        dsimp only [ax, FregeAxiom.formula, BForm.bSize]; omega
      have hySz : y.bSize ≤ B := by omega
      have her := frege_erase_three_ok p ((packRevConj ys).and y) ax.formula y
      have hmpV := frege_mp_pair_valid hyps p ((packRevConj ys).and y) y
      have hval : fregeBBValid hyps (p ++ [packRevConj (y :: ys)]) [s1, s2, s3] = true := by
        dsimp only [fregeBBValid, FregeBBStep.next, s1, s2, s3]
        rw [FregeBBStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        refine ⟨?_, her.1⟩
        dsimp only [ax, packRevConj, FregeAxiom.formula, List.append_assoc] at hmpV ⊢
        simpa [List.append_assoc] using hmpV
      have hrun : fregeBBRun (p ++ [packRevConj (y :: ys)]) [s1, s2, s3] = p ++ [y] := by
        dsimp only [fregeBBRun, FregeBBStep.next, s1, s2, s3]
        exact her.2
      refine ⟨hval, hrun, fun m hm => ?_⟩
      simp only [fregeCursorProject, fregeBBTrace, FregeBBStep.next, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      have ht := bb_trace4_le BForm.bSize p (packRevConj (y :: ys)) ax.formula y y B (2 * B + 1)
        hpB (by omega) (Nat.le_trans hcurB (by omega)) haxSz (Nat.le_trans hySz (by omega))
        (Nat.le_trans hySz (by omega))
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨by simp, ht.1⟩
      · exact ⟨by simp, ht.2.1⟩
      · exact ⟨by simp, ht.2.2.1⟩
      · rw [show (List.range p.length ++ [p.length + 2]).map (fun i =>
            ((p ++ [packRevConj (y :: ys)]) ++ [ax.formula] ++ [y]).getD i .bot) = p ++ [y] by
            simpa [FregeBBStep.next, packRevConj, List.append_assoc] using her.2]
        exact ⟨by simp, ht.2.2.2⟩
  | y :: ys, d + 1, hd, p, hpB, hcurB => by
      have hd' : d < ys.length := Nat.lt_of_succ_lt_succ hd
      have hysB : (packRevConj ys).bSize ≤ B := by
        have h : (packRevConj ys).bSize + y.bSize + 1 ≤ B := by
          simpa [packRevConj, BForm.bSize] using hcurB
        omega
      let ax := FregeAxiom.axAndEL (packRevConj ys) y
      let s1 := FregeBBStep.ax ax
      let s2 := FregeBBStep.mp (p.length + 1) p.length (packRevConj ys)
      let s3 := FregeBBStep.erase (List.range p.length ++ [p.length + 2])
      have haxSz : ax.formula.bSize ≤ 2 * B + 1 := by
        have h : (packRevConj ys).bSize + y.bSize + 1 ≤ B := by
          simpa [packRevConj, BForm.bSize] using hcurB
        dsimp only [ax, FregeAxiom.formula, BForm.bSize]; omega
      have her := frege_erase_three_ok p ((packRevConj ys).and y) ax.formula (packRevConj ys)
      have hmpV := frege_mp_pair_valid hyps p ((packRevConj ys).and y) (packRevConj ys)
      have hvalP : fregeBBValid hyps (p ++ [packRevConj (y :: ys)]) [s1, s2, s3] = true := by
        dsimp only [fregeBBValid, FregeBBStep.next, s1, s2, s3]
        rw [FregeBBStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        refine ⟨?_, her.1⟩
        dsimp only [ax, packRevConj, FregeAxiom.formula] at hmpV ⊢
        simpa [List.append_assoc] using hmpV
      have hrunP : fregeBBRun (p ++ [packRevConj (y :: ys)]) [s1, s2, s3] = p ++ [packRevConj ys] := by
        dsimp only [fregeBBRun, FregeBBStep.next, s1, s2, s3]
        exact her.2
      have ih := fregeCursorProject_spec hyps B ys d hd' p hpB hysB
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · dsimp only [fregeCursorProject]; rw [fregeBBValid_append, hvalP, hrunP, ih.1]; rfl
      · dsimp only [fregeCursorProject]; rw [fregeBBRun_append, hrunP, ih.2.1]; rfl
      dsimp only [fregeCursorProject] at hm
      rcases mem_fregeBBTrace_append (p ++ [packRevConj (y :: ys)]) [s1, s2, s3]
          (fregeCursorProject p.length ys d) hm with ha | hb
      · simp only [fregeBBTrace, FregeBBStep.next, s1, s2, s3, List.mem_cons,
          List.not_mem_nil, or_false] at ha
        have ht := bb_trace4_le BForm.bSize p (packRevConj (y :: ys)) ax.formula (packRevConj ys)
          (packRevConj ys) B (2 * B + 1) hpB (by omega) (Nat.le_trans hcurB (by omega)) haxSz
          (Nat.le_trans hysB (by omega)) (Nat.le_trans hysB (by omega))
        rcases ha with rfl | rfl | rfl | rfl
        · exact ⟨by simp, ht.1⟩
        · exact ⟨by simp, ht.2.1⟩
        · exact ⟨by simp, ht.2.2.1⟩
        · rw [show (List.range p.length ++ [p.length + 2]).map (fun i =>
              ((p ++ [packRevConj (y :: ys)]) ++ [ax.formula] ++ [packRevConj ys]).getD i .bot) =
              p ++ [packRevConj ys] by
              simpa [FregeBBStep.next, packRevConj, List.append_assoc] using her.2]
          exact ⟨by simp, ht.2.2.2⟩
      · change m ∈ fregeBBTrace (fregeBBRun (p ++ [packRevConj (y :: ys)]) [s1, s2, s3])
            (fregeCursorProject p.length ys d) at hb
        rw [hrunP] at hb
        exact ih.2.2 m hb

/-- Project element `rev[d]` from `slot 0` (`packRevConj rev`) onto the end of `p` (`1 ≤ p.length`,
typically `p = [packRevConj rev]` or `p = [packRevConj rev, φ_i]`) in `≤ 3 * (d + 1)` steps and
total blackboard length `≤ p.length + 3` (`≤ 5` when `p.length ≤ 2`). -/
def fregeProjectAtZero (base : Nat) : List BForm → Nat → List FregeBBStep
  | [], _ => []
  | y :: ys, 0 =>
      [.ax (.axAndER (packRevConj ys) y),
       .mp base 0 y,
       .erase (List.range base ++ [base + 1])]
  | y :: ys, d + 1 =>
      [.ax (.axAndEL (packRevConj ys) y),
       .mp base 0 (packRevConj ys),
       .erase (List.range base ++ [base + 1])] ++ fregeCursorProject base ys d

private theorem fregeProjectAtZero_length_le (base : Nat) :
    ∀ (rev : List BForm) (d : Nat), (fregeProjectAtZero base rev d).length ≤ 3 * (d + 1)
  | [], _ => Nat.zero_le _
  | _ :: _, 0 => by simp [fregeProjectAtZero]
  | _ :: ys, d + 1 => by
      have h := fregeCursorProject_length_le base ys d
      simp only [fregeProjectAtZero, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem frege_erase_two_ok (p : List BForm) (a b : BForm) :
    (FregeBBStep.erase (List.range p.length ++ [p.length + 1])).isValid [] ((p ++ [a]) ++ [b]) = true ∧
    (FregeBBStep.erase (List.range p.length ++ [p.length + 1])).next ((p ++ [a]) ++ [b]) = p ++ [b] := by
  have hnd : (List.range p.length ++ [p.length + 1]).Nodup :=
    nodup_range_append_idx p.length (p.length + 1) (by omega)
  have hlen : (p ++ [a, b]).length = p.length + 2 := by simp
  have hall : (List.range p.length ++ [p.length + 1]).all
      (fun i => decide (i < (p ++ [a, b]).length)) = true := by
    rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_append, List.mem_range, List.mem_singleton] at hi
    rw [decide_eq_true_eq, hlen]
    rcases hi with hi | rfl <;> omega
  have hx : (p ++ [a, b]).getD ((p.length + 2) - 1) .bot = b := by
    have h' : p ++ [a, b] = (p ++ [a]) ++ [b] := by simp
    rw [h', show p.length + 2 - 1 = (p ++ [a]).length by simp,
      bb_list_getD_append_self_nil (p ++ [a]) b BForm.bot]
  have hnext : (List.range p.length ++ [p.length + 1]).map
      (fun i => (p ++ [a, b]).getD i .bot) = p ++ [b] := by
    have h0 := erase_prefix_append_spec p [a, b] BForm.bot b hx
    simpa [List.length_cons] using h0
  refine ⟨?_, ?_⟩
  · dsimp only [FregeBBStep.isValid]
    rw [List.append_assoc, decide_eq_true hnd]
    simpa using hall
  · dsimp only [FregeBBStep.next]
    rw [List.append_assoc]
    exact hnext

private theorem fregeProjectAtZero_spec (hyps : List BForm) (B : Nat) :
    ∀ (rev : List BForm) (d : Nat) (hd : d < rev.length) (p : List BForm),
      p[0]? = some (packRevConj rev) →
      (∀ φ ∈ p, φ.bSize ≤ B) →
      (packRevConj rev).bSize ≤ B →
      fregeBBValid hyps p (fregeProjectAtZero p.length rev d) = true ∧
      fregeBBRun p (fregeProjectAtZero p.length rev d) = p ++ [rev[d]'hd] ∧
      ∀ m ∈ fregeBBTrace p (fregeProjectAtZero p.length rev d),
        m.length ≤ p.length + 3 ∧ ∀ ψ ∈ m, ψ.bSize ≤ 2 * B + 1
  | [], d, hd, _, _, _, _ => nomatch hd
  | y :: ys, 0, _, p, hp0, hpB, hrevB => by
      let ax := FregeAxiom.axAndER (packRevConj ys) y
      let s1 := FregeBBStep.ax ax
      let s2 := FregeBBStep.mp p.length 0 y
      let s3 := FregeBBStep.erase (List.range p.length ++ [p.length + 1])
      have hrevSz : (packRevConj ys).bSize + y.bSize + 1 ≤ B := by
        simpa [packRevConj, BForm.bSize] using hrevB
      have haxSz : ax.formula.bSize ≤ 2 * B + 1 := by
        dsimp only [ax, FregeAxiom.formula, BForm.bSize]; omega
      have hySz : y.bSize ≤ B := by omega
      have her := frege_erase_two_ok p ax.formula y
      have hmpV : s2.isValid hyps (p ++ [ax.formula]) = true := by
        let q := p ++ [ax.formula]
        have h1 : q[p.length]? = some ax.formula := by
          dsimp only [q]; rw [List.getElem?_append_right (by simp)]; simp
        have h2 : q[0]? = some (packRevConj (y :: ys)) := by
          have hppos : 0 < p.length := List.length_pos_of_ne_nil (by intro h; simp [h] at hp0)
          dsimp only [q]; rw [List.getElem?_append_left hppos]; exact hp0
        change (match q[p.length]?, q[0]? with
          | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = y)
          | _, _ => false) = true
        rw [h1, h2]; simp [ax, FregeAxiom.formula, packRevConj]
      have hval : fregeBBValid hyps p [s1, s2, s3] = true := by
        dsimp only [fregeBBValid, FregeBBStep.next, s1, s2, s3]
        rw [FregeBBStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        exact ⟨hmpV, her.1⟩
      have hrun : fregeBBRun p [s1, s2, s3] = p ++ [y] := by
        dsimp only [fregeBBRun, FregeBBStep.next, s1, s2, s3]
        exact her.2
      refine ⟨hval, hrun, fun m hm => ?_⟩
      simp only [fregeProjectAtZero, fregeBBTrace, FregeBBStep.next, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      have ht := bb_trace3_le BForm.bSize p ax.formula y y B (2 * B + 1)
        hpB (by omega) haxSz (Nat.le_trans hySz (by omega)) (Nat.le_trans hySz (by omega))
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨by omega, ht.1⟩
      · exact ⟨by simp, ht.2.1⟩
      · exact ⟨by simp, ht.2.2.1⟩
      · rw [show (List.range p.length ++ [p.length + 1]).map (fun i =>
            (p ++ [ax.formula] ++ [y]).getD i .bot) = p ++ [y] by
            simpa [FregeBBStep.next, List.append_assoc] using her.2]
        exact ⟨by simp, ht.2.2.2⟩
  | y :: ys, d + 1, hd, p, hp0, hpB, hrevB => by
      have hd' : d < ys.length := Nat.lt_of_succ_lt_succ hd
      have hysB : (packRevConj ys).bSize ≤ B := by
        have h : (packRevConj ys).bSize + y.bSize + 1 ≤ B := by
          simpa [packRevConj, BForm.bSize] using hrevB
        omega
      let ax := FregeAxiom.axAndEL (packRevConj ys) y
      let s1 := FregeBBStep.ax ax
      let s2 := FregeBBStep.mp p.length 0 (packRevConj ys)
      let s3 := FregeBBStep.erase (List.range p.length ++ [p.length + 1])
      have haxSz : ax.formula.bSize ≤ 2 * B + 1 := by
        have h : (packRevConj ys).bSize + y.bSize + 1 ≤ B := by
          simpa [packRevConj, BForm.bSize] using hrevB
        dsimp only [ax, FregeAxiom.formula, BForm.bSize]; omega
      have her := frege_erase_two_ok p ax.formula (packRevConj ys)
      have hmpV : s2.isValid hyps (p ++ [ax.formula]) = true := by
        let q := p ++ [ax.formula]
        have h1 : q[p.length]? = some ax.formula := by
          dsimp only [q]; rw [List.getElem?_append_right (by simp)]; simp
        have h2 : q[0]? = some (packRevConj (y :: ys)) := by
          have hppos : 0 < p.length := List.length_pos_of_ne_nil (by intro h; simp [h] at hp0)
          dsimp only [q]; rw [List.getElem?_append_left hppos]; exact hp0
        change (match q[p.length]?, q[0]? with
          | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = packRevConj ys)
          | _, _ => false) = true
        rw [h1, h2]; simp [ax, FregeAxiom.formula, packRevConj]
      have hvalP : fregeBBValid hyps p [s1, s2, s3] = true := by
        dsimp only [fregeBBValid, FregeBBStep.next, s1, s2, s3]
        rw [FregeBBStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        exact ⟨hmpV, her.1⟩
      have hrunP : fregeBBRun p [s1, s2, s3] = p ++ [packRevConj ys] := by
        dsimp only [fregeBBRun, FregeBBStep.next, s1, s2, s3]
        exact her.2
      have hcur := fregeCursorProject_spec hyps B ys d hd' p hpB hysB
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · dsimp only [fregeProjectAtZero]; rw [fregeBBValid_append, hvalP, hrunP, hcur.1]; rfl
      · dsimp only [fregeProjectAtZero]; rw [fregeBBRun_append, hrunP, hcur.2.1]; rfl
      dsimp only [fregeProjectAtZero] at hm
      rcases mem_fregeBBTrace_append p [s1, s2, s3] (fregeCursorProject p.length ys d) hm with
        ha | hb
      · simp only [fregeBBTrace, FregeBBStep.next, s1, s2, s3, List.mem_cons,
          List.not_mem_nil, or_false] at ha
        have ht := bb_trace3_le BForm.bSize p ax.formula (packRevConj ys) (packRevConj ys)
          B (2 * B + 1) hpB (by omega) haxSz (Nat.le_trans hysB (by omega))
          (Nat.le_trans hysB (by omega))
        rcases ha with rfl | rfl | rfl | rfl
        · exact ⟨by omega, ht.1⟩
        · exact ⟨by simp, ht.2.1⟩
        · exact ⟨by simp, ht.2.2.1⟩
        · rw [show (List.range p.length ++ [p.length + 1]).map (fun i =>
              (p ++ [ax.formula] ++ [packRevConj ys]).getD i .bot) = p ++ [packRevConj ys] by
              simpa [FregeBBStep.next, List.append_assoc] using her.2]
          exact ⟨by simp, ht.2.2.2⟩
      · change m ∈ fregeBBTrace (fregeBBRun p [s1, s2, s3])
            (fregeCursorProject p.length ys d) at hb
        rw [hrunP] at hb
        exact hcur.2.2 m hb

/-- Combine `[acc, x]` (`slot 0` and `slot 1`) into `[acc.and x]` in `4` steps, peaking at
`5` total slots (`[acc, x, acc → x → (acc ∧ x), x → (acc ∧ x), acc ∧ x]`). -/
def fregePackStep (acc x : BForm) : List FregeBBStep :=
  [.ax (.axAndI acc x),
   .mp 2 0 (x.imp (acc.and x)),
   .mp 3 1 (acc.and x),
   .erase [4]]

private theorem fregePackStep_spec (hyps : List BForm) (acc x : BForm) :
    fregeBBValid hyps [acc, x] (fregePackStep acc x) = true ∧
    fregeBBRun [acc, x] (fregePackStep acc x) = [acc.and x] ∧
    ∀ m ∈ fregeBBTrace [acc, x] (fregePackStep acc x),
      m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.bSize ≤ 2 * acc.bSize + 2 * x.bSize + 3 := by
  have haS : acc.bSize ≤ 2 * acc.bSize + 2 * x.bSize + 3 := by omega
  have hxS : x.bSize ≤ 2 * acc.bSize + 2 * x.bSize + 3 := by omega
  have haxS : (FregeAxiom.axAndI acc x).formula.bSize = 2 * acc.bSize + 2 * x.bSize + 3 := by
    simp [FregeAxiom.formula, BForm.bSize]; omega
  have hm1S : (x.imp (acc.and x)).bSize ≤ 2 * acc.bSize + 2 * x.bSize + 3 := by
    simp [BForm.bSize]; omega
  have handS : (acc.and x).bSize ≤ 2 * acc.bSize + 2 * x.bSize + 3 := by
    simp [BForm.bSize]; omega
  refine ⟨by simp [fregePackStep, fregeBBValid, FregeBBStep.isValid, FregeBBStep.next,
      FregeAxiom.formula],
    by simp [fregePackStep, fregeBBRun, FregeBBStep.next], fun m hm => ?_⟩
  simp only [fregePackStep, fregeBBTrace, FregeBBStep.next, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
     simp only [bbListForall]; repeat' apply And.intro
     all_goals first | exact True.intro | exact haS | exact hxS | exact haxS.le | exact hm1S | exact handS)

/-- Compile a single `DAGFregeDerivStep` into `FregeBBStep`s operating on `[packRevConj rev]`,
producing `[packRevConj (s.formula :: rev)]` using `≤ 5` blackboard slots. -/
def compileDAGStepPacked (rev : List BForm) : DAGFregeDerivStep → List FregeBBStep
  | .hyp ψ => [.hyp ψ] ++ fregePackStep (packRevConj rev) ψ
  | .ax a => [.ax a] ++ fregePackStep (packRevConj rev) a.formula
  | .mp i j concl =>
      fregeProjectAtZero 1 rev (rev.length - 1 - i) ++
      fregeProjectAtZero 2 rev (rev.length - 1 - j) ++
      [.mp 1 2 concl, .erase [0, 3]] ++
      fregePackStep (packRevConj rev) concl

private theorem compileDAGStepPacked_length_le (rev : List BForm) (s : DAGFregeDerivStep) :
    (compileDAGStepPacked rev s).length ≤ 6 * rev.length + 12 := by
  cases s with
  | hyp _ | ax _ => simp [compileDAGStepPacked, fregePackStep]
  | mp i j _ =>
      have h1 := fregeProjectAtZero_length_le 1 rev (rev.length - 1 - i)
      have h2 := fregeProjectAtZero_length_le 2 rev (rev.length - 1 - j)
      simp only [compileDAGStepPacked, fregePackStep, List.length_append, List.length_cons,
        List.length_nil]
      omega

private theorem compileDAGStepPacked_spec (hyps : List BForm) (B : Nat)
    (prev : List BForm) (s : DAGFregeDerivStep) (hs : s.isValid hyps prev = true)
    (hpB : (packRevConj prev.reverse).bSize ≤ B) (hsB : s.formula.bSize ≤ B) :
    fregeBBValid hyps [packRevConj prev.reverse] (compileDAGStepPacked prev.reverse s) = true ∧
    fregeBBRun [packRevConj prev.reverse] (compileDAGStepPacked prev.reverse s) =
      [packRevConj (s.formula :: prev.reverse)] ∧
    ∀ m ∈ fregeBBTrace [packRevConj prev.reverse] (compileDAGStepPacked prev.reverse s),
      m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.bSize ≤ 4 * B + 3 := by
  have hrevLen : prev.reverse.length = prev.length := List.length_reverse
  let singletonPrev : List BForm := [packRevConj prev.reverse]
  have hp1 : singletonPrev[0]? = some (packRevConj prev.reverse) := rfl
  have hpMem : ∀ φ ∈ [packRevConj prev.reverse], φ.bSize ≤ B := fun φ hφ => by
    obtain rfl := List.mem_singleton.mp hφ; exact hpB
  cases s with
  | hyp ψ =>
      dsimp only [DAGFregeDerivStep.formula] at hsB
      simp only [DAGFregeDerivStep.isValid, decide_eq_true_eq] at hs
      have hpk := fregePackStep_spec hyps (packRevConj prev.reverse) ψ
      have hv1 : fregeBBValid hyps [packRevConj prev.reverse] [.hyp ψ] = true := by
        simp [fregeBBValid, FregeBBStep.isValid, hs]
      have hr1 : fregeBBRun [packRevConj prev.reverse] [.hyp ψ] = [packRevConj prev.reverse, ψ] := rfl
      refine ⟨by rw [compileDAGStepPacked, fregeBBValid_append, hv1, hr1, hpk.1]; rfl,
        by rw [compileDAGStepPacked, fregeBBRun_append, hr1, hpk.2.1]; rfl, fun m hm => ?_⟩
      rcases mem_fregeBBTrace_append _ [.hyp ψ] (fregePackStep (packRevConj prev.reverse) ψ) hm with ha | hb
      · simp only [fregeBBTrace, FregeBBStep.next, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
          (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
           simp only [bbListForall]; repeat' apply And.intro
           all_goals first | exact True.intro | omega)
      · rw [hr1] at hb; have h := hpk.2.2 m hb
        exact ⟨h.1, fun φ hφ => Nat.le_trans (h.2 φ hφ) (by omega)⟩
  | ax a =>
      dsimp only [DAGFregeDerivStep.formula] at hsB
      have hpk := fregePackStep_spec hyps (packRevConj prev.reverse) a.formula
      have hv1 : fregeBBValid hyps [packRevConj prev.reverse] [.ax a] = true := rfl
      have hr1 : fregeBBRun [packRevConj prev.reverse] [.ax a] = [packRevConj prev.reverse, a.formula] := rfl
      refine ⟨by rw [compileDAGStepPacked, fregeBBValid_append, hv1, hr1, hpk.1]; rfl,
        by rw [compileDAGStepPacked, fregeBBRun_append, hr1, hpk.2.1]; rfl, fun m hm => ?_⟩
      rcases mem_fregeBBTrace_append _ [.ax a] (fregePackStep (packRevConj prev.reverse) a.formula) hm with ha | hb
      · simp only [fregeBBTrace, FregeBBStep.next, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
          (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
           simp only [bbListForall]; repeat' apply And.intro
           all_goals first | exact True.intro | omega)
      · rw [hr1] at hb; have h := hpk.2.2 m hb
        exact ⟨h.1, fun φ hφ => Nat.le_trans (h.2 φ hφ) (by omega)⟩
  | mp i j concl =>
      dsimp only [DAGFregeDerivStep.formula] at hsB
      dsimp only [DAGFregeDerivStep.isValid] at hs
      rcases hiOpt : prev[i]? with _ | fi <;> rcases hjOpt : prev[j]? with _ | fj <;>
        (simp only [hiOpt, hjOpt] at hs; try cases hs)
      cases fi with
      | var _ | bot | top | neg _ | and _ _ | or _ _ => cases hs
      | imp ant c =>
          simp only [decide_eq_true_eq] at hs
          rcases hs with ⟨hant, hconcl⟩
          cases hant.symm
          cases hconcl.symm
          have hiLt : i < prev.length := (List.getElem?_eq_some_iff.mp hiOpt).1
          have hjLt : j < prev.length := (List.getElem?_eq_some_iff.mp hjOpt).1
          have hiEq : prev[i]'hiLt = .imp fj concl := (List.getElem?_eq_some_iff.mp hiOpt).2
          have hjEq : prev[j]'hjLt = fj := (List.getElem?_eq_some_iff.mp hjOpt).2
          have hdiLt : prev.reverse.length - 1 - i < prev.reverse.length := by rw [hrevLen]; omega
          have hdjLt : prev.reverse.length - 1 - j < prev.reverse.length := by rw [hrevLen]; omega
          have hdiEq : prev.reverse[prev.reverse.length - 1 - i]'hdiLt = .imp fj concl := by
            rw [List.getElem_reverse]
            have hsub : prev.length - 1 - (prev.reverse.length - 1 - i) = i := by omega
            simp only [hsub]; exact hiEq
          have hdjEq : prev.reverse[prev.reverse.length - 1 - j]'hdjLt = fj := by
            rw [List.getElem_reverse]
            have hsub : prev.length - 1 - (prev.reverse.length - 1 - j) = j := by omega
            simp only [hsub]; exact hjEq
          have hpr1 := fregeProjectAtZero_spec hyps B prev.reverse
            (prev.reverse.length - 1 - i) hdiLt [packRevConj prev.reverse] hp1 hpMem hpB
          have hlen1 : ([packRevConj prev.reverse] : List BForm).length = 1 := rfl
          rw [hlen1] at hpr1
          have hszFi : (BForm.imp fj concl).bSize ≤ B := by
            have hmem : (BForm.imp fj concl) ∈ prev.reverse := by
              rw [← hdiEq]; exact List.getElem_mem hdiLt
            have hle : (packRevConj prev.reverse).bSize ≥ (BForm.imp fj concl).bSize := by
              rw [packRevConj_bSize]
              have h1 : (BForm.imp fj concl).bSize ≤ (prev.reverse.map BForm.bSize).sum :=
                nat_le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
              omega
            omega
          have hp20 : [packRevConj prev.reverse, .imp fj concl][0]? =
              some (packRevConj prev.reverse) := rfl
          have hp2Mem : ∀ φ ∈ [packRevConj prev.reverse, BForm.imp fj concl], φ.bSize ≤ B := by
            intro φ hφ
            rcases List.mem_cons.mp hφ with rfl | h1
            · exact hpB
            · obtain rfl := List.mem_singleton.mp h1; exact hszFi
          have hpr2 := fregeProjectAtZero_spec hyps B prev.reverse
            (prev.reverse.length - 1 - j) hdjLt [packRevConj prev.reverse, .imp fj concl]
            hp20 hp2Mem hpB
          have hlen2 : ([packRevConj prev.reverse, BForm.imp fj concl] : List BForm).length = 2 := rfl
          rw [hlen2] at hpr2
          have hszFj : fj.bSize ≤ B := by
            have h : (BForm.imp fj concl).bSize ≤ B := hszFi
            dsimp only [BForm.bSize] at h
            omega
          rw [hdiEq] at hpr1
          rw [hdjEq] at hpr2
          let sP1 := fregeProjectAtZero 1 prev.reverse (prev.reverse.length - 1 - i)
          let sP2 := fregeProjectAtZero 2 prev.reverse (prev.reverse.length - 1 - j)
          let sMid := [FregeBBStep.mp 1 2 concl, FregeBBStep.erase [0, 3]]
          let sPk := fregePackStep (packRevConj prev.reverse) concl
          have hvalMid : fregeBBValid hyps [packRevConj prev.reverse, .imp fj concl, fj] sMid =
              true := by
            simp [sMid, fregeBBValid, FregeBBStep.isValid, FregeBBStep.next]
          have hrunMid : fregeBBRun [packRevConj prev.reverse, .imp fj concl, fj] sMid =
              [packRevConj prev.reverse, concl] := rfl
          have hpk := fregePackStep_spec hyps (packRevConj prev.reverse) concl
          have hval12 : fregeBBValid hyps [packRevConj prev.reverse] (sP1 ++ sP2) = true := by
            dsimp only [sP1, sP2]
            rw [fregeBBValid_append, hpr1.1, hpr1.2.1]; exact hpr2.1
          have hrun12 : fregeBBRun [packRevConj prev.reverse] (sP1 ++ sP2) =
              [packRevConj prev.reverse, .imp fj concl, fj] := by
            dsimp only [sP1, sP2]
            rw [fregeBBRun_append, hpr1.2.1]
            simpa using hpr2.2.1
          have hvalAll : fregeBBValid hyps [packRevConj prev.reverse]
              (sP1 ++ sP2 ++ sMid ++ sPk) = true := by
            rw [fregeBBValid_append _ _ (sP1 ++ sP2 ++ sMid) sPk,
              fregeBBValid_append _ _ (sP1 ++ sP2) sMid,
              fregeBBRun_append _ (sP1 ++ sP2) sMid,
              hval12, hrun12, hvalMid, hrunMid, hpk.1]; rfl
          have hrunAll : fregeBBRun [packRevConj prev.reverse] (sP1 ++ sP2 ++ sMid ++ sPk) =
              [packRevConj (concl :: prev.reverse)] := by
            rw [fregeBBRun_append _ (sP1 ++ sP2 ++ sMid) sPk,
              fregeBBRun_append _ (sP1 ++ sP2) sMid,
              hrun12, hrunMid, hpk.2.1]; rfl
          refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
          rcases mem_fregeBBTrace_append _ (sP1 ++ sP2 ++ sMid) sPk hm with h123 | h4
          · rcases mem_fregeBBTrace_append _ (sP1 ++ sP2) sMid h123 with h12 | h3
            · rcases mem_fregeBBTrace_append _ sP1 sP2 h12 with h1 | h2
              · have h := hpr1.2.2 m h1
                exact ⟨by omega, fun φ hφ => Nat.le_trans (h.2 φ hφ) (by omega)⟩
              · rw [hpr1.2.1] at h2
                have h := hpr2.2.2 m h2
                exact ⟨by simpa using h.1, fun φ hφ => Nat.le_trans (h.2 φ hφ) (by omega)⟩
            · rw [hrun12] at h3
              simp only [sMid, fregeBBTrace, FregeBBStep.next, List.cons_append, List.nil_append,
                List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
                List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl | rfl | rfl <;>
                (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
                 simp only [bbListForall]; repeat' apply And.intro
                 all_goals first | exact True.intro | omega)
          · rw [fregeBBRun_append, hrun12, hrunMid] at h4
            have h := hpk.2.2 m h4
            exact ⟨h.1, fun φ hφ => Nat.le_trans (h.2 φ hφ) (by omega)⟩

/-- Folded list of `FregeBBStep`s simulating a sequence of `DAGFregeDerivStep`s starting from
prefix `prev` in `≤ 5` blackboard slots. -/
def compileDAGStepsAux (prev : List BForm) : List DAGFregeDerivStep → List FregeBBStep
  | [] => []
  | s :: ss => compileDAGStepPacked prev.reverse s ++ compileDAGStepsAux (prev ++ [s.formula]) ss

private theorem compileDAGStepsAux_length_le (prev : List BForm) :
    ∀ ss : List DAGFregeDerivStep,
      (compileDAGStepsAux prev ss).length ≤
        6 * ss.length * (prev.length + ss.length) + 12 * ss.length
  | [] => Nat.zero_le _
  | s :: ss => by
      have h1 := compileDAGStepPacked_length_le prev.reverse s
      have h2 := compileDAGStepsAux_length_le (prev ++ [s.formula]) ss
      rw [List.length_reverse] at h1
      simp only [compileDAGStepsAux, List.length_append, List.length_cons,
        List.length_nil] at h2 ⊢
      have hm : ss.length * (prev.length + ss.length) ≤
          ss.length * (prev.length + 1 + ss.length) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith

private def dagDerivValid (hyps : List BForm) :
    List BForm → List DAGFregeDerivStep → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid hyps prev && dagDerivValid hyps (prev ++ [s.formula]) ss

private theorem dagDerivValid_of_stepsValid (hyps : List BForm) (steps : List DAGFregeDerivStep)
    (hv : dagFregeDerivStepsValid hyps steps) :
    ∀ (m k : Nat), k + m = steps.length →
      dagDerivValid hyps ((steps.take k).map DAGFregeDerivStep.formula) (steps.drop k) = true
  | 0, k, hkm => by
      have hk : k = steps.length := by omega
      subst hk
      simp [List.drop_length, dagDerivValid]
  | m + 1, k, hkm => by
      have hk : k < steps.length := by omega
      rw [List.drop_eq_getElem_cons hk]
      dsimp only [dagDerivValid]
      rw [hv k hk, Bool.true_and]
      have ih := dagDerivValid_of_stepsValid hyps steps hv m (k + 1) (by omega)
      have htake : ((steps.take k).map DAGFregeDerivStep.formula) ++ [steps[k].formula] =
          (steps.take (k + 1)).map DAGFregeDerivStep.formula := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
          List.map_singleton]
      rwa [htake]

private theorem compileDAGStepsAux_spec (hyps : List BForm) :
    ∀ (ss : List DAGFregeDerivStep) (prev : List BForm) (M : Nat),
      dagDerivValid hyps prev ss = true →
      (packRevConj (prev ++ ss.map DAGFregeDerivStep.formula).reverse).bSize ≤ M →
      fregeBBValid hyps [packRevConj prev.reverse] (compileDAGStepsAux prev ss) = true ∧
      fregeBBRun [packRevConj prev.reverse] (compileDAGStepsAux prev ss) =
        [packRevConj (prev ++ ss.map DAGFregeDerivStep.formula).reverse] ∧
      ∀ m ∈ fregeBBTrace [packRevConj prev.reverse] (compileDAGStepsAux prev ss),
        m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.bSize ≤ 4 * M + 3
  | [], prev, M, _, hM => by
      refine ⟨rfl, by simp [compileDAGStepsAux, fregeBBRun], fun m hm => ?_⟩
      simp only [compileDAGStepsAux, fregeBBTrace, List.mem_singleton] at hm
      subst hm
      exact ⟨by simp, fun ψ hψ => by
        obtain rfl := List.mem_singleton.mp hψ
        simp only [List.map_nil, List.append_nil] at hM
        exact Nat.le_trans hM (by omega)⟩
  | s :: ss, prev, M, hv, hM => by
      simp only [dagDerivValid, Bool.and_eq_true] at hv
      have hprevM : (packRevConj prev.reverse).bSize ≤ M := by
        have hlen1 : (packRevConj prev.reverse).bSize =
            1 + prev.length + (prev.map BForm.bSize).sum := by
          rw [packRevConj_bSize, List.length_reverse, List.map_reverse, List.sum_reverse]
        have hlen2 : (packRevConj (prev ++ (s :: ss).map DAGFregeDerivStep.formula).reverse).bSize =
            1 + (prev.length + (1 + ss.length)) +
              ((prev.map BForm.bSize).sum +
                (s.formula.bSize + ((ss.map DAGFregeDerivStep.formula).map BForm.bSize).sum)) := by
          simp only [packRevConj_bSize, List.length_reverse, List.map_reverse, List.sum_reverse,
            List.length_append, List.map_append, List.sum_append, List.map_cons,
            List.length_cons, List.sum_cons, List.length_map]
          omega
        omega
      have hsM : s.formula.bSize ≤ M := by
        have hlen2 : (packRevConj (prev ++ (s :: ss).map DAGFregeDerivStep.formula).reverse).bSize =
            1 + (prev.length + (1 + ss.length)) +
              ((prev.map BForm.bSize).sum +
                (s.formula.bSize + ((ss.map DAGFregeDerivStep.formula).map BForm.bSize).sum)) := by
          simp only [packRevConj_bSize, List.length_reverse, List.map_reverse, List.sum_reverse,
            List.length_append, List.map_append, List.sum_append, List.map_cons,
            List.length_cons, List.sum_cons, List.length_map]
          omega
        omega
      have hstep := compileDAGStepPacked_spec hyps M prev s hv.1 hprevM hsM
      have hM' : (packRevConj ((prev ++ [s.formula]) ++ ss.map DAGFregeDerivStep.formula).reverse).bSize ≤
          M := by
        simpa [List.append_assoc, List.map_cons] using hM
      have ih := compileDAGStepsAux_spec hyps ss (prev ++ [s.formula]) M hv.2 hM'
      have hrevEq : (prev ++ [s.formula]).reverse = s.formula :: prev.reverse := by
        simp [List.reverse_append]
      rw [hrevEq] at ih
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · rw [compileDAGStepsAux, fregeBBValid_append, hstep.1, hstep.2.1, ih.1]; rfl
      · rw [compileDAGStepsAux, fregeBBRun_append, hstep.2.1, ih.2.1]
        simp [List.append_assoc]
      · rcases mem_fregeBBTrace_append _ (compileDAGStepPacked prev.reverse s)
            (compileDAGStepsAux (prev ++ [s.formula]) ss) hm with ha | hb
        · exact hstep.2.2 m ha
        · rw [hstep.2.1] at hb
          have hb' := ih.2.2 m hb
          simpa [List.append_assoc] using hb'

/-- **Constant `≤ 5` Formula-Space Frege Simulation (`frege_constant_formula_space_simulation`,
`100%` choice-free `[propext, Quot.sound]`):** every `DAGFregeDeriv hyps goal` of `T = π.dagLines`
lines and total symbol size `S = π.dagSize` compiles to a `FregeBlackboardDeriv hyps goal`
achieving:
- `slotFormulaSpace ≤ 5` (hence `formulaSpace ≤ 5`),
- `stepTime ≤ 6 * T ^ 2 + 15 * T + 4`,
- `totalSymbolSpace ≤ 40 * S + 35`. -/
def frege_constant_formula_space_simulation {hyps : List BForm} {goal : BForm}
    (π : DAGFregeDeriv hyps goal) :
    { b : FregeBlackboardDeriv hyps goal //
      b.formulaSpace ≤ 5 ∧
      b.slotFormulaSpace ≤ 5 ∧
      b.stepTime ≤ 6 * π.dagLines ^ 2 + 15 * π.dagLines + 4 ∧
      b.totalSymbolSpace ≤ 40 * π.dagSize + 35 } := by
  let lines := π.steps.map DAGFregeDerivStep.formula
  let M := (packBlackboardConj lines).bSize
  have hMle : M ≤ 2 * π.dagSize + 1 := packBlackboardConj_bSize_le lines
  have hMpos : 1 ≤ M := BForm.bSize_pos _
  have hvalidAll : dagDerivValid hyps [] π.steps = true := by
    have h0 := dagDerivValid_of_stepsValid hyps π.steps π.valid π.steps.length 0 (by omega)
    simpa using h0
  let sInit : List FregeBBStep := [.ax .axTop]
  let sBody := compileDAGStepsAux [] π.steps
  let sEnd := fregeProjectAtZero 1 lines.reverse 0 ++ [FregeBBStep.erase [1]]
  have hrunInit : fregeBBRun [] sInit = [packRevConj ([] : List BForm).reverse] := rfl
  have hvalInit : fregeBBValid hyps [] sInit = true := rfl
  have hbody := compileDAGStepsAux_spec hyps π.steps [] M hvalidAll
    (by dsimp only [M, packBlackboardConj, lines]; exact le_refl _)
  simp only [List.nil_append] at hbody
  have hneMap : lines ≠ [] := by dsimp only [lines]; simp [π.nonempty]
  have hrevPos : 0 < lines.reverse.length := by
    rw [List.length_reverse]; exact list_length_pos_of_ne_nil hneMap
  have hrev0 : lines.reverse[0]'hrevPos = goal := by
    rw [List.getElem_reverse]
    simp only [Nat.sub_zero]
    dsimp only [lines] at hneMap ⊢
    rw [← List.getLast_eq_getElem hneMap, List.getLast_map, π.concl_eq]
  let rootCfg : List BForm := [packRevConj lines.reverse]
  have hp1 : rootCfg[0]? = some (packRevConj lines.reverse) := rfl
  have hEndProj := fregeProjectAtZero_spec hyps M lines.reverse 0 hrevPos
    [packRevConj lines.reverse] hp1
    (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact le_refl M)
    (le_refl M)
  rw [hrev0] at hEndProj
  have hlen1 : ([packRevConj lines.reverse] : List BForm).length = 1 := rfl
  rw [hlen1] at hEndProj
  have herEnd : (FregeBBStep.erase [1]).isValid hyps [packRevConj lines.reverse, goal] = true ∧
      (FregeBBStep.erase [1]).next [packRevConj lines.reverse, goal] = [goal] := by
    simp [FregeBBStep.isValid, FregeBBStep.next]
  have hvalEnd : fregeBBValid hyps [packRevConj lines.reverse] sEnd = true := by
    dsimp only [sEnd]
    rw [fregeBBValid_append, hEndProj.1, hEndProj.2.1]
    simp [fregeBBValid, herEnd.1]
  have hrunEnd : fregeBBRun [packRevConj lines.reverse] sEnd = [goal] := by
    dsimp only [sEnd]
    rw [fregeBBRun_append, hEndProj.2.1]
    simp [fregeBBRun, herEnd.2]
  let allSteps := sInit ++ sBody ++ sEnd
  have hvalAll : fregeBBValid hyps [] allSteps = true := by
    dsimp only [allSteps]
    rw [fregeBBValid_append _ _ (sInit ++ sBody) sEnd, fregeBBValid_append _ _ sInit sBody,
      hvalInit, hrunInit, hbody.1, fregeBBRun_append _ sInit sBody, hrunInit, hbody.2.1]
    exact hvalEnd
  have hrunAll : fregeBBRun [] allSteps = [goal] := by
    dsimp only [allSteps]
    rw [fregeBBRun_append _ (sInit ++ sBody) sEnd, fregeBBRun_append _ sInit sBody,
      hrunInit, hbody.2.1]
    exact hrunEnd
  let b : FregeBlackboardDeriv hyps goal :=
    { steps := allSteps
      valid := hvalAll
      derives_goal := by rw [hrunAll]; exact List.mem_singleton.mpr rfl }
  have hbound : ∀ m ∈ fregeBBTrace [] allSteps,
      m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.bSize ≤ 4 * M + 3 := by
    intro m hm
    rcases mem_fregeBBTrace_append [] (sInit ++ sBody) sEnd hm with h12 | h3
    · rcases mem_fregeBBTrace_append [] sInit sBody h12 with h1 | h2
      · simp only [sInit, fregeBBTrace, FregeBBStep.next, List.mem_cons, List.not_mem_nil,
          or_false] at h1
        rcases h1 with rfl | rfl
        · exact ⟨by simp, fun _ h => by cases h⟩
        · exact ⟨by simp, fun ψ hψ => by
            obtain rfl := List.mem_singleton.mp hψ
            simp [FregeAxiom.formula, BForm.bSize]⟩
      · rw [hrunInit] at h2; exact hbody.2.2 m h2
    · rw [fregeBBRun_append _ sInit sBody, hrunInit, hbody.2.1] at h3
      rcases mem_fregeBBTrace_append _ (fregeProjectAtZero 1 lines.reverse 0) [FregeBBStep.erase [1]]
          h3 with h3a | h3b
      · have h := hEndProj.2.2 m h3a
        exact ⟨by omega, fun φ hφ => Nat.le_trans (h.2 φ hφ) (by omega)⟩
      · rw [hEndProj.2.1] at h3b
        simp only [fregeBBTrace, FregeBBStep.next, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
          List.not_mem_nil, or_false] at h3b
        have h := hEndProj.2.2 _ (fregeBBRun_mem_trace _ _)
        rw [hEndProj.2.1] at h
        rcases h3b with rfl | rfl
        · exact ⟨by simp, fun ψ hψ => Nat.le_trans (h.2 ψ hψ) (by omega)⟩
        · exact ⟨by simp, fun ψ hψ =>
            Nat.le_trans (h.2 ψ (by simp [List.mem_singleton.mp hψ])) (by omega)⟩
  have hslot : b.slotFormulaSpace ≤ 5 := bbTraceMax_le List.length _ _ fun m hm => (hbound m hm).1
  have hsymRaw : b.rawTotalSymbolSpace ≤ 40 * π.dagSize + 35 := by
    apply bbTraceMax_le
    intro m hm
    have hb := hbound m hm
    have hsum := list_sum_le_mul_of_mem BForm.bSize (4 * M + 3) m hb.2
    exact Nat.le_trans hsum (Nat.le_trans (Nat.mul_le_mul_right _ hb.1) (by omega))
  have htime : b.stepTime ≤ 6 * π.dagLines ^ 2 + 15 * π.dagLines + 4 := by
    dsimp only [b, FregeBlackboardDeriv.stepTime, allSteps, sInit, sBody, sEnd, DAGFregeDeriv.dagLines]
    have hne : 1 ≤ π.steps.length := list_length_pos_of_ne_nil π.nonempty
    have h1 := compileDAGStepsAux_length_le [] π.steps
    have h2 := fregeProjectAtZero_length_le 1 lines.reverse 0
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h1 ⊢
    rw [Nat.pow_two]
    nlinarith
  exact ⟨b, Nat.le_trans b.formulaSpace_le_slot hslot, hslot, htime,
    Nat.le_trans b.totalSymbolSpace_le_raw hsymRaw⟩

/-- **Universal `≤ 5` Formula-Space Completeness for Propositional Frege
(`frege_constant_formula_space_completeness`, `100%` choice-free `[propext, Quot.sound]`):**
1. *(Blackboard Space Collapse)* Any `FregeBlackboardDeriv hyps goal` of arbitrary space
   and time `T` collapses to `formulaSpace ≤ slotFormulaSpace ≤ 5` in `O(T ^ 2)` steps.
2. *(DAG-Frege Proofs)* Any `DAGFregeProof φ` compiles to `FregeBlackboardDeriv [] φ` with
   `formulaSpace ≤ slotFormulaSpace ≤ 5`.
3. *(Tree-Frege Proofs)* Any `TreeFregeProof φ` compiles to `FregeBlackboardDeriv [] φ` with
   `formulaSpace ≤ slotFormulaSpace ≤ 5`. -/
theorem frege_constant_formula_space_completeness :
    (∀ {hyps : List BForm} {goal : BForm} (π : FregeBlackboardDeriv hyps goal),
      ∃ b : FregeBlackboardDeriv hyps goal,
        b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
        b.stepTime ≤ 6 * (π.stepTime + 3) ^ 2 + 15 * (π.stepTime + 3) + 4) ∧
    (∀ {φ : BForm} (π : DAGFregeProof φ),
      ∃ b : FregeBlackboardDeriv [] φ,
        b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
        b.stepTime ≤ 6 * π.steps.length ^ 2 + 15 * π.steps.length + 4 ∧
        b.totalSymbolSpace ≤ 40 * π.dagSize + 35) ∧
    (∀ {φ : BForm}, TreeFregeProof φ →
      ∃ b : FregeBlackboardDeriv [] φ,
        b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5) := by
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_⟩
  · obtain ⟨d, hd⟩ := fregeBlackboardToDAG π
    obtain ⟨b, hb1, hb2, hb3, _⟩ := frege_constant_formula_space_simulation d
    have hmono : 6 * d.dagLines ^ 2 + 15 * d.dagLines + 4 ≤
        6 * (π.stepTime + 3) ^ 2 + 15 * (π.stepTime + 3) + 4 := by
      have hsq : d.dagLines ^ 2 ≤ (π.stepTime + 3) ^ 2 := Nat.pow_le_pow_left hd 2
      nlinarith
    exact ⟨b, hb1, hb2, Nat.le_trans hb3 hmono⟩
  · have hbds := dagFregeProofToDeriv_bounds π
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := frege_constant_formula_space_simulation (dagFregeProofToDeriv π)
    rw [hbds.1] at hb3
    rw [hbds.2] at hb4
    exact ⟨b, hb1, hb2, hb3, hb4⟩
  · let d := dagFregeProofToDeriv (treeToDAGFrege π)
    obtain ⟨b, hb1, hb2, _, _⟩ := frege_constant_formula_space_simulation d
    exact ⟨b, hb1, hb2⟩

/-! ## Section 3: Constant `≤ 5` Formula-Space Extended Frege (`EF`) Simulation -/

/-- Reverse-list left-nested `PForm` conjunction accumulator:
`packPFormRev [] = PForm.top` and `packPFormRev (x :: xs) = (packPFormRev xs).and x`. -/
def packPFormRev : List PForm → PForm
  | [] => PForm.top
  | x :: xs => (packPFormRev xs).and x

/-- Pack a list of `PForm` formulas `[φ₀, ..., φ_{t-1}]` into a single left-nested conjunction. -/
def packPFormConj (fs : List PForm) : PForm :=
  packPFormRev fs.reverse

private theorem packPFormRev_formSize (rev : List PForm) :
    (packPFormRev rev).formSize = 3 + 5 * rev.length + (rev.map PForm.formSize).sum := by
  induction rev with
  | nil => rfl
  | cons x xs ih =>
      simp only [packPFormRev, PForm.formSize_and, List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem list_length_le_sum_formSize (fs : List PForm) :
    fs.length ≤ (fs.map PForm.formSize).sum := by
  induction fs with
  | nil => exact le_refl 0
  | cons x xs ih =>
      have hx := x.formSize_pos
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Symbol size of `packPFormConj fs` is linearly bounded by `6 * ∑_{φ ∈ fs} φ.formSize + 3`. -/
theorem packPFormConj_formSize_le (fs : List PForm) :
    (packPFormConj fs).formSize ≤ 6 * (fs.map PForm.formSize).sum + 3 := by
  dsimp only [packPFormConj]
  rw [packPFormRev_formSize, List.length_reverse, List.map_reverse, List.sum_reverse]
  have hle := list_length_le_sum_formSize fs
  omega

private theorem nodup_filter_ne_zero_map_pred (keep : List Nat) (hnd : keep.Nodup) :
    ((keep.filter (fun i => decide (i ≠ 0))).map (fun i => i - 1)).Nodup := by
  have hflt : (keep.filter (fun i => decide (i ≠ 0))).Nodup := hnd.filter _
  induction keep with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      have hndR := (List.nodup_cons.mp hnd).2
      have ih' := ih hndR (hndR.filter _)
      simp only [List.filter_cons]
      split
      · case isTrue ha =>
        have haNe : a ≠ 0 := of_decide_eq_true ha
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih'⟩
        obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem
        simp only [List.mem_filter, decide_eq_true_eq] at hb
        have heq : a = b := by omega
        exact (List.nodup_cons.mp hnd).1 (heq ▸ hb.1)
      · case isFalse _ => exact ih'

private theorem nodup_idx_map_sum_le {α : Type} (d : α) (f : α → Nat) :
    ∀ (xs : List α) (keep : List Nat),
      keep.Nodup → (∀ i ∈ keep, i < xs.length) →
      ((keep.map (fun i => xs.getD i d)).map f).sum ≤ (xs.map f).sum
  | [], keep, _, hbd => by
      cases keep with
      | nil => exact le_refl 0
      | cons a _ => exact nomatch hbd a List.mem_cons_self
  | x :: xs, keep, hnd, hbd => by
      let rest := (keep.filter (fun i => decide (i ≠ 0))).map (fun i => i - 1)
      have hndR : rest.Nodup := nodup_filter_ne_zero_map_pred keep hnd
      have hbdR : ∀ j ∈ rest, j < xs.length := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
        simp only [List.mem_filter, decide_eq_true_eq] at hi
        have hlt := hbd i hi.1
        simp only [List.length_cons] at hlt
        omega
      have ih := nodup_idx_map_sum_le d f xs rest hndR hbdR
      have hsplit : ∀ (ys : List Nat), ys.Nodup → (∀ i ∈ ys, i < (x :: xs).length) →
          ((ys.map (fun i => (x :: xs).getD i d)).map f).sum ≤
            f x + (((ys.filter (fun i => decide (i ≠ 0))).map
              (fun i => (x :: xs).getD i d)).map f).sum := by
        intro ys hndY hbdY
        induction ys with
        | nil => simp
        | cons a as ihy =>
            have hndA := List.nodup_cons.mp hndY
            have ih' := ihy hndA.2 (fun z hz => hbdY z (List.mem_cons_of_mem a hz))
            simp only [List.filter_cons]
            by_cases ha0 : a = 0
            · subst ha0
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.getD_cons_zero, List.sum_cons]
              have hno0 : 0 ∉ as := hndA.1
              have hrest : (as.filter (fun i => decide (i ≠ 0))) = as := by
                rw [List.filter_eq_self]
                intro z hz
                rw [decide_eq_true_eq]
                exact fun hz0 => hno0 (hz0 ▸ hz)
              rw [hrest]
            · have had : decide (a ≠ 0) = true := decide_eq_true ha0
              simp only [had, ↓reduceIte, List.map_cons, List.sum_cons]
              omega
      have hmapEq : (keep.filter (fun i => decide (i ≠ 0))).map (fun i => (x :: xs).getD i d) =
          rest.map (fun j => xs.getD j d) := by
        dsimp only [rest]
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        simp only [List.mem_filter, decide_eq_true_eq] at hi
        cases i with
        | zero => exact absurd rfl hi.2
        | succ i' => rfl
      have hsp := hsplit keep hnd hbd
      rw [hmapEq] at hsp
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem nodup_idx_length_le {α : Type} (d : α) (xs : List α) (keep : List Nat)
    (hnd : keep.Nodup) (hbd : ∀ i ∈ keep, i < xs.length) : keep.length ≤ xs.length := by
  have h := nodup_idx_map_sum_le d (fun _ => 1) xs keep hnd hbd
  have hsum1 : ∀ (l : List α), (l.map (fun _ => 1)).sum = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hsum1, hsum1, List.length_map] at h
  exact h

/-- Cursor projection inside `packPFormRev`: extracts `rev[d]` from slot `base` (`p ++ [packPFormRev rev]`)
in `≤ 3 * (d + 1)` `EFBBStep`s and total blackboard slots `≤ p.length + 3`. -/
def efCursorProject (base : Nat) : List PForm → Nat → List EFBBStep
  | [], _ => []
  | y :: ys, 0 =>
      [.axAndER (packPFormRev ys) y,
       .mp (base + 1) base y,
       .erase (List.range base ++ [base + 2])]
  | y :: ys, d + 1 =>
      [.axAndEL (packPFormRev ys) y,
       .mp (base + 1) base (packPFormRev ys),
       .erase (List.range base ++ [base + 2])] ++ efCursorProject base ys d

private theorem efCursorProject_length_le (base : Nat) :
    ∀ (cur : List PForm) (d : Nat), (efCursorProject base cur d).length ≤ 3 * (d + 1)
  | [], _ => Nat.zero_le _
  | _ :: _, 0 => by simp [efCursorProject]
  | _ :: ys, d + 1 => by
      have ih := efCursorProject_length_le base ys d
      simp only [efCursorProject, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem efCursorProject_extDefs (base : Nat) :
    ∀ (cur : List PForm) (d : Nat), efBBExtDefs (efCursorProject base cur d) = []
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ys, d + 1 => by
      simp [efCursorProject, efBBExtDefs, efCursorProject_extDefs base ys d]

private theorem ef_erase_three_ok (hyps : List PForm) (nv : Nat) (p : List PForm)
    (a b c : PForm) :
    (EFBBStep.erase (List.range p.length ++ [p.length + 2])).isValid hyps
      (((p ++ [a]) ++ [b]) ++ [c], nv) = true ∧
    (EFBBStep.erase (List.range p.length ++ [p.length + 2])).nextState
      (((p ++ [a]) ++ [b]) ++ [c], nv) = (p ++ [c], nv) := by
  have hnd : (List.range p.length ++ [p.length + 2]).Nodup :=
    nodup_range_append_idx p.length (p.length + 2) (by omega)
  have hlen : (p ++ [a, b, c]).length = p.length + 3 := by simp
  have hall : (List.range p.length ++ [p.length + 2]).all
      (fun i => decide (i < (p ++ [a, b, c]).length)) = true := by
    rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_append, List.mem_range, List.mem_singleton] at hi
    rw [decide_eq_true_eq, hlen]
    rcases hi with hi | rfl <;> omega
  have hx : (p ++ [a, b, c]).getD ((p.length + 3) - 1) .bot = c := by
    have h' : p ++ [a, b, c] = (p ++ [a, b]) ++ [c] := by simp
    rw [h', show p.length + 3 - 1 = (p ++ [a, b]).length by simp,
      bb_list_getD_append_self_nil (p ++ [a, b]) c PForm.bot]
  have hnext : (List.range p.length ++ [p.length + 2]).map
      (fun i => (p ++ [a, b, c]).getD i .bot) = p ++ [c] := by
    have h0 := erase_prefix_append_spec p [a, b, c] PForm.bot c hx
    simpa [List.length_cons] using h0
  have hcat : ((p ++ [a]) ++ [b]) ++ [c] = p ++ [a, b, c] := by simp
  refine ⟨?_, ?_⟩
  · dsimp only [EFBBStep.isValid]
    rw [hcat, decide_eq_true hnd]
    simpa using hall
  · dsimp only [EFBBStep.nextState]
    rw [hcat, hnext]

private theorem ef_erase_two_ok (hyps : List PForm) (nv : Nat) (p : List PForm) (a b : PForm) :
    (EFBBStep.erase (List.range p.length ++ [p.length + 1])).isValid hyps
      ((p ++ [a]) ++ [b], nv) = true ∧
    (EFBBStep.erase (List.range p.length ++ [p.length + 1])).nextState
      ((p ++ [a]) ++ [b], nv) = (p ++ [b], nv) := by
  have hnd : (List.range p.length ++ [p.length + 1]).Nodup :=
    nodup_range_append_idx p.length (p.length + 1) (by omega)
  have hlen : (p ++ [a, b]).length = p.length + 2 := by simp
  have hall : (List.range p.length ++ [p.length + 1]).all
      (fun i => decide (i < (p ++ [a, b]).length)) = true := by
    rw [List.all_eq_true]
    intro i hi
    simp only [List.mem_append, List.mem_range, List.mem_singleton] at hi
    rw [decide_eq_true_eq, hlen]
    rcases hi with hi | rfl <;> omega
  have hx : (p ++ [a, b]).getD ((p.length + 2) - 1) .bot = b := by
    have h' : p ++ [a, b] = (p ++ [a]) ++ [b] := by simp
    rw [h', show p.length + 2 - 1 = (p ++ [a]).length by simp,
      bb_list_getD_append_self_nil (p ++ [a]) b PForm.bot]
  have hnext : (List.range p.length ++ [p.length + 1]).map
      (fun i => (p ++ [a, b]).getD i .bot) = p ++ [b] := by
    have h0 := erase_prefix_append_spec p [a, b] PForm.bot b hx
    simpa [List.length_cons] using h0
  have hcat : (p ++ [a]) ++ [b] = p ++ [a, b] := by simp
  refine ⟨?_, ?_⟩
  · dsimp only [EFBBStep.isValid]
    rw [hcat, decide_eq_true hnd]
    simpa using hall
  · dsimp only [EFBBStep.nextState]
    rw [hcat, hnext]

private theorem ef_mp_pair_valid (hyps : List PForm) (nv : Nat) (p : List PForm) (A B : PForm) :
    (EFBBStep.mp (p.length + 1) p.length B).isValid hyps (p ++ [A, A.imp B], nv) = true := by
  let xs := p ++ [A, A.imp B]
  have h1 : xs[p.length + 1]? = some (A.imp B) := by
    have h' : xs = (p ++ [A]) ++ [A.imp B] := by simp [xs]
    rw [h', List.getElem?_append_right (by simp)]; simp
  have h2 : xs[p.length]? = some A := by
    dsimp only [xs]; rw [List.getElem?_append_right (by simp)]; simp
  change (match xs[p.length + 1]?, xs[p.length]? with
    | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = B)
    | _, _ => false) = true
  rw [h1, h2]; simp

private theorem efCursorProject_spec (hyps : List PForm) (nv B : Nat) :
    ∀ (cur : List PForm) (d : Nat) (hd : d < cur.length) (p : List PForm),
      (∀ φ ∈ p, φ.formSize ≤ B) →
      (packPFormRev cur).formSize ≤ B →
      efBBValid hyps (p ++ [packPFormRev cur], nv) (efCursorProject p.length cur d) = true ∧
      efBBRunState (p ++ [packPFormRev cur], nv) (efCursorProject p.length cur d) =
        (p ++ [cur[d]'hd], nv) ∧
      ∀ m ∈ efBBTrace (p ++ [packPFormRev cur], nv) (efCursorProject p.length cur d),
        m.length ≤ p.length + 3 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 2 * B
  | [], d, hd, _, _, _ => nomatch hd
  | y :: ys, 0, _, p, hpB, hcurB => by
      let s1 := EFBBStep.axAndER (packPFormRev ys) y
      let s2 := EFBBStep.mp (p.length + 1) p.length y
      let s3 := EFBBStep.erase (List.range p.length ++ [p.length + 2])
      have hcurSz : (packPFormRev ys).formSize + y.formSize + 5 ≤ B := by
        simpa [packPFormRev, PForm.formSize_and] using hcurB
      have hySz : y.formSize ≤ B := by omega
      have haxSz : (s1.outFormula nv).formSize ≤ 2 * B := by
        dsimp only [s1, EFBBStep.outFormula, PForm.formSize]
        rw [PForm.formSize_and]; omega
      have her := ef_erase_three_ok hyps nv p ((packPFormRev ys).and y) (s1.outFormula nv) y
      have hmpV := ef_mp_pair_valid hyps nv p ((packPFormRev ys).and y) y
      have hval : efBBValid hyps (p ++ [packPFormRev (y :: ys)], nv) [s1, s2, s3] = true := by
        dsimp only [efBBValid, EFBBStep.nextState, s1, s2, s3]
        rw [EFBBStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        refine ⟨?_, her.1⟩
        dsimp only [EFBBStep.outFormula, packPFormRev] at hmpV ⊢
        simpa [List.append_assoc] using hmpV
      have hrun : efBBRunState (p ++ [packPFormRev (y :: ys)], nv) [s1, s2, s3] = (p ++ [y], nv) := by
        dsimp only [efBBRunState, EFBBStep.nextState, s1, s2, s3, packPFormRev]
        exact her.2
      refine ⟨hval, hrun, fun m hm => ?_⟩
      simp only [efCursorProject, efBBTrace, EFBBStep.nextState, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      have ht := bb_trace4_le PForm.formSize p (packPFormRev (y :: ys)) (s1.outFormula nv) y y
        B (2 * B) hpB (by omega) (Nat.le_trans hcurB (by omega)) haxSz
        (Nat.le_trans hySz (by omega)) (Nat.le_trans hySz (by omega))
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨by simp, ht.1⟩
      · exact ⟨by simp, ht.2.1⟩
      · exact ⟨by simp, ht.2.2.1⟩
      · have hlast : (s3.nextState (s2.nextState (s1.nextState
            (p ++ [packPFormRev (y :: ys)], nv)))).1 = p ++ [y] :=
          congrArg Prod.fst hrun
        dsimp only [s1, s2, s3, EFBBStep.nextState] at hlast
        rw [hlast]; exact ⟨by simp, ht.2.2.2⟩
  | y :: ys, d + 1, hd, p, hpB, hcurB => by
      have hd' : d < ys.length := Nat.lt_of_succ_lt_succ hd
      have hcurSz : (packPFormRev ys).formSize + y.formSize + 5 ≤ B := by
        simpa [packPFormRev, PForm.formSize_and] using hcurB
      have hysB : (packPFormRev ys).formSize ≤ B := by omega
      let s1 := EFBBStep.axAndEL (packPFormRev ys) y
      let s2 := EFBBStep.mp (p.length + 1) p.length (packPFormRev ys)
      let s3 := EFBBStep.erase (List.range p.length ++ [p.length + 2])
      have haxSz : (s1.outFormula nv).formSize ≤ 2 * B := by
        dsimp only [s1, EFBBStep.outFormula, PForm.formSize]
        rw [PForm.formSize_and]; omega
      have her := ef_erase_three_ok hyps nv p ((packPFormRev ys).and y) (s1.outFormula nv) (packPFormRev ys)
      have hmpV := ef_mp_pair_valid hyps nv p ((packPFormRev ys).and y) (packPFormRev ys)
      have hvalP : efBBValid hyps (p ++ [packPFormRev (y :: ys)], nv) [s1, s2, s3] = true := by
        dsimp only [efBBValid, EFBBStep.nextState, s1, s2, s3]
        rw [EFBBStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        refine ⟨?_, her.1⟩
        dsimp only [EFBBStep.outFormula, packPFormRev] at hmpV ⊢
        simpa [List.append_assoc] using hmpV
      have hrunP : efBBRunState (p ++ [packPFormRev (y :: ys)], nv) [s1, s2, s3] =
          (p ++ [packPFormRev ys], nv) := by
        dsimp only [efBBRunState, EFBBStep.nextState, s1, s2, s3, packPFormRev]
        exact her.2
      have ih := efCursorProject_spec hyps nv B ys d hd' p hpB hysB
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · dsimp only [efCursorProject]; rw [efBBValid_append, hvalP, hrunP, ih.1]; rfl
      · dsimp only [efCursorProject]; rw [efBBRunState_append, hrunP]; simpa [List.getElem_cons_succ] using ih.2.1
      dsimp only [efCursorProject] at hm
      rcases mem_efBBTrace_append (p ++ [packPFormRev (y :: ys)], nv) [s1, s2, s3]
          (efCursorProject p.length ys d) hm with ha | hb
      · simp only [efBBTrace, EFBBStep.nextState, s1, s2, s3, List.mem_cons,
          List.not_mem_nil, or_false] at ha
        have ht := bb_trace4_le PForm.formSize p (packPFormRev (y :: ys)) (s1.outFormula nv)
          (packPFormRev ys) (packPFormRev ys) B (2 * B) hpB (by omega)
          (Nat.le_trans hcurB (by omega)) haxSz (Nat.le_trans hysB (by omega))
          (Nat.le_trans hysB (by omega))
        rcases ha with rfl | rfl | rfl | rfl
        · exact ⟨by simp, ht.1⟩
        · exact ⟨by simp, ht.2.1⟩
        · exact ⟨by simp, ht.2.2.1⟩
        · have hlast : (s3.nextState (s2.nextState (s1.nextState
              (p ++ [packPFormRev (y :: ys)], nv)))).1 = p ++ [packPFormRev ys] :=
            congrArg Prod.fst hrunP
          dsimp only [EFBBStep.nextState, s1, s2, s3] at hlast
          rw [hlast]; exact ⟨by simp, ht.2.2.2⟩
      · change m ∈ efBBTrace (efBBRunState (p ++ [packPFormRev (y :: ys)], nv) [s1, s2, s3])
            (efCursorProject p.length ys d) at hb
        rw [hrunP] at hb
        exact ih.2.2 m hb

/-- Project element `rev[d]` from slot `0` (`packPFormRev rev`) onto the end of `p`
in `≤ 3 * (d + 1)` `EFBBStep`s and `≤ p.length + 3` slots (`≤ 5` when `p.length ≤ 2`). -/
def efProjectAtZero (base : Nat) : List PForm → Nat → List EFBBStep
  | [], _ => []
  | y :: ys, 0 =>
      [.axAndER (packPFormRev ys) y,
       .mp base 0 y,
       .erase (List.range base ++ [base + 1])]
  | y :: ys, d + 1 =>
      [.axAndEL (packPFormRev ys) y,
       .mp base 0 (packPFormRev ys),
       .erase (List.range base ++ [base + 1])] ++ efCursorProject base ys d

private theorem efProjectAtZero_length_le (base : Nat) :
    ∀ (rev : List PForm) (d : Nat), (efProjectAtZero base rev d).length ≤ 3 * (d + 1)
  | [], _ => Nat.zero_le _
  | _ :: _, 0 => by simp [efProjectAtZero]
  | _ :: ys, d + 1 => by
      have h := efCursorProject_length_le base ys d
      simp only [efProjectAtZero, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem efProjectAtZero_spec (hyps : List PForm) (nv B : Nat) :
    ∀ (rev : List PForm) (d : Nat) (hd : d < rev.length) (p : List PForm),
      p[0]? = some (packPFormRev rev) →
      (∀ φ ∈ p, φ.formSize ≤ B) →
      (packPFormRev rev).formSize ≤ B →
      efBBValid hyps (p, nv) (efProjectAtZero p.length rev d) = true ∧
      efBBRunState (p, nv) (efProjectAtZero p.length rev d) = (p ++ [rev[d]'hd], nv) ∧
      ∀ m ∈ efBBTrace (p, nv) (efProjectAtZero p.length rev d),
        m.length ≤ p.length + 3 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 2 * B
  | [], d, hd, _, _, _, _ => nomatch hd
  | y :: ys, 0, _, p, hp0, hpB, hrevB => by
      let s1 := EFBBStep.axAndER (packPFormRev ys) y
      let s2 := EFBBStep.mp p.length 0 y
      let s3 := EFBBStep.erase (List.range p.length ++ [p.length + 1])
      have hrevSz : (packPFormRev ys).formSize + y.formSize + 5 ≤ B := by
        simpa [packPFormRev, PForm.formSize_and] using hrevB
      have hySz : y.formSize ≤ B := by omega
      have haxSz : (s1.outFormula nv).formSize ≤ 2 * B := by
        dsimp only [s1, EFBBStep.outFormula, PForm.formSize]
        rw [PForm.formSize_and]; omega
      have her := ef_erase_two_ok hyps nv p (s1.outFormula nv) y
      have hmpV : s2.isValid hyps (p ++ [s1.outFormula nv], nv) = true := by
        let q := p ++ [s1.outFormula nv]
        have h1 : q[p.length]? = some (s1.outFormula nv) := by
          dsimp only [q]; rw [List.getElem?_append_right (by simp)]; simp
        have h2 : q[0]? = some (packPFormRev (y :: ys)) := by
          have hppos : 0 < p.length := List.length_pos_of_ne_nil (by intro h; simp [h] at hp0)
          dsimp only [q]; rw [List.getElem?_append_left hppos]; exact hp0
        change (match q[p.length]?, q[0]? with
          | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = y)
          | _, _ => false) = true
        rw [h1, h2]; simp [s1, EFBBStep.outFormula, packPFormRev]
      have hval : efBBValid hyps (p, nv) [s1, s2, s3] = true := by
        dsimp only [efBBValid, EFBBStep.nextState, s1, s2, s3]
        rw [EFBBStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        exact ⟨hmpV, her.1⟩
      have hrun : efBBRunState (p, nv) [s1, s2, s3] = (p ++ [y], nv) := by
        dsimp only [efBBRunState, EFBBStep.nextState, s1, s2, s3]
        exact her.2
      refine ⟨hval, hrun, fun m hm => ?_⟩
      simp only [efProjectAtZero, efBBTrace, EFBBStep.nextState, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      have ht := bb_trace3_le PForm.formSize p (s1.outFormula nv) y y B (2 * B)
        hpB (by omega) haxSz (Nat.le_trans hySz (by omega)) (Nat.le_trans hySz (by omega))
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨by omega, ht.1⟩
      · exact ⟨by simp, ht.2.1⟩
      · exact ⟨by simp, ht.2.2.1⟩
      · have hlast : (s3.nextState (s2.nextState (s1.nextState (p, nv)))).1 = p ++ [y] :=
          congrArg Prod.fst hrun
        dsimp only [s1, s2, s3, EFBBStep.nextState] at hlast
        rw [hlast]; exact ⟨by simp, ht.2.2.2⟩
  | y :: ys, d + 1, hd, p, hp0, hpB, hrevB => by
      have hd' : d < ys.length := Nat.lt_of_succ_lt_succ hd
      have hrevSz : (packPFormRev ys).formSize + y.formSize + 5 ≤ B := by
        simpa [packPFormRev, PForm.formSize_and] using hrevB
      have hysB : (packPFormRev ys).formSize ≤ B := by omega
      let s1 := EFBBStep.axAndEL (packPFormRev ys) y
      let s2 := EFBBStep.mp p.length 0 (packPFormRev ys)
      let s3 := EFBBStep.erase (List.range p.length ++ [p.length + 1])
      have haxSz : (s1.outFormula nv).formSize ≤ 2 * B := by
        dsimp only [s1, EFBBStep.outFormula, PForm.formSize]
        rw [PForm.formSize_and]; omega
      have her := ef_erase_two_ok hyps nv p (s1.outFormula nv) (packPFormRev ys)
      have hmpV : s2.isValid hyps (p ++ [s1.outFormula nv], nv) = true := by
        let q := p ++ [s1.outFormula nv]
        have h1 : q[p.length]? = some (s1.outFormula nv) := by
          dsimp only [q]; rw [List.getElem?_append_right (by simp)]; simp
        have h2 : q[0]? = some (packPFormRev (y :: ys)) := by
          have hppos : 0 < p.length := List.length_pos_of_ne_nil (by intro h; simp [h] at hp0)
          dsimp only [q]; rw [List.getElem?_append_left hppos]; exact hp0
        change (match q[p.length]?, q[0]? with
          | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = packPFormRev ys)
          | _, _ => false) = true
        rw [h1, h2]; simp [s1, EFBBStep.outFormula, packPFormRev]
      have hvalP : efBBValid hyps (p, nv) [s1, s2, s3] = true := by
        dsimp only [efBBValid, EFBBStep.nextState, s1, s2, s3]
        rw [EFBBStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true]
        exact ⟨hmpV, her.1⟩
      have hrunP : efBBRunState (p, nv) [s1, s2, s3] = (p ++ [packPFormRev ys], nv) := by
        dsimp only [efBBRunState, EFBBStep.nextState, s1, s2, s3]
        exact her.2
      have hcur := efCursorProject_spec hyps nv B ys d hd' p hpB hysB
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · dsimp only [efProjectAtZero]; rw [efBBValid_append, hvalP, hrunP, hcur.1]; rfl
      · dsimp only [efProjectAtZero]; rw [efBBRunState_append, hrunP]
        simpa [List.getElem_cons_succ] using hcur.2.1
      dsimp only [efProjectAtZero] at hm
      rcases mem_efBBTrace_append (p, nv) [s1, s2, s3] (efCursorProject p.length ys d) hm with
        ha | hb
      · simp only [efBBTrace, EFBBStep.nextState, s1, s2, s3, List.mem_cons,
          List.not_mem_nil, or_false] at ha
        have ht := bb_trace3_le PForm.formSize p (s1.outFormula nv) (packPFormRev ys)
          (packPFormRev ys) B (2 * B) hpB (by omega) haxSz (Nat.le_trans hysB (by omega))
          (Nat.le_trans hysB (by omega))
        rcases ha with rfl | rfl | rfl | rfl
        · exact ⟨by omega, ht.1⟩
        · exact ⟨by simp, ht.2.1⟩
        · exact ⟨by simp, ht.2.2.1⟩
        · have hlast : (s3.nextState (s2.nextState (s1.nextState (p, nv)))).1 =
              p ++ [packPFormRev ys] :=
            congrArg Prod.fst hrunP
          dsimp only [EFBBStep.nextState, s1, s2, s3] at hlast
          rw [hlast]; exact ⟨by simp, ht.2.2.2⟩
      · change m ∈ efBBTrace (efBBRunState (p, nv) [s1, s2, s3])
            (efCursorProject p.length ys d) at hb
        rw [hrunP] at hb
        exact hcur.2.2 m hb

/-- Derive `[PForm.top]` (`⊥ → ⊥`) from `[]` via the `S-K-K` combinator in `6` `EFBBStep`s
and `≤ 5` blackboard slots. -/
def efInitTop : List EFBBStep :=
  [.axS .bot (PForm.bot.imp .bot) .bot,
   .axK .bot (PForm.bot.imp .bot),
   .mp 0 1 ((PForm.bot.imp (PForm.bot.imp .bot)).imp PForm.top),
   .axK .bot .bot,
   .mp 2 3 PForm.top,
   .erase [4]]

private theorem efInitTop_spec (hyps : List PForm) (nv : Nat) :
    efBBValid hyps ([], nv) efInitTop = true ∧
    efBBRunState ([], nv) efInitTop = ([PForm.top], nv) ∧
    ∀ m ∈ efBBTrace ([], nv) efInitTop, m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 17 := by
  refine ⟨by simp [efInitTop, efBBValid, EFBBStep.isValid, EFBBStep.nextState,
      EFBBStep.outFormula, PForm.top],
    by simp [efInitTop, efBBRunState, EFBBStep.nextState, EFBBStep.outFormula, PForm.top],
    fun m hm => ?_⟩
  simp only [efInitTop, efBBTrace, EFBBStep.nextState, EFBBStep.outFormula, PForm.top,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm
  · exact ⟨by simp, fun _ hψ => False.elim (List.not_mem_nil hψ)⟩
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
       simp only [bbListForall]; repeat' apply And.intro
       all_goals first | exact True.intro | decide)

/-- Push `PForm.top` on top of `[acc]` (`len = 1`) -> `[acc, PForm.top]` (`len = 2`) in `7`
`EFBBStep`s and `≤ 4` slots. -/
def efPushTopAtOne : List EFBBStep :=
  [.axS .bot (PForm.bot.imp .bot) .bot,
   .axK .bot (PForm.bot.imp .bot),
   .mp 1 2 ((PForm.bot.imp (PForm.bot.imp .bot)).imp PForm.top),
   .erase [0, 3],
   .axK .bot .bot,
   .mp 1 2 PForm.top,
   .erase [0, 3]]

private theorem efPushTopAtOne_spec (hyps : List PForm) (nv B : Nat) (acc : PForm)
    (hacc : acc.formSize ≤ B) :
    efBBValid hyps ([acc], nv) efPushTopAtOne = true ∧
    efBBRunState ([acc], nv) efPushTopAtOne = ([acc, PForm.top], nv) ∧
    ∀ m ∈ efBBTrace ([acc], nv) efPushTopAtOne,
      m.length ≤ 4 ∧ ∀ ψ ∈ m, ψ.formSize ≤ max B 17 := by
  have haccB : acc.formSize ≤ max B 17 := Nat.le_trans hacc (le_max_left _ _)
  refine ⟨by simp [efPushTopAtOne, efBBValid, EFBBStep.isValid, EFBBStep.nextState,
      EFBBStep.outFormula, PForm.top],
    by simp [efPushTopAtOne, efBBRunState, EFBBStep.nextState, EFBBStep.outFormula, PForm.top],
    fun m hm => ?_⟩
  simp only [efPushTopAtOne, efBBTrace, EFBBStep.nextState, EFBBStep.outFormula, PForm.top,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
     simp only [bbListForall]; repeat' apply And.intro
     all_goals first | exact True.intro | exact haccB | exact Nat.le_trans (by decide : _ ≤ 17) (le_max_right _ _))

/-- Combine `[acc, x]` into `[acc.and x]` in `4` `EFBBStep`s, peaking at `5` slots. -/
def efPackStep (acc x : PForm) : List EFBBStep :=
  [.axAndI acc x,
   .mp 2 0 (x.imp (acc.and x)),
   .mp 3 1 (acc.and x),
   .erase [4]]

private theorem efPackStep_spec (hyps : List PForm) (nv : Nat) (acc x : PForm) :
    efBBValid hyps ([acc, x], nv) (efPackStep acc x) = true ∧
    efBBRunState ([acc, x], nv) (efPackStep acc x) = ([acc.and x], nv) ∧
    ∀ m ∈ efBBTrace ([acc, x], nv) (efPackStep acc x),
      m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 2 * acc.formSize + 2 * x.formSize + 7 := by
  have haS : acc.formSize ≤ 2 * acc.formSize + 2 * x.formSize + 7 := by omega
  have hxS : x.formSize ≤ 2 * acc.formSize + 2 * x.formSize + 7 := by omega
  have haxS : ((EFBBStep.axAndI acc x).outFormula nv).formSize =
      2 * acc.formSize + 2 * x.formSize + 7 := by
    simp [EFBBStep.outFormula, PForm.formSize, PForm.formSize_and]; omega
  have hm1S : (x.imp (acc.and x)).formSize ≤ 2 * acc.formSize + 2 * x.formSize + 7 := by
    simp [PForm.formSize, PForm.formSize_and]; omega
  have handS : (acc.and x).formSize ≤ 2 * acc.formSize + 2 * x.formSize + 7 := by
    simp [PForm.formSize_and]; omega
  refine ⟨by simp [efPackStep, efBBValid, EFBBStep.isValid, EFBBStep.nextState, EFBBStep.outFormula],
    by simp [efPackStep, efBBRunState, EFBBStep.nextState, EFBBStep.outFormula], fun m hm => ?_⟩
  simp only [efPackStep, efBBTrace, EFBBStep.nextState, EFBBStep.outFormula, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
     simp only [bbListForall]; repeat' apply And.intro
     all_goals first | exact True.intro | exact haS | exact hxS | exact haxS.le | exact hm1S | exact handS)

/-- Combine `[hold, acc, x]` into `[hold, acc.and x]` in `5` `EFBBStep`s, peaking at `5`
slots (via intermediate erasure back to `3` slots). -/
def efPackAtOne (acc x : PForm) : List EFBBStep :=
  [.axAndI acc x,
   .mp 3 1 (x.imp (acc.and x)),
   .erase [0, 2, 4],
   .mp 2 1 (acc.and x),
   .erase [0, 3]]

private theorem efPackAtOne_spec (hyps : List PForm) (nv : Nat) (hold acc x : PForm) :
    efBBValid hyps ([hold, acc, x], nv) (efPackAtOne acc x) = true ∧
    efBBRunState ([hold, acc, x], nv) (efPackAtOne acc x) = ([hold, acc.and x], nv) ∧
    ∀ m ∈ efBBTrace ([hold, acc, x], nv) (efPackAtOne acc x),
      m.length ≤ 5 ∧
      ∀ ψ ∈ m, ψ.formSize ≤ max hold.formSize (2 * acc.formSize + 2 * x.formSize + 7) := by
  let M := max hold.formSize (2 * acc.formSize + 2 * x.formSize + 7)
  have hHold : hold.formSize ≤ M := le_max_left _ _
  have hAcc : acc.formSize ≤ M := Nat.le_trans (by omega) (le_max_right _ _)
  have hX : x.formSize ≤ M := Nat.le_trans (by omega) (le_max_right _ _)
  have hAx : (acc.imp (x.imp (acc.and x))).formSize ≤ M := by
    have hSz : (acc.imp (x.imp (acc.and x))).formSize = 2 * acc.formSize + 2 * x.formSize + 7 := by
      simp only [PForm.formSize, PForm.formSize_and]; omega
    exact hSz ▸ le_max_right _ _
  have hM1 : (x.imp (acc.and x)).formSize ≤ M := by
    simp only [PForm.formSize, PForm.formSize_and]; omega
  have hAnd : (acc.and x).formSize ≤ M := by
    simp only [PForm.formSize_and]; omega
  refine ⟨by simp [efPackAtOne, efBBValid, EFBBStep.isValid, EFBBStep.nextState, EFBBStep.outFormula],
    by simp [efPackAtOne, efBBRunState, EFBBStep.nextState, EFBBStep.outFormula], fun m hm => ?_⟩
  simp only [efPackAtOne, efBBTrace, EFBBStep.nextState, EFBBStep.outFormula,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
     simp only [bbListForall]; repeat' apply And.intro
     all_goals first | exact True.intro | exact hHold | exact hAcc | exact hX | exact hAx | exact hM1 | exact hAnd)

private theorem pform_mem_le_sum_formSize :
    ∀ (xs : List PForm) {x : PForm}, x ∈ xs → x.formSize ≤ (xs.map PForm.formSize).sum
  | [], _, hx => nomatch hx
  | y :: ys, x, hx => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hy
      · omega
      · have ih := pform_mem_le_sum_formSize ys hy
        omega

/-- Loop helper for packed `.erase keep`: appends each kept slot onto slot `1` starting
from `[packPFormRev rawCfg.reverse, packPFormRev pref.reverse]`. -/
def efCompileEraseLoop (rawCfg : List PForm) : List PForm → List Nat → List EFBBStep
  | _, [] => []
  | pref, idx :: rest =>
      let x := rawCfg.getD idx .bot
      let acc := packPFormRev pref.reverse
      efProjectAtZero 2 rawCfg.reverse (rawCfg.length - 1 - idx) ++
      efPackAtOne acc x ++
      efCompileEraseLoop rawCfg (pref ++ [x]) rest

private theorem efCompileEraseLoop_length_le (rawCfg : List PForm) :
    ∀ (pref : List PForm) (todo : List Nat),
      (efCompileEraseLoop rawCfg pref todo).length ≤ todo.length * (3 * rawCfg.length + 5)
  | _, [] => Nat.zero_le _
  | pref, idx :: rest => by
      let x := rawCfg.getD idx .bot
      let d := rawCfg.length - 1 - idx
      have hproj : (efProjectAtZero 2 rawCfg.reverse d).length ≤ 3 * rawCfg.length := by
        cases hlen : rawCfg.length with
        | zero =>
            have hrevNil : rawCfg.reverse = [] := by
              rw [← List.length_eq_zero_iff, List.length_reverse, hlen]
            rw [hrevNil]; simp [efProjectAtZero]
        | succ m =>
            have hle := efProjectAtZero_length_le 2 rawCfg.reverse d
            have hd : d + 1 ≤ rawCfg.length := by dsimp only [d]; omega
            exact Nat.le_trans hle (by nlinarith)
      have hpack : (efPackAtOne (packPFormRev pref.reverse) x).length = 5 := by simp [efPackAtOne]
      have ih := efCompileEraseLoop_length_le rawCfg (pref ++ [x]) rest
      dsimp only [x, d] at hproj hpack ih
      simp only [efCompileEraseLoop, List.length_append, List.length_cons]
      rw [hpack]
      have hmul : (rest.length + 1) * (3 * rawCfg.length + 5) =
          3 * rawCfg.length + 5 + rest.length * (3 * rawCfg.length + 5) := by
        rw [Nat.succ_mul]; omega
      omega

private theorem efCompileEraseLoop_spec (hyps : List PForm) (nv W : Nat) (rawCfg : List PForm)
    (hW : (rawCfg.map PForm.formSize).sum ≤ W) :
    ∀ (todo used : List Nat), (used ++ todo).Nodup →
      (∀ i ∈ used ++ todo, i < rawCfg.length) →
      let pref := used.map (fun i => rawCfg.getD i .bot)
      let res := (used ++ todo).map (fun i => rawCfg.getD i .bot)
      efBBValid hyps ([packPFormRev rawCfg.reverse, packPFormRev pref.reverse], nv)
        (efCompileEraseLoop rawCfg pref todo) = true ∧
      efBBRunState ([packPFormRev rawCfg.reverse, packPFormRev pref.reverse], nv)
        (efCompileEraseLoop rawCfg pref todo) =
          ([packPFormRev rawCfg.reverse, packPFormRev res.reverse], nv) ∧
      ∀ m ∈ efBBTrace ([packPFormRev rawCfg.reverse, packPFormRev pref.reverse], nv)
        (efCompileEraseLoop rawCfg pref todo),
        m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 14 * W + 17
  | [], used, hnd, hbd => by
      simp only [List.append_nil, efCompileEraseLoop, efBBValid, efBBRunState, efBBTrace,
        List.mem_singleton]
      refine ⟨trivial, trivial, fun m hm => ?_⟩
      subst hm
      refine ⟨by simp, fun ψ hψ => ?_⟩
      have hhold : (packPFormRev rawCfg.reverse).formSize ≤ 6 * W + 3 :=
        Nat.le_trans (packPFormConj_formSize_le rawCfg) (by omega)
      have hndU : used.Nodup := by simpa using hnd
      have hbdU : ∀ i ∈ used, i < rawCfg.length := by simpa using hbd
      have hprefSum : ((used.map (fun i => rawCfg.getD i .bot)).map PForm.formSize).sum ≤ W :=
        Nat.le_trans (nodup_idx_map_sum_le .bot PForm.formSize rawCfg used hndU hbdU) hW
      have hprefSz : (packPFormRev (used.map (fun i => rawCfg.getD i .bot)).reverse).formSize ≤
          6 * W + 3 :=
        Nat.le_trans (packPFormConj_formSize_le (used.map (fun i => rawCfg.getD i .bot)))
          (by omega)
      rcases List.mem_cons.mp hψ with rfl | h1
      · omega
      · obtain rfl := List.mem_singleton.mp h1; omega
  | idx :: rest, used, hnd, hbd => by
      dsimp only
      let pref := used.map (fun i => rawCfg.getD i .bot)
      let hold := packPFormRev rawCfg.reverse
      let acc := packPFormRev pref.reverse
      let x := rawCfg.getD idx .bot
      let d := rawCfg.length - 1 - idx
      have hidx : idx < rawCfg.length := hbd idx (by simp)
      have hd : d < rawCfg.reverse.length := by rw [List.length_reverse]; dsimp only [d]; omega
      have hxRev : rawCfg.reverse[d]'hd = x := by
        rw [List.getElem_reverse]
        have hsub : rawCfg.length - 1 - d = idx := by dsimp only [d]; omega
        simp only [hsub, x]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        rfl
      have hhold : hold.formSize ≤ 6 * W + 3 :=
        Nat.le_trans (packPFormConj_formSize_le rawCfg) (by omega)
      have hndU : used.Nodup := (List.nodup_append.mp hnd).1
      have hbdU : ∀ i ∈ used, i < rawCfg.length := fun i hi => hbd i (List.mem_append_left _ hi)
      have hprefSum : (pref.map PForm.formSize).sum ≤ W :=
        Nat.le_trans (nodup_idx_map_sum_le .bot PForm.formSize rawCfg used hndU hbdU) hW
      have hacc : acc.formSize ≤ 6 * W + 3 :=
        Nat.le_trans (packPFormConj_formSize_le pref) (by omega)
      have hxMem : x ∈ rawCfg := by
        rw [← hxRev]; exact List.mem_reverse.mp (List.getElem_mem hd)
      have hxW : x.formSize ≤ W := Nat.le_trans (pform_mem_le_sum_formSize rawCfg hxMem) hW
      let p : List PForm := [hold, acc]
      have hpB : ∀ φ ∈ p, φ.formSize ≤ 6 * W + 3 := by
        intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | h1
        · exact hhold
        · obtain rfl := List.mem_singleton.mp h1; exact hacc
      have hproj := efProjectAtZero_spec hyps nv (6 * W + 3) rawCfg.reverse d hd p rfl hpB hhold
      rw [hxRev] at hproj
      have hpack := efPackAtOne_spec hyps nv hold acc x
      have haccNext : acc.and x = packPFormRev (pref ++ [x]).reverse := by
        simp [acc, packPFormRev]
      have hndNext : ((used ++ [idx]) ++ rest).Nodup := by
        simpa [List.append_assoc] using hnd
      have hbdNext : ∀ i ∈ (used ++ [idx]) ++ rest, i < rawCfg.length := by
        simpa [List.append_assoc] using hbd
      have hprefNext : (used ++ [idx]).map (fun i => rawCfg.getD i .bot) = pref ++ [x] := by
        simp [pref, x]
      have hresEq : ((used ++ [idx]) ++ rest).map (fun i => rawCfg.getD i .bot) =
          (used ++ idx :: rest).map (fun i => rawCfg.getD i .bot) := by
        simp [List.append_assoc]
      have ih := efCompileEraseLoop_spec hyps nv W rawCfg hW rest (used ++ [idx]) hndNext hbdNext
      rw [hprefNext, hresEq] at ih
      let sProj := efProjectAtZero 2 rawCfg.reverse d
      let sPack := efPackAtOne acc x
      let sTail := efCompileEraseLoop rawCfg (pref ++ [x]) rest
      have hprojLen : p.length = 2 := rfl
      dsimp only [p] at hproj
      rw [hprojLen] at hproj
      have hrun1 : efBBRunState ([hold, acc], nv) sProj = ([hold, acc, x], nv) := hproj.2.1
      have hrun2 : efBBRunState ([hold, acc, x], nv) sPack = ([hold, packPFormRev (pref ++ [x]).reverse], nv) := by
        rw [hpack.2.1, haccNext]
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · change efBBValid hyps ([hold, acc], nv) ((sProj ++ sPack) ++ sTail) = true
        simp only [efBBValid_append, efBBRunState_append]
        rw [hproj.1, hrun1, hpack.1, hrun2, ih.1]
        rfl
      · change efBBRunState ([hold, acc], nv) ((sProj ++ sPack) ++ sTail) = _
        rw [efBBRunState_append, efBBRunState_append, hrun1, hrun2, ih.2.1]
      change m ∈ efBBTrace ([hold, acc], nv) ((sProj ++ sPack) ++ sTail) at hm
      rcases mem_efBBTrace_append ([hold, acc], nv) (sProj ++ sPack) sTail hm with h12 | h3
      · rcases mem_efBBTrace_append ([hold, acc], nv) sProj sPack h12 with h1 | h2
        · have hb := hproj.2.2 m h1
          exact ⟨by omega, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) (by omega)⟩
        · rw [hrun1] at h2
          have hb := hpack.2.2 m h2
          refine ⟨hb.1, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) ?_⟩
          exact max_le (by omega) (by omega)
      · rw [efBBRunState_append, hrun1, hrun2] at h3
        exact ih.2.2 m h3

/-- Compile a single `EFBBStep` over packed state `([packPFormRev rawCfg.reverse], nv)` into
`([packPFormRev (s.nextState (rawCfg, nv)).1.reverse], (s.nextState (rawCfg, nv)).2)` using
`≤ 5` blackboard slots. -/
def compileEFStepPacked (rawCfg : List PForm) (nv : Nat) : EFBBStep → List EFBBStep
  | .mp i j concl =>
      let acc := packPFormRev rawCfg.reverse
      let di := rawCfg.length - 1 - i
      let dj := rawCfg.length - 1 - j
      efProjectAtZero 1 rawCfg.reverse di ++
      efProjectAtZero 2 rawCfg.reverse dj ++
      [.mp 1 2 concl, .erase [0, 3]] ++
      efPackStep acc concl
  | .erase keep =>
      efPushTopAtOne ++
      efCompileEraseLoop rawCfg [] keep ++
      [.erase [1]]
  | s =>
      [s] ++ efPackStep (packPFormRev rawCfg.reverse) (s.outFormula nv)

private theorem efPackStep_length (acc x : PForm) : (efPackStep acc x).length = 4 := rfl

private theorem compileEFStepPacked_length_le (rawCfg : List PForm) (nv T : Nat)
    (hlen : rawCfg.length ≤ T) (s : EFBBStep) :
    (∀ keep, s = .erase keep → keep.length ≤ T) →
    (compileEFStepPacked rawCfg nv s).length ≤ 3 * T ^ 2 + 6 * T + 8 := by
  intro hkeep
  cases s with
  | mp i j concl =>
      have h1 : (efProjectAtZero 1 rawCfg.reverse (rawCfg.length - 1 - i)).length ≤ 3 * T := by
        by_cases hl : rawCfg.length = 0
        · have hr : rawCfg.reverse = [] := by rw [← List.length_eq_zero_iff, List.length_reverse, hl]
          rw [hr]; simp [efProjectAtZero]
        · have h := efProjectAtZero_length_le 1 rawCfg.reverse (rawCfg.length - 1 - i)
          have hd : rawCfg.length - 1 - i + 1 ≤ T := by omega
          exact Nat.le_trans h (by nlinarith)
      have h2 : (efProjectAtZero 2 rawCfg.reverse (rawCfg.length - 1 - j)).length ≤ 3 * T := by
        by_cases hl : rawCfg.length = 0
        · have hr : rawCfg.reverse = [] := by rw [← List.length_eq_zero_iff, List.length_reverse, hl]
          rw [hr]; simp [efProjectAtZero]
        · have h := efProjectAtZero_length_le 2 rawCfg.reverse (rawCfg.length - 1 - j)
          have hd : rawCfg.length - 1 - j + 1 ≤ T := by omega
          exact Nat.le_trans h (by nlinarith)
      have hp : (efPackStep (packPFormRev rawCfg.reverse) concl).length = 4 := by simp [efPackStep]
      simp only [compileEFStepPacked, List.length_append, List.length_cons, List.length_nil]
      rw [hp, Nat.pow_two]
      nlinarith
  | erase keep =>
      have hk : keep.length ≤ T := hkeep keep rfl
      have hl : (efCompileEraseLoop rawCfg [] keep).length ≤ keep.length * (3 * rawCfg.length + 5) :=
        efCompileEraseLoop_length_le rawCfg [] keep
      have hpush : efPushTopAtOne.length = 7 := by simp [efPushTopAtOne]
      have hmul : keep.length * (3 * rawCfg.length + 5) ≤ T * (3 * T + 5) :=
        Nat.mul_le_mul hk (by omega)
      simp only [compileEFStepPacked, List.length_append, List.length_cons, List.length_nil]
      rw [hpush, Nat.pow_two]
      nlinarith
  | hyp _ | ext _ | axK _ _ | axS _ _ _ | axDN _ | axAndI _ _ | axAndEL _ _ | axAndER _ _ =>
      simp only [compileEFStepPacked, List.length_append, List.length_cons, List.length_nil]
      rw [efPackStep_length, Nat.pow_two]
      nlinarith

private theorem efBBStep_nextState_length_le (hyps : List PForm) (rawCfg : List PForm) (nv : Nat)
    (s : EFBBStep) (hv : s.isValid hyps (rawCfg, nv) = true) :
    (s.nextState (rawCfg, nv)).1.length ≤ rawCfg.length + 1 := by
  cases s with
  | erase keep =>
      simp only [EFBBStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      have hlen := nodup_idx_length_le .bot rawCfg keep hv.1 hv.2
      simp only [EFBBStep.nextState, List.length_map]
      omega
  | ext _ | hyp _ | axK _ _ | axS _ _ _ | axDN _ | axAndI _ _ | axAndEL _ _ | axAndER _ _
  | mp _ _ _ =>
      simp [EFBBStep.nextState]

private theorem compileEFSimpleStep_spec (hyps : List PForm) (nv W : Nat) (rawCfg : List PForm)
    (s : EFBBStep)
    (h1 : ∀ i j c, s ≠ .mp i j c) (h2 : ∀ keep, s ≠ .erase keep) (h3 : ∀ D, s ≠ .ext D)
    (hs : s.isValid hyps (rawCfg, nv) = true)
    (hW1 : (rawCfg.map PForm.formSize).sum ≤ W)
    (hW2 : (((s.nextState (rawCfg, nv)).1).map PForm.formSize).sum ≤ W) :
    efBBValid hyps ([packPFormRev rawCfg.reverse], nv) (compileEFStepPacked rawCfg nv s) = true ∧
    efBBRunState ([packPFormRev rawCfg.reverse], nv) (compileEFStepPacked rawCfg nv s) =
      ([packPFormRev (s.nextState (rawCfg, nv)).1.reverse], (s.nextState (rawCfg, nv)).2) ∧
    ∀ m ∈ efBBTrace ([packPFormRev rawCfg.reverse], nv) (compileEFStepPacked rawCfg nv s),
      m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 14 * W + 17 := by
  have hacc : (packPFormRev rawCfg.reverse).formSize ≤ 6 * W + 3 :=
    Nat.le_trans (packPFormConj_formSize_le rawCfg) (by omega)
  have hshape : s.isValid hyps ([packPFormRev rawCfg.reverse], nv) = s.isValid hyps (rawCfg, nv) ∧
      s.nextState (rawCfg, nv) = (rawCfg ++ [s.outFormula nv], nv) ∧
      s.nextState ([packPFormRev rawCfg.reverse], nv) =
        ([packPFormRev rawCfg.reverse, s.outFormula nv], nv) ∧
      compileEFStepPacked rawCfg nv s =
        [s] ++ efPackStep (packPFormRev rawCfg.reverse) (s.outFormula nv) := by
    cases s with
    | mp i j c => exact absurd rfl (h1 i j c)
    | erase keep => exact absurd rfl (h2 keep)
    | ext D => exact absurd rfl (h3 D)
    | hyp _ | axK _ _ | axS _ _ _ | axDN _ | axAndI _ _ | axAndEL _ _ | axAndER _ _ =>
        exact ⟨rfl, rfl, rfl, rfl⟩
  rcases hshape with ⟨hvalEq, hrawNext, haccNext, hcompEq⟩
  have hs1 : s.isValid hyps ([packPFormRev rawCfg.reverse], nv) = true := hvalEq.symm ▸ hs
  have hxW : (s.outFormula nv).formSize ≤ W := by
    have hmem : s.outFormula nv ∈ (s.nextState (rawCfg, nv)).1 := by
      rw [hrawNext]; simp
    exact Nat.le_trans (pform_mem_le_sum_formSize _ hmem) hW2
  have hpack := efPackStep_spec hyps nv (packPFormRev rawCfg.reverse) (s.outFormula nv)
  have hrunS : efBBRunState ([packPFormRev rawCfg.reverse], nv) [s] =
      ([packPFormRev rawCfg.reverse, s.outFormula nv], nv) := by
    simp [efBBRunState, haccNext]
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · rw [hcompEq, efBBValid_append]
    have hv1 : efBBValid hyps ([packPFormRev rawCfg.reverse], nv) [s] = true := by
      simp only [efBBValid, hs1, Bool.and_true]
    rw [hv1, hrunS, Bool.true_and, hpack.1]
  · rw [hcompEq, efBBRunState_append, hrunS, hpack.2.1, hrawNext]
    simp [packPFormRev]
  rw [hcompEq] at hm
  rcases mem_efBBTrace_append ([packPFormRev rawCfg.reverse], nv) [s]
      (efPackStep (packPFormRev rawCfg.reverse) (s.outFormula nv)) hm with ha | hb
  · simp only [efBBTrace, haccNext, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨by simp, fun ψ hψ => ?_⟩
      obtain rfl := List.mem_singleton.mp hψ; omega
    · refine ⟨by simp, fun ψ hψ => ?_⟩
      rcases List.mem_cons.mp hψ with rfl | h1'
      · omega
      · obtain rfl := List.mem_singleton.mp h1'; exact Nat.le_trans hxW (by omega)
  · rw [hrunS] at hb
    have hpb := hpack.2.2 m hb
    exact ⟨hpb.1, fun ψ hψ => Nat.le_trans (hpb.2 ψ hψ) (by omega)⟩

private theorem compileEFStepPacked_spec (hyps : List PForm) (nv W : Nat) (rawCfg : List PForm)
    (s : EFBBStep) (hs : s.isValid hyps (rawCfg, nv) = true)
    (hW1 : (rawCfg.map PForm.formSize).sum ≤ W)
    (hW2 : (((s.nextState (rawCfg, nv)).1).map PForm.formSize).sum ≤ W) :
    efBBValid hyps ([packPFormRev rawCfg.reverse], nv) (compileEFStepPacked rawCfg nv s) = true ∧
    efBBRunState ([packPFormRev rawCfg.reverse], nv) (compileEFStepPacked rawCfg nv s) =
      ([packPFormRev (s.nextState (rawCfg, nv)).1.reverse], (s.nextState (rawCfg, nv)).2) ∧
    ∀ m ∈ efBBTrace ([packPFormRev rawCfg.reverse], nv) (compileEFStepPacked rawCfg nv s),
      m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 14 * W + 17 := by
  let acc := packPFormRev rawCfg.reverse
  have hacc : acc.formSize ≤ 6 * W + 3 :=
    Nat.le_trans (packPFormConj_formSize_le rawCfg) (by omega)
  cases s with
  | mp i j concl =>
      dsimp only [EFBBStep.isValid] at hs
      rcases hi : rawCfg[i]? with _ | fi
      · simp [hi] at hs
      · rcases hj : rawCfg[j]? with _ | fj
        · simp [hi, hj] at hs
        · cases fi with
          | imp ant c =>
              simp only [hi, hj, decide_eq_true_eq] at hs
              rcases hs with ⟨rfl, rfl⟩
              obtain ⟨hiLt, hfiEq⟩ := List.getElem_of_getElem? hi
              obtain ⟨hjLt, hfjEq⟩ := List.getElem_of_getElem? hj
              let di := rawCfg.length - 1 - i
              let dj := rawCfg.length - 1 - j
              have hdi : di < rawCfg.reverse.length := by rw [List.length_reverse]; dsimp only [di]; omega
              have hdj : dj < rawCfg.reverse.length := by rw [List.length_reverse]; dsimp only [dj]; omega
              have hrevI : rawCfg.reverse[di]'hdi = ant.imp c := by
                rw [List.getElem_reverse]
                have hsub : rawCfg.length - 1 - di = i := by dsimp only [di]; omega
                simp only [hsub]
                exact hfiEq
              have hrevJ : rawCfg.reverse[dj]'hdj = ant := by
                rw [List.getElem_reverse]
                have hsub : rawCfg.length - 1 - dj = j := by dsimp only [dj]; omega
                simp only [hsub]
                exact hfjEq
              have hfiW : (ant.imp c).formSize ≤ W :=
                Nat.le_trans (pform_mem_le_sum_formSize rawCfg (List.mem_of_getElem? hi)) hW1
              have hfjW : ant.formSize ≤ W :=
                Nat.le_trans (pform_mem_le_sum_formSize rawCfg (List.mem_of_getElem? hj)) hW1
              have hcW : c.formSize ≤ W := by
                simp only [PForm.formSize] at hfiW; omega
              have hp1B : ∀ φ ∈ [acc], φ.formSize ≤ 6 * W + 3 := by
                intro φ hφ; obtain rfl := List.mem_singleton.mp hφ; exact hacc
              have hproj1 := efProjectAtZero_spec hyps nv (6 * W + 3) rawCfg.reverse di hdi [acc]
                rfl hp1B hacc
              have hlen1 : ([acc] : List PForm).length = 1 := rfl
              rw [hlen1, hrevI] at hproj1
              have hp2B : ∀ φ ∈ [acc, ant.imp c], φ.formSize ≤ 6 * W + 3 := by
                intro φ hφ
                rcases List.mem_cons.mp hφ with rfl | h1
                · exact hacc
                · obtain rfl := List.mem_singleton.mp h1; omega
              have hproj2 := efProjectAtZero_spec hyps nv (6 * W + 3) rawCfg.reverse dj hdj
                [acc, ant.imp c] rfl hp2B hacc
              have hlen2 : ([acc, ant.imp c] : List PForm).length = 2 := rfl
              rw [hlen2, hrevJ] at hproj2
              have hmidV : efBBValid hyps ([acc, ant.imp c, ant], nv)
                  [.mp 1 2 c, .erase [0, 3]] = true := by
                simp [efBBValid, EFBBStep.isValid, EFBBStep.nextState, EFBBStep.outFormula]
              have hmidR : efBBRunState ([acc, ant.imp c, ant], nv)
                  [.mp 1 2 c, .erase [0, 3]] = ([acc, c], nv) := rfl
              have hpack := efPackStep_spec hyps nv acc c
              have hnextCfg : ((EFBBStep.mp i j c).nextState (rawCfg, nv)) = (rawCfg ++ [c], nv) := by
                simp [EFBBStep.nextState, EFBBStep.outFormula]
              have hresEq : acc.and c = packPFormRev (rawCfg ++ [c]).reverse := by
                simp [acc, packPFormRev]
              have h12eq : ([acc] ++ [ant.imp c] : List PForm) = [acc, ant.imp c] := rfl
              have h123eq : ([acc, ant.imp c] ++ [ant] : List PForm) = [acc, ant.imp c, ant] := rfl
              refine ⟨?_, ?_, fun m hm => ?_⟩
              · change efBBValid hyps ([acc], nv)
                    (efProjectAtZero 1 rawCfg.reverse di ++ efProjectAtZero 2 rawCfg.reverse dj ++
                      [.mp 1 2 c, .erase [0, 3]] ++ efPackStep acc c) = true
                simp only [efBBValid_append, efBBRunState_append]
                rw [hproj1.1, hproj1.2.1, h12eq, hproj2.1, hproj2.2.1, h123eq, hmidV, hmidR, hpack.1]
                rfl
              · change efBBRunState ([acc], nv)
                    (efProjectAtZero 1 rawCfg.reverse di ++ efProjectAtZero 2 rawCfg.reverse dj ++
                      [.mp 1 2 c, .erase [0, 3]] ++ efPackStep acc c) = _
                simp only [efBBRunState_append]
                rw [hnextCfg, hproj1.2.1, h12eq, hproj2.2.1, h123eq, hmidR, hpack.2.1, hresEq]
              dsimp only [compileEFStepPacked] at hm
              rcases mem_efBBTrace_append ([acc], nv)
                  (efProjectAtZero 1 rawCfg.reverse di ++ efProjectAtZero 2 rawCfg.reverse dj ++
                    [.mp 1 2 c, .erase [0, 3]])
                  (efPackStep acc c) hm with h123 | h4
              · rcases mem_efBBTrace_append ([acc], nv)
                    (efProjectAtZero 1 rawCfg.reverse di ++ efProjectAtZero 2 rawCfg.reverse dj)
                    [.mp 1 2 c, .erase [0, 3]] h123 with h12 | h3
                · rcases mem_efBBTrace_append ([acc], nv) (efProjectAtZero 1 rawCfg.reverse di)
                      (efProjectAtZero 2 rawCfg.reverse dj) h12 with h1 | h2
                  · have hb := hproj1.2.2 m h1
                    exact ⟨by omega, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) (by omega)⟩
                  · rw [hproj1.2.1, h12eq] at h2
                    have hb := hproj2.2.2 m h2
                    exact ⟨by omega, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) (by omega)⟩
                · rw [efBBRunState_append, hproj1.2.1, h12eq, hproj2.2.1, h123eq] at h3
                  simp only [efBBTrace, EFBBStep.nextState, EFBBStep.outFormula, List.cons_append,
                    List.nil_append, List.map_cons, List.map_nil, List.getD_cons_zero,
                    List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at h3
                  rcases h3 with rfl | rfl | rfl <;>
                    (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
                     simp only [bbListForall]; repeat' apply And.intro
                     all_goals first | exact True.intro | omega)
              · rw [efBBRunState_append, efBBRunState_append, hproj1.2.1, h12eq, hproj2.2.1,
                  h123eq, hmidR] at h4
                have hb := hpack.2.2 m h4
                exact ⟨hb.1, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) (by omega)⟩
          | var _ | bot => simp [hi, hj] at hs
  | erase keep =>
      simp only [EFBBStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      have hpush := efPushTopAtOne_spec hyps nv (6 * W + 3) acc hacc
      have hloop := efCompileEraseLoop_spec hyps nv W rawCfg hW1 keep []
        (by simpa using hs.1) (by simpa using hs.2)
      dsimp only [List.nil_append] at hloop
      simp only [List.map_nil, List.reverse_nil, packPFormRev] at hloop
      have hnextCfg : ((EFBBStep.erase keep).nextState (rawCfg, nv)) =
          (keep.map (fun i => rawCfg.getD i .bot), nv) := rfl
      let res := keep.map (fun i => rawCfg.getD i .bot)
      have herEnd : (EFBBStep.erase [1]).isValid hyps ([acc, packPFormRev res.reverse], nv) = true ∧
          (EFBBStep.erase [1]).nextState ([acc, packPFormRev res.reverse], nv) =
            ([packPFormRev res.reverse], nv) :=
        ⟨by simp [EFBBStep.isValid], rfl⟩
      have hresW : (packPFormRev res.reverse).formSize ≤ 6 * W + 3 :=
        Nat.le_trans (packPFormConj_formSize_le res) (by have hsum : (res.map PForm.formSize).sum ≤ W := hW2; omega)
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · change efBBValid hyps ([acc], nv)
            (efPushTopAtOne ++ efCompileEraseLoop rawCfg [] keep ++ [.erase [1]]) = true
        simp only [efBBValid_append, efBBRunState_append]
        rw [hpush.1, hpush.2.1, hloop.1, hloop.2.1]
        simp [efBBValid, EFBBStep.isValid]
      · change efBBRunState ([acc], nv)
            (efPushTopAtOne ++ efCompileEraseLoop rawCfg [] keep ++ [.erase [1]]) = _
        simp only [efBBRunState_append]
        rw [hnextCfg, hpush.2.1, hloop.2.1]
        exact herEnd.2
      dsimp only [compileEFStepPacked] at hm
      rcases mem_efBBTrace_append ([acc], nv) (efPushTopAtOne ++ efCompileEraseLoop rawCfg [] keep)
          [.erase [1]] hm with h12 | h3
      · rcases mem_efBBTrace_append ([acc], nv) efPushTopAtOne (efCompileEraseLoop rawCfg [] keep) h12 with
          h1 | h2
        · have hb := hpush.2.2 m h1
          exact ⟨by omega, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) (by omega)⟩
        · rw [hpush.2.1] at h2; exact hloop.2.2 m h2
      · rw [efBBRunState_append, hpush.2.1, hloop.2.1] at h3
        simp only [efBBTrace, EFBBStep.nextState, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at h3
        dsimp only [acc] at hacc
        dsimp only [res] at hresW
        rcases h3 with rfl | rfl <;>
          (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
           simp only [bbListForall]; repeat' apply And.intro
           all_goals first | exact True.intro | omega)
  | ext D =>
      have hs1 : (EFBBStep.ext D).isValid hyps ([acc], nv) = true := hs
      have hxW : ((PForm.var nv).iff D).formSize ≤ W := by
        have hmem : (PForm.var nv).iff D ∈ ((EFBBStep.ext D).nextState (rawCfg, nv)).1 := by
          simp [EFBBStep.nextState]
        exact Nat.le_trans (pform_mem_le_sum_formSize _ hmem) hW2
      have hpack := efPackStep_spec hyps (nv + 1) acc ((PForm.var nv).iff D)
      have hnext1 : ([acc], nv).1 ++ [(PForm.var nv).iff D] = [acc, (PForm.var nv).iff D] := rfl
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · change efBBValid hyps ([acc], nv) ([EFBBStep.ext D] ++ efPackStep acc ((EFBBStep.ext D).outFormula nv)) = true
        dsimp only [EFBBStep.outFormula]
        rw [efBBValid_append]
        have hv1 : efBBValid hyps ([acc], nv) [EFBBStep.ext D] = true := by
          simp [efBBValid, hs1]
        have hr1 : efBBRunState ([acc], nv) [EFBBStep.ext D] = ([acc, (PForm.var nv).iff D], nv + 1) := rfl
        rw [hv1, hr1, Bool.true_and, hpack.1]
      · change efBBRunState ([acc], nv) ([EFBBStep.ext D] ++ efPackStep acc ((EFBBStep.ext D).outFormula nv)) = _
        dsimp only [EFBBStep.outFormula]
        rw [efBBRunState_append]
        have hr1 : efBBRunState ([acc], nv) [EFBBStep.ext D] = ([acc, (PForm.var nv).iff D], nv + 1) := rfl
        rw [hr1, hpack.2.1]
        simp [EFBBStep.nextState, acc, packPFormRev]
      dsimp only [compileEFStepPacked] at hm
      rcases mem_efBBTrace_append ([acc], nv) [EFBBStep.ext D]
          (efPackStep acc ((EFBBStep.ext D).outFormula nv)) hm with h1 | h2
      · simp only [efBBTrace, EFBBStep.nextState, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · refine ⟨by simp, fun ψ hψ => ?_⟩
          obtain rfl := List.mem_singleton.mp hψ; omega
        · refine ⟨by simp, fun ψ hψ => ?_⟩
          rcases List.mem_cons.mp hψ with rfl | h1'
          · omega
          · obtain rfl := List.mem_singleton.mp h1'; exact Nat.le_trans hxW (by omega)
      · dsimp only [efBBRunState, EFBBStep.nextState, EFBBStep.outFormula] at h2
        have hb := hpack.2.2 m h2
        exact ⟨hb.1, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) (by omega)⟩
  | hyp φ | axK _ _ | axS _ _ _ | axDN _ | axAndI _ _ | axAndEL _ _ | axAndER _ _ =>
      exact compileEFSimpleStep_spec hyps nv W rawCfg _
        (fun _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        hs hW1 hW2

/-- Sequential compiler for arbitrary `List EFBBStep` traces maintaining single-slot
`[packPFormRev rawCfg.reverse]` invariants with peak slot usage `≤ 5`. -/
def compileEFStepsAux (rawCfg : List PForm) (nv : Nat) : List EFBBStep → List EFBBStep
  | [] => []
  | s :: ss =>
      let nextSt := s.nextState (rawCfg, nv)
      compileEFStepPacked rawCfg nv s ++ compileEFStepsAux nextSt.1 nextSt.2 ss

private theorem compileEFStepsAux_length_le (hyps : List PForm) (T : Nat) :
    ∀ (ss : List EFBBStep) (rawCfg : List PForm) (nv : Nat),
      efBBValid hyps (rawCfg, nv) ss = true →
      rawCfg.length + ss.length ≤ T →
      (compileEFStepsAux rawCfg nv ss).length ≤ ss.length * (3 * T ^ 2 + 6 * T + 8)
  | [], _, _, _, _ => Nat.zero_le _
  | s :: ss, rawCfg, nv, hv, hbd => by
      simp only [efBBValid, Bool.and_eq_true] at hv
      have hkeep : ∀ keep, s = .erase keep → keep.length ≤ T := by
        intro keep hEq
        subst hEq
        have hs' := hv.1
        simp only [EFBBStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs'
        have hk := nodup_idx_length_le .bot rawCfg keep hs'.1 hs'.2
        simp only [List.length_cons] at hbd
        omega
      have hrawT : rawCfg.length ≤ T := by simp only [List.length_cons] at hbd; omega
      have hhead := compileEFStepPacked_length_le rawCfg nv T hrawT s hkeep
      have hnextLen := efBBStep_nextState_length_le hyps rawCfg nv s hv.1
      rcases hns : s.nextState (rawCfg, nv) with ⟨cfg', nv'⟩
      rw [hns] at hnextLen
      dsimp only at hnextLen
      have hnextBd : cfg'.length + ss.length ≤ T := by
        simp only [List.length_cons] at hbd; omega
      have ih := compileEFStepsAux_length_le hyps T ss cfg' nv' (hns ▸ hv.2) hnextBd
      simp only [compileEFStepsAux, hns, List.length_append, List.length_cons]
      have hmul : (ss.length + 1) * (3 * T ^ 2 + 6 * T + 8) =
          (3 * T ^ 2 + 6 * T + 8) + ss.length * (3 * T ^ 2 + 6 * T + 8) := by
        rw [Nat.succ_mul]; omega
      omega

private theorem compileEFStepsAux_spec (hyps : List PForm) (W : Nat) :
    ∀ (ss : List EFBBStep) (rawCfg : List PForm) (nv : Nat),
      efBBValid hyps (rawCfg, nv) ss = true →
      (∀ m ∈ efBBTrace (rawCfg, nv) ss, (m.map PForm.formSize).sum ≤ W) →
      efBBValid hyps ([packPFormRev rawCfg.reverse], nv) (compileEFStepsAux rawCfg nv ss) = true ∧
      efBBRunState ([packPFormRev rawCfg.reverse], nv) (compileEFStepsAux rawCfg nv ss) =
        ([packPFormRev (efBBRunState (rawCfg, nv) ss).1.reverse],
          (efBBRunState (rawCfg, nv) ss).2) ∧
      ∀ m ∈ efBBTrace ([packPFormRev rawCfg.reverse], nv) (compileEFStepsAux rawCfg nv ss),
        m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 14 * W + 17
  | [], rawCfg, nv, _, htr => by
      simp only [compileEFStepsAux, efBBValid, efBBRunState, efBBTrace, List.mem_singleton]
      refine ⟨trivial, trivial, fun m hm => ?_⟩
      subst hm
      have hW1 : (rawCfg.map PForm.formSize).sum ≤ W := htr rawCfg List.mem_cons_self
      have hacc : (packPFormRev rawCfg.reverse).formSize ≤ 6 * W + 3 :=
        Nat.le_trans (packPFormConj_formSize_le rawCfg) (by omega)
      refine ⟨by simp, fun ψ hψ => ?_⟩
      obtain rfl := List.mem_singleton.mp hψ; omega
  | s :: ss, rawCfg, nv, hv, htr => by
      simp only [efBBValid, Bool.and_eq_true] at hv
      have hW1 : (rawCfg.map PForm.formSize).sum ≤ W := htr rawCfg List.mem_cons_self
      have hW2 : (((s.nextState (rawCfg, nv)).1).map PForm.formSize).sum ≤ W :=
        htr _ (List.mem_cons_of_mem _ (by cases ss <;> simp [efBBTrace]))
      have hstep := compileEFStepPacked_spec hyps nv W rawCfg s hv.1 hW1 hW2
      have htrTail : ∀ m ∈ efBBTrace (s.nextState (rawCfg, nv)) ss,
          (m.map PForm.formSize).sum ≤ W :=
        fun m hm => htr m (List.mem_cons_of_mem _ hm)
      have ih := compileEFStepsAux_spec hyps W ss (s.nextState (rawCfg, nv)).1
        (s.nextState (rawCfg, nv)).2 hv.2 htrTail
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · dsimp only [compileEFStepsAux]
        rw [efBBValid_append, hstep.1, hstep.2.1, ih.1]
        rfl
      · dsimp only [compileEFStepsAux]
        have hr : efBBRunState (rawCfg, nv) (s :: ss) = efBBRunState (s.nextState (rawCfg, nv)) ss := rfl
        rw [hr, efBBRunState_append, hstep.2.1, ih.2.1]
      dsimp only [compileEFStepsAux] at hm
      rcases mem_efBBTrace_append ([packPFormRev rawCfg.reverse], nv)
          (compileEFStepPacked rawCfg nv s)
          (compileEFStepsAux (s.nextState (rawCfg, nv)).1 (s.nextState (rawCfg, nv)).2 ss)
          hm with ha | hb
      · exact hstep.2.2 m ha
      · rw [hstep.2.1] at hb; exact ih.2.2 m hb

private def findPFormIdx (goal : PForm) : List PForm → Nat
  | [] => 0
  | x :: xs => if x = goal then 0 else findPFormIdx goal xs + 1

private theorem findPFormIdx_spec (goal : PForm) :
    ∀ xs : List PForm, goal ∈ xs →
      ∃ hk : findPFormIdx goal xs < xs.length, xs[findPFormIdx goal xs]'hk = goal
  | [], h => nomatch h
  | x :: xs, h => by
      dsimp only [findPFormIdx]
      split
      · case isTrue hEq => exact ⟨Nat.zero_lt_succ _, hEq⟩
      · case isFalse hNe =>
          have hmem : goal ∈ xs := by
            rcases List.mem_cons.mp h with rfl | htail
            · exact absurd rfl hNe
            · exact htail
          obtain ⟨hk, hval⟩ := findPFormIdx_spec goal xs hmem
          exact ⟨Nat.succ_lt_succ hk, hval⟩

/-- **Constant (`≤ 5`) Formula-Space Extended Frege Simulation
(`ef_constant_formula_space_simulation`, `100%` choice-free `[propext, Quot.sound]`):**
Every `EFBlackboardDeriv hyps goal` of step count `T = π.stepTime` and raw total symbol space
`W = π.rawTotalSymbolSpace` (with arbitrary formula space and arbitrary `.ext` / `.erase` steps)
compiles to an `EFBlackboardDeriv hyps goal` with:
- `b.formulaSpace ≤ b.slotFormulaSpace ≤ 5`,
- `b.stepTime ≤ 3 * T ^ 3 + 6 * T ^ 2 + 11 * T + 7`, and
- `b.totalSymbolSpace ≤ 70 * W + 85` (`O(W)`). -/
def ef_constant_formula_space_simulation {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) :
    { b : EFBlackboardDeriv hyps goal //
      b.formulaSpace ≤ 5 ∧
      b.slotFormulaSpace ≤ 5 ∧
      b.stepTime ≤ 3 * π.stepTime ^ 3 + 6 * π.stepTime ^ 2 + 11 * π.stepTime + 7 ∧
      b.totalSymbolSpace ≤ 70 * π.rawTotalSymbolSpace + 85 } := by
  let W := π.rawTotalSymbolSpace
  have htrW : ∀ m ∈ efBBTrace ([], π.base) π.steps, (m.map PForm.formSize).sum ≤ W :=
    fun m hm => mem_le_bbTraceMax (bbRawTotalSymSpace PForm.formSize) hm
  let stEnd := efBBRunState ([], π.base) π.steps
  have hgoalMem : goal ∈ stEnd.1 := π.derives_goal
  let k := findPFormIdx goal stEnd.1
  have hkSpec := findPFormIdx_spec goal stEnd.1 hgoalMem
  have hk : k < stEnd.1.length := hkSpec.1
  have hgk : stEnd.1[k]'hk = goal := hkSpec.2
  let d := stEnd.1.length - 1 - k
  have hd : d < stEnd.1.reverse.length := by rw [List.length_reverse]; dsimp only [d]; omega
  have hrevGoal : stEnd.1.reverse[d]'hd = goal := by
    rw [List.getElem_reverse]
    have hsub : stEnd.1.length - 1 - d = k := by dsimp only [d]; omega
    simp only [hsub, hgk]
  have hWEnd : (stEnd.1.map PForm.formSize).sum ≤ W := htrW _ (efBBRun_mem_trace _ _)
  have haccEnd : (packPFormRev stEnd.1.reverse).formSize ≤ 6 * W + 3 :=
    Nat.le_trans (packPFormConj_formSize_le stEnd.1) (by omega)
  let sInit := efInitTop
  let sBody := compileEFStepsAux [] π.base π.steps
  let sEnd := efProjectAtZero 1 stEnd.1.reverse d ++ [.erase [1]]
  have hinit := efInitTop_spec hyps π.base
  have hbody := compileEFStepsAux_spec hyps W π.steps [] π.base π.valid htrW
  have hendProj := efProjectAtZero_spec hyps stEnd.2 (6 * W + 3) stEnd.1.reverse d hd
    [packPFormRev stEnd.1.reverse] rfl
    (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact haccEnd) haccEnd
  have hlen1 : ([packPFormRev stEnd.1.reverse] : List PForm).length = 1 := rfl
  rw [hlen1, hrevGoal] at hendProj
  have herEnd :
      (EFBBStep.erase [1]).isValid hyps ([packPFormRev stEnd.1.reverse, goal], stEnd.2) = true ∧
      (EFBBStep.erase [1]).nextState ([packPFormRev stEnd.1.reverse, goal], stEnd.2) =
        ([goal], stEnd.2) :=
    ⟨by simp [EFBBStep.isValid], rfl⟩
  have hvalEnd : efBBValid hyps ([packPFormRev stEnd.1.reverse], stEnd.2) sEnd = true := by
    dsimp only [sEnd]
    rw [efBBValid_append, hendProj.1, hendProj.2.1]
    simp [efBBValid, herEnd.1]
  have hrunEnd : efBBRunState ([packPFormRev stEnd.1.reverse], stEnd.2) sEnd = ([goal], stEnd.2) := by
    dsimp only [sEnd]
    rw [efBBRunState_append, hendProj.2.1]
    simp [efBBRunState, herEnd.2]
  let allSteps := sInit ++ sBody ++ sEnd
  have hbodySt : efBBRunState ([PForm.top], π.base) sBody =
      ([packPFormRev stEnd.1.reverse], stEnd.2) := by
    simpa [sBody, packPFormRev, stEnd] using hbody.2.1
  have hbodyVal : efBBValid hyps ([PForm.top], π.base) sBody = true := by
    simpa [sBody, packPFormRev] using hbody.1
  have hvalAll : efBBValid hyps ([], π.base) allSteps = true := by
    dsimp only [allSteps]
    rw [efBBValid_append _ _ (sInit ++ sBody) sEnd, efBBValid_append _ _ sInit sBody,
      hinit.1, hinit.2.1, hbodyVal, efBBRunState_append _ sInit sBody, hinit.2.1, hbodySt, hvalEnd]
    rfl
  have hrunAll : efBBRunState ([], π.base) allSteps = ([goal], stEnd.2) := by
    dsimp only [allSteps]
    rw [efBBRunState_append _ (sInit ++ sBody) sEnd, efBBRunState_append _ sInit sBody,
      hinit.2.1, hbodySt, hrunEnd]
  let b : EFBlackboardDeriv hyps goal :=
    { base := π.base
      hyps_lt := π.hyps_lt
      goal_lt := π.goal_lt
      steps := allSteps
      valid := hvalAll
      derives_goal := by
        dsimp only [efBBRun]
        rw [hrunAll]
        exact List.mem_singleton.mpr rfl }
  have hbound : ∀ m ∈ efBBTrace ([], π.base) allSteps,
      m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.formSize ≤ 14 * W + 17 := by
    intro m hm
    rcases mem_efBBTrace_append ([], π.base) (sInit ++ sBody) sEnd hm with h12 | h3
    · rcases mem_efBBTrace_append ([], π.base) sInit sBody h12 with h1 | h2
      · have hb := hinit.2.2 m h1
        exact ⟨hb.1, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) (by omega)⟩
      · rw [hinit.2.1] at h2
        exact hbody.2.2 m h2
    · rw [efBBRunState_append _ sInit sBody, hinit.2.1, hbodySt] at h3
      rcases mem_efBBTrace_append _ (efProjectAtZero 1 stEnd.1.reverse d) [.erase [1]] h3 with
        h3a | h3b
      · have hb := hendProj.2.2 m h3a
        exact ⟨by omega, fun ψ hψ => Nat.le_trans (hb.2 ψ hψ) (by omega)⟩
      · rw [hendProj.2.1] at h3b
        simp only [efBBTrace, EFBBStep.nextState, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
          List.mem_cons, List.not_mem_nil, or_false] at h3b
        have hgoalW : goal.formSize ≤ W := by
          have hgMem : goal ∈ stEnd.1 := hgoalMem
          exact Nat.le_trans (pform_mem_le_sum_formSize _ hgMem) hWEnd
        rcases h3b with rfl | rfl
        · refine ⟨by simp, fun ψ hψ => ?_⟩
          rcases List.mem_cons.mp hψ with rfl | h1'
          · omega
          · obtain rfl := List.mem_singleton.mp h1'; omega
        · refine ⟨by simp, fun ψ hψ => ?_⟩
          obtain rfl := List.mem_singleton.mp hψ; omega
  have hslot : b.slotFormulaSpace ≤ 5 := bbTraceMax_le List.length _ _ fun m hm => (hbound m hm).1
  have hsymRaw : b.rawTotalSymbolSpace ≤ 70 * W + 85 := by
    apply bbTraceMax_le
    intro m hm
    have hb := hbound m hm
    have hsum := list_sum_le_mul_of_mem PForm.formSize (14 * W + 17) m hb.2
    exact Nat.le_trans hsum (Nat.le_trans (Nat.mul_le_mul_right _ hb.1) (by omega))
  have htime : b.stepTime ≤ 3 * π.stepTime ^ 3 + 6 * π.stepTime ^ 2 + 11 * π.stepTime + 7 := by
    have hinitLen : sInit.length = 6 := by simp [sInit, efInitTop]
    have hbodyLen : sBody.length ≤ π.steps.length * (3 * π.steps.length ^ 2 + 6 * π.steps.length + 8) :=
      compileEFStepsAux_length_le hyps π.steps.length π.steps [] π.base π.valid (by simp)
    have hendStLen : stEnd.1.length ≤ π.steps.length := by
      have hwalk : ∀ (ss : List EFBBStep) (cfg : List PForm) (nv : Nat),
          efBBValid hyps (cfg, nv) ss = true →
          (efBBRunState (cfg, nv) ss).1.length ≤ cfg.length + ss.length := by
        intro ss
        induction ss with
        | nil => intro cfg nv _; simp [efBBRunState]
        | cons s ss ih =>
            intro cfg nv hv
            simp only [efBBValid, Bool.and_eq_true] at hv
            have h1 := efBBStep_nextState_length_le hyps cfg nv s hv.1
            rcases hns : s.nextState (cfg, nv) with ⟨cfg', nv'⟩
            have h2 := ih cfg' nv' (hns ▸ hv.2)
            rw [hns] at h1
            dsimp only at h1
            simp only [efBBRunState, hns, List.length_cons] at h2 ⊢
            omega
      simpa [stEnd] using hwalk π.steps [] π.base π.valid
    have hprojLen : (efProjectAtZero 1 stEnd.1.reverse d).length ≤ 3 * π.steps.length := by
      cases hl : stEnd.1.length with
      | zero => exact absurd (hl ▸ hk) (Nat.not_lt_zero k)
      | succ m =>
          have h := efProjectAtZero_length_le 1 stEnd.1.reverse d
          have hdt : d + 1 ≤ π.steps.length := by dsimp only [d]; omega
          exact Nat.le_trans h (by nlinarith)
    dsimp only [b, EFBlackboardDeriv.stepTime, allSteps, sEnd, EFBlackboardDeriv.stepTime]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hinitLen]
    have hmul : π.steps.length * (3 * π.steps.length ^ 2 + 6 * π.steps.length + 8) =
        3 * π.steps.length ^ 3 + 6 * π.steps.length ^ 2 + 8 * π.steps.length := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; nlinarith
    omega
  exact ⟨b, Nat.le_trans b.formulaSpace_le_slot hslot, hslot, htime,
    Nat.le_trans b.totalSymbolSpace_le_raw hsymRaw⟩

/-- **Universal `≤ 5` Formula-Space Completeness for Extended Frege (`EF`):**
1. *(Blackboard EF Collapse)* Any `EFBlackboardDeriv hyps goal` collapses to
   `formulaSpace ≤ slotFormulaSpace ≤ 5` in `O(T ^ 3)` steps and `O(W)` total symbol space.
2. *(PEF Proofs)* Any `PEFDeriv hyps goal` compiles to `EFBlackboardDeriv hyps goal` with
   `formulaSpace ≤ slotFormulaSpace ≤ 5`.
3. *(Universal Semantic Completeness)* Every semantically valid `PForm` consequence `hyps ⊨ goal`
   has an `EFBlackboardDeriv hyps goal` using `formulaSpace ≤ slotFormulaSpace ≤ 5`. -/
theorem ef_constant_formula_space_completeness :
    (∀ {hyps : List PForm} {goal : PForm} (π : EFBlackboardDeriv hyps goal),
      ∃ b : EFBlackboardDeriv hyps goal,
        b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
        b.stepTime ≤ 3 * π.stepTime ^ 3 + 6 * π.stepTime ^ 2 + 11 * π.stepTime + 7 ∧
        b.totalSymbolSpace ≤ 70 * π.rawTotalSymbolSpace + 85) ∧
    (∀ {hyps : List PForm} {goal : PForm} (π : PEFDeriv hyps goal),
      ∃ b : EFBlackboardDeriv hyps goal,
        b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 ∧
        b.stepTime ≤
          3 * (π.defs.length + π.proof.proofLines) ^ 3 +
          6 * (π.defs.length + π.proof.proofLines) ^ 2 +
          11 * (π.defs.length + π.proof.proofLines) + 7) ∧
    (∀ (hyps : List PForm) (goal : PForm),
      (∀ ρ : Nat → Bool, (∀ h ∈ hyps, h.eval ρ = true) → goal.eval ρ = true) →
      ∃ b : EFBlackboardDeriv hyps goal,
        b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5) := by
  refine ⟨fun π => ?_, fun π => ?_, fun hyps goal hsem => ?_⟩
  · obtain ⟨b, hb1, hb2, hb3, hb4⟩ := ef_constant_formula_space_simulation π
    exact ⟨b, hb1, hb2, hb3, hb4⟩
  · obtain ⟨e, heTime, _, _⟩ := pefDerivToEFBlackboard π
    obtain ⟨b, hb1, hb2, hb3, _⟩ := ef_constant_formula_space_simulation e
    have htimeMono :
        3 * e.stepTime ^ 3 + 6 * e.stepTime ^ 2 + 11 * e.stepTime + 7 ≤
        3 * (π.defs.length + π.proof.proofLines) ^ 3 +
        6 * (π.defs.length + π.proof.proofLines) ^ 2 +
        11 * (π.defs.length + π.proof.proofLines) + 7 := by
      have hp2 := Nat.pow_le_pow_left heTime 2
      have hp3 := Nat.pow_le_pow_left heTime 3
      nlinarith
    exact ⟨b, hb1, hb2, Nat.le_trans hb3 htimeMono⟩
  · obtain ⟨e, _⟩ := pefDerivToEFBlackboard (genFregeToPEFDeriv (fDerivToGenFrege (fDeriv_complete hsem)))
    obtain ⟨b, hb1, hb2, _, _⟩ := ef_constant_formula_space_simulation e
    exact ⟨b, hb1, hb2⟩

/-! ## Section 4: Depth-Bump `AC⁰_d → AC⁰_{d+1}` Constant `≤ 5` Formula-Space Collapse -/

private theorem ac02_size_pos {n : Nat} (φ : AC02Formula n) : 1 ≤ φ.size := by
  cases φ <;> simp [AC02Formula.size]

private theorem ac02_length_le_sumSize {n : Nat} :
    ∀ fs : List (AC02Formula n), fs.length ≤ AC02Formula.size.sumSize fs
  | [] => Nat.zero_le _
  | f :: fs => by
      have hf := ac02_size_pos f
      have ih := ac02_length_le_sumSize fs
      simp only [List.length_cons, AC02Formula.size.sumSize]
      omega

private theorem ac02_sumSize_eq_sum {n : Nat} :
    ∀ fs : List (AC02Formula n), AC02Formula.size.sumSize fs = (fs.map AC02Formula.size).sum
  | [] => rfl
  | f :: fs => by
      simp only [AC02Formula.size.sumSize, List.map_cons, List.sum_cons, ac02_sumSize_eq_sum fs]

private theorem ac02_mem_size_le_sum {n : Nat} :
    ∀ (fs : List (AC02Formula n)) {f : AC02Formula n}, f ∈ fs → f.size ≤ (fs.map AC02Formula.size).sum
  | [], _, hf => nomatch hf
  | g :: gs, f, hf => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hf with rfl | htl
      · omega
      · have ih := ac02_mem_size_le_sum gs htl; omega

private theorem ac02_maxDepth_le_of_all {n : Nat} (k : Nat) :
    ∀ fs : List (AC02Formula n), (∀ f ∈ fs, f.depth ≤ k) → AC02Formula.depth.maxDepth fs ≤ k
  | [], _ => Nat.zero_le _
  | f :: fs, h => by
      simp only [AC02Formula.depth.maxDepth]
      exact Nat.max_le.mpr ⟨h f List.mem_cons_self,
        ac02_maxDepth_le_of_all k fs fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem ac02_mem_depth_le_maxDepth {n : Nat} :
    ∀ (fs : List (AC02Formula n)) {f : AC02Formula n},
      f ∈ fs → f.depth ≤ AC02Formula.depth.maxDepth fs
  | [], _, hf => nomatch hf
  | g :: gs, f, hf => by
      simp only [AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp hf with rfl | htl
      · exact le_max_left _ _
      · exact Nat.le_trans (ac02_mem_depth_le_maxDepth gs htl) (le_max_right _ _)

private theorem ac02_allNoXor_eq_true_iff {n : Nat} :
    ∀ fs : List (AC02Formula n), AC02Formula.hasNoXor.allNoXor fs = true ↔ ∀ f ∈ fs, f.hasNoXor = true
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | f :: fs => by
      simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true, ac02_allNoXor_eq_true_iff fs]
      constructor
      · intro ⟨hf, hfs⟩ g hg
        rcases List.mem_cons.mp hg with rfl | htl
        · exact hf
        · exact hfs g htl
      · intro h
        exact ⟨h f List.mem_cons_self, fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem ac02_andList_ok {n d : Nat} {fs : List (AC02Formula n)}
    (h : ∀ f ∈ fs, f.hasNoXor = true ∧ f.depth ≤ d) :
    (AC02Formula.andList fs).hasNoXor = true ∧ (AC02Formula.andList fs).depth ≤ d + 1 := by
  refine ⟨(ac02_allNoXor_eq_true_iff fs).mpr fun f hf => (h f hf).1, ?_⟩
  simp only [AC02Formula.depth]
  have hm := ac02_maxDepth_le_of_all d fs fun f hf => (h f hf).2
  omega

private theorem ac02_orList_ok {n d : Nat} {fs : List (AC02Formula n)}
    (h : ∀ f ∈ fs, f.hasNoXor = true ∧ f.depth ≤ d) :
    (AC02Formula.orList fs).hasNoXor = true ∧ (AC02Formula.orList fs).depth ≤ d + 1 := by
  refine ⟨(ac02_allNoXor_eq_true_iff fs).mpr fun f hf => (h f hf).1, ?_⟩
  simp only [AC02Formula.depth]
  have hm := ac02_maxDepth_le_of_all d fs fun f hf => (h f hf).2
  omega

private theorem ac02_zip_all_getD_eq {n : Nat} (rawCfg : List (AC02Formula n)) :
    ∀ (idxs : List Nat) (fs : List (AC02Formula n)),
      idxs.length = fs.length →
      (idxs.zip fs).all (fun p => decide (rawCfg[p.1]? = some p.2)) = true →
      idxs.map (fun i => rawCfg.getD i (.const false)) = fs
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | idx :: rest, f :: fs, hlen, hall => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hx : rawCfg.getD idx (.const false) = f := by
        rw [List.getD_eq_getElem?_getD, hall.1]; rfl
      have ih := ac02_zip_all_getD_eq rawCfg rest fs (by simpa using hlen) hall.2
      simp only [List.map_cons, hx, ih]

private theorem ac02_zip_all_lt {n : Nat} (rawCfg : List (AC02Formula n)) :
    ∀ (idxs : List Nat) (fs : List (AC02Formula n)),
      idxs.length = fs.length →
      (idxs.zip fs).all (fun p => decide (rawCfg[p.1]? = some p.2)) = true →
      ∀ idx ∈ idxs, idx < rawCfg.length
  | [], [], _, _, _, hi => nomatch hi
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | idx :: rest, f :: fs, hlen, hall, z, hz => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases List.mem_cons.mp hz with rfl | htl
      · exact (List.getElem_of_getElem? hall.1).1
      · exact ac02_zip_all_lt rawCfg rest fs (by simpa using hlen) hall.2 z htl

private theorem ac02_mem_trace_head {n : Nat} (cfg : List (AC02Formula n)) (ss : List (AC0BBStep n)) :
    cfg ∈ ac0BBTrace cfg ss := by
  cases ss <;> simp [ac0BBTrace]

/-- Append one derived formula `f` (`slot 1`) onto `[.andList rawCfg]` (`slot 0`) using `3`
`AC0BBStep`s and `≤ 4` blackboard slots. -/
def ac0AppendFromTwo {n : Nat} (f : AC02Formula n) : List (AC0BBStep n) :=
  [.andIntro [1] [f], .andMerge 0 2, .erase [3]]

private theorem ac0AppendFromTwo_spec {n d W : Nat} (cnf : CNF n) (rawCfg : List (AC02Formula n))
    (f : AC02Formula n)
    (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hfOk : f.hasNoXor = true ∧ f.depth ≤ d)
    (hW1 : (rawCfg.map AC02Formula.size).sum ≤ W)
    (hW2 : ((rawCfg ++ [f]).map AC02Formula.size).sum ≤ W) :
    ac0BBValid (d + 1) cnf [.andList rawCfg, f] (ac0AppendFromTwo f) = true ∧
    ac0BBRun [.andList rawCfg, f] (ac0AppendFromTwo f) = [.andList (rawCfg ++ [f])] ∧
    ∀ m ∈ ac0BBTrace [.andList rawCfg, f] (ac0AppendFromTwo f),
      m.length ≤ 4 ∧ ∀ ψ ∈ m, ψ.size ≤ W + 1 := by
  have hAndRaw := ac02_andList_ok hRawOk
  have hAndF := ac02_andList_ok (fs := [f]) fun ψ hψ => by
    obtain rfl := List.mem_singleton.mp hψ; exact hfOk
  have hAndNext := ac02_andList_ok (fs := rawCfg ++ [f]) fun ψ hψ => by
    rcases List.mem_append.mp hψ with h1 | h2
    · exact hRawOk ψ h1
    · obtain rfl := List.mem_singleton.mp h2; exact hfOk
  have hfW : f.size ≤ W := by
    have hmem : f ∈ rawCfg ++ [f] := by simp
    exact Nat.le_trans (ac02_mem_size_le_sum _ hmem) hW2
  have hs1Sz : (AC02Formula.andList rawCfg).size ≤ W + 1 := by
    simp only [AC02Formula.size, ac02_sumSize_eq_sum]; omega
  have hs2Sz : (AC02Formula.andList [f]).size ≤ W + 1 := by
    simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega
  have hs3Sz : (AC02Formula.andList (rawCfg ++ [f])).size ≤ W + 1 := by
    simp only [AC02Formula.size, ac02_sumSize_eq_sum]; omega
  have hval : ac0BBValid (d + 1) cnf [.andList rawCfg, f] (ac0AppendFromTwo f) = true := by
    simp [ac0AppendFromTwo, ac0BBValid, AC0BBStep.isValid, AC0BBStep.next, AC0BBStep.formula,
      AC0BBStep.outFormula, hAndF.1, hAndF.2, hAndNext.1, hAndNext.2]
  have hrun : ac0BBRun [.andList rawCfg, f] (ac0AppendFromTwo f) = [.andList (rawCfg ++ [f])] := rfl
  refine ⟨hval, hrun, fun m hm => ?_⟩
  simp only [ac0AppendFromTwo, ac0BBTrace, AC0BBStep.next, AC0BBStep.formula,
    AC0BBStep.outFormula, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
     simp only [bbListForall]; repeat' apply And.intro
     all_goals first | exact True.intro | exact hs1Sz | exact hs2Sz | exact hs3Sz | omega)

/-- Collect elements indexed by `idxs` from `[.andList rawCfg, .andList pref]` into
`[.andList rawCfg, .andList (pref ++ idxs.map ...)]` in `4 * idxs.length` steps and `≤ 5`
slots. -/
def ac0CollectIdxsLoop {n : Nat} (rawCfg : List (AC02Formula n)) :
    List Nat → List (AC0BBStep n)
  | [] => []
  | idx :: rest =>
      let x := rawCfg.getD idx (.const false)
      [.andElim 0 idx, .andIntro [2] [x], .andMerge 1 3, .erase [0, 4]] ++
      ac0CollectIdxsLoop rawCfg rest

private theorem ac0CollectIdxsLoop_length {n : Nat} (rawCfg : List (AC02Formula n)) :
    ∀ todo : List Nat, (ac0CollectIdxsLoop rawCfg todo).length = 4 * todo.length
  | [] => rfl
  | _ :: rest => by
      simp only [ac0CollectIdxsLoop, List.length_append, List.length_cons, List.length_nil,
        ac0CollectIdxsLoop_length rawCfg rest]
      omega

private theorem ac0CollectIdxsLoop_spec {n d W : Nat} (cnf : CNF n) (rawCfg : List (AC02Formula n))
    (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hW : (rawCfg.map AC02Formula.size).sum ≤ W) :
    ∀ (todo : List Nat) (pref : List (AC02Formula n)),
      (∀ i ∈ todo, i < rawCfg.length) →
      (∀ φ ∈ pref, φ.hasNoXor = true ∧ φ.depth ≤ d) →
      ((pref ++ todo.map (fun i => rawCfg.getD i (.const false))).map AC02Formula.size).sum ≤ W →
      ac0BBValid (d + 1) cnf [.andList rawCfg, .andList pref]
        (ac0CollectIdxsLoop rawCfg todo) = true ∧
      ac0BBRun [.andList rawCfg, .andList pref] (ac0CollectIdxsLoop rawCfg todo) =
        [.andList rawCfg, .andList (pref ++ todo.map (fun i => rawCfg.getD i (.const false)))] ∧
      ∀ m ∈ ac0BBTrace [.andList rawCfg, .andList pref] (ac0CollectIdxsLoop rawCfg todo),
        m.length ≤ 5 ∧ ∀ ψ ∈ m, ψ.size ≤ W + 1
  | [], pref, _, _, hPrefW => by
      simp only [List.map_nil, List.append_nil] at hPrefW ⊢
      simp only [ac0CollectIdxsLoop, ac0BBValid, ac0BBRun, ac0BBTrace, List.mem_singleton]
      refine ⟨trivial, trivial, fun m hm => ?_⟩
      subst hm
      refine ⟨by simp, fun ψ hψ => ?_⟩
      rcases List.mem_cons.mp hψ with rfl | h1
      · simp only [AC02Formula.size, ac02_sumSize_eq_sum]; omega
      · obtain rfl := List.mem_singleton.mp h1
        simp only [AC02Formula.size, ac02_sumSize_eq_sum]; omega
  | idx :: rest, pref, hbd, hPrefOk, hTotW => by
      let x := rawCfg.getD idx (.const false)
      have hidx : idx < rawCfg.length := hbd idx List.mem_cons_self
      have hxEq : x = rawCfg[idx]'hidx := by
        dsimp only [x]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
      have hxMem : x ∈ rawCfg := hxEq ▸ List.getElem_mem hidx
      have hxOk : x.hasNoXor = true ∧ x.depth ≤ d := hRawOk x hxMem
      have hPrefOk' : ∀ φ ∈ pref ++ [x], φ.hasNoXor = true ∧ φ.depth ≤ d := fun φ hφ => by
        rcases List.mem_append.mp hφ with h1 | h2
        · exact hPrefOk φ h1
        · obtain rfl := List.mem_singleton.mp h2; exact hxOk
      have hAndX := ac02_andList_ok (fs := [x]) fun ψ hψ => by
        obtain rfl := List.mem_singleton.mp hψ; exact hxOk
      have hAndPrefX := ac02_andList_ok hPrefOk'
      let block : List (AC0BBStep n) :=
        [.andElim 0 idx, .andIntro [2] [x], .andMerge 1 3, .erase [0, 4]]
      have hblockV : ac0BBValid (d + 1) cnf [.andList rawCfg, .andList pref] block = true := by
        simp [block, ac0BBValid, AC0BBStep.isValid, AC0BBStep.next, AC0BBStep.formula,
          AC0BBStep.outFormula, hidx, ← hxEq, hxOk.1, hAndX.1, hAndPrefX.1,
          Nat.le_trans hxOk.2 (Nat.le_succ d), hAndX.2, hAndPrefX.2]
      have hblockR : ac0BBRun [.andList rawCfg, .andList pref] block =
          [.andList rawCfg, .andList (pref ++ [x])] := by
        simp [block, ac0BBRun, AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
          hxEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      have ih := ac0CollectIdxsLoop_spec cnf rawCfg hRawOk hW rest (pref ++ [x])
        (fun i hi => hbd i (List.mem_cons_of_mem idx hi)) hPrefOk'
        (by simpa [x, List.append_assoc] using hTotW)
      have hSzRaw : (AC02Formula.andList rawCfg).size ≤ W + 1 := by
        simp only [AC02Formula.size, ac02_sumSize_eq_sum]; omega
      have hSzPref : (AC02Formula.andList pref).size ≤ W + 1 := by
        simp only [AC02Formula.size, ac02_sumSize_eq_sum]
        simp only [List.map_append, List.sum_append] at hTotW; omega
      have hSzX : (AC02Formula.andList [x]).size ≤ W + 1 := by
        have hxW : x.size ≤ W := Nat.le_trans (ac02_mem_size_le_sum rawCfg hxMem) hW
        simp only [AC02Formula.size, AC02Formula.size.sumSize]; omega
      have hSzPrefX : (AC02Formula.andList (pref ++ [x])).size ≤ W + 1 := by
        simp only [AC02Formula.size, ac02_sumSize_eq_sum]
        dsimp only [x]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil] at hTotW ⊢; omega
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · change ac0BBValid (d + 1) cnf [.andList rawCfg, .andList pref]
            (block ++ ac0CollectIdxsLoop rawCfg rest) = true
        rw [ac0BBValid_append, hblockV, hblockR, ih.1]; rfl
      · change ac0BBRun [.andList rawCfg, .andList pref]
            (block ++ ac0CollectIdxsLoop rawCfg rest) = _
        rw [ac0BBRun_append, hblockR, ih.2.1]; simp [x, List.append_assoc]
      change m ∈ ac0BBTrace [.andList rawCfg, .andList pref]
          (block ++ ac0CollectIdxsLoop rawCfg rest) at hm
      rcases mem_ac0BBTrace_append [.andList rawCfg, .andList pref] block
          (ac0CollectIdxsLoop rawCfg rest) hm with ha | hb
      · simp [block, ac0BBTrace, AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
          hidx, ← hxEq] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
           simp only [bbListForall]; repeat' apply And.intro
           all_goals first | exact True.intro | exact hSzRaw | exact hSzPref | exact hSzX |
             exact hSzPrefX | exact Nat.le_trans (ac02_mem_size_le_sum rawCfg hxMem) (by omega))
      · rw [hblockR] at hb; exact ih.2.2 m hb

/-- Sequentially rotate disjunction heads `rem` onto trailing copies of `ψ` via
`orMapHeadRotate`, using `3 * idxs.length` steps and `≤ 4` slots. -/
def ac0OrRotateLoop {n : Nat} : List Nat → List (AC0BBStep n)
  | [] => []
  | idx :: rest => [.andElim 0 idx, .orMapHeadRotate 1 2, .erase [0, 3]] ++ ac0OrRotateLoop rest

private theorem ac0OrRotateLoop_length {n : Nat} :
    ∀ idxs : List Nat, (ac0OrRotateLoop (n := n) idxs).length = 3 * idxs.length
  | [] => rfl
  | _ :: rest => by
      simp only [ac0OrRotateLoop, List.length_append, List.length_cons, List.length_nil,
        ac0OrRotateLoop_length rest]
      omega

private theorem ac0OrRotateLoop_spec {n d W : Nat} (cnf : CNF n)
    (rawCfg : List (AC02Formula n)) (ψ : AC02Formula n)
    (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hPsiOk : ψ.hasNoXor = true ∧ ψ.depth ≤ d)
    (hW : (rawCfg.map AC02Formula.size).sum ≤ W)
    (hPsiW : ψ.size ≤ W) :
    ∀ (idxs : List Nat) (rem : List (AC02Formula n)) (k : Nat),
      idxs.length = rem.length →
      rem.length + k ≤ W →
      (∀ f ∈ rem, f.hasNoXor = true ∧ f.depth ≤ d) →
      (rem.map AC02Formula.size).sum ≤ W →
      (idxs.zip rem).all (fun p => decide (rawCfg[p.1]? = some (p.2.imp ψ))) = true →
      ac0BBValid (d + 1) cnf [.andList rawCfg, .orList (rem ++ List.replicate k ψ)]
        (ac0OrRotateLoop idxs) = true ∧
      ac0BBRun [.andList rawCfg, .orList (rem ++ List.replicate k ψ)] (ac0OrRotateLoop idxs) =
        [.andList rawCfg, .orList (List.replicate (k + rem.length) ψ)] ∧
      ∀ m ∈ ac0BBTrace [.andList rawCfg, .orList (rem ++ List.replicate k ψ)]
        (ac0OrRotateLoop idxs),
        m.length ≤ 4 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1
  | [], [], k, _, hlenW, _, _, _ => by
      simp only [List.nil_append, List.length_nil, Nat.add_zero, ac0OrRotateLoop, ac0BBValid,
        ac0BBRun, ac0BBTrace, List.mem_singleton]
      refine ⟨trivial, trivial, fun m hm => ?_⟩
      subst hm
      refine ⟨by simp, fun φ hφ => ?_⟩
      rcases List.mem_cons.mp hφ with rfl | h1
      · simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
      · obtain rfl := List.mem_singleton.mp h1
        have hmul : k * ψ.size ≤ W * W := Nat.mul_le_mul (by simpa using hlenW) hPsiW
        simp only [AC02Formula.size, ac02_sumSize_eq_sum, List.map_replicate, List.sum_replicate,
          smul_eq_mul]
        rw [Nat.pow_two]; omega
  | [], _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen
  | idx :: rest, f :: rem, k, hlen, hlenW, hRemOk, hRemW, hall => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hidx : idx < rawCfg.length := (List.getElem_of_getElem? hall.1).1
      have hImpMem : f.imp ψ ∈ rawCfg := List.mem_of_getElem? hall.1
      have hImpOk := hRawOk _ hImpMem
      have hRemOk' : ∀ g ∈ rem, g.hasNoXor = true ∧ g.depth ≤ d :=
        fun g hg => hRemOk g (List.mem_cons_of_mem f hg)
      have hOrAfter := ac02_orList_ok
        (fs := rem ++ List.replicate (k + 1) ψ) fun g hg => by
          rcases List.mem_append.mp hg with h1 | h2
          · exact hRemOk' g h1
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2; exact hPsiOk
      have hRepEq : List.replicate k ψ ++ [ψ] = List.replicate (k + 1) ψ := by
        rw [← Nat.succ_eq_add_one, List.replicate_succ']
      let block : List (AC0BBStep n) := [.andElim 0 idx, .orMapHeadRotate 1 2, .erase [0, 3]]
      have hcfg2 : rawCfg[idx]'hidx = .orList [.neg f, ψ] :=
        (List.getElem?_eq_some_iff.mp hall.1).2
      have hblockV :
          ac0BBValid (d + 1) cnf [.andList rawCfg, .orList ((f :: rem) ++ List.replicate k ψ)]
            block = true := by
        dsimp only [AC02Formula.imp] at hImpOk
        simp [block, ac0BBValid, AC0BBStep.isValid, AC0BBStep.next, AC0BBStep.formula,
          AC0BBStep.outFormula, hidx, hcfg2, hImpOk.1, Nat.le_trans hImpOk.2 (Nat.le_succ d),
          List.cons_append, hRepEq, hOrAfter.1, hOrAfter.2, List.Nodup]
      have hblockR :
          ac0BBRun [.andList rawCfg, .orList ((f :: rem) ++ List.replicate k ψ)] block =
            [.andList rawCfg, .orList (rem ++ List.replicate (k + 1) ψ)] := by
        simp [block, ac0BBRun, AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
          hidx, hcfg2, List.cons_append, List.append_assoc, hRepEq]
      have hRemW' : (rem.map AC02Formula.size).sum ≤ W := by
        simp only [List.map_cons, List.sum_cons] at hRemW; omega
      have hlenW' : rem.length + (k + 1) ≤ W := by
        simp only [List.length_cons] at hlenW; omega
      have ih := ac0OrRotateLoop_spec cnf rawCfg ψ hRawOk hPsiOk hW hPsiW rest rem (k + 1)
        (by simpa using hlen) hlenW' hRemOk' hRemW' hall.2
      have hSzRaw : (AC02Formula.andList rawCfg).size ≤ W ^ 2 + W + 1 := by
        simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
      have hSzBefore :
          (AC02Formula.orList ((f :: rem) ++ List.replicate k ψ)).size ≤ W ^ 2 + W + 1 := by
        have hmul : k * ψ.size ≤ W * W := Nat.mul_le_mul (by omega) hPsiW
        simp only [AC02Formula.size, ac02_sumSize_eq_sum, List.map_append, List.sum_append,
          List.map_replicate, List.sum_replicate, smul_eq_mul]
        rw [Nat.pow_two]; omega
      have hSzAfter :
          (AC02Formula.orList (rem ++ List.replicate (k + 1) ψ)).size ≤ W ^ 2 + W + 1 := by
        have hmul : (k + 1) * ψ.size ≤ W * W := Nat.mul_le_mul (by omega) hPsiW
        simp only [AC02Formula.size, ac02_sumSize_eq_sum, List.map_append, List.sum_append,
          List.map_replicate, List.sum_replicate, smul_eq_mul]
        rw [Nat.pow_two]; omega
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · change ac0BBValid (d + 1) cnf
            [.andList rawCfg, .orList ((f :: rem) ++ List.replicate k ψ)]
            (block ++ ac0OrRotateLoop rest) = true
        rw [ac0BBValid_append, hblockV, hblockR, ih.1]; rfl
      · change ac0BBRun [.andList rawCfg, .orList ((f :: rem) ++ List.replicate k ψ)]
            (block ++ ac0OrRotateLoop rest) = _
        rw [ac0BBRun_append, hblockR, ih.2.1]
        have hadd : k + 1 + rem.length = k + (f :: rem).length := by
          simp only [List.length_cons]; omega
        rw [hadd]
      change m ∈ ac0BBTrace [.andList rawCfg, .orList ((f :: rem) ++ List.replicate k ψ)]
          (block ++ ac0OrRotateLoop rest) at hm
      rcases mem_ac0BBTrace_append [.andList rawCfg, .orList ((f :: rem) ++ List.replicate k ψ)]
          block (ac0OrRotateLoop rest) hm with ha | hb
      · simp [block, ac0BBTrace, AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
          hidx, hcfg2, List.cons_append, List.nil_append, List.append_assoc, hRepEq] at ha
        have hImpW : (AC02Formula.orList [.neg f, ψ]).size ≤ W :=
          Nat.le_trans (ac02_mem_size_le_sum rawCfg hImpMem) hW
        rcases ha with rfl | rfl | rfl | rfl <;>
          (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
           simp only [bbListForall]; repeat' apply And.intro
           all_goals first | exact True.intro | exact hSzRaw | exact hSzBefore | exact hSzAfter | omega)
      · rw [hblockR] at hb; exact ih.2.2 m hb

/-- Re-index a single-premise `AC0BBStep n` to read its premise from slot `1`. -/
def ac0UnaryCore {n : Nat} : AC0BBStep n → AC0BBStep n
  | .andElim _ k => .andElim 1 k
  | .orIntro fs _ k => .orIntro fs 1 k
  | .orCollapse _ => .orCollapse 1
  | s => s

/-- Re-index a two-premise `AC0BBStep n` to read its premises from slots `1` and `2`. -/
def ac0BinaryCore {n : Nat} : AC0BBStep n → AC0BBStep n
  | .mp _ _ ψ => .mp 1 2 ψ
  | .andMerge _ _ => .andMerge 1 2
  | .orMapHeadRotate _ _ => .orMapHeadRotate 1 2
  | s => s

/-- Compile a single depth-`d` `AC0BBStep n` from `[.andList rawCfg]` to `[.andList (s.next rawCfg)]`
at depth `≤ d + 1` using `≤ 5` blackboard slots. -/
def compileAC0StepPacked {n : Nat} (rawCfg : List (AC02Formula n)) :
    AC0BBStep n → List (AC0BBStep n)
  | s@(.hyp _) | s@(.axK _ _) | s@(.axS _ _ _) | s@(.axDN _)
  | s@(.axOrIntro _ _) | s@(.axExFalso _ _) | s@(.andNil) =>
      [s] ++ ac0AppendFromTwo (s.formula rawCfg)
  | s@(.andElim i _) | s@(.orIntro _ i _) | s@(.orCollapse i) =>
      [.andElim 0 i, ac0UnaryCore s, .erase [0, 2]] ++ ac0AppendFromTwo (s.formula rawCfg)
  | s@(.mp i j _) | s@(.andMerge i j) | s@(.orMapHeadRotate i j) =>
      [.andElim 0 i, .andElim 0 j, ac0BinaryCore s, .erase [0, 3]] ++
        ac0AppendFromTwo (s.formula rawCfg)
  | .andIntro idxs fs =>
      [.andNil] ++ ac0CollectIdxsLoop rawCfg idxs ++ ac0AppendFromTwo (.andList fs)
  | .orCases i idxs ψ =>
      match idxs with
      | [] => [.andElim 0 i, .orCases 1 [] ψ, .erase [0, 2]] ++ ac0AppendFromTwo ψ
      | _ :: _ =>
          [.andElim 0 i] ++ ac0OrRotateLoop idxs ++ [.orCollapse 1, .erase [0, 2]] ++
            ac0AppendFromTwo ψ
  | .erase keep =>
      [.andNil] ++ ac0CollectIdxsLoop rawCfg keep ++ [.erase [1]]

private theorem compileAC0StepPacked_length_le {n d W : Nat} (cnf : CNF n)
    (rawCfg : List (AC02Formula n)) (s : AC0BBStep n)
    (hs : s.isValid d cnf rawCfg = true)
    (hW1 : (rawCfg.map AC02Formula.size).sum ≤ W)
    (hW2 : ((s.next rawCfg).map AC02Formula.size).sum ≤ W) :
    (compileAC0StepPacked rawCfg s).length ≤ 4 * W + 9 := by
  cases s with
  | hyp _ | axK _ _ | axS _ _ _ | axDN _ | axOrIntro _ _ | axExFalso _ _ | andNil =>
      simp [compileAC0StepPacked, ac0AppendFromTwo]
  | andElim _ _ | orIntro _ _ _ | orCollapse _ =>
      simp [compileAC0StepPacked, ac0AppendFromTwo]
  | mp _ _ _ | andMerge _ _ | orMapHeadRotate _ _ =>
      simp [compileAC0StepPacked, ac0AppendFromTwo]
  | andIntro idxs fs =>
      have hlen : idxs.length = fs.length := by
        simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
        exact hs.1.1.1
      have hmem : AC02Formula.andList fs ∈ (AC0BBStep.andIntro idxs fs).next rawCfg := by
        simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula]
      have hfsW : fs.length ≤ W := by
        have h1 : fs.length ≤ (AC02Formula.andList fs).size := by
          simp only [AC02Formula.size]; have h2 := ac02_length_le_sumSize fs; omega
        exact Nat.le_trans h1 (Nat.le_trans (ac02_mem_size_le_sum _ hmem) hW2)
      simp only [compileAC0StepPacked, List.length_append, List.length_cons, List.length_nil,
        ac0CollectIdxsLoop_length, ac0AppendFromTwo]
      omega
  | orCases i idxs ψ =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hi : rawCfg[i]? with _ | fi
      · simp [hi] at hs
      · cases fi with
        | orList fs =>
            simp only [hi, Bool.and_eq_true, decide_eq_true_eq] at hs
            have hlen : idxs.length = fs.length := hs.1.1.1
            have hfsW : fs.length ≤ W := by
              have h1 := ac02_length_le_sumSize fs
              have h2 : (AC02Formula.orList fs).size ≤ W :=
                Nat.le_trans (ac02_mem_size_le_sum _ (List.mem_of_getElem? hi)) hW1
              simp only [AC02Formula.size] at h2; omega
            cases idxs with
            | nil => simp [compileAC0StepPacked, ac0AppendFromTwo]
            | cons idx rest =>
                simp only [List.length_cons] at hlen
                simp only [compileAC0StepPacked, List.length_append, List.length_cons,
                  List.length_nil, ac0OrRotateLoop_length, ac0AppendFromTwo]
                omega
        | var _ | const _ | neg _ | andList _ | xorList _ => simp [hi] at hs
  | erase keep =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      have hk : keep.length ≤ rawCfg.length := nodup_idx_length_le (.const false) rawCfg keep hs.1 hs.2
      have hrawW : rawCfg.length ≤ W := by
        have h := ac02_length_le_sumSize rawCfg; rw [ac02_sumSize_eq_sum] at h; omega
      simp only [compileAC0StepPacked, List.length_append, List.length_cons, List.length_nil,
        ac0CollectIdxsLoop_length]
      omega

private theorem compileAC0Nullary_spec {n d W : Nat} (cnf : CNF n) (rawCfg : List (AC02Formula n))
    (s : AC0BBStep n)
    (hsNull : compileAC0StepPacked rawCfg s = [s] ++ ac0AppendFromTwo (s.formula rawCfg))
    (hValSame : s.isValid (d + 1) cnf [.andList rawCfg] = true)
    (hNextSame : s.next [.andList rawCfg] = [.andList rawCfg, s.formula rawCfg])
    (hRawNext : s.next rawCfg = rawCfg ++ [s.formula rawCfg])
    (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hfOk : (s.formula rawCfg).hasNoXor = true ∧ (s.formula rawCfg).depth ≤ d)
    (hW1 : (rawCfg.map AC02Formula.size).sum ≤ W)
    (hW2 : ((s.next rawCfg).map AC02Formula.size).sum ≤ W) :
    ac0BBValid (d + 1) cnf [.andList rawCfg] (compileAC0StepPacked rawCfg s) = true ∧
    ac0BBRun [.andList rawCfg] (compileAC0StepPacked rawCfg s) = [.andList (s.next rawCfg)] ∧
    ∀ m ∈ ac0BBTrace [.andList rawCfg] (compileAC0StepPacked rawCfg s),
      m.length ≤ 5 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1 := by
  let f := s.formula rawCfg
  have hW2' : ((rawCfg ++ [f]).map AC02Formula.size).sum ≤ W := by simpa [hRawNext, f] using hW2
  have happ := ac0AppendFromTwo_spec cnf rawCfg f hRawOk hfOk hW1 hW2'
  have hSzRaw : (AC02Formula.andList rawCfg).size ≤ W ^ 2 + W + 1 := by
    simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
  have hfW : f.size ≤ W := Nat.le_trans (ac02_mem_size_le_sum _ (by simp)) hW2'
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · rw [hsNull, ac0BBValid_append]; dsimp only [ac0BBValid, ac0BBRun]
    rw [hValSame, hNextSame]; dsimp only [f] at happ; rw [happ.1]; rfl
  · rw [hsNull, ac0BBRun_append]; dsimp only [ac0BBRun]; rw [hNextSame]
    dsimp only [f] at happ; rw [happ.2.1, hRawNext]
  rw [hsNull] at hm
  rcases mem_ac0BBTrace_append [.andList rawCfg] [s] (ac0AppendFromTwo f) hm with ha | hb
  · simp only [ac0BBTrace, hNextSame, List.mem_cons, List.not_mem_nil, or_false] at ha
    dsimp only [f] at hfW
    rcases ha with rfl | rfl <;>
      (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
       simp only [bbListForall]; repeat' apply And.intro
       all_goals first | exact True.intro | exact hSzRaw | nlinarith)
  · simp only [ac0BBRun, hNextSame] at hb
    dsimp only [f] at happ
    have hb' := happ.2.2 m hb
    exact ⟨by omega, fun φ hφ => Nat.le_trans (hb'.2 φ hφ) (by nlinarith)⟩

private def isAC0Nullary {n : Nat} : AC0BBStep n → Bool
  | .hyp _ | .axK _ _ | .axS _ _ _ | .axDN _ | .axOrIntro _ _ | .axExFalso _ _ | .andNil => true
  | _ => false

private theorem ac0Nullary_step_spec {n d W : Nat} (cnf : CNF n) (rawCfg : List (AC02Formula n))
    (s : AC0BBStep n) (hn : isAC0Nullary s = true) (hs : s.isValid d cnf rawCfg = true)
    (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hNextOk : ∀ φ ∈ s.next rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hW1 : (rawCfg.map AC02Formula.size).sum ≤ W)
    (hW2 : ((s.next rawCfg).map AC02Formula.size).sum ≤ W) :
    ac0BBValid (d + 1) cnf [.andList rawCfg] (compileAC0StepPacked rawCfg s) = true ∧
    ac0BBRun [.andList rawCfg] (compileAC0StepPacked rawCfg s) = [.andList (s.next rawCfg)] ∧
    ∀ m ∈ ac0BBTrace [.andList rawCfg] (compileAC0StepPacked rawCfg s),
      m.length ≤ 5 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1 := by
  have hsEq : compileAC0StepPacked rawCfg s = [s] ++ ac0AppendFromTwo (s.formula rawCfg) ∧
      s.isValid (d + 1) cnf [.andList rawCfg] = true ∧
      s.next [.andList rawCfg] = [.andList rawCfg, s.formula rawCfg] ∧
      s.next rawCfg = rawCfg ++ [s.formula rawCfg] := by
    cases s <;> simp only [isAC0Nullary] at hn
    all_goals try cases hn
    all_goals
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      refine ⟨rfl, ?_, rfl, rfl⟩
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hs.1, Nat.le_trans hs.2 (Nat.le_succ d)⟩
  have hfOk : (s.formula rawCfg).hasNoXor = true ∧ (s.formula rawCfg).depth ≤ d := by
    apply hNextOk; rw [hsEq.2.2.2]; simp
  exact compileAC0Nullary_spec cnf rawCfg s hsEq.1 hsEq.2.1 hsEq.2.2.1 hsEq.2.2.2
    hRawOk hfOk hW1 hW2

private theorem ac0Unary_append_spec {n d W : Nat} (cnf : CNF n) (rawCfg : List (AC02Formula n))
    (idx : Nat) (s s' : AC0BBStep n) (hiLt : idx < rawCfg.length)
    (hcomp : compileAC0StepPacked rawCfg s =
      [.andElim 0 idx, s', .erase [0, 2]] ++ ac0AppendFromTwo (s.formula rawCfg))
    (hs'V : s'.isValid (d + 1) cnf [.andList rawCfg, rawCfg.getD idx (.const false)] = true)
    (hs'N : s'.next [.andList rawCfg, rawCfg.getD idx (.const false)] =
      [.andList rawCfg, rawCfg.getD idx (.const false), s.formula rawCfg])
    (hRawN : s.next rawCfg = rawCfg ++ [s.formula rawCfg])
    (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hNextOk : ∀ φ ∈ s.next rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hW1 : (rawCfg.map AC02Formula.size).sum ≤ W)
    (hW2 : ((s.next rawCfg).map AC02Formula.size).sum ≤ W) :
    ac0BBValid (d + 1) cnf [.andList rawCfg] (compileAC0StepPacked rawCfg s) = true ∧
    ac0BBRun [.andList rawCfg] (compileAC0StepPacked rawCfg s) = [.andList (s.next rawCfg)] ∧
    ∀ m ∈ ac0BBTrace [.andList rawCfg] (compileAC0StepPacked rawCfg s),
      m.length ≤ 5 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1 := by
  have hSzRaw : (AC02Formula.andList rawCfg).size ≤ W ^ 2 + W + 1 := by
    simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
  let xi := rawCfg.getD idx (.const false)
  have hxiEq : xi = rawCfg[idx]'hiLt := by
    dsimp only [xi]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]; rfl
  have hxiMem : xi ∈ rawCfg := hxiEq ▸ List.getElem_mem hiLt
  have hxiOk := hRawOk xi hxiMem
  let f := s.formula rawCfg
  have hfOk : f.hasNoXor = true ∧ f.depth ≤ d := by apply hNextOk; rw [hRawN]; simp [f]
  have hW2' : ((rawCfg ++ [f]).map AC02Formula.size).sum ≤ W := by simpa [hRawN, f] using hW2
  have happ := ac0AppendFromTwo_spec cnf rawCfg f hRawOk hfOk hW1 hW2'
  let pre : List (AC0BBStep n) := [.andElim 0 idx, s', .erase [0, 2]]
  have helV : (AC0BBStep.andElim 0 idx).isValid (d + 1) cnf [.andList rawCfg] = true := by
    simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula, hiLt, ← hxiEq,
      hxiOk.1, Nat.le_trans hxiOk.2 (Nat.le_succ d)]
  have helN : (AC0BBStep.andElim 0 idx).next [.andList rawCfg] = [.andList rawCfg, xi] := rfl
  have hpreV : ac0BBValid (d + 1) cnf [.andList rawCfg] pre = true := by
    dsimp only [pre, ac0BBValid]; rw [helV, helN]; dsimp only [xi]; rw [hs'V, hs'N]; simp [AC0BBStep.isValid]
  have hpreR : ac0BBRun [.andList rawCfg] pre = [.andList rawCfg, f] := by
    simp only [pre, ac0BBRun, helN]; dsimp only [xi]; rw [hs'N]; rfl
  refine ⟨by rw [hcomp, ac0BBValid_append, hpreV, hpreR, happ.1]; rfl,
    by rw [hcomp, ac0BBRun_append, hpreR, happ.2.1, hRawN], fun m hm => ?_⟩
  rw [hcomp] at hm
  rcases mem_ac0BBTrace_append [.andList rawCfg] pre (ac0AppendFromTwo f) hm with ha | hb
  · simp only [pre, ac0BBTrace, helN] at ha
    dsimp only [xi] at ha
    rw [hs'N] at ha
    simp only [AC0BBStep.next, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at ha
    have hxiW : xi.size ≤ W := Nat.le_trans (ac02_mem_size_le_sum rawCfg hxiMem) hW1
    have hfW : f.size ≤ W := Nat.le_trans (ac02_mem_size_le_sum _ (by simp)) hW2'
    rcases ha with rfl | rfl | rfl | rfl <;>
      (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
       simp only [bbListForall]; repeat' apply And.intro
       all_goals first | exact True.intro | exact hSzRaw | nlinarith)
  · rw [hpreR] at hb
    have hb' := happ.2.2 m hb
    exact ⟨by omega, fun φ hφ => Nat.le_trans (hb'.2 φ hφ) (by nlinarith)⟩

private theorem ac0Binary_append_spec {n d W : Nat} (cnf : CNF n) (rawCfg : List (AC02Formula n))
    (i1 i2 : Nat) (s s' : AC0BBStep n) (hi1 : i1 < rawCfg.length) (hi2 : i2 < rawCfg.length)
    (hcomp : compileAC0StepPacked rawCfg s =
      [.andElim 0 i1, .andElim 0 i2, s', .erase [0, 3]] ++ ac0AppendFromTwo (s.formula rawCfg))
    (hs'V : s'.isValid (d + 1) cnf
      [.andList rawCfg, rawCfg.getD i1 (.const false), rawCfg.getD i2 (.const false)] = true)
    (hs'N : s'.next
      [.andList rawCfg, rawCfg.getD i1 (.const false), rawCfg.getD i2 (.const false)] =
      [.andList rawCfg, rawCfg.getD i1 (.const false), rawCfg.getD i2 (.const false),
        s.formula rawCfg])
    (hRawN : s.next rawCfg = rawCfg ++ [s.formula rawCfg])
    (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hNextOk : ∀ φ ∈ s.next rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hW1 : (rawCfg.map AC02Formula.size).sum ≤ W)
    (hW2 : ((s.next rawCfg).map AC02Formula.size).sum ≤ W) :
    ac0BBValid (d + 1) cnf [.andList rawCfg] (compileAC0StepPacked rawCfg s) = true ∧
    ac0BBRun [.andList rawCfg] (compileAC0StepPacked rawCfg s) = [.andList (s.next rawCfg)] ∧
    ∀ m ∈ ac0BBTrace [.andList rawCfg] (compileAC0StepPacked rawCfg s),
      m.length ≤ 5 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1 := by
  have hSzRaw : (AC02Formula.andList rawCfg).size ≤ W ^ 2 + W + 1 := by
    simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
  let x1 := rawCfg.getD i1 (.const false)
  let x2 := rawCfg.getD i2 (.const false)
  have hx1Eq : x1 = rawCfg[i1]'hi1 := by
    dsimp only [x1]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
  have hx2Eq : x2 = rawCfg[i2]'hi2 := by
    dsimp only [x2]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
  have hx1Mem : x1 ∈ rawCfg := hx1Eq ▸ List.getElem_mem hi1
  have hx2Mem : x2 ∈ rawCfg := hx2Eq ▸ List.getElem_mem hi2
  have hx1Ok := hRawOk x1 hx1Mem
  have hx2Ok := hRawOk x2 hx2Mem
  let f := s.formula rawCfg
  have hfOk : f.hasNoXor = true ∧ f.depth ≤ d := by apply hNextOk; rw [hRawN]; simp [f]
  have hW2' : ((rawCfg ++ [f]).map AC02Formula.size).sum ≤ W := by simpa [hRawN, f] using hW2
  have happ := ac0AppendFromTwo_spec cnf rawCfg f hRawOk hfOk hW1 hW2'
  let pre : List (AC0BBStep n) := [.andElim 0 i1, .andElim 0 i2, s', .erase [0, 3]]
  have h1V : (AC0BBStep.andElim 0 i1).isValid (d + 1) cnf [.andList rawCfg] = true := by
    simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula, hi1, ← hx1Eq,
      hx1Ok.1, Nat.le_trans hx1Ok.2 (Nat.le_succ d)]
  have h2V : (AC0BBStep.andElim 0 i2).isValid (d + 1) cnf [.andList rawCfg, x1] = true := by
    simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula, hi2, ← hx2Eq,
      hx2Ok.1, Nat.le_trans hx2Ok.2 (Nat.le_succ d)]
  have h1N : (AC0BBStep.andElim 0 i1).next [.andList rawCfg] = [.andList rawCfg, x1] := rfl
  have h2N : (AC0BBStep.andElim 0 i2).next [.andList rawCfg, x1] = [.andList rawCfg, x1, x2] := rfl
  have hpreV : ac0BBValid (d + 1) cnf [.andList rawCfg] pre = true := by
    dsimp only [pre, ac0BBValid]; rw [h1V, h1N, h2V, h2N]
    dsimp only [x1, x2]; rw [hs'V, hs'N]; simp [AC0BBStep.isValid]
  have hpreR : ac0BBRun [.andList rawCfg] pre = [.andList rawCfg, f] := by
    simp only [pre, ac0BBRun, h1N, h2N]; dsimp only [x1, x2]; rw [hs'N]; rfl
  refine ⟨by rw [hcomp, ac0BBValid_append, hpreV, hpreR, happ.1]; rfl,
    by rw [hcomp, ac0BBRun_append, hpreR, happ.2.1, hRawN], fun m hm => ?_⟩
  rw [hcomp] at hm
  rcases mem_ac0BBTrace_append [.andList rawCfg] pre (ac0AppendFromTwo f) hm with ha | hb
  · simp only [pre, ac0BBTrace, h1N, h2N] at ha
    dsimp only [x1, x2] at ha
    rw [hs'N] at ha
    simp only [AC0BBStep.next, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at ha
    have hx1W : x1.size ≤ W := Nat.le_trans (ac02_mem_size_le_sum rawCfg hx1Mem) hW1
    have hx2W : x2.size ≤ W := Nat.le_trans (ac02_mem_size_le_sum rawCfg hx2Mem) hW1
    have hfW : f.size ≤ W := Nat.le_trans (ac02_mem_size_le_sum _ (by simp)) hW2'
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
       simp only [bbListForall]; repeat' apply And.intro
       all_goals first | exact True.intro | exact hSzRaw | nlinarith)
  · rw [hpreR] at hb
    have hb' := happ.2.2 m hb
    exact ⟨by omega, fun φ hφ => Nat.le_trans (hb'.2 φ hφ) (by nlinarith)⟩

private theorem ac0NilCollect_spec {n d W : Nat} (cnf : CNF n) (rawCfg : List (AC02Formula n))
    (idxs : List Nat) (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hW1 : (rawCfg.map AC02Formula.size).sum ≤ W) (hbd : ∀ i ∈ idxs, i < rawCfg.length)
    (hResW : ((idxs.map fun i => rawCfg.getD i (.const false)).map AC02Formula.size).sum ≤ W) :
    ac0BBValid (d + 1) cnf [.andList rawCfg] ([.andNil] ++ ac0CollectIdxsLoop rawCfg idxs) = true ∧
    ac0BBRun [.andList rawCfg] ([.andNil] ++ ac0CollectIdxsLoop rawCfg idxs) =
      [.andList rawCfg, .andList (idxs.map fun i => rawCfg.getD i (.const false))] ∧
    ∀ m ∈ ac0BBTrace [.andList rawCfg] ([.andNil] ++ ac0CollectIdxsLoop rawCfg idxs),
      m.length ≤ 5 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1 := by
  have hSzRaw : (AC02Formula.andList rawCfg).size ≤ W ^ 2 + W + 1 := by
    simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
  have hnilV : (AC0BBStep.andNil : AC0BBStep n).isValid (d + 1) cnf [.andList rawCfg] = true := by
    simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula, AC02Formula.hasNoXor,
      AC02Formula.hasNoXor.allNoXor, AC02Formula.depth, AC02Formula.depth.maxDepth]
  have hloop := ac0CollectIdxsLoop_spec cnf rawCfg hRawOk hW1 idxs [] hbd (fun _ h => nomatch h) hResW
  simp only [List.nil_append] at hloop
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · rw [ac0BBValid_append]; dsimp only [ac0BBValid, ac0BBRun]; rw [hnilV]
    simp only [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula, List.cons_append,
      List.nil_append, Bool.true_and, hloop.1]
  · rw [ac0BBRun_append]
    simpa [ac0BBRun, AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula] using hloop.2.1
  rcases mem_ac0BBTrace_append [.andList rawCfg] [.andNil] (ac0CollectIdxsLoop rawCfg idxs) hm with
    h1 | h2
  · simp only [ac0BBTrace, AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;>
      (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
       simp only [bbListForall]; repeat' apply And.intro
       all_goals first | exact True.intro | exact hSzRaw | (change 1 + 0 ≤ W ^ 2 + W + 1; omega))
  · simp only [ac0BBRun, AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
      List.cons_append, List.nil_append] at h2
    have hb := hloop.2.2 m h2
    exact ⟨hb.1, fun φ hφ => Nat.le_trans (hb.2 φ hφ) (by nlinarith)⟩

private theorem compileAC0StepPacked_spec {n d W : Nat} (cnf : CNF n)
    (rawCfg : List (AC02Formula n)) (s : AC0BBStep n)
    (hs : s.isValid d cnf rawCfg = true)
    (hRawOk : ∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hNextOk : ∀ φ ∈ s.next rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d)
    (hW1 : (rawCfg.map AC02Formula.size).sum ≤ W)
    (hW2 : ((s.next rawCfg).map AC02Formula.size).sum ≤ W) :
    ac0BBValid (d + 1) cnf [.andList rawCfg] (compileAC0StepPacked rawCfg s) = true ∧
    ac0BBRun [.andList rawCfg] (compileAC0StepPacked rawCfg s) = [.andList (s.next rawCfg)] ∧
    ∀ m ∈ ac0BBTrace [.andList rawCfg] (compileAC0StepPacked rawCfg s),
      m.length ≤ 5 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1 := by
  have hSzRaw : (AC02Formula.andList rawCfg).size ≤ W ^ 2 + W + 1 := by
    simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
  cases s with
  | hyp _ | axK _ _ | axS _ _ _ | axDN _ | axOrIntro _ _ | axExFalso _ _ | andNil =>
      exact ac0Nullary_step_spec cnf rawCfg _ rfl hs hRawOk hNextOk hW1 hW2
  | andElim i k =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hi : rawCfg[i]? with _ | fi
      · simp [hi] at hs
      · rcases fi with _ | _ | _ | fs | _ | _ <;> try (simp [hi] at hs; done)
        simp only [hi, AC0BBStep.formula, AC0BBStep.outFormula, List.getD_eq_getElem?_getD] at hs
        refine ac0Unary_append_spec cnf rawCfg i (.andElim i k) (.andElim 1 k)
          (List.getElem_of_getElem? hi).1 rfl ?_ ?_ rfl hRawOk hNextOk hW1 hW2
        · simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
            List.getD_eq_getElem?_getD, hi, hs.1.1, hs.1.2, Nat.le_trans hs.2 (Nat.le_succ d)]
        · simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
            List.getD_eq_getElem?_getD, hi]
  | orIntro fs i k =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hi : rawCfg[i]? with _ | fi
      · simp [hi] at hs
      · simp only [hi, AC0BBStep.formula, AC0BBStep.outFormula] at hs
        have hfi : fi = fs.getD k (.const false) := Option.some.inj hs.1.1.2
        refine ac0Unary_append_spec cnf rawCfg i (.orIntro fs i k) (.orIntro fs 1 k)
          (List.getElem_of_getElem? hi).1 rfl ?_ ?_ rfl hRawOk hNextOk hW1 hW2
        · simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
            List.getD_eq_getElem?_getD, hi, hfi, hs.1.1.1, hs.1.2,
            Nat.le_trans hs.2 (Nat.le_succ d)]
        · simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula]
  | orCollapse i =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hi : rawCfg[i]? with _ | fi
      · simp [hi] at hs
      · rcases fi with _ | _ | _ | _ | fs | _ <;> try (simp [hi] at hs; done)
        rcases fs with _ | ⟨ψ, rest⟩; · simp [hi] at hs
        simp only [hi, AC0BBStep.formula, AC0BBStep.outFormula] at hs
        refine ac0Unary_append_spec cnf rawCfg i (.orCollapse i) (.orCollapse 1)
          (List.getElem_of_getElem? hi).1 rfl ?_ ?_ rfl hRawOk hNextOk hW1 hW2
        · simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
            List.getD_eq_getElem?_getD, hi, hs.1.1, hs.1.2, Nat.le_trans hs.2 (Nat.le_succ d)]
        · simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
            List.getD_eq_getElem?_getD, hi]
  | mp i j ψ =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hi : rawCfg[i]? with _ | fi <;> rcases hj : rawCfg[j]? with _ | fj <;>
        try (simp [hi, hj] at hs; done)
      rcases fj with _ | _ | _ | _ | gs | _ <;> try (simp [hi, hj] at hs; done)
      rcases gs with _ | ⟨g0, _ | ⟨ψ', _ | _⟩⟩ <;> try (simp [hi, hj] at hs; done)
      rcases g0 with _ | _ | φ' | _ | _ | _ <;> try (simp [hi, hj] at hs; done)
      simp only [hi, hj, AC0BBStep.formula, AC0BBStep.outFormula] at hs
      refine ac0Binary_append_spec cnf rawCfg i j (.mp i j ψ) (.mp 1 2 ψ)
        (List.getElem_of_getElem? hi).1 (List.getElem_of_getElem? hj).1
        rfl ?_ ?_ rfl hRawOk hNextOk hW1 hW2
      · simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
          List.getD_eq_getElem?_getD, hi, hj, hs.1.1, hs.1.2, Nat.le_trans hs.2 (Nat.le_succ d)]
      · simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
          List.getD_eq_getElem?_getD, hi, hj]
  | andMerge i j =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hi : rawCfg[i]? with _ | fi <;> rcases hj : rawCfg[j]? with _ | fj <;>
        try (simp [hi, hj] at hs; done)
      rcases fi with _ | _ | _ | fs | _ | _ <;> try (simp [hi, hj] at hs; done)
      rcases fj with _ | _ | _ | gs | _ | _ <;> try (simp [hi, hj] at hs; done)
      simp only [hi, hj, AC0BBStep.formula, AC0BBStep.outFormula] at hs
      refine ac0Binary_append_spec cnf rawCfg i j (.andMerge i j) (.andMerge 1 2)
        (List.getElem_of_getElem? hi).1 (List.getElem_of_getElem? hj).1
        rfl ?_ ?_ rfl hRawOk hNextOk hW1 hW2
      · simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
          List.getD_eq_getElem?_getD, hi, hj, hs.1.2, Nat.le_trans hs.2 (Nat.le_succ d)]
      · simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
          List.getD_eq_getElem?_getD, hi, hj]
  | orMapHeadRotate i j =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hi : rawCfg[i]? with _ | fi <;> rcases hj : rawCfg[j]? with _ | fj <;>
        try (simp [hi, hj] at hs; done)
      rcases fi with _ | _ | _ | _ | fs | _ <;> try (simp [hi, hj] at hs; done)
      rcases fs with _ | ⟨f0, fs0⟩; · simp [hi, hj] at hs
      rcases fj with _ | _ | _ | _ | gs | _ <;> try (simp [hi, hj] at hs; done)
      rcases gs with _ | ⟨g0, _ | ⟨ψ0, _ | _⟩⟩ <;> try (simp [hi, hj] at hs; done)
      rcases g0 with _ | _ | f0' | _ | _ | _ <;> try (simp [hi, hj] at hs; done)
      simp only [hi, hj, AC0BBStep.formula] at hs
      refine ac0Binary_append_spec cnf rawCfg i j (.orMapHeadRotate i j) (.orMapHeadRotate 1 2)
        (List.getElem_of_getElem? hi).1 (List.getElem_of_getElem? hj).1
        rfl ?_ ?_ rfl hRawOk hNextOk hW1 hW2
      · simp [AC0BBStep.isValid, AC0BBStep.formula, List.getD_eq_getElem?_getD,
          hi, hj, hs.1.1, hs.1.2, Nat.le_trans hs.2 (Nat.le_succ d)]
      · simp [AC0BBStep.next, AC0BBStep.formula, List.getD_eq_getElem?_getD, hi, hj]
  | andIntro idxs fs =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hbd := ac02_zip_all_lt rawCfg idxs fs hs.1.1.1 hs.1.1.2
      have hmap := ac02_zip_all_getD_eq rawCfg idxs fs hs.1.1.1 hs.1.1.2
      have hfMem : AC02Formula.andList fs ∈ (AC0BBStep.andIntro idxs fs).next rawCfg := by
        simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula]
      have hfsW : (fs.map AC02Formula.size).sum ≤ W := by
        have h1 : (AC02Formula.andList fs).size ≤ W := Nat.le_trans (ac02_mem_size_le_sum _ hfMem) hW2
        simp only [AC02Formula.size, ac02_sumSize_eq_sum] at h1; omega
      have hResW' : ((idxs.map fun i => rawCfg.getD i (.const false)).map AC02Formula.size).sum ≤ W := by
        rw [hmap]; exact hfsW
      have hnc := ac0NilCollect_spec cnf rawCfg idxs hRawOk hW1 hbd hResW'
      rw [hmap] at hnc
      have happ := ac0AppendFromTwo_spec cnf rawCfg (.andList fs) hRawOk (hNextOk _ hfMem) hW1 hW2
      refine ⟨by dsimp only [compileAC0StepPacked]; rw [ac0BBValid_append, hnc.1, hnc.2.1, happ.1]; rfl,
        by dsimp only [compileAC0StepPacked]; rw [ac0BBRun_append, hnc.2.1, happ.2.1]; rfl, fun m hm => ?_⟩
      dsimp only [compileAC0StepPacked] at hm
      rcases mem_ac0BBTrace_append [.andList rawCfg] ([.andNil] ++ ac0CollectIdxsLoop rawCfg idxs)
          (ac0AppendFromTwo (.andList fs)) hm with h12 | h3
      · exact hnc.2.2 m h12
      · rw [hnc.2.1] at h3; have hb := happ.2.2 m h3
        exact ⟨by omega, fun φ hφ => Nat.le_trans (hb.2 φ hφ) (by nlinarith)⟩
  | orCases i idxs ψ =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hi : rawCfg[i]? with _ | fi
      · simp [hi] at hs
      · rcases fi with _ | _ | _ | _ | fs | _ <;> try (simp [hi] at hs; done)
        simp only [hi, Bool.and_eq_true, decide_eq_true_eq] at hs
        have hiLt := (List.getElem_of_getElem? hi).1
        have hOrMem : AC02Formula.orList fs ∈ rawCfg := List.mem_of_getElem? hi
        have hOrOk := hRawOk _ hOrMem
        have hOrW : (AC02Formula.orList fs).size ≤ W := Nat.le_trans (ac02_mem_size_le_sum _ hOrMem) hW1
        have hFsW : (fs.map AC02Formula.size).sum ≤ W := by
          simp only [AC02Formula.size, ac02_sumSize_eq_sum] at hOrW; omega
        have hFsLen : fs.length ≤ W := by
          have h2 := ac02_length_le_sumSize fs; simp only [AC02Formula.size] at hOrW; omega
        have hFsOk : ∀ f ∈ fs, f.hasNoXor = true ∧ f.depth ≤ d := fun f hf =>
          ⟨(ac02_allNoXor_eq_true_iff fs).mp hOrOk.1 f hf, by
            have hm := ac02_mem_depth_le_maxDepth fs hf
            have hD : 1 + AC02Formula.depth.maxDepth fs ≤ d := hOrOk.2; omega⟩
        have hPsiOk : ψ.hasNoXor = true ∧ ψ.depth ≤ d := by
          apply hNextOk; simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula]
        have hPsiW : ψ.size ≤ W := Nat.le_trans (ac02_mem_size_le_sum _
          (by simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula])) hW2
        cases idxs with
        | nil =>
            have hfsNil : fs = [] := List.eq_nil_of_length_eq_zero hs.1.1.1.symm
            subst hfsNil
            refine ac0Unary_append_spec cnf rawCfg i (.orCases i [] ψ) (.orCases 1 [] ψ)
              hiLt rfl ?_ ?_ rfl hRawOk hNextOk hW1 hW2
            · simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
                List.getD_eq_getElem?_getD, hi, hPsiOk.1, Nat.le_trans hPsiOk.2 (Nat.le_succ d)]
            · simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula]
        | cons idx0 rest =>
            have happ := ac0AppendFromTwo_spec cnf rawCfg ψ hRawOk hPsiOk hW1 hW2
            have hi' : rawCfg[i]'hiLt = .orList fs := (List.getElem?_eq_some_iff.mp hi).2
            have helV : (AC0BBStep.andElim 0 i).isValid (d + 1) cnf [.andList rawCfg] = true := by
              simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula, hiLt,
                List.getD_eq_getElem?_getD, hi', hOrOk.1, Nat.le_trans hOrOk.2 (Nat.le_succ d)]
            have helN : (AC0BBStep.andElim 0 i).next [.andList rawCfg] = [.andList rawCfg, .orList fs] := by
              simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula, hiLt,
                List.getD_eq_getElem?_getD, hi']
            have hrot := ac0OrRotateLoop_spec cnf rawCfg ψ hRawOk hPsiOk hW1 hPsiW
              (idx0 :: rest) fs 0 hs.1.1.1 (by omega) hFsOk hFsW hs.1.1.2
            simp only [List.append_nil, List.replicate_zero, Nat.zero_add] at hrot
            have hrepCons : List.replicate fs.length ψ = ψ :: List.replicate rest.length ψ := by
              rw [← hs.1.1.1]; rfl
            have hcolV : (AC0BBStep.orCollapse 1).isValid (d + 1) cnf
                [.andList rawCfg, .orList (List.replicate fs.length ψ)] = true := by
              rw [hrepCons]
              simp only [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Bool.and_eq_true,
                List.all_eq_true, decide_eq_true_eq, hPsiOk.1]
              exact ⟨⟨fun _ hz => (List.mem_replicate.mp hz).2, trivial⟩,
                decide_eq_true (Nat.le_trans hPsiOk.2 (Nat.le_succ d))⟩
            have hcolN : (AC0BBStep.orCollapse 1).next [.andList rawCfg, .orList (List.replicate fs.length ψ)] =
                [.andList rawCfg, .orList (List.replicate fs.length ψ), ψ] := by rw [hrepCons]; rfl
            have hRepSz : (AC02Formula.orList (List.replicate fs.length ψ)).size ≤ W ^ 2 + W + 1 := by
              have hrs : ((List.replicate fs.length ψ).map AC02Formula.size).sum = fs.length * ψ.size := by
                simp [List.map_replicate, List.sum_replicate]
              have hmul : fs.length * ψ.size ≤ W * W := Nat.mul_le_mul hFsLen hPsiW
              simp only [AC02Formula.size, ac02_sumSize_eq_sum, hrs]; rw [Nat.pow_two]; omega
            let mid : List (AC0BBStep n) := [.orCollapse 1, .erase [0, 2]]
            have hmidV : ac0BBValid (d + 1) cnf [.andList rawCfg, .orList (List.replicate fs.length ψ)] mid = true := by
              dsimp only [mid, ac0BBValid]; rw [hcolV, hcolN]; simp [AC0BBStep.isValid]
            have hmidR : ac0BBRun [.andList rawCfg, .orList (List.replicate fs.length ψ)] mid =
                [.andList rawCfg, ψ] := by simp only [mid, ac0BBRun, hcolN]; rfl
            have h1V : ac0BBValid (d + 1) cnf [.andList rawCfg] [.andElim 0 i] = true := by
              simp [ac0BBValid, helV]
            have h1R : ac0BBRun [.andList rawCfg] [.andElim 0 i] = [.andList rawCfg, .orList fs] := helN
            refine ⟨?_, ?_, fun m' hm' => ?_⟩
            · dsimp only [compileAC0StepPacked]; dsimp only [mid] at hmidV hmidR
              simp only [ac0BBValid_append, ac0BBRun_append]
              rw [h1V, h1R, hrot.1, hrot.2.1, hmidV, hmidR, happ.1]; rfl
            · dsimp only [compileAC0StepPacked]; dsimp only [mid] at hmidR
              rw [ac0BBRun_append, ac0BBRun_append, ac0BBRun_append, h1R, hrot.2.1, hmidR,
                happ.2.1]; rfl
            dsimp only [compileAC0StepPacked] at hm'
            rcases mem_ac0BBTrace_append [.andList rawCfg]
                (([.andElim 0 i] ++ ac0OrRotateLoop (idx0 :: rest)) ++ mid) (ac0AppendFromTwo ψ) hm' with h123 | h4
            · rcases mem_ac0BBTrace_append [.andList rawCfg]
                  ([.andElim 0 i] ++ ac0OrRotateLoop (idx0 :: rest)) mid h123 with h12 | h3
              · rcases mem_ac0BBTrace_append [.andList rawCfg] [.andElim 0 i]
                    (ac0OrRotateLoop (idx0 :: rest)) h12 with h1 | h2
                · simp only [ac0BBTrace, helN, List.mem_cons, List.not_mem_nil, or_false] at h1
                  rcases h1 with rfl | rfl <;>
                    (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
                     simp only [bbListForall]; repeat' apply And.intro
                     all_goals first | exact True.intro | exact hSzRaw | omega)
                · simp only [ac0BBRun, helN] at h2; have hb := hrot.2.2 m' h2; exact ⟨by omega, hb.2⟩
              · rw [ac0BBRun_append] at h3; simp only [ac0BBRun, helN] at h3; rw [hrot.2.1] at h3
                dsimp only [mid, ac0BBTrace] at h3; rw [hcolN] at h3
                simp only [AC0BBStep.next, List.map_cons, List.map_nil, List.getD_cons_zero,
                  List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at h3
                rcases h3 with rfl | rfl | rfl <;>
                  (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
                   simp only [bbListForall]; repeat' apply And.intro
                   all_goals first | exact True.intro | exact hSzRaw | exact hRepSz | nlinarith)
            · rw [ac0BBRun_append, ac0BBRun_append] at h4; simp only [ac0BBRun, helN] at h4
              rw [hrot.2.1, hmidR] at h4
              have hb := happ.2.2 m' h4; exact ⟨by omega, fun φ hφ => Nat.le_trans (hb.2 φ hφ) (by nlinarith)⟩
  | erase keep =>
      simp only [AC0BBStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      let res := keep.map (fun i => rawCfg.getD i (.const false))
      have hnc := ac0NilCollect_spec cnf rawCfg keep hRawOk hW1 hs.2 hW2
      have hSzRes : (AC02Formula.andList res).size ≤ W ^ 2 + W + 1 := by
        dsimp only [AC0BBStep.next] at hW2; dsimp only [res]
        simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · dsimp only [compileAC0StepPacked]; rw [ac0BBValid_append, hnc.1, hnc.2.1]
        simp [ac0BBValid, AC0BBStep.isValid]
      · dsimp only [compileAC0StepPacked]; rw [ac0BBRun_append, hnc.2.1]; rfl
      dsimp only [compileAC0StepPacked] at hm
      rcases mem_ac0BBTrace_append [.andList rawCfg] ([.andNil] ++ ac0CollectIdxsLoop rawCfg keep)
          [.erase [1]] hm with h12 | h3
      · exact hnc.2.2 m h12
      · rw [hnc.2.1] at h3
        simp only [ac0BBTrace, AC0BBStep.next, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl <;>
          (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
           simp only [bbListForall]; repeat' apply And.intro
           all_goals first | exact True.intro | exact hSzRaw | exact hSzRes)

/-- Sequential compiler for `List (AC0BBStep n)` maintaining `[.andList rawCfg]` at depth
`≤ d + 1` and formula count `≤ 5`. -/
def compileAC0StepsAux {n : Nat} (rawCfg : List (AC02Formula n)) :
    List (AC0BBStep n) → List (AC0BBStep n)
  | [] => []
  | s :: ss => compileAC0StepPacked rawCfg s ++ compileAC0StepsAux (s.next rawCfg) ss

private theorem compileAC0StepsAux_length_le {n d W : Nat} (cnf : CNF n) :
    ∀ (ss : List (AC0BBStep n)) (rawCfg : List (AC02Formula n)),
      ac0BBValid d cnf rawCfg ss = true →
      (∀ m ∈ ac0BBTrace rawCfg ss, (m.map AC02Formula.size).sum ≤ W) →
      (compileAC0StepsAux rawCfg ss).length ≤ ss.length * (4 * W + 9)
  | [], _, _, _ => Nat.zero_le _
  | s :: ss, rawCfg, hv, htr => by
      simp only [ac0BBValid, Bool.and_eq_true] at hv
      have hW1 : (rawCfg.map AC02Formula.size).sum ≤ W := htr rawCfg (ac02_mem_trace_head _ _)
      have hW2 : ((s.next rawCfg).map AC02Formula.size).sum ≤ W :=
        htr (s.next rawCfg) (List.mem_cons_of_mem _ (ac02_mem_trace_head _ _))
      have hhead := compileAC0StepPacked_length_le cnf rawCfg s hv.1 hW1 hW2
      have ih := compileAC0StepsAux_length_le cnf ss (s.next rawCfg) hv.2
        fun m hm => htr m (List.mem_cons_of_mem _ hm)
      simp only [compileAC0StepsAux, List.length_append, List.length_cons]
      rw [Nat.succ_mul]; omega

private theorem compileAC0StepsAux_spec {n d W : Nat} (cnf : CNF n) :
    ∀ (ss : List (AC0BBStep n)) (rawCfg : List (AC02Formula n)),
      ac0BBValid d cnf rawCfg ss = true →
      (∀ φ ∈ rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d) →
      (∀ m ∈ ac0BBTrace rawCfg ss, (m.map AC02Formula.size).sum ≤ W) →
      ac0BBValid (d + 1) cnf [.andList rawCfg] (compileAC0StepsAux rawCfg ss) = true ∧
      ac0BBRun [.andList rawCfg] (compileAC0StepsAux rawCfg ss) = [.andList (ac0BBRun rawCfg ss)] ∧
      ∀ m ∈ ac0BBTrace [.andList rawCfg] (compileAC0StepsAux rawCfg ss),
        m.length ≤ 5 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1
  | [], rawCfg, _, hRawOk, htr => by
      simp only [compileAC0StepsAux, ac0BBValid, ac0BBRun, ac0BBTrace, List.mem_singleton]
      refine ⟨trivial, trivial, fun m hm => ?_⟩
      subst hm
      have hW1 : (rawCfg.map AC02Formula.size).sum ≤ W := htr rawCfg (ac02_mem_trace_head _ _)
      have hSz : (AC02Formula.andList rawCfg).size ≤ W ^ 2 + W + 1 := by
        simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
      refine ⟨by simp, fun φ hφ => ?_⟩
      obtain rfl := List.mem_singleton.mp hφ; exact hSz
  | s :: ss, rawCfg, hv, hRawOk, htr => by
      simp only [ac0BBValid, Bool.and_eq_true] at hv
      have hNextOk : ∀ φ ∈ s.next rawCfg, φ.hasNoXor = true ∧ φ.depth ≤ d := by
        have hvAll : ac0BBValid d cnf rawCfg (s :: ss) = true := by
          simp only [ac0BBValid, Bool.and_eq_true]
          exact hv
        exact ac0BB_hasNoXor_and_depth_le rawCfg (s :: ss) hvAll hRawOk (s.next rawCfg)
          (List.mem_cons_of_mem _ (ac02_mem_trace_head _ _))
      have hW1 : (rawCfg.map AC02Formula.size).sum ≤ W := htr rawCfg (ac02_mem_trace_head _ _)
      have hW2 : ((s.next rawCfg).map AC02Formula.size).sum ≤ W :=
        htr (s.next rawCfg) (List.mem_cons_of_mem _ (ac02_mem_trace_head _ _))
      have hstep := compileAC0StepPacked_spec cnf rawCfg s hv.1 hRawOk hNextOk hW1 hW2
      have ih := compileAC0StepsAux_spec cnf ss (s.next rawCfg) hv.2 hNextOk
        fun m hm => htr m (List.mem_cons_of_mem _ hm)
      refine ⟨?_, ?_, fun m hm => ?_⟩
      · dsimp only [compileAC0StepsAux]
        rw [ac0BBValid_append, hstep.1, hstep.2.1, ih.1]; rfl
      · dsimp only [compileAC0StepsAux]
        have hr : ac0BBRun rawCfg (s :: ss) = ac0BBRun (s.next rawCfg) ss := rfl
        rw [hr, ac0BBRun_append, hstep.2.1, ih.2.1]
      dsimp only [compileAC0StepsAux] at hm
      rcases mem_ac0BBTrace_append [.andList rawCfg] (compileAC0StepPacked rawCfg s)
          (compileAC0StepsAux (s.next rawCfg) ss) hm with ha | hb
      · exact hstep.2.2 m ha
      · rw [hstep.2.1] at hb; exact ih.2.2 m hb

private def findAC0BotIdx {n : Nat} : List (AC02Formula n) → Nat
  | [] => 0
  | φ :: fs => if φ = .orList [] then 0 else findAC0BotIdx fs + 1

private theorem findAC0BotIdx_spec {n : Nat} :
    ∀ fs : List (AC02Formula n), (.orList [] : AC02Formula n) ∈ fs →
      ∃ hk : findAC0BotIdx fs < fs.length, fs[findAC0BotIdx fs]'hk = .orList []
  | [], h => nomatch h
  | φ :: fs, h => by
      dsimp only [findAC0BotIdx]
      split
      · case isTrue hEq => exact ⟨Nat.zero_lt_succ _, hEq⟩
      · case isFalse hNe =>
          obtain ⟨hk, hval⟩ := findAC0BotIdx_spec fs
            (List.mem_cons.mp h |>.elim (fun heq => absurd heq.symm hNe) id)
          exact ⟨Nat.succ_lt_succ hk, hval⟩

/-- **Depth-Bump Constant (`≤ 5`) Formula-Space Collapse for Bounded-Depth `AC⁰`-Frege
(`ac0Frege_depth_bump_constant_formula_space`, `100%` choice-free `[propext, Quot.sound]`):**
Every depth-`d` `AC0FregeBlackboardDeriv d cnf` of step time `T = π.stepTime` and raw total symbol
space `W = π.rawTotalSymbolSpace` (with arbitrary formula count) compiles to a depth-`(d + 1)`
`AC0FregeBlackboardDeriv (d + 1) cnf` achieving:
- `b.formulaSpace ≤ b.slotFormulaSpace ≤ 5`,
- `b.stepTime ≤ T * (4 * W + 9) + 3`, and
- `b.totalSymbolSpace ≤ 5 * W ^ 2 + 5 * W + 5` (`O(W ^ 2)`). -/
def ac0Frege_depth_bump_constant_formula_space {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) :
    { b : AC0FregeBlackboardDeriv (d + 1) cnf //
      b.formulaSpace ≤ 5 ∧
      b.slotFormulaSpace ≤ 5 ∧
      b.stepTime ≤ π.stepTime * (4 * π.rawTotalSymbolSpace + 9) + 3 ∧
      b.totalSymbolSpace ≤ 5 * π.rawTotalSymbolSpace ^ 2 + 5 * π.rawTotalSymbolSpace + 5 } := by
  let W := π.rawTotalSymbolSpace
  have htrW : ∀ m ∈ ac0BBTrace [] π.steps, (m.map AC02Formula.size).sum ≤ W :=
    fun m hm => mem_le_bbTraceMax (bbRawTotalSymSpace AC02Formula.size) hm
  let stEnd := ac0BBRun [] π.steps
  let k := findAC0BotIdx stEnd
  have hk : k < stEnd.length := (findAC0BotIdx_spec stEnd π.derives_bot).1
  have hbotK : stEnd[k]'hk = .orList [] := (findAC0BotIdx_spec stEnd π.derives_bot).2
  have hSzEnd : (AC02Formula.andList stEnd).size ≤ W ^ 2 + W + 1 := by
    have hEndW : (stEnd.map AC02Formula.size).sum ≤ W := htrW stEnd (ac0BBRun_mem_trace [] π.steps)
    simp only [AC02Formula.size, ac02_sumSize_eq_sum]; nlinarith
  let sInit : List (AC0BBStep n) := [.andNil]
  let sBody := compileAC0StepsAux [] π.steps
  let sEnd : List (AC0BBStep n) := [.andElim 0 k, .erase [1]]
  have hinitV : ac0BBValid (d + 1) cnf [] sInit = true := by
    simp [sInit, ac0BBValid, AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
      AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, AC02Formula.depth,
      AC02Formula.depth.maxDepth]
  have hinitR : ac0BBRun [] sInit = [.andList []] := rfl
  have hbody := compileAC0StepsAux_spec cnf π.steps [] π.valid (fun _ h => nomatch h) htrW
  have helV : (AC0BBStep.andElim 0 k).isValid (d + 1) cnf [.andList stEnd] = true := by
    simp [AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula, hk,
      List.getD_eq_getElem?_getD, hbotK, AC02Formula.hasNoXor,
      AC02Formula.hasNoXor.allNoXor, AC02Formula.depth, AC02Formula.depth.maxDepth]
  have helN : (AC0BBStep.andElim 0 k).next [.andList stEnd] = [.andList stEnd, .orList []] := by
    simp [AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula, hk, List.getD_eq_getElem?_getD,
      hbotK]
  have hvalEnd : ac0BBValid (d + 1) cnf [.andList stEnd] sEnd = true := by
    dsimp only [sEnd, ac0BBValid]; rw [helV, helN]; simp [AC0BBStep.isValid]
  have hrunEnd : ac0BBRun [.andList stEnd] sEnd = [.orList []] := by
    dsimp only [sEnd, ac0BBRun]; rw [helN]; rfl
  let allSteps := sInit ++ sBody ++ sEnd
  have hvalAll : ac0BBValid (d + 1) cnf [] allSteps = true := by
    dsimp only [allSteps, sBody]; dsimp only [stEnd] at hvalEnd
    simp only [ac0BBValid_append, ac0BBRun_append, hinitV, hinitR, hbody.1, hbody.2.1,
      hvalEnd, Bool.true_and]
  have hrunAll : ac0BBRun [] allSteps = [.orList []] := by
    dsimp only [allSteps, sBody]; dsimp only [stEnd] at hrunEnd
    simp only [ac0BBRun_append, hinitR, hbody.2.1, hrunEnd]
  let b : AC0FregeBlackboardDeriv (d + 1) cnf :=
    { steps := allSteps, valid := hvalAll
      derives_bot := by rw [hrunAll]; exact List.mem_singleton.mpr rfl }
  have hbound : ∀ m ∈ ac0BBTrace [] allSteps, m.length ≤ 5 ∧ ∀ φ ∈ m, φ.size ≤ W ^ 2 + W + 1 := by
    intro m hm
    rcases mem_ac0BBTrace_append [] (sInit ++ sBody) sEnd hm with h12 | h3
    · rcases mem_ac0BBTrace_append [] sInit sBody h12 with h1 | h2
      · simp only [sInit, ac0BBTrace, AC0BBStep.next, AC0BBStep.formula, AC0BBStep.outFormula,
          List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        · exact ⟨by simp, fun _ h => nomatch h⟩
        · refine ⟨by simp, fun φ hφ => ?_⟩
          obtain rfl := List.mem_singleton.mp hφ
          simp [AC02Formula.size, AC02Formula.size.sumSize]
      · rw [hinitR] at h2; exact hbody.2.2 m h2
    · dsimp only [sBody] at h3; dsimp only [stEnd] at helN hSzEnd
      rw [ac0BBRun_append, hinitR, hbody.2.1] at h3
      dsimp only [sEnd, ac0BBTrace] at h3
      rw [helN] at h3
      simp only [AC0BBStep.next, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at h3
      have hOrNilSz : (AC02Formula.orList ([] : List (AC02Formula n))).size ≤ W ^ 2 + W + 1 := by
        change 1 + 0 ≤ W ^ 2 + W + 1; omega
      rcases h3 with rfl | rfl | rfl <;>
        (refine ⟨by simp, (forall_mem_iff_bbListForall _ _).mpr ?_⟩
         simp only [bbListForall]; repeat' apply And.intro
         all_goals first | exact True.intro | exact hSzEnd | exact hOrNilSz)
  have hslot : b.slotFormulaSpace ≤ 5 := bbTraceMax_le List.length _ _ fun m hm => (hbound m hm).1
  have hsymRaw : b.rawTotalSymbolSpace ≤ 5 * W ^ 2 + 5 * W + 5 := by
    apply bbTraceMax_le
    intro m hm
    have hb := hbound m hm
    have hsum := list_sum_le_mul_of_mem AC02Formula.size (W ^ 2 + W + 1) m hb.2
    exact Nat.le_trans hsum (Nat.le_trans (Nat.mul_le_mul_right _ hb.1) (by omega))
  have htime : b.stepTime ≤ π.stepTime * (4 * W + 9) + 3 := by
    have hbLen := compileAC0StepsAux_length_le cnf π.steps [] π.valid htrW
    dsimp only [b, AC0FregeBlackboardDeriv.stepTime, allSteps, sInit, sBody, sEnd]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  exact ⟨b, Nat.le_trans b.formulaSpace_le_slot hslot, hslot, htime,
    Nat.le_trans b.totalSymbolSpace_le_raw hsymRaw⟩

end PNP.ConstantFormulaSpaceFregeAndAC0


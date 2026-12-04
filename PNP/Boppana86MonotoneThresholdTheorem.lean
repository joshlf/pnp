/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Boppana86MonotoneDepthCircuitCore
import PNP.Boppana86ThresholdCollapseCore

/-!
# Boppana (1986): Flagship Monotone Threshold Lower Bounds, Matching Upper Bounds, and Witnesses

This module establishes the flagship theorems of
Ravi B. Boppana, *"Threshold functions and bounded depth monotone circuits"*,
*Journal of Computer and System Sciences* 32(2):222–229 (1986),
`doi:10.1016/0022-0000(86)90027-9` (preliminary *STOC '84*, pp. 475–479,
`doi:10.1145/800057.808716`), together with matching bounded-depth upper bounds (following
Klawe–Paul–Pippenger–Yannakakis 1984 and Boppana 1986) and concrete sharpness witnesses.

## Main Results

1. **Circuit-Model Compilation (`Section 1`):**
   - `monAC0ToDAG`: compiles any gate-rooted `MonAC0 n` tree into a well-formed `MonDAG n`
     with the same semantics, `gateCount ≤ C.gateCount`, and `depth ≤ C.depth`.
   - `layeredMonAC0ToDAG`: compiles any single-output `LayeredMonAC0 n d topOr 1` into a
     well-formed `MonDAG n` with the same semantics, exact `gateCount = C.gateCount`, and
     `depth ≤ d`.
2. **Flagship Monotone Lower Bounds (`Section 2`):**
   - `boppana86_majority_monAC0_exp_lb` and `boppana86_majority_layeredMonAC0_exp_lb`:
     every depth-`d` (`d ≥ 2`) monotone circuit computing `MAJ_n` has size at least
     `exp((1 / 8192) * n ^ (1 / (d - 1)))`.
   - `boppana86_threshold_k_monAC0_lb` and `boppana86_threshold_k_layeredMonAC0_lb`:
     every depth-`d` (`d ≥ 2`) monotone circuit computing `Th_k^n` (`1 ≤ k ≤ n / 2`) has
     size at least `exp((1 / 4096) * k ^ (1 / (d - 1)))`, plus exact `C(n, k)` and
     `C(n, k - 1)` optimality at depth `2`.
3. **Matching Bounded-Depth Upper Bound and Depth-Hierarchy Tradeoff (`Section 3`):**
   - `boppana86_threshold_k_monAC0_ub`: explicit depth-`d` (`d ≥ 2`) monotone circuit for
     `Th_k^n` (`1 ≤ k ≤ n`) of size `≤ exp(O_d(k^{1/(d-1)} · log(n + 2)))` constructed via
     low-load hash families and alternating polarity flattening.
   - `boppana86_monotone_threshold_depth_tradeoff`: packages the matching lower and upper
     bounds together with an explicit depth-3 `O(2^{n/2})` vs. depth-2 `C(n, ⌊n/2⌋)`
     exponential savings separation for `MAJ_n`.
4. **Concrete Non-Vacuity and Sharpness Witnesses (`Section 4`):**
   - Exact depth-2 optimality witnesses for `MAJ_3` (`C(3, 2) = 3`), `MAJ_5` (`C(5, 3) = 10`),
     and `Th_2^4` (`C(4, 2) = 6`).
   - Explicit depth-3 vs. depth-2 savings witness on `MAJ_15` (`≤ 394` gates at depth 3 vs.
     `≥ 6,435 = C(15, 8)` terms/clauses at depth 2).
   - Sharpness endpoints `k = 1` (`OR_n`) and `k = n` (`AND_n`) computed by a single gate.
-/

namespace PNP.Boppana86

open Finset
open scoped Classical

/-! ## Section 1: Compiling `MonAC0` and `LayeredMonAC0` into `MonDAG` -/

/-- Well-formedness predicate for a raw list of `MonDAGGate n`: every gate references only
strictly earlier gate indices. -/
def GatesWF {n : ℕ} (gs : List (MonDAGGate n)) : Prop :=
  ∀ i (hi : i < gs.length), ∀ j ∈ (gs[i]'hi).wires, j < i

private theorem monDAG_evalAll_prefix {n : ℕ} (gs₁ gs₂ : List (MonDAGGate n)) (x : Fin n → Bool)
    (i : ℕ) (hi : i < gs₁.length) :
    (MonDAG.evalAll (gs₁ ++ gs₂) x).getD i false = (MonDAG.evalAll gs₁ x).getD i false := by
  have htake : (MonDAG.evalAll (gs₁ ++ gs₂) x).take gs₁.length = MonDAG.evalAll gs₁ x := by
    unfold MonDAG.evalAll
    rw [List.foldl_append]
    have hlen : (gs₁.foldl (fun prev g => prev ++ [g.evalStep x prev]) []).length = gs₁.length := by
      rw [foldl_append_length]; simp
    have hpref : ∀ (rest : List (MonDAGGate n)) (acc : List Bool),
        (rest.foldl (fun prev g => prev ++ [g.evalStep x prev]) acc).take acc.length = acc := by
      intro rest
      induction rest with
      | nil => intro acc; simp
      | cons g rest ih =>
          intro acc
          simp only [List.foldl_cons]
          have h1 := ih (acc ++ [g.evalStep x acc])
          calc (rest.foldl (fun prev g => prev ++ [g.evalStep x prev])
                  (acc ++ [g.evalStep x acc])).take acc.length
              = ((rest.foldl (fun prev g => prev ++ [g.evalStep x prev])
                    (acc ++ [g.evalStep x acc])).take (acc ++ [g.evalStep x acc]).length).take
                    acc.length := by
                  rw [List.take_take, Nat.min_eq_left (by simp)]
            _ = (acc ++ [g.evalStep x acc]).take acc.length := by rw [h1]
            _ = acc := by rw [List.take_append_of_le_length le_rfl, List.take_length]
    simpa [hlen] using hpref gs₂ (gs₁.foldl (fun prev g => prev ++ [g.evalStep x prev]) [])
  have h1 : i < (MonDAG.evalAll gs₁ x).length := by
    unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
  have h2 : i < (MonDAG.evalAll (gs₁ ++ gs₂) x).length := by
    unfold MonDAG.evalAll; rw [foldl_append_length]; simp; omega
  simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some]
  have hget : ((MonDAG.evalAll (gs₁ ++ gs₂) x).take gs₁.length)[i]'(by
      rw [htake]; exact h1) = (MonDAG.evalAll (gs₁ ++ gs₂) x)[i]'h2 :=
    List.getElem_take
  rw [← hget]
  congr 1

private theorem monDAG_depths_prefix {n : ℕ} (gs₁ gs₂ : List (MonDAGGate n))
    (i : ℕ) (hi : i < gs₁.length) :
    (MonDAG.depths (gs₁ ++ gs₂)).getD i 0 = (MonDAG.depths gs₁).getD i 0 := by
  have htake : (MonDAG.depths (gs₁ ++ gs₂)).take gs₁.length = MonDAG.depths gs₁ := by
    unfold MonDAG.depths
    rw [List.foldl_append]
    have hlen : (gs₁.foldl (fun ds g => ds ++ [g.depthStep ds]) []).length = gs₁.length := by
      rw [foldl_append_length]; simp
    have hpref : ∀ (rest : List (MonDAGGate n)) (acc : List ℕ),
        (rest.foldl (fun ds g => ds ++ [g.depthStep ds]) acc).take acc.length = acc := by
      intro rest
      induction rest with
      | nil => intro acc; simp
      | cons g rest ih =>
          intro acc
          simp only [List.foldl_cons]
          have h1 := ih (acc ++ [g.depthStep acc])
          calc (rest.foldl (fun ds g => ds ++ [g.depthStep ds])
                  (acc ++ [g.depthStep acc])).take acc.length
              = ((rest.foldl (fun ds g => ds ++ [g.depthStep ds])
                    (acc ++ [g.depthStep acc])).take (acc ++ [g.depthStep acc]).length).take
                    acc.length := by
                  rw [List.take_take, Nat.min_eq_left (by simp)]
            _ = (acc ++ [g.depthStep acc]).take acc.length := by rw [h1]
            _ = acc := by rw [List.take_append_of_le_length le_rfl, List.take_length]
    simpa [hlen] using hpref gs₂ (gs₁.foldl (fun ds g => ds ++ [g.depthStep ds]) [])
  have h1 : i < (MonDAG.depths gs₁).length := by
    unfold MonDAG.depths; rw [foldl_append_length]; simp; omega
  have h2 : i < (MonDAG.depths (gs₁ ++ gs₂)).length := by
    unfold MonDAG.depths; rw [foldl_append_length]; simp; omega
  simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some]
  have hget : ((MonDAG.depths (gs₁ ++ gs₂)).take gs₁.length)[i]'(by
      rw [htake]; exact h1) = (MonDAG.depths (gs₁ ++ gs₂))[i]'h2 :=
    List.getElem_take
  rw [← hget]
  congr 1

private theorem monDAG_evalAll_append_one {n : ℕ} (gs : List (MonDAGGate n)) (g : MonDAGGate n)
    (x : Fin n → Bool) :
    (MonDAG.evalAll (gs ++ [g]) x).getD gs.length false = g.evalStep x (MonDAG.evalAll gs x) := by
  unfold MonDAG.evalAll
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun prev g => prev ++ [g.evalStep x prev]) []).length = gs.length := by
    rw [foldl_append_length]; simp
  simp only [List.getD, List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem monDAG_depths_append_one {n : ℕ} (gs : List (MonDAGGate n)) (g : MonDAGGate n) :
    (MonDAG.depths (gs ++ [g])).getD gs.length 0 = g.depthStep (MonDAG.depths gs) := by
  unfold MonDAG.depths
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun ds g => ds ++ [g.depthStep ds]) []).length = gs.length := by
    rw [foldl_append_length]; simp
  simp only [List.getD, List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem gatesWF_append_one {n : ℕ} {gs : List (MonDAGGate n)} {g : MonDAGGate n}
    (hwf : GatesWF gs) (hg : ∀ j ∈ g.wires, j < gs.length) :
    GatesWF (gs ++ [g]) := by
  intro i hi j hj
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt] at hj
    exact hwf i hlt j hj
  · have heq : i = gs.length := by omega
    subst heq
    rw [List.getElem_append_right le_rfl] at hj
    simp only [Nat.sub_self, List.getElem_cons_zero] at hj
    exact hg j hj

private theorem list_getD_eq_of_lt {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d₁ d₂ : α) : l.getD i d₁ = l.getD i d₂ := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

mutual
  /-- Compile a `MonAC0 n` circuit by appending gates onto `acc`, returning `(acc', outIdx)`.
  When `C` is a gate (`andGate`/`orGate`), appends at most `C.gateCount` gates of depth
  at most `C.depth`. -/
  def compileMonAC0 {n : ℕ} : MonAC0 n → List (MonDAGGate n) → List (MonDAGGate n) × ℕ
    | .const false, acc => (acc ++ [{ isOr := true, vars := [], wires := [] }], acc.length)
    | .const true, acc => (acc ++ [{ isOr := false, vars := [], wires := [] }], acc.length)
    | .var i, acc => (acc ++ [{ isOr := true, vars := [i], wires := [] }], acc.length)
    | .andGate cs, acc =>
        match compileMonAC0Children false cs acc with
        | none => (acc ++ [{ isOr := true, vars := [], wires := [] }], acc.length)
        | some (acc', vars, wires) =>
            (acc' ++ [{ isOr := false, vars := vars, wires := wires }], acc'.length)
    | .orGate cs, acc =>
        match compileMonAC0Children true cs acc with
        | none => (acc ++ [{ isOr := false, vars := [], wires := [] }], acc.length)
        | some (acc', vars, wires) =>
            (acc' ++ [{ isOr := true, vars := vars, wires := wires }], acc'.length)

  /-- Compile a list of children of an `OR` (`isOr = true`) or `AND` (`isOr = false`) gate.
  Returns `none` if a short-circuiting constant is encountered; otherwise returns the extended
  gate list together with direct input variables and compiled child gate indices. -/
  def compileMonAC0Children {n : ℕ} (isOr : Bool) :
      List (MonAC0 n) → List (MonDAGGate n) →
        Option (List (MonDAGGate n) × List (Fin n) × List ℕ)
    | [], acc => some (acc, [], [])
    | .const b :: cs, acc =>
        if b = isOr then none
        else compileMonAC0Children isOr cs acc
    | .var i :: cs, acc =>
        match compileMonAC0Children isOr cs acc with
        | none => none
        | some (acc', vars, wires) => some (acc', i :: vars, wires)
    | c@(.andGate _) :: cs, acc =>
        let res := compileMonAC0 c acc
        match compileMonAC0Children isOr cs res.1 with
        | none => none
        | some (acc', vars, wires) => some (acc', vars, res.2 :: wires)
    | c@(.orGate _) :: cs, acc =>
        let res := compileMonAC0 c acc
        match compileMonAC0Children isOr cs res.1 with
        | none => none
        | some (acc', vars, wires) => some (acc', vars, res.2 :: wires)
end

/-- Semantic and structural invariant for `compileMonAC0`. -/
def CompileInv {n : ℕ} (C : MonAC0 n) (acc acc' : List (MonDAGGate n)) (idx : ℕ) : Prop :=
  (∃ ext, acc' = acc ++ ext) ∧
  GatesWF acc' ∧
  acc.length ≤ idx ∧
  idx < acc'.length ∧
  acc'.length ≤ acc.length + max 1 C.gateCount ∧
  (∀ i, acc.length ≤ i → i < acc'.length → (MonDAG.depths acc').getD i 0 ≤ max 1 C.depth) ∧
  (∀ x, (MonDAG.evalAll acc' x).getD idx false = C.eval x)

/-- Semantic and structural invariant for `compileMonAC0Children`. -/
def ChildrenInv {n : ℕ} (isOr : Bool) (cs : List (MonAC0 n)) (acc : List (MonDAGGate n))
    (res : Option (List (MonDAGGate n) × List (Fin n) × List ℕ)) : Prop :=
  match res with
  | none => ∀ x, (if isOr then MonAC0.evalOr cs x else MonAC0.evalAnd cs x) = isOr
  | some (acc', vars, wires) =>
      (∃ ext, acc' = acc ++ ext) ∧
      GatesWF acc' ∧
      acc'.length ≤ acc.length + MonAC0.gateCountList cs ∧
      (∀ j ∈ wires, j < acc'.length) ∧
      (∀ i, acc.length ≤ i → i < acc'.length →
        (MonDAG.depths acc').getD i 0 ≤ MonAC0.depthList cs) ∧
      (∀ j ∈ wires, (MonDAG.depths acc').getD j 0 ≤ MonAC0.depthList cs) ∧
      (∀ x,
        (if isOr then
            vars.any (fun i => x i) || wires.any (fun j => (MonDAG.evalAll acc' x).getD j false)
          else
            vars.all (fun i => x i) && wires.all (fun j => (MonDAG.evalAll acc' x).getD j true)) =
        (if isOr then MonAC0.evalOr cs x else MonAC0.evalAnd cs x))

private theorem compile_gate_step {n : ℕ} (isOr : Bool) (cs : List (MonAC0 n))
    (acc : List (MonDAGGate n)) (hwf : GatesWF acc)
    (hch : ChildrenInv isOr cs acc (compileMonAC0Children isOr cs acc)) :
    CompileInv (if isOr then .orGate cs else .andGate cs) acc
      (compileMonAC0 (if isOr then .orGate cs else .andGate cs) acc).1
      (compileMonAC0 (if isOr then .orGate cs else .andGate cs) acc).2 := by
  have hgateEq : (if isOr then MonAC0.orGate cs else MonAC0.andGate cs).gateCount =
      1 + MonAC0.gateCountList cs := by cases isOr <;> rfl
  have hdepthEq : (if isOr then MonAC0.orGate cs else MonAC0.andGate cs).depth =
      1 + MonAC0.depthList cs := by cases isOr <;> rfl
  cases hres : compileMonAC0Children isOr cs acc with
  | none =>
      rw [hres] at hch
      have hcomp : compileMonAC0 (if isOr then .orGate cs else .andGate cs) acc =
          (acc ++ [{ isOr := !isOr, vars := [], wires := [] }], acc.length) := by
        cases isOr <;> simp [compileMonAC0, hres]
      rw [hcomp]
      refine ⟨⟨[{ isOr := !isOr, vars := [], wires := [] }], rfl⟩,
        gatesWF_append_one hwf (by simp), le_rfl, by simp, ?_, ?_, ?_⟩
      · simp [hgateEq]
      · intro i hi1 hi2
        simp only [List.length_append, List.length_singleton] at hi2
        have hiEq : i = acc.length := by omega
        subst hiEq
        rw [monDAG_depths_append_one]
        simp [MonDAGGate.depthStep, hdepthEq]
      · intro x
        rw [monDAG_evalAll_append_one]
        have hx := hch x
        cases isOr
        · simp only [Bool.false_eq_true, ↓reduceIte, MonAC0.eval] at hx ⊢
          simp [MonDAGGate.evalStep, hx]
        · simp only [↓reduceIte, MonAC0.eval] at hx ⊢
          simp [MonDAGGate.evalStep, hx]
  | some triple =>
      rcases triple with ⟨acc', vars, wires⟩
      rw [hres] at hch
      rcases hch with ⟨⟨ext, hext⟩, hwf', hlen', hwiresLt, hnewD, hwireD, heval⟩
      let topG : MonDAGGate n := { isOr := isOr, vars := vars, wires := wires }
      have hcomp : compileMonAC0 (if isOr then .orGate cs else .andGate cs) acc =
          (acc' ++ [topG], acc'.length) := by
        cases isOr <;> simp [compileMonAC0, hres, topG]
      rw [hcomp]
      refine ⟨⟨ext ++ [topG], by simp [hext, List.append_assoc]⟩,
        gatesWF_append_one hwf' hwiresLt, by rw [hext, List.length_append]; omega, by simp, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton, hgateEq]; omega
      · intro i hi1 hi2
        simp only [List.length_append, List.length_singleton] at hi2
        by_cases hlt : i < acc'.length
        · rw [monDAG_depths_prefix acc' [topG] i hlt]
          have hd := hnewD i hi1 hlt
          rw [hdepthEq]; omega
        · have hiEq : i = acc'.length := by omega
          subst hiEq
          rw [monDAG_depths_append_one]
          unfold MonDAGGate.depthStep
          have hfold : topG.wires.foldl (fun acc j => max acc ((MonDAG.depths acc').getD j 0)) 0 ≤
              MonAC0.depthList cs :=
            foldl_max_map_le _ _ 0 _ (Nat.zero_le _) hwireD
          rw [hdepthEq]; omega
      · intro x
        rw [monDAG_evalAll_append_one]
        have hx := heval x
        unfold MonDAGGate.evalStep
        cases isOr
        · simp only [topG, Bool.false_eq_true, ↓reduceIte, MonAC0.eval] at hx ⊢
          exact hx
        · simp only [topG, ↓reduceIte, MonAC0.eval] at hx ⊢
          exact hx

private theorem compile_gate_child_step {n : ℕ} (isOr : Bool)
    (c : MonAC0 n) (cs : List (MonAC0 n)) (acc : List (MonDAGGate n))
    (hcGate : 1 ≤ c.gateCount)
    (hcInv : CompileInv c acc (compileMonAC0 c acc).1 (compileMonAC0 c acc).2)
    (hrestInv : ChildrenInv isOr cs (compileMonAC0 c acc).1
      (compileMonAC0Children isOr cs (compileMonAC0 c acc).1)) :
    ChildrenInv isOr (c :: cs) acc
      (match compileMonAC0Children isOr cs (compileMonAC0 c acc).1 with
       | none => none
       | some (acc', vars, wires) => some (acc', vars, (compileMonAC0 c acc).2 :: wires)) := by
  rcases hcInv with ⟨⟨ext1, hext1⟩, hwf1, hidxGe, hidxLt, hlen1, hnewD1, heval1⟩
  have hmaxG : max 1 c.gateCount = c.gateCount := Nat.max_eq_right hcGate
  have hcDepthPos : 1 ≤ c.depth := by
    cases c with
    | const _ => simp [MonAC0.gateCount] at hcGate
    | var _ => simp [MonAC0.gateCount] at hcGate
    | andGate _ => simp [MonAC0.depth]
    | orGate _ => simp [MonAC0.depth]
  have hmaxD : max 1 c.depth = c.depth := Nat.max_eq_right hcDepthPos
  cases hres : compileMonAC0Children isOr cs (compileMonAC0 c acc).1 with
  | none =>
      rw [hres] at hrestInv
      intro x
      have hx := hrestInv x
      cases isOr
      · simp only [Bool.false_eq_true, ↓reduceIte, MonAC0.evalAnd] at hx ⊢
        simp [hx]
      · simp only [↓reduceIte, MonAC0.evalOr] at hx ⊢
        simp [hx]
  | some triple =>
      rcases triple with ⟨acc', vars, wires⟩
      rw [hres] at hrestInv
      rcases hrestInv with ⟨⟨ext2, hext2⟩, hwf', hlen', hwiresLt, hnewD2, hwireD2, heval2⟩
      have hidxLt' : (compileMonAC0 c acc).2 < acc'.length := by
        rw [hext2, List.length_append]; omega
      refine ⟨⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, hwf', ?_, ?_, ?_, ?_, ?_⟩
      · simp only [MonAC0.gateCountList]; omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hidxLt'
        · exact hwiresLt j hj'
      · intro i hi1 hi2
        by_cases hlt1 : i < (compileMonAC0 c acc).1.length
        · rw [hext2, monDAG_depths_prefix _ ext2 i hlt1]
          have hd1 := hnewD1 i hi1 hlt1
          simp only [MonAC0.depthList]; omega
        · have hd2 := hnewD2 i (Nat.le_of_not_lt hlt1) hi2
          simp only [MonAC0.depthList]; omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · rw [hext2, monDAG_depths_prefix _ ext2 _ hidxLt]
          have hd1 := hnewD1 _ hidxGe hidxLt
          simp only [MonAC0.depthList]; omega
        · have hd2 := hwireD2 j hj'
          simp only [MonAC0.depthList]; omega
      · intro x
        have hidxEval : (MonDAG.evalAll acc' x).getD (compileMonAC0 c acc).2 false = c.eval x := by
          rw [hext2, monDAG_evalAll_prefix _ ext2 x _ hidxLt, heval1 x]
        have hidxLen : (compileMonAC0 c acc).2 < (MonDAG.evalAll acc' x).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp; exact hidxLt'
        have hx2 := heval2 x
        cases isOr
        · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, MonAC0.evalAnd] at hx2 ⊢
          rw [list_getD_eq_of_lt (MonDAG.evalAll acc' x) hidxLen true false, hidxEval, ← hx2]
          exact Bool.and_left_comm _ _ _
        · simp only [↓reduceIte, List.any_cons, MonAC0.evalOr] at hx2 ⊢
          rw [hidxEval, ← hx2]
          exact Bool.or_left_comm _ _ _

mutual
  private theorem compileMonAC0_inv {n : ℕ} :
      (C : MonAC0 n) → (acc : List (MonDAGGate n)) → GatesWF acc →
        CompileInv C acc (compileMonAC0 C acc).1 (compileMonAC0 C acc).2
    | .const false, acc, hwf => by
        simp only [compileMonAC0, CompileInv]
        refine ⟨⟨[{ isOr := true, vars := [], wires := [] }], rfl⟩,
          gatesWF_append_one hwf (by simp), le_rfl, by simp, by simp [MonAC0.gateCount], ?_, ?_⟩
        · intro i hi1 hi2
          simp only [List.length_append, List.length_singleton] at hi2
          have hiEq : i = acc.length := by omega
          subst hiEq
          rw [monDAG_depths_append_one]
          simp [MonDAGGate.depthStep, MonAC0.depth]
        · intro x
          rw [monDAG_evalAll_append_one]
          simp [MonDAGGate.evalStep, MonAC0.eval]
    | .const true, acc, hwf => by
        simp only [compileMonAC0, CompileInv]
        refine ⟨⟨[{ isOr := false, vars := [], wires := [] }], rfl⟩,
          gatesWF_append_one hwf (by simp), le_rfl, by simp, by simp [MonAC0.gateCount], ?_, ?_⟩
        · intro i hi1 hi2
          simp only [List.length_append, List.length_singleton] at hi2
          have hiEq : i = acc.length := by omega
          subst hiEq
          rw [monDAG_depths_append_one]
          simp [MonDAGGate.depthStep, MonAC0.depth]
        · intro x
          rw [monDAG_evalAll_append_one]
          simp [MonDAGGate.evalStep, MonAC0.eval]
    | .var v, acc, hwf => by
        simp only [compileMonAC0, CompileInv]
        refine ⟨⟨[{ isOr := true, vars := [v], wires := [] }], rfl⟩,
          gatesWF_append_one hwf (by simp), le_rfl, by simp, by simp [MonAC0.gateCount], ?_, ?_⟩
        · intro i hi1 hi2
          simp only [List.length_append, List.length_singleton] at hi2
          have hiEq : i = acc.length := by omega
          subst hiEq
          rw [monDAG_depths_append_one]
          simp [MonDAGGate.depthStep, MonAC0.depth]
        · intro x
          rw [monDAG_evalAll_append_one]
          simp [MonDAGGate.evalStep, MonAC0.eval]
    | .andGate cs, acc, hwf =>
        compile_gate_step false cs acc hwf (compileMonAC0Children_inv false cs acc hwf)
    | .orGate cs, acc, hwf =>
        compile_gate_step true cs acc hwf (compileMonAC0Children_inv true cs acc hwf)

  private theorem compileMonAC0Children_inv {n : ℕ} (isOr : Bool) :
      (cs : List (MonAC0 n)) → (acc : List (MonDAGGate n)) → GatesWF acc →
        ChildrenInv isOr cs acc (compileMonAC0Children isOr cs acc)
    | [], acc, hwf => by
        simp only [compileMonAC0Children, ChildrenInv]
        refine ⟨⟨[], by simp⟩, hwf, by simp, by simp, fun i h1 h2 => by omega, by simp, fun x => ?_⟩
        cases isOr <;> simp [MonAC0.evalAnd, MonAC0.evalOr]
    | .const b :: cs, acc, hwf => by
        simp only [compileMonAC0Children]
        by_cases hbeq : b = isOr
        · subst hbeq
          simp only [↓reduceIte]
          intro x
          cases b <;> simp [MonAC0.evalAnd, MonAC0.evalOr, MonAC0.eval]
        · simp only [hbeq, ↓reduceIte]
          have hih := compileMonAC0Children_inv isOr cs acc hwf
          cases hres : compileMonAC0Children isOr cs acc with
          | none =>
              rw [hres] at hih
              intro x
              have hx := hih x
              cases b <;> cases isOr <;> simp_all [MonAC0.evalAnd, MonAC0.evalOr, MonAC0.eval]
          | some triple =>
              rcases triple with ⟨acc', vars, wires⟩
              rw [hres] at hih
              rcases hih with ⟨hext, hwf', hlen', hwLt, hnewD, hwD, heval⟩
              refine ⟨hext, hwf', ?_, hwLt, ?_, ?_, fun x => ?_⟩
              · simp only [MonAC0.gateCountList, MonAC0.gateCount]; omega
              · intro i h1 h2; have := hnewD i h1 h2; simp only [MonAC0.depthList, MonAC0.depth]; omega
              · intro j hj; have := hwD j hj; simp only [MonAC0.depthList, MonAC0.depth]; omega
              · have hx := heval x
                cases b <;> cases isOr <;> simp_all [MonAC0.evalAnd, MonAC0.evalOr, MonAC0.eval]
    | .var v :: cs, acc, hwf => by
        simp only [compileMonAC0Children]
        have hih := compileMonAC0Children_inv isOr cs acc hwf
        cases hres : compileMonAC0Children isOr cs acc with
        | none =>
            rw [hres] at hih
            intro x
            have hx := hih x
            cases isOr <;> simp_all [MonAC0.evalAnd, MonAC0.evalOr, MonAC0.eval]
        | some triple =>
            rcases triple with ⟨acc', vars, wires⟩
            rw [hres] at hih
            rcases hih with ⟨hext, hwf', hlen', hwLt, hnewD, hwD, heval⟩
            refine ⟨hext, hwf', ?_, hwLt, ?_, ?_, fun x => ?_⟩
            · simp only [MonAC0.gateCountList, MonAC0.gateCount]; omega
            · intro i h1 h2; have := hnewD i h1 h2; simp only [MonAC0.depthList, MonAC0.depth]; omega
            · intro j hj; have := hwD j hj; simp only [MonAC0.depthList, MonAC0.depth]; omega
            · have hx := heval x
              cases isOr
              · simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, MonAC0.evalAnd,
                  MonAC0.eval] at hx ⊢
                cases x v <;> simp_all
              · simp only [↓reduceIte, List.any_cons, MonAC0.evalOr, MonAC0.eval] at hx ⊢
                cases x v <;> simp_all
    | .andGate gs :: cs, acc, hwf => by
        simp only [compileMonAC0Children]
        have hcInv := compileMonAC0_inv (.andGate gs) acc hwf
        have hrestInv := compileMonAC0Children_inv isOr cs (compileMonAC0 (.andGate gs) acc).1 hcInv.2.1
        exact compile_gate_child_step isOr (.andGate gs) cs acc (by simp [MonAC0.gateCount]) hcInv hrestInv
    | .orGate gs :: cs, acc, hwf => by
        simp only [compileMonAC0Children]
        have hcInv := compileMonAC0_inv (.orGate gs) acc hwf
        have hrestInv := compileMonAC0Children_inv isOr cs (compileMonAC0 (.orGate gs) acc).1 hcInv.2.1
        exact compile_gate_child_step isOr (.orGate gs) cs acc (by simp [MonAC0.gateCount]) hcInv hrestInv
end

/-- Compile any `MonAC0 n` circuit into an equivalent `MonDAG n`. -/
def monAC0ToDAG {n : ℕ} (C : MonAC0 n) : MonDAG n :=
  let res := compileMonAC0 C []
  { gates := res.1, output := res.2 }

/-- `monAC0ToDAG C` is well-formed, computes `C.eval`, has `gateCount ≤ max 1 C.gateCount`,
and has `depth ≤ max 1 C.depth`. -/
theorem monAC0ToDAG_spec {n : ℕ} (C : MonAC0 n) :
    (monAC0ToDAG C).WellFormed ∧
    (monAC0ToDAG C).gateCount ≤ max 1 C.gateCount ∧
    (monAC0ToDAG C).depth ≤ max 1 C.depth ∧
    ∀ x, (monAC0ToDAG C).eval x = C.eval x := by
  have hinv := compileMonAC0_inv C [] (fun i hi => by simp at hi)
  rcases hinv with ⟨_, hwf, _, hidxLt, hlen, hdepth, heval⟩
  refine ⟨⟨hwf, Or.inr hidxLt⟩, by simpa [monAC0ToDAG, MonDAG.gateCount] using hlen, ?_, heval⟩
  unfold monAC0ToDAG MonDAG.depth
  apply bop_foldl_max_le_of_forall _ 0 _ (Nat.zero_le _)
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have hiLen : i < (compileMonAC0 C []).1.length := by
    unfold MonDAG.depths at hi; rw [foldl_append_length] at hi; simp at hi; exact hi
  have hget : (MonDAG.depths (compileMonAC0 C []).1)[i]'hi =
      (MonDAG.depths (compileMonAC0 C []).1).getD i 0 := by
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hget]
  exact hdepth i (Nat.zero_le i) hiLen

/-- Compile a `LayeredMonAC0 n d topOr m` into a flat topologically ordered `MonDAGGate n` list. -/
noncomputable def layeredCompile {n : ℕ} :
    {d m : ℕ} → {topOr : Bool} → LayeredMonAC0 n d topOr m → List (MonDAGGate n)
  | _, _, _, .layer1 isOr m inputs =>
      List.ofFn fun g : Fin m =>
        { isOr := isOr, vars := (inputs g).toList, wires := [] }
  | _, _, _, .nextLayer (m₀ := m₀) (prevOr := prevOr) prev m wires =>
      let prevGates := layeredCompile prev
      let offset := prevGates.length - m₀
      prevGates ++ List.ofFn fun g : Fin m =>
        { isOr := !prevOr, vars := [], wires := (wires g).toList.map fun j => offset + j.1 }

private theorem layeredCompile_length {n : ℕ} :
    {d m : ℕ} → {topOr : Bool} → (C : LayeredMonAC0 n d topOr m) →
      (layeredCompile C).length = C.gateCount
  | _, _, _, .layer1 _ _ _ => by simp [layeredCompile, LayeredMonAC0.gateCount]
  | _, _, _, .nextLayer prev m _ => by
      simp [layeredCompile, LayeredMonAC0.gateCount, layeredCompile_length prev]

private theorem layeredMonAC0_width_le_gateCount {n : ℕ} :
    {d m : ℕ} → {topOr : Bool} → (C : LayeredMonAC0 n d topOr m) → m ≤ C.gateCount
  | _, _, _, .layer1 _ _ _ => le_rfl
  | _, _, _, .nextLayer _ _ _ => Nat.le_add_left _ _

private theorem layeredCompile_spec {n : ℕ} :
    {d m : ℕ} → {topOr : Bool} → (C : LayeredMonAC0 n d topOr m) →
      GatesWF (layeredCompile C) ∧
      (∀ i < (layeredCompile C).length, (MonDAG.depths (layeredCompile C)).getD i 0 ≤ d) ∧
      (∀ (x : Fin n → Bool) (g : Fin m),
        (MonDAG.evalAll (layeredCompile C) x).getD (C.gateCount - m + g.1) false =
          C.evalLayer x g)
  | _, _, _, .layer1 isOr m inputs => by
      have hwf : GatesWF (layeredCompile (LayeredMonAC0.layer1 isOr m inputs)) := by
        intro i hi j hj
        simp [layeredCompile] at hj
      refine ⟨hwf, ?_, ?_⟩
      · intro i hi
        have hlen : i < (MonDAG.depths (layeredCompile (LayeredMonAC0.layer1 isOr m inputs))).length := by
          unfold MonDAG.depths; rw [foldl_append_length]; simp; exact hi
        simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some]
        let D : MonDAG n := { gates := layeredCompile (LayeredMonAC0.layer1 isOr m inputs), output := 0 }
        have hDwf : D.WellFormed := ⟨hwf, by
          by_cases hm : m = 0
          · left; simp [D, layeredCompile, hm]
          · right; simp [D, layeredCompile]; omega⟩
        change (MonDAG.depths D.gates)[i]'hlen ≤ 1
        rw [monDAG_depths_getElem D hDwf i hi]
        simp [D, layeredCompile, MonDAGGate.depthStep]
      · intro x g
        have hi : g.1 < (layeredCompile (LayeredMonAC0.layer1 isOr m inputs)).length := by
          simp [layeredCompile]
        have hlen : g.1 < (MonDAG.evalAll (layeredCompile (LayeredMonAC0.layer1 isOr m inputs)) x).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp; exact hi
        simp only [LayeredMonAC0.gateCount, Nat.sub_self, Nat.zero_add,
          List.getD, List.getElem?_eq_getElem hlen, Option.getD_some]
        let D : MonDAG n := { gates := layeredCompile (LayeredMonAC0.layer1 isOr m inputs), output := 0 }
        have hDwf : D.WellFormed := ⟨hwf, Or.inr (by simp [D, layeredCompile]; omega)⟩
        change (MonDAG.evalAll D.gates x)[g.1]'hlen = _
        rw [monDAG_evalAll_getElem D hDwf x g.1 hi]
        simp only [D, layeredCompile, List.getElem_ofFn, MonDAGGate.evalStep, LayeredMonAC0.evalLayer]
        cases isOr
        · simp only [Bool.false_eq_true, ↓reduceIte, List.all_nil, Bool.and_true, andTerm]
          apply Bool.eq_iff_iff.mpr
          simp [Finset.mem_toList]
        · simp only [↓reduceIte, List.any_nil, Bool.or_false, orClause]
          apply Bool.eq_iff_iff.mpr
          simp [Finset.mem_toList]
  | _, _, _, .nextLayer (d := d) (m₀ := m₀) (prevOr := prevOr) prev m wires => by
      obtain ⟨hwfP, hdP, hevP⟩ := layeredCompile_spec prev
      have hm0 : m₀ ≤ prev.gateCount := layeredMonAC0_width_le_gateCount prev
      have hplen : (layeredCompile prev).length = prev.gateCount := layeredCompile_length prev
      let newGs : List (MonDAGGate n) := List.ofFn fun g : Fin m =>
        { isOr := !prevOr, vars := [], wires := (wires g).toList.map fun j => (prev.gateCount - m₀) + j.1 }
      have hcompEq : layeredCompile (LayeredMonAC0.nextLayer prev m wires) =
          layeredCompile prev ++ newGs := by
        simp [layeredCompile, newGs, hplen]
      have hwf : GatesWF (layeredCompile prev ++ newGs) := by
        intro i hi j hj
        simp only [List.length_append] at hi
        by_cases hlt : i < (layeredCompile prev).length
        · rw [List.getElem_append_left hlt] at hj
          exact hwfP i hlt j hj
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)] at hj
          simp only [newGs, List.getElem_ofFn, List.mem_map] at hj
          rcases hj with ⟨k, _, rfl⟩
          omega
      refine ⟨hcompEq ▸ hwf, ?_, ?_⟩
      · intro i hi
        rw [hcompEq] at hi ⊢
        by_cases hlt : i < (layeredCompile prev).length
        · rw [monDAG_depths_prefix (layeredCompile prev) newGs i hlt]
          exact le_trans (hdP i hlt) (Nat.le_succ d)
        · have hlenD : i < (MonDAG.depths (layeredCompile prev ++ newGs)).length := by
            unfold MonDAG.depths; rw [foldl_append_length]; simp; simpa [List.length_append] using hi
          simp only [List.getD, List.getElem?_eq_getElem hlenD, Option.getD_some]
          let D : MonDAG n := { gates := layeredCompile prev ++ newGs, output := 0 }
          have hDwf : D.WellFormed := ⟨hwf, Or.inr (by simp only [D]; omega)⟩
          change (MonDAG.depths D.gates)[i]'hlenD ≤ d + 1
          rw [monDAG_depths_getElem D hDwf i hi]
          unfold MonDAGGate.depthStep
          let idxFin : Fin m := ⟨i - (layeredCompile prev).length, by
            simp only [List.length_append, newGs, List.length_ofFn] at hi; omega⟩
          have hgi : (D.gates[i]'hi).wires =
              (wires idxFin).toList.map fun j => (prev.gateCount - m₀) + j.1 := by
            simp only [D, List.getElem_append_right (Nat.le_of_not_lt hlt), newGs, List.getElem_ofFn,
              idxFin]
          rw [hgi]
          have hfold : ((wires idxFin).toList.map fun j => (prev.gateCount - m₀) + j.1).foldl
              (fun acc j => max acc ((MonDAG.depths D.gates).getD j 0)) 0 ≤ d := by
            apply foldl_max_map_le _ _ 0 d (Nat.zero_le d)
            intro k hk
            rcases List.mem_map.mp hk with ⟨j, _, rfl⟩
            have hjlt : prev.gateCount - m₀ + j.1 < (layeredCompile prev).length := by omega
            rw [show D.gates = layeredCompile prev ++ newGs from rfl,
              monDAG_depths_prefix _ newGs _ hjlt]
            exact hdP _ hjlt
          omega
      · intro x g
        rw [hcompEq]
        have hidx : (LayeredMonAC0.nextLayer prev m wires).gateCount - m + g.1 =
            (layeredCompile prev).length + g.1 := by
          simp only [LayeredMonAC0.gateCount, hplen]; omega
        rw [hidx]
        have hi : (layeredCompile prev).length + g.1 < (layeredCompile prev ++ newGs).length := by
          simp [newGs]
        have hlenE : (layeredCompile prev).length + g.1 <
            (MonDAG.evalAll (layeredCompile prev ++ newGs) x).length := by
          unfold MonDAG.evalAll; rw [foldl_append_length]; simp [newGs]
        simp only [List.getD, List.getElem?_eq_getElem hlenE, Option.getD_some]
        let D : MonDAG n := { gates := layeredCompile prev ++ newGs, output := 0 }
        have hDwf : D.WellFormed := ⟨hwf, Or.inr (by simp only [D]; omega)⟩
        change (MonDAG.evalAll D.gates x)[(layeredCompile prev).length + g.1]'hlenE = _
        rw [monDAG_evalAll_getElem D hDwf x _ hi]
        have hgate : D.gates[(layeredCompile prev).length + g.1]'hi =
            { isOr := !prevOr, vars := [],
              wires := (wires g).toList.map fun j => (prev.gateCount - m₀) + j.1 } := by
          simp [D, List.getElem_append_right (Nat.le_add_right _ _), newGs]
        rw [hgate]
        unfold MonDAGGate.evalStep LayeredMonAC0.evalLayer
        have hwireVal : ∀ (j : Fin m₀) (defB : Bool),
            (MonDAG.evalAll D.gates x).getD (prev.gateCount - m₀ + j.1) defB =
              prev.evalLayer x j := by
          intro j defB
          have hjlt : prev.gateCount - m₀ + j.1 < (layeredCompile prev).length := by omega
          have hjlen : prev.gateCount - m₀ + j.1 < (MonDAG.evalAll D.gates x).length := by
            unfold MonDAG.evalAll; rw [foldl_append_length]; simp [D]; omega
          rw [list_getD_eq_of_lt _ hjlen defB false,
            show D.gates = layeredCompile prev ++ newGs from rfl,
            monDAG_evalAll_prefix _ newGs x _ hjlt, hevP x j]
        cases prevOr
        · simp only [Bool.not_false, ↓reduceIte, List.any_nil, Bool.false_or]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_map, Finset.mem_toList, decide_eq_true_eq]
          constructor
          · rintro ⟨_, ⟨j, hj, rfl⟩, hval⟩
            rw [hwireVal j false] at hval
            exact ⟨j, hj, hval⟩
          · rintro ⟨j, hj, hval⟩
            exact ⟨_, ⟨j, hj, rfl⟩, by rwa [hwireVal j false]⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_nil, Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_map, Finset.mem_toList, decide_eq_true_eq]
          constructor
          · intro hall j hj
            have hval := hall _ ⟨j, hj, rfl⟩
            rwa [hwireVal j true] at hval
          · rintro hall _ ⟨j, hj, rfl⟩
            rw [hwireVal j true]
            exact hall j hj

/-- Compile a single-output `LayeredMonAC0 n d topOr 1` into an equivalent `MonDAG n`. -/
noncomputable def layeredMonAC0ToDAG {n d : ℕ} {topOr : Bool} (C : LayeredMonAC0 n d topOr 1) :
    MonDAG n :=
  { gates := layeredCompile C, output := C.gateCount - 1 }

/-- `layeredMonAC0ToDAG C` is well-formed, computes `C.evalOut`, preserves `gateCount`
exactly, and has `depth ≤ d`. -/
theorem layeredMonAC0ToDAG_spec {n d : ℕ} {topOr : Bool} (C : LayeredMonAC0 n d topOr 1) :
    (layeredMonAC0ToDAG C).WellFormed ∧
    (layeredMonAC0ToDAG C).gateCount = C.gateCount ∧
    (layeredMonAC0ToDAG C).depth ≤ d ∧
    ∀ x, (layeredMonAC0ToDAG C).eval x = C.evalOut x := by
  obtain ⟨hwf, hd, hev⟩ := layeredCompile_spec C
  have h1 : 1 ≤ C.gateCount := layeredMonAC0_width_le_gateCount C
  have hlen : (layeredCompile C).length = C.gateCount := layeredCompile_length C
  refine ⟨⟨hwf, Or.inr (by simp [layeredMonAC0ToDAG, hlen]; omega)⟩,
    by simpa [layeredMonAC0ToDAG, MonDAG.gateCount] using hlen, ?_, ?_⟩
  · unfold layeredMonAC0ToDAG MonDAG.depth
    apply bop_foldl_max_le_of_forall _ 0 d (Nat.zero_le d)
    intro dp hdp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdp
    have hiLen : i < (layeredCompile C).length := by
      unfold MonDAG.depths at hi; rw [foldl_append_length] at hi; simp at hi; exact hi
    have hget : (MonDAG.depths (layeredCompile C))[i]'hi =
        (MonDAG.depths (layeredCompile C)).getD i 0 := by
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hget]
    exact hd i hiLen
  · intro x
    simpa [layeredMonAC0ToDAG, MonDAG.eval, LayeredMonAC0.evalOut] using hev x ⟨0, Nat.zero_lt_one⟩

/-! ## Section 2: Flagship Monotone Threshold Lower Bounds (`MonAC0` and `LayeredMonAC0`) -/

/-- No depth-`0` `MonAC0 n` circuit (`const` or `var`) computes `Th_k^n` when `2 ≤ k ≤ n`. -/
theorem monAC0_depth_pos_of_thK {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (C : MonAC0 n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = thK n k x) :
    1 ≤ C.depth ∧ 1 ≤ C.gateCount := by
  cases C with
  | const b =>
      exfalso
      cases b
      · have h := hcomp (fun _ => true)
        simp [MonAC0.eval, thK, hammingWeight, hkn] at h
      · have h := hcomp (fun _ => false)
        simp [MonAC0.eval, thK, hammingWeight] at h
        omega
  | var v =>
      exfalso
      have h := hcomp (indicator ({v} : Finset (Fin n)))
      simp [MonAC0.eval, indicator, thK, hammingWeight_indicator] at h
      omega
  | andGate _ => exact ⟨by simp [MonAC0.depth], by simp [MonAC0.gateCount]⟩
  | orGate _ => exact ⟨by simp [MonAC0.depth], by simp [MonAC0.gateCount]⟩

/-- **Boppana (1986) Theorem 1 (`MonAC0` Majority Exponential Lower Bound):**
Every depth-`d` (`d ≥ 2`) unbounded-fan-in monotone circuit `MonAC0 n` computing
`MAJ_n = Th_{⌈n/2⌉}^n` (for `n ≥ 2 * 2048 ^ (d - 1) + 1`) has gate count at least
`Real.exp ((1 / 8192) * n ^ (1 / (d - 1)))`. -/
theorem boppana86_majority_monAC0_exp_lb {n d : ℕ} (hd2 : 2 ≤ d)
    (hnLarge : 2 * 2048 ^ (d - 1) + 1 ≤ n)
    (C : MonAC0 n) (hd : C.depth ≤ d)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = maj n x) :
    Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ) := by
  have h2048 : 2048 ≤ 2048 ^ (d - 1) := by
    calc 2048 = 2048 ^ 1 := (pow_one 2048).symm
      _ ≤ 2048 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos := monAC0_depth_pos_of_thK (n := n) (k := (n + 1) / 2) (by omega) (by omega) C hcomp
  obtain ⟨hwf, hgc, hdp, hev⟩ := monAC0ToDAG_spec C
  have hgc' : (monAC0ToDAG C).gateCount ≤ C.gateCount := by
    rw [Nat.max_eq_right hpos.2] at hgc; exact hgc
  have hdp' : (monAC0ToDAG C).depth ≤ d := by
    rw [Nat.max_eq_right hpos.1] at hdp; exact le_trans hdp hd
  have hlb := boppana86_maj_monDAG_exp_lb hd2 hnLarge (monAC0ToDAG C) hwf hdp'
    (fun x => by rw [hev, hcomp])
  exact le_trans hlb (by exact_mod_cast hgc')

/-- **Boppana (1986) Theorem 1 (`LayeredMonAC0` Majority Exponential Lower Bound):**
Every alternating layered depth-`d` (`d ≥ 2`) monotone circuit computing `MAJ_n`
(for `n ≥ 2 * 2048 ^ (d - 1) + 1`) has gate count at least
`Real.exp ((1 / 8192) * n ^ (1 / (d - 1)))`. -/
theorem boppana86_majority_layeredMonAC0_exp_lb {n d : ℕ} {topOr : Bool} (hd2 : 2 ≤ d)
    (hnLarge : 2 * 2048 ^ (d - 1) + 1 ≤ n)
    (C : LayeredMonAC0 n d topOr 1)
    (hcomp : ∀ x : Fin n → Bool, C.evalOut x = maj n x) :
    Real.exp ((1 / 8192 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ) := by
  obtain ⟨hwf, hgc, hdp, hev⟩ := layeredMonAC0ToDAG_spec C
  have hlb := boppana86_maj_monDAG_exp_lb hd2 hnLarge (layeredMonAC0ToDAG C) hwf hdp
    (fun x => by rw [hev, hcomp])
  simpa [hgc] using hlb

/-- **Boppana (1986) Theorem 2 (`MonAC0` `Th_k^n` Exponential Lower Bound):**
Every depth-`d` (`d ≥ 2`) unbounded-fan-in monotone circuit `MonAC0 n` computing `Th_k^n`
(`2048 ^ (d - 1) + 1 ≤ k ≤ n / 2`) has gate count at least
`Real.exp ((1 / 4096) * k ^ (1 / (d - 1)))`. -/
theorem boppana86_threshold_k_monAC0_lb {n k d : ℕ} (hd2 : 2 ≤ d) (h2k : 2 * k ≤ n)
    (hkLarge : 2048 ^ (d - 1) + 1 ≤ k)
    (C : MonAC0 n) (hd : C.depth ≤ d)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = thK n k x) :
    Real.exp ((1 / 4096 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ) := by
  have h2048 : 2048 ≤ 2048 ^ (d - 1) := by
    calc 2048 = 2048 ^ 1 := (pow_one 2048).symm
      _ ≤ 2048 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos := monAC0_depth_pos_of_thK (by omega) (by omega) C hcomp
  obtain ⟨hwf, hgc, hdp, hev⟩ := monAC0ToDAG_spec C
  have hgc' : (monAC0ToDAG C).gateCount ≤ C.gateCount := by
    rw [Nat.max_eq_right hpos.2] at hgc; exact hgc
  have hdp' : (monAC0ToDAG C).depth ≤ d := by
    rw [Nat.max_eq_right hpos.1] at hdp; exact le_trans hdp hd
  have hlb := boppana86_thK_monDAG_exp_lb hd2 h2k hkLarge (monAC0ToDAG C) hwf hdp'
    (fun x => by rw [hev, hcomp])
  exact le_trans hlb (by exact_mod_cast hgc')

/-- **Boppana (1986) Theorem 2 (`LayeredMonAC0` `Th_k^n` Exponential Lower Bound):**
Every alternating layered depth-`d` (`d ≥ 2`) monotone circuit computing `Th_k^n`
(`2048 ^ (d - 1) + 1 ≤ k ≤ n / 2`) has gate count at least
`Real.exp ((1 / 4096) * k ^ (1 / (d - 1)))`. -/
theorem boppana86_threshold_k_layeredMonAC0_lb {n k d : ℕ} {topOr : Bool} (hd2 : 2 ≤ d)
    (h2k : 2 * k ≤ n) (hkLarge : 2048 ^ (d - 1) + 1 ≤ k)
    (C : LayeredMonAC0 n d topOr 1)
    (hcomp : ∀ x : Fin n → Bool, C.evalOut x = thK n k x) :
    Real.exp ((1 / 4096 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ) := by
  obtain ⟨hwf, hgc, hdp, hev⟩ := layeredMonAC0ToDAG_spec C
  have hlb := boppana86_thK_monDAG_exp_lb hd2 h2k hkLarge (layeredMonAC0ToDAG C) hwf hdp
    (fun x => by rw [hev, hcomp])
  simpa [hgc] using hlb

/-- **Exact Depth-2 Layered Optimality (`Th_k^n`):**
Every depth-2 top-`OR` layered monotone circuit computing `Th_k^n` has at least `n.choose k + 1`
total gates, and every depth-2 top-`AND` layered monotone circuit computing `Th_k^n` (`1 ≤ k ≤ n`)
has at least `n.choose (k - 1) + 1` total gates. -/
theorem layeredMonAC0_depth2_thK_exact_lb {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {topOr : Bool} (C : LayeredMonAC0 n 2 topOr 1)
    (hcomp : ∀ x : Fin n → Bool, C.evalOut x = thK n k x) :
    (if topOr then n.choose k else n.choose (k - 1)) + 1 ≤ C.gateCount := by
  cases C with
  | @nextLayer _ m₀ prevOr prev _ wires =>
      cases prev with
      | nextLayer prev' _ _ => nomatch prev'
      | layer1 _ _ inputs =>
          simp only [LayeredMonAC0.gateCount]
          cases prevOr
          · simp only [Bool.not_false, ↓reduceIte]
            let F : MonDNF n := (wires ⟨0, Nat.zero_lt_one⟩).toList.map inputs
            have hF : ∀ x, evalDNF F x = thK n k x := by
              intro x
              rw [← hcomp x]
              apply Bool.eq_iff_iff.mpr
              simp only [F, evalDNF_eq_true_iff, List.mem_map, Finset.mem_toList,
                LayeredMonAC0.evalOut, LayeredMonAC0.evalLayer, Bool.not_false, ↓reduceIte,
                Bool.false_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨_, ⟨j, hj, rfl⟩, hT⟩; exact ⟨j, hj, hT⟩
              · rintro ⟨j, hj, hT⟩; exact ⟨inputs j, ⟨j, hj, rfl⟩, hT⟩
            have hlb := monDNF_thK_size_ge_choose F hF
            have hlen : F.length ≤ m₀ := by
              calc F.length = (wires ⟨0, Nat.zero_lt_one⟩).card := by simp [F]
                _ ≤ Fintype.card (Fin m₀) := Finset.card_le_univ _
                _ = m₀ := Fintype.card_fin m₀
            omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let F : MonCNF n := (wires ⟨0, Nat.zero_lt_one⟩).toList.map inputs
            have hF : ∀ x, evalCNF F x = thK n k x := by
              intro x
              rw [← hcomp x]
              apply Bool.eq_iff_iff.mpr
              simp only [F, evalCNF_eq_true_iff, List.mem_map, Finset.mem_toList,
                LayeredMonAC0.evalOut, LayeredMonAC0.evalLayer, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, decide_eq_true_eq]
              constructor
              · intro hall j hj; exact hall (inputs j) ⟨j, hj, rfl⟩
              · rintro hall _ ⟨j, hj, rfl⟩; exact hall j hj
            have hlb := monCNF_thK_size_ge_choose hk1 hkn F hF
            have hlen : F.length ≤ m₀ := by
              calc F.length = (wires ⟨0, Nat.zero_lt_one⟩).card := by simp [F]
                _ ≤ Fintype.card (Fin m₀) := Finset.card_le_univ _
                _ = m₀ := Fintype.card_fin m₀
            omega

/-! ## Section 3: Matching Bounded-Depth Upper Bound and Depth-Hierarchy Tradeoff -/

/-- Threshold function `Th_k` evaluated only on the coordinate subset `A : Finset (Fin n)`. -/
def thKOn {n : ℕ} (A : Finset (Fin n)) (k : ℕ) (x : Fin n → Bool) : Bool :=
  decide (k ≤ (A.filter fun i => x i = true).card)

/-- `thKOn Finset.univ k` coincides with `thK n k`. -/
theorem thKOn_univ {n k : ℕ} (x : Fin n → Bool) : thKOn Finset.univ k x = thK n k x := rfl

private theorem pow_le_three_pow_mul_factorial (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  have hstep : ∀ m : ℕ, 1 ≤ m → (m + 1) ^ m ≤ 3 * m ^ m := by
    intro m hm
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have hle : (1 + 1 / (m : ℝ)) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      have hnn : (0 : ℝ) ≤ 1 + 1 / (m : ℝ) := by positivity
      calc (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ hnn hle m
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel (ne_of_gt hmR)]
    have h2 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h3 : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ 3 := by
      have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
        push_cast; field_simp
      rw [hdiv]
      exact le_trans h1 h2
    have h4 : ((m + 1 : ℕ) : ℝ) ^ m ≤ 3 * (m : ℝ) ^ m := by
      rw [div_pow] at h3
      have hmpow : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hmR m
      exact (div_le_iff₀ hmpow).mp h3
    exact_mod_cast h4
  induction r with
  | zero => simp
  | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; norm_num
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        calc (r + 1) ^ (r + 1) = (r + 1) * (r + 1) ^ r := by rw [pow_succ']
          _ ≤ (r + 1) * (3 * r ^ r) := Nat.mul_le_mul_left _ (hstep r hr1)
          _ ≤ (r + 1) * (3 * (3 ^ r * r.factorial)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 ih)
          _ = 3 ^ (r + 1) * (r + 1).factorial := by
              rw [pow_succ', Nat.factorial_succ]; ring

private theorem two_mul_b_choose_le_pow {k b r : ℕ} (_hb : 1 ≤ b) (h6 : 6 * k ≤ b * r)
    (hlog : Nat.log 2 b + 2 ≤ r) :
    2 * b * k.choose r ≤ b ^ r := by
  have h2b : 2 * b ≤ 2 ^ r := by
    have hlt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) b
    have hmul : 2 * b ≤ 2 ^ (Nat.log 2 b + 2) := by
      rw [show Nat.log 2 b + 2 = (Nat.log 2 b + 1) + 1 by omega, pow_succ']; omega
    exact le_trans hmul (Nat.pow_le_pow_right (by omega) hlog)
  have hchoose_fac : k.choose r * r.factorial ≤ k ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow k r
  have hpow2 : 2 ^ r * k.choose r ≤ b ^ r := by
    have hmul : (3 ^ r * r.factorial) * (2 ^ r * k.choose r) ≤
        (3 ^ r * r.factorial) * b ^ r := by
      calc (3 ^ r * r.factorial) * (2 ^ r * k.choose r)
          = 6 ^ r * (k.choose r * r.factorial) := by
              rw [show (6 : ℕ) = 3 * 2 by rfl, mul_pow]; ring
        _ ≤ 6 ^ r * k ^ r := Nat.mul_le_mul_left _ hchoose_fac
        _ = (6 * k) ^ r := (mul_pow 6 k r).symm
        _ ≤ (b * r) ^ r := Nat.pow_le_pow_left h6 r
        _ = b ^ r * r ^ r := mul_pow b r r
        _ ≤ b ^ r * (3 ^ r * r.factorial) := Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial r)
        _ = (3 ^ r * r.factorial) * b ^ r := mul_comm _ _
    have hpos : 0 < 3 ^ r * r.factorial := Nat.mul_pos (pow_pos (by omega) r) (Nat.factorial_pos r)
    exact Nat.le_of_mul_le_mul_left hmul hpos
  calc 2 * b * k.choose r ≤ 2 ^ r * k.choose r := Nat.mul_le_mul_right _ h2b
    _ ≤ b ^ r := hpow2

private theorem nat_log_twelve_mul_add_eight_le_half {B : ℕ} (hB : 32 ≤ B) :
    Nat.log 2 (12 * B) + 8 ≤ B / 2 := by
  have haux : ∀ m : ℕ, 16 ≤ m → 24 * m + 12 < 2 ^ (m - 7) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have hpow : 2 ^ (m + 1 - 7) = 2 * 2 ^ (m - 7) := by
          rw [show m + 1 - 7 = (m - 7) + 1 by omega, pow_succ']
        omega
  have hm16 : 16 ≤ B / 2 := by omega
  have hlt : 12 * B < 2 ^ (B / 2 - 7) := lt_of_le_of_lt (by omega) (haux (B / 2) hm16)
  have hlog : Nat.log 2 (12 * B) < B / 2 - 7 := Nat.log_lt_of_lt_pow (by omega) hlt
  omega

private theorem card_functions_agree_on_subset {n b : ℕ} (T : Finset (Fin n)) (j : Fin b) :
    (Finset.univ.filter fun h : Fin n → Fin b => ∀ i ∈ T, h i = j).card = b ^ (n - T.card) := by
  let rest : Finset (Fin n) := Finset.univ \ T
  have hrestCard : rest.card = n - T.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T), Finset.card_univ,
      Fintype.card_fin]
  have hbij : (Finset.univ.filter fun h : Fin n → Fin b => ∀ i ∈ T, h i = j).card =
      Fintype.card ({i : Fin n // i ∈ rest} → Fin b) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun h _ i => h i.1)
    · intro _ _; exact Finset.mem_univ _
    · intro h₁ hh₁ h₂ hh₂ heq
      have h1 := (Finset.mem_filter.mp hh₁).2
      have h2 := (Finset.mem_filter.mp hh₂).2
      funext i
      by_cases hiT : i ∈ T
      · rw [h1 i hiT, h2 i hiT]
      · have hiR : i ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩
        exact congrFun heq ⟨i, hiR⟩
    · intro g _
      refine ⟨fun i => if hi : i ∈ T then j else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
      funext ⟨i, hiR⟩
      have hiT : i ∉ T := (Finset.mem_sdiff.mp hiR).2
      simp [hiT]
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hrestCard]

private theorem exists_balanced_hash_family {n k b r : ℕ} (hb : 1 ≤ b)
    (h2b : 2 * b * k.choose r ≤ b ^ r) :
    ∃ H : List (Fin n → Fin b),
      H.length ≤ n + 1 ∧
      ∀ S : Finset (Fin n), S.card = k →
        ∃ h ∈ H, ∀ j : Fin b, (S.filter fun i => h i = j).card < r := by
  let isBad (h : Fin n → Fin b) (S : Finset (Fin n)) : Prop :=
    ∃ j : Fin b, r ≤ (S.filter fun i => h i = j).card
  have hbad_per_S : ∀ S : Finset (Fin n), S.card = k →
      2 * (Finset.univ.filter fun h : Fin n → Fin b => isBad h S).card ≤ b ^ n := by
    intro S hS
    by_cases hrk : r ≤ k
    · have hrn : r ≤ n := by
        have : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega
      let badSet := Finset.univ.filter fun h : Fin n → Fin b => isBad h S
      have hsub : badSet ⊆ (Finset.univ : Finset (Fin b)).biUnion fun j =>
          (S.powersetCard r).biUnion fun T =>
            Finset.univ.filter fun h : Fin n → Fin b => ∀ i ∈ T, h i = j := by
        intro h hh
        rcases (Finset.mem_filter.mp hh).2 with ⟨j, hj⟩
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hj
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr
          ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hTsub (Finset.filter_subset _ _),
            hTcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ h, fun i hi =>
              (Finset.mem_filter.mp (hTsub hi)).2⟩⟩⟩
      have hcard : badSet.card ≤ b * k.choose r * b ^ (n - r) := by
        calc badSet.card
            ≤ ∑ j : Fin b, ((S.powersetCard r).biUnion fun T =>
                Finset.univ.filter fun h : Fin n → Fin b => ∀ i ∈ T, h i = j).card :=
              le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          _ ≤ ∑ j : Fin b, ∑ T ∈ S.powersetCard r,
                (Finset.univ.filter fun h : Fin n → Fin b => ∀ i ∈ T, h i = j).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
          _ = ∑ _j : Fin b, ∑ _T ∈ S.powersetCard r, b ^ (n - r) := by
              refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun T hT => ?_))
              rw [card_functions_agree_on_subset T j, (Finset.mem_powersetCard.mp hT).2]
          _ = b * k.choose r * b ^ (n - r) := by
              simp [Finset.card_powersetCard, hS, mul_assoc]
      calc 2 * badSet.card ≤ 2 * (b * k.choose r * b ^ (n - r)) := Nat.mul_le_mul_left 2 hcard
        _ = (2 * b * k.choose r) * b ^ (n - r) := by ring
        _ ≤ b ^ r * b ^ (n - r) := Nat.mul_le_mul_right _ h2b
        _ = b ^ n := by rw [← pow_add, Nat.add_sub_of_le hrn]
    · have hemp : (Finset.univ.filter fun h : Fin n → Fin b => isBad h S) = ∅ := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨j, hj⟩
        have hle : (S.filter fun i => h i = j).card ≤ S.card := Finset.card_filter_le _ _
        omega
      rw [hemp]; simp
  have hcover : ∀ (m : ℕ) (U : Finset (Finset (Fin n))),
      (∀ S ∈ U, S.card = k) → U.card ≤ 2 ^ m →
      ∃ H : List (Fin n → Fin b), H.length ≤ m + 1 ∧
        ∀ S ∈ U, ∃ h ∈ H, ¬ isBad h S := by
    intro m
    induction m with
    | zero =>
        intro U hUk hUcard
        by_cases hemp : U = ∅
        · exact ⟨[], by simp, fun S hS => by simp [hemp] at hS⟩
        · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          have hcard1 : U.card = 1 := by
            have := Finset.card_pos.mpr hne; omega
          obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp hcard1
          have hbadLt : (Finset.univ.filter fun h : Fin n → Fin b => isBad h S).card <
              (Finset.univ : Finset (Fin n → Fin b)).card := by
            have htot : (Finset.univ : Finset (Fin n → Fin b)).card = b ^ n := by
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
            have hpos : 0 < b ^ n := pow_pos (by omega) n
            have hle := hbad_per_S S (hUk S (Finset.mem_singleton_self S))
            omega
          have hdiff : ((Finset.univ : Finset (Fin n → Fin b)) \
              (Finset.univ.filter fun h : Fin n → Fin b => isBad h S)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h0
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0)
            omega
          obtain ⟨h, hh⟩ := hdiff
          refine ⟨[h], by simp, fun S' hS' => ?_⟩
          rw [Finset.mem_singleton] at hS'; subst hS'
          refine ⟨h, List.mem_singleton_self h, ?_⟩
          intro hbad
          exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hbad⟩)
    | succ m ih =>
        intro U hUk hUcard
        have hsum_le : 2 * ∑ h : Fin n → Fin b, (U.filter fun S => isBad h S).card ≤
            ∑ _h : Fin n → Fin b, U.card := by
          have hswap : ∑ h : Fin n → Fin b, (U.filter fun S => isBad h S).card =
              ∑ S ∈ U, (Finset.univ.filter fun h : Fin n → Fin b => isBad h S).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
          rw [hswap, Finset.mul_sum]
          calc ∑ S ∈ U, 2 * (Finset.univ.filter fun h : Fin n → Fin b => isBad h S).card
              ≤ ∑ _S ∈ U, b ^ n := Finset.sum_le_sum (fun S hS => hbad_per_S S (hUk S hS))
            _ = U.card * b ^ n := by rw [Finset.sum_const, smul_eq_mul]
            _ = ∑ _h : Fin n → Fin b, U.card := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
                  Fintype.card_fin, Fintype.card_fin, mul_comm]
        have hex : ∃ h : Fin n → Fin b, 2 * (U.filter fun S => isBad h S).card ≤ U.card := by
          by_contra hall
          push Not at hall
          have hneF : (Finset.univ : Finset (Fin n → Fin b)).Nonempty := by
            refine ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
          have hlt : ∑ _h : Fin n → Fin b, U.card <
              ∑ h : Fin n → Fin b, 2 * (U.filter fun S => isBad h S).card :=
            Finset.sum_lt_sum_of_nonempty hneF (fun h _ => hall h)
          rw [← Finset.mul_sum] at hlt
          omega
        obtain ⟨h, hh⟩ := hex
        let U' := U.filter fun S => isBad h S
        have hU'card : U'.card ≤ 2 ^ m := by
          have : 2 * U'.card ≤ 2 * 2 ^ m := by
            calc 2 * U'.card ≤ U.card := hh
              _ ≤ 2 ^ (m + 1) := hUcard
              _ = 2 * 2 ^ m := by rw [pow_succ']
          omega
        obtain ⟨H', hH'len, hH'cov⟩ := ih U' (fun S hS => hUk S (Finset.mem_filter.mp hS).1) hU'card
        refine ⟨h :: H', by simp; omega, fun S hS => ?_⟩
        by_cases hbad : isBad h S
        · obtain ⟨h', hh'mem, hgood⟩ := hH'cov S (Finset.mem_filter.mpr ⟨hS, hbad⟩)
          exact ⟨h', List.mem_cons_of_mem h hh'mem, hgood⟩
        · exact ⟨h, List.mem_cons_self .., hbad⟩
  let U₀ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hU₀ : U₀.card ≤ 2 ^ n := by
    calc U₀.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ _
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  obtain ⟨H, hHlen, hHcov⟩ := hcover n U₀ (fun S hS => (Finset.mem_powersetCard.mp hS).2) hU₀
  refine ⟨H, hHlen, fun S hS => ?_⟩
  obtain ⟨h, hhmem, hgood⟩ := hHcov S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)
  refine ⟨h, hhmem, fun j => ?_⟩
  by_contra hge
  push Not at hge
  exact hgood ⟨j, hge⟩

/-- Flatten a list of `MonAC0` children into a single `AND` gate by merging direct `andGate`
children, preventing depth growth when combining top-`AND` subcircuits. -/
def MonAC0.andFlat {n : ℕ} (cs : List (MonAC0 n)) : MonAC0 n :=
  .andGate (cs.flatMap fun c => match c with | .andGate gs => gs | other => [other])

/-- Flatten a list of `MonAC0` children into a single `OR` gate by merging direct `orGate`
children, preventing depth growth when combining top-`OR` subcircuits. -/
def MonAC0.orFlat {n : ℕ} (cs : List (MonAC0 n)) : MonAC0 n :=
  .orGate (cs.flatMap fun c => match c with | .orGate gs => gs | other => [other])

private theorem evalAnd_append {n : ℕ} (a b : List (MonAC0 n)) (x : Fin n → Bool) :
    MonAC0.evalAnd (a ++ b) x = (MonAC0.evalAnd a x && MonAC0.evalAnd b x) := by
  induction a with
  | nil => simp [MonAC0.evalAnd]
  | cons c a ih => simp [MonAC0.evalAnd, ih, Bool.and_assoc]

private theorem evalOr_append {n : ℕ} (a b : List (MonAC0 n)) (x : Fin n → Bool) :
    MonAC0.evalOr (a ++ b) x = (MonAC0.evalOr a x || MonAC0.evalOr b x) := by
  induction a with
  | nil => simp [MonAC0.evalOr]
  | cons c a ih => simp [MonAC0.evalOr, ih, Bool.or_assoc]

private theorem gateCountList_append {n : ℕ} (a b : List (MonAC0 n)) :
    MonAC0.gateCountList (a ++ b) = MonAC0.gateCountList a + MonAC0.gateCountList b := by
  induction a with
  | nil => simp [MonAC0.gateCountList]
  | cons c a ih => simp [MonAC0.gateCountList, ih, Nat.add_assoc]

private theorem depthList_append {n : ℕ} (a b : List (MonAC0 n)) :
    MonAC0.depthList (a ++ b) = max (MonAC0.depthList a) (MonAC0.depthList b) := by
  induction a with
  | nil => simp [MonAC0.depthList]
  | cons c a ih => simp [MonAC0.depthList, ih, max_assoc]

private theorem depthList_le_of_forall {n : ℕ} (cs : List (MonAC0 n)) (D : ℕ)
    (h : ∀ c ∈ cs, c.depth ≤ D) : MonAC0.depthList cs ≤ D := by
  induction cs with
  | nil => simp [MonAC0.depthList]
  | cons c cs ih =>
      simp only [MonAC0.depthList]
      exact max_le (h c (List.mem_cons_self ..)) (ih fun c' hc' => h c' (List.mem_cons_of_mem c hc'))

private theorem gateCountList_le_of_forall {n : ℕ} (cs : List (MonAC0 n)) (M : ℕ)
    (h : ∀ c ∈ cs, c.gateCount ≤ M) : MonAC0.gateCountList cs ≤ cs.length * M := by
  induction cs with
  | nil => simp [MonAC0.gateCountList]
  | cons c cs ih =>
      simp only [MonAC0.gateCountList, List.length_cons, Nat.add_mul, one_mul]
      have h1 := h c (List.mem_cons_self ..)
      have h2 := ih fun c' hc' => h c' (List.mem_cons_of_mem c hc')
      omega

private theorem andFlat_eval {n : ℕ} (cs : List (MonAC0 n)) (x : Fin n → Bool) :
    (MonAC0.andFlat cs).eval x = MonAC0.evalAnd cs x := by
  unfold MonAC0.andFlat MonAC0.eval
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.flatMap_cons, evalAnd_append, ih, MonAC0.evalAnd]
      cases c <;> simp [MonAC0.eval, MonAC0.evalAnd]

private theorem orFlat_eval {n : ℕ} (cs : List (MonAC0 n)) (x : Fin n → Bool) :
    (MonAC0.orFlat cs).eval x = MonAC0.evalOr cs x := by
  unfold MonAC0.orFlat MonAC0.eval
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.flatMap_cons, evalOr_append, ih, MonAC0.evalOr]
      cases c <;> simp [MonAC0.eval, MonAC0.evalOr]

private theorem andFlat_gateCount {n : ℕ} (cs : List (MonAC0 n)) :
    (MonAC0.andFlat cs).gateCount ≤ 1 + MonAC0.gateCountList cs := by
  unfold MonAC0.andFlat MonAC0.gateCount
  have hsub : ∀ l : List (MonAC0 n),
      MonAC0.gateCountList (l.flatMap fun c => match c with | .andGate gs => gs | other => [other]) ≤
        MonAC0.gateCountList l := by
    intro l
    induction l with
    | nil => simp [MonAC0.gateCountList]
    | cons c l ih =>
        simp only [List.flatMap_cons, gateCountList_append, MonAC0.gateCountList]
        cases c <;> simp [MonAC0.gateCountList, MonAC0.gateCount] <;> omega
  have := hsub cs; omega

private theorem orFlat_gateCount {n : ℕ} (cs : List (MonAC0 n)) :
    (MonAC0.orFlat cs).gateCount ≤ 1 + MonAC0.gateCountList cs := by
  unfold MonAC0.orFlat MonAC0.gateCount
  have hsub : ∀ l : List (MonAC0 n),
      MonAC0.gateCountList (l.flatMap fun c => match c with | .orGate gs => gs | other => [other]) ≤
        MonAC0.gateCountList l := by
    intro l
    induction l with
    | nil => simp [MonAC0.gateCountList]
    | cons c l ih =>
        simp only [List.flatMap_cons, gateCountList_append, MonAC0.gateCountList]
        cases c <;> simp [MonAC0.gateCountList, MonAC0.gateCount] <;> omega
  have := hsub cs; omega

private theorem andFlat_depth {n : ℕ} (cs : List (MonAC0 n)) (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ c ∈ cs, (∃ gs, c = .andGate gs) ∧ c.depth ≤ d) :
    (MonAC0.andFlat cs).depth ≤ d := by
  unfold MonAC0.andFlat MonAC0.depth
  have hsub : MonAC0.depthList
      (cs.flatMap fun c => match c with | .andGate gs => gs | other => [other]) ≤ d - 1 := by
    induction cs with
    | nil => simp [MonAC0.depthList]
    | cons c cs ih =>
        simp only [List.flatMap_cons, depthList_append]
        have hc := h c (List.mem_cons_self ..)
        rcases hc.1 with ⟨gs, rfl⟩
        have hgs : MonAC0.depthList gs ≤ d - 1 := by
          have := hc.2; simp only [MonAC0.depth] at this; omega
        exact max_le hgs (ih fun c' hc' => h c' (List.mem_cons_of_mem (.andGate gs) hc'))
  omega

private theorem orFlat_depth {n : ℕ} (cs : List (MonAC0 n)) (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ c ∈ cs, (∃ gs, c = .orGate gs) ∧ c.depth ≤ d) :
    (MonAC0.orFlat cs).depth ≤ d := by
  unfold MonAC0.orFlat MonAC0.depth
  have hsub : MonAC0.depthList
      (cs.flatMap fun c => match c with | .orGate gs => gs | other => [other]) ≤ d - 1 := by
    induction cs with
    | nil => simp [MonAC0.depthList]
    | cons c cs ih =>
        simp only [List.flatMap_cons, depthList_append]
        have hc := h c (List.mem_cons_self ..)
        rcases hc.1 with ⟨gs, rfl⟩
        have hgs : MonAC0.depthList gs ≤ d - 1 := by
          have := hc.2; simp only [MonAC0.depth] at this; omega
        exact max_le hgs (ih fun c' hc' => h c' (List.mem_cons_of_mem (.orGate gs) hc'))
  omega

/-- Exponent multiplier `E(d)` for the inductive bounded-depth upper bound (`E 2 = 2`,
`E (d + 1) = E d + 12 * d`). -/
def ubExpMul : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | d + 1 => ubExpMul d + 12 * d

private theorem ubExpMul_le (d : ℕ) (hd : 2 ≤ d) : ubExpMul d ≤ 6 * d ^ 2 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [ubExpMul]
  | succ d hd ih =>
      have heq : ubExpMul (d + 1) = ubExpMul d + 12 * d := by
        cases d with
        | zero => omega
        | succ d' =>
            cases d' with
            | zero => omega
            | succ d'' => rfl
      rw [heq]
      nlinarith

private theorem depth2_thKOn_or {n k : ℕ} (A : Finset (Fin n)) :
    ∃ C : MonAC0 n, (∃ gs, C = .orGate gs) ∧ C.depth ≤ 2 ∧
      C.gateCount ≤ 1 + A.card.choose k ∧
      ∀ x, C.eval x = thKOn A k x := by
  let gs : List (MonAC0 n) := (A.powersetCard k).toList.map fun S => .andGate (S.toList.map .var)
  refine ⟨.orGate gs, ⟨gs, rfl⟩, ?_, ?_, ?_⟩
  · simp only [MonAC0.depth]
    have hle : MonAC0.depthList gs ≤ 1 := by
      apply depthList_le_of_forall
      intro c hc
      rcases List.mem_map.mp hc with ⟨S, _, rfl⟩
      simp only [MonAC0.depth]
      have h0 : MonAC0.depthList (S.toList.map MonAC0.var) ≤ 0 := by
        apply depthList_le_of_forall
        intro v hv
        rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
        rfl
      omega
    omega
  · simp only [MonAC0.gateCount]
    have hgc : MonAC0.gateCountList gs ≤ gs.length * 1 := by
      apply gateCountList_le_of_forall
      intro c hc
      rcases List.mem_map.mp hc with ⟨S, _, rfl⟩
      simp only [MonAC0.gateCount]
      have h0 : MonAC0.gateCountList (S.toList.map MonAC0.var) ≤ (S.toList.map MonAC0.var).length * 0 := by
        apply gateCountList_le_of_forall
        intro v hv
        rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
        rfl
      simp at h0; omega
    have hlen : gs.length = A.card.choose k := by
      simp [gs, Finset.card_powersetCard]
    omega
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [MonAC0.eval, MonAC0.evalOr_eq_true_iff, thKOn, decide_eq_true_eq, gs,
      List.mem_map, Finset.mem_toList, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, ⟨S, ⟨hSA, hSc⟩, rfl⟩, hSev⟩
      simp only [MonAC0.eval, MonAC0.evalAnd_eq_true_iff, List.mem_map, Finset.mem_toList] at hSev
      have hsub : S ⊆ A.filter fun i => x i = true := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨hSA hi, hSev (.var i) ⟨i, hi, rfl⟩⟩
      rw [← hSc]
      exact Finset.card_le_card hsub
    · intro hk
      obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq hk
      refine ⟨.andGate (S.toList.map .var),
        ⟨S, ⟨Finset.Subset.trans hSsub (Finset.filter_subset _ _), hSc⟩, rfl⟩, ?_⟩
      simp only [MonAC0.eval, MonAC0.evalAnd_eq_true_iff, List.mem_map, Finset.mem_toList]
      rintro _ ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp (hSsub hi)).2

private theorem depth2_thKOn_and {n k : ℕ} (A : Finset (Fin n)) :
    ∃ C : MonAC0 n, (∃ gs, C = .andGate gs) ∧ C.depth ≤ 2 ∧
      C.gateCount ≤ 2 + A.card.choose (k - 1) ∧
      ∀ x, C.eval x = thKOn A k x := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨.andGate [], ⟨[], rfl⟩, by simp [MonAC0.depth, MonAC0.depthList],
      by simp [MonAC0.gateCount, MonAC0.gateCountList], fun x => by simp [MonAC0.eval, MonAC0.evalAnd, thKOn]⟩
  · by_cases hgt : A.card < k
    · refine ⟨.andGate [.orGate []], ⟨[.orGate []], rfl⟩,
        by simp [MonAC0.depth, MonAC0.depthList],
        by simp [MonAC0.gateCount, MonAC0.gateCountList], fun x => ?_⟩
      have hle : (A.filter fun i => x i = true).card ≤ A.card := Finset.card_filter_le _ _
      have hnot : ¬ k ≤ (A.filter fun i => x i = true).card := by omega
      simp [MonAC0.eval, MonAC0.evalAnd, MonAC0.evalOr, thKOn, hnot]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkn : k ≤ A.card := Nat.le_of_not_lt hgt
      let m := A.card - k + 1
      let gs : List (MonAC0 n) := (A.powersetCard m).toList.map fun M => .orGate (M.toList.map .var)
      refine ⟨.andGate gs, ⟨gs, rfl⟩, ?_, ?_, ?_⟩
      · simp only [MonAC0.depth]
        have hle : MonAC0.depthList gs ≤ 1 := by
          apply depthList_le_of_forall
          intro c hc
          rcases List.mem_map.mp hc with ⟨M, _, rfl⟩
          simp only [MonAC0.depth]
          have h0 : MonAC0.depthList (M.toList.map MonAC0.var) ≤ 0 := by
            apply depthList_le_of_forall
            intro v hv
            rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
            rfl
          omega
        omega
      · simp only [MonAC0.gateCount]
        have hgc : MonAC0.gateCountList gs ≤ gs.length * 1 := by
          apply gateCountList_le_of_forall
          intro c hc
          rcases List.mem_map.mp hc with ⟨M, _, rfl⟩
          simp only [MonAC0.gateCount]
          have h0 : MonAC0.gateCountList (M.toList.map MonAC0.var) ≤ (M.toList.map MonAC0.var).length * 0 := by
            apply gateCountList_le_of_forall
            intro v hv
            rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
            rfl
          simp at h0; omega
        have hlen : gs.length = A.card.choose (k - 1) := by
          have hsym : A.card.choose m = A.card.choose (k - 1) := by
            have := Nat.choose_symm (show k - 1 ≤ A.card by omega)
            rw [show A.card - (k - 1) = m by omega] at this
            exact this
          simp [gs, Finset.card_powersetCard, hsym]
        omega
      · intro x
        apply Bool.eq_iff_iff.mpr
        simp only [MonAC0.eval, MonAC0.evalAnd_eq_true_iff, thKOn, decide_eq_true_eq, gs,
          List.mem_map, Finset.mem_toList, Finset.mem_powersetCard]
        constructor
        · intro hall
          by_contra hlt
          push Not at hlt
          let zeros := A.filter fun i => x i = false
          have hpart : (A.filter fun i => x i = true).card + zeros.card = A.card := by
            have h := Finset.card_filter_add_card_filter_not (s := A) (p := fun i => x i = true)
            have heq : (A.filter fun i => ¬ x i = true) = zeros := by
              ext i; simp only [zeros, Finset.mem_filter]; cases x i <;> simp
            rwa [heq] at h
          have hmle : m ≤ zeros.card := by omega
          obtain ⟨M, hMsub, hMc⟩ := Finset.exists_subset_card_eq hmle
          have hMev := hall (.orGate (M.toList.map .var))
            ⟨M, ⟨Finset.Subset.trans hMsub (Finset.filter_subset _ _), hMc⟩, rfl⟩
          simp only [MonAC0.eval, MonAC0.evalOr_eq_true_iff, List.mem_map, Finset.mem_toList] at hMev
          rcases hMev with ⟨_, ⟨i, hi, rfl⟩, hxi⟩
          have hf := (Finset.mem_filter.mp (hMsub hi)).2
          change x i = true at hxi
          rw [hf] at hxi; exact Bool.false_ne_true hxi
        · rintro hk _ ⟨M, ⟨hMA, hMc⟩, rfl⟩
          simp only [MonAC0.eval, MonAC0.evalOr_eq_true_iff, List.mem_map, Finset.mem_toList]
          by_contra hnone
          push Not at hnone
          have hdisj : Disjoint M (A.filter fun i => x i = true) := by
            rw [Finset.disjoint_left]
            intro i hiM hiT
            have h1 := (Finset.mem_filter.mp hiT).2
            exact hnone (.var i) ⟨i, hiM, rfl⟩ h1
          have hsub : M ∪ (A.filter fun i => x i = true) ⊆ A :=
            Finset.union_subset hMA (Finset.filter_subset _ _)
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hMc] at hcard
          omega

private theorem exists_monAC0_thKOn_both_polarities {n B : ℕ} (hB : 32 ≤ B) :
    ∀ d : ℕ, 2 ≤ d → ∀ (A : Finset (Fin n)) (k : ℕ), k ≤ B ^ (d - 1) →
      (∃ C : MonAC0 n, (∃ gs, C = .orGate gs) ∧ C.depth ≤ d ∧
        C.gateCount ≤ (n + B + 2) ^ (ubExpMul d * B) ∧
        ∀ x, C.eval x = thKOn A k x) ∧
      (∃ C : MonAC0 n, (∃ gs, C = .andGate gs) ∧ C.depth ≤ d ∧
        C.gateCount ≤ (n + B + 2) ^ (ubExpMul d * B) ∧
        ∀ x, C.eval x = thKOn A k x) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
      intro A k hk
      simp only [Nat.reduceSub, pow_one] at hk
      have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
      have hch_le : ∀ j : ℕ, j ≤ B → 2 + A.card.choose j ≤ (n + B + 2) ^ (ubExpMul 2 * B) := by
        intro j hj
        have hch : A.card.choose j ≤ n ^ j := by
          calc A.card.choose j ≤ A.card ^ j := by
                have := Nat.descFactorial_le_pow A.card j
                rw [Nat.descFactorial_eq_factorial_mul_choose] at this
                exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)) this
            _ ≤ n ^ j := Nat.pow_le_pow_left hAn j
        have hpow : n ^ j ≤ (n + B + 2) ^ B := by
          calc n ^ j ≤ (n + B + 2) ^ j := Nat.pow_le_pow_left (by omega) j
            _ ≤ (n + B + 2) ^ B := Nat.pow_le_pow_right (by omega) hj
        have h2le : 3 ≤ (n + B + 2) ^ B := by
          calc 3 ≤ n + B + 2 := by omega
            _ = (n + B + 2) ^ 1 := (pow_one _).symm
            _ ≤ (n + B + 2) ^ B := Nat.pow_le_pow_right (by omega) (by omega)
        calc 2 + A.card.choose j ≤ 2 + (n + B + 2) ^ B := by omega
          _ ≤ 3 * (n + B + 2) ^ B := by omega
          _ ≤ (n + B + 2) ^ B * (n + B + 2) ^ B := Nat.mul_le_mul_right _ h2le
          _ = (n + B + 2) ^ (ubExpMul 2 * B) := by
              rw [← pow_add]; congr 1; simp [ubExpMul]; ring
      constructor
      · obtain ⟨C, hform, hdp, hgc, hev⟩ := depth2_thKOn_or (k := k) A
        exact ⟨C, hform, hdp, le_trans (by omega) (hch_le k hk), hev⟩
      · obtain ⟨C, hform, hdp, hgc, hev⟩ := depth2_thKOn_and (k := k) A
        exact ⟨C, hform, hdp, le_trans hgc (hch_le (k - 1) (by omega)), hev⟩
  | succ d hd ih =>
      intro A k hk
      simp only [Nat.add_sub_cancel] at hk
      have hEstep : ubExpMul (d + 1) = ubExpMul d + 12 * d := by
        cases d with
        | zero => omega
        | succ d' =>
            cases d' with
            | zero => omega
            | succ d'' => rfl
      have h2le : 2 ≤ (n + B + 2) ^ (ubExpMul (d + 1) * B) := by
        calc 2 ≤ n + B + 2 := by omega
          _ = (n + B + 2) ^ 1 := (pow_one _).symm
          _ ≤ (n + B + 2) ^ (ubExpMul (d + 1) * B) :=
              Nat.pow_le_pow_right (by omega) (by rw [hEstep]; nlinarith)
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨⟨.orGate [.andGate []], ⟨[.andGate []], rfl⟩,
            by simp [MonAC0.depth, MonAC0.depthList]; omega,
            by simpa [MonAC0.gateCount, MonAC0.gateCountList] using h2le,
            fun x => by simp [MonAC0.eval, MonAC0.evalOr, MonAC0.evalAnd, thKOn]⟩,
          ⟨.andGate [], ⟨[], rfl⟩,
            by simp [MonAC0.depth, MonAC0.depthList],
            le_trans (by simp [MonAC0.gateCount, MonAC0.gateCountList]) h2le,
            fun x => by simp [MonAC0.eval, MonAC0.evalAnd, thKOn]⟩⟩
      · by_cases hgt : A.card < k
        · have hfalse : ∀ x, thKOn A k x = false := by
            intro x
            have hle : (A.filter fun i => x i = true).card ≤ A.card := Finset.card_filter_le _ _
            have hnot : ¬ k ≤ (A.filter fun i => x i = true).card := by omega
            simp [thKOn, hnot]
          exact ⟨⟨.orGate [], ⟨[], rfl⟩,
              by simp [MonAC0.depth, MonAC0.depthList],
              le_trans (by simp [MonAC0.gateCount, MonAC0.gateCountList]) h2le,
              fun x => by simp [MonAC0.eval, MonAC0.evalOr, hfalse]⟩,
            ⟨.andGate [.orGate []], ⟨[.orGate []], rfl⟩,
              by simp [MonAC0.depth, MonAC0.depthList]; omega,
              by simpa [MonAC0.gateCount, MonAC0.gateCountList] using h2le,
              fun x => by simp [MonAC0.eval, MonAC0.evalAnd, MonAC0.evalOr, hfalse]⟩⟩
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hkA : k ≤ A.card := Nat.le_of_not_lt hgt
          let b : ℕ := 12 * B
          let r : ℕ := 6 * (k / b) + Nat.log 2 b + 8
          have hb1 : 1 ≤ b := by omega
          have hr1 : 1 ≤ r := by omega
          have h6k : 6 * k ≤ b * r := by
            have hdiv : k < b * (k / b + 1) := Nat.lt_mul_div_succ k (by omega)
            have h6a : 6 * k ≤ b * (6 * (k / b) + 6) := by nlinarith
            have h6b : 6 * (k / b) + 6 ≤ r := by omega
            exact le_trans h6a (Nat.mul_le_mul_left b h6b)
          have hlogb : Nat.log 2 b + 2 ≤ r := by omega
          have hr_le : r ≤ B ^ (d - 1) := by
            have hdiv_le : 12 * (k / b) ≤ B ^ (d - 1) := by
              have hmul : B * (12 * (k / b)) ≤ B * B ^ (d - 1) := by
                calc B * (12 * (k / b)) = b * (k / b) := by ring
                  _ ≤ k := Nat.mul_div_le k b
                  _ ≤ B ^ d := hk
                  _ = B * B ^ (d - 1) := by
                      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
              exact Nat.le_of_mul_le_mul_left hmul (by omega)
            have hlog_half : Nat.log 2 b + 8 ≤ B / 2 := nat_log_twelve_mul_add_eight_le_half hB
            have hBpow : B ≤ B ^ (d - 1) := by
              calc B = B ^ 1 := (pow_one B).symm
                _ ≤ B ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          obtain ⟨H, hHlen, hHcov⟩ :=
            exists_balanced_hash_family (n := n) (k := k) (b := b) (r := r) hb1
              (two_mul_b_choose_le_pow hb1 h6k hlogb)
          let M : ℕ := (n + B + 2) ^ (ubExpMul d * B)
          have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
          have hsize_step : 1 + (H.length * r ^ b) * (1 + b * M) ≤
              (n + B + 2) ^ (ubExpMul (d + 1) * B) := by
            have hHle : H.length ≤ n + B + 2 := by omega
            have hrpow : r ^ b ≤ (n + B + 2) ^ (12 * (d - 1) * B) := by
              calc r ^ b ≤ (B ^ (d - 1)) ^ b := Nat.pow_le_pow_left hr_le b
                _ = B ^ ((d - 1) * b) := (pow_mul B (d - 1) b).symm
                _ ≤ (n + B + 2) ^ ((d - 1) * b) := Nat.pow_le_pow_left (by omega) _
                _ = (n + B + 2) ^ (12 * (d - 1) * B) := by congr 1; ring
            have h1bM : 1 + b * M ≤ (n + B + 2) ^ 2 * M := by
              have h13 : 1 + b ≤ (n + B + 2) ^ 2 := by
                have : 1 + 12 * B ≤ B * B := by nlinarith
                have : B * B ≤ (n + B + 2) ^ 2 := by nlinarith
                omega
              calc 1 + b * M ≤ 1 * M + b * M := by omega
                _ = (1 + b) * M := by ring
                _ ≤ (n + B + 2) ^ 2 * M := Nat.mul_le_mul_right M h13
            have h2pow : 2 * (n + B + 2) ^ 3 ≤ (n + B + 2) ^ (12 * B) := by
              have h4 : 2 * (n + B + 2) ^ 3 ≤ (n + B + 2) ^ 4 := by
                calc 2 * (n + B + 2) ^ 3 ≤ (n + B + 2) * (n + B + 2) ^ 3 :=
                      Nat.mul_le_mul_right _ (by omega)
                  _ = (n + B + 2) ^ 4 := by ring
              exact le_trans h4 (Nat.pow_le_pow_right (by omega) (by omega))
            have hprod_pos : 1 ≤ (n + B + 2) ^ 3 * (n + B + 2) ^ (12 * (d - 1) * B) * M :=
              Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) hMpos
            calc 1 + (H.length * r ^ b) * (1 + b * M)
                ≤ 1 + ((n + B + 2) * (n + B + 2) ^ (12 * (d - 1) * B)) * ((n + B + 2) ^ 2 * M) := by
                  have h1 := Nat.mul_le_mul hHle hrpow
                  have h2 := Nat.mul_le_mul h1 h1bM
                  omega
              _ = 1 + (n + B + 2) ^ 3 * (n + B + 2) ^ (12 * (d - 1) * B) * M := by ring
              _ ≤ (n + B + 2) ^ 3 * (n + B + 2) ^ (12 * (d - 1) * B) * M +
                    (n + B + 2) ^ 3 * (n + B + 2) ^ (12 * (d - 1) * B) * M :=
                  Nat.add_le_add_right hprod_pos _
              _ = 2 * (n + B + 2) ^ 3 * (n + B + 2) ^ (12 * (d - 1) * B) * M := by ring
              _ ≤ (n + B + 2) ^ (12 * B) * (n + B + 2) ^ (12 * (d - 1) * B) * M :=
                  Nat.mul_le_mul_right M (Nat.mul_le_mul_right _ h2pow)
              _ = (n + B + 2) ^ (12 * B + 12 * (d - 1) * B + ubExpMul d * B) := by
                  simp only [M, ← pow_add]
              _ = (n + B + 2) ^ (ubExpMul (d + 1) * B) := by
                  congr 1; rw [hEstep]
                  have hd1 : (d - 1) + 1 = d := by omega
                  calc 12 * B + 12 * (d - 1) * B + ubExpMul d * B
                      = ubExpMul d * B + 12 * ((d - 1) + 1) * B := by ring
                    _ = (ubExpMul d + 12 * d) * B := by rw [hd1]; ring
          -- Helper: bucket partition sum identity
          have hbucket_sum : ∀ (h : Fin n → Fin b) (S : Finset (Fin n)),
              ∑ j : Fin b, (S.filter fun i => h i = j).card = S.card := by
            intro h S
            rw [← Finset.card_biUnion]
            · congr 1
              ext i
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨h i, hi, rfl⟩⟩
            · intro j₁ _ j₂ _ hne
              show Disjoint _ _
              rw [Finset.disjoint_left]
              intro i h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          -- Choose depth-d top-AND and top-OR subcircuits for every bucket & threshold ≤ B^(d-1)
          let childOR (S : Finset (Fin n)) (w : ℕ) (hw : w ≤ B ^ (d - 1)) : MonAC0 n :=
            Classical.choose (ih S w hw).1
          let childAND (S : Finset (Fin n)) (w : ℕ) (hw : w ≤ B ^ (d - 1)) : MonAC0 n :=
            Classical.choose (ih S w hw).2
          constructor
          · -- Top-OR depth-(d + 1) circuit
            let W : Finset (Fin b → Fin r) :=
              Finset.univ.filter fun w : Fin b → Fin r => ∑ j : Fin b, (w j).1 = k
            have hWcard : W.card ≤ r ^ b := by
              calc W.card ≤ (Finset.univ : Finset (Fin b → Fin r)).card := Finset.card_le_univ _
                _ = r ^ b := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
            let mkTerm (h : Fin n → Fin b) (w : Fin b → Fin r) : MonAC0 n :=
              MonAC0.andFlat (List.ofFn fun j : Fin b =>
                childAND (A.filter fun i => h i = j) (w j).1 (le_trans (le_of_lt (w j).2) hr_le))
            let gs : List (MonAC0 n) := H.flatMap fun h => W.toList.map (mkTerm h)
            refine ⟨.orGate gs, ⟨gs, rfl⟩, ?_, ?_, ?_⟩
            · simp only [MonAC0.depth]
              have hle : MonAC0.depthList gs ≤ d := by
                apply depthList_le_of_forall
                intro c hc
                rcases List.mem_flatMap.mp hc with ⟨h, _, hcw⟩
                rcases List.mem_map.mp hcw with ⟨w, _, rfl⟩
                apply andFlat_depth _ d (by omega)
                intro sub hsub
                rcases List.mem_ofFn.mp hsub with ⟨j, rfl⟩
                have hspec := Classical.choose_spec (ih (A.filter fun i => h i = j) (w j).1
                  (le_trans (le_of_lt (w j).2) hr_le)).2
                exact ⟨hspec.1, hspec.2.1⟩
              omega
            · simp only [MonAC0.gateCount]
              have hlen_gs : gs.length ≤ H.length * r ^ b := by
                have hfl : ∀ l : List (Fin n → Fin b),
                    (l.flatMap fun h => W.toList.map (mkTerm h)).length = l.length * W.card := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons h l ihL => simp [List.flatMap_cons, ihL, Nat.add_mul, Nat.add_comm]
                rw [hfl H]
                exact Nat.mul_le_mul_left H.length hWcard
              have hgc : MonAC0.gateCountList gs ≤ gs.length * (1 + b * M) := by
                apply gateCountList_le_of_forall
                intro c hc
                rcases List.mem_flatMap.mp hc with ⟨h, _, hcw⟩
                rcases List.mem_map.mp hcw with ⟨w, _, rfl⟩
                have h1 := andFlat_gateCount (List.ofFn fun j : Fin b =>
                  childAND (A.filter fun i => h i = j) (w j).1 (le_trans (le_of_lt (w j).2) hr_le))
                have h2 : MonAC0.gateCountList (List.ofFn fun j : Fin b =>
                    childAND (A.filter fun i => h i = j) (w j).1 (le_trans (le_of_lt (w j).2) hr_le)) ≤
                    b * M := by
                  have hle := gateCountList_le_of_forall
                    (List.ofFn fun j : Fin b =>
                      childAND (A.filter fun i => h i = j) (w j).1 (le_trans (le_of_lt (w j).2) hr_le)) M
                    (fun sub hsub => by
                      rcases List.mem_ofFn.mp hsub with ⟨j, rfl⟩
                      exact (Classical.choose_spec (ih (A.filter fun i => h i = j) (w j).1
                        (le_trans (le_of_lt (w j).2) hr_le)).2).2.2.1)
                  simpa [List.length_ofFn] using hle
                exact le_trans h1 (by omega)
              exact le_trans (by omega : 1 + MonAC0.gateCountList gs ≤ 1 + gs.length * (1 + b * M))
                (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen_gs) 1) hsize_step)
            · intro x
              apply Bool.eq_iff_iff.mpr
              simp only [MonAC0.eval, MonAC0.evalOr_eq_true_iff, thKOn, decide_eq_true_eq, gs,
                List.mem_flatMap, List.mem_map, Finset.mem_toList]
              constructor
              · rintro ⟨_, ⟨h, _, ⟨w, hwW, rfl⟩⟩, htev⟩
                rw [andFlat_eval, MonAC0.evalAnd_eq_true_iff] at htev
                have hsumw : ∑ j : Fin b, (w j).1 = k := (Finset.mem_filter.mp hwW).2
                have hge : ∀ j : Fin b, (w j).1 ≤ ((A.filter fun i => x i = true).filter
                    fun i => h i = j).card := by
                  intro j
                  have hcj := htev _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
                  have hev := (Classical.choose_spec (ih (A.filter fun i => h i = j) (w j).1
                    (le_trans (le_of_lt (w j).2) hr_le)).2).2.2.2 x
                  rw [hev] at hcj
                  have hfil : ((A.filter fun i => h i = j).filter fun i => x i = true) =
                      ((A.filter fun i => x i = true).filter fun i => h i = j) := by
                    ext i; simp only [Finset.mem_filter]; tauto
                  simpa [thKOn, hfil] using hcj
                calc k = ∑ j : Fin b, (w j).1 := hsumw.symm
                  _ ≤ ∑ j : Fin b, ((A.filter fun i => x i = true).filter fun i => h i = j).card :=
                      Finset.sum_le_sum (fun j _ => hge j)
                  _ = (A.filter fun i => x i = true).card := hbucket_sum h _
              · intro hkx
                obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq hkx
                obtain ⟨h, hhH, hgood⟩ := hHcov S hSc
                let w : Fin b → Fin r := fun j => ⟨(S.filter fun i => h i = j).card, hgood j⟩
                have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
                  simpa [w, hSc] using hbucket_sum h S⟩
                refine ⟨mkTerm h w, ⟨h, hhH, ⟨w, hwW, rfl⟩⟩, ?_⟩
                rw [andFlat_eval, MonAC0.evalAnd_eq_true_iff]
                intro sub hsub
                rcases List.mem_ofFn.mp hsub with ⟨j, rfl⟩
                have hev := (Classical.choose_spec (ih (A.filter fun i => h i = j) (w j).1
                  (le_trans (le_of_lt (w j).2) hr_le)).2).2.2.2 x
                rw [hev]
                simp only [thKOn, decide_eq_true_eq, w]
                apply Finset.card_le_card
                intro i hi
                have hiS := (Finset.mem_filter.mp hi).1
                have hhi := (Finset.mem_filter.mp hi).2
                have hiAx := hSsub hiS
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp hiAx).1, hhi⟩, (Finset.mem_filter.mp hiAx).2⟩
          · -- Top-AND depth-(d + 1) circuit
            let U : Finset (Fin b → Fin r) :=
              Finset.univ.filter fun u : Fin b → Fin r => ∑ j : Fin b, (u j).1 ≤ k - 1
            have hUcard : U.card ≤ r ^ b := by
              calc U.card ≤ (Finset.univ : Finset (Fin b → Fin r)).card := Finset.card_le_univ _
                _ = r ^ b := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
            let mkClause (h : Fin n → Fin b) (u : Fin b → Fin r) : MonAC0 n :=
              MonAC0.orFlat (List.ofFn fun j : Fin b =>
                childOR (A.filter fun i => h i = j) ((u j).1 + 1) (le_trans (u j).2 hr_le))
            let gs : List (MonAC0 n) := H.flatMap fun h => U.toList.map (mkClause h)
            refine ⟨.andGate gs, ⟨gs, rfl⟩, ?_, ?_, ?_⟩
            · simp only [MonAC0.depth]
              have hle : MonAC0.depthList gs ≤ d := by
                apply depthList_le_of_forall
                intro c hc
                rcases List.mem_flatMap.mp hc with ⟨h, _, hcu⟩
                rcases List.mem_map.mp hcu with ⟨u, _, rfl⟩
                apply orFlat_depth _ d (by omega)
                intro sub hsub
                rcases List.mem_ofFn.mp hsub with ⟨j, rfl⟩
                have hspec := Classical.choose_spec (ih (A.filter fun i => h i = j) ((u j).1 + 1)
                  (le_trans (u j).2 hr_le)).1
                exact ⟨hspec.1, hspec.2.1⟩
              omega
            · simp only [MonAC0.gateCount]
              have hlen_gs : gs.length ≤ H.length * r ^ b := by
                have hfl : ∀ l : List (Fin n → Fin b),
                    (l.flatMap fun h => U.toList.map (mkClause h)).length = l.length * U.card := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons h l ihL => simp [List.flatMap_cons, ihL, Nat.add_mul, Nat.add_comm]
                rw [hfl H]
                exact Nat.mul_le_mul_left H.length hUcard
              have hgc : MonAC0.gateCountList gs ≤ gs.length * (1 + b * M) := by
                apply gateCountList_le_of_forall
                intro c hc
                rcases List.mem_flatMap.mp hc with ⟨h, _, hcu⟩
                rcases List.mem_map.mp hcu with ⟨u, _, rfl⟩
                have h1 := orFlat_gateCount (List.ofFn fun j : Fin b =>
                  childOR (A.filter fun i => h i = j) ((u j).1 + 1) (le_trans (u j).2 hr_le))
                have h2 : MonAC0.gateCountList (List.ofFn fun j : Fin b =>
                    childOR (A.filter fun i => h i = j) ((u j).1 + 1) (le_trans (u j).2 hr_le)) ≤
                    b * M := by
                  have hle := gateCountList_le_of_forall
                    (List.ofFn fun j : Fin b =>
                      childOR (A.filter fun i => h i = j) ((u j).1 + 1) (le_trans (u j).2 hr_le)) M
                    (fun sub hsub => by
                      rcases List.mem_ofFn.mp hsub with ⟨j, rfl⟩
                      exact (Classical.choose_spec (ih (A.filter fun i => h i = j) ((u j).1 + 1)
                        (le_trans (u j).2 hr_le)).1).2.2.1)
                  simpa [List.length_ofFn] using hle
                exact le_trans h1 (by omega)
              exact le_trans (by omega : 1 + MonAC0.gateCountList gs ≤ 1 + gs.length * (1 + b * M))
                (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen_gs) 1) hsize_step)
            · intro x
              apply Bool.eq_iff_iff.mpr
              simp only [MonAC0.eval, MonAC0.evalAnd_eq_true_iff, thKOn, decide_eq_true_eq, gs,
                List.mem_flatMap, List.mem_map, Finset.mem_toList]
              constructor
              · intro hall
                by_contra hlt
                push Not at hlt
                let S := A.filter fun i => x i = true
                have hSlt : S.card < k := hlt
                have hSsub : S ⊆ A := Finset.filter_subset _ _
                have hrest : k - S.card ≤ (A \ S).card := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub]
                  omega
                obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrest
                have hdisj : Disjoint S E :=
                  Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
                let S' := S ∪ E
                have hS'card : S'.card = k := by
                  rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
                obtain ⟨h, hhH, hgood⟩ := hHcov S' hS'card
                have hSgood : ∀ j : Fin b, (S.filter fun i => h i = j).card < r := fun j =>
                  lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _
                    Finset.subset_union_left)) (hgood j)
                let u : Fin b → Fin r := fun j => ⟨(S.filter fun i => h i = j).card, hSgood j⟩
                have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
                  have hsum := hbucket_sum h S
                  change ∑ j : Fin b, (S.filter fun i => h i = j).card ≤ k - 1
                  omega⟩
                have hcl := hall (mkClause h u) ⟨h, hhH, ⟨u, huU, rfl⟩⟩
                rw [orFlat_eval, MonAC0.evalOr_eq_true_iff] at hcl
                rcases hcl with ⟨sub, hsub, hsubTrue⟩
                rcases List.mem_ofFn.mp hsub with ⟨j, rfl⟩
                have hev := (Classical.choose_spec (ih (A.filter fun i => h i = j) ((u j).1 + 1)
                  (le_trans (u j).2 hr_le)).1).2.2.2 x
                rw [hev] at hsubTrue
                have hfil : ((A.filter fun i => h i = j).filter fun i => x i = true) =
                    (S.filter fun i => h i = j) := by
                  ext i; simp only [S, Finset.mem_filter]; tauto
                simp only [thKOn, decide_eq_true_eq, hfil, u] at hsubTrue
                omega
              · rintro hkx _ ⟨h, _, ⟨u, huU, rfl⟩⟩
                rw [orFlat_eval, MonAC0.evalOr_eq_true_iff]
                have hsumu : ∑ j : Fin b, (u j).1 ≤ k - 1 := (Finset.mem_filter.mp huU).2
                have hexj : ∃ j : Fin b, (u j).1 <
                    ((A.filter fun i => x i = true).filter fun i => h i = j).card := by
                  by_contra hall
                  push Not at hall
                  have hsum_le : ∑ j : Fin b, ((A.filter fun i => x i = true).filter
                      fun i => h i = j).card ≤ ∑ j : Fin b, (u j).1 :=
                    Finset.sum_le_sum (fun j _ => hall j)
                  rw [hbucket_sum h _] at hsum_le
                  omega
                rcases hexj with ⟨j, hj⟩
                refine ⟨childOR (A.filter fun i => h i = j) ((u j).1 + 1) (le_trans (u j).2 hr_le),
                  List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
                have hev := (Classical.choose_spec (ih (A.filter fun i => h i = j) ((u j).1 + 1)
                  (le_trans (u j).2 hr_le)).1).2.2.2 x
                rw [hev]
                have hfil : ((A.filter fun i => h i = j).filter fun i => x i = true) =
                    ((A.filter fun i => x i = true).filter fun i => h i = j) := by
                  ext i; simp only [Finset.mem_filter]; tauto
                simp only [thKOn, decide_eq_true_eq, hfil]
                omega

/-- **Matching Bounded-Depth Upper Bound (Klawe–Paul–Pippenger–Yannakakis 1984 / Boppana 1986):**
For every depth `d ≥ 2` and `1 ≤ k ≤ n`, there exists a depth-`d` unbounded-fan-in monotone
circuit `MonAC0 n` computing `Th_k^n` with gate count at most
`Real.exp ((800 * d ^ 2) * k ^ (1 / (d - 1)) * Real.log (n + 2))`, matching Boppana's
`exp(Ω(k^{1/(d-1)}))` lower bound in the exponent up to a logarithmic factor. -/
theorem boppana86_threshold_k_monAC0_ub {n k d : ℕ} (hd2 : 2 ≤ d) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ C : MonAC0 n, C.depth ≤ d ∧ (∀ x : Fin n → Bool, C.eval x = thK n k x) ∧
      (C.gateCount : ℝ) ≤
        Real.exp ((800 * (d : ℝ) ^ 2) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
          Real.log ((n : ℝ) + 2)) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hd1_nat : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let rK : ℝ := (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  have hrK_ge1 : (1 : ℝ) ≤ rK := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact Real.one_le_rpow hkR (by positivity)
  have hrK_le_k : rK ≤ (k : ℝ) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hinv : (1 : ℝ) / ((d : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hd1_pos]
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    calc rK = (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := rfl
      _ ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hkR hinv
      _ = (k : ℝ) := Real.rpow_one _
  let B : ℕ := max 32 (Nat.ceil rK)
  have hB32 : 32 ≤ B := le_max_left 32 _
  have hB_ge_rK : rK ≤ (B : ℝ) :=
    le_trans (Nat.le_ceil rK) (by exact_mod_cast le_max_right 32 (Nat.ceil rK))
  have hk_le_Bpow : k ≤ B ^ (d - 1) := by
    have h1 : (k : ℝ) ≤ (B : ℝ) ^ (d - 1) := by
      have hpow := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ rK) hB_ge_rK (d - 1)
      have hrKpow : rK ^ (d - 1) = (k : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ)), hd1_nat,
          one_div_mul_cancel (ne_of_gt hd1_pos), Real.rpow_one]
      rwa [hrKpow] at hpow
    exact_mod_cast h1
  obtain ⟨C, _, hdp, hgc, hev⟩ :=
    (exists_monAC0_thKOn_both_polarities (n := n) hB32 d hd2 Finset.univ k hk_le_Bpow).1
  refine ⟨C, hdp, fun x => by rw [hev x, thKOn_univ], ?_⟩
  have hB_le_rK : (B : ℝ) ≤ 33 * rK := by
    have hceil : (Nat.ceil rK : ℝ) < rK + 1 := Nat.ceil_lt_add_one (by linarith)
    rcases max_cases 32 (Nat.ceil rK) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [show B = 32 from hEq]; push_cast; linarith
    · rw [show B = Nat.ceil rK from hEq]; linarith
  have hB_le_n : B ≤ n + 32 := by
    have hceil : Nat.ceil rK ≤ k := Nat.ceil_le.mpr hrK_le_k
    omega
  have hbase_le : ((n + B + 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 2) ^ (4 : ℕ) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hBR : (B : ℝ) ≤ (n : ℝ) + 32 := by exact_mod_cast hB_le_n
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg ((n : ℝ) + 2)]
  have hlog_pos : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact Real.log_nonneg (by linarith)
  have hE_le : (ubExpMul d : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by
    exact_mod_cast ubExpMul_le d hd2
  calc (C.gateCount : ℝ)
      ≤ ((n + B + 2 : ℕ) : ℝ) ^ (ubExpMul d * B) := by exact_mod_cast hgc
    _ ≤ (((n : ℝ) + 2) ^ (4 : ℕ)) ^ (ubExpMul d * B) :=
        pow_le_pow_left₀ (by positivity) hbase_le _
    _ = ((n : ℝ) + 2) ^ (4 * (ubExpMul d * B)) := by rw [← pow_mul]
    _ = Real.exp (((4 * (ubExpMul d * B) : ℕ) : ℝ) * Real.log ((n : ℝ) + 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2),
          mul_comm]
    _ ≤ Real.exp ((800 * (d : ℝ) ^ 2) * rK * Real.log ((n : ℝ) + 2)) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hlog_pos
        push_cast
        have h1 : 4 * ((ubExpMul d : ℝ) * (B : ℝ)) ≤ 4 * ((6 * (d : ℝ) ^ 2) * (33 * rK)) := by
          gcongr
        nlinarith [sq_nonneg (d : ℝ)]

/-- Explicit two-block depth-3 `MonDAG n` computing `Th_k^n` with at most
`2 ^ (n / 2) + 2 ^ (n - n / 2) + k + 2` gates, yielding an exponential `O(2^{n/2})` vs.
`Ω(2^n / n)` improvement over depth-2 monotone circuits for `MAJ_n`. -/
noncomputable def depth3TwoBlockDAG (n k : ℕ) : MonDAG n :=
  let m := n / 2
  let B₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < m
  let B₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => m ≤ i.1
  let L₀ : List (Finset (Fin n)) := B₀.powerset.toList
  let L₁ : List (Finset (Fin n)) := B₁.powerset.toList
  let g0 : List (MonDAGGate n) := L₀.map fun M => { isOr := true, vars := M.toList, wires := [] }
  let g1 : List (MonDAGGate n) := L₁.map fun M => { isOr := true, vars := M.toList, wires := [] }
  let off1 : ℕ := L₀.length
  let mkMid (w : ℕ) : MonDAGGate n :=
    if w ≤ B₀.card ∧ k - w ≤ B₁.card then
      let w0 : List ℕ := (List.range L₀.length).filter fun idx =>
        decide (w > 0 ∧ (L₀.getD idx ∅).card = B₀.card - w + 1)
      let w1 : List ℕ := (List.range L₁.length).filter fun idx =>
        decide (k - w > 0 ∧ (L₁.getD idx ∅).card = B₁.card - (k - w) + 1)
      { isOr := false, vars := [], wires := w0 ++ w1.map (fun idx => off1 + idx) }
    else
      { isOr := true, vars := [], wires := [] }
  let mid : List (MonDAGGate n) := (List.range (k + 1)).map mkMid
  let offMid : ℕ := g0.length + g1.length
  let top : MonDAGGate n :=
    { isOr := true, vars := [], wires := (List.range (k + 1)).map (fun w => offMid + w) }
  { gates := g0 ++ g1 ++ mid ++ [top], output := offMid + mid.length }

/-- `depth3TwoBlockDAG n k` is well-formed, has depth `≤ 3`, gate count
`2 ^ (n / 2) + 2 ^ (n - n / 2) + k + 2`, and computes `Th_k^n` exactly. -/
theorem depth3TwoBlockDAG_spec (n k : ℕ) :
    (depth3TwoBlockDAG n k).WellFormed ∧
    (depth3TwoBlockDAG n k).depth ≤ 3 ∧
    (depth3TwoBlockDAG n k).gateCount = 2 ^ (n / 2) + 2 ^ (n - n / 2) + k + 2 ∧
    ∀ x : Fin n → Bool, (depth3TwoBlockDAG n k).eval x = thK n k x := by
  let m := n / 2
  let B₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < m
  let B₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => m ≤ i.1
  have hB₀card : B₀.card = m := by
    have hbij : B₀.card = (Finset.univ : Finset (Fin m)).card := by
      apply Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
      · intro j _
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self n 2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by ext; rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hB₁card : B₁.card = n - m := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.1 < m)
    have hEq : (Finset.univ.filter fun i : Fin n => ¬ i.1 < m) = B₁ := by
      ext i; simp only [B₁, Finset.mem_filter, not_lt]
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hpart
    change B₀.card + B₁.card = n at hpart
    omega
  let L₀ : List (Finset (Fin n)) := B₀.powerset.toList
  let L₁ : List (Finset (Fin n)) := B₁.powerset.toList
  have hL₀len : L₀.length = 2 ^ m := by simp [L₀, Finset.card_powerset, hB₀card]
  have hL₁len : L₁.length = 2 ^ (n - m) := by simp [L₁, Finset.card_powerset, hB₁card]
  let g0 : List (MonDAGGate n) := L₀.map fun M => { isOr := true, vars := M.toList, wires := [] }
  let g1 : List (MonDAGGate n) := L₁.map fun M => { isOr := true, vars := M.toList, wires := [] }
  let off1 : ℕ := L₀.length
  let mkMid (w : ℕ) : MonDAGGate n :=
    if w ≤ B₀.card ∧ k - w ≤ B₁.card then
      let w0 : List ℕ := (List.range L₀.length).filter fun idx =>
        decide (w > 0 ∧ (L₀.getD idx ∅).card = B₀.card - w + 1)
      let w1 : List ℕ := (List.range L₁.length).filter fun idx =>
        decide (k - w > 0 ∧ (L₁.getD idx ∅).card = B₁.card - (k - w) + 1)
      { isOr := false, vars := [], wires := w0 ++ w1.map (fun idx => off1 + idx) }
    else
      { isOr := true, vars := [], wires := [] }
  let mid : List (MonDAGGate n) := (List.range (k + 1)).map mkMid
  let offMid : ℕ := g0.length + g1.length
  let top : MonDAGGate n :=
    { isOr := true, vars := [], wires := (List.range (k + 1)).map (fun w => offMid + w) }
  let C : MonDAG n := { gates := g0 ++ g1 ++ mid ++ [top], output := offMid + mid.length }
  change C.WellFormed ∧ C.depth ≤ 3 ∧ C.gateCount = 2 ^ m + 2 ^ (n - m) + k + 2 ∧
    ∀ x : Fin n → Bool, C.eval x = thK n k x
  have hg0len : g0.length = L₀.length := List.length_map _
  have hg1len : g1.length = L₁.length := List.length_map _
  have hmidlen : mid.length = k + 1 := by simp [mid]
  have hlenC : C.gates.length = 2 ^ m + 2 ^ (n - m) + k + 2 := by
    simp only [C, List.length_append, List.length_singleton, hg0len, hg1len, hmidlen,
      hL₀len, hL₁len]; omega
  have hwf : C.WellFormed := by
    refine ⟨fun i hi j hj => ?_, Or.inr ?_⟩
    · dsimp only [C] at hi hj
      by_cases h0 : i < (g0 ++ g1).length
      · have h0m : i < (g0 ++ g1 ++ mid).length := by simp only [List.length_append] at h0 ⊢; omega
        rw [List.getElem_append_left h0m, List.getElem_append_left h0] at hj
        by_cases h00 : i < g0.length
        · rw [List.getElem_append_left h00] at hj; simp [g0] at hj
        · rw [List.getElem_append_right (Nat.le_of_not_lt h00)] at hj; simp [g1] at hj
      · by_cases h1 : i < (g0 ++ g1 ++ mid).length
        · rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_of_not_lt h0)] at hj
          simp only [mid, List.getElem_map, List.getElem_range] at hj
          unfold mkMid at hj
          split_ifs at hj
          · simp only [List.mem_append, List.mem_filter, List.mem_range, List.mem_map] at hj
            rcases hj with ⟨hidx, _⟩ | ⟨idx, hidx, rfl⟩
            · simp only [List.length_append] at h0; omega
            · have := hidx.1
              simp only [List.length_append] at h0; omega
          · simp at hj
        · rw [List.getElem_append_right (Nat.le_of_not_lt h1)] at hj
          have hiEq : i = (g0 ++ g1 ++ mid).length := by
            simp only [List.length_append, List.length_singleton] at hi h1 ⊢; omega
          subst hiEq
          simp only [Nat.sub_self, List.getElem_cons_zero, top, List.mem_map, List.mem_range] at hj
          rcases hj with ⟨w, hw, rfl⟩
          simp only [List.length_append, hmidlen, offMid]; omega
    · simp only [C, List.length_append, List.length_singleton, offMid]; omega
  -- Helper: depths of layers 0, 1, 2, 3
  have hd_le3 : C.depth ≤ 3 := by
    have hd_all : ∀ i (hi : i < C.gates.length),
        (MonDAG.depths C.gates)[i]'(by
          unfold MonDAG.depths; rw [foldl_append_length]; simp; exact hi) ≤
        if i < offMid then 1 else if i < offMid + mid.length then 2 else 3 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
          intro hi
          rw [monDAG_depths_getElem C hwf i hi]
          unfold MonDAGGate.depthStep
          by_cases h0 : i < offMid
          · simp only [h0, ↓reduceIte]
            have hw : (C.gates[i]'hi).wires = [] := by
              dsimp only [C]
              have h0' : i < (g0 ++ g1).length := by simpa [offMid] using h0
              have h0m : i < (g0 ++ g1 ++ mid).length := by simp only [List.length_append] at h0' ⊢; omega
              rw [List.getElem_append_left h0m, List.getElem_append_left h0']
              by_cases h00 : i < g0.length
              · rw [List.getElem_append_left h00]; simp [g0]
              · rw [List.getElem_append_right (Nat.le_of_not_lt h00)]; simp [g1]
            rw [hw]; simp
          · by_cases h1 : i < offMid + mid.length
            · simp only [h0, h1, ↓reduceIte]
              have hfold : (C.gates[i]'hi).wires.foldl
                  (fun acc j => max acc ((MonDAG.depths C.gates).getD j 0)) 0 ≤ 1 := by
                apply foldl_max_map_le _ _ 0 1 (by omega)
                intro j hj
                have hjlt : j < offMid := by
                  dsimp only [C] at hj
                  have h0' : ¬ i < (g0 ++ g1).length := by simpa [offMid] using h0
                  have h1' : i < (g0 ++ g1 ++ mid).length := by
                    simp only [List.length_append, offMid] at h1 ⊢; omega
                  rw [List.getElem_append_left h1', List.getElem_append_right (Nat.le_of_not_lt h0')] at hj
                  simp only [mid, List.getElem_map, List.getElem_range] at hj
                  unfold mkMid at hj
                  split_ifs at hj
                  · simp only [List.mem_append, List.mem_filter, List.mem_range, List.mem_map] at hj
                    rcases hj with ⟨hidx, _⟩ | ⟨idx, hidx, rfl⟩
                    · omega
                    · have := hidx.1; omega
                  · simp at hj
                have hji : j < i := hwf.1 i hi j hj
                have hjC : j < C.gates.length := lt_trans hji hi
                have hjD : j < (MonDAG.depths C.gates).length := by
                  unfold MonDAG.depths; rw [foldl_append_length]; simp; exact hjC
                simp only [List.getD, List.getElem?_eq_getElem hjD, Option.getD_some]
                have hih := ih j hji hjC
                simpa [hjlt] using hih
              omega
            · simp only [h0, h1, ↓reduceIte]
              have hfold : (C.gates[i]'hi).wires.foldl
                  (fun acc j => max acc ((MonDAG.depths C.gates).getD j 0)) 0 ≤ 2 := by
                apply foldl_max_map_le _ _ 0 2 (by omega)
                intro j hj
                have hji : j < i := hwf.1 i hi j hj
                have hjC : j < C.gates.length := lt_trans hji hi
                have hjlt : j < offMid + mid.length := by
                  have : i = offMid + mid.length := by
                    simp only [C, List.length_append, List.length_singleton] at hi; omega
                  omega
                have hjD : j < (MonDAG.depths C.gates).length := by
                  unfold MonDAG.depths; rw [foldl_append_length]; simp; exact hjC
                simp only [List.getD, List.getElem?_eq_getElem hjD, Option.getD_some]
                have hih := ih j hji hjC
                split_ifs at hih <;> omega
              omega
    unfold MonDAG.depth
    apply bop_foldl_max_le_of_forall _ 0 3 (by omega)
    intro dp hdp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdp
    have hiC : i < C.gates.length := by
      unfold MonDAG.depths at hi; rw [foldl_append_length] at hi; simp at hi; exact hi
    have h := hd_all i hiC
    split_ifs at h <;> omega
  refine ⟨hwf, hd_le3, hlenC, fun x => ?_⟩
  -- Layer 1 evaluations
  have hev_g0 : ∀ idx (hidx : idx < L₀.length),
      (MonDAG.evalAll C.gates x).getD idx true = orClause (L₀[idx]'hidx) x := by
    intro idx hidx
    have hiC : idx < C.gates.length := by simp only [C, List.length_append]; omega
    have hiE : idx < (MonDAG.evalAll C.gates x).length := by
      unfold MonDAG.evalAll; rw [foldl_append_length]; simp; exact hiC
    simp only [List.getD, List.getElem?_eq_getElem hiE, Option.getD_some]
    rw [monDAG_evalAll_getElem C hwf x idx hiC]
    have hgate : C.gates[idx]'hiC = { isOr := true, vars := (L₀[idx]'hidx).toList, wires := [] } := by
      dsimp only [C]
      have h0 : idx < g0.length := by omega
      have h01 : idx < (g0 ++ g1).length := by simp only [List.length_append]; omega
      have h01m : idx < (g0 ++ g1 ++ mid).length := by simp only [List.length_append]; omega
      rw [List.getElem_append_left h01m, List.getElem_append_left h01, List.getElem_append_left h0]
      simp [g0]
    rw [hgate]
    simp only [MonDAGGate.evalStep, ↓reduceIte, List.any_nil, Bool.or_false, orClause]
    apply Bool.eq_iff_iff.mpr; simp [Finset.mem_toList]
  have hev_g1 : ∀ idx (hidx : idx < L₁.length),
      (MonDAG.evalAll C.gates x).getD (off1 + idx) true = orClause (L₁[idx]'hidx) x := by
    intro idx hidx
    have hiC : off1 + idx < C.gates.length := by simp only [C, List.length_append]; omega
    have hiE : off1 + idx < (MonDAG.evalAll C.gates x).length := by
      unfold MonDAG.evalAll; rw [foldl_append_length]; simp; exact hiC
    simp only [List.getD, List.getElem?_eq_getElem hiE, Option.getD_some]
    rw [monDAG_evalAll_getElem C hwf x (off1 + idx) hiC]
    have hgate : C.gates[off1 + idx]'hiC = { isOr := true, vars := (L₁[idx]'hidx).toList, wires := [] } := by
      dsimp only [C]
      have h01 : off1 + idx < (g0 ++ g1).length := by simp only [List.length_append]; omega
      have h01m : off1 + idx < (g0 ++ g1 ++ mid).length := by simp only [List.length_append]; omega
      rw [List.getElem_append_left h01m, List.getElem_append_left h01,
        List.getElem_append_right (by omega)]
      simp [g1, off1, hg0len]
    rw [hgate]
    simp only [MonDAGGate.evalStep, ↓reduceIte, List.any_nil, Bool.or_false, orClause]
    apply Bool.eq_iff_iff.mpr; simp [Finset.mem_toList]
  -- Helper: CNF characterization of `thKOn B w`
  have hcnf_block : ∀ (B : Finset (Fin n)) (L : List (Finset (Fin n))) (w : ℕ),
      (∀ M, M ∈ L ↔ M ⊆ B) → w ≤ B.card →
      ((∀ idx (hidx : idx < L.length), (w > 0 ∧ (L[idx]'hidx).card = B.card - w + 1) →
          orClause (L[idx]'hidx) x = true) ↔
        w ≤ (B.filter fun i => x i = true).card) := by
    intro B L w hLmem hwB
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
      constructor
      · intro hall
        by_contra hlt
        push Not at hlt
        let zeros := B.filter fun i => x i = false
        have hpart : (B.filter fun i => x i = true).card + zeros.card = B.card := by
          have h := Finset.card_filter_add_card_filter_not (s := B) (p := fun i => x i = true)
          have heq : (B.filter fun i => ¬ x i = true) = zeros := by
            ext i; simp only [zeros, Finset.mem_filter]; cases x i <;> simp
          rwa [heq] at h
        obtain ⟨M, hMsub, hMc⟩ := Finset.exists_subset_card_eq (show B.card - w + 1 ≤ zeros.card by omega)
        have hMmem : M ∈ L := (hLmem M).mpr (Finset.Subset.trans hMsub (Finset.filter_subset _ _))
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hMmem
        have hor := hall idx hidx ⟨by omega, by rw [hget]; exact hMc⟩
        rw [hget] at hor
        obtain ⟨i, hiM, hxi⟩ := of_decide_eq_true hor
        have hf := (Finset.mem_filter.mp (hMsub hiM)).2
        rw [hf] at hxi; exact Bool.false_ne_true hxi
      · intro hwle idx hidx ⟨_, hMc⟩
        by_contra hfalse
        have hnot : ¬ ∃ i ∈ L[idx]'hidx, x i = true := by
          intro h; exact hfalse (decide_eq_true h)
        have hdisj : Disjoint (L[idx]'hidx) (B.filter fun i => x i = true) := by
          rw [Finset.disjoint_left]
          intro i hiM hiT
          exact hnot ⟨i, hiM, (Finset.mem_filter.mp hiT).2⟩
        have hMA : L[idx]'hidx ⊆ B := (hLmem _).mp (List.getElem_mem hidx)
        have hcard := Finset.card_le_card
          (Finset.union_subset hMA (Finset.filter_subset (fun i => x i = true) B))
        rw [Finset.card_union_of_disjoint hdisj, hMc] at hcard
        omega
  -- Layer 2 evaluations
  have hev_mid : ∀ w (hw : w < k + 1),
      (MonDAG.evalAll C.gates x).getD (offMid + w) false =
        decide (w ≤ (B₀.filter fun i => x i = true).card ∧
          k - w ≤ (B₁.filter fun i => x i = true).card) := by
    intro w hw
    have hiC : offMid + w < C.gates.length := by
      simp only [C, List.length_append, List.length_singleton, hmidlen]; omega
    have hiE : offMid + w < (MonDAG.evalAll C.gates x).length := by
      unfold MonDAG.evalAll; rw [foldl_append_length]; simp; exact hiC
    simp only [List.getD, List.getElem?_eq_getElem hiE, Option.getD_some]
    rw [monDAG_evalAll_getElem C hwf x (offMid + w) hiC]
    have hgate : C.gates[offMid + w]'hiC = mkMid w := by
      dsimp only [C]
      rw [List.getElem_append_left (by simp only [List.length_append, hmidlen]; omega),
        List.getElem_append_right (by simp only [List.length_append, offMid]; omega)]
      simp [mid, offMid]
    rw [hgate]
    by_cases hfeas : w ≤ B₀.card ∧ k - w ≤ B₁.card
    · simp only [mkMid, hfeas, and_self, ↓reduceIte, MonDAGGate.evalStep, Bool.false_eq_true,
        List.all_nil, Bool.true_and, List.all_append]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, List.mem_range,
        List.mem_map, decide_eq_true_eq]
      have h0iff := hcnf_block B₀ L₀ w (fun M => by simp [L₀, Finset.mem_powerset]) hfeas.1
      have h1iff := hcnf_block B₁ L₁ (k - w) (fun M => by simp [L₁, Finset.mem_powerset]) hfeas.2
      rw [← h0iff, ← h1iff]
      constructor
      · rintro ⟨ha0, ha1⟩
        refine ⟨fun idx hidx hcond => ?_, fun idx hidx hcond => ?_⟩
        · have hget : L₀.getD idx ∅ = L₀[idx]'hidx := by
            simp [List.getD, List.getElem?_eq_getElem hidx]
          have := ha0 idx ⟨hidx, by rwa [hget]⟩
          rwa [hev_g0 idx hidx] at this
        · have hget : L₁.getD idx ∅ = L₁[idx]'hidx := by
            simp [List.getD, List.getElem?_eq_getElem hidx]
          have := ha1 (off1 + idx) ⟨idx, ⟨hidx, by rwa [hget]⟩, rfl⟩
          rwa [hev_g1 idx hidx] at this
      · rintro ⟨ha0, ha1⟩
        refine ⟨fun idx ⟨hidx, hcond⟩ => ?_, ?_⟩
        · have hget : L₀.getD idx ∅ = L₀[idx]'hidx := by
            simp [List.getD, List.getElem?_eq_getElem hidx]
          rw [hev_g0 idx hidx]
          exact ha0 idx hidx (by rwa [← hget])
        · rintro _ ⟨idx, ⟨hidx, hcond⟩, rfl⟩
          have hget : L₁.getD idx ∅ = L₁[idx]'hidx := by
            simp [List.getD, List.getElem?_eq_getElem hidx]
          rw [hev_g1 idx hidx]
          exact ha1 idx hidx (by rwa [← hget])
    · simp only [mkMid, hfeas, ↓reduceIte, MonDAGGate.evalStep, List.any_nil, Bool.or_false]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨h0, h1⟩
      exact hfeas ⟨le_trans h0 (Finset.card_filter_le _ _), le_trans h1 (Finset.card_filter_le _ _)⟩
  -- Top gate evaluation
  have houtLt : C.output < C.gates.length := by
    simp only [C, List.length_append, List.length_singleton]; omega
  have houtE : C.output < (MonDAG.evalAll C.gates x).length := by
    unfold MonDAG.evalAll; rw [foldl_append_length]; simp; exact houtLt
  unfold MonDAG.eval
  simp only [List.getD, List.getElem?_eq_getElem houtE, Option.getD_some]
  rw [monDAG_evalAll_getElem C hwf x C.output houtLt]
  have htop : C.gates[C.output]'houtLt = top := by
    dsimp only [C]
    have heq : offMid + mid.length = (g0 ++ g1 ++ mid).length := by
      simp only [List.length_append, offMid]
    simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  rw [htop]
  simp only [top, MonDAGGate.evalStep, ↓reduceIte, List.any_nil, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, List.mem_range, thK, decide_eq_true_eq]
  have hsumB : (B₀.filter fun i => x i = true).card + (B₁.filter fun i => x i = true).card =
      hammingWeight x := by
    unfold hammingWeight
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [B₀, B₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
      · intro hx; by_cases h : i.1 < m
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨Nat.le_of_not_lt h, hx⟩
    · rw [Finset.disjoint_left]
      intro i h0 h1
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      omega
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hval⟩
    rw [hev_mid w hw] at hval
    obtain ⟨h0, h1⟩ := of_decide_eq_true hval
    omega
  · intro hk
    let w := min k (B₀.filter fun i => x i = true).card
    refine ⟨offMid + w, ⟨w, by omega, rfl⟩, ?_⟩
    rw [hev_mid w (by omega)]
    exact decide_eq_true ⟨Nat.min_le_right _ _, by omega⟩

/-- **Boppana (1986) Bounded-Depth Monotone Threshold Hierarchy & Depth-Tradeoff Theorem:**
Bundles (1) the exact depth-2 `C(n, k)` / `C(n, k - 1)` lower bound, (2) the general depth-`d`
exponential lower bound `exp((1 / 4096) * k ^ (1 / (d - 1)))`, (3) the matching depth-`d`
upper bound `exp((800 * d ^ 2) * k ^ (1 / (d - 1)) * log (n + 2))`, and (4) the explicit
depth-3 `2 ^ (n / 2) + 2 ^ (n - n / 2) + k + 2` construction showing exponential depth-3
savings over depth-2 `C(n, ⌊n/2⌋)` for `MAJ_n`. -/
theorem boppana86_monotone_threshold_depth_tradeoff {n k d : ℕ} (hd2 : 2 ≤ d)
    (h2k : 2 * k ≤ n) (hkLarge : 2048 ^ (d - 1) + 1 ≤ k) :
    (∀ C : MonAC0 n, C.depth ≤ d → (∀ x, C.eval x = thK n k x) →
      Real.exp ((1 / 4096 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.gateCount : ℝ)) ∧
    (∃ C : MonAC0 n, C.depth ≤ d ∧ (∀ x, C.eval x = thK n k x) ∧
      (C.gateCount : ℝ) ≤
        Real.exp ((800 * (d : ℝ) ^ 2) * (k : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
          Real.log ((n : ℝ) + 2))) ∧
    (∀ F : MonDNF n, (∀ x, evalDNF F x = thK n k x) → n.choose k ≤ F.length) ∧
    (∃ D : MonDAG n, D.WellFormed ∧ D.depth ≤ 3 ∧
      D.gateCount = 2 ^ (n / 2) + 2 ^ (n - n / 2) + k + 2 ∧
      ∀ x, D.eval x = thK n k x) := by
  have h2048 : 2048 ≤ 2048 ^ (d - 1) := by
    calc 2048 = 2048 ^ 1 := (pow_one 2048).symm
      _ ≤ 2048 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨fun C hdp hcomp => boppana86_threshold_k_monAC0_lb hd2 h2k hkLarge C hdp hcomp,
    boppana86_threshold_k_monAC0_ub hd2 (by omega) (by omega),
    fun F hF => monDNF_thK_size_ge_choose F hF,
    ⟨depth3TwoBlockDAG n k, depth3TwoBlockDAG_spec n k⟩⟩

/-! ## Section 4: Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Exact canonical monotone DNF for `Th_k^n`: list of all `k`-element subsets of `Fin n`. -/
noncomputable def canonicalThKDNF (n k : ℕ) : MonDNF n :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).toList

/-- `canonicalThKDNF n k` computes `Th_k^n` with exact length `n.choose k`. -/
theorem canonicalThKDNF_spec (n k : ℕ) :
    (canonicalThKDNF n k).length = n.choose k ∧
    ∀ x : Fin n → Bool, evalDNF (canonicalThKDNF n k) x = thK n k x := by
  refine ⟨by simp [canonicalThKDNF, Finset.card_powersetCard], fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [canonicalThKDNF, evalDNF_eq_true_iff, Finset.mem_toList, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, andTerm, thK, decide_eq_true_eq]
  unfold hammingWeight
  constructor
  · rintro ⟨S, hSc, hS⟩
    rw [← hSc]
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hi⟩)
  · intro hk
    obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq hk
    exact ⟨S, hSc, fun i hi => (Finset.mem_filter.mp (hSsub hi)).2⟩

/-- **Concrete Witness (`MAJ_3`):** `MAJ_3 = Th_2^3` is computed by a monotone DNF of exact
size `3 = C(3, 2)`, and every monotone DNF computing `MAJ_3` has at least `3` terms. -/
theorem maj3_depth2_exact_witness :
    (∃ F : MonDNF 3, F.length = 3 ∧ ∀ x, evalDNF F x = maj 3 x) ∧
    (∀ F : MonDNF 3, (∀ x, evalDNF F x = maj 3 x) → 3 ≤ F.length) := by
  refine ⟨⟨canonicalThKDNF 3 2, ?_, (canonicalThKDNF_spec 3 2).2⟩, fun F hF => ?_⟩
  · rw [(canonicalThKDNF_spec 3 2).1]; decide
  · have := monDNF_thK_size_ge_choose F hF
    simpa [show Nat.choose 3 2 = 3 by decide] using this

/-- **Concrete Witness (`MAJ_5`):** `MAJ_5 = Th_3^5` is computed by a monotone DNF of exact
size `10 = C(5, 3)`, and every monotone DNF computing `MAJ_5` has at least `10` terms. -/
theorem maj5_depth2_exact_witness :
    (∃ F : MonDNF 5, F.length = 10 ∧ ∀ x, evalDNF F x = maj 5 x) ∧
    (∀ F : MonDNF 5, (∀ x, evalDNF F x = maj 5 x) → 10 ≤ F.length) := by
  refine ⟨⟨canonicalThKDNF 5 3, ?_, (canonicalThKDNF_spec 5 3).2⟩, fun F hF => ?_⟩
  · rw [(canonicalThKDNF_spec 5 3).1]; decide
  · have := monDNF_thK_size_ge_choose F hF
    simpa [show Nat.choose 5 3 = 10 by decide] using this

/-- **Concrete Witness (`Th_2^4`):** `Th_2^4` is computed by a monotone DNF of exact size
`6 = C(4, 2)`, and every monotone DNF computing `Th_2^4` has at least `6` terms. -/
theorem th2_4_depth2_exact_witness :
    (∃ F : MonDNF 4, F.length = 6 ∧ ∀ x, evalDNF F x = thK 4 2 x) ∧
    (∀ F : MonDNF 4, (∀ x, evalDNF F x = thK 4 2 x) → 6 ≤ F.length) := by
  refine ⟨⟨canonicalThKDNF 4 2, ?_, (canonicalThKDNF_spec 4 2).2⟩, fun F hF => ?_⟩
  · rw [(canonicalThKDNF_spec 4 2).1]; decide
  · have := monDNF_thK_size_ge_choose F hF
    simpa [show Nat.choose 4 2 = 6 by decide] using this

/-- **Concrete Depth-3 vs. Depth-2 Savings Witness (`MAJ_15`):**
`MAJ_15 = Th_8^{15}` is computed by a well-formed depth-3 `MonDAG 15` with exactly `394` gates,
whereas every depth-2 monotone DNF or CNF for `MAJ_15` requires at least `6,435 = C(15, 8)`
terms or clauses (`394 < 6,435`, a `> 16x` concrete separation). -/
theorem maj15_depth3_vs_depth2_witness :
    (∃ D : MonDAG 15, D.WellFormed ∧ D.depth ≤ 3 ∧ D.gateCount = 394 ∧
      ∀ x, D.eval x = maj 15 x) ∧
    (∀ F : MonDNF 15, (∀ x, evalDNF F x = maj 15 x) → 6435 ≤ F.length) ∧
    (∀ F : MonCNF 15, (∀ x, evalCNF F x = maj 15 x) → 6435 ≤ F.length) ∧
    394 < 6435 := by
  obtain ⟨hwf, hd, hgc, hev⟩ := depth3TwoBlockDAG_spec 15 8
  refine ⟨⟨depth3TwoBlockDAG 15 8, hwf, hd, by norm_num at hgc; exact hgc, hev⟩,
    fun F hF => by
      have := monDNF_thK_size_ge_choose F hF
      simpa [show Nat.choose 15 8 = 6435 by decide] using this,
    fun F hF => by
      have := monCNF_thK_size_ge_choose (by omega) (by omega) F hF
      simpa [show Nat.choose 15 7 = 6435 by decide] using this,
    by decide⟩

/-- **Endpoint Sharpness (`k = 1`, `OR_n`):** For every `n ≥ 1`, `Th_1^n` is computed by a
single depth-1 `OR` gate (`gateCount = 1`, matching `k^{1/(d-1)} = 1`). -/
theorem thK_one_sharpness_witness (n : ℕ) :
    ∃ C : MonAC0 n, C.depth = 1 ∧ C.gateCount = 1 ∧
      ∀ x : Fin n → Bool, C.eval x = thK n 1 x := by
  let C : MonAC0 n := .orGate (List.ofFn fun i : Fin n => .var i)
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, MonAC0.depth]
    have h0 : MonAC0.depthList (List.ofFn fun i : Fin n => MonAC0.var i) ≤ 0 := by
      apply depthList_le_of_forall
      intro c hc; rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩; rfl
    omega
  · simp only [C, MonAC0.gateCount]
    have h0 : MonAC0.gateCountList (List.ofFn fun i : Fin n => MonAC0.var i) ≤
        (List.ofFn fun i : Fin n => MonAC0.var i).length * 0 := by
      apply gateCountList_le_of_forall
      intro c hc; rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩; rfl
    simp at h0; omega
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [C, MonAC0.eval, MonAC0.evalOr_eq_true_iff, List.mem_ofFn, thK, decide_eq_true_eq]
    unfold hammingWeight
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hxi⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin n => x j = true).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
      omega
    · intro h1
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j : Fin n => x j = true).card)
      exact ⟨.var i, ⟨i, rfl⟩, (Finset.mem_filter.mp hi).2⟩

/-- **Endpoint Sharpness (`k = n`, `AND_n`):** For every `n`, `Th_n^n` is computed by a
single depth-1 `AND` gate (`gateCount = 1`). -/
theorem thK_all_sharpness_witness (n : ℕ) :
    ∃ C : MonAC0 n, C.depth = 1 ∧ C.gateCount = 1 ∧
      ∀ x : Fin n → Bool, C.eval x = thK n n x := by
  let C : MonAC0 n := .andGate (List.ofFn fun i : Fin n => .var i)
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, MonAC0.depth]
    have h0 : MonAC0.depthList (List.ofFn fun i : Fin n => MonAC0.var i) ≤ 0 := by
      apply depthList_le_of_forall
      intro c hc; rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩; rfl
    omega
  · simp only [C, MonAC0.gateCount]
    have h0 : MonAC0.gateCountList (List.ofFn fun i : Fin n => MonAC0.var i) ≤
        (List.ofFn fun i : Fin n => MonAC0.var i).length * 0 := by
      apply gateCountList_le_of_forall
      intro c hc; rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩; rfl
    simp at h0; omega
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [C, MonAC0.eval, MonAC0.evalAnd_eq_true_iff, List.mem_ofFn, thK, decide_eq_true_eq]
    unfold hammingWeight
    constructor
    · intro hall
      have hEq : (Finset.univ.filter fun j : Fin n => x j = true) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hall (.var j) ⟨j, rfl⟩
      rw [hEq, Finset.card_univ, Fintype.card_fin]
    · rintro hn _ ⟨i, rfl⟩
      have hle : (Finset.univ.filter fun j : Fin n => x j = true).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin n => x j = true)
      have hEq : (Finset.univ.filter fun j : Fin n => x j = true) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
      have hi : i ∈ Finset.univ.filter fun j : Fin n => x j = true := by rw [hEq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2

end PNP.Boppana86

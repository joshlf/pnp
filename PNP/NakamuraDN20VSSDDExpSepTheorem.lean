/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.NakamuraDN20VSSDDCore

/-!
# Variable Shift SDDs: Universal-Vtree SDD Lower Bound & Exponential Separation

This module formalizes **Claim 16** and **Theorem 13** of Kengo Nakamura, Shuhei Denzumi, and
Masaaki Nishino, *"Variable Shift SDD: A More Succinct Sentential Decision Diagram"* (*SEA 2020*,
LIPIcs Vol. 160, pp. 22:1-22:13; full version `arXiv:2004.02502v1`, Section 6.2 and Appendix A),
anchored directly on `PNP.XCD12SDDCanonicityAndApplyCore` and `PNP.NakamuraDN20VSSDDCore`:

1. **Universal-Vtree SDD Lower Bound (Claim 16):**
   - For any Boolean function `f` with at least two essential variables, any valid `XCD12.Vtree`
     `v`, and any concrete `XCD12.SDD` `G` respecting `v` and computing `f`, every essential
     variable appears as a reachable literal vertex distinct from `G.root`, forcing
     `(essVars f).card <= 2 * G.decompSize` and `((essVars f).card + 1) / 2 <= G.decompSize`
     (`claim16_sdd_universal_vtree_lb`).
2. **Complete-Binary-Tree Matching Family `f_j` (`M_j = 2 ^ (j + 1) - 2` Variables):**
   - Recursive definition `matchingFn j` and auxiliary top-free matching predicate
     `matchingPrimeFn j`, exact equivalence to the explicit complete-binary-tree pairwise-conflict
     CNF `matchingTreeCNF j`, and proof that every variable is semantically essential
     (`matchingFn_essVars_eq_univ`).
   - Corollary: every `XCD12.SDD` computing `matchingFn j` under *any* valid `XCD12.Vtree`
     satisfies `2 ^ j - 1 <= G.decompSize` and `2 ^ j - 1 <= G.size`.
3. **Explicit Linear-Size Compressed, Trimmed VS-SDD DAG `matchingVSSDD j` (`[NDN20-E6]`):**
   - Recursive vtree `matchingVtree j` (`v_j`, Figure 2(b)) with isomorphic left/right halves
     `L_h ~ R_h` and isomorphic recursive subtrees `v_{h-1}(Y) ~ v_{h-1}(Z)`.
   - Bottom-up joint DAG `matchingVSSDD j` sharing `{f_h, not f_h, f'_h, not f'_h}` and
     `{A_h, B_h, C_h, D_h, E_h}` across all isomorphic subtrees, achieving exact decomposition size
     `2` at `j = 1` and `20 * j - 21` for all `j >= 2`, while satisfying `IsVSSDDRespecting`,
     `IsCompressedVSSDD`, `IsTrimmedVSSDD`, and `IdenticalVtreeRule`.
4. **Theorem 13 (`theorem13_vssdd_exp_separation` & `theorem13_strict_gap_ge_7`):**
   - Unconditional exponential separation (`20 * j - 21` vs. `>= 2 ^ j - 1` across every valid
     `XCD12.Vtree`), with explicit strict separation `20 * j - 21 < 2 ^ j - 1` for all `j >= 7`.
-/

set_option autoImplicit false

namespace PNP.NakamuraDN20VSSDDExpSepTheorem

open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.NakamuraDN20VSSDDCore

/-! ## Section 1: Universal-Vtree SDD Lower Bound (Claim 16) -/

section Claim16

/-- Reachability of vertex `idx` from `G.root` in a concrete `XCD12.SDD`. -/
inductive SDDReachable {n : Nat} (G : SDD n) : Nat -> Prop where
  | root : SDDReachable G G.root
  | prime {i : Nat} {u : Vtree n} {elems : List (Prod Nat Nat)} {e : Prod Nat Nat} :
      SDDReachable G i -> G.nodes[i]? = some (.decomp u elems) -> Membership.mem elems e ->
      SDDReachable G e.1
  | sub {i : Nat} {u : Vtree n} {elems : List (Prod Nat Nat)} {e : Prod Nat Nat} :
      SDDReachable G i -> G.nodes[i]? = some (.decomp u elems) -> Membership.mem elems e ->
      SDDReachable G e.2

/-- Collects all literal variables occurring at or below vertex `idx` in a topologically ordered
`SDDNode` table. -/
def sddLitVarsAt {n : Nat} (nodes : List (SDDNode n)) (idx : Nat) : Finset (Fin n) :=
  match nodes[idx]? with
  | none => {}
  | some (.const _) => {}
  | some (.lit var _) => {var}
  | some (.decomp _ elems) =>
      elems.foldr (fun e acc =>
        Union.union (if _hp : e.1 < idx then sddLitVarsAt nodes e.1 else {})
          (Union.union (if _hs : e.2 < idx then sddLitVarsAt nodes e.2 else {}) acc)) {}
termination_by idx

/-- Helper: membership in `foldr` union over a list of elements. -/
private theorem mem_foldr_union {alpha : Type} [DecidableEq alpha] {beta : Type}
    (f : beta -> Finset alpha) (l : List beta) (init : Finset alpha) (x : alpha) :
    Membership.mem (l.foldr (fun b acc => Union.union (f b) acc) init) x <->
      (exists b, Membership.mem l b /\ Membership.mem (f b) x) \/ Membership.mem init x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    . intro h
      rcases h with ha | hex | hinit
      . exact Or.inl (Exists.intro a (And.intro (Or.inl rfl) ha))
      . cases hex with | intro b hb => exact Or.inl (Exists.intro b (And.intro (Or.inr hb.1) hb.2))
      . exact Or.inr hinit
    . intro h
      rcases h with hex | hinit
      . cases hex with | intro b hb =>
        rcases hb.1 with rfl | hrest
        . exact Or.inl hb.2
        . exact Or.inr (Or.inl (Exists.intro b (And.intro hrest hb.2)))
      . exact Or.inr (Or.inr hinit)

/-- Every vertex `idx` of an `SDD` depends only on `sddLitVarsAt nodes idx`. -/
theorem evalSDDAt_dependsOnlyOn_litVarsAt {n : Nat} (nodes : List (SDDNode n)) (idx : Nat) :
    DependsOnlyOn (fun x => evalSDDAt nodes x idx) (sddLitVarsAt nodes idx) := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro x y hagree; dsimp only
    rw [evalSDDAt, evalSDDAt]
    rw [sddLitVarsAt] at hagree
    cases hnd : nodes[idx]? with
    | none => rfl
    | some nd =>
      simp only [hnd] at hagree
      cases nd with
      | const _ => rfl
      | lit var pos =>
        have hv : x var = y var := hagree var (Finset.mem_singleton_self var)
        simp only [hv]
      | decomp u elems =>
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
        have hstep : forall e, Membership.mem elems e ->
            (if _hp : e.1 < idx then evalSDDAt nodes x e.1 else false) =
              (if _hp : e.1 < idx then evalSDDAt nodes y e.1 else false) /\
            (if _hs : e.2 < idx then evalSDDAt nodes x e.2 else false) =
              (if _hs : e.2 < idx then evalSDDAt nodes y e.2 else false) := fun e he => by
          have hmemF : forall w,
              Membership.mem (Union.union (if _hp : e.1 < idx then sddLitVarsAt nodes e.1 else {})
                (if _hs : e.2 < idx then sddLitVarsAt nodes e.2 else {})) w ->
              x w = y w := fun w hw => by
            apply hagree w
            have hfold := (mem_foldr_union
              (fun e' => Union.union (if _hp : e'.1 < idx then sddLitVarsAt nodes e'.1 else {})
                (if _hs : e'.2 < idx then sddLitVarsAt nodes e'.2 else {})) elems {} w).2
              (Or.inl (Exists.intro e (And.intro he hw)))
            simpa [Finset.union_assoc] using hfold
          constructor
          . by_cases hp : e.1 < idx
            . simp only [hp, dite_true]
              exact ih e.1 hp x y (fun w hw => hmemF w (Finset.mem_union_left _ (by simp [hp, hw])))
            . simp [hp]
          . by_cases hs : e.2 < idx
            . simp only [hs, dite_true]
              exact ih e.2 hs x y (fun w hw => hmemF w (Finset.mem_union_right _ (by simp [hs, hw])))
            . simp [hs]
        constructor
        . intro hex; cases hex with | intro e he =>
          have hst := hstep e he.1
          exact Exists.intro e (And.intro he.1 (And.intro (hst.1.symm.trans he.2.1) (hst.2.symm.trans he.2.2)))
        . intro hex; cases hex with | intro e he =>
          have hst := hstep e he.1
          exact Exists.intro e (And.intro he.1 (And.intro (hst.1.trans he.2.1) (hst.2.trans he.2.2)))

/-- Every variable in `sddLitVarsAt G.nodes idx` for a reachable vertex `idx` occurs at a reachable
`.lit var _` vertex of `G`. -/
theorem sddLitVarsAt_reachable_lit {n : Nat} {G : SDD n} {idx : Nat} {var : Fin n}
    (hr : SDDReachable G idx) (hmem : Membership.mem (sddLitVarsAt G.nodes idx) var) :
    exists j pos, SDDReachable G j /\ G.nodes[j]? = some (.lit var pos) := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    rw [sddLitVarsAt] at hmem
    cases hnd : G.nodes[idx]? with
    | none => simp [hnd] at hmem
    | some nd =>
      simp only [hnd] at hmem
      cases nd with
      | const _ => simp at hmem
      | lit v pos =>
        have hvEq := Finset.mem_singleton.1 hmem; subst hvEq
        exact Exists.intro idx (Exists.intro pos (And.intro hr hnd))
      | decomp u elems =>
        have hfold : Membership.mem (elems.foldr (fun e acc =>
            Union.union (Union.union (if _hp : e.1 < idx then sddLitVarsAt G.nodes e.1 else {})
              (if _hs : e.2 < idx then sddLitVarsAt G.nodes e.2 else {})) acc) {}) var := by
          simpa [Finset.union_assoc] using hmem
        rcases (mem_foldr_union _ elems {} var).1 hfold with hex | hemp
        . cases hex with | intro e he =>
          rcases Finset.mem_union.1 he.2 with h1 | h2
          . by_cases hp : e.1 < idx
            . simp only [hp, dite_true] at h1
              exact ih e.1 hp (SDDReachable.prime hr hnd he.1) h1
            . simp [hp] at h1
          . by_cases hs : e.2 < idx
            . simp only [hs, dite_true] at h2
              exact ih e.2 hs (SDDReachable.sub hr hnd he.1) h2
            . simp [hs] at h2
        . simp at hemp

/-- Flat list of all prime and sub child vertex pointers across all decomposition nodes in an
`SDDNode` table. -/
def sddDecompChildPtrs {n : Nat} (nodes : List (SDDNode n)) : List Nat :=
  nodes.flatMap fun nd =>
    match nd with
    | .const _ => []
    | .lit _ _ => []
    | .decomp _ elems => elems.flatMap fun e => [e.1, e.2]

/-- The total number of decomposition child pointers equals `2 * G.decompSize`. -/
theorem sddDecompChildPtrs_length {n : Nat} (G : SDD n) :
    (sddDecompChildPtrs G.nodes).length = 2 * G.decompSize := by
  unfold sddDecompChildPtrs SDD.decompSize
  induction G.nodes with
  | nil => simp
  | cons nd rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
    cases nd with
    | const _ => simp [SDDNode.decompSize]
    | lit _ _ => simp [SDDNode.decompSize]
    | decomp _ elems =>
      have hlen : (elems.flatMap fun e => [e.1, e.2]).length = 2 * elems.length := by
        induction elems with
        | nil => simp
        | cons _ tl iht => simp [List.flatMap_cons, iht]; omega
      simp [SDDNode.decompSize, hlen]; omega

/-- Any reachable vertex `j != G.root` occurs in `sddDecompChildPtrs G.nodes`. -/
theorem mem_sddDecompChildPtrs_of_reachable_ne_root {n : Nat} {G : SDD n} {j : Nat}
    (hr : SDDReachable G j) (hne : Ne j G.root) :
    Membership.mem (sddDecompChildPtrs G.nodes) j := by
  cases hr with
  | root => exact absurd rfl hne
  | @prime i u elems e _ hnd he =>
    unfold sddDecompChildPtrs
    exact List.mem_flatMap.2 (Exists.intro (.decomp u elems)
      (And.intro (List.mem_of_getElem? hnd) (List.mem_flatMap.2 (Exists.intro e (And.intro he (by simp))))))
  | @sub i u elems e _ hnd he =>
    unfold sddDecompChildPtrs
    exact List.mem_flatMap.2 (Exists.intro (.decomp u elems)
      (And.intro (List.mem_of_getElem? hnd) (List.mem_flatMap.2 (Exists.intro e (And.intro he (by simp))))))

/-- Helper: `filterMap` of literal variables from child pointers. -/
private def sddChildLitVarList {n : Nat} (G : SDD n) : List (Fin n) :=
  (sddDecompChildPtrs G.nodes).filterMap fun j =>
    match G.nodes[j]? with
    | some (SDDNode.lit var _) => some var
    | _ => none

/-- **Claim 16 (Universal-Vtree SDD Lower Bound, Appendix A):** for any Boolean function `f` with
at least `2` essential variables, any valid `XCD12.Vtree` `v`, and any concrete `XCD12.SDD` `G`
respecting `v` and computing `f`, `(essVars f).card <= 2 * G.decompSize`, hence
`((essVars f).card + 1) / 2 <= G.decompSize` and `((essVars f).card + 1) / 2 <= G.size`. -/
theorem claim16_sdd_universal_vtree_lb {n : Nat} {v : Vtree n} {G : SDD n}
    {f : (Fin n -> Bool) -> Bool} (_hresp : IsSDDRespecting v G)
    (heval : forall x : Fin n -> Bool, evalSDD G x = f x)
    (hcard2 : 2 <= (essVars f).card) :
    (essVars f).card <= 2 * G.decompSize /\
    ((essVars f).card + 1) / 2 <= G.decompSize /\
    ((essVars f).card + 1) / 2 <= G.size := by
  have hfEq : evalSDD G = f := funext heval
  have hrootNotLit : forall var pos, Ne G.nodes[G.root]? (some (.lit var pos)) := fun var pos hnd => by
    have hsing : essVars f = {var} := by
      rw [<- hfEq]
      exact (essVars_singleton_iff_lit (evalSDD G) var).2
        (Exists.intro pos fun x => evalSDDAt_lit G.nodes x hnd)
    rw [hsing, Finset.card_singleton] at hcard2; omega
  have hsub : essVars f <= (sddChildLitVarList G).toFinset := fun var hvar => by
    have hmemLit : Membership.mem (sddLitVarsAt G.nodes G.root) var := by
      have hdep := evalSDDAt_dependsOnlyOn_litVarsAt G.nodes G.root
      have hss := essVars_subset_of_dependsOnlyOn hdep
      rw [show (fun x => evalSDDAt G.nodes x G.root) = f from hfEq] at hss
      exact hss hvar
    cases sddLitVarsAt_reachable_lit SDDReachable.root hmemLit with | intro j hj =>
    cases hj with | intro pos hjp =>
    have hne : Ne j G.root := fun heq => by subst heq; exact hrootNotLit var pos hjp.2
    have hptr := mem_sddDecompChildPtrs_of_reachable_ne_root hjp.1 hne
    rw [List.mem_toFinset]
    unfold sddChildLitVarList
    exact List.mem_filterMap.2 (Exists.intro j (And.intro hptr (by simp [hjp.2])))
  have hle1 : (essVars f).card <= (sddChildLitVarList G).toFinset.card := Finset.card_le_card hsub
  have hle2 : (sddChildLitVarList G).toFinset.card <= (sddChildLitVarList G).length := List.toFinset_card_le _
  have hle3 : (sddChildLitVarList G).length <= (sddDecompChildPtrs G.nodes).length := List.length_filterMap_le _ _
  have hle4 : (essVars f).card <= 2 * G.decompSize := by
    rw [sddDecompChildPtrs_length] at hle3; omega
  have hsz : G.decompSize <= G.size := by unfold SDD.size; omega
  exact And.intro hle4 (And.intro (by omega) (by omega))

end Claim16

/-! ## Section 2: Complete-Binary-Tree Matching Family `f_j` & Essentiality -/

section MatchingFamily

/-- Number of edge variables in the level-`j` complete binary tree: `M_j = 2 ^ (j + 1) - 2`. -/
def matchingVars (j : Nat) : Nat := 2 ^ (j + 1) - 2

/-- `2 <= 2 ^ (j + 1)` for every `j : Nat`. -/
theorem two_le_pow_succ (j : Nat) : 2 <= 2 ^ (j + 1) := by
  induction j with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Recursive variable count identity `matchingVars (h + 1) = 2 + matchingVars h + matchingVars h`. -/
theorem matchingVars_succ (h : Nat) :
    matchingVars (h + 1) = 2 + matchingVars h + matchingVars h := by
  unfold matchingVars
  have h2 := two_le_pow_succ h
  rw [Nat.pow_succ]; omega

/-- `matchingVars j` is at least `2` for every `1 <= j`. -/
theorem two_le_matchingVars {j : Nat} (hj : 1 <= j) : 2 <= matchingVars j := by
  cases j with
  | zero => omega
  | succ h => rw [matchingVars_succ]; omega

/-- Left subtree variable embedding `Fin (matchingVars h) -> Fin (matchingVars (h + 1))`. -/
def matchingLeftEmb (h : Nat) (i : Fin (matchingVars h)) : Fin (matchingVars (h + 1)) :=
  Fin.mk (2 + i.val) (by have hms := matchingVars_succ h; omega)

/-- Right subtree variable embedding `Fin (matchingVars h) -> Fin (matchingVars (h + 1))`. -/
def matchingRightEmb (h : Nat) (i : Fin (matchingVars h)) : Fin (matchingVars (h + 1)) :=
  Fin.mk (2 + matchingVars h + i.val) (by have hms := matchingVars_succ h; omega)

/-- Injectivity of `matchingLeftEmb h`. -/
theorem matchingLeftEmb_injective (h : Nat) : Function.Injective (matchingLeftEmb h) := by
  intro a b hab; apply Fin.ext; have hv := congrArg Fin.val hab; simp [matchingLeftEmb] at hv; omega

/-- Injectivity of `matchingRightEmb h`. -/
theorem matchingRightEmb_injective (h : Nat) : Function.Injective (matchingRightEmb h) := by
  intro a b hab; apply Fin.ext; have hv := congrArg Fin.val hab; simp [matchingRightEmb] at hv; omega

/-- Top-left edge variable `X_1` at index `0` in `Fin (matchingVars (h + 1))`. -/
def matchingTopLeft (h : Nat) : Fin (matchingVars (h + 1)) :=
  Fin.mk 0 (by have hms := matchingVars_succ h; omega)

/-- Top-right edge variable `X_2` at index `1` in `Fin (matchingVars (h + 1))`. -/
def matchingTopRight (h : Nat) : Fin (matchingVars (h + 1)) :=
  Fin.mk 1 (by have hms := matchingVars_succ h; omega)

/-- Restricts an assignment on `matchingVars (h + 1)` variables to the left subtree `Y`. -/
def matchingLeftAssign (h : Nat) (x : Fin (matchingVars (h + 1)) -> Bool) :
    Fin (matchingVars h) -> Bool :=
  fun i => x (matchingLeftEmb h i)

/-- Restricts an assignment on `matchingVars (h + 1)` variables to the right subtree `Z`. -/
def matchingRightAssign (h : Nat) (x : Fin (matchingVars (h + 1)) -> Bool) :
    Fin (matchingVars h) -> Bool :=
  fun i => x (matchingRightEmb h i)

-- Mutually recursive definitions of `matchingFn` (`f_j`) and `matchingPrimeFn` (`f'_j`).
mutual
  /-- Tree-matching Boolean function `f_j` over `matchingVars j = 2 ^ (j + 1) - 2` edges. -/
  def matchingFn : (j : Nat) -> (Fin (matchingVars j) -> Bool) -> Bool
    | 0, _ => true
    | h + 1, x =>
      let x1 := x (matchingTopLeft h)
      let x2 := x (matchingTopRight h)
      let y := matchingLeftAssign h x
      let z := matchingRightAssign h x
      !(x1 && x2) &&
      (if x1 then matchingPrimeFn h y else matchingFn h y) &&
      (if x2 then matchingPrimeFn h z else matchingFn h z)

  /-- Top-free tree-matching Boolean function `f'_j(X) = not X_1 /\ not X_2 /\ f_j(X)`. -/
  def matchingPrimeFn : (j : Nat) -> (Fin (matchingVars j) -> Bool) -> Bool
    | 0, _ => true
    | h + 1, x =>
      !x (matchingTopLeft h) && !x (matchingTopRight h) &&
      matchingFn h (matchingLeftAssign h x) &&
      matchingFn h (matchingRightAssign h x)
end

/-- Explicit pairwise-conflict CNF formulation of the complete-binary-tree matching predicate:
forbidding every pair of incident edges (`(X_1, X_2)`, `(X_1, Y_0)`, `(X_1, Y_1)`, `(X_2, Z_0)`,
`(X_2, Z_1)`, and recursively all incident edge pairs in `Y` and `Z`). -/
def matchingTreeCNF : (j : Nat) -> (Fin (matchingVars j) -> Bool) -> Bool
  | 0, _ => true
  | 1, x => !(x (matchingTopLeft 0) && x (matchingTopRight 0))
  | h + 2, x =>
    let x1 := x (matchingTopLeft (h + 1))
    let x2 := x (matchingTopRight (h + 1))
    let y := matchingLeftAssign (h + 1) x
    let z := matchingRightAssign (h + 1) x
    !(x1 && x2) &&
    !(x1 && y (matchingTopLeft h)) && !(x1 && y (matchingTopRight h)) &&
    !(x2 && z (matchingTopLeft h)) && !(x2 && z (matchingTopRight h)) &&
    matchingTreeCNF (h + 1) y && matchingTreeCNF (h + 1) z

/-- `matchingPrimeFn (h + 1) x = (!x 0 && !x 1 && matchingFn (h + 1) x)`. -/
theorem matchingPrimeFn_eq_and_matchingFn (h : Nat) (x : Fin (matchingVars (h + 1)) -> Bool) :
    matchingPrimeFn (h + 1) x =
      (!x (matchingTopLeft h) && !x (matchingTopRight h) && matchingFn (h + 1) x) := by
  simp only [matchingPrimeFn, matchingFn]
  cases x (matchingTopLeft h) <;> cases x (matchingTopRight h) <;> simp

/-- Unfolding equation for `matchingFn (h + 1)`. -/
private theorem matchingFn_succ_eq (h : Nat) (x : Fin (matchingVars (h + 1)) -> Bool) :
    matchingFn (h + 1) x =
      (!(x (matchingTopLeft h) && x (matchingTopRight h)) &&
       (if x (matchingTopLeft h) then matchingPrimeFn h (fun i => x (matchingLeftEmb h i))
        else matchingFn h (fun i => x (matchingLeftEmb h i))) &&
       (if x (matchingTopRight h) then matchingPrimeFn h (fun i => x (matchingRightEmb h i))
        else matchingFn h (fun i => x (matchingRightEmb h i)))) := rfl

/-- Unfolding equation for `matchingPrimeFn (h + 1)`. -/
private theorem matchingPrimeFn_succ_eq (h : Nat) (x : Fin (matchingVars (h + 1)) -> Bool) :
    matchingPrimeFn (h + 1) x =
      (!x (matchingTopLeft h) && !x (matchingTopRight h) &&
       matchingFn h (fun i => x (matchingLeftEmb h i)) &&
       matchingFn h (fun i => x (matchingRightEmb h i))) := rfl

/-- Exact equivalence between `matchingFn j` and the explicit pairwise-conflict CNF `matchingTreeCNF j`. -/
theorem matchingTreeCNF_eq_matchingFn (j : Nat) (x : Fin (matchingVars j) -> Bool) :
    matchingTreeCNF j x = matchingFn j x := by
  induction j with
  | zero => rfl
  | succ h ih =>
    cases h with
    | zero => simp [matchingTreeCNF, matchingFn, matchingPrimeFn]
    | succ k =>
      have hL := ih (matchingLeftAssign (k + 1) x)
      have hR := ih (matchingRightAssign (k + 1) x)
      unfold matchingTreeCNF; dsimp only
      rw [hL, hR]
      rw [matchingFn_succ_eq (k + 1) x]
      change _ = (!(x (matchingTopLeft (k + 1)) && x (matchingTopRight (k + 1))) &&
        (if x (matchingTopLeft (k + 1)) then matchingPrimeFn (k + 1) (matchingLeftAssign (k + 1) x)
         else matchingFn (k + 1) (matchingLeftAssign (k + 1) x)) &&
        (if x (matchingTopRight (k + 1)) then matchingPrimeFn (k + 1) (matchingRightAssign (k + 1) x)
         else matchingFn (k + 1) (matchingRightAssign (k + 1) x)))
      rw [matchingPrimeFn_eq_and_matchingFn, matchingPrimeFn_eq_and_matchingFn]
      cases x (matchingTopLeft (k + 1)) <;> cases x (matchingTopRight (k + 1)) <;>
        cases matchingLeftAssign (k + 1) x (matchingTopLeft k) <;>
        cases matchingLeftAssign (k + 1) x (matchingTopRight k) <;>
        cases matchingRightAssign (k + 1) x (matchingTopLeft k) <;>
        cases matchingRightAssign (k + 1) x (matchingTopRight k) <;>
        cases matchingFn (k + 1) (matchingLeftAssign (k + 1) x) <;>
        cases matchingFn (k + 1) (matchingRightAssign (k + 1) x) <;> rfl

/-- Exact formula for `matchingFn 1`: `!(x 0 && x 1)`. -/
theorem matchingFn_one (x : Fin (matchingVars 1) -> Bool) :
    matchingFn 1 x = !(x (matchingTopLeft 0) && x (matchingTopRight 0)) := by
  simp [matchingFn, matchingPrimeFn]

/-- Exact formula for `matchingPrimeFn 1`: `!x 0 && !x 1`. -/
theorem matchingPrimeFn_one (x : Fin (matchingVars 1) -> Bool) :
    matchingPrimeFn 1 x = (!x (matchingTopLeft 0) && !x (matchingTopRight 0)) := by
  simp [matchingPrimeFn, matchingFn]

/-- Both `matchingFn j` and `matchingPrimeFn j` accept the all-false assignment (empty matching). -/
theorem matchingFn_all_false (j : Nat) :
    matchingFn j (fun _ => false) = true /\ matchingPrimeFn j (fun _ => false) = true := by
  induction j with
  | zero => exact And.intro rfl rfl
  | succ h ih =>
    have hL : matchingLeftAssign h (fun _ => false) = fun _ => false := rfl
    have hR : matchingRightAssign h (fun _ => false) = fun _ => false := rfl
    simp [matchingFn, matchingPrimeFn, hL, hR, ih.1]

/-- Selecting a single edge always forms a valid matching in `matchingFn j`. -/
theorem matchingFn_single_true (j : Nat) (var : Fin (matchingVars j)) :
    matchingFn j (Function.update (fun _ => false) var true) = true := by
  induction j with
  | zero => exact Fin.elim0 var
  | succ h ih =>
    simp only [matchingFn]
    by_cases h0 : var = matchingTopLeft h
    . subst h0
      have hne1 : Ne (matchingTopRight h) (matchingTopLeft h) := by
        intro heq; have hv := congrArg Fin.val heq; simp [matchingTopLeft, matchingTopRight] at hv
      have hL : matchingLeftAssign h (Function.update (fun _ => false) (matchingTopLeft h) true) =
          fun _ => false := by
        funext i; unfold matchingLeftAssign
        have hne : Ne (matchingLeftEmb h i) (matchingTopLeft h) := by
          intro heq; have hv := congrArg Fin.val heq; simp [matchingLeftEmb, matchingTopLeft] at hv
        simp [Function.update_of_ne hne]
      have hR : matchingRightAssign h (Function.update (fun _ => false) (matchingTopLeft h) true) =
          fun _ => false := by
        funext i; unfold matchingRightAssign
        have hne : Ne (matchingRightEmb h i) (matchingTopLeft h) := by
          intro heq; have hv := congrArg Fin.val heq; simp [matchingRightEmb, matchingTopLeft] at hv
        simp [Function.update_of_ne hne]
      simp [Function.update_of_ne hne1, hL, hR, (matchingFn_all_false h).1, (matchingFn_all_false h).2]
    . by_cases h1 : var = matchingTopRight h
      . subst h1
        have hne0 : Ne (matchingTopLeft h) (matchingTopRight h) := by
          intro heq; have hv := congrArg Fin.val heq; simp [matchingTopLeft, matchingTopRight] at hv
        have hL : matchingLeftAssign h (Function.update (fun _ => false) (matchingTopRight h) true) =
            fun _ => false := by
          funext i; unfold matchingLeftAssign
          have hne : Ne (matchingLeftEmb h i) (matchingTopRight h) := by
            intro heq; have hv := congrArg Fin.val heq; simp [matchingLeftEmb, matchingTopRight] at hv; omega
          simp [Function.update_of_ne hne]
        have hR : matchingRightAssign h (Function.update (fun _ => false) (matchingTopRight h) true) =
            fun _ => false := by
          funext i; unfold matchingRightAssign
          have hne : Ne (matchingRightEmb h i) (matchingTopRight h) := by
            intro heq; have hv := congrArg Fin.val heq; simp [matchingRightEmb, matchingTopRight] at hv; omega
          simp [Function.update_of_ne hne]
        simp [Function.update_of_ne hne0, hL, hR, (matchingFn_all_false h).1, (matchingFn_all_false h).2]
      . have hv0 : Ne var.val 0 := fun hv => h0 (Fin.ext hv)
        have hv1 : Ne var.val 1 := fun hv => h1 (Fin.ext hv)
        have hne0 : Ne (matchingTopLeft h) var := fun heq => h0 heq.symm
        have hne1 : Ne (matchingTopRight h) var := fun heq => h1 heq.symm
        simp only [Function.update_of_ne hne0, Function.update_of_ne hne1, Bool.and_self, Bool.not_false,
          Bool.false_eq_true, ite_false, Bool.true_and]
        by_cases hlt : var.val < 2 + matchingVars h
        . let k : Fin (matchingVars h) := Fin.mk (var.val - 2) (by omega)
          have hvarEq : var = matchingLeftEmb h k := Fin.ext (by simp [matchingLeftEmb, k]; omega)
          have hL : matchingLeftAssign h (Function.update (fun _ => false) var true) =
              Function.update (fun _ => false) k true := by
            funext i; unfold matchingLeftAssign; rw [hvarEq]
            by_cases hik : i = k
            . subst hik; simp
            . have hne : Ne (matchingLeftEmb h i) (matchingLeftEmb h k) :=
                fun heq => hik (matchingLeftEmb_injective h heq)
              simp [Function.update_of_ne hne, Function.update_of_ne hik]
          have hR : matchingRightAssign h (Function.update (fun _ => false) var true) = fun _ => false := by
            funext i; unfold matchingRightAssign
            have hne : Ne (matchingRightEmb h i) var := by
              intro heq; have hv := congrArg Fin.val heq; simp [matchingRightEmb] at hv; omega
            simp [Function.update_of_ne hne]
          rw [hL, hR, ih k, (matchingFn_all_false h).1]; rfl
        . have hms := matchingVars_succ h
          have hvLt := var.isLt
          let k : Fin (matchingVars h) := Fin.mk (var.val - (2 + matchingVars h)) (by omega)
          have hvarEq : var = matchingRightEmb h k := Fin.ext (by simp [matchingRightEmb, k]; omega)
          have hL : matchingLeftAssign h (Function.update (fun _ => false) var true) = fun _ => false := by
            funext i; unfold matchingLeftAssign
            have hne : Ne (matchingLeftEmb h i) var := by
              intro heq; have hv := congrArg Fin.val heq; simp [matchingLeftEmb] at hv; omega
            simp [Function.update_of_ne hne]
          have hR : matchingRightAssign h (Function.update (fun _ => false) var true) =
              Function.update (fun _ => false) k true := by
            funext i; unfold matchingRightAssign; rw [hvarEq]
            by_cases hik : i = k
            . subst hik; simp
            . have hne : Ne (matchingRightEmb h i) (matchingRightEmb h k) :=
                fun heq => hik (matchingRightEmb_injective h heq)
              simp [Function.update_of_ne hne, Function.update_of_ne hik]
          rw [hL, hR, (matchingFn_all_false h).1, ih k]; rfl

/-- Helper: embedding a left-subtree assignment `y` with `X_1 = X_2 = false` and `Z = false`. -/
private def embedLeftAssign (h : Nat) (y : Fin (matchingVars h) -> Bool) :
    Fin (matchingVars (h + 1)) -> Bool := fun i =>
  if _h1 : 2 <= i.val then
    if _h2 : i.val < 2 + matchingVars h then y (Fin.mk (i.val - 2) (by omega))
    else false
  else false

/-- Helper: embedding a right-subtree assignment `z` with `X_1 = X_2 = false` and `Y = false`. -/
private def embedRightAssign (h : Nat) (z : Fin (matchingVars h) -> Bool) :
    Fin (matchingVars (h + 1)) -> Bool := fun i =>
  if _h1 : 2 + matchingVars h <= i.val then
    z (Fin.mk (i.val - (2 + matchingVars h)) (by have hms := matchingVars_succ h; have := i.isLt; omega))
  else false

/-- Every variable `var : Fin (matchingVars j)` is semantically essential in `matchingFn j`. -/
theorem matchingFn_isEssential (j : Nat) (var : Fin (matchingVars j)) :
    IsEssential (matchingFn j) var := by
  induction j with
  | zero => exact Fin.elim0 var
  | succ h ih =>
    by_cases h0 : var = matchingTopLeft h
    . subst h0
      refine Exists.intro (Function.update (fun _ => false) (matchingTopRight h) true) ?_
      have hne : Ne (matchingTopLeft h) (matchingTopRight h) := by
        intro heq; have hv := congrArg Fin.val heq; simp [matchingTopLeft, matchingTopRight] at hv
      have hF : Function.update (Function.update (fun _ => false) (matchingTopRight h) true)
          (matchingTopLeft h) false = Function.update (fun _ => false) (matchingTopRight h) true := by
        funext i
        by_cases hi : i = matchingTopLeft h
        . subst hi; simp [Function.update_of_ne hne]
        . simp [Function.update_of_ne hi]
      have hT : matchingFn (h + 1)
          (Function.update (Function.update (fun _ => false) (matchingTopRight h) true)
            (matchingTopLeft h) true) = false := by
        simp [matchingFn, Function.update_of_ne (Ne.symm hne)]
      rw [hF, matchingFn_single_true (h + 1) (matchingTopRight h), hT]; decide
    . by_cases h1 : var = matchingTopRight h
      . subst h1
        refine Exists.intro (Function.update (fun _ => false) (matchingTopLeft h) true) ?_
        have hne : Ne (matchingTopRight h) (matchingTopLeft h) := by
          intro heq; have hv := congrArg Fin.val heq; simp [matchingTopLeft, matchingTopRight] at hv
        have hF : Function.update (Function.update (fun _ => false) (matchingTopLeft h) true)
            (matchingTopRight h) false = Function.update (fun _ => false) (matchingTopLeft h) true := by
          funext i
          by_cases hi : i = matchingTopRight h
          . subst hi; simp [Function.update_of_ne hne]
          . simp [Function.update_of_ne hi]
        have hT : matchingFn (h + 1)
            (Function.update (Function.update (fun _ => false) (matchingTopLeft h) true)
              (matchingTopRight h) true) = false := by
          simp [matchingFn, Function.update_of_ne (Ne.symm hne)]
        rw [hF, matchingFn_single_true (h + 1) (matchingTopLeft h), hT]; decide
      . have hv0 : Ne var.val 0 := fun hv => h0 (Fin.ext hv)
        have hv1 : Ne var.val 1 := fun hv => h1 (Fin.ext hv)
        have hne0 : Ne (matchingTopLeft h) var := fun heq => h0 heq.symm
        have hne1 : Ne (matchingTopRight h) var := fun heq => h1 heq.symm
        by_cases hlt : var.val < 2 + matchingVars h
        . let k : Fin (matchingVars h) := Fin.mk (var.val - 2) (by omega)
          have hvarEq : var = matchingLeftEmb h k := Fin.ext (by simp [matchingLeftEmb, k]; omega)
          cases ih k with | intro y hy =>
          refine Exists.intro (embedLeftAssign h y) ?_
          have hevalEmb : forall b : Bool,
              matchingFn (h + 1) (Function.update (embedLeftAssign h y) var b) =
                matchingFn h (Function.update y k b) := fun b => by
            have h0v : embedLeftAssign h y (matchingTopLeft h) = false := by
              simp [embedLeftAssign, matchingTopLeft]
            have h1v : embedLeftAssign h y (matchingTopRight h) = false := by
              simp [embedLeftAssign, matchingTopRight]
            have hL : matchingLeftAssign h (Function.update (embedLeftAssign h y) var b) =
                Function.update y k b := by
              funext i; unfold matchingLeftAssign; rw [hvarEq]
              by_cases hik : i = k
              . subst hik; simp
              . have hne : Ne (matchingLeftEmb h i) (matchingLeftEmb h k) :=
                  fun heq => hik (matchingLeftEmb_injective h heq)
                rw [Function.update_of_ne hne, Function.update_of_ne hik]
                have hiLt : i.val < matchingVars h := i.isLt
                simp [embedLeftAssign, matchingLeftEmb, hiLt]
            have hR : matchingRightAssign h (Function.update (embedLeftAssign h y) var b) =
                fun _ => false := by
              funext i; unfold matchingRightAssign
              have hne : Ne (matchingRightEmb h i) var := by
                intro heq; have hv := congrArg Fin.val heq; simp [matchingRightEmb] at hv; omega
              rw [Function.update_of_ne hne]
              have hnotLt : Not (2 + matchingVars h + i.val < 2 + matchingVars h) := by omega
              simp [embedLeftAssign, matchingRightEmb, hnotLt]
            simp [matchingFn, Function.update_of_ne hne0, Function.update_of_ne hne1,
              h0v, h1v, hL, hR, (matchingFn_all_false h).1]
          rw [hevalEmb false, hevalEmb true]; exact hy
        . have hms := matchingVars_succ h
          have hvLt := var.isLt
          let k : Fin (matchingVars h) := Fin.mk (var.val - (2 + matchingVars h)) (by omega)
          have hvarEq : var = matchingRightEmb h k := Fin.ext (by simp [matchingRightEmb, k]; omega)
          cases ih k with | intro z hz =>
          refine Exists.intro (embedRightAssign h z) ?_
          have hevalEmb : forall b : Bool,
              matchingFn (h + 1) (Function.update (embedRightAssign h z) var b) =
                matchingFn h (Function.update z k b) := fun b => by
            have h0v : embedRightAssign h z (matchingTopLeft h) = false := by
              simp [embedRightAssign, matchingTopLeft]
            have h1v : embedRightAssign h z (matchingTopRight h) = false := by
              have hnotGe : Not (2 + matchingVars h <= 1) := by omega
              simp [embedRightAssign, matchingTopRight, hnotGe]
            have hL : matchingLeftAssign h (Function.update (embedRightAssign h z) var b) =
                fun _ => false := by
              funext i; unfold matchingLeftAssign
              have hne : Ne (matchingLeftEmb h i) var := by
                intro heq; have hv := congrArg Fin.val heq; simp [matchingLeftEmb] at hv; omega
              rw [Function.update_of_ne hne]
              have hiLt : i.val < matchingVars h := i.isLt
              have hnotGe : Not (2 + matchingVars h <= 2 + i.val) := by omega
              simp [embedRightAssign, matchingLeftEmb, hnotGe]
            have hR : matchingRightAssign h (Function.update (embedRightAssign h z) var b) =
                Function.update z k b := by
              funext i; unfold matchingRightAssign; rw [hvarEq]
              by_cases hik : i = k
              . subst hik; simp
              . have hne : Ne (matchingRightEmb h i) (matchingRightEmb h k) :=
                  fun heq => hik (matchingRightEmb_injective h heq)
                rw [Function.update_of_ne hne, Function.update_of_ne hik]
                simp [embedRightAssign, matchingRightEmb]
            simp [matchingFn, Function.update_of_ne hne0, Function.update_of_ne hne1,
              h0v, h1v, hL, hR, (matchingFn_all_false h).1]
          rw [hevalEmb false, hevalEmb true]; exact hz

/-- All `2 ^ (j + 1) - 2` variables are essential in `matchingFn j`. -/
theorem matchingFn_essVars_eq_univ (j : Nat) : essVars (matchingFn j) = Finset.univ := by
  ext var; simp [mem_essVars, matchingFn_isEssential j var]

/-- Exact essential-variable count of `matchingFn j`: `2 ^ (j + 1) - 2`. -/
theorem matchingFn_essVars_card (j : Nat) : (essVars (matchingFn j)).card = 2 ^ (j + 1) - 2 := by
  rw [matchingFn_essVars_eq_univ, Finset.card_univ, Fintype.card_fin]; rfl

/-- Universal-vtree `XCD12.SDD` exponential lower bound for `matchingFn j` (`1 <= j`): every
`XCD12.SDD` respecting *any* valid `XCD12.Vtree` and computing `matchingFn j` satisfies
`2 ^ j - 1 <= G.decompSize` and `2 ^ j - 1 <= G.size`. -/
theorem matchingFn_sdd_universal_vtree_lb {j : Nat} (hj : 1 <= j)
    (v : Vtree (matchingVars j)) (G : SDD (matchingVars j))
    (hresp : IsSDDRespecting v G)
    (heval : forall x : Fin (matchingVars j) -> Bool, evalSDD G x = matchingFn j x) :
    2 ^ j - 1 <= G.decompSize /\ 2 ^ j - 1 <= G.size := by
  have hcard := matchingFn_essVars_card j
  have h2 := two_le_matchingVars hj
  have h2c : 2 <= (essVars (matchingFn j)).card := by rw [hcard]; exact h2
  have hlb := claim16_sdd_universal_vtree_lb hresp heval h2c
  rw [hcard] at hlb
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
  have hpos : 1 <= 2 ^ j := Nat.one_le_two_pow
  have hhalf : (2 ^ (j + 1) - 2 + 1) / 2 = 2 ^ j - 1 := by omega
  rw [hhalf] at hlb
  exact And.intro hlb.2.1 hlb.2.2

end MatchingFamily

/-! ## Section 3: Recursive Vtree `matchingVtree` & Exact-Size VS-SDD `matchingVSSDD` (`[NDN20-E6]`) -/

section MatchingVSSDD

/-- Maps leaf variables of a `Vtree m` into `Vtree n` via `f : Fin m -> Fin n`. -/
def vtreeMap {m n : Nat} (f : Fin m -> Fin n) : Vtree m -> Vtree n
  | .leaf x => .leaf (f x)
  | .node l r => .node (vtreeMap f l) (vtreeMap f r)

/-- `vtreeMap` preserves `vtreeNodeCount`. -/
theorem vtreeNodeCount_vtreeMap {m n : Nat} (f : Fin m -> Fin n) (v : Vtree m) :
    vtreeNodeCount (vtreeMap f v) = vtreeNodeCount v := by
  induction v with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [vtreeMap, vtreeNodeCount, ihl, ihr]

/-- `vtreeMap` preserves `vtreeLeafCount`. -/
theorem vtreeLeafCount_vtreeMap {m n : Nat} (f : Fin m -> Fin n) (v : Vtree m) :
    vtreeLeafCount (vtreeMap f v) = vtreeLeafCount v := by
  induction v with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [vtreeMap, vtreeLeafCount, ihl, ihr]

/-- Two `vtreeMap` images of the same `Vtree` are structurally isomorphic. -/
theorem vtreeIsIso_vtreeMap {m n : Nat} (f g : Fin m -> Fin n) (v : Vtree m) :
    vtreeIsIso (vtreeMap f v) (vtreeMap g v) = true := by
  induction v with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [vtreeMap, vtreeIsIso, ihl, ihr]

/-- `vtreeMap` maps `vars` via `Finset.image`. -/
theorem vars_vtreeMap {m n : Nat} (f : Fin m -> Fin n) (v : Vtree m) :
    (vtreeMap f v).vars = v.vars.image f := by
  induction v with
  | leaf _ => simp [vtreeMap, Vtree.vars]
  | node _ _ ihl ihr => simp [vtreeMap, Vtree.vars, ihl, ihr, Finset.image_union]

/-- An injective `vtreeMap` preserves `Vtree.IsValid`. -/
theorem isValid_vtreeMap {m n : Nat} {f : Fin m -> Fin n} (hf : Function.Injective f)
    {v : Vtree m} (hv : v.IsValid) : (vtreeMap f v).IsValid := by
  induction v with
  | leaf _ => trivial
  | node l r ihl ihr =>
    refine And.intro (ihl hv.1) (And.intro (ihr hv.2.1) ?_)
    rw [vars_vtreeMap, vars_vtreeMap]
    exact Finset.disjoint_iff_ne.2 fun a ha b hb => by
      cases Finset.mem_image.1 ha with | intro a0 ha0 =>
      cases Finset.mem_image.1 hb with | intro b0 hb0 =>
      intro heq; rw [<- ha0.2, <- hb0.2] at heq
      have h0 := hf heq; subst h0
      exact Finset.disjoint_left.1 hv.2.2 ha0.1 hb0.1

/-- `vtreeSubtreeAtOffset` commutes with `vtreeMap`. -/
theorem vtreeSubtreeAtOffset_vtreeMap {m n : Nat} (f : Fin m -> Fin n) (v : Vtree m) (k : Nat) :
    vtreeSubtreeAtOffset (vtreeMap f v) k = (vtreeSubtreeAtOffset v k).map (vtreeMap f) := by
  induction v generalizing k with
  | leaf _ => cases k <;> rfl
  | node l r ihl ihr =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [vtreeMap, vtreeSubtreeAtOffset, vtreeNodeCount_vtreeMap]
      by_cases hlt : k' < vtreeNodeCount l
      . simp [hlt, ihl]
      . simp [hlt, ihr]

/-- `vtreeNodeAtId` commutes with `vtreeMap`. -/
theorem vtreeNodeAtId_vtreeMap {m n : Nat} (f : Fin m -> Fin n) (v : Vtree m) (k : Nat) :
    vtreeNodeAtId (vtreeMap f v) k = (vtreeNodeAtId v k).map (vtreeMap f) := by
  cases k with
  | zero => rfl
  | succ k' => exact vtreeSubtreeAtOffset_vtreeMap f v k'

/-- Helper: `vtreeMap f (vtreeMap g u) = vtreeMap (f o g) u`. -/
private theorem vtreeMap_comp {a b c : Nat} (f : Fin b -> Fin c) (g : Fin a -> Fin b) (u : Vtree a) :
    vtreeMap f (vtreeMap g u) = vtreeMap (fun i => f (g i)) u := by
  induction u with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [vtreeMap, ihl, ihr]

/-- Helper: `vtreeMap id u = u`. -/
private theorem vtreeMap_id {n : Nat} (u : Vtree n) : vtreeMap id u = u := by
  induction u with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [vtreeMap, ihl, ihr]

/-- Helper: left child lookup `ID^{-1}(off + 1) = some l` from `ID^{-1}(off) = some (.node l r)`. -/
private theorem vtreeNodeAtId_left_child {n : Nat} {v l r : Vtree n} {off : Nat}
    (h : vtreeNodeAtId v off = some (.node l r)) :
    vtreeNodeAtId v (off + 1) = some l := by
  have hld := vtreeNodeAtId_left_desc (d := 1) h (Nat.le_refl 1) (vtreeNodeCount_pos l)
  rw [vtreeNodeAtId_one] at hld; exact hld

/-- Helper: right child lookup `ID^{-1}(off + (1 + |l|)) = some r` from `ID^{-1}(off) = some (.node l r)`. -/
private theorem vtreeNodeAtId_right_child {n : Nat} {v l r : Vtree n} {off : Nat}
    (h : vtreeNodeAtId v off = some (.node l r)) :
    vtreeNodeAtId v (off + (1 + vtreeNodeCount l)) = some r := by
  have hposR := vtreeNodeCount_pos r
  have hrd := vtreeNodeAtId_right_desc (e := 1 + vtreeNodeCount l) h (by omega) (by omega)
  have hsub : 1 + vtreeNodeCount l - vtreeNodeCount l = 1 := by omega
  rw [hsub, vtreeNodeAtId_one] at hrd; exact hrd

/-- Helper: right child of a leaf-left node `ID^{-1}(off) = some (.node (.leaf v0) r)` sits at `off + 2`. -/
private theorem vtreeNodeAtId_right_of_leaf {n : Nat} {v r : Vtree n} {v0 : Fin n} {off : Nat}
    (h : vtreeNodeAtId v off = some (.node (.leaf v0) r)) :
    vtreeNodeAtId v (off + 2) = some r := by
  simpa [vtreeNodeCount] using vtreeNodeAtId_right_child h

/-- Recursive vtree `matchingVtree k` (`v_{k+1}`, Figure 2(b)). -/
def matchingVtree : (k : Nat) -> Vtree (matchingVars (k + 1))
  | 0 => .node (.leaf (matchingTopLeft 0)) (.leaf (matchingTopRight 0))
  | h + 1 =>
    .node
      (.node (.leaf (matchingTopLeft (h + 1))) (vtreeMap (matchingLeftEmb (h + 1)) (matchingVtree h)))
      (.node (.leaf (matchingTopRight (h + 1))) (vtreeMap (matchingRightEmb (h + 1)) (matchingVtree h)))

/-- Left half subtree `L_{h+2} = node (leaf 0) (v_{h+1}(Y))` of `matchingVtree (h + 1)`. -/
def matchingLeftHalf (h : Nat) : Vtree (matchingVars (h + 2)) :=
  .node (.leaf (matchingTopLeft (h + 1))) (vtreeMap (matchingLeftEmb (h + 1)) (matchingVtree h))

/-- Right half subtree `R_{h+2} = node (leaf 1) (v_{h+1}(Z))` of `matchingVtree (h + 1)`. -/
def matchingRightHalf (h : Nat) : Vtree (matchingVars (h + 2)) :=
  .node (.leaf (matchingTopRight (h + 1))) (vtreeMap (matchingRightEmb (h + 1)) (matchingVtree h))

/-- `matchingVtree k` covers all `matchingVars (k + 1)` variables and is valid (`Vtree.IsFull`). -/
theorem matchingVtree_isFull (k : Nat) : (matchingVtree k).IsFull := by
  induction k with
  | zero =>
    refine And.intro (And.intro trivial (And.intro trivial ?_)) ?_
    . simp [Vtree.vars, matchingTopLeft, matchingTopRight]
    . unfold Vtree.CoversAll; ext x; simp only [matchingVtree, Vtree.vars, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_univ, iff_true]
      have hx : x.val < 2 := x.isLt
      by_cases h0 : x.val = 0
      . exact Or.inl (Fin.ext (by simp [matchingTopLeft, h0]))
      . exact Or.inr (Fin.ext (by simp [matchingTopRight]; omega))
  | succ h ih =>
    have hLval := isValid_vtreeMap (matchingLeftEmb_injective (h + 1)) ih.1
    have hRval := isValid_vtreeMap (matchingRightEmb_injective (h + 1)) ih.1
    have hLvars : (vtreeMap (matchingLeftEmb (h + 1)) (matchingVtree h)).vars =
        Finset.univ.image (matchingLeftEmb (h + 1)) := by rw [vars_vtreeMap, ih.2]
    have hRvars : (vtreeMap (matchingRightEmb (h + 1)) (matchingVtree h)).vars =
        Finset.univ.image (matchingRightEmb (h + 1)) := by rw [vars_vtreeMap, ih.2]
    have hdisj0L : Disjoint ({matchingTopLeft (h + 1)} : Finset (Fin (matchingVars (h + 2))))
        (vtreeMap (matchingLeftEmb (h + 1)) (matchingVtree h)).vars := by
      rw [hLvars, Finset.disjoint_singleton_left]; intro hm
      cases Finset.mem_image.1 hm with | intro a ha =>
      have hv := congrArg Fin.val ha.2; simp [matchingLeftEmb, matchingTopLeft] at hv
    have hdisj1R : Disjoint ({matchingTopRight (h + 1)} : Finset (Fin (matchingVars (h + 2))))
        (vtreeMap (matchingRightEmb (h + 1)) (matchingVtree h)).vars := by
      rw [hRvars, Finset.disjoint_singleton_left]; intro hm
      cases Finset.mem_image.1 hm with | intro a ha =>
      have hv := congrArg Fin.val ha.2; simp [matchingRightEmb, matchingTopRight] at hv; omega
    have hdisjLR : Disjoint
        (Union.union ({matchingTopLeft (h + 1)} : Finset _)
          (vtreeMap (matchingLeftEmb (h + 1)) (matchingVtree h)).vars)
        (Union.union ({matchingTopRight (h + 1)} : Finset _)
          (vtreeMap (matchingRightEmb (h + 1)) (matchingVtree h)).vars) := by
      rw [hLvars, hRvars]
      refine Finset.disjoint_iff_ne.2 fun a ha b hb heq => ?_
      subst heq
      rcases Finset.mem_union.1 ha with ha0 | haL <;> rcases Finset.mem_union.1 hb with hb1 | hbR
      . rw [Finset.mem_singleton.1 ha0] at hb1; have hv := congrArg Fin.val (Finset.mem_singleton.1 hb1)
        simp [matchingTopLeft, matchingTopRight] at hv
      . rw [Finset.mem_singleton.1 ha0] at hbR
        cases Finset.mem_image.1 hbR with | intro x hx =>
        have hv := congrArg Fin.val hx.2; simp [matchingRightEmb, matchingTopLeft] at hv
      . rw [Finset.mem_singleton.1 hb1] at haL
        cases Finset.mem_image.1 haL with | intro x hx =>
        have hv := congrArg Fin.val hx.2; simp [matchingLeftEmb, matchingTopRight] at hv; omega
      . cases Finset.mem_image.1 haL with | intro x hx =>
        cases Finset.mem_image.1 hbR with | intro y hy =>
        have hv := congrArg Fin.val (hx.2.trans hy.2.symm)
        simp [matchingLeftEmb, matchingRightEmb] at hv; have := x.isLt; omega
    refine And.intro (And.intro (And.intro trivial (And.intro hLval hdisj0L))
      (And.intro (And.intro trivial (And.intro hRval hdisj1R)) hdisjLR)) ?_
    unfold Vtree.CoversAll; ext x
    simp only [matchingVtree, Vtree.vars, hLvars, hRvars, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases h0 : x.val = 0
    . exact Or.inl (Or.inl (Fin.ext h0))
    . by_cases h1 : x.val = 1
      . exact Or.inr (Or.inl (Fin.ext h1))
      . by_cases hlt : x.val < 2 + matchingVars (h + 1)
        . exact Or.inl (Or.inr (Exists.intro (Fin.mk (x.val - 2) (by omega))
            (Fin.ext (by simp [matchingLeftEmb]; omega))))
        . have hms := matchingVars_succ (h + 1); have hxLt := x.isLt
          exact Or.inr (Or.inr (Exists.intro (Fin.mk (x.val - (2 + matchingVars (h + 1))) (by omega))
            (Fin.ext (by simp [matchingRightEmb]; omega))))

/-- Exact node count of `matchingVtree k`: `2 * matchingVars (k + 1) - 1`. -/
theorem matchingVtree_nodeCount (k : Nat) :
    vtreeNodeCount (matchingVtree k) = 2 * matchingVars (k + 1) - 1 := by
  rw [vtreeNodeCount_eq_two_mul_leafCount_sub_one]
  have hf := matchingVtree_isFull k
  have hlc := vtree_card_vars_eq_leafCount hf.1
  rw [hf.2, Finset.card_univ, Fintype.card_fin] at hlc
  rw [<- hlc]

/-- Exact node count of `matchingLeftHalf h` and `matchingRightHalf h`: `matchingVars (h + 2) - 1`. -/
theorem matchingHalf_nodeCount (h : Nat) :
    vtreeNodeCount (matchingLeftHalf h) = matchingVars (h + 2) - 1 /\
    vtreeNodeCount (matchingRightHalf h) = matchingVars (h + 2) - 1 := by
  have hvc := matchingVtree_nodeCount h
  have h2 := two_le_matchingVars (j := h + 1) (by omega)
  have hms : matchingVars (h + 2) = 2 + matchingVars (h + 1) + matchingVars (h + 1) :=
    matchingVars_succ (h + 1)
  simp only [matchingLeftHalf, matchingRightHalf, vtreeNodeCount, vtreeNodeCount_vtreeMap, hvc]
  exact And.intro (by omega) (by omega)

/-- `matchingLeftHalf h` and `matchingRightHalf h` are structurally isomorphic. -/
theorem matchingHalf_isIso (h : Nat) :
    vtreeIsIso (matchingLeftHalf h) (matchingRightHalf h) = true := by
  simp [matchingLeftHalf, matchingRightHalf, vtreeIsIso, vtreeIsIso_vtreeMap]

/-- Shared base nodes `[const false, const true, lit true, lit false]` (indices `0, 1, 2, 3`). -/
def matchingBaseNodes : List VSSDDNode :=
  [.const false, .const true, .lit true, .lit false]

/-- Level-1 nodes `{f_1, not f_1, f'_1, not f'_1}` (4 nodes, 8 decomposition elements). -/
def matchingLevel1Nodes : List VSSDDNode :=
  [ .decomp [VSSDDElem.mk 2 1 3 2, VSSDDElem.mk 3 1 1 0],
    .decomp [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0],
    .decomp [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 3 2],
    .decomp [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 2 2] ]

/-- The 4 half-tree nodes `{A_m, B_m, C_m, D_m}` built from previous-level indices
`(fPrev, nfPrev, fpPrev, nfpPrev)` (4 nodes, 8 elements). -/
def matchingHalfNodes4 (fPrev nfPrev fpPrev nfpPrev : Nat) : List VSSDDNode :=
  [ .decomp [VSSDDElem.mk 2 1 fpPrev 2, VSSDDElem.mk 3 1 0 0],
    .decomp [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 fPrev 2],
    .decomp [VSSDDElem.mk 2 1 nfpPrev 2, VSSDDElem.mk 3 1 nfPrev 2],
    .decomp [VSSDDElem.mk 2 1 fpPrev 2, VSSDDElem.mk 3 1 fPrev 2] ]

/-- The 5th half-tree node `E_m = x \/ not f_{m-1}` (1 node, 2 elements). -/
def matchingHalfNodeE (nfPrev : Nat) : VSSDDNode :=
  .decomp [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 nfPrev 2]

/-- The 4 full-tree nodes `{f_m, not f_m, f'_m, not f'_m}` at level `m = h + 2` (right delta
`dR = matchingVars (h + 2)`) built from half-tree indices `(iA, iB, iC, iD, iE)` (4 nodes, 10 elements). -/
def matchingFullNodes4 (iA iB iC iD iE dR : Nat) : List VSSDDNode :=
  [ .decomp [VSSDDElem.mk iA 1 iB dR, VSSDDElem.mk iB 1 iD dR, VSSDDElem.mk iC 1 0 0],
    .decomp [VSSDDElem.mk iA 1 iE dR, VSSDDElem.mk iB 1 iC dR, VSSDDElem.mk iC 1 1 0],
    .decomp [VSSDDElem.mk iB 1 iB dR, VSSDDElem.mk iE 1 0 0],
    .decomp [VSSDDElem.mk iB 1 iE dR, VSSDDElem.mk iE 1 1 0] ]

/-- Builds the shared lower-level node table for levels `1 .. k + 1` (each level `>= 2` appends
9 nodes / 20 elements). -/
def matchingBuildLevels : Nat -> List VSSDDNode
  | 0 => matchingBaseNodes ++ matchingLevel1Nodes
  | h + 1 =>
    let prev := matchingBuildLevels h
    let base := prev.length
    let fPrev := base - 4
    let nfPrev := base - 3
    let fpPrev := base - 2
    let nfpPrev := base - 1
    let dR := matchingVars (h + 2)
    prev ++
      matchingHalfNodes4 fPrev nfPrev fpPrev nfpPrev ++
      [matchingHalfNodeE nfPrev] ++
      matchingFullNodes4 base (base + 1) (base + 2) (base + 3) (base + 4) dR

/-- Exact vertex count of `matchingBuildLevels k`: `9 * k + 8`. -/
theorem matchingBuildLevels_length (k : Nat) : (matchingBuildLevels k).length = 9 * k + 8 := by
  induction k with
  | zero => rfl
  | succ h ih =>
    simp only [matchingBuildLevels, List.length_append, matchingHalfNodes4, matchingFullNodes4,
      List.length_cons, List.length_nil, ih]; omega

/-- Exact decomposition element count of `matchingBuildLevels k`: `20 * k + 8`. -/
theorem matchingBuildLevels_decompSize (k : Nat) :
    ((matchingBuildLevels k).map VSSDDNode.decompSize).sum = 20 * k + 8 := by
  induction k with
  | zero => rfl
  | succ h ih =>
    simp only [matchingBuildLevels, List.map_append, List.sum_append, matchingHalfNodes4,
      matchingHalfNodeE, matchingFullNodes4, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, VSSDDNode.decompSize, List.length_cons, List.length_nil, ih]; omega

/-- **Explicit Linear-Size Compressed, Trimmed VS-SDD DAG for `f_j` (`j = k + 1`, `[NDN20-E6]`):**
at `k = 0` (`j = 1`) uses 1 decomposition node (`decompSize = 2`); at `k = h + 1` (`j >= 2`)
appends `{A_j, B_j, C_j, D_j}` and `f_j` atop `matchingBuildLevels h`, achieving exact
`decompSize = 20 * (k + 1) - 21`. -/
def matchingVSSDD : (k : Nat) -> VSSDD
  | 0 =>
    VSSDD.mk
      (matchingBaseNodes ++ [.decomp [VSSDDElem.mk 2 1 3 2, VSSDDElem.mk 3 1 1 0]])
      4 1
  | h + 1 =>
    let prev := matchingBuildLevels h
    let base := prev.length
    let fPrev := base - 4
    let nfPrev := base - 3
    let fpPrev := base - 2
    let nfpPrev := base - 1
    let dR := matchingVars (h + 2)
    let topNode := VSSDDNode.decomp
      [VSSDDElem.mk base 1 (base + 1) dR,
       VSSDDElem.mk (base + 1) 1 (base + 3) dR,
       VSSDDElem.mk (base + 2) 1 0 0]
    VSSDD.mk (prev ++ matchingHalfNodes4 fPrev nfPrev fpPrev nfpPrev ++ [topNode]) (base + 4) 1

/-- Exact decomposition size formula for `matchingVSSDD` (`[NDN20-E6]`):
`2` at `j = 1` (`k = 0`), and `20 * j - 21` for all `j >= 2` (`k = j - 1`). -/
theorem matchingVSSDD_decompSize :
    (matchingVSSDD 0).decompSize = 2 /\
    forall h : Nat, (matchingVSSDD (h + 1)).decompSize = 20 * (h + 2) - 21 := by
  refine And.intro rfl (fun h => ?_)
  unfold matchingVSSDD VSSDD.decompSize
  simp only [List.map_append, List.sum_append, matchingBuildLevels_decompSize,
    matchingHalfNodes4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    VSSDDNode.decompSize, List.length_cons, List.length_nil]
  omega

/-- Exact vertex count of `matchingVSSDD`: `5` at `k = 0` (`j = 1`), and `9 * k + 4` for `k >= 1`. -/
theorem matchingVSSDD_nodeCount :
    (matchingVSSDD 0).nodeCount = 5 /\
    forall h : Nat, (matchingVSSDD (h + 1)).nodeCount = 9 * (h + 1) + 4 := by
  refine And.intro rfl (fun h => ?_)
  unfold matchingVSSDD VSSDD.nodeCount
  simp only [List.length_append, matchingBuildLevels_length, matchingHalfNodes4,
    List.length_cons, List.length_nil]; omega

/-- Helper: rewriting `matchingBuildLevels (h + 1)` as a single `prev ++ suffix`. -/
private theorem matchingBuildLevels_succ_eq (h : Nat) :
    matchingBuildLevels (h + 1) = matchingBuildLevels h ++
      (matchingHalfNodes4 (9 * h + 4) (9 * h + 5) (9 * h + 6) (9 * h + 7) ++
        [matchingHalfNodeE (9 * h + 5)] ++
        matchingFullNodes4 (9 * h + 8) (9 * h + 9) (9 * h + 10) (9 * h + 11) (9 * h + 12)
          (matchingVars (h + 2))) := by
  have hlen := matchingBuildLevels_length h
  simp only [matchingBuildLevels, hlen, List.append_assoc]
  rfl

/-- Helper: exact node lookup at any `idx < 9 * k + 8` of `matchingBuildLevels k`. -/
private theorem matchingBuildLevels_getElem_decomp (k : Nat) :
    forall (idx : Nat) (elems : List VSSDDElem),
      (matchingBuildLevels k)[idx]? = some (.decomp elems) ->
      4 <= idx /\ idx < 9 * k + 8 /\
      let q := (idx - 4) / 9
      let rem := (idx - 4) % 9
      (q = 0 /\
        ((rem = 0 /\ elems = [VSSDDElem.mk 2 1 3 2, VSSDDElem.mk 3 1 1 0]) \/
         (rem = 1 /\ elems = [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0]) \/
         (rem = 2 /\ elems = [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 3 2]) \/
         (rem = 3 /\ elems = [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 2 2]))) \/
      (1 <= q /\ q <= k /\
        let b := 9 * (q - 1) + 8
        let dR := matchingVars (q + 1)
        (rem = 0 /\ elems = [VSSDDElem.mk b 1 (b + 1) dR,
          VSSDDElem.mk (b + 1) 1 (b + 3) dR, VSSDDElem.mk (b + 2) 1 0 0]) \/
        (rem = 1 /\ elems = [VSSDDElem.mk b 1 (b + 4) dR,
          VSSDDElem.mk (b + 1) 1 (b + 2) dR, VSSDDElem.mk (b + 2) 1 1 0]) \/
        (rem = 2 /\ elems = [VSSDDElem.mk (b + 1) 1 (b + 1) dR, VSSDDElem.mk (b + 4) 1 0 0]) \/
        (rem = 3 /\ elems = [VSSDDElem.mk (b + 1) 1 (b + 4) dR, VSSDDElem.mk (b + 4) 1 1 0])) \/
      (q < k /\
        let p := 9 * q + 4
        (rem = 4 /\ elems = [VSSDDElem.mk 2 1 (p + 2) 2, VSSDDElem.mk 3 1 0 0]) \/
        (rem = 5 /\ elems = [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 p 2]) \/
        (rem = 6 /\ elems = [VSSDDElem.mk 2 1 (p + 3) 2, VSSDDElem.mk 3 1 (p + 1) 2]) \/
        (rem = 7 /\ elems = [VSSDDElem.mk 2 1 (p + 2) 2, VSSDDElem.mk 3 1 p 2]) \/
        (rem = 8 /\ elems = [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 (p + 1) 2])) := by
  induction k with
  | zero =>
    intro idx elems hnd
    have hlt : idx < 8 := by
      by_contra hge; have hl : (matchingBuildLevels 0).length = 8 := rfl
      rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
    match idx with
    | 0 | 1 | 2 | 3 => simp [matchingBuildLevels, matchingBaseNodes] at hnd
    | 4 =>
      simp [matchingBuildLevels, matchingBaseNodes, matchingLevel1Nodes] at hnd; subst hnd
      exact And.intro (by decide) (And.intro (by decide) (Or.inl (And.intro rfl (Or.inl (And.intro rfl rfl)))))
    | 5 =>
      simp [matchingBuildLevels, matchingBaseNodes, matchingLevel1Nodes] at hnd; subst hnd
      exact And.intro (by decide) (And.intro (by decide) (Or.inl (And.intro rfl (Or.inr (Or.inl (And.intro rfl rfl))))))
    | 6 =>
      simp [matchingBuildLevels, matchingBaseNodes, matchingLevel1Nodes] at hnd; subst hnd
      exact And.intro (by decide) (And.intro (by decide)
        (Or.inl (And.intro rfl (Or.inr (Or.inr (Or.inl (And.intro rfl rfl)))))))
    | 7 =>
      simp [matchingBuildLevels, matchingBaseNodes, matchingLevel1Nodes] at hnd; subst hnd
      exact And.intro (by decide) (And.intro (by decide)
        (Or.inl (And.intro rfl (Or.inr (Or.inr (Or.inr (And.intro rfl rfl)))))))
    | _ + 8 => omega
  | succ h ih =>
    intro idx elems hnd
    have hb : (matchingBuildLevels h).length = 9 * h + 8 := matchingBuildLevels_length h
    by_cases hlt : idx < 9 * h + 8
    . rw [matchingBuildLevels_succ_eq h, List.getElem?_append_left (by omega)] at hnd
      have hrec := ih idx elems hnd
      refine And.intro hrec.1 (And.intro (by omega) ?_)
      rcases hrec.2.2 with h0 | h1 | h2
      . exact Or.inl h0
      . exact Or.inr (Or.inl (And.intro h1.1 (And.intro (by omega) h1.2.2)))
      . exact Or.inr (Or.inr (And.intro (by omega) h2.2))
    . have hidxLt : idx < 9 * h + 17 := by
        by_contra hge; have hl := matchingBuildLevels_length (h + 1)
        rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
      rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)] at hnd
      let off := idx - (9 * h + 8)
      have hoff : off < 9 := by omega
      have hsub : idx - (matchingBuildLevels h).length = off := by omega
      rw [hsub] at hnd
      refine And.intro (by omega) (And.intro (by omega) ?_)
      match off with
      | 0 =>
        simp [matchingHalfNodes4] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h := by omega
        have hr : (idx - 4) % 9 = 4 := by omega
        exact Or.inr (Or.inr (And.intro (by omega) (Or.inl (And.intro hr (by rw [hq])))))
      | 1 =>
        simp [matchingHalfNodes4] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h := by omega
        have hr : (idx - 4) % 9 = 5 := by omega
        exact Or.inr (Or.inr (And.intro (by omega) (Or.inr (Or.inl (And.intro hr (by rw [hq]))))))
      | 2 =>
        simp [matchingHalfNodes4] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h := by omega
        have hr : (idx - 4) % 9 = 6 := by omega
        exact Or.inr (Or.inr (And.intro (by omega) (Or.inr (Or.inr (Or.inl (And.intro hr (by rw [hq])))))))
      | 3 =>
        simp [matchingHalfNodes4] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h := by omega
        have hr : (idx - 4) % 9 = 7 := by omega
        exact Or.inr (Or.inr (And.intro (by omega) (Or.inr (Or.inr (Or.inr (Or.inl (And.intro hr (by rw [hq]))))))))
      | 4 =>
        simp [matchingHalfNodes4, matchingHalfNodeE] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h := by omega
        have hr : (idx - 4) % 9 = 8 := by omega
        exact Or.inr (Or.inr (And.intro (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hr (by rw [hq]))))))))
      | 5 =>
        simp [matchingHalfNodes4, matchingHalfNodeE, matchingFullNodes4] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h + 1 := by omega
        have hr : (idx - 4) % 9 = 0 := by omega
        exact Or.inr (Or.inl (And.intro (by omega) (And.intro (by omega) (Or.inl (And.intro hr (by rw [hq]; rfl))))))
      | 6 =>
        simp [matchingHalfNodes4, matchingHalfNodeE, matchingFullNodes4] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h + 1 := by omega
        have hr : (idx - 4) % 9 = 1 := by omega
        exact Or.inr (Or.inl (And.intro (by omega) (And.intro (by omega)
          (Or.inr (Or.inl (And.intro hr (by rw [hq]; rfl)))))))
      | 7 =>
        simp [matchingHalfNodes4, matchingHalfNodeE, matchingFullNodes4] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h + 1 := by omega
        have hr : (idx - 4) % 9 = 2 := by omega
        exact Or.inr (Or.inl (And.intro (by omega) (And.intro (by omega)
          (Or.inr (Or.inr (Or.inl (And.intro hr (by rw [hq]; rfl))))))))
      | 8 =>
        simp [matchingHalfNodes4, matchingHalfNodeE, matchingFullNodes4] at hnd; subst hnd
        have hq : (idx - 4) / 9 = h + 1 := by omega
        have hr : (idx - 4) % 9 = 3 := by omega
        exact Or.inr (Or.inl (And.intro (by omega) (And.intro (by omega)
          (Or.inr (Or.inr (Or.inr (And.intro hr (by rw [hq]; rfl))))))))
      | _ + 9 => omega

/-- Helper: `matchingBuildLevels k` is topologically well-formed at every index. -/
private theorem matchingBuildLevels_wf (k : Nat) :
    forall (idx : Nat) (elems : List VSSDDElem),
      (matchingBuildLevels k)[idx]? = some (.decomp elems) ->
      forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx := by
  intro idx elems hnd e he
  have hd := matchingBuildLevels_getElem_decomp k idx elems hnd
  rcases hd.2.2 with h0 | h1 | h2
  . rcases h0.2 with h' | h' | h' | h' <;>
      (rw [h'.2] at he; simp at he
       rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega))
  . have hq1 := h1.1
    have hrem : (idx - 4) % 9 < 4 := by rcases h1.2.2 with h' | h' | h' | h' <;> omega
    have hidxGe : 9 * ((idx - 4) / 9 - 1) + 13 <= idx := by omega
    rcases h1.2.2 with h' | h' | h' | h'
    . rw [h'.2] at he; simp at he
      rcases he with rfl | rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
    . rw [h'.2] at he; simp at he
      rcases he with rfl | rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
    . rw [h'.2] at he; simp at he
      rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
    . rw [h'.2] at he; simp at he
      rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
  . have hrem : 4 <= (idx - 4) % 9 := by rcases h2.2 with h' | h' | h' | h' | h' <;> omega
    have hidxGe : 9 * ((idx - 4) / 9) + 8 <= idx := by omega
    rcases h2.2 with h' | h' | h' | h' | h' <;>
      (rw [h'.2] at he; simp at he
       rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega))

/-- Helper: base nodes `[const false, const true, lit true, lit false]` sit at indices `0..3` of
every `matchingBuildLevels k`. -/
private theorem matchingBuildLevels_base (k : Nat) :
    (matchingBuildLevels k)[0]? = some (.const false) /\
    (matchingBuildLevels k)[1]? = some (.const true) /\
    (matchingBuildLevels k)[2]? = some (.lit true) /\
    (matchingBuildLevels k)[3]? = some (.lit false) := by
  induction k with
  | zero => exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  | succ h ih =>
    have hlen : 4 <= (matchingBuildLevels h).length := by rw [matchingBuildLevels_length]; omega
    rw [matchingBuildLevels_succ_eq h]
    exact And.intro (by rw [List.getElem?_append_left (by omega)]; exact ih.1)
      (And.intro (by rw [List.getElem?_append_left (by omega)]; exact ih.2.1)
        (And.intro (by rw [List.getElem?_append_left (by omega)]; exact ih.2.2.1)
          (by rw [List.getElem?_append_left (by omega)]; exact ih.2.2.2)))

/-- Helper: exact node lookup for `matchingVSSDD (h + 1)`. -/
private theorem matchingVSSDD_succ_nodes_spec (h : Nat) :
    let G := matchingVSSDD (h + 1)
    let b := 9 * h + 8
    let dR := matchingVars (h + 2)
    (G.nodes[0]? = some (.const false) /\ G.nodes[1]? = some (.const true) /\
     G.nodes[2]? = some (.lit true) /\ G.nodes[3]? = some (.lit false)) /\
    G.root = b + 4 /\
    G.nodes[b]? = some (.decomp [VSSDDElem.mk 2 1 (b - 2) 2, VSSDDElem.mk 3 1 0 0]) /\
    G.nodes[b + 1]? = some (.decomp [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 (b - 4) 2]) /\
    G.nodes[b + 2]? = some (.decomp [VSSDDElem.mk 2 1 (b - 1) 2, VSSDDElem.mk 3 1 (b - 3) 2]) /\
    G.nodes[b + 3]? = some (.decomp [VSSDDElem.mk 2 1 (b - 2) 2, VSSDDElem.mk 3 1 (b - 4) 2]) /\
    G.nodes[b + 4]? = some (.decomp
      [VSSDDElem.mk b 1 (b + 1) dR, VSSDDElem.mk (b + 1) 1 (b + 3) dR, VSSDDElem.mk (b + 2) 1 0 0]) /\
    (forall idx, idx < b -> G.nodes[idx]? = (matchingBuildLevels h)[idx]?) := by
  have hlen : (matchingBuildLevels h).length = 9 * h + 8 := matchingBuildLevels_length h
  have hnodes : (matchingVSSDD (h + 1)).nodes =
      matchingBuildLevels h ++ (matchingHalfNodes4 (9 * h + 4) (9 * h + 5) (9 * h + 6) (9 * h + 7) ++
        [.decomp [VSSDDElem.mk (9 * h + 8) 1 (9 * h + 9) (matchingVars (h + 2)),
          VSSDDElem.mk (9 * h + 9) 1 (9 * h + 11) (matchingVars (h + 2)),
          VSSDDElem.mk (9 * h + 10) 1 0 0]]) := by
    simp only [matchingVSSDD, hlen, List.append_assoc]; rfl
  have hbase := matchingBuildLevels_base h
  have hpref : forall idx, idx < 9 * h + 8 ->
      (matchingVSSDD (h + 1)).nodes[idx]? = (matchingBuildLevels h)[idx]? := fun idx hlt => by
    rw [hnodes, List.getElem?_append_left (by omega)]
  refine And.intro
    (And.intro (by rw [hpref 0 (by omega)]; exact hbase.1)
      (And.intro (by rw [hpref 1 (by omega)]; exact hbase.2.1)
        (And.intro (by rw [hpref 2 (by omega)]; exact hbase.2.2.1)
          (by rw [hpref 3 (by omega)]; exact hbase.2.2.2))))
    (And.intro (by simp [matchingVSSDD, hlen])
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ hpref))))))
  . rw [hnodes, List.getElem?_append_right (by omega)]; simp [hlen, matchingHalfNodes4]
  . rw [hnodes, List.getElem?_append_right (by omega)]
    have h1 : 9 * h + 8 + 1 - (matchingBuildLevels h).length = 1 := by omega
    rw [h1]; simp [matchingHalfNodes4]
  . rw [hnodes, List.getElem?_append_right (by omega)]
    have h2 : 9 * h + 8 + 2 - (matchingBuildLevels h).length = 2 := by omega
    rw [h2]; simp [matchingHalfNodes4]
  . rw [hnodes, List.getElem?_append_right (by omega)]
    have h3 : 9 * h + 8 + 3 - (matchingBuildLevels h).length = 3 := by omega
    rw [h3]; simp [matchingHalfNodes4]
  . rw [hnodes, List.getElem?_append_right (by omega)]
    have h4 : 9 * h + 8 + 4 - (matchingBuildLevels h).length = 4 := by omega
    rw [h4]; simp [matchingHalfNodes4]

/-- `matchingVSSDD k` is topologically well-formed (`VSSDD.WellFormed`). -/
theorem matchingVSSDD_wellFormed (k : Nat) : (matchingVSSDD k).WellFormed := by
  cases k with
  | zero =>
    refine And.intro (by decide) (fun idx elems hnd e he => ?_)
    have hlt : idx < 5 := by
      by_contra hge; have hlen : (matchingVSSDD 0).nodes.length = 5 := rfl
      rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
    match idx with
    | 0 | 1 | 2 | 3 => simp [matchingVSSDD, matchingBaseNodes] at hnd
    | 4 =>
      simp [matchingVSSDD, matchingBaseNodes] at hnd; subst hnd; simp at he
      rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
    | _ + 5 => omega
  | succ h =>
    have hsp := matchingVSSDD_succ_nodes_spec h
    let b := 9 * h + 8
    have hlen : (matchingVSSDD (h + 1)).nodes.length = b + 5 := by
      have := matchingVSSDD_nodeCount.2 h; unfold VSSDD.nodeCount at this; omega
    refine And.intro (by rw [hlen, hsp.2.1]; omega) (fun idx elems hnd e he => ?_)
    have hlt5 : idx < b + 5 := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
    by_cases hlt : idx < b
    . rw [hsp.2.2.2.2.2.2.2 idx hlt] at hnd; exact matchingBuildLevels_wf h idx elems hnd e he
    . rcases (by omega : idx = b \/ idx = b + 1 \/ idx = b + 2 \/ idx = b + 3 \/ idx = b + 4) with
        rfl | rfl | rfl | rfl | rfl
      . rw [hsp.2.2.1] at hnd; simp at hnd; subst hnd; simp at he
        rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
      . rw [hsp.2.2.2.1] at hnd; simp at hnd; subst hnd; simp at he
        rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
      . rw [hsp.2.2.2.2.1] at hnd; simp at hnd; subst hnd; simp at he
        rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
      . rw [hsp.2.2.2.2.2.1] at hnd; simp at hnd; subst hnd; simp at he
        rcases he with rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)
      . rw [hsp.2.2.2.2.2.2.1] at hnd; simp at hnd; subst hnd; simp at he
        rcases he with rfl | rfl | rfl <;> exact And.intro (by dsimp only; omega) (by dsimp only; omega)

/-- Helper: extending any assignment `y : Fin m -> Bool` along an injective map `f : Fin m -> Fin n`. -/
private theorem exists_extend_assign {m n : Nat} {f : Fin m -> Fin n} (hf : Function.Injective f)
    (y : Fin m -> Bool) : exists x : Fin n -> Bool, forall i : Fin m, x (f i) = y i := by
  refine Exists.intro (fun b =>
    match (List.finRange m).find? (fun i => decide (f i = b)) with
    | some i => y i
    | none => false) (fun i => ?_)
  cases hfind : (List.finRange m).find? (fun a => decide (f a = f i)) with
  | none =>
    have hnot := List.find?_eq_none.1 hfind i (List.mem_finRange i)
    simp at hnot
  | some a =>
    have ha := List.find?_some hfind
    simp only [decide_eq_true_eq] at ha
    have hai := hf ha
    dsimp only; rw [hfind]; subst hai; rfl

/-- Helper: building a 2-element leaf-partition decomposition `[(lit true, 1, sT, dT), (lit false, 1, sF, dF)]`
over `ID^{-1}(off) = .node (.leaf v0) r`. -/
private theorem leaf_decomp_respects_and_eval {n : Nat} {v r : Vtree n} {nodes : List VSSDDNode}
    {idx off sT dT sF dF : Nat} {v0 : Fin n}
    (h2 : nodes[2]? = some (.lit true)) (h3 : nodes[3]? = some (.lit false))
    (hnd : nodes[idx]? = some (.decomp [VSSDDElem.mk 2 1 sT dT, VSSDDElem.mk 3 1 sF dF]))
    (hidx4 : 4 <= idx) (hsTlt : sT < idx) (hsFlt : sF < idx)
    (hoff : vtreeNodeAtId v off = some (.node (.leaf v0) r))
    (hT : (exists b, nodes[sT]? = some (.const b)) \/
      (1 < dT /\ dT <= 1 + vtreeNodeCount r /\ VSSDDRespectsAt v nodes sT (off + dT)))
    (hF : (exists b, nodes[sF]? = some (.const b)) \/
      (1 < dF /\ dF <= 1 + vtreeNodeCount r /\ VSSDDRespectsAt v nodes sF (off + dF))) :
    VSSDDRespectsAt v nodes idx off /\
    forall x : Fin n -> Bool,
      evalVSSDDAt v nodes x idx off =
        ((x v0 && evalVSSDDAt v nodes x sT (off + dT)) ||
         (!x v0 && evalVSSDDAt v nodes x sF (off + dF))) := by
  have hleaf : vtreeNodeAtId v (off + 1) = some (.leaf v0) := vtreeNodeAtId_left_child hoff
  have hlitT : VSSDDRespectsAt v nodes 2 (off + 1) := by
    rw [VSSDDRespectsAt, h2]; exact Exists.intro v0 hleaf
  have hlitF : VSSDDRespectsAt v nodes 3 (off + 1) := by
    rw [VSSDDRespectsAt, h3]; exact Exists.intro v0 hleaf
  have hpart : IsVSSDDPartition v nodes off [VSSDDElem.mk 2 1 sT dT, VSSDDElem.mk 3 1 sF dF] := by
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro e he; simp at he
      rcases he with rfl | rfl
      . exact Exists.intro (fun _ => true) (by dsimp only; rw [evalVSSDDAt_lit _ _ _ h2 hleaf]; rfl)
      . exact Exists.intro (fun _ => false) (by dsimp only; rw [evalVSSDDAt_lit _ _ _ h3 hleaf]; rfl)
    . intro a b hab x hboth
      have ha0 : a.val = 0 := by have := a.isLt; have := b.isLt; simp at *; omega
      have hb1 : b.val = 1 := by have := a.isLt; have := b.isLt; simp at *; omega
      have hpa : evalVSSDDAt v nodes x 2 (off + 1) = true := by simpa [ha0] using hboth.1
      have hpb : evalVSSDDAt v nodes x 3 (off + 1) = true := by simpa [hb1] using hboth.2
      rw [evalVSSDDAt_lit _ _ _ h2 hleaf] at hpa
      rw [evalVSSDDAt_lit _ _ _ h3 hleaf] at hpb
      cases hx : x v0 <;> simp [hx] at hpa hpb
    . intro x
      cases hx : x v0
      . exact Exists.intro (VSSDDElem.mk 3 1 sF dF) (And.intro (by simp)
          (by dsimp only; rw [evalVSSDDAt_lit _ _ _ h3 hleaf]; simp [hx]))
      . exact Exists.intro (VSSDDElem.mk 2 1 sT dT) (And.intro (by simp)
          (by dsimp only; rw [evalVSSDDAt_lit _ _ _ h2 hleaf]; simp [hx]))
  have hresp : VSSDDRespectsAt v nodes idx off := by
    rw [VSSDDRespectsAt, hnd]
    refine Exists.intro (.leaf v0) (Exists.intro r (And.intro hoff (And.intro ?_ hpart)))
    intro e he; simp at he
    rcases he with rfl | rfl
    . dsimp only
      refine Exists.intro (by omega) (Exists.intro hsTlt (And.intro
        (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by simp [vtreeNodeCount]) hlitT))) ?_))
      simpa [vtreeNodeCount] using hT
    . dsimp only
      refine Exists.intro (by omega) (Exists.intro hsFlt (And.intro
        (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by simp [vtreeNodeCount]) hlitF))) ?_))
      simpa [vtreeNodeCount] using hF
  have hlt : forall e, Membership.mem [VSSDDElem.mk 2 1 sT dT, VSSDDElem.mk 3 1 sF dF] e ->
      e.prime < idx /\ e.sub < idx := fun e he => by
    simp at he; rcases he with rfl | rfl
    . dsimp only; exact And.intro (by omega) hsTlt
    . dsimp only; exact And.intro (by omega) hsFlt
  refine And.intro hresp (fun x => ?_)
  rw [evalVSSDDAt_decomp hnd hlt]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalVSSDDAt_lit _ _ _ h2 hleaf, evalVSSDDAt_lit _ _ _ h3 hleaf]; simp

/-- Helper: semantic and structural invariant for all 4 nodes `{f_m, not f_m, f'_m, not f'_m}`
at level `m = r + 1` inside `matchingBuildLevels k` (`r <= k`). -/
private theorem matchingBuildLevels_level_spec (k : Nat) :
    forall (r : Nat) (_hr : r <= k) {n : Nat} {v : Vtree n} {off : Nat}
      {emb : Fin (matchingVars (r + 1)) -> Fin n},
      Function.Injective emb ->
      vtreeNodeAtId v off = some (vtreeMap emb (matchingVtree r)) ->
      let nodes := matchingBuildLevels k
      let iF := 9 * r + 4
      let iNF := 9 * r + 5
      let iFP := 9 * r + 6
      let iNFP := 9 * r + 7
      (VSSDDRespectsAt v nodes iF off /\
       VSSDDRespectsAt v nodes iNF off /\
       VSSDDRespectsAt v nodes iFP off /\
       VSSDDRespectsAt v nodes iNFP off) /\
      (forall x : Fin n -> Bool,
        evalVSSDDAt v nodes x iF off = matchingFn (r + 1) (fun i => x (emb i)) /\
        evalVSSDDAt v nodes x iNF off = !matchingFn (r + 1) (fun i => x (emb i)) /\
        evalVSSDDAt v nodes x iFP off = matchingPrimeFn (r + 1) (fun i => x (emb i)) /\
        evalVSSDDAt v nodes x iNFP off = !matchingPrimeFn (r + 1) (fun i => x (emb i))) := by
  induction k with
  | zero =>
    intro r hr n v off emb _ hoff
    have hr0 : r = 0 := by omega
    subst hr0
    have hbase := matchingBuildLevels_base 0
    have hFnd : (matchingBuildLevels 0)[4]? = some (.decomp [VSSDDElem.mk 2 1 3 2, VSSDDElem.mk 3 1 1 0]) := rfl
    have hNFnd : (matchingBuildLevels 0)[5]? = some (.decomp [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0]) := rfl
    have hFPnd : (matchingBuildLevels 0)[6]? = some (.decomp [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 3 2]) := rfl
    have hNFPnd : (matchingBuildLevels 0)[7]? = some (.decomp [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 2 2]) := rfl
    have hoff' : vtreeNodeAtId v off =
        some (.node (.leaf (emb (matchingTopLeft 0))) (.leaf (emb (matchingTopRight 0)))) := hoff
    have hrleaf : vtreeNodeAtId v (off + 2) = some (.leaf (emb (matchingTopRight 0))) :=
      vtreeNodeAtId_right_of_leaf hoff'
    have hlitT2 : VSSDDRespectsAt v (matchingBuildLevels 0) 2 (off + 2) := by
      rw [VSSDDRespectsAt, hbase.2.2.1]; exact Exists.intro (emb (matchingTopRight 0)) hrleaf
    have hlitF2 : VSSDDRespectsAt v (matchingBuildLevels 0) 3 (off + 2) := by
      rw [VSSDDRespectsAt, hbase.2.2.2]; exact Exists.intro (emb (matchingTopRight 0)) hrleaf
    have hF := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2
      hFnd (by decide) (by decide) (by decide) hoff'
      (Or.inr (And.intro (by decide) (And.intro (by simp [vtreeNodeCount]) hlitF2)))
      (Or.inl (Exists.intro true hbase.2.1))
    have hNF := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2
      hNFnd (by decide) (by decide) (by decide) hoff'
      (Or.inr (And.intro (by decide) (And.intro (by simp [vtreeNodeCount]) hlitT2)))
      (Or.inl (Exists.intro false hbase.1))
    have hFP := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2
      hFPnd (by decide) (by decide) (by decide) hoff'
      (Or.inl (Exists.intro false hbase.1))
      (Or.inr (And.intro (by decide) (And.intro (by simp [vtreeNodeCount]) hlitF2)))
    have hNFP := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2
      hNFPnd (by decide) (by decide) (by decide) hoff'
      (Or.inl (Exists.intro true hbase.2.1))
      (Or.inr (And.intro (by decide) (And.intro (by simp [vtreeNodeCount]) hlitT2)))
    refine And.intro (And.intro hF.1 (And.intro hNF.1 (And.intro hFP.1 hNFP.1))) (fun x => ?_)
    have heF := hF.2 x; have heNF := hNF.2 x; have heFP := hFP.2 x; have heNFP := hNFP.2 x
    rw [evalVSSDDAt_lit _ _ _ hbase.2.2.2 hrleaf, evalVSSDDAt_const _ _ _ hbase.2.1] at heF
    rw [evalVSSDDAt_lit _ _ _ hbase.2.2.1 hrleaf, evalVSSDDAt_const _ _ _ hbase.1] at heNF
    rw [evalVSSDDAt_const _ _ _ hbase.1, evalVSSDDAt_lit _ _ _ hbase.2.2.2 hrleaf] at heFP
    rw [evalVSSDDAt_const _ _ _ hbase.2.1, evalVSSDDAt_lit _ _ _ hbase.2.2.1 hrleaf] at heNFP
    rw [heF, heNF, heFP, heNFP, matchingFn_one, matchingPrimeFn_one]
    cases x (emb (matchingTopLeft 0)) <;> cases x (emb (matchingTopRight 0)) <;> simp
  | succ h ih =>
    let b := 9 * h + 8
    have hb : (matchingBuildLevels h).length = b := matchingBuildLevels_length h
    intro r hr n v off emb hemb hoff
    by_cases hle : r <= h
    . have hrec := ih r hle hemb hoff
      rw [matchingBuildLevels_succ_eq h]
      refine And.intro
        (And.intro (hrec.1.1.append_prefix (by omega))
          (And.intro (hrec.1.2.1.append_prefix (by omega))
            (And.intro (hrec.1.2.2.1.append_prefix (by omega)) (hrec.1.2.2.2.append_prefix (by omega)))))
        (fun x => ?_)
      rw [evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega), evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega),
        evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega), evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]
      exact hrec.2 x
    . have hrEq : r = h + 1 := by omega
      subst hrEq
      have hbase := matchingBuildLevels_base (h + 1)
      have hLcnt := (matchingHalf_nodeCount h).1
      have hRcnt := (matchingHalf_nodeCount h).2
      have hms : matchingVars (h + 2) = 2 + matchingVars (h + 1) + matchingVars (h + 1) :=
        matchingVars_succ (h + 1)
      have h2m := two_le_matchingVars (j := h + 1) (by omega)
      have hhoff : vtreeNodeAtId v off =
          some (.node (vtreeMap emb (matchingLeftHalf h)) (vtreeMap emb (matchingRightHalf h))) := hoff
      have hcntL' : vtreeNodeCount (vtreeMap emb (matchingLeftHalf h)) = matchingVars (h + 2) - 1 := by
        rw [vtreeNodeCount_vtreeMap]; exact hLcnt
      have hcntR' : vtreeNodeCount (vtreeMap emb (matchingRightHalf h)) = matchingVars (h + 2) - 1 := by
        rw [vtreeNodeCount_vtreeMap]; exact hRcnt
      have hsubL : vtreeNodeAtId v (off + 1) = some (vtreeMap emb (matchingLeftHalf h)) :=
        vtreeNodeAtId_left_child hhoff
      have hsubR : vtreeNodeAtId v (off + matchingVars (h + 2)) = some (vtreeMap emb (matchingRightHalf h)) := by
        have hrd := vtreeNodeAtId_right_child hhoff
        have heq : 1 + vtreeNodeCount (vtreeMap emb (matchingLeftHalf h)) = matchingVars (h + 2) := by omega
        rw [heq] at hrd; exact hrd
      have hHalfSpec : forall (offH : Nat) (vTop : Fin n)
          (embSub : Fin (matchingVars (h + 1)) -> Fin n),
          Function.Injective embSub ->
          vtreeNodeAtId v offH = some (.node (.leaf vTop) (vtreeMap embSub (matchingVtree h))) ->
          let ns := matchingBuildLevels (h + 1)
          (VSSDDRespectsAt v ns b offH /\ VSSDDRespectsAt v ns (b + 1) offH /\
           VSSDDRespectsAt v ns (b + 2) offH /\ VSSDDRespectsAt v ns (b + 3) offH /\
           VSSDDRespectsAt v ns (b + 4) offH) /\
          (forall x : Fin n -> Bool,
            let fS := matchingFn (h + 1) (fun i => x (embSub i))
            let fpS := matchingPrimeFn (h + 1) (fun i => x (embSub i))
            evalVSSDDAt v ns x b offH = (x vTop && fpS) /\
            evalVSSDDAt v ns x (b + 1) offH = (!x vTop && fS) /\
            evalVSSDDAt v ns x (b + 2) offH = ((x vTop && !fpS) || (!x vTop && !fS)) /\
            evalVSSDDAt v ns x (b + 3) offH = ((x vTop && fpS) || (!x vTop && fS)) /\
            evalVSSDDAt v ns x (b + 4) offH = (x vTop || !fS)) := by
        intro offH vTop embSub hembS hoffH
        have hsubV : vtreeNodeAtId v (offH + 2) = some (vtreeMap embSub (matchingVtree h)) :=
          vtreeNodeAtId_right_of_leaf hoffH
        have hprev := ih h (Nat.le_refl h) hembS hsubV
        have hrF : VSSDDRespectsAt v (matchingBuildLevels (h + 1)) (9 * h + 4) (offH + 2) := by
          rw [matchingBuildLevels_succ_eq h]; exact hprev.1.1.append_prefix (by omega)
        have hrNF : VSSDDRespectsAt v (matchingBuildLevels (h + 1)) (9 * h + 5) (offH + 2) := by
          rw [matchingBuildLevels_succ_eq h]; exact hprev.1.2.1.append_prefix (by omega)
        have hrFP : VSSDDRespectsAt v (matchingBuildLevels (h + 1)) (9 * h + 6) (offH + 2) := by
          rw [matchingBuildLevels_succ_eq h]; exact hprev.1.2.2.1.append_prefix (by omega)
        have hrNFP : VSSDDRespectsAt v (matchingBuildLevels (h + 1)) (9 * h + 7) (offH + 2) := by
          rw [matchingBuildLevels_succ_eq h]; exact hprev.1.2.2.2.append_prefix (by omega)
        have hndA : (matchingBuildLevels (h + 1))[b]? =
            some (.decomp [VSSDDElem.mk 2 1 (9 * h + 6) 2, VSSDDElem.mk 3 1 0 0]) := by
          rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
          simp [hb, b, matchingHalfNodes4]
        have hndB : (matchingBuildLevels (h + 1))[b + 1]? =
            some (.decomp [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 (9 * h + 4) 2]) := by
          rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
          have h1 : b + 1 - (matchingBuildLevels h).length = 1 := by omega
          rw [h1]; simp [matchingHalfNodes4]
        have hndC : (matchingBuildLevels (h + 1))[b + 2]? =
            some (.decomp [VSSDDElem.mk 2 1 (9 * h + 7) 2, VSSDDElem.mk 3 1 (9 * h + 5) 2]) := by
          rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
          have h2 : b + 2 - (matchingBuildLevels h).length = 2 := by omega
          rw [h2]; simp [matchingHalfNodes4]
        have hndD : (matchingBuildLevels (h + 1))[b + 3]? =
            some (.decomp [VSSDDElem.mk 2 1 (9 * h + 6) 2, VSSDDElem.mk 3 1 (9 * h + 4) 2]) := by
          rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
          have h3 : b + 3 - (matchingBuildLevels h).length = 3 := by omega
          rw [h3]; simp [matchingHalfNodes4]
        have hndE : (matchingBuildLevels (h + 1))[b + 4]? =
            some (.decomp [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 (9 * h + 5) 2]) := by
          rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
          have h4 : b + 4 - (matchingBuildLevels h).length = 4 := by omega
          rw [h4]; simp [matchingHalfNodes4, matchingHalfNodeE]
        have hposR : 1 <= vtreeNodeCount (vtreeMap embSub (matchingVtree h)) := vtreeNodeCount_pos _
        have hA := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2 hndA (by omega) (by omega) (by omega) hoffH
          (Or.inr (And.intro (by decide) (And.intro (by omega) hrFP))) (Or.inl (Exists.intro false hbase.1))
        have hB := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2 hndB (by omega) (by omega) (by omega) hoffH
          (Or.inl (Exists.intro false hbase.1)) (Or.inr (And.intro (by decide) (And.intro (by omega) hrF)))
        have hC := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2 hndC (by omega) (by omega) (by omega) hoffH
          (Or.inr (And.intro (by decide) (And.intro (by omega) hrNFP)))
          (Or.inr (And.intro (by decide) (And.intro (by omega) hrNF)))
        have hD := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2 hndD (by omega) (by omega) (by omega) hoffH
          (Or.inr (And.intro (by decide) (And.intro (by omega) hrFP)))
          (Or.inr (And.intro (by decide) (And.intro (by omega) hrF)))
        have hE := leaf_decomp_respects_and_eval hbase.2.2.1 hbase.2.2.2 hndE (by omega) (by omega) (by omega) hoffH
          (Or.inl (Exists.intro true hbase.2.1)) (Or.inr (And.intro (by decide) (And.intro (by omega) hrNF)))
        refine And.intro (And.intro hA.1 (And.intro hB.1 (And.intro hC.1 (And.intro hD.1 hE.1)))) (fun x => ?_)
        have hevP := hprev.2 x
        have hevF : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (9 * h + 4) (offH + 2) =
            matchingFn (h + 1) (fun i => x (embSub i)) := by
          rw [matchingBuildLevels_succ_eq h, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hevP.1
        have hevNF : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (9 * h + 5) (offH + 2) =
            !matchingFn (h + 1) (fun i => x (embSub i)) := by
          rw [matchingBuildLevels_succ_eq h, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hevP.2.1
        have hevFP : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (9 * h + 6) (offH + 2) =
            matchingPrimeFn (h + 1) (fun i => x (embSub i)) := by
          rw [matchingBuildLevels_succ_eq h, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hevP.2.2.1
        have hevNFP : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (9 * h + 7) (offH + 2) =
            !matchingPrimeFn (h + 1) (fun i => x (embSub i)) := by
          rw [matchingBuildLevels_succ_eq h, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hevP.2.2.2
        have ha := hA.2 x; have hb' := hB.2 x; have hc := hC.2 x; have hd := hD.2 x; have he' := hE.2 x
        rw [hevFP, evalVSSDDAt_const _ _ _ hbase.1] at ha
        rw [evalVSSDDAt_const _ _ _ hbase.1, hevF] at hb'
        rw [hevNFP, hevNF] at hc; rw [hevFP, hevF] at hd
        rw [evalVSSDDAt_const _ _ _ hbase.2.1, hevNF] at he'
        exact And.intro (by rw [ha]; simp) (And.intro (by rw [hb']; simp)
          (And.intro hc (And.intro hd (by rw [he']; cases x vTop <;> simp))))
      have hL := hHalfSpec (off + 1) (emb (matchingTopLeft (h + 1)))
        (fun i => emb (matchingLeftEmb (h + 1) i))
        (hemb.comp (matchingLeftEmb_injective (h + 1)))
        (by simpa [matchingLeftHalf, vtreeMap, vtreeMap_comp] using hsubL)
      have hR := hHalfSpec (off + matchingVars (h + 2)) (emb (matchingTopRight (h + 1)))
        (fun i => emb (matchingRightEmb (h + 1) i))
        (hemb.comp (matchingRightEmb_injective (h + 1)))
        (by simpa [matchingRightHalf, vtreeMap, vtreeMap_comp] using hsubR)
      have hsatA : exists x : Fin n -> Bool, evalVSSDDAt v (matchingBuildLevels (h + 1)) x b (off + 1) = true := by
        cases exists_extend_assign hemb (Function.update (fun _ => false) (matchingTopLeft (h + 1)) true) with
        | intro x hx =>
          refine Exists.intro x ?_
          rw [(hL.2 x).1, hx (matchingTopLeft (h + 1))]
          have hyF : (fun i => x (emb (matchingLeftEmb (h + 1) i))) = fun _ => false := by
            funext i; rw [hx (matchingLeftEmb (h + 1) i)]
            have hne : Ne (matchingLeftEmb (h + 1) i) (matchingTopLeft (h + 1)) := by
              intro hq; have hv := congrArg Fin.val hq; simp [matchingLeftEmb, matchingTopLeft] at hv
            simp [Function.update_of_ne hne]
          rw [hyF, (matchingFn_all_false (h + 1)).2]; simp
      have hsatB : exists x : Fin n -> Bool,
          evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 1) (off + 1) = true := by
        cases exists_extend_assign hemb (fun _ => false) with | intro x hx =>
        refine Exists.intro x ?_
        rw [(hL.2 x).2.1, hx (matchingTopLeft (h + 1))]
        have hyF : (fun i => x (emb (matchingLeftEmb (h + 1) i))) = fun _ => false := funext fun i => hx _
        rw [hyF, (matchingFn_all_false (h + 1)).1]; rfl
      have hsatC : exists x : Fin n -> Bool,
          evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 2) (off + 1) = true := by
        let wY : Fin (matchingVars (h + 2)) -> Bool :=
          Function.update (Function.update (fun _ => false) (matchingTopLeft (h + 1)) true)
            (matchingLeftEmb (h + 1) (matchingTopLeft h)) true
        cases exists_extend_assign hemb wY with | intro x hx =>
        refine Exists.intro x ?_
        rw [(hL.2 x).2.2.1, hx (matchingTopLeft (h + 1))]
        have hne : Ne (matchingTopLeft (h + 1)) (matchingLeftEmb (h + 1) (matchingTopLeft h)) := by
          intro hq; have hv := congrArg Fin.val hq; simp [matchingTopLeft, matchingLeftEmb] at hv
        have hx0 : wY (matchingTopLeft (h + 1)) = true := by simp [wY, Function.update_of_ne hne]
        have hy0 : x (emb (matchingLeftEmb (h + 1) (matchingTopLeft h))) = true := by rw [hx]; simp [wY]
        have hfp : matchingPrimeFn (h + 1) (fun i => x (emb (matchingLeftEmb (h + 1) i))) = false := by
          simp [matchingPrimeFn, hy0]
        rw [hx0, hfp]; rfl
      have hsatE : exists x : Fin n -> Bool,
          evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 4) (off + 1) = true := by
        cases exists_extend_assign hemb (fun _ => true) with | intro x hx =>
        refine Exists.intro x ?_
        rw [(hL.2 x).2.2.2.2, hx (matchingTopLeft (h + 1))]; rfl
      have hpartABC : forall s0 d0 s1 d1 s2 d2,
          IsVSSDDPartition v (matchingBuildLevels (h + 1)) off
            [VSSDDElem.mk b 1 s0 d0, VSSDDElem.mk (b + 1) 1 s1 d1, VSSDDElem.mk (b + 2) 1 s2 d2] := by
        intro s0 d0 s1 d1 s2 d2
        refine And.intro ?_ (And.intro ?_ ?_)
        . intro e he; simp at he; rcases he with rfl | rfl | rfl
          . exact hsatA
          . exact hsatB
          . exact hsatC
        . intro a1 a2 ha x hboth
          have ha1 : a1.val < 3 := by simp
          have ha2 : a2.val < 3 := by simp
          have hLx := hL.2 x
          have h1 := hboth.1; have h2 := hboth.2
          rcases (by omega : (a1.val = 0 /\ a2.val = 1) \/ (a1.val = 0 /\ a2.val = 2) \/
              (a1.val = 1 /\ a2.val = 2)) with hv | hv | hv
          . have h1' : evalVSSDDAt v (matchingBuildLevels (h + 1)) x b (off + 1) = true := by
              simpa [hv.1] using h1
            have h2' : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 1) (off + 1) = true := by
              simpa [hv.2] using h2
            rw [hLx.1] at h1'; rw [hLx.2.1] at h2'
            cases hx0 : x (emb (matchingTopLeft (h + 1))) <;> simp [hx0] at h1' h2'
          . have h1' : evalVSSDDAt v (matchingBuildLevels (h + 1)) x b (off + 1) = true := by
              simpa [hv.1] using h1
            have h2' : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 2) (off + 1) = true := by
              simpa [hv.2] using h2
            rw [hLx.1] at h1'; rw [hLx.2.2.1] at h2'
            cases hx0 : x (emb (matchingTopLeft (h + 1))) <;> simp [hx0] at h1' h2'
            simp [h1'] at h2'
          . have h1' : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 1) (off + 1) = true := by
              simpa [hv.1] using h1
            have h2' : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 2) (off + 1) = true := by
              simpa [hv.2] using h2
            rw [hLx.2.1] at h1'; rw [hLx.2.2.1] at h2'
            cases hx0 : x (emb (matchingTopLeft (h + 1))) <;> simp [hx0] at h1' h2'
            simp [h1'] at h2'
        . intro x
          have hLx := hL.2 x
          cases hx0 : x (emb (matchingTopLeft (h + 1)))
          . cases hf : matchingFn (h + 1) (fun i => x (emb (matchingLeftEmb (h + 1) i)))
            . exact Exists.intro (VSSDDElem.mk (b + 2) 1 s2 d2) (And.intro (by simp) (by simp [hLx.2.2.1, hx0, hf]))
            . exact Exists.intro (VSSDDElem.mk (b + 1) 1 s1 d1) (And.intro (by simp) (by simp [hLx.2.1, hx0, hf]))
          . cases hfp : matchingPrimeFn (h + 1) (fun i => x (emb (matchingLeftEmb (h + 1) i)))
            . exact Exists.intro (VSSDDElem.mk (b + 2) 1 s2 d2) (And.intro (by simp) (by simp [hLx.2.2.1, hx0, hfp]))
            . exact Exists.intro (VSSDDElem.mk b 1 s0 d0) (And.intro (by simp) (by simp [hLx.1, hx0, hfp]))
      have hpartBE : forall s0 d0 s1 d1,
          IsVSSDDPartition v (matchingBuildLevels (h + 1)) off
            [VSSDDElem.mk (b + 1) 1 s0 d0, VSSDDElem.mk (b + 4) 1 s1 d1] := by
        intro s0 d0 s1 d1
        refine And.intro ?_ (And.intro ?_ ?_)
        . intro e he; simp at he; rcases he with rfl | rfl
          . exact hsatB
          . exact hsatE
        . intro a1 a2 ha x hboth
          have ha1 : a1.val = 0 := by have := a1.isLt; have := a2.isLt; simp at *; omega
          have ha2 : a2.val = 1 := by have := a1.isLt; have := a2.isLt; simp at *; omega
          have hLx := hL.2 x
          have h1' : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 1) (off + 1) = true := by
            simpa [ha1] using hboth.1
          have h2' : evalVSSDDAt v (matchingBuildLevels (h + 1)) x (b + 4) (off + 1) = true := by
            simpa [ha2] using hboth.2
          rw [hLx.2.1] at h1'; rw [hLx.2.2.2.2] at h2'
          cases hx0 : x (emb (matchingTopLeft (h + 1))) <;> simp [hx0] at h1' h2'
          simp [h1'] at h2'
        . intro x
          have hLx := hL.2 x
          cases hx0 : x (emb (matchingTopLeft (h + 1)))
          . cases hf : matchingFn (h + 1) (fun i => x (emb (matchingLeftEmb (h + 1) i)))
            . exact Exists.intro (VSSDDElem.mk (b + 4) 1 s1 d1) (And.intro (by simp) (by simp [hLx.2.2.2.2, hx0, hf]))
            . exact Exists.intro (VSSDDElem.mk (b + 1) 1 s0 d0) (And.intro (by simp) (by simp [hLx.2.1, hx0, hf]))
          . exact Exists.intro (VSSDDElem.mk (b + 4) 1 s1 d1) (And.intro (by simp) (by simp [hLx.2.2.2.2, hx0]))
      have hnd5 : (matchingBuildLevels (h + 1))[b + 5]? = some (.decomp
          [VSSDDElem.mk b 1 (b + 1) (matchingVars (h + 2)),
           VSSDDElem.mk (b + 1) 1 (b + 3) (matchingVars (h + 2)), VSSDDElem.mk (b + 2) 1 0 0]) := by
        rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
        have h5 : b + 5 - (matchingBuildLevels h).length = 5 := by omega
        rw [h5]; rfl
      have hnd6 : (matchingBuildLevels (h + 1))[b + 6]? = some (.decomp
          [VSSDDElem.mk b 1 (b + 4) (matchingVars (h + 2)),
           VSSDDElem.mk (b + 1) 1 (b + 2) (matchingVars (h + 2)), VSSDDElem.mk (b + 2) 1 1 0]) := by
        rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
        have h6 : b + 6 - (matchingBuildLevels h).length = 6 := by omega
        rw [h6]; rfl
      have hnd7 : (matchingBuildLevels (h + 1))[b + 7]? = some (.decomp
          [VSSDDElem.mk (b + 1) 1 (b + 1) (matchingVars (h + 2)), VSSDDElem.mk (b + 4) 1 0 0]) := by
        rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
        have h7 : b + 7 - (matchingBuildLevels h).length = 7 := by omega
        rw [h7]; rfl
      have hnd8 : (matchingBuildLevels (h + 1))[b + 8]? = some (.decomp
          [VSSDDElem.mk (b + 1) 1 (b + 4) (matchingVars (h + 2)), VSSDDElem.mk (b + 4) 1 1 0]) := by
        rw [matchingBuildLevels_succ_eq h, List.getElem?_append_right (by omega)]
        have h8 : b + 8 - (matchingBuildLevels h).length = 8 := by omega
        rw [h8]; rfl
      have hresp5 : VSSDDRespectsAt v (matchingBuildLevels (h + 1)) (b + 5) off := by
        rw [VSSDDRespectsAt, hnd5]
        refine Exists.intro _ (Exists.intro _ (And.intro hhoff (And.intro ?_ (hpartABC _ _ _ _ _ _))))
        intro e he; simp at he; rcases he with rfl | rfl | rfl <;> dsimp only
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.1)))
              (Or.inr (And.intro (by omega) (And.intro (by omega) hR.1.2.1)))))
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.1)))
              (Or.inr (And.intro (by omega) (And.intro (by omega) hR.1.2.2.2.1)))))
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.2.1)))
              (Or.inl (Exists.intro false hbase.1))))
      have hresp6 : VSSDDRespectsAt v (matchingBuildLevels (h + 1)) (b + 6) off := by
        rw [VSSDDRespectsAt, hnd6]
        refine Exists.intro _ (Exists.intro _ (And.intro hhoff (And.intro ?_ (hpartABC _ _ _ _ _ _))))
        intro e he; simp at he; rcases he with rfl | rfl | rfl <;> dsimp only
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.1)))
              (Or.inr (And.intro (by omega) (And.intro (by omega) hR.1.2.2.2.2)))))
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.1)))
              (Or.inr (And.intro (by omega) (And.intro (by omega) hR.1.2.2.1)))))
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.2.1)))
              (Or.inl (Exists.intro true hbase.2.1))))
      have hresp7 : VSSDDRespectsAt v (matchingBuildLevels (h + 1)) (b + 7) off := by
        rw [VSSDDRespectsAt, hnd7]
        refine Exists.intro _ (Exists.intro _ (And.intro hhoff (And.intro ?_ (hpartBE _ _ _ _))))
        intro e he; simp at he; rcases he with rfl | rfl <;> dsimp only
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.1)))
              (Or.inr (And.intro (by omega) (And.intro (by omega) hR.1.2.1)))))
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.2.2.2)))
              (Or.inl (Exists.intro false hbase.1))))
      have hresp8 : VSSDDRespectsAt v (matchingBuildLevels (h + 1)) (b + 8) off := by
        rw [VSSDDRespectsAt, hnd8]
        refine Exists.intro _ (Exists.intro _ (And.intro hhoff (And.intro ?_ (hpartBE _ _ _ _))))
        intro e he; simp at he; rcases he with rfl | rfl <;> dsimp only
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.1)))
              (Or.inr (And.intro (by omega) (And.intro (by omega) hR.1.2.2.2.2)))))
        . exact Exists.intro (by omega) (Exists.intro (by omega)
            (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.2.2.2)))
              (Or.inl (Exists.intro true hbase.2.1))))
      have hidx5 : 9 * (h + 1) + 4 = b + 5 := by omega
      have hidx6 : 9 * (h + 1) + 5 = b + 6 := by omega
      have hidx7 : 9 * (h + 1) + 6 = b + 7 := by omega
      have hidx8 : 9 * (h + 1) + 7 = b + 8 := by omega
      rw [hidx5, hidx6, hidx7, hidx8]
      refine And.intro (And.intro hresp5 (And.intro hresp6 (And.intro hresp7 hresp8))) (fun x => ?_)
      have hwf := matchingBuildLevels_wf (h + 1)
      have hLx := hL.2 x; have hRx := hR.2 x
      rw [evalVSSDDAt_decomp hnd5 (hwf _ _ hnd5), evalVSSDDAt_decomp hnd6 (hwf _ _ hnd6),
        evalVSSDDAt_decomp hnd7 (hwf _ _ hnd7), evalVSSDDAt_decomp hnd8 (hwf _ _ hnd8)]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hLx.1, hLx.2.1, hLx.2.2.1, hLx.2.2.2.2, hRx.2.1, hRx.2.2.1, hRx.2.2.2.1, hRx.2.2.2.2,
        evalVSSDDAt_const _ _ _ hbase.1, evalVSSDDAt_const _ _ _ hbase.2.1]
      rw [matchingFn_succ_eq (h + 1), matchingPrimeFn_succ_eq (h + 1)]
      cases x (emb (matchingTopLeft (h + 1))) <;> cases x (emb (matchingTopRight (h + 1))) <;>
        cases matchingFn (h + 1) (fun i => x (emb (matchingLeftEmb (h + 1) i))) <;>
        cases matchingPrimeFn (h + 1) (fun i => x (emb (matchingLeftEmb (h + 1) i))) <;>
        cases matchingFn (h + 1) (fun i => x (emb (matchingRightEmb (h + 1) i))) <;>
        cases matchingPrimeFn (h + 1) (fun i => x (emb (matchingRightEmb (h + 1) i))) <;>
        simp

/-- Helper: exact evaluation of `matchingVSSDD (h + 1)` top half-tree nodes `{A, B, C, D}` and
`VSSDDRespectsAt` at any half-tree `node (leaf vTop) (vtreeMap embSub (matchingVtree h))`. -/
private theorem matchingVSSDD_succ_half_spec (h : Nat) {n : Nat} {v : Vtree n} {offH : Nat}
    {vTop : Fin n} {embSub : Fin (matchingVars (h + 1)) -> Fin n}
    (hembS : Function.Injective embSub)
    (hoffH : vtreeNodeAtId v offH = some (.node (.leaf vTop) (vtreeMap embSub (matchingVtree h)))) :
    let ns := (matchingVSSDD (h + 1)).nodes
    let b := 9 * h + 8
    (VSSDDRespectsAt v ns b offH /\ VSSDDRespectsAt v ns (b + 1) offH /\
     VSSDDRespectsAt v ns (b + 2) offH /\ VSSDDRespectsAt v ns (b + 3) offH) /\
    (forall x : Fin n -> Bool,
      let fS := matchingFn (h + 1) (fun i => x (embSub i))
      let fpS := matchingPrimeFn (h + 1) (fun i => x (embSub i))
      evalVSSDDAt v ns x b offH = (x vTop && fpS) /\
      evalVSSDDAt v ns x (b + 1) offH = (!x vTop && fS) /\
      evalVSSDDAt v ns x (b + 2) offH = ((x vTop && !fpS) || (!x vTop && !fS)) /\
      evalVSSDDAt v ns x (b + 3) offH = ((x vTop && fpS) || (!x vTop && fS))) := by
  have hsp := matchingVSSDD_succ_nodes_spec h
  have hsubV : vtreeNodeAtId v (offH + 2) = some (vtreeMap embSub (matchingVtree h)) :=
    vtreeNodeAtId_right_of_leaf hoffH
  have hprev := matchingBuildLevels_level_spec h h (Nat.le_refl h) hembS hsubV
  have hlen : (matchingBuildLevels h).length = 9 * h + 8 := matchingBuildLevels_length h
  have hnodes : (matchingVSSDD (h + 1)).nodes =
      matchingBuildLevels h ++
        (matchingHalfNodes4 (9 * h + 4) (9 * h + 5) (9 * h + 6) (9 * h + 7) ++
          [.decomp [VSSDDElem.mk (9 * h + 8) 1 (9 * h + 9) (matchingVars (h + 2)),
            VSSDDElem.mk (9 * h + 9) 1 (9 * h + 11) (matchingVars (h + 2)),
            VSSDDElem.mk (9 * h + 10) 1 0 0]]) := by
    simp only [matchingVSSDD, hlen, List.append_assoc]; rfl
  let b := 9 * h + 8
  have hrF : VSSDDRespectsAt v (matchingVSSDD (h + 1)).nodes (b - 4) (offH + 2) := by
    rw [hnodes]; exact hprev.1.1.append_prefix (by omega)
  have hrNF : VSSDDRespectsAt v (matchingVSSDD (h + 1)).nodes (b - 3) (offH + 2) := by
    rw [hnodes]; exact hprev.1.2.1.append_prefix (by omega)
  have hrFP : VSSDDRespectsAt v (matchingVSSDD (h + 1)).nodes (b - 2) (offH + 2) := by
    rw [hnodes]; exact hprev.1.2.2.1.append_prefix (by omega)
  have hrNFP : VSSDDRespectsAt v (matchingVSSDD (h + 1)).nodes (b - 1) (offH + 2) := by
    rw [hnodes]; exact hprev.1.2.2.2.append_prefix (by omega)
  have hposR : 1 <= vtreeNodeCount (vtreeMap embSub (matchingVtree h)) := vtreeNodeCount_pos _
  have hA := leaf_decomp_respects_and_eval hsp.1.2.2.1 hsp.1.2.2.2 hsp.2.2.1 (by omega) (by omega) (by omega) hoffH
    (Or.inr (And.intro (by decide) (And.intro (by omega) hrFP))) (Or.inl (Exists.intro false hsp.1.1))
  have hB := leaf_decomp_respects_and_eval hsp.1.2.2.1 hsp.1.2.2.2 hsp.2.2.2.1 (by omega) (by omega) (by omega) hoffH
    (Or.inl (Exists.intro false hsp.1.1)) (Or.inr (And.intro (by decide) (And.intro (by omega) hrF)))
  have hC := leaf_decomp_respects_and_eval hsp.1.2.2.1 hsp.1.2.2.2 hsp.2.2.2.2.1 (by omega) (by omega) (by omega) hoffH
    (Or.inr (And.intro (by decide) (And.intro (by omega) hrNFP)))
    (Or.inr (And.intro (by decide) (And.intro (by omega) hrNF)))
  have hD := leaf_decomp_respects_and_eval hsp.1.2.2.1 hsp.1.2.2.2 hsp.2.2.2.2.2.1
    (by omega) (by omega) (by omega) hoffH
    (Or.inr (And.intro (by decide) (And.intro (by omega) hrFP)))
    (Or.inr (And.intro (by decide) (And.intro (by omega) hrF)))
  refine And.intro (And.intro hA.1 (And.intro hB.1 (And.intro hC.1 hD.1))) (fun x => ?_)
  have hevP := hprev.2 x
  have hevF : evalVSSDDAt v (matchingVSSDD (h + 1)).nodes x (b - 4) (offH + 2) =
      matchingFn (h + 1) (fun i => x (embSub i)) := by
    rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hevP.1
  have hevNF : evalVSSDDAt v (matchingVSSDD (h + 1)).nodes x (b - 3) (offH + 2) =
      !matchingFn (h + 1) (fun i => x (embSub i)) := by
    rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hevP.2.1
  have hevFP : evalVSSDDAt v (matchingVSSDD (h + 1)).nodes x (b - 2) (offH + 2) =
      matchingPrimeFn (h + 1) (fun i => x (embSub i)) := by
    rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hevP.2.2.1
  have hevNFP : evalVSSDDAt v (matchingVSSDD (h + 1)).nodes x (b - 1) (offH + 2) =
      !matchingPrimeFn (h + 1) (fun i => x (embSub i)) := by
    rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hevP.2.2.2
  have ha := hA.2 x; have hb' := hB.2 x; have hc := hC.2 x; have hd := hD.2 x
  rw [hevFP, evalVSSDDAt_const _ _ _ hsp.1.1] at ha
  rw [evalVSSDDAt_const _ _ _ hsp.1.1, hevF] at hb'
  rw [hevNFP, hevNF] at hc; rw [hevFP, hevF] at hd
  exact And.intro (by rw [ha]; simp) (And.intro (by rw [hb']; simp) (And.intro hc hd))

/-- `matchingVSSDD k` respects `matchingVtree k` and computes `matchingFn (k + 1)` exactly. -/
theorem matchingVSSDD_respects_and_eval (k : Nat) :
    IsVSSDDRespecting (matchingVtree k) (matchingVSSDD k) /\
    forall x : Fin (matchingVars (k + 1)) -> Bool,
      evalVSSDD (matchingVtree k) (matchingVSSDD k) x = matchingFn (k + 1) x := by
  have hfull := matchingVtree_isFull k
  have hwf := matchingVSSDD_wellFormed k
  cases k with
  | zero =>
    have h1 : (matchingVSSDD 0).nodes[1]? = some (.const true) := rfl
    have h2 : (matchingVSSDD 0).nodes[2]? = some (.lit true) := rfl
    have h3 : (matchingVSSDD 0).nodes[3]? = some (.lit false) := rfl
    have h4 : (matchingVSSDD 0).nodes[4]? =
        some (.decomp [VSSDDElem.mk 2 1 3 2, VSSDDElem.mk 3 1 1 0]) := rfl
    have hrootId : vtreeNodeAtId (matchingVtree 0) 1 =
        some (.node (.leaf (matchingTopLeft 0)) (.leaf (matchingTopRight 0))) := vtreeNodeAtId_one _
    have hrleaf : vtreeNodeAtId (matchingVtree 0) (1 + 2) = some (.leaf (matchingTopRight 0)) :=
      vtreeNodeAtId_right_of_leaf hrootId
    have hlitF : VSSDDRespectsAt (matchingVtree 0) (matchingVSSDD 0).nodes 3 (1 + 2) := by
      rw [VSSDDRespectsAt, h3]; exact Exists.intro (matchingTopRight 0) hrleaf
    have hF := leaf_decomp_respects_and_eval h2 h3 h4 (by decide) (by decide) (by decide) hrootId
      (Or.inr (And.intro (by decide) (And.intro (by simp [vtreeNodeCount]) hlitF)))
      (Or.inl (Exists.intro true h1))
    refine And.intro (And.intro hfull.1 (And.intro hwf hF.1)) (fun x => ?_)
    have hx := hF.2 x
    rw [evalVSSDDAt_lit _ _ _ h3 hrleaf, evalVSSDDAt_const _ _ _ h1] at hx
    unfold evalVSSDD; change evalVSSDDAt (matchingVtree 0) (matchingVSSDD 0).nodes x 4 1 = _
    rw [hx, matchingFn_one]
    cases x (matchingTopLeft 0) <;> cases x (matchingTopRight 0) <;> simp
  | succ h =>
    have hsp := matchingVSSDD_succ_nodes_spec h
    let b := 9 * h + 8
    let dR := matchingVars (h + 2)
    have hLcnt := (matchingHalf_nodeCount h).1
    have hRcnt := (matchingHalf_nodeCount h).2
    have h2m := two_le_matchingVars (j := h + 1) (by omega)
    have hms : matchingVars (h + 2) = 2 + matchingVars (h + 1) + matchingVars (h + 1) :=
      matchingVars_succ (h + 1)
    have hrootId : vtreeNodeAtId (matchingVtree (h + 1)) 1 =
        some (.node (matchingLeftHalf h) (matchingRightHalf h)) := vtreeNodeAtId_one _
    have hsubL : vtreeNodeAtId (matchingVtree (h + 1)) (1 + 1) = some (matchingLeftHalf h) :=
      vtreeNodeAtId_left_child hrootId
    have hsubR : vtreeNodeAtId (matchingVtree (h + 1)) (1 + dR) = some (matchingRightHalf h) := by
      have hrd := vtreeNodeAtId_right_child hrootId
      have heq : 1 + vtreeNodeCount (matchingLeftHalf h) = dR := by omega
      rw [heq] at hrd; exact hrd
    have hL := matchingVSSDD_succ_half_spec h (matchingLeftEmb_injective (h + 1)) hsubL
    have hR := matchingVSSDD_succ_half_spec h (matchingRightEmb_injective (h + 1)) hsubR
    have hsatA : exists x, evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x b (1 + 1) = true := by
      refine Exists.intro (Function.update (fun _ => false) (matchingTopLeft (h + 1)) true) ?_
      rw [(hL.2 _).1]
      have hyF : (fun i => Function.update (fun _ => false) (matchingTopLeft (h + 1)) true
          (matchingLeftEmb (h + 1) i)) = fun _ => false := by
        funext i
        have hne : Ne (matchingLeftEmb (h + 1) i) (matchingTopLeft (h + 1)) := by
          intro hq; have hv := congrArg Fin.val hq; simp [matchingLeftEmb, matchingTopLeft] at hv
        simp [Function.update_of_ne hne]
      rw [hyF, (matchingFn_all_false (h + 1)).2]; simp
    have hsatB : exists x,
        evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (b + 1) (1 + 1) = true := by
      refine Exists.intro (fun _ => false) ?_
      rw [(hL.2 _).2.1, (matchingFn_all_false (h + 1)).1]; rfl
    have hsatC : exists x,
        evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (b + 2) (1 + 1) = true := by
      let wY : Fin (matchingVars (h + 2)) -> Bool :=
        Function.update (Function.update (fun _ => false) (matchingTopLeft (h + 1)) true)
          (matchingLeftEmb (h + 1) (matchingTopLeft h)) true
      refine Exists.intro wY ?_
      rw [(hL.2 wY).2.2.1]
      have hne : Ne (matchingTopLeft (h + 1)) (matchingLeftEmb (h + 1) (matchingTopLeft h)) := by
        intro hq; have hv := congrArg Fin.val hq; simp [matchingTopLeft, matchingLeftEmb] at hv
      have hx0 : wY (matchingTopLeft (h + 1)) = true := by simp [wY, Function.update_of_ne hne]
      have hy0 : wY (matchingLeftEmb (h + 1) (matchingTopLeft h)) = true := by simp [wY]
      have hfp : matchingPrimeFn (h + 1) (fun i => wY (matchingLeftEmb (h + 1) i)) = false := by
        simp [matchingPrimeFn, hy0]
      rw [hx0, hfp]; rfl
    have hpart : IsVSSDDPartition (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes 1
        [VSSDDElem.mk b 1 (b + 1) dR, VSSDDElem.mk (b + 1) 1 (b + 3) dR, VSSDDElem.mk (b + 2) 1 0 0] := by
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he; simp at he; rcases he with rfl | rfl | rfl
        . exact hsatA
        . exact hsatB
        . exact hsatC
      . intro a1 a2 ha x hboth
        have ha1 : a1.val < 3 := by simp
        have ha2 : a2.val < 3 := by simp
        have hLx := hL.2 x
        rcases (by omega : (a1.val = 0 /\ a2.val = 1) \/ (a1.val = 0 /\ a2.val = 2) \/
            (a1.val = 1 /\ a2.val = 2)) with hv | hv | hv
        . have h1' : evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x b (1 + 1) = true := by
            simpa [hv.1] using hboth.1
          have h2' : evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (b + 1) (1 + 1) = true := by
            simpa [hv.2] using hboth.2
          rw [hLx.1] at h1'; rw [hLx.2.1] at h2'
          cases hx0 : x (matchingTopLeft (h + 1)) <;> simp [hx0] at h1' h2'
        . have h1' : evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x b (1 + 1) = true := by
            simpa [hv.1] using hboth.1
          have h2' : evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (b + 2) (1 + 1) = true := by
            simpa [hv.2] using hboth.2
          rw [hLx.1] at h1'; rw [hLx.2.2.1] at h2'
          cases hx0 : x (matchingTopLeft (h + 1)) <;> simp [hx0] at h1' h2'
          simp [h1'] at h2'
        . have h1' : evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (b + 1) (1 + 1) = true := by
            simpa [hv.1] using hboth.1
          have h2' : evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (b + 2) (1 + 1) = true := by
            simpa [hv.2] using hboth.2
          rw [hLx.2.1] at h1'; rw [hLx.2.2.1] at h2'
          cases hx0 : x (matchingTopLeft (h + 1)) <;> simp [hx0] at h1' h2'
          simp [h1'] at h2'
      . intro x
        have hLx := hL.2 x
        cases hx0 : x (matchingTopLeft (h + 1))
        . cases hf : matchingFn (h + 1) (fun i => x (matchingLeftEmb (h + 1) i))
          . exact Exists.intro (VSSDDElem.mk (b + 2) 1 0 0)
              (And.intro (by simp) (by dsimp only; rw [hLx.2.2.1, hx0, hf]; rfl))
          . exact Exists.intro (VSSDDElem.mk (b + 1) 1 (b + 3) dR)
              (And.intro (by simp) (by dsimp only; rw [hLx.2.1, hx0, hf]; rfl))
        . cases hfp : matchingPrimeFn (h + 1) (fun i => x (matchingLeftEmb (h + 1) i))
          . exact Exists.intro (VSSDDElem.mk (b + 2) 1 0 0)
              (And.intro (by simp) (by dsimp only; rw [hLx.2.2.1, hx0, hfp]; rfl))
          . exact Exists.intro (VSSDDElem.mk b 1 (b + 1) dR)
              (And.intro (by simp) (by dsimp only; rw [hLx.1, hx0, hfp]; rfl))
    have hresp : VSSDDRespectsAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes (b + 4) 1 := by
      rw [VSSDDRespectsAt, hsp.2.2.2.2.2.2.1]
      refine Exists.intro _ (Exists.intro _ (And.intro hrootId (And.intro ?_ hpart)))
      intro e he; simp at he; rcases he with rfl | rfl | rfl <;> dsimp only
      . exact Exists.intro (by omega) (Exists.intro (by omega)
          (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.1)))
            (Or.inr (And.intro (by omega) (And.intro (by omega) hR.1.2.1)))))
      . exact Exists.intro (by omega) (Exists.intro (by omega)
          (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.1)))
            (Or.inr (And.intro (by omega) (And.intro (by omega) hR.1.2.2.2)))))
      . exact Exists.intro (by omega) (Exists.intro (by omega)
          (And.intro (Or.inr (And.intro (Nat.le_refl 1) (And.intro (by omega) hL.1.2.2.1)))
            (Or.inl (Exists.intro false hsp.1.1))))
    refine And.intro (And.intro hfull.1 (And.intro hwf (by rw [hsp.2.1]; exact hresp))) (fun x => ?_)
    unfold evalVSSDD; rw [hsp.2.1]
    change evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (b + 4) 1 = _
    rw [evalVSSDDAt_decomp hsp.2.2.2.2.2.2.1 (hwf.2 _ _ hsp.2.2.2.2.2.2.1)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    have hLx := hL.2 x; have hRx := hR.2 x
    rw [hLx.1, hLx.2.1, hLx.2.2.1, hRx.2.1, hRx.2.2.2, evalVSSDDAt_const _ _ _ hsp.1.1]
    rw [matchingFn_succ_eq (h + 1)]
    cases x (matchingTopLeft (h + 1)) <;> cases x (matchingTopRight (h + 1)) <;>
      cases matchingFn (h + 1) (fun i => x (matchingLeftEmb (h + 1) i)) <;>
      cases matchingPrimeFn (h + 1) (fun i => x (matchingLeftEmb (h + 1) i)) <;>
      cases matchingFn (h + 1) (fun i => x (matchingRightEmb (h + 1) i)) <;>
      cases matchingPrimeFn (h + 1) (fun i => x (matchingRightEmb (h + 1) i)) <;>
      simp

/-- Canonical structural level of vertex `idx` in `matchingVSSDD k`. -/
private def matchingNodeLevel (k idx : Nat) : Option (Prod Nat Bool) :=
  if idx < 4 then none
  else if 0 < k /\ idx = (matchingVSSDD k).root then some (Prod.mk k false)
  else
    let q := (idx - 4) / 9
    let rem := (idx - 4) % 9
    if rem < 4 then some (Prod.mk q false)
    else some (Prod.mk (q + 1) true)

/-- Helper computing `matchingNodeLevel (h + 1)` on full-level and half-level indices. -/
private theorem matchingNodeLevel_succ_full (h q t : Nat) (_hq : q <= h) (ht : t < 4) :
    matchingNodeLevel (h + 1) (9 * q + 4 + t) = some (Prod.mk q false) := by
  have hrt := (matchingVSSDD_succ_nodes_spec h).2.1
  unfold matchingNodeLevel
  have h4 : Not (9 * q + 4 + t < 4) := by omega
  have hnr : Ne (9 * q + 4 + t) (matchingVSSDD (h + 1)).root := by rw [hrt]; omega
  have hdiv : (9 * q + 4 + t - 4) / 9 = q := by omega
  have hmod : (9 * q + 4 + t - 4) % 9 < 4 := by omega
  simp [h4, hnr, hdiv, hmod]

/-- Helper computing `matchingNodeLevel (h + 1)` on half-level indices. -/
private theorem matchingNodeLevel_succ_half (h q t : Nat) (hqt : q < h /\ t < 5 \/ q = h /\ t < 4) :
    matchingNodeLevel (h + 1) (9 * q + 8 + t) = some (Prod.mk (q + 1) true) := by
  have hrt := (matchingVSSDD_succ_nodes_spec h).2.1
  unfold matchingNodeLevel
  have h4 : Not (9 * q + 8 + t < 4) := by omega
  have hnr : Ne (9 * q + 8 + t) (matchingVSSDD (h + 1)).root := by
    rw [hrt]; rcases hqt with h' | h' <;> (have _ := h'.1; have _ := h'.2; omega)
  have hdiv : (9 * q + 8 + t - 4) / 9 = q := by
    rcases hqt with h' | h' <;> (have _ := h'.1; have _ := h'.2; omega)
  have hmod : Not ((9 * q + 8 + t - 4) % 9 < 4) := by
    rcases hqt with h' | h' <;> (have _ := h'.1; have _ := h'.2; omega)
  simp [h4, hnr, hdiv, hmod]

/-- Helper: unified node-decomposition lookup for `matchingVSSDD (h + 1)`. -/
private theorem matchingVSSDD_succ_getElem_decomp (h idx : Nat) (elems : List VSSDDElem)
    (hnd : (matchingVSSDD (h + 1)).nodes[idx]? = some (.decomp elems)) :
    (matchingNodeLevel (h + 1) idx = some (Prod.mk 0 false) /\
      (elems = [VSSDDElem.mk 2 1 3 2, VSSDDElem.mk 3 1 1 0] \/
       elems = [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0] \/
       elems = [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 3 2] \/
       elems = [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 2 2])) \/
    (exists r, r <= h /\ matchingNodeLevel (h + 1) idx = some (Prod.mk (r + 1) false) /\
      let b := 9 * r + 8
      let dR := matchingVars (r + 2)
      (elems = [VSSDDElem.mk b 1 (b + 1) dR, VSSDDElem.mk (b + 1) 1 (b + 3) dR, VSSDDElem.mk (b + 2) 1 0 0] \/
       (r < h /\
         (elems = [VSSDDElem.mk b 1 (b + 4) dR, VSSDDElem.mk (b + 1) 1 (b + 2) dR, VSSDDElem.mk (b + 2) 1 1 0] \/
          elems = [VSSDDElem.mk (b + 1) 1 (b + 1) dR, VSSDDElem.mk (b + 4) 1 0 0] \/
          elems = [VSSDDElem.mk (b + 1) 1 (b + 4) dR, VSSDDElem.mk (b + 4) 1 1 0])))) \/
    (exists r, r <= h /\ matchingNodeLevel (h + 1) idx = some (Prod.mk (r + 1) true) /\
      let p := 9 * r + 4
      (elems = [VSSDDElem.mk 2 1 (p + 2) 2, VSSDDElem.mk 3 1 0 0] \/
       elems = [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 p 2] \/
       elems = [VSSDDElem.mk 2 1 (p + 3) 2, VSSDDElem.mk 3 1 (p + 1) 2] \/
       elems = [VSSDDElem.mk 2 1 (p + 2) 2, VSSDDElem.mk 3 1 p 2] \/
       (r < h /\ elems = [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 (p + 1) 2]))) := by
  have hsp := matchingVSSDD_succ_nodes_spec h
  let b := 9 * h + 8
  have hlen : (matchingVSSDD (h + 1)).nodes.length = b + 5 := by
    have := matchingVSSDD_nodeCount.2 h; unfold VSSDD.nodeCount at this; omega
  have hlt5 : idx < b + 5 := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
  by_cases hltB : idx < b
  . rw [hsp.2.2.2.2.2.2.2 idx hltB] at hnd
    have hd := matchingBuildLevels_getElem_decomp h idx elems hnd
    let q := (idx - 4) / 9
    let rem := (idx - 4) % 9
    have hidxQ : idx = 9 * q + 4 + rem := by omega
    rcases hd.2.2 with h0 | h1 | h2
    . have hq0 : q = 0 := h0.1
      have hml : matchingNodeLevel (h + 1) idx = some (Prod.mk 0 false) := by
        rw [hidxQ, hq0]; exact matchingNodeLevel_succ_full h 0 rem (Nat.zero_le h)
          (by rcases h0.2 with h' | h' | h' | h' <;> omega)
      refine Or.inl (And.intro hml ?_)
      rcases h0.2 with h' | h' | h' | h'
      . exact Or.inl h'.2
      . exact Or.inr (Or.inl h'.2)
      . exact Or.inr (Or.inr (Or.inl h'.2))
      . exact Or.inr (Or.inr (Or.inr h'.2))
    . have hq1 := h1.1; have hqh := h1.2.1
      let r := q - 1
      have hqEq : q = r + 1 := by omega
      have hml : matchingNodeLevel (h + 1) idx = some (Prod.mk (r + 1) false) := by
        rw [hidxQ, hqEq]; exact matchingNodeLevel_succ_full h (r + 1) rem (by omega)
          (by rcases h1.2.2 with h' | h' | h' | h' <;> omega)
      refine Or.inr (Or.inl (Exists.intro r (And.intro (by omega) (And.intro hml ?_))))
      have hdEq : matchingVars ((idx - 4) / 9 + 1) = matchingVars (r + 2) := by
        change matchingVars (q + 1) = matchingVars (r + 2); rw [hqEq]
      rcases h1.2.2 with h' | h' | h' | h'
      . have h'' := h'.2; rw [hdEq] at h''; exact Or.inl h''
      . have h'' := h'.2; rw [hdEq] at h''; exact Or.inr (And.intro (by omega) (Or.inl h''))
      . have h'' := h'.2; rw [hdEq] at h''; exact Or.inr (And.intro (by omega) (Or.inr (Or.inl h'')))
      . have h'' := h'.2; rw [hdEq] at h''; exact Or.inr (And.intro (by omega) (Or.inr (Or.inr h'')))
    . have hqh := h2.1
      have hremGe : 4 <= rem /\ rem < 9 := by rcases h2.2 with h' | h' | h' | h' | h' <;> omega
      have hml : matchingNodeLevel (h + 1) idx = some (Prod.mk (q + 1) true) := by
        have hidxH : idx = 9 * q + 8 + (rem - 4) := by omega
        rw [hidxH]; exact matchingNodeLevel_succ_half h q (rem - 4) (Or.inl (And.intro hqh (by omega)))
      refine Or.inr (Or.inr (Exists.intro q (And.intro (by omega) (And.intro hml ?_))))
      rcases h2.2 with h' | h' | h' | h' | h'
      . exact Or.inl h'.2
      . exact Or.inr (Or.inl h'.2)
      . exact Or.inr (Or.inr (Or.inl h'.2))
      . exact Or.inr (Or.inr (Or.inr (Or.inl h'.2)))
      . exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro hqh h'.2))))
  . rcases (by omega : idx = b \/ idx = b + 1 \/ idx = b + 2 \/ idx = b + 3 \/ idx = b + 4) with
      rfl | rfl | rfl | rfl | rfl
    . rw [hsp.2.2.1] at hnd; simp at hnd; subst hnd
      exact Or.inr (Or.inr (Exists.intro h (And.intro (Nat.le_refl h)
        (And.intro (matchingNodeLevel_succ_half h h 0 (Or.inr (And.intro rfl (by decide))))
          (Or.inl (by simp))))))
    . rw [hsp.2.2.2.1] at hnd; simp at hnd; subst hnd
      exact Or.inr (Or.inr (Exists.intro h (And.intro (Nat.le_refl h)
        (And.intro (matchingNodeLevel_succ_half h h 1 (Or.inr (And.intro rfl (by decide))))
          (Or.inr (Or.inl (by simp)))))))
    . rw [hsp.2.2.2.2.1] at hnd; simp at hnd; subst hnd
      exact Or.inr (Or.inr (Exists.intro h (And.intro (Nat.le_refl h)
        (And.intro (matchingNodeLevel_succ_half h h 2 (Or.inr (And.intro rfl (by decide))))
          (Or.inr (Or.inr (Or.inl (by simp))))))))
    . rw [hsp.2.2.2.2.2.1] at hnd; simp at hnd; subst hnd
      exact Or.inr (Or.inr (Exists.intro h (And.intro (Nat.le_refl h)
        (And.intro (matchingNodeLevel_succ_half h h 3 (Or.inr (And.intro rfl (by decide))))
          (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))))))
    . rw [hsp.2.2.2.2.2.2.1] at hnd; simp at hnd; subst hnd
      have hml : matchingNodeLevel (h + 1) (b + 4) = some (Prod.mk (h + 1) false) := by
        unfold matchingNodeLevel
        have hrt : b + 4 = (matchingVSSDD (h + 1)).root := hsp.2.1.symm
        have h4 : Not ((matchingVSSDD (h + 1)).root < 4) := by omega
        simp [hrt, h4]
      exact Or.inr (Or.inl (Exists.intro h (And.intro (Nat.le_refl h) (And.intro hml (Or.inl rfl)))))

/-- Helper: every reachable `(idx, off)` in `matchingVSSDD k` sits at a subtree of the exact
canonical shape determined solely by `idx`. -/
private theorem matchingVSSDD_reachable_shape (k : Nat) :
    forall (idx off : Nat),
      ReachableAt (matchingVSSDD k) idx off ->
      IsNonConstNode (matchingVSSDD k).nodes idx ->
      (idx = 2 \/ idx = 3 \/ 4 <= idx) /\
      (idx = 2 \/ idx = 3 -> exists var, vtreeNodeAtId (matchingVtree k) off = some (.leaf var)) /\
      (forall r, matchingNodeLevel k idx = some (Prod.mk r false) ->
        r <= k /\ exists emb : Fin (matchingVars (r + 1)) -> Fin (matchingVars (k + 1)),
          Function.Injective emb /\
          vtreeNodeAtId (matchingVtree k) off = some (vtreeMap emb (matchingVtree r))) /\
      (forall r, matchingNodeLevel k idx = some (Prod.mk (r + 1) true) ->
        r + 1 <= k /\ exists (vTop : Fin (matchingVars (k + 1)))
          (embSub : Fin (matchingVars (r + 1)) -> Fin (matchingVars (k + 1))),
          Function.Injective embSub /\
          vtreeNodeAtId (matchingVtree k) off =
            some (.node (.leaf vTop) (vtreeMap embSub (matchingVtree r)))) := by
  have hbaseK : (matchingVSSDD k).nodes[0]? = some (.const false) /\
      (matchingVSSDD k).nodes[1]? = some (.const true) /\
      (matchingVSSDD k).nodes[2]? = some (.lit true) /\
      (matchingVSSDD k).nodes[3]? = some (.lit false) := by
    cases k with
    | zero => exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
    | succ h => exact (matchingVSSDD_succ_nodes_spec h).1
  have hNot01 : forall idx, IsNonConstNode (matchingVSSDD k).nodes idx ->
      idx = 2 \/ idx = 3 \/ 4 <= idx := fun idx hnc => by
    have hne0 : Ne idx 0 := fun h => by subst h; exact hnc false hbaseK.1
    have hne1 : Ne idx 1 := fun h => by subst h; exact hnc true hbaseK.2.1
    omega
  have hStep : forall (idx off : Nat) (elems : List VSSDDElem) (e : VSSDDElem),
      (forall r, matchingNodeLevel k idx = some (Prod.mk r false) ->
        r <= k /\ exists emb : Fin (matchingVars (r + 1)) -> Fin (matchingVars (k + 1)),
          Function.Injective emb /\
          vtreeNodeAtId (matchingVtree k) off = some (vtreeMap emb (matchingVtree r))) ->
      (forall r, matchingNodeLevel k idx = some (Prod.mk (r + 1) true) ->
        r + 1 <= k /\ exists (vTop : Fin (matchingVars (k + 1)))
          (embSub : Fin (matchingVars (r + 1)) -> Fin (matchingVars (k + 1))),
          Function.Injective embSub /\
          vtreeNodeAtId (matchingVtree k) off =
            some (.node (.leaf vTop) (vtreeMap embSub (matchingVtree r)))) ->
      (matchingVSSDD k).nodes[idx]? = some (.decomp elems) ->
      Membership.mem elems e ->
      forall (c d : Nat), (c = e.prime /\ d = e.primeDelta) \/ (c = e.sub /\ d = e.subDelta) ->
      IsNonConstNode (matchingVSSDD k).nodes c ->
      (c = 2 \/ c = 3 -> exists var, vtreeNodeAtId (matchingVtree k) (off + d) = some (.leaf var)) /\
      (forall r, matchingNodeLevel k c = some (Prod.mk r false) ->
        r <= k /\ exists emb : Fin (matchingVars (r + 1)) -> Fin (matchingVars (k + 1)),
          Function.Injective emb /\
          vtreeNodeAtId (matchingVtree k) (off + d) = some (vtreeMap emb (matchingVtree r))) /\
      (forall r, matchingNodeLevel k c = some (Prod.mk (r + 1) true) ->
        r + 1 <= k /\ exists (vTop : Fin (matchingVars (k + 1)))
          (embSub : Fin (matchingVars (r + 1)) -> Fin (matchingVars (k + 1))),
          Function.Injective embSub /\
          vtreeNodeAtId (matchingVtree k) (off + d) =
            some (.node (.leaf vTop) (vtreeMap embSub (matchingVtree r)))) := by
    intro idx off elems e ihF ihH hnd he c d hcd hncC
    have hne0C : Ne c 0 := fun h => by subst h; exact hncC false hbaseK.1
    have hne1C : Ne c 1 := fun h => by subst h; exact hncC true hbaseK.2.1
    -- Helper closing leaf step `d = 1` or `d = 2`.
    let GoalOf : Nat -> Nat -> Prop := fun c' d' =>
      (c' = 2 \/ c' = 3 -> exists var, vtreeNodeAtId (matchingVtree k) (off + d') = some (.leaf var)) /\
      (forall r, matchingNodeLevel k c' = some (Prod.mk r false) ->
        r <= k /\ exists emb : Fin (matchingVars (r + 1)) -> Fin (matchingVars (k + 1)),
          Function.Injective emb /\
          vtreeNodeAtId (matchingVtree k) (off + d') = some (vtreeMap emb (matchingVtree r))) /\
      (forall r, matchingNodeLevel k c' = some (Prod.mk (r + 1) true) ->
        r + 1 <= k /\ exists (vTop : Fin (matchingVars (k + 1)))
          (embSub : Fin (matchingVars (r + 1)) -> Fin (matchingVars (k + 1))),
          Function.Injective embSub /\
          vtreeNodeAtId (matchingVtree k) (off + d') =
            some (.node (.leaf vTop) (vtreeMap embSub (matchingVtree r))))
    have hLeaf1 : forall (vTop : Fin (matchingVars (k + 1))) (rT : Vtree (matchingVars (k + 1))),
        (c = 2 \/ c = 3) -> d = 1 ->
        vtreeNodeAtId (matchingVtree k) off = some (.node (.leaf vTop) rT) -> GoalOf c d := by
      intro vTop rT hc23 hd1 hoff'
      have hld := vtreeNodeAtId_left_child hoff'
      have hmlN : matchingNodeLevel k c = none := by unfold matchingNodeLevel; rcases hc23 with rfl | rfl <;> simp
      exact And.intro (fun _ => Exists.intro vTop (by rw [hd1]; exact hld))
        (And.intro (fun r hr => by rw [hmlN] at hr; cases hr) (fun r hr => by rw [hmlN] at hr; cases hr))
    have hLeaf2 : forall (v0 v1 : Fin (matchingVars (k + 1))),
        (c = 2 \/ c = 3) -> d = 2 ->
        vtreeNodeAtId (matchingVtree k) off = some (.node (.leaf v0) (.leaf v1)) -> GoalOf c d := by
      intro v0 v1 hc23 hd2 hoff'
      have hrd' := vtreeNodeAtId_right_of_leaf hoff'
      have hmlN : matchingNodeLevel k c = none := by unfold matchingNodeLevel; rcases hc23 with rfl | rfl <;> simp
      exact And.intro (fun _ => Exists.intro v1 (by rw [hd2]; exact hrd'))
        (And.intro (fun r hr => by rw [hmlN] at hr; cases hr) (fun r hr => by rw [hmlN] at hr; cases hr))
    cases k with
    | zero =>
      have hidx4 : idx = 4 := by
        have hlt : idx < 5 := by
          by_contra hge; have hl : (matchingVSSDD 0).nodes.length = 5 := rfl
          rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
        match idx with
        | 0 | 1 | 2 | 3 => simp [matchingVSSDD, matchingBaseNodes] at hnd
        | 4 => rfl
        | _ + 5 => omega
      subst hidx4; simp [matchingVSSDD, matchingBaseNodes] at hnd; subst hnd
      cases (ihF 0 rfl).2 with | intro emb hemb =>
      have hoff0 : vtreeNodeAtId (matchingVtree 0) off =
          some (.node (.leaf (emb (matchingTopLeft 0))) (.leaf (emb (matchingTopRight 0)))) := hemb.2
      simp at he; rcases he with rfl | rfl <;> rcases hcd with hcd' | hcd' <;>
        (have hc := hcd'.1; have hd := hcd'.2; subst hc; subst hd)
      . exact hLeaf1 _ _ (Or.inl rfl) rfl hoff0
      . exact hLeaf2 _ _ (Or.inr rfl) rfl hoff0
      . exact hLeaf1 _ _ (Or.inr rfl) rfl hoff0
      . exact absurd rfl hne1C
    | succ h =>
      have hHalfDown : forall (r : Nat) (hrle : r <= h) (vTop : Fin (matchingVars (h + 2)))
          (embSub : Fin (matchingVars (r + 1)) -> Fin (matchingVars (h + 2))),
          Function.Injective embSub ->
          vtreeNodeAtId (matchingVtree (h + 1)) off =
            some (.node (.leaf vTop) (vtreeMap embSub (matchingVtree r))) ->
          matchingNodeLevel (h + 1) c = some (Prod.mk r false) -> d = 2 -> GoalOf c d := by
        intro r hrle vTop embSub hembS hoff' hmlC hd2
        have hlt4 : Not (c = 2 \/ c = 3) := fun h23 => by
          unfold matchingNodeLevel at hmlC; rcases h23 with rfl | rfl <;> simp at hmlC
        have hrd' := vtreeNodeAtId_right_of_leaf hoff'
        refine And.intro (fun h23 => absurd h23 hlt4) (And.intro ?_ (fun r' hr' => by rw [hmlC] at hr'; cases hr'))
        intro r' hr'; rw [hmlC] at hr'; simp at hr'; subst hr'
        exact And.intro (by omega) (Exists.intro embSub (And.intro hembS (by rw [hd2]; exact hrd')))
      have hFullDown : forall (r : Nat) (hrle : r <= h)
          (emb : Fin (matchingVars (r + 2)) -> Fin (matchingVars (h + 2))),
          Function.Injective emb ->
          vtreeNodeAtId (matchingVtree (h + 1)) off = some (vtreeMap emb (matchingVtree (r + 1))) ->
          matchingNodeLevel (h + 1) c = some (Prod.mk (r + 1) true) ->
          (d = 1 \/ d = matchingVars (r + 2)) -> GoalOf c d := by
        intro r hrle emb hemb hoff' hmlC hdLR
        have hlt4 : Not (c = 2 \/ c = 3) := fun h23 => by
          unfold matchingNodeLevel at hmlC; rcases h23 with rfl | rfl <;> simp at hmlC
        have hLcnt := (matchingHalf_nodeCount r).1
        have h2m := two_le_matchingVars (j := r + 1) (by omega)
        have hms : matchingVars (r + 2) = 2 + matchingVars (r + 1) + matchingVars (r + 1) :=
          matchingVars_succ (r + 1)
        have hoffN : vtreeNodeAtId (matchingVtree (h + 1)) off =
            some (.node (vtreeMap emb (matchingLeftHalf r)) (vtreeMap emb (matchingRightHalf r))) := hoff'
        refine And.intro (fun h23 => absurd h23 hlt4)
          (And.intro (fun r' hr' => by rw [hmlC] at hr'; cases hr') ?_)
        intro r' hr'; rw [hmlC] at hr'; simp at hr'; subst hr'
        refine And.intro (by omega) ?_
        rcases hdLR with rfl | rfl
        . have hld := vtreeNodeAtId_left_child hoffN
          refine Exists.intro (emb (matchingTopLeft (r + 1)))
            (Exists.intro (fun i => emb (matchingLeftEmb (r + 1) i))
              (And.intro (hemb.comp (matchingLeftEmb_injective (r + 1))) ?_))
          simpa [matchingLeftHalf, vtreeMap, vtreeMap_comp] using hld
        . have hrd := vtreeNodeAtId_right_child hoffN
          have heq : 1 + vtreeNodeCount (vtreeMap emb (matchingLeftHalf r)) = matchingVars (r + 2) := by
            rw [vtreeNodeCount_vtreeMap, hLcnt]; omega
          rw [heq] at hrd
          refine Exists.intro (emb (matchingTopRight (r + 1)))
            (Exists.intro (fun i => emb (matchingRightEmb (r + 1) i))
              (And.intro (hemb.comp (matchingRightEmb_injective (r + 1))) ?_))
          simpa [matchingRightHalf, vtreeMap, vtreeMap_comp] using hrd
      rcases matchingVSSDD_succ_getElem_decomp h idx elems hnd with h0 | hF | hH
      . cases (ihF 0 h0.1).2 with | intro emb hemb =>
        have hoff0 : vtreeNodeAtId (matchingVtree (h + 1)) off =
            some (.node (.leaf (emb (matchingTopLeft 0))) (.leaf (emb (matchingTopRight 0)))) := hemb.2
        rcases h0.2 with rfl | rfl | rfl | rfl <;>
          (simp at he; rcases he with rfl | rfl <;> rcases hcd with hcd' | hcd' <;>
            (have hc := hcd'.1; have hd := hcd'.2; subst hc; subst hd))
        all_goals
          first
          | exact absurd rfl hne0C
          | exact absurd rfl hne1C
          | exact hLeaf1 _ _ (Or.inl rfl) rfl hoff0
          | exact hLeaf1 _ _ (Or.inr rfl) rfl hoff0
          | exact hLeaf2 _ _ (Or.inl rfl) rfl hoff0
          | exact hLeaf2 _ _ (Or.inr rfl) rfl hoff0
      . cases hF with | intro r hr =>
        cases (ihF (r + 1) hr.2.1).2 with | intro emb hemb =>
        have hqt4 : forall t, t < 4 -> r < h /\ t < 5 \/ r = h /\ t < 4 := fun t ht => by
          by_cases hrh : r < h
          . exact Or.inl (And.intro hrh (by omega))
          . exact Or.inr (And.intro (by omega) ht)
        have hFD := hFullDown r hr.1 emb hemb.1 hemb.2
        rcases hr.2.2 with rfl | hltH
        . simp at he; rcases he with rfl | rfl | rfl <;> rcases hcd with hcd' | hcd' <;>
            (have hc := hcd'.1; have hd := hcd'.2; subst hc; subst hd)
          . exact hFD (matchingNodeLevel_succ_half h r 0 (hqt4 0 (by decide))) (Or.inl rfl)
          . exact hFD (matchingNodeLevel_succ_half h r 1 (hqt4 1 (by decide))) (Or.inr rfl)
          . exact hFD (matchingNodeLevel_succ_half h r 1 (hqt4 1 (by decide))) (Or.inl rfl)
          . exact hFD (matchingNodeLevel_succ_half h r 3 (hqt4 3 (by decide))) (Or.inr rfl)
          . exact hFD (matchingNodeLevel_succ_half h r 2 (hqt4 2 (by decide))) (Or.inl rfl)
          . exact absurd rfl hne0C
        . have hqt5 : forall t, t < 5 -> r < h /\ t < 5 \/ r = h /\ t < 4 := fun t ht => Or.inl (And.intro hltH.1 ht)
          rcases hltH.2 with rfl | rfl | rfl
          . simp at he; rcases he with rfl | rfl | rfl <;> rcases hcd with hcd' | hcd' <;>
              (have hc := hcd'.1; have hd := hcd'.2; subst hc; subst hd)
            . exact hFD (matchingNodeLevel_succ_half h r 0 (hqt5 0 (by decide))) (Or.inl rfl)
            . exact hFD (matchingNodeLevel_succ_half h r 4 (hqt5 4 (by decide))) (Or.inr rfl)
            . exact hFD (matchingNodeLevel_succ_half h r 1 (hqt5 1 (by decide))) (Or.inl rfl)
            . exact hFD (matchingNodeLevel_succ_half h r 2 (hqt5 2 (by decide))) (Or.inr rfl)
            . exact hFD (matchingNodeLevel_succ_half h r 2 (hqt5 2 (by decide))) (Or.inl rfl)
            . exact absurd rfl hne1C
          . simp at he; rcases he with rfl | rfl <;> rcases hcd with hcd' | hcd' <;>
              (have hc := hcd'.1; have hd := hcd'.2; subst hc; subst hd)
            . exact hFD (matchingNodeLevel_succ_half h r 1 (hqt5 1 (by decide))) (Or.inl rfl)
            . exact hFD (matchingNodeLevel_succ_half h r 1 (hqt5 1 (by decide))) (Or.inr rfl)
            . exact hFD (matchingNodeLevel_succ_half h r 4 (hqt5 4 (by decide))) (Or.inl rfl)
            . exact absurd rfl hne0C
          . simp at he; rcases he with rfl | rfl <;> rcases hcd with hcd' | hcd' <;>
              (have hc := hcd'.1; have hd := hcd'.2; subst hc; subst hd)
            . exact hFD (matchingNodeLevel_succ_half h r 1 (hqt5 1 (by decide))) (Or.inl rfl)
            . exact hFD (matchingNodeLevel_succ_half h r 4 (hqt5 4 (by decide))) (Or.inr rfl)
            . exact hFD (matchingNodeLevel_succ_half h r 4 (hqt5 4 (by decide))) (Or.inl rfl)
            . exact absurd rfl hne1C
      . cases hH with | intro r hr =>
        cases (ihH r hr.2.1).2 with | intro vTop hv => cases hv with | intro embSub hembS =>
        have hEls : elems = [VSSDDElem.mk 2 1 (9 * r + 4 + 2) 2, VSSDDElem.mk 3 1 0 0] \/
            elems = [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 (9 * r + 4) 2] \/
            elems = [VSSDDElem.mk 2 1 (9 * r + 4 + 3) 2, VSSDDElem.mk 3 1 (9 * r + 4 + 1) 2] \/
            elems = [VSSDDElem.mk 2 1 (9 * r + 4 + 2) 2, VSSDDElem.mk 3 1 (9 * r + 4) 2] \/
            elems = [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 (9 * r + 4 + 1) 2] := by
          rcases hr.2.2 with h1 | h2 | h3 | h4 | h5
          . exact Or.inl h1
          . exact Or.inr (Or.inl h2)
          . exact Or.inr (Or.inr (Or.inl h3))
          . exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          . exact Or.inr (Or.inr (Or.inr (Or.inr h5.2)))
        rcases hEls with rfl | rfl | rfl | rfl | rfl <;>
          (simp at he; rcases he with rfl | rfl <;> rcases hcd with hcd' | hcd' <;>
            (have hc := hcd'.1; have hd := hcd'.2; subst hc; subst hd))
        all_goals
          first
          | exact absurd rfl hne0C
          | exact absurd rfl hne1C
          | exact hLeaf1 _ _ (Or.inl rfl) rfl hembS.2
          | exact hLeaf1 _ _ (Or.inr rfl) rfl hembS.2
          | exact hHalfDown r hr.1 vTop embSub hembS.1 hembS.2 (matchingNodeLevel_succ_full h r 0 hr.1 (by decide)) rfl
          | exact hHalfDown r hr.1 vTop embSub hembS.1 hembS.2 (matchingNodeLevel_succ_full h r 1 hr.1 (by decide)) rfl
          | exact hHalfDown r hr.1 vTop embSub hembS.1 hembS.2 (matchingNodeLevel_succ_full h r 2 hr.1 (by decide)) rfl
          | exact hHalfDown r hr.1 vTop embSub hembS.1 hembS.2 (matchingNodeLevel_succ_full h r 3 hr.1 (by decide)) rfl
  intro idx off hr hnc
  induction hr with
  | root =>
    refine And.intro (hNot01 _ hnc) ?_
    cases k with
    | zero =>
      refine And.intro (fun h => by simp [matchingVSSDD] at h) (And.intro ?_ ?_)
      . intro r hr0; simp [matchingVSSDD, matchingNodeLevel] at hr0; subst hr0
        refine And.intro (Nat.le_refl 0) (Exists.intro id (And.intro Function.injective_id ?_))
        rw [vtreeMap_id]; exact vtreeNodeAtId_one _
      . intro r hr1; simp [matchingVSSDD, matchingNodeLevel] at hr1
    | succ h =>
      have hrt := (matchingVSSDD_succ_nodes_spec h).2.1
      have hml : matchingNodeLevel (h + 1) (matchingVSSDD (h + 1)).root = some (Prod.mk (h + 1) false) := by
        unfold matchingNodeLevel
        have h4 : Not ((matchingVSSDD (h + 1)).root < 4) := by rw [hrt]; omega
        simp [h4]
      refine And.intro (fun h23 => by rw [hrt] at h23; omega) (And.intro ?_ ?_)
      . intro r hr0; rw [hml] at hr0; simp at hr0; subst hr0
        refine And.intro (Nat.le_refl _) (Exists.intro id (And.intro Function.injective_id ?_))
        rw [vtreeMap_id]; exact vtreeNodeAtId_one _
      . intro r hr1; rw [hml] at hr1; cases hr1
  | @prime idx' off' elems' e' _ hnd' he' hnc' ih =>
    have hih := ih (fun b hb => by rw [hnd'] at hb; cases hb)
    exact And.intro (hNot01 _ hnc')
      (hStep idx' off' elems' e' hih.2.2.1 hih.2.2.2 hnd' he' e'.prime e'.primeDelta (Or.inl (And.intro rfl rfl)) hnc')
  | @sub idx' off' elems' e' _ hnd' he' hnc' ih =>
    have hih := ih (fun b hb => by rw [hnd'] at hb; cases hb)
    exact And.intro (hNot01 _ hnc')
      (hStep idx' off' elems' e' hih.2.2.1 hih.2.2.2 hnd' he' e'.sub e'.subDelta (Or.inr (And.intro rfl rfl)) hnc')

/-- `matchingVSSDD k` satisfies the **Identical Vtree Rule** (`IdenticalVtreeRule`) on `matchingVtree k`. -/
theorem matchingVSSDD_identicalVtreeRule (k : Nat) :
    IdenticalVtreeRule (matchingVtree k) (matchingVSSDD k) := by
  intro idx k1 k2 hr1 hr2 hnc
  have hs1 := matchingVSSDD_reachable_shape k idx k1 hr1 hnc
  have hs2 := matchingVSSDD_reachable_shape k idx k2 hr2 hnc
  rcases hs1.1 with h2 | h3 | h4
  . cases hs1.2.1 (Or.inl h2) with | intro v1 hv1 =>
    cases hs2.2.1 (Or.inl h2) with | intro v2 hv2 =>
    exact Exists.intro (.leaf v1) (Exists.intro (.leaf v2) (And.intro hv1 (And.intro hv2 rfl)))
  . cases hs1.2.1 (Or.inr h3) with | intro v1 hv1 =>
    cases hs2.2.1 (Or.inr h3) with | intro v2 hv2 =>
    exact Exists.intro (.leaf v1) (Exists.intro (.leaf v2) (And.intro hv1 (And.intro hv2 rfl)))
  . cases hml : matchingNodeLevel k idx with
    | none =>
      unfold matchingNodeLevel at hml
      have hnot4 : Not (idx < 4) := by omega
      simp only [hnot4, ite_false] at hml
      by_cases hrt : 0 < k /\ idx = (matchingVSSDD k).root
      . simp [hrt] at hml
      . simp only [hrt, ite_false] at hml
        by_cases hrem : (idx - 4) % 9 < 4 <;> simp [hrem] at hml
    | some p =>
      cases p with | mk r isHalf =>
      cases isHalf
      . cases (hs1.2.2.1 r hml).2 with | intro e1 he1 =>
        cases (hs2.2.2.1 r hml).2 with | intro e2 he2 =>
        exact Exists.intro _ (Exists.intro _ (And.intro he1.2 (And.intro he2.2 (vtreeIsIso_vtreeMap e1 e2 _))))
      . cases r with
        | zero =>
          unfold matchingNodeLevel at hml
          have hnot4 : Not (idx < 4) := by omega
          simp only [hnot4, ite_false] at hml
          by_cases hrt : 0 < k /\ idx = (matchingVSSDD k).root
          . simp [hrt] at hml
          . simp only [hrt, ite_false] at hml
            by_cases hrem : (idx - 4) % 9 < 4 <;> simp [hrem] at hml
        | succ r' =>
          cases (hs1.2.2.2 r' hml).2 with | intro vT1 hv1 => cases hv1 with | intro e1 he1 =>
          cases (hs2.2.2.2 r' hml).2 with | intro vT2 hv2 => cases hv2 with | intro e2 he2 =>
          refine Exists.intro _ (Exists.intro _ (And.intro he1.2 (And.intro he2.2 ?_)))
          simp [vtreeIsIso, vtreeIsIso_vtreeMap]

/-- Helper: distinguishing and non-constancy witnesses for `matchingFn` and `matchingPrimeFn` on
any injective embedding `emb : Fin (matchingVars (r + 1)) -> Fin n`. -/
private theorem matchingFn_three_witnesses (r : Nat) {n : Nat}
    {emb : Fin (matchingVars (r + 1)) -> Fin n} (hemb : Function.Injective emb) :
    exists x0 x1 x2 : Fin n -> Bool,
      (matchingFn (r + 1) (fun i => x0 (emb i)) = true /\
       matchingPrimeFn (r + 1) (fun i => x0 (emb i)) = true) /\
      (matchingFn (r + 1) (fun i => x1 (emb i)) = true /\
       matchingPrimeFn (r + 1) (fun i => x1 (emb i)) = false) /\
      (matchingFn (r + 1) (fun i => x2 (emb i)) = false /\
       matchingPrimeFn (r + 1) (fun i => x2 (emb i)) = false) := by
  cases exists_extend_assign hemb (fun _ => false) with | intro x0 hx0 =>
  cases exists_extend_assign hemb (Function.update (fun _ => false) (matchingTopLeft r) true) with
  | intro x1 hx1 =>
  cases exists_extend_assign hemb
      (Function.update (Function.update (fun _ => false) (matchingTopLeft r) true)
        (matchingTopRight r) true) with | intro x2 hx2 =>
  have hfun0 : (fun i => x0 (emb i)) = fun _ => false := funext hx0
  have hfun1 : (fun i => x1 (emb i)) = Function.update (fun _ => false) (matchingTopLeft r) true := funext hx1
  have hfun2 : (fun i => x2 (emb i)) =
      Function.update (Function.update (fun _ => false) (matchingTopLeft r) true)
        (matchingTopRight r) true := funext hx2
  have hne : Ne (matchingTopLeft r) (matchingTopRight r) := by
    intro hq; have hv := congrArg Fin.val hq; simp [matchingTopLeft, matchingTopRight] at hv
  refine Exists.intro x0 (Exists.intro x1 (Exists.intro x2 (And.intro ?_ (And.intro ?_ ?_))))
  . rw [hfun0]; exact matchingFn_all_false (r + 1)
  . rw [hfun1]
    exact And.intro (matchingFn_single_true (r + 1) (matchingTopLeft r)) (by simp [matchingPrimeFn])
  . rw [hfun2]
    exact And.intro (by simp [matchingFn, Function.update_of_ne hne]) (by simp [matchingPrimeFn])

/-- `matchingVSSDD k` is both **compressed** (`IsCompressedVSSDD`) and **trimmed**
(`IsTrimmedVSSDD`) on `matchingVtree k`. -/
theorem matchingVSSDD_compressed_and_trimmed (k : Nat) :
    IsCompressedVSSDD (matchingVtree k) (matchingVSSDD k) /\
    IsTrimmedVSSDD (matchingVtree k) (matchingVSSDD k) := by
  have hBoth : forall (idx off : Nat) (elems : List VSSDDElem),
      ReachableAt (matchingVSSDD k) idx off ->
      (matchingVSSDD k).nodes[idx]? = some (.decomp elems) ->
      (forall a b : Fin elems.length, a.val < b.val ->
        exists x, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x elems[a].sub (off + elems[a].subDelta))
          (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x elems[b].sub (off + elems[b].subDelta))) /\
      (2 <= elems.length /\
        exists e, Membership.mem elems e /\
          exists x y, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e.sub (off + e.subDelta))
                         (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes y e.sub (off + e.subDelta))) := by
    intro idx off elems hr hnd
    have hsh := matchingVSSDD_reachable_shape k idx off hr (fun b hb => by rw [hnd] at hb; cases hb)
    have h2elem : forall (e0 e1 : VSSDDElem),
        (exists x, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e0.sub (off + e0.subDelta))
                      (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e1.sub (off + e1.subDelta))) ->
        ((exists x y, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e0.sub (off + e0.subDelta))
                         (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes y e0.sub (off + e0.subDelta))) \/
         (exists x y, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e1.sub (off + e1.subDelta))
                         (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes y e1.sub (off + e1.subDelta)))) ->
        (forall a b : Fin ([e0, e1].length), a.val < b.val ->
          exists x,
            Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x
                ([e0, e1][a]).sub (off + ([e0, e1][a]).subDelta))
              (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x
                ([e0, e1][b]).sub (off + ([e0, e1][b]).subDelta))) /\
        (2 <= [e0, e1].length /\
          exists e, Membership.mem [e0, e1] e /\
            exists x y, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e.sub (off + e.subDelta))
                           (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes y e.sub (off + e.subDelta))) := by
      intro e0 e1 hdiff hnc
      refine And.intro (fun a b hab => ?_) (And.intro (by simp) ?_)
      . have ha : a.val = 0 := by have := a.isLt; have := b.isLt; simp at *; omega
        have hb : b.val = 1 := by have := a.isLt; have := b.isLt; simp at *; omega
        simpa [ha, hb] using hdiff
      . rcases hnc with h0 | h1
        . exact Exists.intro e0 (And.intro (by simp) h0)
        . exact Exists.intro e1 (And.intro (by simp) h1)
    have h3elem : forall (e0 e1 e2 : VSSDDElem),
        (exists x, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e0.sub (off + e0.subDelta))
                      (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e1.sub (off + e1.subDelta))) ->
        (exists x, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e0.sub (off + e0.subDelta))
                      (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e2.sub (off + e2.subDelta))) ->
        (exists x, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e1.sub (off + e1.subDelta))
                      (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e2.sub (off + e2.subDelta))) ->
        (exists x y, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e0.sub (off + e0.subDelta))
                        (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes y e0.sub (off + e0.subDelta))) ->
        (forall a b : Fin ([e0, e1, e2].length), a.val < b.val ->
          exists x,
            Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x
                ([e0, e1, e2][a]).sub (off + ([e0, e1, e2][a]).subDelta))
              (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x
                ([e0, e1, e2][b]).sub (off + ([e0, e1, e2][b]).subDelta))) /\
        (2 <= [e0, e1, e2].length /\
          exists e, Membership.mem [e0, e1, e2] e /\
            exists x y, Ne (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes x e.sub (off + e.subDelta))
                           (evalVSSDDAt (matchingVtree k) (matchingVSSDD k).nodes y e.sub (off + e.subDelta))) := by
      intro e0 e1 e2 h01 h02 h12 hnc0
      refine And.intro (fun a b hab => ?_) (And.intro (by simp) (Exists.intro e0 (And.intro (by simp) hnc0)))
      have ha : a.val < 3 := by simp
      have hb : b.val < 3 := by simp
      rcases (by omega : (a.val = 0 /\ b.val = 1) \/ (a.val = 0 /\ b.val = 2) \/
          (a.val = 1 /\ b.val = 2)) with hv | hv | hv
      . simpa [hv.1, hv.2] using h01
      . simpa [hv.1, hv.2] using h02
      . simpa [hv.1, hv.2] using h12
    cases k with
    | zero =>
      have hidx4 : idx = 4 := by
        have hlt : idx < 5 := by
          by_contra hge; have hl : (matchingVSSDD 0).nodes.length = 5 := rfl
          rw [List.getElem?_eq_none (by omega)] at hnd; cases hnd
        match idx with
        | 0 | 1 | 2 | 3 => simp [matchingVSSDD, matchingBaseNodes] at hnd
        | 4 => rfl
        | _ + 5 => omega
      subst hidx4; simp [matchingVSSDD, matchingBaseNodes] at hnd; subst hnd
      cases (hsh.2.2.1 0 rfl).2 with | intro emb hemb =>
      have hoff0 : vtreeNodeAtId (matchingVtree 0) off =
          some (.node (.leaf (emb (matchingTopLeft 0))) (.leaf (emb (matchingTopRight 0)))) := hemb.2
      have hrleaf : vtreeNodeAtId (matchingVtree 0) (off + 2) = some (.leaf (emb (matchingTopRight 0))) :=
        vtreeNodeAtId_right_of_leaf hoff0
      have h1c : (matchingVSSDD 0).nodes[1]? = some (.const true) := rfl
      have h3l : (matchingVSSDD 0).nodes[3]? = some (.lit false) := rfl
      refine h2elem _ _ ?_ (Or.inl ?_)
      . refine Exists.intro (fun _ => true) ?_; dsimp only
        rw [evalVSSDDAt_lit _ _ _ h3l hrleaf, evalVSSDDAt_const _ _ _ h1c]; decide
      . refine Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_); dsimp only
        rw [evalVSSDDAt_lit _ _ _ h3l hrleaf, evalVSSDDAt_lit _ _ _ h3l hrleaf]; decide
    | succ h =>
      have hsp := matchingVSSDD_succ_nodes_spec h
      have hlen : (matchingBuildLevels h).length = 9 * h + 8 := matchingBuildLevels_length h
      have hnodes : (matchingVSSDD (h + 1)).nodes =
          matchingBuildLevels h ++
            (matchingHalfNodes4 (9 * h + 4) (9 * h + 5) (9 * h + 6) (9 * h + 7) ++
              [.decomp [VSSDDElem.mk (9 * h + 8) 1 (9 * h + 9) (matchingVars (h + 2)),
                VSSDDElem.mk (9 * h + 9) 1 (9 * h + 11) (matchingVars (h + 2)),
                VSSDDElem.mk (9 * h + 10) 1 0 0]]) := by
        simp only [matchingVSSDD, hlen, List.append_assoc]; rfl
      rcases matchingVSSDD_succ_getElem_decomp h idx elems hnd with h0 | hF | hH
      . cases (hsh.2.2.1 0 h0.1).2 with | intro emb hemb =>
        have hoff0 : vtreeNodeAtId (matchingVtree (h + 1)) off =
            some (.node (.leaf (emb (matchingTopLeft 0))) (.leaf (emb (matchingTopRight 0)))) := hemb.2
        have hrleaf : vtreeNodeAtId (matchingVtree (h + 1)) (off + 2) =
            some (.leaf (emb (matchingTopRight 0))) :=
          vtreeNodeAtId_right_of_leaf hoff0
        rcases h0.2 with rfl | rfl | rfl | rfl
        . refine h2elem _ _ ?_ (Or.inl ?_)
          . refine Exists.intro (fun _ => true) ?_; dsimp only
            rw [evalVSSDDAt_lit _ _ _ hsp.1.2.2.2 hrleaf, evalVSSDDAt_const _ _ _ hsp.1.2.1]; decide
          . refine Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_); dsimp only
            rw [evalVSSDDAt_lit _ _ _ hsp.1.2.2.2 hrleaf, evalVSSDDAt_lit _ _ _ hsp.1.2.2.2 hrleaf]; decide
        . refine h2elem _ _ ?_ (Or.inl ?_)
          . refine Exists.intro (fun _ => true) ?_; dsimp only
            rw [evalVSSDDAt_lit _ _ _ hsp.1.2.2.1 hrleaf, evalVSSDDAt_const _ _ _ hsp.1.1]; decide
          . refine Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_); dsimp only
            rw [evalVSSDDAt_lit _ _ _ hsp.1.2.2.1 hrleaf, evalVSSDDAt_lit _ _ _ hsp.1.2.2.1 hrleaf]; decide
        . refine h2elem _ _ ?_ (Or.inr ?_)
          . refine Exists.intro (fun _ => false) ?_; dsimp only
            rw [evalVSSDDAt_const _ _ _ hsp.1.1, evalVSSDDAt_lit _ _ _ hsp.1.2.2.2 hrleaf]; decide
          . refine Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_); dsimp only
            rw [evalVSSDDAt_lit _ _ _ hsp.1.2.2.2 hrleaf, evalVSSDDAt_lit _ _ _ hsp.1.2.2.2 hrleaf]; decide
        . refine h2elem _ _ ?_ (Or.inr ?_)
          . refine Exists.intro (fun _ => false) ?_; dsimp only
            rw [evalVSSDDAt_const _ _ _ hsp.1.2.1, evalVSSDDAt_lit _ _ _ hsp.1.2.2.1 hrleaf]; decide
          . refine Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_); dsimp only
            rw [evalVSSDDAt_lit _ _ _ hsp.1.2.2.1 hrleaf, evalVSSDDAt_lit _ _ _ hsp.1.2.2.1 hrleaf]; decide
      . cases hF with | intro r hr =>
        cases (hsh.2.2.1 (r + 1) hr.2.1).2 with | intro emb hemb =>
        have hLcnt := (matchingHalf_nodeCount r).1
        have h2m := two_le_matchingVars (j := r + 1) (by omega)
        have hms : matchingVars (r + 2) = 2 + matchingVars (r + 1) + matchingVars (r + 1) :=
          matchingVars_succ (r + 1)
        have hoffN : vtreeNodeAtId (matchingVtree (h + 1)) off =
            some (.node (vtreeMap emb (matchingLeftHalf r)) (vtreeMap emb (matchingRightHalf r))) := hemb.2
        have hsubR : vtreeNodeAtId (matchingVtree (h + 1)) (off + matchingVars (r + 2)) =
            some (.node (.leaf (emb (matchingTopRight (r + 1))))
              (vtreeMap (fun i => emb (matchingRightEmb (r + 1) i)) (matchingVtree r))) := by
          have hrd := vtreeNodeAtId_right_child hoffN
          have heq : 1 + vtreeNodeCount (vtreeMap emb (matchingLeftHalf r)) = matchingVars (r + 2) := by
            rw [vtreeNodeCount_vtreeMap, hLcnt]; omega
          rw [heq] at hrd
          simpa [matchingRightHalf, vtreeMap, vtreeMap_comp] using hrd
        cases exists_extend_assign hemb.1 (fun _ => false) with | intro x0 hx0 =>
        cases exists_extend_assign hemb.1
            (Function.update (fun _ => false) (matchingTopRight (r + 1)) true) with | intro x1 hx1 =>
        have hx0R : x0 (emb (matchingTopRight (r + 1))) = false := hx0 _
        have hx0Z : (fun i => x0 (emb (matchingRightEmb (r + 1) i))) = fun _ => false :=
          funext fun i => hx0 (matchingRightEmb (r + 1) i)
        have hx1R : x1 (emb (matchingTopRight (r + 1))) = true := by rw [hx1]; simp
        have hx1Z : (fun i => x1 (emb (matchingRightEmb (r + 1) i))) = fun _ => false := by
          funext i; rw [hx1]
          have hne : Ne (matchingRightEmb (r + 1) i) (matchingTopRight (r + 1)) := by
            intro hq; have hv := congrArg Fin.val hq; simp [matchingRightEmb, matchingTopRight] at hv; omega
          simp [Function.update_of_ne hne]
        let evH := evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes
        let offR := off + matchingVars (r + 2)
        have hEvHalf : forall (br : Nat), br = 9 * r + 8 ->
            (r = h ->
              evH x0 (br + 1) offR = true /\ evH x1 (br + 1) offR = false /\
              evH x0 (br + 3) offR = true /\ evH x1 (br + 3) offR = true) /\
            (r < h ->
              evH x0 (br + 1) offR = true /\ evH x1 (br + 1) offR = false /\
              evH x0 (br + 2) offR = false /\ evH x1 (br + 2) offR = false /\
              evH x0 (br + 3) offR = true /\ evH x1 (br + 3) offR = true /\
              evH x0 (br + 4) offR = false /\ evH x1 (br + 4) offR = true) := by
          intro br hbr; subst hbr; constructor
          . intro hrh; subst hrh
            have hHR := matchingVSSDD_succ_half_spec r (hemb.1.comp (matchingRightEmb_injective (r + 1))) hsubR
            have h0e := hHR.2 x0; have h1e := hHR.2 x1
            simp only [Function.comp_apply] at h0e h1e
            rw [hx0R, hx0Z, (matchingFn_all_false (r + 1)).1, (matchingFn_all_false (r + 1)).2] at h0e
            rw [hx1R, hx1Z, (matchingFn_all_false (r + 1)).1, (matchingFn_all_false (r + 1)).2] at h1e
            exact And.intro (by simpa [evH, offR] using h0e.2.1)
              (And.intro (by simpa [evH, offR] using h1e.2.1)
                (And.intro (by simpa [evH, offR] using h0e.2.2.2)
                  (by simpa [evH, offR] using h1e.2.2.2)))
          . intro hrh
            have hsubV : vtreeNodeAtId (matchingVtree (h + 1)) (off + matchingVars (r + 2) + 2) =
                some (vtreeMap (fun i => emb (matchingRightEmb (r + 1) i)) (matchingVtree r)) :=
              vtreeNodeAtId_right_of_leaf hsubR
            have hleaf : vtreeNodeAtId (matchingVtree (h + 1)) (off + matchingVars (r + 2) + 1) =
                some (.leaf (emb (matchingTopRight (r + 1)))) :=
              vtreeNodeAtId_left_child hsubR
            have hprev := matchingBuildLevels_level_spec h r (by omega)
              (hemb.1.comp (matchingRightEmb_injective (r + 1))) hsubV
            have hbuildAt : forall t, t < 5 ->
                (matchingVSSDD (h + 1)).nodes[9 * r + 8 + t]? =
                  (matchingHalfNodes4 (9 * r + 4) (9 * r + 5) (9 * r + 6) (9 * r + 7) ++
                    [matchingHalfNodeE (9 * r + 5)])[t]? := fun t ht => by
              rw [hsp.2.2.2.2.2.2.2 (9 * r + 8 + t) (by omega)]
              have hStep : forall m, r + 1 <= m ->
                  (matchingBuildLevels m)[9 * r + 8 + t]? =
                    (matchingHalfNodes4 (9 * r + 4) (9 * r + 5) (9 * r + 6) (9 * r + 7) ++
                      [matchingHalfNodeE (9 * r + 5)])[t]? := by
                intro m; induction m with
                | zero => intro hm; omega
                | succ m' ihm =>
                  intro hm
                  by_cases hlt' : r + 1 <= m'
                  . rw [matchingBuildLevels_succ_eq m',
                      List.getElem?_append_left (by rw [matchingBuildLevels_length]; omega)]
                    exact ihm hlt'
                  . have hmEq : m' = r := by omega
                    rw [hmEq, matchingBuildLevels_succ_eq r,
                      List.getElem?_append_right (by rw [matchingBuildLevels_length]; omega)]
                    have hsub : 9 * r + 8 + t - (matchingBuildLevels r).length = t := by
                      rw [matchingBuildLevels_length]; omega
                    rw [hsub, List.getElem?_append_left (by simp [matchingHalfNodes4]; omega)]
              exact hStep h (by omega)
            have hwf := (matchingVSSDD_wellFormed (h + 1)).2
            have hEvX : forall x,
                let fS := matchingFn (r + 1) (fun i => x (emb (matchingRightEmb (r + 1) i)))
                let fpS := matchingPrimeFn (r + 1) (fun i => x (emb (matchingRightEmb (r + 1) i)))
                let vT := x (emb (matchingTopRight (r + 1)))
                evH x (9 * r + 9) offR = (!vT && fS) /\
                evH x (9 * r + 10) offR = ((vT && !fpS) || (!vT && !fS)) /\
                evH x (9 * r + 11) offR = ((vT && fpS) || (!vT && fS)) /\
                evH x (9 * r + 12) offR = (vT || !fS) := fun x => by
              have hP := hprev.2 x
              simp only [Function.comp_apply] at hP
              have hP0 : evH x (9 * r + 4) (offR + 2) =
                  matchingFn (r + 1) (fun i => x (emb (matchingRightEmb (r + 1) i))) := by
                dsimp only [evH, offR]; rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hP.1
              have hP1 : evH x (9 * r + 5) (offR + 2) =
                  !matchingFn (r + 1) (fun i => x (emb (matchingRightEmb (r + 1) i))) := by
                dsimp only [evH, offR]; rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hP.2.1
              have hP2 : evH x (9 * r + 6) (offR + 2) =
                  matchingPrimeFn (r + 1) (fun i => x (emb (matchingRightEmb (r + 1) i))) := by
                dsimp only [evH, offR]; rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hP.2.2.1
              have hP3 : evH x (9 * r + 7) (offR + 2) =
                  !matchingPrimeFn (r + 1) (fun i => x (emb (matchingRightEmb (r + 1) i))) := by
                dsimp only [evH, offR]; rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]; exact hP.2.2.2
              have h1d := hbuildAt 1 (by decide); have h2d := hbuildAt 2 (by decide)
              have h3d := hbuildAt 3 (by decide); have h4d := hbuildAt 4 (by decide)
              simp only [matchingHalfNodes4, matchingHalfNodeE] at h1d h2d h3d h4d
              dsimp only [evH, offR] at hP0 hP1 hP2 hP3
              dsimp only [evH, offR]
              rw [evalVSSDDAt_decomp h1d (hwf _ _ h1d), evalVSSDDAt_decomp h2d (hwf _ _ h2d),
                evalVSSDDAt_decomp h3d (hwf _ _ h3d), evalVSSDDAt_decomp h4d (hwf _ _ h4d)]
              simp only [List.any_cons, List.any_nil, Bool.or_false]
              rw [evalVSSDDAt_lit _ _ _ hsp.1.2.2.1 hleaf, evalVSSDDAt_lit _ _ _ hsp.1.2.2.2 hleaf,
                evalVSSDDAt_const _ _ _ hsp.1.1, evalVSSDDAt_const _ _ _ hsp.1.2.1, hP0, hP1, hP2, hP3]
              exact And.intro (by simp)
                (And.intro rfl (And.intro rfl (by cases x (emb (matchingTopRight (r + 1))) <;> simp)))
            have h0e := hEvX x0; have h1e := hEvX x1
            rw [hx0R, hx0Z, (matchingFn_all_false (r + 1)).1, (matchingFn_all_false (r + 1)).2] at h0e
            rw [hx1R, hx1Z, (matchingFn_all_false (r + 1)).1, (matchingFn_all_false (r + 1)).2] at h1e
            exact And.intro (by simpa using h0e.1) (And.intro (by simpa using h1e.1)
              (And.intro (by simpa using h0e.2.1) (And.intro (by simpa using h1e.2.1)
                (And.intro (by simpa using h0e.2.2.1) (And.intro (by simpa using h1e.2.2.1)
                  (And.intro (by simpa using h0e.2.2.2) (by simpa using h1e.2.2.2)))))))
        have hEH := hEvHalf (9 * r + 8) rfl
        rcases hr.2.2 with rfl | hltH
        . have hBD : evH x0 (9 * r + 8 + 1) offR = true /\ evH x1 (9 * r + 8 + 1) offR = false /\
              evH x0 (9 * r + 8 + 3) offR = true /\ evH x1 (9 * r + 8 + 3) offR = true := by
            by_cases hrh : r = h
            . exact hEH.1 hrh
            . have h2 := hEH.2 (by omega)
              have h2d := h2.2.2.2.2
              exact And.intro h2.1 (And.intro h2.2.1 (And.intro h2d.1 h2d.2.1))
          dsimp only [evH, offR] at hBD
          refine h3elem _ _ _ ?_ ?_ ?_ ?_
          . refine Exists.intro x1 ?_; dsimp only; rw [hBD.2.1, hBD.2.2.2]; decide
          . refine Exists.intro x0 ?_; dsimp only; rw [hBD.1, evalVSSDDAt_const _ _ _ hsp.1.1]; decide
          . refine Exists.intro x0 ?_; dsimp only; rw [hBD.2.2.1, evalVSSDDAt_const _ _ _ hsp.1.1]; decide
          . refine Exists.intro x0 (Exists.intro x1 ?_); dsimp only; rw [hBD.1, hBD.2.1]; decide
        . have h2 := hEH.2 hltH.1
          dsimp only [evH, offR] at h2
          have hb0 := h2.1; have h2a := h2.2
          have hb1 := h2a.1; have h2b := h2a.2
          have hc0 := h2b.1; have h2c := h2b.2
          have hc1 := h2c.1; have h2d := h2c.2.2.2
          have he0 := h2d.1; have he1 := h2d.2
          rcases hltH.2 with rfl | rfl | rfl
          . refine h3elem _ _ _ ?_ ?_ ?_ ?_
            . refine Exists.intro x1 ?_; dsimp only; rw [he1, hc1]; decide
            . refine Exists.intro x0 ?_; dsimp only; rw [he0, evalVSSDDAt_const _ _ _ hsp.1.2.1]; decide
            . refine Exists.intro x0 ?_; dsimp only; rw [hc0, evalVSSDDAt_const _ _ _ hsp.1.2.1]; decide
            . refine Exists.intro x0 (Exists.intro x1 ?_); dsimp only; rw [he0, he1]; decide
          . refine h2elem _ _ ?_ (Or.inl ?_)
            . refine Exists.intro x0 ?_; dsimp only; rw [hb0, evalVSSDDAt_const _ _ _ hsp.1.1]; decide
            . refine Exists.intro x0 (Exists.intro x1 ?_); dsimp only; rw [hb0, hb1]; decide
          . refine h2elem _ _ ?_ (Or.inl ?_)
            . refine Exists.intro x0 ?_; dsimp only; rw [he0, evalVSSDDAt_const _ _ _ hsp.1.2.1]; decide
            . refine Exists.intro x0 (Exists.intro x1 ?_); dsimp only; rw [he0, he1]; decide
      . cases hH with | intro r hr =>
        cases (hsh.2.2.2 r hr.2.1).2 with | intro vTop hv => cases hv with | intro embSub hembS =>
        have hsubV : vtreeNodeAtId (matchingVtree (h + 1)) (off + 2) =
            some (vtreeMap embSub (matchingVtree r)) :=
          vtreeNodeAtId_right_of_leaf hembS.2
        have hprev := matchingBuildLevels_level_spec h r hr.1 hembS.1 hsubV
        let p := 9 * r + 4
        have hEv : forall x,
            evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x p (off + 2) =
              matchingFn (r + 1) (fun i => x (embSub i)) /\
            evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (p + 1) (off + 2) =
              !matchingFn (r + 1) (fun i => x (embSub i)) /\
            evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (p + 2) (off + 2) =
              matchingPrimeFn (r + 1) (fun i => x (embSub i)) /\
            evalVSSDDAt (matchingVtree (h + 1)) (matchingVSSDD (h + 1)).nodes x (p + 3) (off + 2) =
              !matchingPrimeFn (r + 1) (fun i => x (embSub i)) := fun x => by
          rw [hnodes, evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega),
            evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega),
            evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega),
            evalVSSDDAt_append_prefix _ _ _ _ _ _ (by omega)]
          exact hprev.2 x
        cases matchingFn_three_witnesses r hembS.1 with | intro x0 hx0 =>
        cases hx0 with | intro x1 hx1 => cases hx1 with | intro x2 hw =>
        rcases hr.2.2 with rfl | rfl | rfl | rfl | hr5
        . refine h2elem _ _ ?_ (Or.inl ?_)
          . refine Exists.intro x0 ?_; dsimp only
            rw [(hEv x0).2.2.1, evalVSSDDAt_const _ _ _ hsp.1.1, hw.1.2]; decide
          . refine Exists.intro x0 (Exists.intro x1 ?_); dsimp only
            rw [(hEv x0).2.2.1, (hEv x1).2.2.1, hw.1.2, hw.2.1.2]; decide
        . refine h2elem _ _ ?_ (Or.inr ?_)
          . refine Exists.intro x0 ?_; dsimp only
            rw [evalVSSDDAt_const _ _ _ hsp.1.1, (hEv x0).1, hw.1.1]; decide
          . refine Exists.intro x0 (Exists.intro x2 ?_); dsimp only
            rw [(hEv x0).1, (hEv x2).1, hw.1.1, hw.2.2.1]; decide
        . refine h2elem _ _ ?_ (Or.inl ?_)
          . refine Exists.intro x1 ?_; dsimp only
            rw [(hEv x1).2.2.2, (hEv x1).2.1, hw.2.1.2, hw.2.1.1]; decide
          . refine Exists.intro x0 (Exists.intro x1 ?_); dsimp only
            rw [(hEv x0).2.2.2, (hEv x1).2.2.2, hw.1.2, hw.2.1.2]; decide
        . refine h2elem _ _ ?_ (Or.inl ?_)
          . refine Exists.intro x1 ?_; dsimp only
            rw [(hEv x1).2.2.1, (hEv x1).1, hw.2.1.2, hw.2.1.1]; decide
          . refine Exists.intro x0 (Exists.intro x1 ?_); dsimp only
            rw [(hEv x0).2.2.1, (hEv x1).2.2.1, hw.1.2, hw.2.1.2]; decide
        . have hEq := hr5.2; subst hEq
          refine h2elem _ _ ?_ (Or.inr ?_)
          . refine Exists.intro x0 ?_; dsimp only
            rw [evalVSSDDAt_const _ _ _ hsp.1.2.1, (hEv x0).2.1, hw.1.1]; decide
          . refine Exists.intro x0 (Exists.intro x2 ?_); dsimp only
            rw [(hEv x0).2.1, (hEv x2).2.1, hw.1.1, hw.2.2.1]; decide
  exact And.intro (fun idx off elems hr hnd => (hBoth idx off elems hr hnd).1)
    (fun idx off elems hr hnd => (hBoth idx off elems hr hnd).2)

end MatchingVSSDD

/-! ## Section 4: Theorem 13 - Exponential Separation Over Every Valid Vtree -/

section Theorem13

/-- Strict exponential separation arithmetic witness: `20 * j - 21 < 2 ^ j - 1` for all `j >= 7`. -/
theorem theorem13_strict_gap_ge_7 {j : Nat} (hj : 7 <= j) :
    20 * j - 21 < 2 ^ j - 1 := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases h7 : m = 6
    . subst h7; decide
    . have hm : 7 <= m := by omega
      have hih := ih hm
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      have hge : 128 <= 2 ^ m := by
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) hm
        simpa using h
      omega

/-- **Theorem 13 (Exponential Separation Between VS-SDD and SDD Across Every Valid Vtree,
Section 6.2 & Appendix A, with `[NDN20-E6]` Exact Constants):**
for every `j >= 1`, the complete-binary-tree matching function `matchingFn j` (equivalently
`matchingTreeCNF j`) on `M_j = 2 ^ (j + 1) - 2` variables satisfies:
1. **Universal-Vtree SDD Lower Bound:** EVERY `XCD12.SDD` `G` respecting *any* valid `XCD12.Vtree`
   `v` and computing `matchingFn j` has `2 ^ j - 1 <= G.decompSize` and `2 ^ j - 1 <= G.size`.
2. **Explicit Compressed, Trimmed VS-SDD Upper Bound:** `matchingVSSDD (j - 1)` respecting the full
   valid vtree `matchingVtree (j - 1)` computes `matchingFn j`, satisfies `IsVSSDDRespecting`,
   `IsCompressedVSSDD`, `IsTrimmedVSSDD`, and `IdenticalVtreeRule`, and has exact decomposition size
   `2` (at `j = 1`) and `20 * j - 21` (for all `j >= 2`). -/
theorem theorem13_vssdd_exp_separation (j : Nat) (hj : 1 <= j) :
    (forall (v : Vtree (matchingVars j)) (G : SDD (matchingVars j)),
      IsSDDRespecting v G ->
      (forall x : Fin (matchingVars j) -> Bool, evalSDD G x = matchingFn j x) ->
      2 ^ j - 1 <= G.decompSize /\ 2 ^ j - 1 <= G.size) /\
    (exists (v : Vtree (matchingVars j)) (H : VSSDD),
      v.IsFull /\
      IsVSSDDRespecting v H /\
      IsCompressedVSSDD v H /\
      IsTrimmedVSSDD v H /\
      IdenticalVtreeRule v H /\
      (forall x : Fin (matchingVars j) -> Bool, evalVSSDD v H x = matchingFn j x) /\
      (j = 1 -> H.decompSize = 2) /\
      (2 <= j -> H.decompSize = 20 * j - 21)) := by
  cases j with
  | zero => omega
  | succ k =>
    refine And.intro (fun v G hresp heval => matchingFn_sdd_universal_vtree_lb hj v G hresp heval) ?_
    refine Exists.intro (matchingVtree k) (Exists.intro (matchingVSSDD k) ?_)
    have hre := matchingVSSDD_respects_and_eval k
    have hct := matchingVSSDD_compressed_and_trimmed k
    refine And.intro (matchingVtree_isFull k)
      (And.intro hre.1 (And.intro hct.1 (And.intro hct.2
        (And.intro (matchingVSSDD_identicalVtreeRule k) (And.intro hre.2 (And.intro ?_ ?_))))))
    . intro hk1; have hk0 : k = 0 := by omega
      subst hk0; exact matchingVSSDD_decompSize.1
    . intro hk2
      cases k with
      | zero => omega
      | succ h => exact matchingVSSDD_decompSize.2 h

end Theorem13

end PNP.NakamuraDN20VSSDDExpSepTheorem

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPProofComplexitySAResBridge

/-!
# Sherali–Adams Specializations, `PLS` (`Iter`) → `DAGRes`, and `SolvesDT` ↔ `TreeRes`

This module completes the Query-`TFNP` ↔ Propositional Proof-Complexity dictionary started in
`PNP.QueryTFNPProofComplexityBridge` and `PNP.QueryTFNPProofComplexitySAResBridge`:

1. **Sherali–Adams Query-Domain Specializations (`PPADS` / `PPAD` → `SA`):**
   Constructs computable `SAQueryDomain` instances `fphpSAQueryDomain` and `cnfSAQueryDomain`,
   converts `SAPolyProof (cnf.map clausePoly)` into degree-non-increasing `SAProof cnf`, and
   derives the `4 * qd + sd + 2` Sherali–Adams degree upper bounds and `Ω(n)` pigeonhole lower
   bounds for `PPADS` (`sinkOfLineProblem`) and `PPAD` (`endOfLineProblem`).
2. **Monotonic `DAGRes` Builder & Generic `Iter` (`PLS`) → `DAGRes` Compiler:**
   Defines `DAGArena`, `ResQueryDomain`, bottom-up decision-tree compilation, and the backward
   induction compiler `queryRed_to_iter_yields_dagRes` for `QueryReduces qd sd P (iterProblem M)`.
3. **`CNF` & `FPHP` `DAGRes` Specializations:**
   Instantiates `cnfResQueryDomain` and `fphpResQueryDomain`, yielding explicit polynomial-bound
   `DAGResProof` compilation from `PLS` reductions (`cnf_queryRed_to_pls_yields_dagRes` and
   `pigeon_queryRed_to_pls_yields_dagRes`).
4. **Query Decision Tree ↔ Tree-Resolution Depth Equivalence (`SolvesDT ↔ TreeRes`):**
   Proves `solvesDT_to_treeRes` and `treeRes_depth_iff_solvesDT`, establishing exact equivalence
   between `SolvesDT d (cnfSearchProblem cnf hunsat)` and depth-`≤ d` `TreeResProof cnf`.
-/

set_option maxHeartbeats 1600000

namespace PNP.QueryTFNPBridge

open PNP.QueryTFNP
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.DAGResolutionWidthSize
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_map intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right
  intSum_const intSum_comm)

/-! ## Section 1: Sherali–Adams Query-Domain Specializations (`FPHP` & `CNF`) -/

private theorem res_equivBool_of_eval_eq {N : Nat} {p q : MLPoly N}
    (h : ∀ a : Assignment N, p.eval a = q.eval a) : p.equivBool q = true :=
  (MLPoly.equivBool_eq_true_iff p q).mpr (MLPoly.equiv_of_eval_eq h)

private theorem res_mem_getD_mem {α : Type*} (xs : List α) (idx : Nat) (dflt : α)
    (h : idx < xs.length) : xs.getD idx dflt ∈ xs := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private def findPolyIdx {N : Nat} (xs : List (MLPoly N)) (p : MLPoly N) : Nat :=
  xs.findIdx fun q => decide (q = p)

private theorem findPolyIdx_spec {N : Nat} {xs : List (MLPoly N)} {p : MLPoly N} (hp : p ∈ xs) :
    findPolyIdx xs p < xs.length ∧ xs.getD (findPolyIdx xs p) (MLPoly.zero N) = p := by
  have hlen : findPolyIdx xs p < xs.length :=
    List.findIdx_lt_length_of_exists ⟨p, hp, decide_eq_true rfl⟩
  refine ⟨hlen, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact of_decide_eq_true (List.findIdx_getElem (w := hlen))

private theorem res_map_mul_left_sum_int {α : Type*} (l : List α) (c : Int) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_filter_eq_sum_ite {α : Type*} (xs : List α) (p : α → Bool) (f : α → Int) :
    ((xs.filter p).map f).sum = (xs.map fun a => if p a then f a else 0).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a <;> simp [ih]

private theorem sum_map_ite_eq_single {α : Type*} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    {x₀ : α} (hx : x₀ ∈ xs) (g : α → Int) :
    (xs.map g).sum = g x₀ + (xs.map fun x => if x = x₀ then 0 else g x).sum := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with hx_eq | hx'
    · subst hx_eq
      have hcongr : (rest.map g).sum = (rest.map fun x => if x = x₀ then 0 else g x).sum := by
        congr 1; apply List.map_congr_left; intro x hxm
        have hne : x ≠ x₀ := fun he => ha (he ▸ hxm)
        simp [hne]
      simp [hcongr]
    · have hne : a ≠ x₀ := fun he => ha (he ▸ hx')
      have hrec := ih hnd' hx'
      simp [hne, hrec]; omega

private theorem sum_finRange_split₂ {n : Nat} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (g : Fin n → Int) :
    ((List.finRange n).map g).sum =
      g j₁ + g j₂ + ((List.finRange n).map fun j => if j ≠ j₁ ∧ j ≠ j₂ then g j else 0).sum := by
  have h1 := sum_map_ite_eq_single (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j₁) g
  have h2 := sum_map_ite_eq_single (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j₂)
    (fun j => if j = j₁ then 0 else g j)
  have hne2 : ¬ (j₂ = j₁) := hne.symm
  have hj2 : (if j₂ = j₁ then (0 : Int) else g j₂) = g j₂ := ite_eq_right_iff.mpr fun h => absurd h hne2
  have hcongr : ((List.finRange n).map fun x =>
      if x = j₂ then (0 : Int) else if x = j₁ then 0 else g x).sum =
      ((List.finRange n).map fun j => if j ≠ j₁ ∧ j ≠ j₂ then g j else 0).sum := by
    congr 1; apply List.map_congr_left; intro j _
    by_cases hja : j = j₁ <;> by_cases hjb : j = j₂ <;> simp [hja, hjb]
  rw [h1, h2, hj2, hcongr]; omega

private theorem foldr_junta_eval_spec {Q Ans : Type*} {V : Nat} (litJ : Q → Ans → JuntaTerm V)
    (ρ : List (Q × Ans)) (x : Assignment V) :
    let J := ρ.foldr (fun p acc => (litJ p.1 p.2).mul acc) (JuntaTerm.one V)
    J.toMLPoly.eval x = 0 ∨
      (J.toMLPoly.eval x = 1 ∧ ∀ p ∈ ρ, (litJ p.1 p.2).toMLPoly.eval x = 1) := by
  induction ρ with
  | nil => right; exact ⟨by simp, fun _ h => nomatch h⟩
  | cons p rest ih =>
    dsimp only [List.foldr_cons]
    rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv _ _), MLPoly.eval_mul]
    have hp := JuntaTerm.toMLPoly_eval (litJ p.1 p.2) x
    rcases ih with h0 | ⟨h1, hmem⟩
    · left; rw [h0, Int.mul_zero]
    · cases hb : (litJ p.1 p.2).evalBool x
      · left; rw [hp, hb]; simp
      · right
        have hp1 : (litJ p.1 p.2).toMLPoly.eval x = 1 := by rw [hp, hb]; rfl
        refine ⟨by rw [hp1, h1, Int.mul_one], fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp1
        · exact hmem q hq'

private theorem ofLit_var_bool_eval {N : Nat} (v : Fin N) (b : Bool) (x : Assignment N) :
    (JuntaTerm.ofLit ⟨v, b⟩).toMLPoly.eval x = if x v = b then 1 else 0 := by
  rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_ofLit_equiv _), litPoly_eval]
  cases b <;> cases h : x v <;> simp [Lit.eval, h]

private theorem foldr_junta_deg_le_one {Q Ans : Type*} {V : Nat} (litJ : Q → Ans → JuntaTerm V)
    (hlit : ∀ q a, (litJ q a).deg ≤ 1) (ρ : List (Q × Ans)) :
    (ρ.foldr (fun p acc => (litJ p.1 p.2).mul acc) (JuntaTerm.one V)).deg ≤ ρ.length := by
  induction ρ with
  | nil => simp
  | cons p rest ih =>
    dsimp only [List.foldr_cons, List.length_cons]
    have hm := JuntaTerm.deg_mul_le (litJ p.1 p.2)
      (rest.foldr (fun q acc => (litJ q.1 q.2).mul acc) (JuntaTerm.one V))
    have h1 := hlit p.1 p.2
    omega

private def fphpPartPos {n : Nat} (i : Fin (n + 1)) : SAAlgComb (fphpSAAxioms n) :=
  SAAlgComb.ofAxiom (fphpSAAxioms n) (JuntaTerm.one ((n + 1) * n))
    (findPolyIdx (fphpSAAxioms n) (fphpSATotPos n i))
    (findPolyIdx_spec (fphpSATotPos_mem n i)).1

private theorem fphpPartPos_deg {n : Nat} (i : Fin (n + 1)) :
    (fphpPartPos i).degBound 1 := by
  refine SAAlgComb.degBound_ofAxiom (fphpSAAxioms n) _ ?_
  rw [(findPolyIdx_spec (fphpSATotPos_mem n i)).2]
  have hm := fphpSAAxiom_maxDeg_le_one (fphpSATotPos_mem n i)
  have h1 : (JuntaTerm.one ((n + 1) * n)).deg = 0 := JuntaTerm.deg_one _
  omega

private theorem fphpPartPos_eq {n : Nat} (i : Fin (n + 1)) (x : Assignment ((n + 1) * n)) :
    (fphpPartPos i).eval x =
      ((List.finRange n).map fun j =>
        (JuntaTerm.ofLit ⟨phpVar n i j, true⟩).toMLPoly.eval x).sum - 1 := by
  dsimp only [fphpPartPos]
  rw [SAAlgComb.eval_ofAxiom, (findPolyIdx_spec (fphpSATotPos_mem n i)).2,
    JuntaTerm.toMLPoly_one, MLPoly.eval_one, Int.one_mul, fphpSATotPos_eval]
  congr 1; congr 1; apply List.map_congr_left; intro j _
  rw [ofLit_var_bool_eval]

private def fphpPartNeg {n : Nat} (i : Fin (n + 1)) : SAAlgComb (fphpSAAxioms n) :=
  SAAlgComb.ofAxiom (fphpSAAxioms n) (JuntaTerm.one ((n + 1) * n))
    (findPolyIdx (fphpSAAxioms n) (fphpSATotNeg n i))
    (findPolyIdx_spec (fphpSATotNeg_mem n i)).1

private theorem fphpPartNeg_deg {n : Nat} (i : Fin (n + 1)) :
    (fphpPartNeg i).degBound 1 := by
  refine SAAlgComb.degBound_ofAxiom (fphpSAAxioms n) _ ?_
  rw [(findPolyIdx_spec (fphpSATotNeg_mem n i)).2]
  have hm := fphpSAAxiom_maxDeg_le_one (fphpSATotNeg_mem n i)
  have h1 : (JuntaTerm.one ((n + 1) * n)).deg = 0 := JuntaTerm.deg_one _
  omega

private theorem fphpPartNeg_eq {n : Nat} (i : Fin (n + 1)) (x : Assignment ((n + 1) * n)) :
    (fphpPartNeg i).eval x =
      1 - ((List.finRange n).map fun j =>
        (JuntaTerm.ofLit ⟨phpVar n i j, true⟩).toMLPoly.eval x).sum := by
  dsimp only [fphpPartNeg]
  rw [SAAlgComb.eval_ofAxiom, (findPolyIdx_spec (fphpSATotNeg_mem n i)).2,
    JuntaTerm.toMLPoly_one, MLPoly.eval_one, Int.one_mul, fphpSATotNeg_eval]
  congr 2; apply List.map_congr_left; intro j _
  rw [ofLit_var_bool_eval]

private def fphpConflictNeg {n : Nat} (J : JuntaTerm ((n + 1) * n))
    (i : Fin (n + 1)) (j₁ j₂ : Fin n) : SAAlgComb (fphpSAAxioms n) :=
  let J₁ := J.mul (JuntaTerm.ofLit ⟨phpVar n i j₁, true⟩)
  let axT := SAAlgComb.ofAxiom (fphpSAAxioms n) J₁
    (findPolyIdx (fphpSAAxioms n) (fphpSATotNeg n i))
    (findPolyIdx_spec (fphpSATotNeg_mem n i)).1
  let extras := ((List.finRange n).filter (fun j => decide (j ≠ j₁ ∧ j ≠ j₂))).map
    (fun j => SAAlgComb.ofJunta (fphpSAAxioms n) (J₁.mul (JuntaTerm.ofLit ⟨phpVar n i j, true⟩)))
  SAAlgComb.add axT (SAAlgComb.sumList (fphpSAAxioms n) extras)

private theorem fphpConflictNeg_deg {n : Nat} (J : JuntaTerm ((n + 1) * n))
    (i : Fin (n + 1)) (j₁ j₂ : Fin n) : (fphpConflictNeg J i j₁ j₂).degBound (J.deg + 2) := by
  dsimp only [fphpConflictNeg]
  have hj1 : (J.mul (JuntaTerm.ofLit ⟨phpVar n i j₁, true⟩)).deg ≤ J.deg + 1 :=
    le_trans (JuntaTerm.deg_mul_le _ _) (Nat.add_le_add_left (Nat.le_refl 1) _)
  refine SAAlgComb.degBound_add (SAAlgComb.degBound_ofAxiom _ _ ?_)
    (SAAlgComb.degBound_sumList _ fun c hc => ?_)
  · rw [(findPolyIdx_spec (fphpSATotNeg_mem n i)).2]
    have hm := fphpSAAxiom_maxDeg_le_one (fphpSATotNeg_mem n i)
    omega
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    have hdj : (JuntaTerm.ofLit ⟨phpVar n i j, true⟩).deg = 1 := JuntaTerm.deg_ofLit _
    exact SAAlgComb.degBound_ofJunta _ (le_trans (JuntaTerm.deg_mul_le _ _) (by omega))

private theorem fphpConflictNeg_eq {n : Nat} (J : JuntaTerm ((n + 1) * n))
    (i : Fin (n + 1)) (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂) (x : Assignment ((n + 1) * n)) :
    (fphpConflictNeg J i j₁ j₂).eval x =
      - (J.toMLPoly.eval x *
        ((JuntaTerm.ofLit ⟨phpVar n i j₁, true⟩).toMLPoly.eval x *
         (JuntaTerm.ofLit ⟨phpVar n i j₂, true⟩).toMLPoly.eval x)) := by
  dsimp only [fphpConflictNeg]
  rw [SAAlgComb.eval_add, SAAlgComb.eval_ofAxiom,
    (findPolyIdx_spec (fphpSATotNeg_mem n i)).2, fphpSATotNeg_eval,
    SAAlgComb.eval_sumList, List.map_map,
    MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv _ _), MLPoly.eval_mul]
  simp_rw [ofLit_var_bool_eval]
  have hsplit := sum_finRange_split₂ hne (fun j => if x (phpVar n i j) then (1 : Int) else 0)
  have hextra : ((List.finRange n).filter (fun j => decide (j ≠ j₁ ∧ j ≠ j₂)) |>.map fun a =>
      (SAAlgComb.ofJunta (fphpSAAxioms n)
        ((J.mul (JuntaTerm.ofLit ⟨phpVar n i j₁, true⟩)).mul
          (JuntaTerm.ofLit ⟨phpVar n i a, true⟩))).eval x).sum =
      (J.toMLPoly.eval x * (if x (phpVar n i j₁) = true then (1 : Int) else 0)) *
        ((List.finRange n).map fun j =>
          if j ≠ j₁ ∧ j ≠ j₂ then (if x (phpVar n i j) then (1 : Int) else 0) else 0).sum := by
    have hsub : ((List.finRange n).filter (fun j => decide (j ≠ j₁ ∧ j ≠ j₂)) |>.map fun a =>
        (SAAlgComb.ofJunta (fphpSAAxioms n)
          ((J.mul (JuntaTerm.ofLit ⟨phpVar n i j₁, true⟩)).mul
            (JuntaTerm.ofLit ⟨phpVar n i a, true⟩))).eval x) =
        ((List.finRange n).filter (fun j => decide (j ≠ j₁ ∧ j ≠ j₂)) |>.map
          (fun j => (J.toMLPoly.eval x * (if x (phpVar n i j₁) = true then (1 : Int) else 0)) *
            (if x (phpVar n i j) then (1 : Int) else 0))) := by
      apply List.map_congr_left; intro j _
      rw [SAAlgComb.eval_ofJunta,
        MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv _ _), MLPoly.eval_mul,
        MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_mul_equiv _ _), MLPoly.eval_mul,
        ofLit_var_bool_eval, ofLit_var_bool_eval]
    rw [hsub, sum_filter_eq_sum_ite]
    have hpull : ((List.finRange n).map fun a =>
        if decide (a ≠ j₁ ∧ a ≠ j₂) = true then
          (J.toMLPoly.eval x * (if x (phpVar n i j₁) = true then (1 : Int) else 0)) *
            (if x (phpVar n i a) then (1 : Int) else 0)
        else 0) =
        ((List.finRange n).map fun a =>
          (J.toMLPoly.eval x * (if x (phpVar n i j₁) = true then (1 : Int) else 0)) *
            (if a ≠ j₁ ∧ a ≠ j₂ then (if x (phpVar n i a) then (1 : Int) else 0) else 0)) := by
      apply List.map_congr_left; intro j _
      by_cases hj : j ≠ j₁ ∧ j ≠ j₂ <;> simp [hj]
    rw [hpull, res_map_mul_left_sum_int]
  change (J.toMLPoly.eval x * (if x (phpVar n i j₁) = true then (1 : Int) else 0)) *
      (1 - ((List.finRange n).map fun j => if x (phpVar n i j) then (1 : Int) else 0).sum) +
      ((List.finRange n).filter (fun j => decide (j ≠ j₁ ∧ j ≠ j₂)) |>.map fun a =>
        (SAAlgComb.ofJunta (fphpSAAxioms n)
          ((J.mul (JuntaTerm.ofLit ⟨phpVar n i j₁, true⟩)).mul
            (JuntaTerm.ofLit ⟨phpVar n i a, true⟩))).eval x).sum =
    -(J.toMLPoly.eval x *
      ((if x (phpVar n i j₁) = true then (1 : Int) else 0) *
       (if x (phpVar n i j₂) = true then (1 : Int) else 0)))
  rw [hextra, hsplit]
  rcases Bool.dichotomy (x (phpVar n i j₁)) with hx1 | hx1 <;>
    rcases Bool.dichotomy (x (phpVar n i j₂)) with hx2 | hx2 <;>
    simp [hx1, hx2]
  try ring

private theorem fphp1_tot_inj_sum (i₁ i₂ : Fin 2) (x : Assignment 2) :
    (fphpSATotPos 1 i₁).eval x + (fphpSATotPos 1 i₂).eval x +
      (clausePoly (phpInjectivityClause 1 i₁ i₂ 0)).eval x = -1 := by
  rw [fphpSATotPos_eval, fphpSATotPos_eval]
  dsimp only [phpInjectivityClause]
  rw [clausePoly_eval_eq, intSum_cons, intSum_cons, intSum_nil]
  have hfin1 : List.finRange 1 = [(0 : Fin 1)] := by decide
  rw [hfin1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, Lit.eval]
  rcases Bool.dichotomy (x (phpVar 1 i₁ 0)) with hx1 | hx1 <;>
    rcases Bool.dichotomy (x (phpVar 1 i₂ 0)) with hx2 | hx2 <;>
    simp [hx1, hx2]

private def fphpPathKillsAux (n : Nat) (hn : 1 ≤ n)
    (ρ : List (Fin (n + 1) × Fin n)) (s : Fin (n + 1) × Fin (n + 1)) (hnd : NodupKeys ρ)
    (hv : ∀ f : Fin (n + 1) → Fin n, (∀ p ∈ ρ, f p.1 = p.2) → s.1 ≠ s.2 ∧ f s.1 = f s.2) :
    Σ' c : SAAlgComb (fphpSAAxioms n),
      c.degBound (ρ.length + 2) ∧
      ∀ x : Assignment ((n + 1) * n),
        c.eval x = - ((ρ.foldr (fun p acc =>
          (JuntaTerm.ofLit ⟨phpVar n p.1 p.2, true⟩).mul acc)
          (JuntaTerm.one ((n + 1) * n))).toMLPoly.eval x) := by
  let litJ : Fin (n + 1) → Fin n → JuntaTerm ((n + 1) * n) :=
    fun i j => JuntaTerm.ofLit ⟨phpVar n i j, true⟩
  let J := ρ.foldr (fun p acc => (litJ p.1 p.2).mul acc) (JuntaTerm.one ((n + 1) * n))
  have hJdeg : J.deg ≤ ρ.length :=
    foldr_junta_deg_le_one litJ (fun _ _ => Nat.le_refl 1) ρ
  have hne : s.1 ≠ s.2 :=
    (hv (fun i => (ρ.lookup i).getD ⟨0, hn⟩) fun p hp => by
      simp [lookup_eq_some_of_mem hnd hp]).1
  let i₁ : Fin (n + 1) := if s.1.val < s.2.val then s.1 else s.2
  let i₂ : Fin (n + 1) := if s.1.val < s.2.val then s.2 else s.1
  have hlt : i₁.val < i₂.val := by
    dsimp only [i₁, i₂]
    split_ifs with hlt0
    · exact hlt0
    · exact Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt0) (fun h => hne (Fin.ext h.symm))
  have hverify12 : ∀ f : Fin (n + 1) → Fin n, (∀ p ∈ ρ, f p.1 = p.2) → f i₁ = f i₂ := by
    intro f hf
    have heq := (hv f hf).2
    dsimp only [i₁, i₂]; split_ifs <;> simp [heq]
  match hlu1 : ρ.lookup i₁, hlu2 : ρ.lookup i₂ with
  | some j₁, some j₂ =>
    have hj_eq : j₁ = j₂ := by
      let f₀ : Fin (n + 1) → Fin n := fun q => (ρ.lookup q).getD ⟨0, hn⟩
      have hf₀ : ∀ p ∈ ρ, f₀ p.1 = p.2 := fun p hp => by
        simp [f₀, lookup_eq_some_of_mem hnd hp]
      have h12 := hverify12 f₀ hf₀
      simpa [f₀, hlu1, hlu2] using h12
    subst hj_eq
    let injC := clausePoly (phpInjectivityClause n i₁ i₂ j₁)
    have hinj_mem : injC ∈ fphpSAAxioms n := fphpInjClause_mem n hlt j₁
    let c := SAAlgComb.add
      (SAAlgComb.ofAxiom (fphpSAAxioms n) J (findPolyIdx (fphpSAAxioms n) injC)
        (findPolyIdx_spec hinj_mem).1)
      (SAAlgComb.zero (fphpSAAxioms n))
    refine ⟨c, SAAlgComb.degBound_add (SAAlgComb.degBound_ofAxiom _ _ ?_) (SAAlgComb.degBound_zero _ _),
      fun x => ?_⟩
    · rw [(findPolyIdx_spec hinj_mem).2]
      have hm := fphpSAAxiom_maxDeg_le_one hinj_mem
      omega
    · rw [SAAlgComb.eval_add, SAAlgComb.eval_zero, Int.add_zero, SAAlgComb.eval_ofAxiom,
        (findPolyIdx_spec hinj_mem).2]
      rcases foldr_junta_eval_spec litJ ρ x with h0 | ⟨h1, hmem⟩
      · dsimp only [litJ] at h0; rw [h0]; simp
      · have hp1 : (litJ i₁ j₁).toMLPoly.eval x = 1 :=
          hmem (i₁, j₁) (mem_of_lookup_some hlu1)
        have hp2 : (litJ i₂ j₁).toMLPoly.eval x = 1 :=
          hmem (i₂, j₁) (mem_of_lookup_some hlu2)
        have hx1 : x (phpVar n i₁ j₁) = true := by
          rw [ofLit_var_bool_eval] at hp1
          cases hx : x (phpVar n i₁ j₁) <;> simp [hx] at hp1; rfl
        have hx2 : x (phpVar n i₂ j₁) = true := by
          rw [ofLit_var_bool_eval] at hp2
          cases hx : x (phpVar n i₂ j₁) <;> simp [hx] at hp2; rfl
        have hinj_ev : injC.eval x = -1 := by
          dsimp only [injC, phpInjectivityClause]
          rw [clausePoly_eval_eq, intSum_cons, intSum_cons, intSum_nil]
          simp [Lit.eval, hx1, hx2]
        dsimp only [litJ] at h1
        rw [h1, hinj_ev]; rfl
  | none, _ =>
    by_cases hn1 : n = 1
    · subst hn1
      let inj0 := clausePoly (phpInjectivityClause 1 i₁ i₂ 0)
      have htot1 := fphpSATotPos_mem 1 i₁
      have htot2 := fphpSATotPos_mem 1 i₂
      have hinj_mem := fphpInjClause_mem 1 hlt 0
      let c := SAAlgComb.add
        (SAAlgComb.ofAxiom (fphpSAAxioms 1) J (findPolyIdx _ (fphpSATotPos 1 i₁))
          (findPolyIdx_spec htot1).1)
        (SAAlgComb.add
          (SAAlgComb.ofAxiom (fphpSAAxioms 1) J (findPolyIdx _ (fphpSATotPos 1 i₂))
            (findPolyIdx_spec htot2).1)
          (SAAlgComb.ofAxiom (fphpSAAxioms 1) J (findPolyIdx _ inj0)
            (findPolyIdx_spec hinj_mem).1))
      refine ⟨c, SAAlgComb.degBound_add (SAAlgComb.degBound_ofAxiom _ _ ?_)
        (SAAlgComb.degBound_add (SAAlgComb.degBound_ofAxiom _ _ ?_)
          (SAAlgComb.degBound_ofAxiom _ _ ?_)), fun x => ?_⟩
      · rw [(findPolyIdx_spec htot1).2]; have hm := fphpSAAxiom_maxDeg_le_one htot1; omega
      · rw [(findPolyIdx_spec htot2).2]; have hm := fphpSAAxiom_maxDeg_le_one htot2; omega
      · rw [(findPolyIdx_spec hinj_mem).2]; have hm := fphpSAAxiom_maxDeg_le_one hinj_mem; omega
      · rw [SAAlgComb.eval_add, SAAlgComb.eval_add,
          SAAlgComb.eval_ofAxiom, (findPolyIdx_spec htot1).2,
          SAAlgComb.eval_ofAxiom, (findPolyIdx_spec htot2).2,
          SAAlgComb.eval_ofAxiom, (findPolyIdx_spec hinj_mem).2]
        have hsum1 := fphp1_tot_inj_sum i₁ i₂ x
        have hm : J.toMLPoly.eval x * (fphpSATotPos 1 i₁).eval x +
            (J.toMLPoly.eval x * (fphpSATotPos 1 i₂).eval x + J.toMLPoly.eval x * inj0.eval x) =
            J.toMLPoly.eval x * ((fphpSATotPos 1 i₁).eval x + (fphpSATotPos 1 i₂).eval x + inj0.eval x) := by
          ring
        change J.toMLPoly.eval x * (fphpSATotPos 1 i₁).eval x +
            (J.toMLPoly.eval x * (fphpSATotPos 1 i₂).eval x + J.toMLPoly.eval x * inj0.eval x) =
            - J.toMLPoly.eval x
        rw [hm]; dsimp only [inj0]; rw [hsum1]; ring
    · exact False.elim (by
        have h2 : 2 ≤ n := by omega
        let j0 : Fin n := ⟨0, hn⟩
        let j1 : Fin n := ⟨1, h2⟩
        have hj01 : j0 ≠ j1 := by intro h; simp [j0, j1] at h
        let f : Fin (n + 1) → Fin n := fun q =>
          if q = i₁ then (if (ρ.lookup i₂).getD j0 = j0 then j1 else j0) else (ρ.lookup q).getD j0
        have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
          have hqne : p.1 ≠ i₁ := fun h =>
            not_mem_fst_of_lookup_none hlu1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hqne]
          simp [lookup_eq_some_of_mem hnd hp]
        have h12 := hverify12 f hf
        have hne12 : i₁ ≠ i₂ := Fin.ne_of_lt hlt
        dsimp only [f] at h12
        simp only [↓reduceIte, hne12.symm] at h12
        split_ifs at h12 with hcur
        · exact hj01 (hcur ▸ h12.symm)
        · exact hcur h12.symm)
  | some _, none =>
    by_cases hn1 : n = 1
    · subst hn1
      let inj0 := clausePoly (phpInjectivityClause 1 i₁ i₂ 0)
      have htot1 := fphpSATotPos_mem 1 i₁
      have htot2 := fphpSATotPos_mem 1 i₂
      have hinj_mem := fphpInjClause_mem 1 hlt 0
      let c := SAAlgComb.add
        (SAAlgComb.ofAxiom (fphpSAAxioms 1) J (findPolyIdx _ (fphpSATotPos 1 i₁))
          (findPolyIdx_spec htot1).1)
        (SAAlgComb.add
          (SAAlgComb.ofAxiom (fphpSAAxioms 1) J (findPolyIdx _ (fphpSATotPos 1 i₂))
            (findPolyIdx_spec htot2).1)
          (SAAlgComb.ofAxiom (fphpSAAxioms 1) J (findPolyIdx _ inj0)
            (findPolyIdx_spec hinj_mem).1))
      refine ⟨c, SAAlgComb.degBound_add (SAAlgComb.degBound_ofAxiom _ _ ?_)
        (SAAlgComb.degBound_add (SAAlgComb.degBound_ofAxiom _ _ ?_)
          (SAAlgComb.degBound_ofAxiom _ _ ?_)), fun x => ?_⟩
      · rw [(findPolyIdx_spec htot1).2]; have hm := fphpSAAxiom_maxDeg_le_one htot1; omega
      · rw [(findPolyIdx_spec htot2).2]; have hm := fphpSAAxiom_maxDeg_le_one htot2; omega
      · rw [(findPolyIdx_spec hinj_mem).2]; have hm := fphpSAAxiom_maxDeg_le_one hinj_mem; omega
      · rw [SAAlgComb.eval_add, SAAlgComb.eval_add,
          SAAlgComb.eval_ofAxiom, (findPolyIdx_spec htot1).2,
          SAAlgComb.eval_ofAxiom, (findPolyIdx_spec htot2).2,
          SAAlgComb.eval_ofAxiom, (findPolyIdx_spec hinj_mem).2]
        have hsum1 := fphp1_tot_inj_sum i₁ i₂ x
        have hm : J.toMLPoly.eval x * (fphpSATotPos 1 i₁).eval x +
            (J.toMLPoly.eval x * (fphpSATotPos 1 i₂).eval x + J.toMLPoly.eval x * inj0.eval x) =
            J.toMLPoly.eval x * ((fphpSATotPos 1 i₁).eval x + (fphpSATotPos 1 i₂).eval x + inj0.eval x) := by
          ring
        change J.toMLPoly.eval x * (fphpSATotPos 1 i₁).eval x +
            (J.toMLPoly.eval x * (fphpSATotPos 1 i₂).eval x + J.toMLPoly.eval x * inj0.eval x) =
            - J.toMLPoly.eval x
        rw [hm]; dsimp only [inj0]; rw [hsum1]; ring
    · exact False.elim (by
        have h2 : 2 ≤ n := by omega
        let j0 : Fin n := ⟨0, hn⟩
        let j1 : Fin n := ⟨1, h2⟩
        have hj01 : j0 ≠ j1 := by intro h; simp [j0, j1] at h
        let f : Fin (n + 1) → Fin n := fun q =>
          if q = i₂ then (if (ρ.lookup i₁).getD j0 = j0 then j1 else j0) else (ρ.lookup q).getD j0
        have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
          have hqne : p.1 ≠ i₂ := fun h =>
            not_mem_fst_of_lookup_none hlu2 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hqne]
          simp [lookup_eq_some_of_mem hnd hp]
        have h12 := hverify12 f hf
        have hne12 : i₁ ≠ i₂ := Fin.ne_of_lt hlt
        dsimp only [f] at h12
        simp only [↓reduceIte, hne12] at h12
        split_ifs at h12 with hcur
        · exact hj01 (hcur ▸ h12)
        · exact hcur h12)

private theorem fphpExtendTotalAux (n : Nat) (hn : 1 ≤ n)
    (ρ : List (Fin (n + 1) × Fin n)) (hnd : NodupKeys ρ) :
    ∃ f : Fin (n + 1) → Fin n, ∀ p ∈ ρ, f p.1 = p.2 :=
  ⟨fun i => (ρ.lookup i).getD ⟨0, hn⟩, fun p hp => by
    simp [lookup_eq_some_of_mem hnd hp]⟩

/-- Sherali–Adams query-domain instance for Functional Pigeonhole `FPHP_n` (`1 ≤ n`). -/
def fphpSAQueryDomain (n : Nat) (hn : 1 ≤ n) :
    SAQueryDomain (fphpSAAxioms n) (pigeonProblem n) where
  ansList := List.finRange n
  ansComplete := List.mem_finRange
  litJunta i j := JuntaTerm.ofLit ⟨phpVar n i j, true⟩
  litDeg _ _ := Nat.le_refl 1
  partPos := fphpPartPos
  partPosDeg := fphpPartPos_deg
  partPos_eq := fphpPartPos_eq
  partNeg := fphpPartNeg
  partNegDeg := fphpPartNeg_deg
  partNeg_eq := fphpPartNeg_eq
  conflictNeg J i j₁ j₂ _hne := fphpConflictNeg J i j₁ j₂
  conflictNegDeg J i j₁ j₂ _hne := fphpConflictNeg_deg J i j₁ j₂
  conflictNeg_eq := fphpConflictNeg_eq
  extendTotal ρ hnd := fphpExtendTotalAux n hn ρ hnd
  pathKills ρ s hnd hv := fphpPathKillsAux n hn ρ s hnd hv

private theorem cnfAnsCompleteAux (b : Bool) : b ∈ ([false, true] : List Bool) := by
  cases b <;> simp

private theorem cnfPartSumAux {n : Nat} (v : Fin n) (x : Assignment n) :
    (([false, true] : List Bool).map fun b =>
      (JuntaTerm.ofLit ⟨v, b⟩).toMLPoly.eval x).sum = 1 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
  rw [ofLit_var_bool_eval, ofLit_var_bool_eval]
  cases x v <;> simp

private theorem cnfConflictZeroAux {n : Nat} (v : Fin n) (b₁ b₂ : Bool) (hne : b₁ ≠ b₂)
    (x : Assignment n) :
    (JuntaTerm.ofLit ⟨v, b₁⟩).toMLPoly.eval x * (JuntaTerm.ofLit ⟨v, b₂⟩).toMLPoly.eval x = 0 := by
  rw [ofLit_var_bool_eval, ofLit_var_bool_eval]
  cases b₁ <;> cases b₂ <;> simp_all

private theorem cnfExtendTotalAux {n : Nat} (ρ : List (Fin n × Bool)) (hnd : NodupKeys ρ) :
    ∃ f : Fin n → Bool, ∀ p ∈ ρ, f p.1 = p.2 :=
  ⟨fun v => (ρ.lookup v).getD false, fun p hp => by simp [lookup_eq_some_of_mem hnd hp]⟩

private def cnfPathKillsAux {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (ρ : List (Fin n × Bool)) (s : Fin cnf.length) (hnd : NodupKeys ρ)
    (hv : ∀ f : Fin n → Bool, (∀ p ∈ ρ, f p.1 = p.2) →
      (cnfSearchProblem cnf hunsat).Verify f s) :
    Σ' comb : SAAlgComb (cnf.map clausePoly),
      comb.degBound (ρ.length + 2) ∧
        ∀ x : Assignment n, comb.eval x =
          -((ρ.foldr (fun p acc => (JuntaTerm.ofLit ⟨p.1, p.2⟩).mul acc)
            (JuntaTerm.one n)).toMLPoly.eval x) := by
  let axioms := cnf.map clausePoly
  let litJ : Fin n → Bool → JuntaTerm n := fun v b => JuntaTerm.ofLit ⟨v, b⟩
  let J := ρ.foldr (fun p acc => (litJ p.1 p.2).mul acc) (JuntaTerm.one n)
  have hJdeg : J.deg ≤ ρ.length :=
    foldr_junta_deg_le_one litJ (fun _ _ => Nat.le_refl 1) ρ
  have hs : s.val < axioms.length := by simp [axioms, s.isLt]
  have hget : axioms.getD s.val (MLPoly.zero n) = clausePoly cnf[s.val] := by
    simp [axioms, List.getD_eq_getElem?_getD, s.isLt]
  refine ⟨SAAlgComb.ofAxiom axioms J s.val hs, SAAlgComb.degBound_ofAxiom _ _ ?_, fun x => ?_⟩
  · rw [hget]
    have hc : (clausePoly cnf[s.val]).maxDeg ≤ 1 :=
      le_trans (clausePoly_maxDeg_le cnf[s.val]) (by dsimp only [clauseAxDeg]; split_ifs <;> omega)
    omega
  · rw [SAAlgComb.eval_ofAxiom, hget]
    rcases foldr_junta_eval_spec litJ ρ x with h0 | ⟨h1, hmem⟩
    · change J.toMLPoly.eval x = 0 at h0
      rw [h0]; simp
    · change J.toMLPoly.eval x = 1 at h1
      have hfalse : ∀ l ∈ cnf[s.val], l.eval x = false := fun l hl => by
        match hlu : ρ.lookup l.var with
        | none =>
          exfalso
          let f : Fin n → Bool := fun v => if v = l.var then l.sign else (ρ.lookup v).getD false
          have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
            have hne : p.1 ≠ l.var := fun h =>
              not_mem_fst_of_lookup_none hlu (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
            dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]
            simp [lookup_eq_some_of_mem hnd hp]
          have hcf := hv f hf
          have hlt : l.eval f = true := by simp [Lit.eval, f]
          have hct : cnf[s.val].eval f = true :=
            (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, hlt⟩
          dsimp only [cnfSearchProblem] at hcf; rw [hct] at hcf; cases hcf
        | some b =>
          by_cases hb : b = l.sign
          · exfalso
            let f : Fin n → Bool := fun v => (ρ.lookup v).getD false
            have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by simp [f, lookup_eq_some_of_mem hnd hp]
            have hcf := hv f hf
            have hlt : l.eval f = true := by simp [Lit.eval, f, hlu, hb]
            have hct : cnf[s.val].eval f = true :=
              (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, hlt⟩
            dsimp only [cnfSearchProblem] at hcf; rw [hct] at hcf; cases hcf
          · have hp := hmem (l.var, b) (mem_of_lookup_some hlu)
            rw [ofLit_var_bool_eval] at hp
            have hxb : x l.var = b := by
              cases hx : x l.var <;> cases b <;> simp [hx] at hp <;> rfl
            rw [Lit.eval, hxb]
            cases b <;> cases hs' : l.sign <;> simp_all
      have hzero : intSum cnf[s.val] (fun l => if l.eval x then (1 : Int) else 0) = 0 := by
        have : ∀ ls : Clause n, (∀ l ∈ ls, l.eval x = false) →
            intSum ls (fun l => if l.eval x then (1 : Int) else 0) = 0 := fun ls hls => by
          induction ls with
          | nil => exact intSum_nil _
          | cons l rest ihr =>
            rw [intSum_cons, hls l List.mem_cons_self]
            simp [ihr fun y hy => hls y (List.mem_cons_of_mem _ hy)]
        exact this cnf[s.val] hfalse
      rw [h1, clausePoly_eval_eq, hzero]; ring

/-- Sherali–Adams query-domain instance for `cnfSearchProblem cnf hunsat`. -/
def cnfSAQueryDomain {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    SAQueryDomain (cnf.map clausePoly) (cnfSearchProblem cnf hunsat) where
  ansList := [false, true]
  ansComplete := cnfAnsCompleteAux
  litJunta v b := JuntaTerm.ofLit ⟨v, b⟩
  litDeg _ _ := Nat.le_refl 1
  partPos _ := SAAlgComb.zero (cnf.map clausePoly)
  partPosDeg _ := SAAlgComb.degBound_zero _ _
  partPos_eq v x := by
    have h := cnfPartSumAux (n := n) v x
    rw [SAAlgComb.eval_zero]
    exact (sub_eq_zero.mpr h).symm
  partNeg _ := SAAlgComb.zero (cnf.map clausePoly)
  partNegDeg _ := SAAlgComb.degBound_zero _ _
  partNeg_eq v x := by
    have h := cnfPartSumAux (n := n) v x
    rw [SAAlgComb.eval_zero]
    have h1 : (0 : Int) = 1 - 1 := by omega
    exact h1.trans (congrArg (1 - ·) h).symm
  conflictNeg _ _ _ _ _ := SAAlgComb.zero (cnf.map clausePoly)
  conflictNegDeg _ _ _ _ _ := SAAlgComb.degBound_zero _ _
  conflictNeg_eq _ v b₁ b₂ hne x := by
    rw [SAAlgComb.eval_zero, cnfConflictZeroAux v b₁ b₂ hne x]; simp
  extendTotal ρ hnd := cnfExtendTotalAux ρ hnd
  pathKills ρ s hnd hv := cnfPathKillsAux cnf hunsat ρ s hnd hv

private theorem mlPoly_eval_const_of_maxDeg_zero {n : Nat} {p : MLPoly n}
    (hp : p.maxDeg = 0) (a b : Assignment n) : p.eval a = p.eval b := by
  suffices hs : ∀ ts : List (Monomial n × Int),
      (∀ mc ∈ ts, mc.2 = 0 ∨ mc.1.deg = 0) →
      intSum ts (fun mc => if mc.1.eval a then mc.2 else 0) =
        intSum ts (fun mc => if mc.1.eval b then mc.2 else 0) by
    apply hs
    intro mc hmc
    by_cases hc : mc.2 = 0
    · exact Or.inl hc
    · right; exact Nat.eq_zero_of_le_zero (hp ▸ MLPoly.deg_le_maxDeg_of_mem hmc hc)
  intro ts hts
  induction ts with
  | nil => simp [intSum_nil]
  | cons mc rest ih =>
    rw [intSum_cons, intSum_cons]
    have hrest := ih fun y hy => hts y (List.mem_cons_of_mem _ hy)
    rcases hts mc List.mem_cons_self with h0 | hd0
    · simp [h0, hrest]
    · have hvars : mc.1.vars = [] := List.eq_nil_of_length_eq_zero hd0
      have heva : mc.1.eval a = true := by simp [Monomial.eval, hvars]
      have hevb : mc.1.eval b = true := by simp [Monomial.eval, hvars]
      rw [heva, hevb, hrest]

private theorem clausePoly_nonneg_of_maxDeg_zero {n : Nat} (c : Clause n)
    (hne : c ≠ []) (hm0 : (clausePoly c).maxDeg = 0) (a : Assignment n) :
    0 ≤ (clausePoly c).eval a := by
  by_contra hlt
  have hfalse : c.eval a = false := by
    by_contra ht
    have ht' : c.eval a = true := Bool.eq_true_of_not_eq_false ht
    exact hlt (clausePoly_eval_nonneg c a ht')
  obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil c hne
  let a' : Assignment n := fun v => if v = l₀.var then l₀.sign else a v
  have hl'_true : l₀.eval a' = true := by simp [Lit.eval, a']
  have hc'_true : c.eval a' = true := (Clause.eval_eq_true_iff c a').mpr ⟨l₀, hl₀, hl'_true⟩
  have hnn : 0 ≤ (clausePoly c).eval a' := clausePoly_eval_nonneg c a' hc'_true
  have heq := mlPoly_eval_const_of_maxDeg_zero hm0 a a'
  omega

/-- Convert a general polynomial Sherali–Adams refutation `SAPolyProof (cnf.map clausePoly)`
into a degree-non-increasing `SAProof cnf`. -/
def saPolyProof_to_saProof_cnf {n : Nat} {cnf : CNF n}
    (π : SAPolyProof (cnf.map clausePoly)) :
    { σ : SAProof cnf // σ.degree ≤ π.degree } := by
  let splitAx : SAPolyAxTerm n → Option (SAAxiomTerm n) × Option (SAJuntaTerm n) := fun t =>
    let c := cnf.getD t.axIdx []
    if c.isEmpty then (some ⟨t.coeff, t.junta, c⟩, none)
    else if (clausePoly c).maxDeg = 0 then
      let k := (clausePoly c).eval (fun _ => false)
      (none, some ⟨t.coeff * k.toNat, t.junta⟩)
    else (some ⟨t.coeff, t.junta, c⟩, none)
  let axTerms : List (SAAxiomTerm n) := π.axiomTerms.filterMap (fun t => (splitAx t).1)
  let juTerms : List (SAJuntaTerm n) :=
    π.axiomTerms.filterMap (fun t => (splitAx t).2) ++ π.juntaTerms
  have hax_valid : axTerms.all (fun t => decide (t.clause ∈ cnf)) = true := by
    rw [List.all_eq_true]
    intro a ha
    dsimp only [axTerms] at ha
    obtain ⟨t, ht, hsome⟩ := List.mem_filterMap.mp ha
    have hidx : t.axIdx < cnf.length := by
      have := List.all_eq_true.mp π.indices_valid t ht
      simpa using of_decide_eq_true this
    dsimp only [splitAx] at hsome
    split_ifs at hsome <;> simp only [Option.some.injEq] at hsome <;> subst hsome <;>
      exact decide_eq_true (res_mem_getD_mem cnf t.axIdx [] hidx)
  have heval_eq : ∀ a : Assignment n,
      (saCombPoly axTerms juTerms).eval a =
        ((π.axiomTerms.foldr
            (fun t acc => ((t.junta.toMLPoly.mul ((cnf.map clausePoly).getD t.axIdx
              (MLPoly.zero n))).scale t.coeff).add acc)
            (MLPoly.zero n)).add
          (π.juntaTerms.foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
            (MLPoly.zero n))).eval a := by
    intro a
    have foldr_ax : ∀ (ts : List (SAPolyAxTerm n)),
        (∀ t ∈ ts, t.axIdx < cnf.length) →
        ((ts.filterMap fun t => (splitAx t).1).foldr
            (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
            (MLPoly.zero n)).eval a +
          ((ts.filterMap fun t => (splitAx t).2).foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
            (MLPoly.zero n)).eval a =
          (ts.foldr
            (fun t acc => ((t.junta.toMLPoly.mul ((cnf.map clausePoly).getD t.axIdx
              (MLPoly.zero n))).scale t.coeff).add acc)
            (MLPoly.zero n)).eval a := by
      intro ts hts
      induction ts with
      | nil => simp [MLPoly.eval_zero]
      | cons t rest ih =>
        have ht_lt : t.axIdx < cnf.length := hts t List.mem_cons_self
        have ih' := ih fun y hy => hts y (List.mem_cons_of_mem _ hy)
        have hget : (cnf.map clausePoly).getD t.axIdx (MLPoly.zero n) =
            clausePoly (cnf.getD t.axIdx []) := by
          simp [List.getD_eq_getElem?_getD, ht_lt]
        dsimp only [splitAx] at *
        by_cases he : (cnf.getD t.axIdx []).isEmpty
        · have hsp1 : (splitAx t).1 = some ⟨t.coeff, t.junta, cnf.getD t.axIdx []⟩ := by
            dsimp only [splitAx]; split_ifs; rfl
          have hsp2 : (splitAx t).2 = none := by
            dsimp only [splitAx]; split_ifs; rfl
          rw [List.filterMap_cons, List.filterMap_cons, hsp1, hsp2]
          simp only [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, MLPoly.eval_mul, hget]
          omega
        · by_cases hm0 : (clausePoly (cnf.getD t.axIdx [])).maxDeg = 0
          · have hsp1 : (splitAx t).1 = none := by
              dsimp only [splitAx]; split_ifs; rfl
            have hsp2 : (splitAx t).2 =
                some ⟨t.coeff * ((clausePoly (cnf.getD t.axIdx [])).eval (fun _ => false)).toNat,
                  t.junta⟩ := by
              dsimp only [splitAx]; split_ifs; rfl
            rw [List.filterMap_cons, List.filterMap_cons, hsp1, hsp2]
            have hne : cnf.getD t.axIdx [] ≠ [] := fun hn => by rw [hn] at he; simp at he
            have hnn := clausePoly_nonneg_of_maxDeg_zero _ hne hm0 (fun _ => false)
            have hconst := mlPoly_eval_const_of_maxDeg_zero hm0 a (fun _ => false)
            have hk : ((clausePoly (cnf.getD t.axIdx [])).eval (fun _ => false)).toNat =
                (clausePoly (cnf.getD t.axIdx [])).eval (fun _ => false) := Int.toNat_of_nonneg hnn
            simp only [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, MLPoly.eval_mul, hget,
              Nat.cast_mul, hk, hconst]
            linarith
          · have hsp1 : (splitAx t).1 = some ⟨t.coeff, t.junta, cnf.getD t.axIdx []⟩ := by
              dsimp only [splitAx]; split_ifs; rfl
            have hsp2 : (splitAx t).2 = none := by
              dsimp only [splitAx]; split_ifs; rfl
            rw [List.filterMap_cons, List.filterMap_cons, hsp1, hsp2]
            simp only [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, MLPoly.eval_mul, hget]
            omega
    dsimp only [saCombPoly, axTerms, juTerms]
    have foldr_app : ∀ xs ys : List (SAJuntaTerm n),
        ((xs ++ ys).foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
            (MLPoly.zero n)).eval a =
          (xs.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).eval a +
            (ys.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).eval a := by
      intro xs ys
      induction xs with
      | nil => simp [MLPoly.eval_zero]
      | cons x rest ih =>
        simp only [List.cons_append, List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, ih]; omega
    rw [MLPoly.eval_add, foldr_app, MLPoly.eval_add]
    have hsplit := foldr_ax π.axiomTerms fun t ht => by
      have := List.all_eq_true.mp π.indices_valid t ht
      simpa using of_decide_eq_true this
    omega
  let σ : SAProof cnf :=
    { denom := π.denom
      denom_pos := π.denom_pos
      axiomTerms := axTerms
      juntaTerms := juTerms
      clauses_valid := hax_valid
      refutes := res_equivBool_of_eval_eq fun a => by
        rw [heval_eq a, MLPoly.eval_eq_of_equiv ((MLPoly.equivBool_eq_true_iff _ _).mp π.refutes) a] }
  have hdeg : σ.degree ≤ π.degree := by
    have hpi := (SAPolyProof.degree_le_iff π π.degree).mp (Nat.le_refl _)
    rw [SAProof.degree, saCombDegree_le_iff]
    refine ⟨fun a ha => ?_, fun h hh => ?_⟩
    · dsimp only [σ, axTerms] at ha
      obtain ⟨t, ht, hsome⟩ := List.mem_filterMap.mp ha
      have hidx : t.axIdx < cnf.length := by
        have := List.all_eq_true.mp π.indices_valid t ht; simpa using of_decide_eq_true this
      have hget : (cnf.map clausePoly).getD t.axIdx (MLPoly.zero n) =
          clausePoly (cnf.getD t.axIdx []) := by
        simp [List.getD_eq_getElem?_getD, hidx]
      have htd := hpi.1 t ht
      rw [hget] at htd
      dsimp only [splitAx] at hsome
      split_ifs at hsome with he hm0 <;> simp only [Option.some.injEq] at hsome <;> subst hsome
      · have hnil : cnf.getD t.axIdx [] = [] := List.isEmpty_iff.mp he
        have hca : clauseAxDeg (cnf.getD t.axIdx []) = 0 := by rw [hnil]; rfl
        dsimp only; rw [hca]; omega
      · have hm1 : 1 ≤ (clausePoly (cnf.getD t.axIdx [])).maxDeg := Nat.pos_of_ne_zero hm0
        have hca : clauseAxDeg (cnf.getD t.axIdx []) = 1 := by
          dsimp only [clauseAxDeg]; rw [ite_eq_right_iff.mpr fun h => absurd h he]
        dsimp only; rw [hca]; omega
    · dsimp only [σ, juTerms] at hh
      rcases List.mem_append.mp hh with h1 | h2
      · obtain ⟨t, ht, hsome⟩ := List.mem_filterMap.mp h1
        dsimp only [splitAx] at hsome
        split_ifs at hsome
        simp only [Option.some.injEq] at hsome
        subst hsome
        exact le_trans (Nat.le_add_right _ _) (hpi.1 t ht)
      · exact hpi.2 h h2
  exact ⟨σ, hdeg⟩

/-- **BCEIP Specialization (`Pigeon → PPADS → SA`):**
A `QueryReduces qd sd (pigeonProblem n) (sinkOfLineProblem m)` (`1 ≤ n`) yields a static
Sherali–Adams refutation of `fphpSAAxioms n` of degree at most `4 * qd + sd + 2`. -/
theorem pigeon_queryRed_to_ppads_yields_sa_deg {n qd sd m : Nat} (hn : 1 ≤ n)
    (r : QueryReduces qd sd (pigeonProblem n) (sinkOfLineProblem m)) :
    ∃ π : SAPolyProof (fphpSAAxioms n), π.degree ≤ 4 * qd + sd + 2 := by
  let _ : DecidableEq (pigeonProblem n).Q := inferInstanceAs (DecidableEq (Fin (n + 1)))
  let _ : DecidableEq (pigeonProblem n).Ans := inferInstanceAs (DecidableEq (Fin n))
  let res := queryRed_to_sinkOfLine_yields_saPoly (fphpSAQueryDomain n hn) r
  exact ⟨res.1, res.2⟩

/-- **BCEIP Degree Lower Bound Corollary (`Pigeon ≰ PPADS`):**
Every query reduction `pigeonProblem n → sinkOfLineProblem m` (`1 ≤ n`) obeys
`n ≤ 4 * qd + sd + 2`. -/
theorem pigeon_queryRed_to_ppads_lower_bound {n qd sd m : Nat} (hn : 1 ≤ n)
    (r : QueryReduces qd sd (pigeonProblem n) (sinkOfLineProblem m)) :
    n ≤ 4 * qd + sd + 2 := by
  obtain ⟨π, hdeg⟩ := pigeon_queryRed_to_ppads_yields_sa_deg hn r
  exact le_trans (fphp_saPoly_degree_lower_bound n π) hdeg

/-- **BCEIP Specialization (`Pigeon → PPAD → SA`):**
A `QueryReduces qd sd (pigeonProblem n) (endOfLineProblem m)` (`1 ≤ n`) yields a static
Sherali–Adams refutation of `fphpSAAxioms n` of degree at most `4 * qd + sd + 2`. -/
theorem pigeon_queryRed_to_ppad_yields_sa_deg {n qd sd m : Nat} (hn : 1 ≤ n)
    (r : QueryReduces qd sd (pigeonProblem n) (endOfLineProblem m)) :
    ∃ π : SAPolyProof (fphpSAAxioms n), π.degree ≤ 4 * qd + sd + 2 := by
  have r' : QueryReduces qd sd (pigeonProblem n) (sinkOfLineProblem m) :=
    QueryReduces.mono (by omega) (by omega) (QueryReduces.transExact r (ppad_reduces_to_ppads m))
  exact pigeon_queryRed_to_ppads_yields_sa_deg hn r'

/-- **BCEIP Degree Lower Bound Corollary (`Pigeon ≰ PPAD`):**
Every query reduction `pigeonProblem n → endOfLineProblem m` (`1 ≤ n`) obeys
`n ≤ 4 * qd + sd + 2`. -/
theorem pigeon_queryRed_to_ppad_lower_bound {n qd sd m : Nat} (hn : 1 ≤ n)
    (r : QueryReduces qd sd (pigeonProblem n) (endOfLineProblem m)) :
    n ≤ 4 * qd + sd + 2 := by
  obtain ⟨π, hdeg⟩ := pigeon_queryRed_to_ppad_yields_sa_deg hn r
  exact le_trans (fphp_saPoly_degree_lower_bound n π) hdeg

/-- **BCEIP Specialization (`Search(CNF) → PPADS → SA`):**
Any query reduction `cnfSearchProblem cnf hunsat → sinkOfLineProblem m` produces an explicit
CNF Sherali–Adams refutation `SAProof cnf` of degree at most `4 * qd + sd + 2`. -/
theorem cnf_queryRed_to_ppads_yields_sa_deg {n qd sd m : Nat}
    {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (r : QueryReduces qd sd (cnfSearchProblem cnf hunsat) (sinkOfLineProblem m)) :
    ∃ π : SAProof cnf, π.degree ≤ 4 * qd + sd + 2 := by
  let _ : DecidableEq (cnfSearchProblem cnf hunsat).Q := inferInstanceAs (DecidableEq (Fin n))
  let _ : DecidableEq (cnfSearchProblem cnf hunsat).Ans := inferInstanceAs (DecidableEq Bool)
  let res := queryRed_to_sinkOfLine_yields_saPoly (cnfSAQueryDomain cnf hunsat) r
  let conv := saPolyProof_to_saProof_cnf res.1
  exact ⟨conv.1, le_trans conv.2 res.2⟩

/-- **BCEIP Specialization (`Search(CNF) → PPAD → SA`):**
Any query reduction `cnfSearchProblem cnf hunsat → endOfLineProblem m` produces an explicit
CNF Sherali–Adams refutation `SAProof cnf` of degree at most `4 * qd + sd + 2`. -/
theorem cnf_queryRed_to_ppad_yields_sa_deg {n qd sd m : Nat}
    {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (r : QueryReduces qd sd (cnfSearchProblem cnf hunsat) (endOfLineProblem m)) :
    ∃ π : SAProof cnf, π.degree ≤ 4 * qd + sd + 2 :=
  cnf_queryRed_to_ppads_yields_sa_deg hunsat
    (QueryReduces.mono (by omega) (by omega) (QueryReduces.transExact r (ppad_reduces_to_ppads m)))

/-! ## Section 2: Monotonic `DAGArena`, `ResQueryDomain`, and Generic `Iter` → `DAGRes` Compiler -/

private theorem dagStepsValid_append {V : Nat} (cnf : CNF V) (acc : List (Clause V))
    (xs ys : List (DAGResStep V)) :
    dagStepsValid cnf acc (xs ++ ys) =
      (dagStepsValid cnf acc xs && dagStepsValid cnf (acc ++ xs.map DAGResStep.clause) ys) := by
  induction xs generalizing acc with
  | nil => simp [dagStepsValid]
  | cons x rest ih =>
    rw [List.cons_append, dagStepsValid, ih, ← Bool.and_assoc]
    conv_rhs => rw [dagStepsValid, List.map_cons]
    simp only [List.append_assoc, List.singleton_append]

/-- Monotonic DAG Resolution step accumulator preserving validity and clause indices. -/
structure DAGArena {V : Nat} (cnf : CNF V) where
  -- Sequence of DAG Resolution steps emitted so far.
  steps : List (DAGResStep V)
  -- Cached clause list equal to `steps.map DAGResStep.clause`.
  clauses : List (Clause V)
  -- Consistency invariant linking `clauses` and `steps`.
  hclauses : clauses = steps.map DAGResStep.clause
  -- Soundness invariant: all accumulated steps are valid from `[]`.
  hvalid : dagStepsValid cnf [] steps = true

namespace DAGArena

/-- Empty DAG Resolution arena. -/
def empty {V : Nat} (cnf : CNF V) : DAGArena cnf where
  steps := []
  clauses := []
  hclauses := rfl
  hvalid := rfl

/-- Arena extension relation: every previously derived clause stays at the same index. -/
def Extends {V : Nat} {cnf : CNF V} (A B : DAGArena cnf) : Prop :=
  ∀ i : Nat, ∀ c : Clause V, A.clauses[i]? = some c → B.clauses[i]? = some c

/-- Reflexivity of `DAGArena.Extends`. -/
theorem extends_refl {V : Nat} {cnf : CNF V} (A : DAGArena cnf) : A.Extends A :=
  fun _ _ h => h

/-- Transitivity of `DAGArena.Extends`. -/
theorem extends_trans {V : Nat} {cnf : CNF V} {A B C : DAGArena cnf}
    (hAB : A.Extends B) (hBC : B.Extends C) : A.Extends C :=
  fun i c h => hBC i c (hAB i c h)

/-- Append a single valid step `s` to `A`. -/
def push {V : Nat} {cnf : CNF V} (A : DAGArena cnf) (s : DAGResStep V)
    (hs : s.isValid cnf A.clauses = true) : DAGArena cnf where
  steps := A.steps ++ [s]
  clauses := A.clauses ++ [s.clause]
  hclauses := by rw [List.map_append, List.map_singleton, A.hclauses]
  hvalid := by
    rw [dagStepsValid_append, A.hvalid, Bool.true_and, List.nil_append, ← A.hclauses]
    simp [dagStepsValid, hs]

/-- `A` extends to `A.push s hs`. -/
theorem extends_push {V : Nat} {cnf : CNF V} (A : DAGArena cnf) (s : DAGResStep V)
    (hs : s.isValid cnf A.clauses = true) : A.Extends (A.push s hs) := by
  intro i c hc
  dsimp only [push]
  have hlt : i < A.clauses.length := by
    cases h : A.clauses[i]? with
    | none => rw [h] at hc; cases hc
    | some _ => exact (List.getElem?_eq_some_iff.mp hc).1
  rw [List.getElem?_append_left hlt]
  exact hc

/-- Index of the newly pushed step in `A.push s hs`. -/
theorem clauses_push_last {V : Nat} {cnf : CNF V} (A : DAGArena cnf) (s : DAGResStep V)
    (hs : s.isValid cnf A.clauses = true) :
    (A.push s hs).clauses[A.clauses.length]? = some s.clause := by
  dsimp only [push]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Step count increases by `1` on `A.push s hs`. -/
theorem steps_length_push {V : Nat} {cnf : CNF V} (A : DAGArena cnf) (s : DAGResStep V)
    (hs : s.isValid cnf A.clauses = true) :
    (A.push s hs).steps.length = A.steps.length + 1 := by
  simp [push]

end DAGArena

/-- Output bundle for monotonic DAG Resolution compilation. -/
structure DAGCompileRes {V : Nat} {cnf : CNF V} (A : DAGArena cnf)
    (bound : Nat) (tgt : Clause V) where
  -- Extended arena containing `tgt`.
  arena : DAGArena cnf
  -- Extension witness from `A` to `arena`.
  ext : A.Extends arena
  -- Step-count upper bound.
  steps_le : arena.steps.length ≤ A.steps.length + bound
  -- Index of `tgt` in `arena.clauses`.
  idx : Nat
  -- Exact lookup witness at `idx`.
  hit : arena.clauses[idx]? = some tgt

/-- Query-domain interface for compiling Query-`TFNP` (`PLS`) reductions into general `DAGRes`. -/
structure ResQueryDomain {V : Nat} (cnf : CNF V) (P : QueryTFNPProblem) where
  -- Exhaustive nonempty finite list of possible oracle answers `P.Ans`.
  ansList : List P.Ans
  -- Completeness of `ansList`.
  ansComplete : ∀ a : P.Ans, a ∈ ansList
  -- Nonemptiness of `ansList`.
  ansNonempty : 1 ≤ ansList.length
  -- Negated literal encoding `(q, a)` (`x_q = a` falsifies `negLitOf q a`).
  negLitOf : P.Q → P.Ans → Lit V
  -- Oracle reconstruction: every `NodupKeys` transcript extends to a total oracle.
  extendTotal : ∀ (ρ : List (P.Q × P.Ans)), NodupKeys ρ → ∃ f : P.Q → P.Ans, ∀ p ∈ ρ, f p.1 = p.2
  -- Maximum number of DAG steps emitted by `mergeStep`.
  mergeCost : Nat
  -- Combine derived negated-transcript clauses across all `a ∈ ansList` back to `negClause ρ`.
  mergeStep : ∀ (A : DAGArena cnf) (q : P.Q) (ρ : List (P.Q × P.Ans))
    (idxOf : P.Ans → Nat),
    (∀ a ∈ ansList, A.clauses[idxOf a]? = some (((q, a) :: ρ).map fun p => negLitOf p.1 p.2)) →
    DAGCompileRes A mergeCost (ρ.map fun p => negLitOf p.1 p.2)
  -- Maximum number of DAG steps emitted by `killLeaf` (`≥ 1`).
  leafCost : Nat
  -- Lower bound `1 ≤ leafCost` so weakening cost `1` is uniformly dominated.
  one_le_leafCost : 1 ≤ leafCost
  -- Derive the falsifying clause of `ρ` whenever solution `s` verifies on all extensions of `ρ`.
  killLeaf : ∀ (A : DAGArena cnf) (ρ : List (P.Q × P.Ans)) (s : P.Sol), NodupKeys ρ →
    (∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) → P.Verify f s) →
    DAGCompileRes A leafCost (ρ.map fun p => negLitOf p.1 p.2)

/-- Negated clause encoding partial transcript `ρ` under `dom : ResQueryDomain cnf P`. -/
def resNegClause {V : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    (dom : ResQueryDomain cnf P) (ρ : List (P.Q × P.Ans)) : Clause V :=
  ρ.map fun p => dom.negLitOf p.1 p.2

private theorem resNegClause_subset {V : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    (dom : ResQueryDomain cnf P) {ρ₁ ρ₂ : List (P.Q × P.Ans)} (hsub : ρ₁ ⊆ ρ₂) :
    ∀ l ∈ resNegClause dom ρ₁, l ∈ resNegClause dom ρ₂ := by
  intro l hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  exact List.mem_map.mpr ⟨p, hsub hp, rfl⟩

private def sumPow (B : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 1 + B * sumPow B d

private theorem sumPow_lt_pow {B d : Nat} (hB : 2 ≤ B) : sumPow B d + 1 ≤ B ^ d := by
  induction d with
  | zero => simp [sumPow]
  | succ d ih =>
    dsimp only [sumPow, Nat.pow_succ]
    have hmul : B * (sumPow B d + 1) ≤ B * B ^ d := Nat.mul_le_mul_left B ih
    have heq : B * (sumPow B d + 1) = B * sumPow B d + B := by ring
    rw [heq] at hmul
    rw [Nat.mul_comm (B ^ d) B]
    omega

private theorem sumPow_one_lt_pow2 (d : Nat) : sumPow 1 d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => simp [sumPow]
  | succ d ih => dsimp only [sumPow, Nat.pow_succ]; omega

private theorem sumPow_le (B d : Nat) : sumPow B d ≤ (max B 2) ^ d := by
  by_cases hB : 2 ≤ B
  · have hmax : max B 2 = B := max_eq_left hB
    rw [hmax]
    exact Nat.le_trans (Nat.le_succ _) (sumPow_lt_pow hB)
  · have hB1 : B ≤ 1 := by omega
    have hmax : max B 2 = 2 := max_eq_right (by omega)
    rw [hmax]
    have hsp : sumPow B d ≤ sumPow 1 d := by
      induction d with
      | zero => simp [sumPow]
      | succ d ih =>
        dsimp only [sumPow]
        exact Nat.add_le_add_left (Nat.mul_le_mul hB1 ih) 1
    have h1 := sumPow_one_lt_pow2 d
    omega

private theorem iterList_cons_steps_le {n0 n1 n2 len c : Nat}
    (h1 : n1 ≤ n0 + c) (h2 : n2 ≤ n1 + len * c) :
    n2 ≤ n0 + (len + 1) * c := by
  rw [Nat.add_mul, Nat.one_mul]; omega

private structure DAGBranchRes {V : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    (dom : ResQueryDomain cnf P) (q : P.Q) (ρ₀ : List (P.Q × P.Ans))
    (A : DAGArena cnf) (bound : Nat) (as : List P.Ans) where
  arena : DAGArena cnf
  ext : A.Extends arena
  steps_le : arena.steps.length ≤ A.steps.length + bound
  idxOf : P.Ans → Nat
  hit : ∀ a ∈ as, arena.clauses[idxOf a]? = some (resNegClause dom ((q, a) :: ρ₀))

private theorem dagRes_compileBranchLoop_hit {V : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Ans] (dom : ResQueryDomain cnf P) (q : P.Q) (ρ₀ : List (P.Q × P.Ans))
    {A₁ A₂ : DAGArena cnf} (h12 : A₁.Extends A₂) (a : P.Ans) (rest : List P.Ans)
    (idx₁ : Nat) (hidx₁ : A₁.clauses[idx₁]? = some (resNegClause dom ((q, a) :: ρ₀)))
    (idxOf₂ : P.Ans → Nat)
    (hhit₂ : ∀ b ∈ rest, A₂.clauses[idxOf₂ b]? = some (resNegClause dom ((q, b) :: ρ₀))) :
    ∀ b ∈ a :: rest,
      A₂.clauses[if b = a then idx₁ else idxOf₂ b]? = some (resNegClause dom ((q, b) :: ρ₀)) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb'
  · simp only [↓reduceIte]
    exact h12 idx₁ _ hidx₁
  · by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      exact h12 idx₁ _ hidx₁
    · rw [ite_eq_right_iff.mpr fun h => absurd h hba]
      exact hhit₂ b hb'

private def dagRes_compileBranchLoop {V : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Ans]
    (dom : ResQueryDomain cnf P)
    (q : P.Q) (ρ₀ : List (P.Q × P.Ans)) (childCost : Nat) (A₀ : DAGArena cnf)
    (compileAns : ∀ (a : P.Ans), a ∈ dom.ansList → ∀ (A_in : DAGArena cnf), A₀.Extends A_in →
      DAGCompileRes A_in childCost (resNegClause dom ((q, a) :: ρ₀))) :
    ∀ (as : List P.Ans), (∀ a ∈ as, a ∈ dom.ansList) →
      ∀ (A : DAGArena cnf), A₀.Extends A →
      DAGBranchRes dom q ρ₀ A (as.length * childCost) as
  | [], _, A, _ => ⟨A, A.extends_refl, by simp, fun _ => 0, fun _ h => nomatch h⟩
  | a :: rest, has, A, hExt0 =>
    let r1 := compileAns a (has a List.mem_cons_self) A hExt0
    let r2 := dagRes_compileBranchLoop dom q ρ₀ childCost A₀ compileAns rest
      (fun b hb => has b (List.mem_cons_of_mem _ hb)) r1.arena (A₀.extends_trans hExt0 r1.ext)
    ⟨r2.arena, A.extends_trans r1.ext r2.ext,
      iterList_cons_steps_le r1.steps_le r2.steps_le,
      fun b => if b = a then r1.idx else r2.idxOf b,
      dagRes_compileBranchLoop_hit dom q ρ₀ r2.ext a rest r1.idx r1.hit r2.idxOf r2.hit⟩

private def dagRes_compileTree {V : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : ResQueryDomain cnf P) {Out : Type*} (leafBudget : Nat) :
    ∀ {d : Nat} (t : QueryDT P.Q P.Ans Out) (_ht : t.DepthLe d)
      (ρ₀ : List (P.Q × P.Ans)) (A : DAGArena cnf)
      (_onLeaf : ∀ (A_in : DAGArena cnf) (lf : List (P.Q × P.Ans) × Out),
        lf ∈ partialLeaves dom.ansList t ρ₀ → A.Extends A_in →
        DAGCompileRes A_in leafBudget (resNegClause dom lf.1)),
      DAGCompileRes A
        (leafBudget * dom.ansList.length ^ d + dom.mergeCost * sumPow dom.ansList.length d)
        (resNegClause dom ρ₀)
  | 0, .leaf out, _, ρ₀, A, onLeaf =>
    let res := onLeaf A (ρ₀, out) (by simp [partialLeaves]) A.extends_refl
    ⟨res.arena, res.ext, by simp [sumPow]; exact res.steps_le, res.idx, res.hit⟩
  | 0, .branch _ _, ht, _, _, _ => False.elim ht
  | d + 1, .leaf out, _, ρ₀, A, onLeaf =>
    let res := onLeaf A (ρ₀, out) (by simp [partialLeaves]) A.extends_refl
    have hpow : 1 ≤ dom.ansList.length ^ (d + 1) := Nat.pow_pos dom.ansNonempty
    have hmul : leafBudget ≤ leafBudget * dom.ansList.length ^ (d + 1) := by
      simpa using Nat.mul_le_mul_left leafBudget hpow
    ⟨res.arena, res.ext, Nat.le_trans res.steps_le (by omega), res.idx, res.hit⟩
  | d + 1, .branch q k, ht, ρ₀, A, onLeaf =>
    match hlu : ρ₀.lookup q with
    | some a =>
      have hk : (k a).DepthLe d := ht a
      have hsub : ∀ lf ∈ partialLeaves dom.ansList (k a) ρ₀,
          lf ∈ partialLeaves dom.ansList (.branch q k) ρ₀ := fun lf hlf => by
        simp only [partialLeaves, hlu]; exact hlf
      let res := dagRes_compileTree dom leafBudget (k a) hk ρ₀ A fun A_in lf hlf hExt =>
        onLeaf A_in lf (hsub lf hlf) hExt
      have hpow : dom.ansList.length ^ d ≤ dom.ansList.length ^ (d + 1) :=
        Nat.pow_le_pow_right dom.ansNonempty (Nat.le_succ d)
      have hsum : sumPow dom.ansList.length d ≤ sumPow dom.ansList.length (d + 1) := by
        dsimp only [sumPow]
        have hpos : sumPow dom.ansList.length d ≤ dom.ansList.length * sumPow dom.ansList.length d := by
          simpa using Nat.mul_le_mul_right (sumPow dom.ansList.length d) dom.ansNonempty
        omega
      ⟨res.arena, res.ext, Nat.le_trans res.steps_le (by
        have hm1 := Nat.mul_le_mul_left leafBudget hpow
        have hm2 := Nat.mul_le_mul_left dom.mergeCost hsum
        omega), res.idx, res.hit⟩
    | none =>
      let childCost := leafBudget * dom.ansList.length ^ d + dom.mergeCost * sumPow dom.ansList.length d
      let rLoop := dagRes_compileBranchLoop dom q ρ₀ childCost A
        (fun a ha A_in hExtA =>
          have hsub : ∀ lf ∈ partialLeaves dom.ansList (k a) ((q, a) :: ρ₀),
              lf ∈ partialLeaves dom.ansList (.branch q k) ρ₀ := fun lf hlf => by
            simp only [partialLeaves, hlu]
            exact List.mem_flatMap.mpr ⟨a, ha, hlf⟩
          dagRes_compileTree dom leafBudget (k a) (ht a) ((q, a) :: ρ₀) A_in
            fun A_lf lf hlf hExt1 => onLeaf A_lf lf (hsub lf hlf) (A.extends_trans hExtA hExt1))
        dom.ansList (fun _ h => h) A A.extends_refl
      let rMerge := dom.mergeStep rLoop.arena q ρ₀ rLoop.idxOf rLoop.hit
      ⟨rMerge.arena, A.extends_trans rLoop.ext rMerge.ext, by
        have hm1 : rLoop.arena.steps.length ≤ A.steps.length + dom.ansList.length * childCost :=
          rLoop.steps_le
        have hm2 : rMerge.arena.steps.length ≤ rLoop.arena.steps.length + dom.mergeCost := rMerge.steps_le
        have halg : dom.ansList.length * childCost + dom.mergeCost =
            leafBudget * dom.ansList.length ^ (d + 1) +
              dom.mergeCost * sumPow dom.ansList.length (d + 1) := by
          dsimp only [childCost, sumPow, Nat.pow_succ]
          ring
        omega, rMerge.idx, rMerge.hit⟩

private theorem dagRes_compileTree_le_both {V : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    (dom : ResQueryDomain cnf P) (leafBudget d : Nat) :
    leafBudget * dom.ansList.length ^ d + dom.mergeCost * sumPow dom.ansList.length d ≤
      (leafBudget + dom.mergeCost) * (max dom.ansList.length 2) ^ d := by
  have h1 : dom.ansList.length ^ d ≤ (max dom.ansList.length 2) ^ d :=
    Nat.pow_le_pow_left (le_max_left _ _) d
  have h2 := sumPow_le dom.ansList.length d
  have hm1 := Nat.mul_le_mul_left leafBudget h1
  have hm2 := Nat.mul_le_mul_left dom.mergeCost h2
  rw [Nat.add_mul]
  omega

private theorem compileLeafCost_le_perCost (L C qd sd B : Nat) (hB : 1 ≤ B) :
    ((L + C) * B ^ sd + C) * B ^ qd ≤ (L + 2 * C) * B ^ (qd + sd) := by
  have h1 : B ^ qd ≤ B ^ (qd + sd) := Nat.pow_le_pow_right hB (Nat.le_add_right qd sd)
  have h2 : C * B ^ qd ≤ C * B ^ (qd + sd) := Nat.mul_le_mul_left C h1
  have h3 : (L + C) * B ^ sd * B ^ qd = (L + C) * B ^ (qd + sd) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm sd qd]
  rw [Nat.add_mul, h3]
  have h4 : (L + C) * B ^ (qd + sd) + C * B ^ (qd + sd) = (L + 2 * C) * B ^ (qd + sd) := by
    ring
  omega

private theorem iterVerify_step_of_lt_le {M : Nat} (x : Fin (M + 1) → Fin (M + 1))
    {u v t : Fin (M + 1)} (h1 : x u = v) (h2 : x v = t)
    (hlt : u.val < v.val) (hle : t.val ≤ v.val) :
    iterVerify x u = true := by
  simp only [iterVerify, decide_eq_true_eq]
  refine Or.inr ⟨?_, ?_⟩
  · change u.val < (x u).val; rw [h1]; exact hlt
  · change (x (x u)).val ≤ (x u).val; rw [h1, h2]; exact hle

private noncomputable def iter_kill_pair_aux {V qd sd M : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : ResQueryDomain cnf P) (r : QueryReduces qd sd P (iterProblem M))
    (u v : Fin (M + 1)) (huv : u.val < v.val)
    (A₀ : DAGArena cnf)
    (hStage : ∀ lf ∈ partialLeaves dom.ansList (r.queryMap v) [], v.val < (lf.2 : Fin (M + 1)).val →
      ∃ idx : Nat, A₀.clauses[idx]? = some (resNegClause dom lf.1))
    (lf : List (P.Q × P.Ans) × Fin (M + 1))
    (hlf : lf ∈ partialLeaves dom.ansList (r.queryMap u) [] ∧ NodupKeys lf.1 ∧ lf.2 = v)
    (A : DAGArena cnf) (hExt0 : A₀.Extends A) :
    DAGCompileRes A ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd))
      (resNegClause dom lf.1) := by
  let leafSolBudget := (dom.leafCost + dom.mergeCost) * (max dom.ansList.length 2) ^ sd
  let qTree : QueryDT P.Q P.Ans (Fin (M + 1)) := r.queryMap v
  let resQ := dagRes_compileTree dom leafSolBudget qTree (r.queryDepth v) lf.1 A
    fun A_in tau htau hExtIn => by
      by_cases hle : tau.2.val ≤ v.val
      · let sTree : QueryDT P.Q P.Ans P.Sol := r.solMap u
        have hnd_tau : NodupKeys tau.1 :=
          partialLeaves_nodupKeys dom.ansList qTree hlf.2.1 htau
        let resS := dagRes_compileTree dom dom.leafCost sTree (r.solDepth u) tau.1 A_in
          fun A_sol sig hsig _ => by
            have hnd_sig : NodupKeys sig.1 :=
              partialLeaves_nodupKeys dom.ansList sTree hnd_tau hsig
            have hsub_sig : tau.1 ⊆ sig.1 := partialLeaves_subset dom.ansList sTree hsig
            have hsub_lf : lf.1 ⊆ sig.1 := List.Subset.trans
              (partialLeaves_subset dom.ansList qTree htau) hsub_sig
            refine dom.killLeaf A_sol sig.1 sig.2 hnd_sig fun f hf => ?_
            have hfu := partialLeaves_eval dom.ansList (r.queryMap u) f hlf.1
              fun p hp => hf p (hsub_lf hp)
            have hfv := partialLeaves_eval dom.ansList (r.queryMap v) f htau
              fun p hp => hf p (hsub_sig hp)
            have hfs := partialLeaves_eval dom.ansList (r.solMap u) f hsig hf
            have hsound := r.sound f u (iterVerify_step_of_lt_le (fun q => (r.queryMap q).eval f)
              (hfu.trans hlf.2.2) hfv huv hle)
            simpa [hfs] using hsound
        exact ⟨resS.arena, resS.ext,
          Nat.le_trans resS.steps_le
            (Nat.add_le_add_left (dagRes_compileTree_le_both dom dom.leafCost sd) _),
          resS.idx, resS.hit⟩
      · have hgt : v.val < tau.2.val := Nat.lt_of_not_le hle
        have hnd_tau : NodupKeys tau.1 :=
          partialLeaves_nodupKeys dom.ansList qTree hlf.2.1 htau
        have hsub_ex := partialLeaves_sub_of_subset dom.ansList dom.ansComplete qTree
          hnd_tau (List.nil_subset tau.1) htau
        let tau0 := Classical.choose hsub_ex
        have htau0_spec := Classical.choose_spec hsub_ex
        have hhit := hStage (tau0, tau.2) htau0_spec.1 hgt
        let idx0 := Classical.choose hhit
        have hidx0 : A₀.clauses[idx0]? = some (resNegClause dom tau0) := Classical.choose_spec hhit
        have hIn : A_in.clauses[idx0]? = some (resNegClause dom tau0) :=
          hExtIn idx0 _ (hExt0 idx0 _ hidx0)
        let step := DAGResStep.weaken idx0 (resNegClause dom tau.1)
        have hvalid_step : step.isValid cnf A_in.clauses = true := by
          simp only [DAGResStep.isValid, step, hIn, List.all_eq_true, decide_eq_true_eq]
          exact resNegClause_subset dom htau0_spec.2
        have h1 : 1 ≤ leafSolBudget := by
          have hl := dom.one_le_leafCost
          have hp : 1 ≤ (max dom.ansList.length 2) ^ sd := Nat.pow_pos (by omega)
          exact le_trans (by omega) (Nat.mul_le_mul_right _ (by omega : 1 ≤ dom.leafCost + dom.mergeCost))
        exact ⟨A_in.push step hvalid_step, A_in.extends_push step hvalid_step, by
          rw [DAGArena.steps_length_push]; exact Nat.add_le_add_left h1 _,
          A_in.clauses.length, DAGArena.clauses_push_last A_in step hvalid_step⟩
  exact ⟨resQ.arena, resQ.ext,
    Nat.le_trans resQ.steps_le
      (Nat.add_le_add_left
        (Nat.le_trans (dagRes_compileTree_le_both dom leafSolBudget qd)
          (compileLeafCost_le_perCost dom.leafCost dom.mergeCost qd sd
            (max dom.ansList.length 2) (by omega))) _),
    resQ.idx, resQ.hit⟩

private structure IterGroupRes {V : Nat} {cnf : CNF V} {P : QueryTFNPProblem} {Out : Type*}
    (dom : ResQueryDomain cnf P) (A : DAGArena cnf) (bound : Nat)
    (lvs : List (List (P.Q × P.Ans) × Out)) where
  arena : DAGArena cnf
  ext : A.Extends arena
  steps_le : arena.steps.length ≤ A.steps.length + bound
  hit : ∀ lf ∈ lvs, ∃ idx : Nat, arena.clauses[idx]? = some (resNegClause dom lf.1)

private noncomputable def iterProcessListAux {V qd sd M : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : ResQueryDomain cnf P) (r : QueryReduces qd sd P (iterProblem M))
    (u v : Fin (M + 1)) (huv : u.val < v.val) (A₀ : DAGArena cnf)
    (hStage : ∀ lf ∈ partialLeaves dom.ansList (r.queryMap v) [], v.val < (lf.2 : Fin (M + 1)).val →
      ∃ idx : Nat, A₀.clauses[idx]? = some (resNegClause dom lf.1))
    (lvs : List (List (P.Q × P.Ans) × Fin (M + 1)))
    (hlvs : ∀ lf ∈ lvs, lf ∈ partialLeaves dom.ansList (r.queryMap u) [] ∧ NodupKeys lf.1 ∧ lf.2 = v)
    (A : DAGArena cnf) (hExt0 : A₀.Extends A) :
    IterGroupRes dom A
      (lvs.length * ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd))) lvs :=
  match lvs with
  | [] => ⟨A, A.extends_refl, by simp, fun _ h => nomatch h⟩
  | lf :: rest =>
    let r1 := iter_kill_pair_aux dom r u v huv A₀ hStage lf (hlvs lf List.mem_cons_self) A hExt0
    let r2 := iterProcessListAux dom r u v huv A₀ hStage rest
      (fun x hx => hlvs x (List.mem_cons_of_mem _ hx)) r1.arena (A₀.extends_trans hExt0 r1.ext)
    ⟨r2.arena, A.extends_trans r1.ext r2.ext,
      iterList_cons_steps_le r1.steps_le r2.steps_le,
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨r1.idx, r2.ext r1.idx _ r1.hit⟩
        · exact r2.hit x hx'⟩

private structure IterVertsRes {V qd sd M : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Q]
    (dom : ResQueryDomain cnf P) (r : QueryReduces qd sd P (iterProblem M))
    (v : Fin (M + 1)) (us : List (Fin (M + 1))) (A : DAGArena cnf) where
  arena : DAGArena cnf
  ext : A.Extends arena
  steps_le : arena.steps.length ≤ A.steps.length +
    (us.map fun u => if u.val < v.val then
      ((partialLeaves dom.ansList (r.queryMap u) []).filter
        fun lf => decide ((lf.2 : Fin (M + 1)).val = v.val)).length else 0).sum *
      ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd))
  hit : ∀ u ∈ us, u.val < v.val → ∀ lf ∈ partialLeaves dom.ansList (r.queryMap u) [],
    (lf.2 : Fin (M + 1)).val = v.val → ∃ idx : Nat, arena.clauses[idx]? = some (resNegClause dom lf.1)

private theorem iterVerts_lt_step_le {Q Ans : Type*} [DecidableEq Q] {M : Nat}
    (ansList : List Ans) (q : Fin (M + 1) → QueryDT Q Ans (Fin (M + 1)))
    (u v : Fin (M + 1)) (huv : u.val < v.val) (rest : List (Fin (M + 1))) (perCost : Nat)
    {n0 n1 n2 : Nat}
    (h1 : n1 ≤ n0 + ((partialLeaves ansList (q u) []).filter
      fun lf => decide (lf.2.val = v.val)).length * perCost)
    (h2 : n2 ≤ n1 + (rest.map fun w => if w.val < v.val then
      ((partialLeaves ansList (q w) []).filter
        fun lf => decide (lf.2.val = v.val)).length else 0).sum * perCost) :
    n2 ≤ n0 + ((u :: rest).map fun w => if w.val < v.val then
      ((partialLeaves ansList (q w) []).filter
        fun lf => decide (lf.2.val = v.val)).length else 0).sum * perCost := by
  simp only [List.map_cons, List.sum_cons, huv, ↓reduceIte, Nat.add_mul]
  omega

private theorem iterVerts_ge_step_le {Q Ans : Type*} [DecidableEq Q] {M : Nat}
    (ansList : List Ans) (q : Fin (M + 1) → QueryDT Q Ans (Fin (M + 1)))
    (u v : Fin (M + 1)) (huv : ¬ u.val < v.val) (rest : List (Fin (M + 1))) (perCost : Nat)
    {n0 n2 : Nat}
    (h2 : n2 ≤ n0 + (rest.map fun w => if w.val < v.val then
      ((partialLeaves ansList (q w) []).filter
        fun lf => decide (lf.2.val = v.val)).length else 0).sum * perCost) :
    n2 ≤ n0 + ((u :: rest).map fun w => if w.val < v.val then
      ((partialLeaves ansList (q w) []).filter
        fun lf => decide (lf.2.val = v.val)).length else 0).sum * perCost := by
  simp only [List.map_cons, List.sum_cons, huv, ↓reduceIte, Nat.zero_add]
  exact h2

private noncomputable def iterProcessVertsAtV {V qd sd M : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : ResQueryDomain cnf P) (r : QueryReduces qd sd P (iterProblem M))
    (v : Fin (M + 1)) (A₀ : DAGArena cnf)
    (hStage : ∀ lf ∈ partialLeaves dom.ansList (r.queryMap v) [], v.val < (lf.2 : Fin (M + 1)).val →
      ∃ idx : Nat, A₀.clauses[idx]? = some (resNegClause dom lf.1))
    (us : List (Fin (M + 1))) (A : DAGArena cnf) (hExt0 : A₀.Extends A) :
    IterVertsRes dom r v us A :=
  match us with
  | [] => ⟨A, A.extends_refl, by simp, fun _ h => nomatch h⟩
  | u :: rest =>
    if huv : u.val < v.val then
      let lvs : List (List (P.Q × P.Ans) × Fin (M + 1)) :=
        (partialLeaves dom.ansList (r.queryMap u) []).filter
          fun lf => decide ((lf.2 : Fin (M + 1)).val = v.val)
      have hndNil : NodupKeys ([] : List (P.Q × P.Ans)) := by simp [NodupKeys]
      have hlvs : ∀ lf ∈ lvs, lf ∈ partialLeaves dom.ansList (r.queryMap u) [] ∧
          NodupKeys lf.1 ∧ lf.2 = v :=
        fun lf hlf =>
          have hf := List.mem_filter.mp hlf
          ⟨hf.1, partialLeaves_nodupKeys dom.ansList (r.queryMap u) hndNil hf.1,
            Fin.ext (of_decide_eq_true hf.2)⟩
      let r1 := iterProcessListAux dom r u v huv A₀ hStage lvs hlvs A hExt0
      let r2 := iterProcessVertsAtV dom r v A₀ hStage rest r1.arena (A₀.extends_trans hExt0 r1.ext)
      ⟨r2.arena, A.extends_trans r1.ext r2.ext,
        iterVerts_lt_step_le dom.ansList r.queryMap u v huv rest
          ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd))
          r1.steps_le r2.steps_le,
        fun w hw hwu lf hlf hlfeq => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · obtain ⟨idx, hidx⟩ := r1.hit lf (List.mem_filter.mpr ⟨hlf, decide_eq_true hlfeq⟩)
            exact ⟨idx, r2.ext idx _ hidx⟩
          · exact r2.hit w hw' hwu lf hlf hlfeq⟩
    else
      let r2 := iterProcessVertsAtV dom r v A₀ hStage rest A hExt0
      ⟨r2.arena, r2.ext,
        iterVerts_ge_step_le dom.ansList r.queryMap u v huv rest
          ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd))
          r2.steps_le,
        fun w hw hwu lf hlf hlfeq => by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact False.elim (huv hwu)
          · exact r2.hit w hw' hwu lf hlf hlfeq⟩

private structure IterLoopState {V qd sd M : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Q]
    (dom : ResQueryDomain cnf P) (r : QueryReduces qd sd P (iterProblem M)) (k : Nat) where
  arena : DAGArena cnf
  steps_le : arena.steps.length ≤
    ((List.finRange (M + 1)).map fun u =>
      ((partialLeaves dom.ansList (r.queryMap u) []).filter
        fun lf => decide (M + 1 - k ≤ (lf.2 : Fin (M + 1)).val ∧ u.val < (lf.2 : Fin (M + 1)).val)).length).sum *
      ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd))
  ext_ok : ∀ (u : Fin (M + 1)) (lf : List (P.Q × P.Ans) × Fin (M + 1)),
    lf ∈ partialLeaves dom.ansList (r.queryMap u) [] →
    u.val < lf.2.val → M + 1 - k ≤ lf.2.val →
    ∃ idx : Nat, arena.clauses[idx]? = some (resNegClause dom lf.1)

private theorem list_filter_cons_length {α : Type*} (p : α → Bool) (x : α) (xs : List α) :
    (List.filter p (x :: xs)).length = (if p x then 1 else 0) + (List.filter p xs).length := by
  simp only [List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private theorem iterLoop_ind_step (m k u x v : Nat)
    (huv : u < v) (hv : v = m - k) (hk : k + 1 ≤ m + 1) :
    (if m + 1 - k ≤ x ∧ u < x then 1 else 0) + (if x = v then 1 else 0) =
      (if m + 1 - (k + 1) ≤ x ∧ u < x then 1 else 0) := by
  split_ifs <;> omega

private theorem iterLoop_sum_step {Q Ans : Type*} {M : Nat}
    (xs : List (List (Q × Ans) × Fin (M + 1))) (u v : Fin (M + 1))
    (k : Nat) (huv : u.val < v.val) (hv : v.val = M - k) (hk : k + 1 ≤ M + 1) :
    (xs.filter fun lf => decide (M + 1 - k ≤ lf.2.val ∧ u.val < lf.2.val)).length +
      (xs.filter fun lf => decide (lf.2.val = v.val)).length =
    (xs.filter fun lf => decide (M + 1 - (k + 1) ≤ lf.2.val ∧ u.val < lf.2.val)).length := by
  induction xs with
  | nil => simp
  | cons lf rest ih =>
    rw [list_filter_cons_length, list_filter_cons_length, list_filter_cons_length]
    simp only [decide_eq_true_eq]
    have hind := iterLoop_ind_step M k u.val lf.2.val v.val huv hv hk
    omega

private theorem iterLoop_sum_step_ge {Q Ans : Type*} {M : Nat}
    (xs : List (List (Q × Ans) × Fin (M + 1))) (u v : Fin (M + 1))
    (k : Nat) (hnuv : ¬ (u.val < v.val)) (hv : v.val = M - k) (hk : k + 1 ≤ M + 1) :
    (xs.filter fun lf => decide (M + 1 - k ≤ lf.2.val ∧ u.val < lf.2.val)).length =
    (xs.filter fun lf => decide (M + 1 - (k + 1) ≤ lf.2.val ∧ u.val < lf.2.val)).length := by
  congr 1; apply List.filter_congr; intro lf _
  simp only [decide_eq_decide]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

private theorem list_sum_map_add_nat {α : Type*} (xs : List α) (f g : α → Nat) :
    (xs.map f).sum + (xs.map g).sum = (xs.map fun x => f x + g x).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem iterSum_step_bridge {Q Ans : Type*} [DecidableEq Q] {M : Nat}
    (ansList : List Ans) (q : Fin (M + 1) → QueryDT Q Ans (Fin (M + 1)))
    (v : Fin (M + 1)) (k : Nat) (hv : v.val = M - k) (hk : k + 1 ≤ M + 1) :
    ((List.finRange (M + 1)).map fun u =>
      ((partialLeaves ansList (q u) []).filter
        fun lf => decide (M + 1 - k ≤ lf.2.val ∧ u.val < lf.2.val)).length).sum +
    ((List.finRange (M + 1)).map fun u =>
      if u.val < v.val then
        ((partialLeaves ansList (q u) []).filter
          fun lf => decide (lf.2.val = v.val)).length
      else 0).sum =
    ((List.finRange (M + 1)).map fun u =>
      ((partialLeaves ansList (q u) []).filter
        fun lf => decide (M + 1 - (k + 1) ≤ lf.2.val ∧ u.val < lf.2.val)).length).sum := by
  rw [list_sum_map_add_nat]
  congr 1; apply List.map_congr_left; intro u _
  by_cases huv : u.val < v.val
  · simp only [huv, ↓reduceIte]
    exact iterLoop_sum_step (partialLeaves ansList (q u) []) u v k huv hv hk
  · simp only [huv, ↓reduceIte, Nat.add_zero]
    exact iterLoop_sum_step_ge (partialLeaves ansList (q u) []) u v k huv hv hk

private theorem iterBackwardLoop_step_le {P : QueryTFNPProblem} [DecidableEq P.Q]
    {M qd sd leafCost mergeCost len : Nat}
    (ansList : List P.Ans) (q : Fin (M + 1) → QueryDT P.Q P.Ans (Fin (M + 1)))
    (v : Fin (M + 1)) (k : Nat) (hv : v.val = M - k) (hk : k + 1 ≤ M + 1)
    {nPrev nCur : Nat}
    (hprev : nPrev ≤ ((List.finRange (M + 1)).map fun u =>
      ((partialLeaves ansList (q u) []).filter
        fun lf => decide (M + 1 - k ≤ lf.2.val ∧ u.val < lf.2.val)).length).sum *
      ((leafCost + 2 * mergeCost) * len ^ (qd + sd)))
    (hcur : nCur ≤ nPrev + ((List.finRange (M + 1)).map fun u =>
      if u.val < v.val then ((partialLeaves ansList (q u) []).filter
        fun lf => decide (lf.2.val = v.val)).length else 0).sum *
      ((leafCost + 2 * mergeCost) * len ^ (qd + sd))) :
    nCur ≤ ((List.finRange (M + 1)).map fun u =>
      ((partialLeaves ansList (q u) []).filter
        fun lf => decide (M + 1 - (k + 1) ≤ lf.2.val ∧ u.val < lf.2.val)).length).sum *
      ((leafCost + 2 * mergeCost) * len ^ (qd + sd)) := by
  have hsum := iterSum_step_bridge ansList q v k hv hk
  have hcomb := le_trans hcur (Nat.add_le_add_right hprev _)
  rw [← Nat.add_mul, hsum] at hcomb
  exact hcomb

private theorem list_sum_map_le_const {α : Type*} (xs : List α) (f : α → Nat) (c : Nat)
    (hf : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := hf x List.mem_cons_self
    have hr := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
    omega

private theorem iterSum_zero_le_bridge {Q Ans : Type*} [DecidableEq Q] {M qd : Nat}
    (ansList : List Ans) (q : Fin (M + 1) → QueryDT Q Ans (Fin (M + 1)))
    (hqd : ∀ u : Fin (M + 1), (q u).DepthLe qd) :
    ((List.finRange (M + 1)).map fun u =>
      ((partialLeaves ansList (q u) []).filter
        fun lf => decide (M + 1 - (M + 1) ≤ lf.2.val ∧ u.val < lf.2.val)).length).sum ≤
      (M + 1) * (max ansList.length 2) ^ qd := by
  have hfin := list_sum_map_le_const (List.finRange (M + 1))
    (fun u => ((partialLeaves ansList (q u) []).filter
      fun lf => decide (M + 1 - (M + 1) ≤ lf.2.val ∧ u.val < lf.2.val)).length)
    ((max ansList.length 2) ^ qd) fun u _ => by
      refine le_trans (List.length_filter_le _ _) ?_
      have hc := partialLeaves_card_le ansList (hqd u) []
      have hpow : (max ansList.length 1) ^ qd ≤ (max ansList.length 2) ^ qd :=
        Nat.pow_le_pow_left (by omega) qd
      exact le_trans hc hpow
  simpa [List.length_finRange] using hfin

private noncomputable def iterBackwardLoop {V qd sd M : Nat} {cnf : CNF V} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : ResQueryDomain cnf P) (r : QueryReduces qd sd P (iterProblem M)) :
    ∀ (k : Nat), k ≤ M + 1 → IterLoopState dom r k
  | 0, _ =>
    ⟨DAGArena.empty cnf, by simp [DAGArena.empty], fun u lf _ _ hge => by
      have hl := lf.2.isLt
      omega⟩
  | k + 1, hk =>
    let prev := iterBackwardLoop dom r k (Nat.le_of_succ_le hk)
    let vVal := M - k
    have hvlt : vVal < M + 1 := by omega
    let v : Fin (M + 1) := ⟨vVal, hvlt⟩
    have hStage : ∀ lf ∈ partialLeaves dom.ansList (r.queryMap v) [], v.val < (lf.2 : Fin (M + 1)).val →
        ∃ idx : Nat, prev.arena.clauses[idx]? = some (resNegClause dom lf.1) := fun lf hlf hgt =>
      prev.ext_ok v lf hlf hgt (by change v.val < (lf.2 : Fin (M + 1)).val at hgt; have : v.val = M - k := rfl; omega)
    let resV := iterProcessVertsAtV dom r v prev.arena hStage (List.finRange (M + 1))
      prev.arena prev.arena.extends_refl
    ⟨resV.arena, by
      exact iterBackwardLoop_step_le dom.ansList r.queryMap v k rfl hk prev.steps_le resV.steps_le,
      fun u lf hlf hlt hge => by
        by_cases heq : lf.2 = v
        · have huv : u.val < v.val := by rw [← heq]; exact hlt
          exact resV.hit u (List.mem_finRange u) huv lf hlf (congrArg Fin.val heq)
        · have hge' : M + 1 - k ≤ lf.2.val := by
            have hne : lf.2.val ≠ vVal := fun h => heq (Fin.ext h)
            dsimp only [vVal] at hne
            omega
          obtain ⟨idx, hidx⟩ := prev.ext_ok u lf hlf hlt hge'
          exact ⟨idx, resV.ext idx _ hidx⟩⟩

/-- **BCEIP Generic `PLS` (`Iter`) → General `DAGRes` Compiler:**
Any `QueryReduces qd sd P (iterProblem M)` over `dom : ResQueryDomain cnf P` yields a valid
`DAGResProof cnf` of size at most
`(M + 2) * (dom.leafCost + 2 * dom.mergeCost + 1) * (max dom.ansList.length 2) ^ (2 * qd + sd)`. -/
noncomputable def queryRed_to_iter_yields_dagRes {V qd sd M : Nat} {cnf : CNF V}
    {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : ResQueryDomain cnf P) (r : QueryReduces qd sd P (iterProblem M)) :
    { π : DAGResProof cnf //
      π.size ≤ (M + 2) * (dom.leafCost + 2 * dom.mergeCost + 1) *
        (max dom.ansList.length 2) ^ (2 * qd + sd) } := by
  let st := iterBackwardLoop dom r (M + 1) (Nat.le_refl _)
  let rootBudget := (dom.leafCost + dom.mergeCost) * (max dom.ansList.length 2) ^ sd
  let q0 : (iterProblem M).Q := (0 : Fin (M + 1))
  let res0 := dagRes_compileTree dom rootBudget (r.queryMap q0) (r.queryDepth q0) [] st.arena
    fun A_in lf hlf hExtIn => by
      by_cases hv0 : (lf.2 : Fin (M + 1)).val = 0
      · have hndNil : NodupKeys ([] : List (P.Q × P.Ans)) := by simp [NodupKeys]
        have hnd_lf : NodupKeys lf.1 :=
          partialLeaves_nodupKeys dom.ansList (r.queryMap q0) hndNil hlf
        let sTree := r.solMap q0
        let resS := dagRes_compileTree dom dom.leafCost sTree (r.solDepth q0) lf.1 A_in
          fun A_sol sig hsig _ => by
            have hnd_sig : NodupKeys sig.1 :=
              partialLeaves_nodupKeys dom.ansList sTree hnd_lf hsig
            have hsub_sig : lf.1 ⊆ sig.1 := partialLeaves_subset dom.ansList sTree hsig
            refine dom.killLeaf A_sol sig.1 sig.2 hnd_sig fun f hf => ?_
            have hf0 := partialLeaves_eval dom.ansList (r.queryMap q0) f hlf
              fun p hp => hf p (hsub_sig hp)
            have hfs := partialLeaves_eval dom.ansList (r.solMap q0) f hsig hf
            have hq0 : (r.queryMap q0).eval f = (0 : Fin (M + 1)) :=
              hf0.trans (Fin.ext hv0)
            have hsound := r.sound f q0 (by
              simp only [iterProblem, iterVerify, decide_eq_true_eq]
              exact Or.inl ⟨rfl, hq0⟩)
            simpa [hfs] using hsound
        exact ⟨resS.arena, resS.ext,
          Nat.le_trans resS.steps_le
            (Nat.add_le_add_left (dagRes_compileTree_le_both dom dom.leafCost sd) _),
          resS.idx, resS.hit⟩
      · have hpos : (0 : Nat) < (lf.2 : Fin (M + 1)).val := Nat.pos_of_ne_zero hv0
        have hhit := st.ext_ok (0 : Fin (M + 1)) lf hlf hpos (by omega)
        let idx0 := Classical.choose hhit
        have hidx0 : st.arena.clauses[idx0]? = some (resNegClause dom lf.1) :=
          Classical.choose_spec hhit
        exact ⟨A_in, A_in.extends_refl, by simp, idx0, hExtIn idx0 _ hidx0⟩
  let lastStep : DAGResStep V := .weaken res0.idx []
  have hvalid_last : lastStep.isValid cnf res0.arena.clauses = true := by
    simp only [DAGResStep.isValid, lastStep, res0.hit, resNegClause, List.map_nil, List.all_nil]
  let finArena := res0.arena.push lastStep hvalid_last
  have hne : finArena.steps ≠ [] := by
    intro he; have := congrArg List.length he; simp [finArena, DAGArena.push] at this
  have hlast : (finArena.steps.getLast hne).clause = [] := by
    simp only [finArena, DAGArena.push, List.getLast_append_singleton, DAGResStep.clause, lastStep]
  let π : DAGResProof cnf := ⟨finArena.steps, finArena.hvalid, hne, hlast⟩
  have hsum_le := iterSum_zero_le_bridge dom.ansList r.queryMap r.queryDepth
  have hst_steps : st.arena.steps.length ≤
      (M + 1) * (dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (2 * qd + sd) := by
    have h0 := st.steps_le
    have hm := Nat.mul_le_mul_right
      ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd)) hsum_le
    have halg : (M + 1) * (max dom.ansList.length 2) ^ qd *
        ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd)) =
        (M + 1) * (dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (2 * qd + sd) := by
      have hp : (max dom.ansList.length 2) ^ qd * (max dom.ansList.length 2) ^ (qd + sd) =
          (max dom.ansList.length 2) ^ (2 * qd + sd) := by
        rw [← Nat.pow_add]; congr 1; omega
      calc (M + 1) * (max dom.ansList.length 2) ^ qd *
            ((dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd))
          = (M + 1) * (dom.leafCost + 2 * dom.mergeCost) *
              ((max dom.ansList.length 2) ^ qd * (max dom.ansList.length 2) ^ (qd + sd)) := by ring
        _ = (M + 1) * (dom.leafCost + 2 * dom.mergeCost) *
              (max dom.ansList.length 2) ^ (2 * qd + sd) := by rw [hp]
    exact le_trans h0 (halg ▸ hm)
  have hres0_steps : res0.arena.steps.length ≤
      st.arena.steps.length +
        (dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (2 * qd + sd) := by
    have h1 := res0.steps_le
    have h2 := dagRes_compileTree_le_both dom rootBudget qd
    have h3 := compileLeafCost_le_perCost dom.leafCost dom.mergeCost qd sd
      (max dom.ansList.length 2) (by omega)
    have hpow : (max dom.ansList.length 2) ^ (qd + sd) ≤
        (max dom.ansList.length 2) ^ (2 * qd + sd) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hm : (dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (qd + sd) ≤
        (dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (2 * qd + sd) :=
      Nat.mul_le_mul_left _ hpow
    exact le_trans h1 (Nat.add_le_add_left (le_trans h2 (le_trans h3 hm)) _)
  have hfin_pow : 1 ≤ (M + 2) * (max dom.ansList.length 2) ^ (2 * qd + sd) :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  refine ⟨π, ?_⟩
  change finArena.steps.length ≤ _
  dsimp only [finArena]
  rw [DAGArena.steps_length_push]
  have halg2 : (M + 2) * (dom.leafCost + 2 * dom.mergeCost + 1) *
      (max dom.ansList.length 2) ^ (2 * qd + sd) =
      (M + 1) * (dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (2 * qd + sd) +
      (dom.leafCost + 2 * dom.mergeCost) * (max dom.ansList.length 2) ^ (2 * qd + sd) +
      (M + 2) * (max dom.ansList.length 2) ^ (2 * qd + sd) := by ring
  rw [halg2]
  have hsum_all := Nat.add_le_add (le_trans hres0_steps (Nat.add_le_add_right hst_steps _)) hfin_pow
  omega

/-! ## Section 3: `CNF` and `FPHP` `DAGRes` Query-Domain Specializations (`PLS` → `DAGRes`) -/

private def cnfKillLeafAux {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable)
    (A : DAGArena cnf) (ρ : List (Fin n × Bool)) (s : Fin cnf.length) (hnd : NodupKeys ρ)
    (hv : ∀ f : Fin n → Bool, (∀ p ∈ ρ, f p.1 = p.2) →
      (cnfSearchProblem cnf hunsat).Verify f s) :
    DAGCompileRes A 2 (ρ.map fun p => ⟨p.1, !p.2⟩) := by
  let c := cnf[s.val]
  let cTgt : Clause n := ρ.map fun p => ⟨p.1, !p.2⟩
  have hmem : c ∈ cnf := List.getElem_mem s.isLt
  have hsub : ∀ l ∈ c, l ∈ cTgt := by
    intro l hl
    match hlu : ρ.lookup l.var with
    | none =>
      exfalso
      let f : Fin n → Bool := fun v => if v = l.var then l.sign else (ρ.lookup v).getD false
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
        have hne : p.1 ≠ l.var := fun h =>
          not_mem_fst_of_lookup_none hlu (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]
        simp [lookup_eq_some_of_mem hnd hp]
      have hcf := hv f hf
      have hlt : l.eval f = true := by simp [Lit.eval, f]
      have hct : c.eval f = true := (Clause.eval_eq_true_iff c f).mpr ⟨l, hl, hlt⟩
      dsimp only [cnfSearchProblem] at hcf; rw [hct] at hcf; cases hcf
    | some b =>
      by_cases hb : b = l.sign
      · exfalso
        let f : Fin n → Bool := fun v => (ρ.lookup v).getD false
        have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by simp [f, lookup_eq_some_of_mem hnd hp]
        have hcf := hv f hf
        have hlt : l.eval f = true := by simp [Lit.eval, f, hlu, hb]
        have hct : c.eval f = true := (Clause.eval_eq_true_iff c f).mpr ⟨l, hl, hlt⟩
        dsimp only [cnfSearchProblem] at hcf; rw [hct] at hcf; cases hcf
      · have hpmem : (l.var, b) ∈ ρ := mem_of_lookup_some hlu
        refine List.mem_map.mpr ⟨(l.var, b), hpmem, ?_⟩
        cases l with
        | mk lv ls =>
          dsimp only at hb ⊢
          congr 1
          cases b <;> cases ls <;> simp_all
  let st1 : DAGResStep n := .axiomClause c
  have hv1 : st1.isValid cnf A.clauses = true := by
    simp only [DAGResStep.isValid, st1, decide_eq_true_eq]; exact hmem
  let A1 := A.push st1 hv1
  let idx1 := A.clauses.length
  have h1 : A1.clauses[idx1]? = some c := A.clauses_push_last st1 hv1
  let st2 : DAGResStep n := .weaken idx1 cTgt
  have hv2 : st2.isValid cnf A1.clauses = true := by
    simp only [DAGResStep.isValid, st2, h1, List.all_eq_true, decide_eq_true_eq]
    exact hsub
  let A2 := A1.push st2 hv2
  refine ⟨A2, A.extends_trans (A.extends_push st1 hv1) (A1.extends_push st2 hv2), ?_,
    A1.clauses.length, A1.clauses_push_last st2 hv2⟩
  dsimp only [A2, A1]
  rw [DAGArena.steps_length_push, DAGArena.steps_length_push]

private def cnfMergeStepAux {n : Nat} (cnf : CNF n)
    (A : DAGArena cnf) (q : Fin n) (ρ : List (Fin n × Bool))
    (idxOf : Bool → Nat)
    (hidx : ∀ b ∈ ([false, true] : List Bool),
      A.clauses[idxOf b]? = some (((q, b) :: ρ).map fun p => (⟨p.1, !p.2⟩ : Lit n))) :
    DAGCompileRes A 1 (ρ.map fun p => ⟨p.1, !p.2⟩) := by
  let cTgt : Clause n := ρ.map fun p => ⟨p.1, !p.2⟩
  have hF : A.clauses[idxOf false]? = some (⟨q, true⟩ :: cTgt) := by
    simpa [cTgt] using hidx false (by decide)
  have hT : A.clauses[idxOf true]? = some (⟨q, false⟩ :: cTgt) := by
    simpa [cTgt] using hidx true (by decide)
  let st : DAGResStep n := .resolve q (idxOf false) (idxOf true) cTgt
  have hv : st.isValid cnf A.clauses = true := by
    simp only [DAGResStep.isValid, st, hF, hT, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
    · rcases List.mem_cons.mp hlt with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest
    · rcases List.mem_cons.mp hlt with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest
  refine ⟨A.push st hv, A.extends_push st hv, ?_, A.clauses.length, A.clauses_push_last st hv⟩
  rw [DAGArena.steps_length_push]

/-- General `DAGRes` query-domain instance for `cnfSearchProblem cnf hunsat`. -/
private theorem cnfAnsNonemptyAux : 1 ≤ ([false, true] : List Bool).length := by simp

private theorem fphpAnsNonemptyAux (n : Nat) (hn : 1 ≤ n) : 1 ≤ (List.finRange n).length := by
  rw [List.length_finRange]; exact hn

/-- General `DAGRes` query-domain instance for `cnfSearchProblem cnf hunsat`. -/
def cnfResQueryDomain {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    ResQueryDomain cnf (cnfSearchProblem cnf hunsat) where
  ansList := [false, true]
  ansComplete := cnfAnsCompleteAux
  ansNonempty := cnfAnsNonemptyAux
  negLitOf v b := ⟨v, !b⟩
  extendTotal ρ hnd := cnfExtendTotalAux ρ hnd
  mergeCost := 1
  mergeStep A q ρ idxOf hidx := cnfMergeStepAux cnf A q ρ idxOf hidx
  leafCost := 2
  one_le_leafCost := by omega
  killLeaf A ρ s hnd hv := cnfKillLeafAux cnf hunsat A ρ s hnd hv

private theorem fphpMergeLoop_step_valid {n : Nat} (A₀ A : DAGArena (phpCNF n))
    (i : Fin (n + 1)) (ρ : List (Fin (n + 1) × Fin n))
    (idxOf : Fin n → Nat)
    (hidx : ∀ j ∈ List.finRange n,
      A₀.clauses[idxOf j]? =
        some (((i, j) :: ρ).map fun p => (⟨phpVar n p.1 p.2, false⟩ : Lit ((n + 1) * n))))
    (hExt0 : A₀.Extends A) (j : Fin n) (hjMem : j ∈ List.finRange n)
    (rest : List (Fin n)) (curIdx : Nat)
    (hCur : A.clauses[curIdx]? =
      some (((j :: rest).map fun k => (⟨phpVar n i k, true⟩ : Lit ((n + 1) * n))) ++
        ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩)) :
    (DAGResStep.resolve (phpVar n i j) curIdx (idxOf j)
      ((rest.map fun k => (⟨phpVar n i k, true⟩ : Lit ((n + 1) * n))) ++
        ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩)).isValid (phpCNF n) A.clauses = true := by
  have hj : A₀.clauses[idxOf j]? =
      some (⟨phpVar n i j, false⟩ :: ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩) := by
    simpa using hidx j hjMem
  have hjA : A.clauses[idxOf j]? =
      some (⟨phpVar n i j, false⟩ :: ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩) :=
    hExt0 (idxOf j) _ hj
  simp only [DAGResStep.isValid, hCur, hjA, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨?_, List.mem_cons_self⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
  · exact List.mem_append_left _ List.mem_cons_self
  · rcases List.mem_append.mp hlt with hL | hR
    · rcases List.mem_map.mp hL with ⟨k, hk, rfl⟩
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨k, hk', rfl⟩))
    · exact Or.inr (List.mem_append_right _ hR)
  · rcases List.mem_cons.mp hlt with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_right _ hrest)

private theorem fphpMergeLoop_steps_le {n : Nat} {A : DAGArena (phpCNF n)}
    {st : DAGResStep ((n + 1) * n)} (hv : st.isValid (phpCNF n) A.clauses = true)
    {nArena len : Nat} (h : nArena ≤ (A.push st hv).steps.length + len) :
    nArena ≤ A.steps.length + (len + 1) := by
  rw [DAGArena.steps_length_push] at h
  omega

private def fphpMergeLoop {n : Nat} (A₀ : DAGArena (phpCNF n))
    (i : Fin (n + 1)) (ρ : List (Fin (n + 1) × Fin n))
    (idxOf : Fin n → Nat)
    (hidx : ∀ j ∈ List.finRange n,
      A₀.clauses[idxOf j]? = some (((i, j) :: ρ).map fun p => (⟨phpVar n p.1 p.2, false⟩ : Lit ((n + 1) * n)))) :
    ∀ (js : List (Fin n)), (∀ j ∈ js, j ∈ List.finRange n) →
      ∀ (A : DAGArena (phpCNF n)), A₀.Extends A → ∀ (curIdx : Nat),
      A.clauses[curIdx]? =
        some ((js.map fun j => (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n))) ++
          ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩) →
      DAGCompileRes A js.length (ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩)
  | [], _, A, _, curIdx, hCur =>
    ⟨A, A.extends_refl, by simp, curIdx, by simpa using hCur⟩
  | j :: rest, hjs, A, hExt0, curIdx, hCur =>
    let tailC : Clause ((n + 1) * n) :=
      (rest.map fun k => (⟨phpVar n i k, true⟩ : Lit ((n + 1) * n))) ++
        ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩
    let st : DAGResStep ((n + 1) * n) := .resolve (phpVar n i j) curIdx (idxOf j) tailC
    have hv : st.isValid (phpCNF n) A.clauses = true :=
      fphpMergeLoop_step_valid A₀ A i ρ idxOf hidx hExt0 j (hjs j List.mem_cons_self) rest curIdx hCur
    let A1 := A.push st hv
    let nextIdx := A.clauses.length
    have hNext : A1.clauses[nextIdx]? = some tailC := A.clauses_push_last st hv
    let res := fphpMergeLoop A₀ i ρ idxOf hidx rest
      (fun k hk => hjs k (List.mem_cons_of_mem _ hk))
      A1 (A₀.extends_trans hExt0 (A.extends_push st hv)) nextIdx hNext
    ⟨res.arena, A.extends_trans (A.extends_push st hv) res.ext,
      fphpMergeLoop_steps_le hv res.steps_le,
      res.idx, res.hit⟩

private def fphpMergeStepAux (n : Nat) (A : DAGArena (phpCNF n))
    (i : Fin (n + 1)) (ρ : List (Fin (n + 1) × Fin n))
    (idxOf : Fin n → Nat)
    (hidx : ∀ j ∈ List.finRange n,
      A.clauses[idxOf j]? = some (((i, j) :: ρ).map fun p => (⟨phpVar n p.1 p.2, false⟩ : Lit ((n + 1) * n)))) :
    DAGCompileRes A (n + 2) (ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩) :=
  let cTot := phpTotalityClause n i
  let st1 : DAGResStep ((n + 1) * n) := .axiomClause cTot
  have hv1 : st1.isValid (phpCNF n) A.clauses = true := by
    simp only [DAGResStep.isValid, st1, decide_eq_true_eq]; exact phpTotalityClause_mem_phpCNF n i
  let A1 := A.push st1 hv1
  let idx1 := A.clauses.length
  have h1 : A1.clauses[idx1]? = some cTot := A.clauses_push_last st1 hv1
  let cStart : Clause ((n + 1) * n) :=
    ((List.finRange n).map fun j => (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n))) ++
      ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩
  let st2 : DAGResStep ((n + 1) * n) := .weaken idx1 cStart
  have hv2 : st2.isValid (phpCNF n) A1.clauses = true := by
    simp only [DAGResStep.isValid, st2, h1, List.all_eq_true, decide_eq_true_eq]
    intro lt hlt
    exact List.mem_append_left _ hlt
  let A2 := A1.push st2 hv2
  let idx2 := A1.clauses.length
  have h2 : A2.clauses[idx2]? = some cStart := A1.clauses_push_last st2 hv2
  let res := fphpMergeLoop A i ρ idxOf hidx (List.finRange n) (fun _ h => h)
    A2 (A.extends_trans (A.extends_push st1 hv1) (A1.extends_push st2 hv2)) idx2 h2
  ⟨res.arena, A.extends_trans (A.extends_push st1 hv1) (A1.extends_trans (A1.extends_push st2 hv2) res.ext), by
    have hstep : res.arena.steps.length ≤ A2.steps.length + n := by
      calc res.arena.steps.length
          ≤ A2.steps.length + (List.finRange n).length := res.steps_le
        _ = A2.steps.length + n := by rw [List.length_finRange]
    dsimp only [A2, A1] at hstep
    rw [DAGArena.steps_length_push, DAGArena.steps_length_push] at hstep
    omega,
    res.idx, res.hit⟩

private def fphpKillNOneAux (A : DAGArena (phpCNF 1))
    (ρ : List (Fin 2 × Fin 1)) (a b : Fin 2) (hab : a.val < b.val) :
    DAGCompileRes A 5 (ρ.map fun p => ⟨phpVar 1 p.1 p.2, false⟩) := by
  let j0 : Fin 1 := ⟨0, by decide⟩
  let cTgt : Clause ((1 + 1) * 1) := ρ.map fun p => ⟨phpVar 1 p.1 p.2, false⟩
  have htot1 : ∀ x : Fin 2, phpTotalityClause 1 x = [⟨phpVar 1 x j0, true⟩] := fun x => rfl
  let st1 : DAGResStep ((1 + 1) * 1) := .axiomClause (phpTotalityClause 1 a)
  have hv1 : st1.isValid (phpCNF 1) A.clauses = true := by
    simp only [DAGResStep.isValid, st1, decide_eq_true_eq]; exact phpTotalityClause_mem_phpCNF 1 a
  let A1 := A.push st1 hv1
  let idx1 := A.clauses.length
  have h1 : A1.clauses[idx1]? = some (phpTotalityClause 1 a) := A.clauses_push_last st1 hv1
  let st2 : DAGResStep ((1 + 1) * 1) := .axiomClause (phpTotalityClause 1 b)
  have hv2 : st2.isValid (phpCNF 1) A1.clauses = true := by
    simp only [DAGResStep.isValid, st2, decide_eq_true_eq]; exact phpTotalityClause_mem_phpCNF 1 b
  let A2 := A1.push st2 hv2
  let idx2 := A1.clauses.length
  have h2 : A2.clauses[idx2]? = some (phpTotalityClause 1 b) := A1.clauses_push_last st2 hv2
  let st3 : DAGResStep ((1 + 1) * 1) := .axiomClause (phpInjectivityClause 1 a b j0)
  have hv3 : st3.isValid (phpCNF 1) A2.clauses = true := by
    simp only [DAGResStep.isValid, st3, decide_eq_true_eq]; exact phpInjectivityClause_mem_phpCNF hab j0
  let A3 := A2.push st3 hv3
  let idx3 := A2.clauses.length
  have h3 : A3.clauses[idx3]? = some (phpInjectivityClause 1 a b j0) := A2.clauses_push_last st3 hv3
  let st4 : DAGResStep ((1 + 1) * 1) := .resolve (phpVar 1 a j0) idx1 idx3 [⟨phpVar 1 b j0, false⟩]
  have h1_3 : A3.clauses[idx1]? = some [⟨phpVar 1 a j0, true⟩] := by
    rw [← htot1 a]
    exact (A1.extends_trans (A1.extends_push st2 hv2) (A2.extends_push st3 hv3)) idx1 _ h1
  have h2_3 : A3.clauses[idx2]? = some [⟨phpVar 1 b j0, true⟩] := by
    rw [← htot1 b]
    exact (A2.extends_push st3 hv3) idx2 _ h2
  have hv4 : st4.isValid (phpCNF 1) A3.clauses = true := by
    simp [DAGResStep.isValid, st4, h1_3, h3, phpInjectivityClause]
  let A4 := A3.push st4 hv4
  let idx4 := A3.clauses.length
  have h4 : A4.clauses[idx4]? = some [⟨phpVar 1 b j0, false⟩] := A3.clauses_push_last st4 hv4
  have h2_4 : A4.clauses[idx2]? = some [⟨phpVar 1 b j0, true⟩] := (A3.extends_push st4 hv4) idx2 _ h2_3
  let st5 : DAGResStep ((1 + 1) * 1) := .resolve (phpVar 1 b j0) idx2 idx4 cTgt
  have hv5 : st5.isValid (phpCNF 1) A4.clauses = true := by
    simp [DAGResStep.isValid, st5, h2_4, h4]
  let A5 := A4.push st5 hv5
  refine ⟨A5, A.extends_trans (A.extends_push st1 hv1)
    (A1.extends_trans (A1.extends_push st2 hv2)
      (A2.extends_trans (A2.extends_push st3 hv3)
        (A3.extends_trans (A3.extends_push st4 hv4) (A4.extends_push st5 hv5)))), ?_,
    A4.clauses.length, A4.clauses_push_last st5 hv5⟩
  dsimp only [A5, A4, A3, A2, A1]
  rw [DAGArena.steps_length_push, DAGArena.steps_length_push, DAGArena.steps_length_push,
    DAGArena.steps_length_push, DAGArena.steps_length_push]

private def fphpKillLeafAux (n : Nat) (hn : 1 ≤ n) (A : DAGArena (phpCNF n))
    (ρ : List (Fin (n + 1) × Fin n)) (s : Fin (n + 1) × Fin (n + 1)) (hnd : NodupKeys ρ)
    (hv : ∀ f : Fin (n + 1) → Fin n, (∀ p ∈ ρ, f p.1 = p.2) →
      (pigeonProblem n).Verify f s) :
    DAGCompileRes A 5 (ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩) := by
  let cTgt : Clause ((n + 1) * n) := ρ.map fun p => ⟨phpVar n p.1 p.2, false⟩
  match hlu1 : ρ.lookup s.1, hlu2 : ρ.lookup s.2 with
  | some j₁, some j₂ =>
    have hne : s.1 ≠ s.2 := by
      let f : Fin (n + 1) → Fin n := fun i => (ρ.lookup i).getD ⟨0, hn⟩
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by simp [f, lookup_eq_some_of_mem hnd hp]
      exact (hv f hf).1
    have hjeq : j₁ = j₂ := by
      let f : Fin (n + 1) → Fin n := fun i => (ρ.lookup i).getD ⟨0, hn⟩
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by simp [f, lookup_eq_some_of_mem hnd hp]
      have hs := (hv f hf).2
      simpa [f, hlu1, hlu2] using hs
    subst hjeq
    let a := if s.1.val < s.2.val then s.1 else s.2
    let b := if s.1.val < s.2.val then s.2 else s.1
    have hab : a.val < b.val := by
      have hnv : s.1.val ≠ s.2.val := fun h => hne (Fin.ext h)
      dsimp only [a, b]; split_ifs <;> omega
    have haMem : (a, j₁) ∈ ρ := by
      dsimp only [a]; split_ifs
      · exact mem_of_lookup_some hlu1
      · exact mem_of_lookup_some hlu2
    have hbMem : (b, j₁) ∈ ρ := by
      dsimp only [b]; split_ifs
      · exact mem_of_lookup_some hlu2
      · exact mem_of_lookup_some hlu1
    let cAx := phpInjectivityClause n a b j₁
    let st1 : DAGResStep ((n + 1) * n) := .axiomClause cAx
    have hv1 : st1.isValid (phpCNF n) A.clauses = true := by
      simp only [DAGResStep.isValid, st1, decide_eq_true_eq]
      exact phpInjectivityClause_mem_phpCNF hab j₁
    let A1 := A.push st1 hv1
    let idx1 := A.clauses.length
    have h1 : A1.clauses[idx1]? = some cAx := A.clauses_push_last st1 hv1
    let st2 : DAGResStep ((n + 1) * n) := .weaken idx1 cTgt
    have hv2 : st2.isValid (phpCNF n) A1.clauses = true := by
      simp only [DAGResStep.isValid, st2, h1, cAx, phpInjectivityClause, List.all_cons, List.all_nil,
        Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
      exact ⟨List.mem_map.mpr ⟨(a, j₁), haMem, rfl⟩, List.mem_map.mpr ⟨(b, j₁), hbMem, rfl⟩⟩
    let A2 := A1.push st2 hv2
    refine ⟨A2, A.extends_trans (A.extends_push st1 hv1) (A1.extends_push st2 hv2), ?_,
      A1.clauses.length, A1.clauses_push_last st2 hv2⟩
    dsimp only [A2, A1]; rw [DAGArena.steps_length_push, DAGArena.steps_length_push]; omega
  | none, _ =>
    have hn1 : n = 1 := by
      by_contra hne1
      have hn2 : 2 ≤ n := by omega
      let j0 : Fin n := ⟨0, hn⟩
      let j1 : Fin n := ⟨1, by omega⟩
      let jAlt : Fin n := if (ρ.lookup s.2).getD j0 = j0 then j1 else j0
      have hjAlt_ne : jAlt ≠ (ρ.lookup s.2).getD j0 := by
        dsimp only [jAlt]; split_ifs with h
        · intro heq; rw [h] at heq; have := congrArg Fin.val heq; simp [j0, j1] at this
        · exact Ne.symm h
      let f : Fin (n + 1) → Fin n := fun i => if i = s.1 then jAlt else (ρ.lookup i).getD j0
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
        have hnp : p.1 ≠ s.1 := fun h =>
          not_mem_fst_of_lookup_none hlu1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hnp]
        simp [lookup_eq_some_of_mem hnd hp]
      have hs := hv f hf
      have hne_s : s.1 ≠ s.2 := hs.1
      have hfs1 : f s.1 = jAlt := by simp [f]
      have hfs2 : f s.2 = (ρ.lookup s.2).getD j0 := by
        dsimp only [f]; exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hne_s)
      exact hjAlt_ne (by rw [← hfs1, ← hfs2, hs.2])
    subst hn1
    have hne : s.1 ≠ s.2 := by
      let f : Fin 2 → Fin 1 := fun _ => ⟨0, by decide⟩
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p _ => Subsingleton.elim _ _
      exact (hv f hf).1
    let a := if s.1.val < s.2.val then s.1 else s.2
    let b := if s.1.val < s.2.val then s.2 else s.1
    have hab : a.val < b.val := by
      have hnv : s.1.val ≠ s.2.val := fun h => hne (Fin.ext h)
      dsimp only [a, b]; split_ifs <;> omega
    exact fphpKillNOneAux A ρ a b hab
  | some _, none =>
    have hn1 : n = 1 := by
      by_contra hne1
      have hn2 : 2 ≤ n := by omega
      let j0 : Fin n := ⟨0, hn⟩
      let j1 : Fin n := ⟨1, by omega⟩
      let jAlt : Fin n := if (ρ.lookup s.1).getD j0 = j0 then j1 else j0
      have hjAlt_ne : jAlt ≠ (ρ.lookup s.1).getD j0 := by
        dsimp only [jAlt]; split_ifs with h
        · intro heq; rw [h] at heq; have := congrArg Fin.val heq; simp [j0, j1] at this
        · exact Ne.symm h
      let f : Fin (n + 1) → Fin n := fun i => if i = s.2 then jAlt else (ρ.lookup i).getD j0
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
        have hnp : p.1 ≠ s.2 := fun h =>
          not_mem_fst_of_lookup_none hlu2 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hnp]
        simp [lookup_eq_some_of_mem hnd hp]
      have hs := hv f hf
      have hne_s : s.1 ≠ s.2 := hs.1
      have hfs2 : f s.2 = jAlt := by simp [f]
      have hfs1 : f s.1 = (ρ.lookup s.1).getD j0 := by
        dsimp only [f]; exact ite_eq_right_iff.mpr fun h => absurd h hne_s
      exact hjAlt_ne (by rw [← hfs2, ← hfs1, ← hs.2])
    subst hn1
    have hne : s.1 ≠ s.2 := by
      let f : Fin 2 → Fin 1 := fun _ => ⟨0, by decide⟩
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p _ => Subsingleton.elim _ _
      exact (hv f hf).1
    let a := if s.1.val < s.2.val then s.1 else s.2
    let b := if s.1.val < s.2.val then s.2 else s.1
    have hab : a.val < b.val := by
      have hnv : s.1.val ≠ s.2.val := fun h => hne (Fin.ext h)
      dsimp only [a, b]; split_ifs <;> omega
    exact fphpKillNOneAux A ρ a b hab

private theorem cnfPLSSizeBound {qd sd M size : Nat}
    (h : size ≤ (M + 2) * (2 + 2 * 1 + 1) * (max ([false, true] : List Bool).length 2) ^ (2 * qd + sd)) :
    size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd) := by
  simpa using h

private theorem pigeonPLSSizeBound {n qd sd M size : Nat}
    (h : size ≤ (M + 2) * (5 + 2 * (n + 2) + 1) * (max (List.finRange n).length 2) ^ (2 * qd + sd)) :
    size ≤ (M + 2) * (2 * n + 10) * (max n 2) ^ (2 * qd + sd) := by
  rw [List.length_finRange] at h
  have heq : 5 + 2 * (n + 2) + 1 = 2 * n + 10 := by omega
  rwa [heq] at h

/-- General `DAGRes` query-domain instance for `pigeonProblem n` (`1 ≤ n`). -/
def fphpResQueryDomain (n : Nat) (hn : 1 ≤ n) :
    ResQueryDomain (phpCNF n) (pigeonProblem n) where
  ansList := List.finRange n
  ansComplete := List.mem_finRange
  ansNonempty := fphpAnsNonemptyAux n hn
  negLitOf i j := ⟨phpVar n i j, false⟩
  extendTotal ρ hnd := fphpExtendTotalAux n hn ρ hnd
  mergeCost := n + 2
  mergeStep A i ρ idxOf hidx := fphpMergeStepAux n A i ρ idxOf hidx
  leafCost := 5
  one_le_leafCost := by omega
  killLeaf A ρ s hnd hv := fphpKillLeafAux n hn A ρ s hnd hv

/-- **BCEIP Specialization (`Search(CNF) → PLS → DAGRes`):**
Any query reduction `cnfSearchProblem cnf hunsat → iterProblem M` yields a general
`DAGResProof cnf` of size at most `(M + 2) * 5 * 2 ^ (2 * qd + sd)`. -/
noncomputable def cnf_queryRed_to_pls_yields_dagRes {n qd sd M : Nat}
    {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (r : QueryReduces qd sd (cnfSearchProblem cnf hunsat) (iterProblem M)) :
    { π : DAGResProof cnf // π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd) } :=
  let _ : DecidableEq (cnfSearchProblem cnf hunsat).Q := inferInstanceAs (DecidableEq (Fin n))
  let _ : DecidableEq (cnfSearchProblem cnf hunsat).Ans := inferInstanceAs (DecidableEq Bool)
  let res := queryRed_to_iter_yields_dagRes (cnfResQueryDomain cnf hunsat) r
  ⟨res.1, cnfPLSSizeBound res.2⟩

/-- **BCEIP Specialization (`Pigeon → PLS → DAGRes`):**
Any query reduction `pigeonProblem n → iterProblem M` (`1 ≤ n`) yields a general
`DAGResProof (phpCNF n)` of size at most `(M + 2) * (2 * n + 10) * (max n 2) ^ (2 * qd + sd)`. -/
noncomputable def pigeon_queryRed_to_pls_yields_dagRes {n qd sd M : Nat} (hn : 1 ≤ n)
    (r : QueryReduces qd sd (pigeonProblem n) (iterProblem M)) :
    { π : DAGResProof (phpCNF n) //
      π.size ≤ (M + 2) * (2 * n + 10) * (max n 2) ^ (2 * qd + sd) } :=
  let _ : DecidableEq (pigeonProblem n).Q := inferInstanceAs (DecidableEq (Fin (n + 1)))
  let _ : DecidableEq (pigeonProblem n).Ans := inferInstanceAs (DecidableEq (Fin n))
  let res := queryRed_to_iter_yields_dagRes (fphpResQueryDomain n hn) r
  ⟨res.1, pigeonPLSSizeBound res.2⟩

/-! ## Section 4: Query Decision Trees ↔ Tree-Resolution Depth (`SolvesDT ↔ TreeRes`) -/

/-- `dpllToTreeRes` does not increase branching depth. -/
theorem dpllToTreeRes_depth_le {n : Nat} (d : DPLLTree n) (ρ : PartialAssign n) :
    treeResDepth (dpllToTreeRes d ρ) ≤ dpllDepth d := by
  induction d generalizing ρ with
  | falsified _ => exact Nat.le_refl 0
  | branch v l r ihL ihR =>
    simp only [dpllToTreeRes, dpllDepth]
    split_ifs with h1 h2
    · exact le_trans (ihL _) (Nat.le_trans (le_max_left _ _) (Nat.le_succ _))
    · exact le_trans (ihR _) (Nat.le_trans (le_max_right _ _) (Nat.le_succ _))
    · simp only [treeResDepth]
      exact Nat.succ_le_succ (max_le_max (ihL _) (ihR _))

/-- Compile a CNF search decision tree under partial assignment `ρ` into a `DPLLTree`. -/
def queryDTToDPLL {n : Nat} (cnf : CNF n) :
    QueryDT (Fin n) Bool (Fin cnf.length) → PartialAssign n → DPLLTree n
  | .leaf s, _ => .falsified cnf[s.val]
  | .branch v k, ρ =>
    match ρ v with
    | some false => queryDTToDPLL cnf (k false) ρ
    | some true => queryDTToDPLL cnf (k true) ρ
    | none => .branch v (queryDTToDPLL cnf (k false) (assignSet ρ v false))
                        (queryDTToDPLL cnf (k true) (assignSet ρ v true))

/-- Depth preservation for `queryDTToDPLL`. -/
theorem queryDTToDPLL_depth_le {n : Nat} (cnf : CNF n) :
    ∀ {d : Nat} (t : QueryDT (Fin n) Bool (Fin cnf.length)) (_ht : t.DepthLe d)
      (ρ : PartialAssign n), dpllDepth (queryDTToDPLL cnf t ρ) ≤ d
  | 0, .leaf _, _, _ => by simp [queryDTToDPLL, dpllDepth]
  | 0, .branch _ _, ht, _ => False.elim ht
  | d + 1, .leaf _, _, _ => by simp [queryDTToDPLL, dpllDepth]
  | d + 1, .branch v k, ht, ρ => by
    simp only [queryDTToDPLL]
    cases ρ v with
    | some b =>
      cases b
      · exact le_trans (queryDTToDPLL_depth_le cnf (k false) (ht false) ρ) (Nat.le_succ d)
      · exact le_trans (queryDTToDPLL_depth_le cnf (k true) (ht true) ρ) (Nat.le_succ d)
    | none =>
      simp only [dpllDepth]
      exact Nat.succ_le_succ (max_le
        (queryDTToDPLL_depth_le cnf (k false) (ht false) (assignSet ρ v false))
        (queryDTToDPLL_depth_le cnf (k true) (ht true) (assignSet ρ v true)))

/-- Leaf-count upper bound `2 ^ d` for `queryDTToDPLL`. -/
theorem queryDTToDPLL_leaves_le {n : Nat} (cnf : CNF n) :
    ∀ {d : Nat} (t : QueryDT (Fin n) Bool (Fin cnf.length)) (_ht : t.DepthLe d)
      (ρ : PartialAssign n), (queryDTToDPLL cnf t ρ).leaves ≤ 2 ^ d
  | 0, .leaf _, _, _ => by simp [queryDTToDPLL, DPLLTree.leaves]
  | 0, .branch _ _, ht, _ => False.elim ht
  | d + 1, .leaf _, _, _ => by simp [queryDTToDPLL, DPLLTree.leaves]; exact Nat.one_le_two_pow
  | d + 1, .branch v k, ht, ρ => by
    simp only [queryDTToDPLL]
    cases ρ v with
    | some b =>
      cases b
      · exact le_trans (queryDTToDPLL_leaves_le cnf (k false) (ht false) ρ)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
      · exact le_trans (queryDTToDPLL_leaves_le cnf (k true) (ht true) ρ)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    | none =>
      simp only [DPLLTree.leaves, Nat.pow_succ]
      have hL := queryDTToDPLL_leaves_le cnf (k false) (ht false) (assignSet ρ v false)
      have hR := queryDTToDPLL_leaves_le cnf (k true) (ht true) (assignSet ρ v true)
      omega

/-- Soundness invariant: if `t` outputs falsified clauses on every extension of `ρ`, then
`queryDTToDPLL cnf t ρ` is valid for `cnf` under `ρ`. -/
theorem queryDTToDPLL_valid {n : Nat} (cnf : CNF n) (t : QueryDT (Fin n) Bool (Fin cnf.length))
    (ρ : PartialAssign n)
    (hsound : ∀ f : Assignment n, (∀ v b, ρ v = some b → f v = b) →
      cnf[(t.eval f).val].eval f = false) :
    (queryDTToDPLL cnf t ρ).isValid cnf ρ = true := by
  induction t generalizing ρ with
  | leaf s =>
    simp only [queryDTToDPLL, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨List.getElem_mem s.isLt, (Clause.falsifiedBy_iff ρ cnf[s.val]).mpr fun l hl => ?_⟩
    match hlu : ρ l.var with
    | none =>
      exfalso
      let f : Assignment n := fun v => if v = l.var then l.sign else (ρ v).getD false
      have hf : ∀ v b, ρ v = some b → f v = b := fun v b hvb => by
        have hne : v ≠ l.var := fun h => by rw [h, hlu] at hvb; cases hvb
        dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hne, hvb]; rfl
      have hce : cnf[s.val].eval f = false := hsound f hf
      have hlt : l.eval f = true := by simp [Lit.eval, f]
      have hct : cnf[s.val].eval f = true := (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, hlt⟩
      rw [hct] at hce; cases hce
    | some b =>
      by_cases hb : b = l.sign
      · exfalso
        let f : Assignment n := fun v => (ρ v).getD false
        have hf : ∀ v b', ρ v = some b' → f v = b' := fun v b' h => by simp [f, h]
        have hce : cnf[s.val].eval f = false := hsound f hf
        have hlt : l.eval f = true := by simp [Lit.eval, f, hlu, hb]
        have hct : cnf[s.val].eval f = true := (Clause.eval_eq_true_iff _ _).mpr ⟨l, hl, hlt⟩
        rw [hct] at hce; cases hce
      · have hbn : b = !l.sign := by revert hb; cases b <;> cases l.sign <;> simp
        rw [hbn]
  | branch v k ih =>
    simp only [queryDTToDPLL]
    cases hrv : ρ v with
    | some b =>
      cases b
      · exact ih false ρ fun f hf => by
          have hfv : f v = false := hf v false hrv
          have hev := hsound f hf
          simpa [QueryDT.eval, hfv] using hev
      · exact ih true ρ fun f hf => by
          have hfv : f v = true := hf v true hrv
          have hev := hsound f hf
          simpa [QueryDT.eval, hfv] using hev
    | none =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
      refine ⟨⟨hrv, ih false (assignSet ρ v false) fun f hf => ?_⟩,
        ih true (assignSet ρ v true) fun f hf => ?_⟩
      · have hfv : f v = false := hf v false (assignSet_self ρ v false)
        have hf0 : ∀ u b, ρ u = some b → f u = b := fun u b hu => by
          have hne : u ≠ v := fun h => by rw [h, hrv] at hu; cases hu
          exact hf u b (by rw [assignSet_ne ρ hne]; exact hu)
        have hev := hsound f hf0
        simpa [QueryDT.eval, hfv] using hev
      · have hfv : f v = true := hf v true (assignSet_self ρ v true)
        have hf0 : ∀ u b, ρ u = some b → f u = b := fun u b hu => by
          have hne : u ≠ v := fun h => by rw [h, hrv] at hu; cases hu
          exact hf u b (by rw [assignSet_ne ρ hne]; exact hu)
        have hev := hsound f hf0
        simpa [QueryDT.eval, hfv] using hev

/-- Compile a `SolvesDT d (cnfSearchProblem cnf hunsat)` witness into a `TreeResProof cnf`
of depth at most `d` and at most `2 ^ d` leaves. -/
theorem solvesDT_to_treeRes {n d : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (hsol : SolvesDT d (cnfSearchProblem cnf hunsat)) :
    ∃ p : TreeResProof cnf, treeResDepth p.tree ≤ d ∧ p.tree.leaves ≤ 2 ^ d := by
  obtain ⟨t, ht, hverify⟩ := hsol
  let dt : DPLLTree n := queryDTToDPLL cnf t (emptyAssign n)
  have hvalid : dt.isValid cnf (emptyAssign n) = true :=
    queryDTToDPLL_valid cnf t (emptyAssign n) fun f _ => by
      have hv := hverify f
      simpa [cnfSearchProblem] using hv
  let dref : DPLLRefutation cnf := ⟨dt, hvalid⟩
  let p := dref.toTreeRes
  refine ⟨p, ?_, ?_⟩
  · exact le_trans (dpllToTreeRes_depth_le dt (emptyAssign n)) (queryDTToDPLL_depth_le cnf t ht _)
  · exact le_trans (dpllToTreeRes_leaves_le dt (emptyAssign n)) (queryDTToDPLL_leaves_le cnf t ht _)

/-- **Exact Query-`TFNP` ↔ Tree-Resolution Depth Dictionary (`SolvesDT ↔ TreeRes`):**
`cnfSearchProblem cnf hunsat` is solvable in decision-tree depth `≤ d` if and only if `cnf` admits
a `TreeResProof` of depth `≤ d`. -/
theorem treeRes_depth_iff_solvesDT {n d : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable) :
    (∃ p : TreeResProof cnf, treeResDepth p.tree ≤ d) ↔ SolvesDT d (cnfSearchProblem cnf hunsat) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨t, ht_le, hdt⟩ := treeRes_solves_cnfSearch cnf hunsat p
    exact ⟨t, QueryDT.depthLe_mono hp ht_le, hdt⟩
  · intro h
    obtain ⟨p, hp, _⟩ := solvesDT_to_treeRes hunsat h
    exact ⟨p, hp⟩

end PNP.QueryTFNPBridge


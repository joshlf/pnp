/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRS25NonAssocAlgebraCore
import PNP.MRS25HomogenizationCore
import PNP.RazShpilkaDeterministicNCPIT

/-!
# White-Box Nonassociative PIT (`MRS25` Section 4)

This module formalizes deterministic white-box polynomial identity testing (`Theorem 3`,
`Claim 14`, `[MRS25-E2]`) for commutative nonassociative DAG circuits over arbitrary fields
`[Field F]` (including `ZMod 2`):

- Formalizes `evalLeafGateVec`, `[MRS25-E2]`-guarded `evalProdGateVec`, `nonAssocWhiteBoxPIT`,
  and operation-instrumented `nonAssocWhiteBoxPITCounted` via `RazShpilkaDeterministicNCPIT`.
- Proves `Claim 14` (`claim14_whitebox_span_invariant`), `Theorem 3`
  (`theorem3_whitebox_nonassoc_pit`), `nonAssocWhiteBoxPITCounted_spec` (`O(n s^2 + d^2 s^4)`
  field ops), and the `ZMod 2` characteristic-2 witness (`theorem3_zmod2_x0sq_witness`).

The uniform `Type 0` clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `InBM_P` decider over `ZMod 2`
downstream of `Theorem 3` lives in `PNP.MRS25ClockedGF2PITCore`.
-/

set_option autoImplicit false

namespace PNP.MRS25WhiteBoxAndClockedPITCore

open scoped BigOperators
open PNP.FLOS20NonAssocHankelRankCore
open PNP.MRS25NonAssocAlgebraCore
open PNP.MRS25HomogenizationCore
open PNP.RazShpilkaDeterministicNCPIT

/-! ## Section 1: Deterministic `poly(n, s, d)` White-Box PIT (`Theorem 3`, `Claim 14`, `[MRS25-E2]`) -/

/-- Out-of-bounds-safe vector coordinate lookup on `Fin W → F`. -/
def vecGetD {F : Type} [Zero F] {W : Nat} (v : Fin W → F) (k : Nat) : F :=
  if h : k < W then v ⟨k, h⟩ else 0

/-- Commutative polynomial evaluated at wire `v` of `C : NonAssocArithCircuit F n`. -/
noncomputable def evalCommGate {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (v : Nat) : CommNonAssocPoly F n :=
  (evalCommGates [] C.gates).getD v (CommNonAssocPoly.const 0)

/-- Coefficient vector across all gates of `C` at a commutative parse tree `u : CommTree (Fin n)`. -/
noncomputable def commGateVec {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (u : CommTree (Fin n)) : Fin C.size → F :=
  fun v => (evalCommGate C v.val).2 u

private lemma list_split_at {α : Type} :
    ∀ (l : List α) (v : Nat) (hv : v < l.length),
      l = l.take v ++ [l[v]'hv] ++ l.drop (v + 1)
  | [], _, hv => absurd hv (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, v + 1, hv => by
      have ih := list_split_at xs v (Nat.lt_of_succ_lt_succ hv)
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) ih

private lemma list_getD_append_singleton {α : Type} (l : List α) (y d : α) :
    (l ++ [y]).getD l.length d = y := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, List.length_cons, List.getD_cons_succ]; exact ih

private lemma nonAssocGatesValid_at {F : Type} {n : Nat} :
    ∀ (gs : List (NonAssocGate F n)) (idx v : Nat),
      nonAssocGatesValid idx gs = true → (hv : v < gs.length) →
      (gs[v]'hv).valid (idx + v) = true
  | [], _, v, _, hv => absurd hv (Nat.not_lt_zero _)
  | _ :: _, idx, 0, h, _ => by
      simp only [nonAssocGatesValid, Bool.and_eq_true] at h
      exact h.1
  | _ :: gs, idx, v + 1, h, hv => by
      simp only [nonAssocGatesValid, Bool.and_eq_true] at h
      have hrec := nonAssocGatesValid_at gs (idx + 1) v h.2 (Nat.lt_of_succ_lt_succ hv)
      simpa [Nat.add_assoc, Nat.add_comm 1 v] using hrec

private lemma evalCommGates_len {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (CommNonAssocPoly F n)) (gs : List (NonAssocGate F n)) :
    (evalCommGates vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalCommGates]
  | cons _ _ ih => simp only [evalCommGates]; rw [ih]; simp [List.length_cons]; omega

private lemma evalCommGates_append {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (CommNonAssocPoly F n)) (gs₁ gs₂ : List (NonAssocGate F n)) :
    evalCommGates vals (gs₁ ++ gs₂) = evalCommGates (evalCommGates vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, evalCommGates, ih]

private lemma evalCommGates_prefix_getD {F : Type} [CommSemiring F] {n : Nat}
    (vals : List (CommNonAssocPoly F n)) (gs : List (NonAssocGate F n)) {k : Nat}
    (hk : k < vals.length) :
    (evalCommGates vals gs).getD k (CommNonAssocPoly.const 0) =
      vals.getD k (CommNonAssocPoly.const 0) := by
  induction gs generalizing vals with
  | nil => rfl
  | cons _ _ ih =>
      simp only [evalCommGates]
      rw [ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma evalCommGate_step {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (v : Fin C.size) :
    evalCommGate C v.val =
      match C.gates[v.val]'v.isLt with
      | .const c => CommNonAssocPoly.const c
      | .var i => CommNonAssocPoly.var i
      | .linComb c₁ a c₂ b =>
          CommNonAssocPoly.add
            (CommNonAssocPoly.smul c₁ (evalCommGate C a))
            (CommNonAssocPoly.smul c₂ (evalCommGate C b))
      | .mul a b =>
          CommNonAssocPoly.mul (evalCommGate C a) (evalCommGate C b) := by
  have hv_lt : v.val < C.gates.length := v.isLt
  let pref := C.gates.take v.val
  let suf := C.gates.drop (v.val + 1)
  have hsplit : C.gates = pref ++ [C.gates[v.val]'hv_lt] ++ suf := list_split_at C.gates v.val hv_lt
  have hplen : pref.length = v.val := List.length_take_of_le (Nat.le_of_lt hv_lt)
  have hev_len : (evalCommGates ([] : List (CommNonAssocPoly F n)) pref).length = v.val := by
    rw [evalCommGates_len, List.length_nil, Nat.zero_add, hplen]
  have hval_pref : ∀ a < v.val,
      (evalCommGates ([] : List (CommNonAssocPoly F n)) pref).getD a (CommNonAssocPoly.const 0) =
        evalCommGate C a := fun a ha => by
    unfold evalCommGate
    conv_rhs => rw [hsplit, List.append_assoc, evalCommGates_append]
    exact (evalCommGates_prefix_getD _ _ (by rw [hev_len]; exact ha)).symm
  have hgv := nonAssocGatesValid_at C.gates 0 v.val (Bool.and_eq_true _ _ |>.mp hwf).1 hv_lt
  rw [Nat.zero_add] at hgv
  let g := C.gates[v.val]'hv_lt
  let p_pre := evalCommGates ([] : List (CommNonAssocPoly F n)) pref
  let res_g : CommNonAssocPoly F n := match g with
    | .const c => CommNonAssocPoly.const c
    | .var i => CommNonAssocPoly.var i
    | .linComb c₁ a c₂ b =>
        CommNonAssocPoly.add
          (CommNonAssocPoly.smul c₁ (p_pre.getD a (CommNonAssocPoly.const 0)))
          (CommNonAssocPoly.smul c₂ (p_pre.getD b (CommNonAssocPoly.const 0)))
    | .mul a b =>
        CommNonAssocPoly.mul
          (p_pre.getD a (CommNonAssocPoly.const 0))
          (p_pre.getD b (CommNonAssocPoly.const 0))
  have hev_v : evalCommGate C v.val = res_g := by
    unfold evalCommGate
    rw [hsplit, evalCommGates_append, evalCommGates_append]
    change (evalCommGates (evalCommGates p_pre [g]) suf).getD v.val (CommNonAssocPoly.const 0) = res_g
    have h1 : evalCommGates p_pre [g] = p_pre ++ [res_g] := rfl
    rw [h1]
    have hlt_pre : v.val < (p_pre ++ [res_g]).length := by simp [p_pre, hev_len]
    rw [evalCommGates_prefix_getD _ _ hlt_pre]
    conv_lhs => rw [show v.val = p_pre.length from hev_len.symm]
    exact list_getD_append_singleton p_pre res_g (CommNonAssocPoly.const 0)
  rw [hev_v]
  dsimp only [res_g, g]
  cases hg : C.gates[v.val]'hv_lt with
  | const c => rfl
  | var i => rfl
  | linComb c₁ a c₂ b =>
      rw [hg] at hgv
      simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
      dsimp only [p_pre]
      rw [hval_pref a hgv.1, hval_pref b hgv.2]
  | mul a b =>
      rw [hg] at hgv
      simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
      dsimp only [p_pre]
      rw [hval_pref a hgv.1, hval_pref b hgv.2]

private lemma evalCommGate_fst_eq_constPart {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (v : Nat) :
    (evalCommGate C v).1 = (evalNonAssocConstPart [] C.gates).getD v 0 := by
  have hgen : ∀ (gs : List (NonAssocGate F n)) (vals : List (NonAssocPoly F n)),
      evalCommGates (vals.map projToComm) gs = (evalNonCommGates vals gs).map projToComm := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vals
        have hget : ∀ k, (vals.map projToComm).getD k (CommNonAssocPoly.const 0) =
            projToComm (vals.getD k (NonAssocPoly.const 0)) := fun k => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases vals[k]? with
          | none => simp [projToComm, NonAssocPoly.const, CommNonAssocPoly.const]
          | some _ => rfl
        cases g with
        | const c =>
            simp only [evalCommGates, evalNonCommGates]
            have hc : (CommNonAssocPoly.const (n := n) c : CommNonAssocPoly F n) =
                projToComm (NonAssocPoly.const (n := n) c) := by
              simp [projToComm, NonAssocPoly.const, CommNonAssocPoly.const]
            rw [hc, ← List.map_singleton, ← List.map_append]; exact ih _
        | var i =>
            simp only [evalCommGates, evalNonCommGates]
            have hv : CommNonAssocPoly.var (F := F) i = projToComm (NonAssocPoly.var i) := by
              simp [projToComm, NonAssocPoly.var, CommNonAssocPoly.var,
                Finsupp.mapDomain_single, commTreeLeaf]
            rw [hv, ← List.map_singleton, ← List.map_append]; exact ih _
        | linComb c₁ a c₂ b =>
            simp only [evalCommGates, evalNonCommGates]
            rw [hget a, hget b]
            have hl : CommNonAssocPoly.add
                (CommNonAssocPoly.smul c₁ (projToComm (vals.getD a (NonAssocPoly.const 0))))
                (CommNonAssocPoly.smul c₂ (projToComm (vals.getD b (NonAssocPoly.const 0)))) =
                projToComm (NonAssocPoly.add
                  (NonAssocPoly.smul c₁ (vals.getD a (NonAssocPoly.const 0)))
                  (NonAssocPoly.smul c₂ (vals.getD b (NonAssocPoly.const 0)))) := by
              simp [projToComm, NonAssocPoly.add, NonAssocPoly.smul,
                CommNonAssocPoly.add, CommNonAssocPoly.smul,
                Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
            rw [hl, ← List.map_singleton, ← List.map_append]; exact ih _
        | mul a b =>
            simp only [evalCommGates, evalNonCommGates]
            rw [hget a, hget b, ← projToComm_mul, ← List.map_singleton, ← List.map_append]
            exact ih _
  have h := hgen C.gates []
  simp only [List.map_nil] at h
  unfold evalCommGate
  rw [h, evalNonAssocConstPart_eq_fst]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  let l := evalNonCommGates [] C.gates
  cases l[v]? with
  | none => rfl
  | some p => rfl

/-- Computable gate-vector sweep for degree-`1` leaf variable `x_i`. -/
def evalLeafGateVecGo {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat}
    (consts : List F) (i : Fin n) (vals : List F) : List (NonAssocGate F n) → List F
  | [] => vals
  | g :: gs =>
      let v : F := match g with
        | .const _ => 0
        | .var j => if i = j then 1 else 0
        | .linComb c₁ a c₂ b => c₁ * vals.getD a 0 + c₂ * vals.getD b 0
        | .mul a b => consts.getD a 0 * vals.getD b 0 + consts.getD b 0 * vals.getD a 0
      evalLeafGateVecGo consts i (vals ++ [v]) gs

/-- Computable coefficient vector across all gates of `C` at degree-`1` leaf monomial `x_i`. -/
def evalLeafGateVec {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (consts : List F) (i : Fin n) : Fin C.size → F :=
  let res := evalLeafGateVecGo consts i [] C.gates
  fun v => res.getD v.val 0

/-- Computable `[MRS25-E2]` gate-vector sweep for node monomial `u₁ * u₂`, guarding `isSame`
so diagonal squares count `vL[a] * vL[b]` once and off-diagonal pairs sum both orders. -/
def evalProdGateVecGo {F : Type} [CommSemiring F] {n W : Nat}
    (consts : List F) (vL vR : Fin W → F) (isSame : Bool)
    (vals : List F) : List (NonAssocGate F n) → List F
  | [] => vals
  | g :: gs =>
      let v : F := match g with
        | .const _ => 0
        | .var _ => 0
        | .linComb c₁ a c₂ b => c₁ * vals.getD a 0 + c₂ * vals.getD b 0
        | .mul a b =>
            let cross :=
              if isSame then vecGetD vL a * vecGetD vL b
              else vecGetD vL a * vecGetD vR b + vecGetD vR a * vecGetD vL b
            cross + vals.getD a 0 * consts.getD b 0 + consts.getD a 0 * vals.getD b 0
      evalProdGateVecGo consts vL vR isSame (vals ++ [v]) gs

/-- Computable `[MRS25-E2]` product-gate coefficient vector across all gates of `C`. -/
def evalProdGateVec {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (consts : List F) (vL vR : Fin C.size → F) (isSame : Bool) :
    Fin C.size → F :=
  let res := evalProdGateVecGo consts vL vR isSame [] C.gates
  fun v => res.getD v.val 0

private lemma evalLeafGateVecGo_len {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat}
    (consts : List F) (i : Fin n) (vals : List F) (gs : List (NonAssocGate F n)) :
    (evalLeafGateVecGo consts i vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalLeafGateVecGo]
  | cons _ _ ih => simp only [evalLeafGateVecGo]; rw [ih]; simp [List.length_cons]; omega

private lemma evalLeafGateVecGo_append {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat}
    (consts : List F) (i : Fin n) (vals : List F) (gs₁ gs₂ : List (NonAssocGate F n)) :
    evalLeafGateVecGo consts i vals (gs₁ ++ gs₂) =
      evalLeafGateVecGo consts i (evalLeafGateVecGo consts i vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, evalLeafGateVecGo, ih]

private lemma evalLeafGateVecGo_prefix_getD {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat}
    (consts : List F) (i : Fin n) (vals : List F) (gs : List (NonAssocGate F n)) {k : Nat}
    (hk : k < vals.length) :
    (evalLeafGateVecGo consts i vals gs).getD k 0 = vals.getD k 0 := by
  induction gs generalizing vals with
  | nil => rfl
  | cons _ _ ih =>
      simp only [evalLeafGateVecGo]
      rw [ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma evalProdGateVecGo_len {F : Type} [CommSemiring F] {n W : Nat}
    (consts : List F) (vL vR : Fin W → F) (isSame : Bool)
    (vals : List F) (gs : List (NonAssocGate F n)) :
    (evalProdGateVecGo consts vL vR isSame vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalProdGateVecGo]
  | cons _ _ ih => simp only [evalProdGateVecGo]; rw [ih]; simp [List.length_cons]; omega

private lemma evalProdGateVecGo_append {F : Type} [CommSemiring F] {n W : Nat}
    (consts : List F) (vL vR : Fin W → F) (isSame : Bool)
    (vals : List F) (gs₁ gs₂ : List (NonAssocGate F n)) :
    evalProdGateVecGo consts vL vR isSame vals (gs₁ ++ gs₂) =
      evalProdGateVecGo consts vL vR isSame
        (evalProdGateVecGo consts vL vR isSame vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, evalProdGateVecGo, ih]

private lemma evalProdGateVecGo_prefix_getD {F : Type} [CommSemiring F] {n W : Nat}
    (consts : List F) (vL vR : Fin W → F) (isSame : Bool)
    (vals : List F) (gs : List (NonAssocGate F n)) {k : Nat} (hk : k < vals.length) :
    (evalProdGateVecGo consts vL vR isSame vals gs).getD k 0 = vals.getD k 0 := by
  induction gs generalizing vals with
  | nil => rfl
  | cons _ _ ih =>
      simp only [evalProdGateVecGo]
      rw [ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Exact correctness of `evalLeafGateVec`: agrees with `commGateVec C (commTreeLeaf i)` on every
gate of any well-formed `C`. -/
theorem evalLeafGateVec_eq {F : Type} [CommSemiring F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (i : Fin n) :
    evalLeafGateVec C (evalNonAssocConstPart [] C.gates) i = commGateVec C (commTreeLeaf i) := by
  ext ⟨v, hv⟩
  induction v using Nat.strongRecOn with
  | ind v ih =>
      let consts := evalNonAssocConstPart [] C.gates
      have hcomm := evalCommGate_step C hwf ⟨v, hv⟩
      let pref := C.gates.take v
      let suf := C.gates.drop (v + 1)
      have hsplit : C.gates = pref ++ [C.gates[v]'hv] ++ suf := list_split_at C.gates v hv
      have hplen : pref.length = v := List.length_take_of_le (Nat.le_of_lt hv)
      have hlen_go : (evalLeafGateVecGo consts i [] pref).length = v := by
        rw [evalLeafGateVecGo_len, List.length_nil, Nat.zero_add, hplen]
      have hpre : ∀ a, (ha : a < v) →
          (evalLeafGateVecGo consts i [] pref).getD a 0 =
            commGateVec C (commTreeLeaf i) ⟨a, lt_trans ha hv⟩ := fun a ha => by
        have h1 : (evalLeafGateVecGo consts i [] pref).getD a 0 =
            evalLeafGateVec C consts i ⟨a, lt_trans ha hv⟩ := by
          dsimp only [evalLeafGateVec]
          conv_rhs => rw [hsplit, List.append_assoc, evalLeafGateVecGo_append]
          exact (evalLeafGateVecGo_prefix_getD consts i _ _ (by rw [hlen_go]; exact ha)).symm
        rw [h1]
        exact ih a ha (lt_trans ha hv)
      let stepVal : F := match C.gates[v]'hv with
        | .const _ => 0
        | .var j => if i = j then 1 else 0
        | .linComb c₁ a c₂ b =>
            c₁ * (evalLeafGateVecGo consts i [] pref).getD a 0 +
            c₂ * (evalLeafGateVecGo consts i [] pref).getD b 0
        | .mul a b =>
            consts.getD a 0 * (evalLeafGateVecGo consts i [] pref).getD b 0 +
            consts.getD b 0 * (evalLeafGateVecGo consts i [] pref).getD a 0
      have hlhs : evalLeafGateVec C consts i ⟨v, hv⟩ = stepVal := by
        dsimp only [evalLeafGateVec]
        rw [hsplit, evalLeafGateVecGo_append, evalLeafGateVecGo_append]
        have hstep1 : evalLeafGateVecGo consts i (evalLeafGateVecGo consts i [] pref) [C.gates[v]'hv] =
            evalLeafGateVecGo consts i [] pref ++ [stepVal] := rfl
        rw [hstep1]
        have hlt_pre : v < (evalLeafGateVecGo consts i [] pref ++ [stepVal]).length := by
          simp [hlen_go]
        rw [evalLeafGateVecGo_prefix_getD consts i _ _ hlt_pre]
        conv_lhs => rw [show v = (evalLeafGateVecGo consts i [] pref).length from hlen_go.symm]
        exact list_getD_append_singleton (evalLeafGateVecGo consts i [] pref) stepVal 0
      have hgv := nonAssocGatesValid_at C.gates 0 v (Bool.and_eq_true _ _ |>.mp hwf).1 hv
      rw [Nat.zero_add] at hgv
      change evalLeafGateVec C consts i ⟨v, hv⟩ = (evalCommGate C v).2 (commTreeLeaf i)
      rw [hlhs, hcomm]
      dsimp only [stepVal]
      cases hg : C.gates[v]'hv with
      | const c => simp [CommNonAssocPoly.const]
      | var j =>
          by_cases hij : i = j
          · subst hij; simp [CommNonAssocPoly.var]
          · have hne : commTreeLeaf j ≠ commTreeLeaf i := fun h => hij (commTreeLeaf_inj h).symm
            simp only [CommNonAssocPoly.var, Finsupp.single_apply, hij, hne, ↓reduceIte]
      | linComb c₁ a c₂ b =>
          rw [hg] at hgv
          simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          dsimp only
          rw [hpre a hgv.1, hpre b hgv.2]
          simp [CommNonAssocPoly.add, CommNonAssocPoly.smul, commGateVec]
      | mul a b =>
          rw [hg] at hgv
          simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          dsimp only
          rw [hpre a hgv.1, hpre b hgv.2]
          simp only [CommNonAssocPoly.mul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, mulNonConstComm_apply_leaf, add_zero]
          simp only [consts, ← evalCommGate_fst_eq_constPart C a, ← evalCommGate_fst_eq_constPart C b]
          rfl

/-- Exact `[MRS25-E2]` correctness of `evalProdGateVec`: when `vL = commGateVec C L`,
`vR = commGateVec C R`, and `isSame = decide (L = R)`, agrees with `commGateVec C (commTreeNode L R)`. -/
theorem evalProdGateVec_eq {F : Type} [CommSemiring F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true)
    (L R : CommTree (Fin n)) (vL vR : Fin C.size → F)
    (hvL : vL = commGateVec C L) (hvR : vR = commGateVec C R) (isSame : Bool)
    (his : isSame = true ↔ L = R) :
    evalProdGateVec C (evalNonAssocConstPart [] C.gates) vL vR isSame =
      commGateVec C (commTreeNode L R) := by
  subst hvL; subst hvR
  ext ⟨v, hv⟩
  induction v using Nat.strongRecOn with
  | ind v ih =>
      let consts := evalNonAssocConstPart [] C.gates
      have hcomm := evalCommGate_step C hwf ⟨v, hv⟩
      let pref := C.gates.take v
      let suf := C.gates.drop (v + 1)
      have hsplit : C.gates = pref ++ [C.gates[v]'hv] ++ suf := list_split_at C.gates v hv
      have hplen : pref.length = v := List.length_take_of_le (Nat.le_of_lt hv)
      have hlen_go : (evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref).length = v := by
        rw [evalProdGateVecGo_len, List.length_nil, Nat.zero_add, hplen]
      have hpre : ∀ a, (ha : a < v) →
          (evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref).getD a 0 =
            commGateVec C (commTreeNode L R) ⟨a, lt_trans ha hv⟩ := fun a ha => by
        have h1 : (evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref).getD a 0 =
            evalProdGateVec C consts (commGateVec C L) (commGateVec C R) isSame ⟨a, lt_trans ha hv⟩ := by
          dsimp only [evalProdGateVec]
          conv_rhs => rw [hsplit, List.append_assoc, evalProdGateVecGo_append]
          exact (evalProdGateVecGo_prefix_getD consts _ _ _ _ _ (by rw [hlen_go]; exact ha)).symm
        rw [h1]
        exact ih a ha (lt_trans ha hv)
      let stepVal : F := match C.gates[v]'hv with
        | .const _ => 0
        | .var _ => 0
        | .linComb c₁ a c₂ b =>
            c₁ * (evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref).getD a 0 +
            c₂ * (evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref).getD b 0
        | .mul a b =>
            let cross :=
              if isSame then vecGetD (commGateVec C L) a * vecGetD (commGateVec C L) b
              else vecGetD (commGateVec C L) a * vecGetD (commGateVec C R) b +
                   vecGetD (commGateVec C R) a * vecGetD (commGateVec C L) b
            cross +
            (evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref).getD a 0 *
              consts.getD b 0 +
            consts.getD a 0 *
              (evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref).getD b 0
      have hlhs : evalProdGateVec C consts (commGateVec C L) (commGateVec C R) isSame ⟨v, hv⟩ = stepVal := by
        dsimp only [evalProdGateVec]
        rw [hsplit, evalProdGateVecGo_append, evalProdGateVecGo_append]
        have hstep1 : evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame
            (evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref)
            [C.gates[v]'hv] =
            evalProdGateVecGo consts (commGateVec C L) (commGateVec C R) isSame [] pref ++ [stepVal] := rfl
        rw [hstep1]
        have hlt_pre : v < ((evalProdGateVecGo consts (commGateVec C L)
            (commGateVec C R) isSame [] pref) ++ [stepVal]).length := by
          simp [hlen_go]
        rw [evalProdGateVecGo_prefix_getD consts _ _ _ _ _ hlt_pre]
        conv_lhs =>
          rw [show v = (evalProdGateVecGo consts (commGateVec C L)
            (commGateVec C R) isSame [] pref).length from hlen_go.symm]
        exact list_getD_append_singleton _ stepVal 0
      have hgv := nonAssocGatesValid_at C.gates 0 v (Bool.and_eq_true _ _ |>.mp hwf).1 hv
      rw [Nat.zero_add] at hgv
      change evalProdGateVec C consts (commGateVec C L) (commGateVec C R) isSame ⟨v, hv⟩ =
        (evalCommGate C v).2 (commTreeNode L R)
      rw [hlhs, hcomm]
      dsimp only [stepVal]
      cases hg : C.gates[v]'hv with
      | const c => simp [CommNonAssocPoly.const]
      | var j =>
          simp only [CommNonAssocPoly.var, Finsupp.single_apply]
          simp [(commTreeNode_ne_leaf L R j).symm]
      | linComb c₁ a c₂ b =>
          rw [hg] at hgv
          simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          dsimp only
          rw [hpre a hgv.1, hpre b hgv.2]
          simp [CommNonAssocPoly.add, CommNonAssocPoly.smul, commGateVec]
      | mul a b =>
          rw [hg] at hgv
          simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
          dsimp only
          rw [hpre a hgv.1, hpre b hgv.2, ← commProductGateCoeff_eq_mul_coeff]
          simp only [commProductGateCoeff, consts, ← evalCommGate_fst_eq_constPart C a,
            ← evalCommGate_fst_eq_constPart C b]
          have ha_lt : a < C.size := lt_trans hgv.1 hv
          have hb_lt : b < C.size := lt_trans hgv.2 hv
          have hva : vecGetD (commGateVec C L) a = (evalCommGate C a).2 L := by
            simp [vecGetD, ha_lt, commGateVec]
          have hvb : vecGetD (commGateVec C L) b = (evalCommGate C b).2 L := by
            simp [vecGetD, hb_lt, commGateVec]
          have hwa : vecGetD (commGateVec C R) a = (evalCommGate C a).2 R := by
            simp [vecGetD, ha_lt, commGateVec]
          have hwb : vecGetD (commGateVec C R) b = (evalCommGate C b).2 R := by
            simp [vecGetD, hb_lt, commGateVec]
          rw [hva, hvb, hwa, hwb]
          by_cases hLR : L = R
          · have hst : isSame = true := his.mpr hLR
            simp [hst, hLR, commGateVec]
          · have hsf : isSame = false := Bool.eq_false_iff.mpr fun ht => hLR (his.mp ht)
            simp [hsf, hLR, commGateVec]

/-- Basis + spanning-vector accumulator for one homogeneous degree in `nonAssocWhiteBoxPIT`. -/
abbrev LayerBasis (F : Type) (W : Nat) : Type :=
  PivotBasis F W × List (Fin W → F)

/-- Incrementally insert candidate vector `v` into a `(PivotBasis, vecs)` layer pair, keeping the
unreduced vector `v` in `vecs` iff Gaussian reduction against `st.1` discovers a new pivot. -/
def insertBasisVec {F : Type} [Field F] [DecidableEq F] {W : Nat}
    (st : LayerBasis F W) (v : Fin W → F) : LayerBasis F W :=
  let r := reduceVec st.1 v
  match findPivot? r with
  | none => st
  | some p => (insertPivotRow (p, vecScale (r p)⁻¹ r) st.1, st.2 ++ [v])

/-- Instrumented `insertBasisVec` accumulating exact field operations. -/
def insertBasisVecCounted {F : Type} [Field F] [DecidableEq F] {W : Nat}
    (st : LayerBasis F W) (v : Fin W → F) : OpCounted (LayerBasis F W) :=
  ⟨insertBasisVec st v, insertVecOpCost st.1 v⟩

/-- Degree-by-degree list builder for `nonAssocWhiteBoxPIT`, evaluating `deg = 0..d` once each
in `poly(n, C.size, d)` field operations. -/
def whiteBoxLayersGo {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (consts : List F) :
    Nat → List (LayerBasis F C.size) → List (LayerBasis F C.size)
  | 0, acc => acc
  | rem + 1, acc =>
      let deg := acc.length
      let st : LayerBasis F C.size :=
        match deg with
        | 0 => ([], [])
        | 1 => (List.finRange n).foldl
            (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], [])
        | k + 2 =>
            ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
              let d₂ := deg - d₁
              let vecs₁ := (acc.getD d₁ ([], [])).2
              let vecs₂ := (acc.getD d₂ ([], [])).2
              vecs₁.foldl (fun cur₁ vL =>
                vecs₂.foldl (fun cur₂ vR =>
                  let isSame := decide (d₁ = d₂) && decide (vL = vR)
                  insertBasisVec cur₂ (evalProdGateVec C consts vL vR isSame))
                  cur₁)
                cur)
              ([], [])
      whiteBoxLayersGo C consts rem (acc ++ [st])

/-- Deterministic `poly(n, s, d)` white-box PIT algorithm (`Theorem 3`) for commutative
nonassociative DAG circuits `C` over **every** field `[Field F]`. -/
def nonAssocWhiteBoxPIT {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (d : Nat) : Bool :=
  if h : C.out < C.size then
    let consts := evalNonAssocConstPart [] C.gates
    let layers := whiteBoxLayersGo C consts (d + 1) []
    decide (consts.getD C.out 0 = 0) &&
      layers.all fun st => st.1.all fun row => decide (row.2 ⟨C.out, h⟩ = 0)
  else false

/-- Instrumented `foldl` over `xs` counting `genOps` candidate-generation ops plus `insertVec` ops. -/
private def foldlInsertBasisCounted {F : Type} [Field F] [DecidableEq F] {α : Type} {W : Nat}
    (genOps : Nat) (f : α → Fin W → F) (xs : List α) (st : LayerBasis F W) :
    OpCounted (LayerBasis F W) :=
  xs.foldl (fun acc x =>
    let ins := insertBasisVecCounted acc.val (f x)
    ⟨ins.val, acc.ops + genOps + ins.ops⟩) ⟨st, 0⟩

private lemma foldlInsertBasisCounted_val {F : Type} [Field F] [DecidableEq F] {α : Type} {W : Nat}
    (genOps : Nat) (f : α → Fin W → F) (xs : List α) (st : LayerBasis F W) :
    (foldlInsertBasisCounted genOps f xs st).val =
      xs.foldl (fun cur x => insertBasisVec cur (f x)) st := by
  dsimp only [foldlInsertBasisCounted]
  suffices h : ∀ (acc : OpCounted (LayerBasis F W)),
      (xs.foldl (fun acc x =>
        let ins := insertBasisVecCounted acc.val (f x)
        ⟨ins.val, acc.ops + genOps + ins.ops⟩) acc).val =
      xs.foldl (fun cur x => insertBasisVec cur (f x)) acc.val from h ⟨st, 0⟩
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      exact ih ⟨insertBasisVec acc.val (f x), _⟩

/-- Instrumented `whiteBoxLayersGo` counting exact field operations (`evalLeafGateVec`,
`evalProdGateVec`, and `insertVecOpCost`). -/
def whiteBoxLayersGoCounted {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (consts : List F) :
    Nat → List (LayerBasis F C.size) → OpCounted (List (LayerBasis F C.size))
  | 0, acc => ⟨acc, 0⟩
  | rem + 1, acc =>
      let deg := acc.length
      let stepRes : OpCounted (LayerBasis F C.size) :=
        match deg with
        | 0 => ⟨([], []), 0⟩
        | 1 => foldlInsertBasisCounted (4 * C.size) (evalLeafGateVec C consts) (List.finRange n) ([], [])
        | k + 2 =>
            ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
              let d₂ := deg - d₁
              let vecs₁ := (acc.getD d₁ ([], [])).2
              let vecs₂ := (acc.getD d₂ ([], [])).2
              vecs₁.foldl (fun cur₁ vL =>
                let inner := foldlInsertBasisCounted (6 * C.size)
                  (fun vR =>
                    let isSame := decide (d₁ = d₂) && decide (vL = vR)
                    evalProdGateVec C consts vL vR isSame)
                  vecs₂ cur₁.val
                ⟨inner.val, cur₁.ops + inner.ops⟩)
                cur)
              ⟨([], []), 0⟩
      let tail := whiteBoxLayersGoCounted C consts rem (acc ++ [stepRes.val])
      ⟨tail.val, stepRes.ops + tail.ops⟩

/-- Instrumented `nonAssocWhiteBoxPITCounted` matching `nonAssocWhiteBoxPIT C d` identically while
certifying an explicit `poly(n, C.size, d)` operation count. -/
def nonAssocWhiteBoxPITCounted {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (d : Nat) : OpCounted Bool :=
  if h : C.out < C.size then
    let consts := evalNonAssocConstPart [] C.gates
    let layersRes := whiteBoxLayersGoCounted C consts (d + 1) []
    let ok := decide (consts.getD C.out 0 = 0) &&
      layersRes.val.all fun st => st.1.all fun row => decide (row.2 ⟨C.out, h⟩ = 0)
    ⟨ok, 3 * C.size + layersRes.ops⟩
  else ⟨false, 0⟩

private lemma insertBasisVec_fst {F : Type} [Field F] [DecidableEq F] {W : Nat}
    (st : LayerBasis F W) (v : Fin W → F) :
    (insertBasisVec st v).1 = insertVec st.1 v := by
  dsimp only [insertBasisVec, insertVec]
  cases findPivot? (reduceVec st.1 v) <;> rfl

private lemma whiteBoxLayersGo_len {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (consts : List F) (rem : Nat) (acc : List (LayerBasis F C.size)) :
    (whiteBoxLayersGo C consts rem acc).length = acc.length + rem := by
  induction rem generalizing acc with
  | zero => simp [whiteBoxLayersGo]
  | succ rem ih => simp only [whiteBoxLayersGo]; rw [ih]; simp; omega

private lemma whiteBoxLayersGo_prefix_getD {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (consts : List F) (rem : Nat) (acc : List (LayerBasis F C.size))
    {k : Nat} (hk : k < acc.length) :
    (whiteBoxLayersGo C consts rem acc).getD k ([], []) = acc.getD k ([], []) := by
  induction rem generalizing acc with
  | zero => rfl
  | succ rem ih =>
      simp only [whiteBoxLayersGo]
      rw [ih _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private def LayerAccumOK {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (deg : Nat) (st : LayerBasis F C.size) : Prop :=
  ValidBasis st.1 ∧ st.1.length = st.2.length ∧
  (∀ v, InVecSpan (basisVecs st.1) v ↔ InVecSpan st.2 v) ∧
  st.2.Pairwise (· ≠ ·) ∧
  ∃ trees : List (LabelTree (Fin n)), trees.length = st.2.length ∧
    (∀ t ∈ trees, t.deg = deg) ∧ trees.Pairwise (fun a b => ¬ CommTreeRel a b) ∧
    st.2 = trees.map fun t => commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) t)

private lemma insertBasisVec_accumOK {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (deg : Nat) {st : LayerBasis F C.size}
    (hOK : LayerAccumOK C deg st) (t : LabelTree (Fin n)) (ht : t.deg = deg) :
    LayerAccumOK C deg (insertBasisVec st (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) t))) ∧
    InVecSpan (basisVecs (insertBasisVec st (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) t))).1)
      (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) t)) := by
  let v := commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) t)
  rcases hOK with ⟨hB, hlen, hspan, hpw, trees, htlen, htdeg, htpw, hmap⟩
  have hvin_new : InVecSpan (basisVecs (insertBasisVec st v).1) v := by
    rw [insertBasisVec_fst, inVecSpan_insertVec_iff hB]
    exact inVecSpan_mem List.mem_cons_self
  refine ⟨?_, hvin_new⟩
  dsimp only [insertBasisVec]
  cases hp : findPivot? (reduceVec st.1 v) with
  | none => exact ⟨hB, hlen, hspan, hpw, trees, htlen, htdeg, htpw, hmap⟩
  | some p =>
      have hfst : (insertPivotRow (p, vecScale ((reduceVec st.1 v) p)⁻¹ (reduceVec st.1 v)) st.1) =
          insertVec st.1 v := by
        dsimp only [insertVec]; rw [hp]
      have hB' : ValidBasis (insertPivotRow (p, vecScale ((reduceVec st.1 v) p)⁻¹ (reduceVec st.1 v)) st.1) := by
        rw [hfst]; exact validBasis_insertVec hB v
      have hnot_in : ¬ InVecSpan (basisVecs st.1) v := fun hin => by
        have := (findPivot?_reduceVec_eq_none_iff_inVecSpan hB v).mpr hin
        rw [this] at hp; cases hp
      have hnot_mem_vecs : v ∉ st.2 := fun hmem => hnot_in ((hspan v).mpr (inVecSpan_mem hmem))
      have hpw' : (st.2 ++ [v]).Pairwise (· ≠ ·) := by
        rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun a ha _ hb => by
          rw [List.mem_singleton.mp hb]; exact fun heq => hnot_mem_vecs (heq ▸ ha)⟩
      have hspan' : ∀ u, InVecSpan (basisVecs (insertPivotRow
          (p, vecScale ((reduceVec st.1 v) p)⁻¹ (reduceVec st.1 v)) st.1)) u ↔
          InVecSpan (st.2 ++ [v]) u := fun u => by
        rw [hfst, inVecSpan_insertVec_iff hB]
        constructor
        · intro hu
          refine inVecSpan_of_all_inSpan (fun x hx => ?_) hu
          rcases List.mem_cons.mp hx with rfl | hxB
          · exact inVecSpan_mem (List.mem_append_right _ List.mem_cons_self)
          · exact inVecSpan_of_subset (fun y hy => List.mem_append_left _ hy)
              ((hspan x).mp (inVecSpan_mem hxB))
        · intro hu
          refine inVecSpan_of_all_inSpan (fun x hx => ?_) hu
          rcases List.mem_append.mp hx with hxS | hxV
          · exact inVecSpan_of_subset (fun y hy => List.mem_cons_of_mem _ hy)
              ((hspan x).mpr (inVecSpan_mem hxS))
          · rw [List.mem_singleton.mp hxV]; exact inVecSpan_mem List.mem_cons_self
      have hins_len : ∀ B : PivotBasis F C.size, ∀ row : PivotRow F C.size,
          (insertPivotRow row B).length = B.length + 1 := fun B row => by
        induction B with
        | nil => rfl
        | cons r bs ih => simp only [insertPivotRow]; split_ifs <;> simp [ih]
      have hlen' : (insertPivotRow (p, vecScale ((reduceVec st.1 v) p)⁻¹ (reduceVec st.1 v)) st.1).length =
          (st.2 ++ [v]).length := by
        rw [hins_len, List.length_append, List.length_singleton, hlen]
      have htpw' : (trees ++ [t]).Pairwise (fun a b => ¬ CommTreeRel a b) := by
        rw [List.pairwise_append]
        refine ⟨htpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        intro hrel
        apply hnot_mem_vecs
        have hveq : commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) a) = v := by
          dsimp only [v]; rw [Quotient.sound hrel]
        rw [← hveq, hmap]
        exact List.mem_map_of_mem ha
      refine ⟨hB', hlen', hspan', hpw', trees ++ [t], ?_, ?_, htpw', ?_⟩
      · simp [htlen]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact htdeg x hx
        · rw [List.mem_singleton.mp hx]; exact ht
      · simp [hmap, List.map_append]

private lemma foldl_insertBasisVec_accumOK {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (deg : Nat)
    (cands : List (LabelTree (Fin n) × (Fin C.size → F)))
    (hcands : ∀ p ∈ cands, p.1.deg = deg ∧
      p.2 = commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) p.1))
    (st₀ : LayerBasis F C.size) (hOK₀ : LayerAccumOK C deg st₀) :
    let res := cands.foldl (fun cur p => insertBasisVec cur p.2) st₀
    LayerAccumOK C deg res ∧
    (∀ u ∈ basisVecs st₀.1, InVecSpan (basisVecs res.1) u) ∧
    (∀ p ∈ cands, InVecSpan (basisVecs res.1) p.2) := by
  induction cands generalizing st₀ with
  | nil =>
      refine ⟨hOK₀, fun _ hu => inVecSpan_mem hu, fun _ hp => nomatch hp⟩
  | cons p ps ih =>
      have hp := hcands p List.mem_cons_self
      have hps : ∀ q ∈ ps, q.1.deg = deg ∧
          q.2 = commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) q.1) := fun q hq =>
        hcands q (List.mem_cons_of_mem _ hq)
      have h1 := insertBasisVec_accumOK C deg hOK₀ p.1 hp.1
      rw [← hp.2] at h1
      have hstep_old : ∀ u ∈ basisVecs st₀.1, InVecSpan (basisVecs (insertBasisVec st₀ p.2).1) u := by
        intro u hu
        rw [insertBasisVec_fst, inVecSpan_insertVec_iff hOK₀.1]
        exact inVecSpan_mem (List.mem_cons_of_mem _ hu)
      obtain ⟨hfin, hsub, hmem⟩ := ih hps (insertBasisVec st₀ p.2) h1.1
      refine ⟨hfin, fun u hu => ?_, fun q hq => ?_⟩
      · exact inVecSpan_of_all_inSpan (fun _ hy => hsub _ hy) (hstep_old u hu)
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact inVecSpan_of_all_inSpan (fun _ hy => hsub _ hy) h1.2
        · exact hmem q hq

private lemma layerAccumOK_empty {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (deg : Nat) :
    LayerAccumOK C deg (([], []) : LayerBasis F C.size) := by
  refine ⟨validBasis_nil, rfl, fun _ => Iff.rfl, List.Pairwise.nil, ⟨[], rfl, ?_, List.Pairwise.nil, rfl⟩⟩
  intro _ ht
  exact False.elim (List.not_mem_nil ht)

private lemma list_pairwise_getElem_ne {α : Type*} {l : List α} (hpw : l.Pairwise (· ≠ ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq ((List.pairwise_iff_getElem.mp hpw) i j hi hj hlt)
  · rfl
  · exact absurd heq.symm ((List.pairwise_iff_getElem.mp hpw) j i hj hi hgt)

private lemma span_mul_diag_alg {F : Type} [CommSemiring F] {k : Nat}
    (c_diag : Fin k → F) (c_off : Fin k → Fin k → F)
    (ea eb : Fin k → F) (e2a e2b : Fin k → Fin k → F) (ca1 cb1 : F) :
    (∑ i : Fin k, c_diag i * (ea i * eb i + e2a i i * cb1 + ca1 * e2b i i)) +
    (∑ i : Fin k, ∑ j : Fin k,
      c_off i j * ((if i.val < j.val then ea i * eb j + ea j * eb i else 0) +
        e2a i j * cb1 + ca1 * e2b i j)) =
    ((∑ i : Fin k, c_diag i * (ea i * eb i)) +
      ∑ i : Fin k, ∑ j : Fin k,
        if i.val < j.val then c_off i j * (ea i * eb j + ea j * eb i) else 0) +
    ((∑ i : Fin k, c_diag i * e2a i i + ∑ i : Fin k, ∑ j : Fin k, c_off i j * e2a i j) * cb1 +
      ca1 * (∑ i : Fin k, c_diag i * e2b i i + ∑ i : Fin k, ∑ j : Fin k, c_off i j * e2b i j)) := by
  have h1 : (∑ i : Fin k, c_diag i * (ea i * eb i + e2a i i * cb1 + ca1 * e2b i i)) =
      (∑ i : Fin k, c_diag i * (ea i * eb i)) + (∑ i : Fin k, c_diag i * e2a i i) * cb1 +
      ca1 * (∑ i : Fin k, c_diag i * e2b i i) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i : Fin k, ∑ j : Fin k,
      c_off i j * ((if i.val < j.val then ea i * eb j + ea j * eb i else 0) +
        e2a i j * cb1 + ca1 * e2b i j)) =
      (∑ i : Fin k, ∑ j : Fin k,
        if i.val < j.val then c_off i j * (ea i * eb j + ea j * eb i) else 0) +
      (∑ i : Fin k, ∑ j : Fin k, c_off i j * e2a i j) * cb1 +
      ca1 * (∑ i : Fin k, ∑ j : Fin k, c_off i j * e2b i j) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h1, h2, add_mul, mul_add]; ac_rfl

private lemma span_mul_commGateVec_mem_same {F : Type} [Field F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true)
    (L : CommTree (Fin n)) (M_L : List (CommTree (Fin n)))
    (hML_pw : M_L.Pairwise (· ≠ ·)) (α' : Fin M_L.length → F)
    (hL_sum : ∀ v : Fin C.size,
      commGateVec C L v = ∑ i : Fin M_L.length, α' i * commGateVec C M_L[i.val] v)
    (outList : List (Fin C.size → F))
    (hmem_out : ∀ i j : Fin M_L.length, commGateVec C (commTreeNode M_L[i.val] M_L[j.val]) ∈ outList) :
    InVecSpan outList (commGateVec C (commTreeNode L L)) := by
  let c_diag : Fin M_L.length → F := fun i => α' i * α' i
  let c_off : Fin M_L.length → Fin M_L.length → F := fun i j =>
    if i.val < j.val then α' i * α' j else 0
  let w : Fin C.size → F :=
    (∑ i : Fin M_L.length, c_diag i • commGateVec C (commTreeNode M_L[i.val] M_L[i.val])) +
    ∑ i : Fin M_L.length, ∑ j : Fin M_L.length,
      c_off i j • commGateVec C (commTreeNode M_L[i.val] M_L[j.val])
  have hw_span : w ∈ Submodule.span F {u : Fin C.size → F | u ∈ outList} := by
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact hmem_out i i
    · refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact hmem_out i j
  have hw_eq : w = commGateVec C (commTreeNode L L) := by
    ext ⟨v, hv⟩
    induction v using Nat.strongRecOn with
    | ind v ih =>
        have hgv := nonAssocGatesValid_at C.gates 0 v (Bool.and_eq_true _ _ |>.mp hwf).1 hv
        rw [Nat.zero_add] at hgv
        have hw_v : w ⟨v, hv⟩ =
            (∑ i : Fin M_L.length, c_diag i * (evalCommGate C v).2 (commTreeNode M_L[i.val] M_L[i.val])) +
            ∑ i : Fin M_L.length, ∑ j : Fin M_L.length,
              c_off i j * (evalCommGate C v).2 (commTreeNode M_L[i.val] M_L[j.val]) := by
          simp [w, Finset.sum_apply, commGateVec]
        rw [hw_v]; change _ = (evalCommGate C v).2 (commTreeNode L L)
        rw [evalCommGate_step C hwf ⟨v, hv⟩]
        cases hg : C.gates[v]'hv with
        | const c => simp [CommNonAssocPoly.const]
        | var j =>
            have hj : ∀ u₁ u₂ : CommTree (Fin n),
                (CommNonAssocPoly.var (F := F) j).2 (commTreeNode u₁ u₂) = 0 := fun u₁ u₂ => by
              simp only [CommNonAssocPoly.var, Finsupp.single_apply]
              simp [(commTreeNode_ne_leaf u₁ u₂ j).symm]
            simp only [hj, mul_zero, Finset.sum_const_zero, add_zero]
        | linComb c₁ a c₂ b =>
            rw [hg] at hgv
            simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
            have iha := ih a hgv.1 (lt_trans hgv.1 hv)
            have ihb := ih b hgv.2 (lt_trans hgv.2 hv)
            simp only [w, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              commGateVec] at iha ihb
            simp only [CommNonAssocPoly.add, CommNonAssocPoly.smul, Finsupp.coe_add,
              Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← iha, ← ihb]
            simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
            rw [add_add_add_comm]
            congr 1
            · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ => ?_
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun _ _ => by ring
            · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ => ?_
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun _ _ => by ring
        | mul a b =>
            rw [hg] at hgv
            simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
            have iha := ih a hgv.1 (lt_trans hgv.1 hv)
            have ihb := ih b hgv.2 (lt_trans hgv.2 hv)
            simp only [w, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              commGateVec] at iha ihb
            simp only [← commProductGateCoeff_eq_mul_coeff, commProductGateCoeff, ↓reduceIte]
            have ha_sum := hL_sum ⟨a, lt_trans hgv.1 hv⟩
            have hb_sum := hL_sum ⟨b, lt_trans hgv.2 hv⟩
            dsimp only [commGateVec] at ha_sum hb_sum
            have hprod_split :
                (evalCommGate C a).2 L * (evalCommGate C b).2 L =
                (∑ i : Fin M_L.length, c_diag i * ((evalCommGate C a).2 M_L[i.val] *
                  (evalCommGate C b).2 M_L[i.val])) +
                ∑ i : Fin M_L.length, ∑ j : Fin M_L.length,
                  if i.val < j.val then c_off i j * ((evalCommGate C a).2 M_L[i.val] *
                    (evalCommGate C b).2 M_L[j.val] +
                    (evalCommGate C a).2 M_L[j.val] * (evalCommGate C b).2 M_L[i.val]) else 0 := by
              rw [ha_sum, hb_sum, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              let f := fun i j : Fin M_L.length =>
                α' i * (evalCommGate C a).2 M_L[i.val] * (α' j * (evalCommGate C b).2 M_L[j.val])
              have hsplit_all : (∑ i : Fin M_L.length, ∑ j : Fin M_L.length, f i j) =
                  (∑ i : Fin M_L.length, f i i) +
                  (∑ i : Fin M_L.length, ∑ j : Fin M_L.length, if i.val < j.val then f i j else 0) +
                  (∑ i : Fin M_L.length, ∑ j : Fin M_L.length, if j.val < i.val then f i j else 0) := by
                have heach : ∀ i j : Fin M_L.length,
                    f i j = (if i = j then f i j else 0) +
                            (if i.val < j.val then f i j else 0) +
                            (if j.val < i.val then f i j else 0) := fun i j => by
                  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
                  · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
                    simp [hne, hlt, lt_asymm hlt]
                  · have hij : i = j := Fin.ext heq; simp [hij]
                  · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hgt
                    simp [hne, hgt, lt_asymm hgt]
                calc ∑ i : Fin M_L.length, ∑ j : Fin M_L.length, f i j
                    = ∑ i : Fin M_L.length, ∑ j : Fin M_L.length,
                        ((if i = j then f i j else 0) + (if i.val < j.val then f i j else 0) +
                         (if j.val < i.val then f i j else 0)) :=
                        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => heach i j
                  _ = _ := by
                        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              have hswap_sum :
                  (∑ i : Fin M_L.length, ∑ j : Fin M_L.length, if j.val < i.val then f i j else 0) =
                  ∑ i : Fin M_L.length, ∑ j : Fin M_L.length, if i.val < j.val then f j i else 0 :=
                Finset.sum_comm
              rw [hsplit_all, hswap_sum, add_assoc]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => by simp only [f, c_diag]; ring
              · rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => by
                    by_cases hlt : i.val < j.val
                    · simp only [hlt, ↓reduceIte, f, c_off]; ring
                    · simp only [hlt, ↓reduceIte, add_zero]
            rw [hprod_split, ← iha, ← ihb]
            have hL_o : ∀ i j : Fin M_L.length,
                c_off i j * ((if M_L[i.val] = M_L[j.val] then
                  (evalCommGate C a).2 M_L[i.val] * (evalCommGate C b).2 M_L[i.val]
                 else (evalCommGate C a).2 M_L[i.val] * (evalCommGate C b).2 M_L[j.val] +
                      (evalCommGate C a).2 M_L[j.val] * (evalCommGate C b).2 M_L[i.val]) +
                (evalCommGate C a).2 (commTreeNode M_L[i.val] M_L[j.val]) * (evalCommGate C b).1 +
                (evalCommGate C a).1 * (evalCommGate C b).2 (commTreeNode M_L[i.val] M_L[j.val])) =
                c_off i j * ((if i.val < j.val then
                  (evalCommGate C a).2 M_L[i.val] * (evalCommGate C b).2 M_L[j.val] +
                  (evalCommGate C a).2 M_L[j.val] * (evalCommGate C b).2 M_L[i.val] else 0) +
                (evalCommGate C a).2 (commTreeNode M_L[i.val] M_L[j.val]) * (evalCommGate C b).1 +
                (evalCommGate C a).1 * (evalCommGate C b).2 (commTreeNode M_L[i.val] M_L[j.val])) :=
              fun i j => by
                by_cases hlt : i.val < j.val
                · split_ifs with heq
                  · exact absurd (list_pairwise_getElem_ne hML_pw i.isLt j.isLt heq) (Nat.ne_of_lt hlt)
                  · rfl
                · dsimp only [c_off]; simp only [hlt, ↓reduceIte, zero_mul]
            rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hL_o i j]
            rw [span_mul_diag_alg c_diag c_off
              (fun i => (evalCommGate C a).2 M_L[i.val])
              (fun i => (evalCommGate C b).2 M_L[i.val])
              (fun i j => (evalCommGate C a).2 (commTreeNode M_L[i.val] M_L[j.val]))
              (fun i j => (evalCommGate C b).2 (commTreeNode M_L[i.val] M_L[j.val]))
              (evalCommGate C a).1 (evalCommGate C b).1, ← add_assoc]
  exact (inVecSpan_iff_mem_submodule_span outList _).mpr (hw_eq ▸ hw_span)

private lemma span_mul_commGateVec_mem_diff {F : Type} [Field F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true)
    (L R : CommTree (Fin n)) (hLR : L ≠ R) (M_L M_R : List (CommTree (Fin n)))
    (α' : Fin M_L.length → F) (β' : Fin M_R.length → F)
    (hL_sum : ∀ v : Fin C.size,
      commGateVec C L v = ∑ i : Fin M_L.length, α' i * commGateVec C M_L[i.val] v)
    (hR_sum : ∀ v : Fin C.size,
      commGateVec C R v = ∑ j : Fin M_R.length, β' j * commGateVec C M_R[j.val] v)
    (outList : List (Fin C.size → F))
    (hmem_out : ∀ i : Fin M_L.length, ∀ j : Fin M_R.length,
      commGateVec C (commTreeNode M_L[i.val] M_R[j.val]) ∈ outList) :
    InVecSpan outList (commGateVec C (commTreeNode L R)) := by
  classical
  let c_ef : Fin M_L.length → Fin M_R.length → F := fun i j =>
    α' i * β' j * (if M_L[i.val] = M_R[j.val] then 2 else 1)
  let w : Fin C.size → F := ∑ i : Fin M_L.length, ∑ j : Fin M_R.length,
    c_ef i j • commGateVec C (commTreeNode M_L[i.val] M_R[j.val])
  have hw_span : w ∈ Submodule.span F {u : Fin C.size → F | u ∈ outList} := by
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact hmem_out i j
  have hw_eq : w = commGateVec C (commTreeNode L R) := by
    ext ⟨v, hv⟩
    induction v using Nat.strongRecOn with
    | ind v ih =>
        have hgv := nonAssocGatesValid_at C.gates 0 v (Bool.and_eq_true _ _ |>.mp hwf).1 hv
        rw [Nat.zero_add] at hgv
        have hw_v : w ⟨v, hv⟩ = ∑ i : Fin M_L.length, ∑ j : Fin M_R.length,
            c_ef i j * (evalCommGate C v).2 (commTreeNode M_L[i.val] M_R[j.val]) := by
          simp [w, Finset.sum_apply, commGateVec]
        rw [hw_v]; change _ = (evalCommGate C v).2 (commTreeNode L R)
        rw [evalCommGate_step C hwf ⟨v, hv⟩]
        cases hg : C.gates[v]'hv with
        | const c => simp [CommNonAssocPoly.const]
        | var j =>
            have hj : ∀ u₁ u₂ : CommTree (Fin n),
                (CommNonAssocPoly.var (F := F) j).2 (commTreeNode u₁ u₂) = 0 := fun u₁ u₂ => by
              simp only [CommNonAssocPoly.var, Finsupp.single_apply]
              simp [(commTreeNode_ne_leaf u₁ u₂ j).symm]
            simp only [hj, mul_zero, Finset.sum_const_zero]
        | linComb c₁ a c₂ b =>
            rw [hg] at hgv
            simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
            have iha := ih a hgv.1 (lt_trans hgv.1 hv)
            have ihb := ih b hgv.2 (lt_trans hgv.2 hv)
            simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, commGateVec] at iha ihb
            simp only [CommNonAssocPoly.add, CommNonAssocPoly.smul, Finsupp.coe_add,
              Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← iha, ← ihb]
            simp_rw [Finset.mul_sum, mul_add]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        | mul a b =>
            rw [hg] at hgv
            simp only [NonAssocGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv
            have iha := ih a hgv.1 (lt_trans hgv.1 hv)
            have ihb := ih b hgv.2 (lt_trans hgv.2 hv)
            simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, commGateVec] at iha ihb
            simp only [← commProductGateCoeff_eq_mul_coeff, commProductGateCoeff, hLR, ↓reduceIte]
            have haL := hL_sum ⟨a, lt_trans hgv.1 hv⟩; have hbL := hL_sum ⟨b, lt_trans hgv.2 hv⟩
            have haR := hR_sum ⟨a, lt_trans hgv.1 hv⟩; have hbR := hR_sum ⟨b, lt_trans hgv.2 hv⟩
            dsimp only [commGateVec] at haL hbL haR hbR
            have hprod : (evalCommGate C a).2 L * (evalCommGate C b).2 R +
                (evalCommGate C a).2 R * (evalCommGate C b).2 L =
                ∑ i : Fin M_L.length, ∑ j : Fin M_R.length,
                  c_ef i j * (if M_L[i.val] = M_R[j.val] then
                    (evalCommGate C a).2 M_L[i.val] * (evalCommGate C b).2 M_L[i.val]
                  else (evalCommGate C a).2 M_L[i.val] * (evalCommGate C b).2 M_R[j.val] +
                       (evalCommGate C a).2 M_R[j.val] * (evalCommGate C b).2 M_L[i.val]) := by
              rw [haL, hbR, mul_comm ((evalCommGate C a).2 R), hbL, haR, Finset.sum_mul, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by
                  dsimp only [c_ef]
                  split_ifs with heq
                  · rw [heq]; ring
                  · ring
            rw [hprod, ← iha, ← ihb]
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_add]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
  exact (inVecSpan_iff_mem_submodule_span outList _).mpr (hw_eq ▸ hw_span)

private lemma span_mul_commGateVec_mem {F : Type} [Field F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true)
    (L R : CommTree (Fin n)) (M_L M_R : List (CommTree (Fin n)))
    (hML_pw : M_L.Pairwise (· ≠ ·))
    (hL_span : InVecSpan (M_L.map (commGateVec C)) (commGateVec C L))
    (hR_span : InVecSpan (M_R.map (commGateVec C)) (commGateVec C R))
    (hLR_eq : L = R → M_R = M_L) :
    InVecSpan ((M_L.flatMap fun e => M_R.map fun f => commGateVec C (commTreeNode e f)))
      (commGateVec C (commTreeNode L R)) := by
  classical
  let outList := M_L.flatMap fun e => M_R.map fun f => commGateVec C (commTreeNode e f)
  have hmem_out : ∀ (e f : CommTree (Fin n)), e ∈ M_L → f ∈ M_R →
      commGateVec C (commTreeNode e f) ∈ outList := fun e f he hf =>
    List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨f, hf, rfl⟩⟩
  rw [inVecSpan_iff_exists_fin_coeffs] at hL_span hR_span
  rcases hL_span with ⟨α, hα⟩
  rcases hR_span with ⟨β, hβ⟩
  have hlen_L : (M_L.map (commGateVec C)).length = M_L.length := List.length_map _
  have hlen_R : (M_R.map (commGateVec C)).length = M_R.length := List.length_map _
  let α' : Fin M_L.length → F := fun i => α (Fin.cast hlen_L.symm i)
  let β' : Fin M_R.length → F := fun j => β (Fin.cast hlen_R.symm j)
  have hL_sum : ∀ v : Fin C.size,
      commGateVec C L v = ∑ i : Fin M_L.length, α' i * commGateVec C M_L[i.val] v := fun v => by
    have h1 := congrFun hα v
    rw [h1]
    refine Finset.sum_bij (fun (k : Fin (M_L.map (commGateVec C)).length) _ => Fin.cast hlen_L k)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨Fin.cast hlen_L.symm i, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => ?_)
    dsimp only [α']
    have hcast : Fin.cast hlen_L.symm (Fin.cast hlen_L k) = k := Fin.ext rfl
    rw [hcast]
    congr 1
    exact congrFun (List.getElem_map (commGateVec C)) v
  have hR_sum : ∀ v : Fin C.size,
      commGateVec C R v = ∑ j : Fin M_R.length, β' j * commGateVec C M_R[j.val] v := fun v => by
    have h1 := congrFun hβ v
    rw [h1]
    refine Finset.sum_bij (fun (k : Fin (M_R.map (commGateVec C)).length) _ => Fin.cast hlen_R k)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨Fin.cast hlen_R.symm j, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => ?_)
    dsimp only [β']
    have hcast : Fin.cast hlen_R.symm (Fin.cast hlen_R k) = k := Fin.ext rfl
    rw [hcast]
    congr 1
    exact congrFun (List.getElem_map (commGateVec C)) v
  by_cases hLR : L = R
  · subst hLR
    have hMR_eq : M_R = M_L := hLR_eq rfl
    exact span_mul_commGateVec_mem_same C hwf L M_L hML_pw α' hL_sum outList fun i j =>
      hmem_out _ _ (List.getElem_mem i.isLt) (by rw [hMR_eq]; exact List.getElem_mem j.isLt)
  · exact span_mul_commGateVec_mem_diff C hwf L R hLR M_L M_R α' β' hL_sum hR_sum outList fun i j =>
      hmem_out _ _ (List.getElem_mem i.isLt) (List.getElem_mem j.isLt)

private lemma list_foldl_flatMap {α β γ : Type*} (f : α → γ → α) (g : β → List γ) :
    ∀ (xs : List β) (a : α), (xs.flatMap g).foldl f a = xs.foldl (fun acc x => (g x).foldl f acc) a
  | [], _ => rfl
  | x :: xs, a => by simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]; rw [list_foldl_flatMap]

/-- **`MRS25 Claim 14` (`claim14_whitebox_span_invariant`):**
For every well-formed `C : NonAssocArithCircuit F n` over any `[Field F] [DecidableEq F]` and
every degree `k` (`1 ≤ k ≤ d`), layer `k` of `whiteBoxLayersGo C consts (d + 1) []` forms a
valid pivot basis of length `≤ C.size` spanning all degree-`k` coefficient vectors
`commGateVec C u`. -/
theorem claim14_whitebox_span_invariant {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (d : Nat) :
    let consts := evalNonAssocConstPart [] C.gates
    let layers := whiteBoxLayersGo C consts (d + 1) []
    layers.length = d + 1 ∧
    ∀ k : Nat, 1 ≤ k → k ≤ d →
      let st := layers.getD k ([], [])
      ValidBasis st.1 ∧ st.1.length = st.2.length ∧ st.1.length ≤ C.size ∧
      (∀ v, InVecSpan (basisVecs st.1) v ↔ InVecSpan st.2 v) ∧
      (∀ v ∈ st.2, ∃ u : CommTree (Fin n), u.deg = k ∧ v = commGateVec C u) ∧
      (∀ u : CommTree (Fin n), u.deg = k → InVecSpan (basisVecs st.1) (commGateVec C u)) := by
  classical
  intro consts layers
  have hlen_full : layers.length = d + 1 := by
    dsimp only [layers]; rw [whiteBoxLayersGo_len, List.length_nil, Nat.zero_add]
  refine ⟨hlen_full, ?_⟩
  suffices hstrong : ∀ t ≤ d,
      (1 ≤ t →
        let st := layers.getD t ([], [])
        ValidBasis st.1 ∧ st.1.length = st.2.length ∧
        (∀ v, InVecSpan (basisVecs st.1) v ↔ InVecSpan st.2 v) ∧
        st.2.Pairwise (· ≠ ·) ∧
        (∃ trees : List (LabelTree (Fin n)), trees.length = st.2.length ∧
          (∀ tr ∈ trees, tr.deg = t) ∧ trees.Pairwise (fun a b => ¬ CommTreeRel a b) ∧
          st.2 = trees.map fun tr => commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) tr)) ∧
        (∀ u : CommTree (Fin n), u.deg = t → InVecSpan (basisVecs st.1) (commGateVec C u))) by
    intro k hk1 hkd
    have hk := hstrong k hkd hk1
    dsimp only at hk
    refine ⟨hk.1, hk.2.1, hk.1.length_le, hk.2.2.1, ?_, hk.2.2.2.2.2⟩
    intro v hv
    obtain ⟨trees, _, htdeg, _, hmap⟩ := hk.2.2.2.2.1
    rw [hmap] at hv
    rcases List.mem_map.mp hv with ⟨tr, htr, rfl⟩
    exact ⟨Quotient.mk (commTreeSetoid (Fin n)) tr, htdeg tr htr, rfl⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
      intro htd ht1
      have hex_acc : ∀ r ≤ d + 1,
          (whiteBoxLayersGo C consts (d + 1 - r) (whiteBoxLayersGo C consts r []) = layers) ∧
          (r < d + 1 →
            let acc := whiteBoxLayersGo C consts r []
            let st := match acc.length with
              | 0 => ([], [])
              | 1 => (List.finRange n).foldl
                  (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], [])
              | k + 2 => ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
                  let d₂ := acc.length - d₁
                  let vecs₁ := (acc.getD d₁ ([], [])).2
                  let vecs₂ := (acc.getD d₂ ([], [])).2
                  vecs₁.foldl (fun cur₁ vL =>
                    vecs₂.foldl (fun cur₂ vR =>
                      let isSame := decide (d₁ = d₂) && decide (vL = vR)
                      insertBasisVec cur₂ (evalProdGateVec C consts vL vR isSame))
                      cur₁)
                    cur)
                  ([], [])
            layers.getD r ([], []) = st) := fun r hr => by
        clear ih
        have hstep1 : ∀ a b, whiteBoxLayersGo C consts b (whiteBoxLayersGo C consts a []) =
            whiteBoxLayersGo C consts (a + b) [] := fun a b => by
          have hrw : ∀ x rem acc, whiteBoxLayersGo C consts rem (whiteBoxLayersGo C consts x acc) =
              whiteBoxLayersGo C consts (x + rem) acc := fun x rem acc => by
            induction x generalizing rem acc with
            | zero => simp [whiteBoxLayersGo]
            | succ x ihx =>
                simp only [whiteBoxLayersGo]
                rw [ihx, show x + 1 + rem = (x + rem) + 1 by omega]
                rfl
          exact hrw a b []
        refine ⟨by rw [hstep1, Nat.add_sub_cancel' hr], fun hrlt => ?_⟩
        obtain ⟨m, hm⟩ : ∃ m, d + 1 - r = m + 1 := ⟨d - r, by omega⟩
        have heq_main : layers = whiteBoxLayersGo C consts m
            (whiteBoxLayersGo C consts r [] ++
              [match (whiteBoxLayersGo C consts r []).length with
                | 0 => ([], [])
                | 1 => (List.finRange n).foldl
                    (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], [])
                | k + 2 => ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
                    let d₂ := (whiteBoxLayersGo C consts r []).length - d₁
                    let vecs₁ := ((whiteBoxLayersGo C consts r []).getD d₁ ([], [])).2
                    let vecs₂ := ((whiteBoxLayersGo C consts r []).getD d₂ ([], [])).2
                    vecs₁.foldl (fun cur₁ vL =>
                      vecs₂.foldl (fun cur₂ vR =>
                        let isSame := decide (d₁ = d₂) && decide (vL = vR)
                        insertBasisVec cur₂ (evalProdGateVec C consts vL vR isSame))
                        cur₁)
                      cur)
                    ([], [])]) := by
          have hs := hstep1 r (d + 1 - r)
          rw [Nat.add_sub_cancel' hr] at hs
          dsimp only [layers]
          rw [← hs, hm]
          rfl
        rw [heq_main, whiteBoxLayersGo_prefix_getD]
        · have hlen_r : (whiteBoxLayersGo C consts r []).length = r := by
            rw [whiteBoxLayersGo_len, List.length_nil, Nat.zero_add]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen_r),
            hlen_r, Nat.sub_self, List.getElem?_singleton]
          rfl
        · simp [whiteBoxLayersGo_len]
      have hex_t := (hex_acc t (Nat.le_succ_of_le htd)).2 (Nat.lt_succ_of_le htd)
      have hlen_t : (whiteBoxLayersGo C consts t []).length = t := by
        rw [whiteBoxLayersGo_len, List.length_nil, Nat.zero_add]
      dsimp only at hex_t
      rw [hlen_t] at hex_t
      cases t with
      | zero => omega
      | succ t' =>
          cases t' with
          | zero =>
              dsimp only at hex_t
              have hcands : ∀ p ∈ (List.finRange n).map (fun i =>
                  (LabelTree.leaf i, evalLeafGateVec C consts i)),
                  p.1.deg = 1 ∧
                  p.2 = commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) p.1) := by
                intro p hp
                rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
                exact ⟨rfl, evalLeafGateVec_eq C hwf i⟩
              have hfold := foldl_insertBasisVec_accumOK C 1 _ hcands ([], [])
                (layerAccumOK_empty C 1)
              have heq_fold : ((List.finRange n).map (fun i =>
                  (LabelTree.leaf i, evalLeafGateVec C consts i))).foldl
                    (fun cur p => insertBasisVec cur p.2) ([], []) =
                  (List.finRange n).foldl
                    (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], []) := by
                rw [List.foldl_map]
              rw [heq_fold, ← hex_t] at hfold
              obtain ⟨hOK, _, hcands_span⟩ := hfold
              refine ⟨hOK.1, hOK.2.1, hOK.2.2.1, hOK.2.2.2.1, hOK.2.2.2.2, fun u hu => ?_⟩
              have hleaf : ∃ i : Fin n, u = commTreeLeaf i := by
                refine Quotient.inductionOn u (fun tr htr => ?_) hu
                cases tr with
                | leaf i => exact ⟨i, rfl⟩
                | node l r =>
                    change l.deg + r.deg = 1 at htr
                    have := l.one_le_deg; have := r.one_le_deg; omega
              rcases hleaf with ⟨i, rfl⟩
              rw [← evalLeafGateVec_eq C hwf i]
              exact hcands_span (LabelTree.leaf i, evalLeafGateVec C consts i)
                (List.mem_map_of_mem (List.mem_finRange i))
          | succ k =>
              dsimp only at hex_t
              have hpre_acc : ∀ r < k + 2,
                  (whiteBoxLayersGo C consts (k + 2) []).getD r ([], []) =
                    layers.getD r ([], []) := fun r hr => by
                have hpre_len : r < (whiteBoxLayersGo C consts (k + 2) []).length := by
                  rw [whiteBoxLayersGo_len, List.length_nil, Nat.zero_add]; exact hr
                have h1 := whiteBoxLayersGo_prefix_getD C consts (d + 1 - (k + 2))
                  (whiteBoxLayersGo C consts (k + 2) []) hpre_len
                rw [(hex_acc (k + 2) (Nat.le_succ_of_le htd)).1] at h1
                exact h1.symm
              let ds : List Nat := (List.range (k + 1)).map (· + 1)
              have hds_step : ∀ d₁ ∈ ds, 1 ≤ d₁ ∧ d₁ < k + 2 ∧ 1 ≤ k + 2 - d₁ ∧ k + 2 - d₁ < k + 2 :=
                fun d₁ hd₁ => by
                  rcases List.mem_map.mp hd₁ with ⟨x, hx, rfl⟩
                  rw [List.mem_range] at hx; omega
              have hdeg_trees : ∀ d₁ (hd₁ : 1 ≤ d₁ ∧ d₁ < k + 2),
                  ∃ trees₁ : List (LabelTree (Fin n)),
                    trees₁.length = (layers.getD d₁ ([], [])).2.length ∧
                    (∀ tr ∈ trees₁, tr.deg = d₁) ∧
                    trees₁.Pairwise (fun a b => ¬ CommTreeRel a b) ∧
                    (layers.getD d₁ ([], [])).2 =
                      trees₁.map (fun tr => commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) tr)) :=
                fun d₁ hd₁ => (ih d₁ hd₁.2 (by omega) hd₁.1).2.2.2.2.1
              let treesAt : Nat → List (LabelTree (Fin n)) := fun d₁ =>
                if h : 1 ≤ d₁ ∧ d₁ < k + 2 then Classical.choose (hdeg_trees d₁ h) else []
              have htrees_spec : ∀ d₁ (hd₁ : 1 ≤ d₁ ∧ d₁ < k + 2),
                  (treesAt d₁).length = (layers.getD d₁ ([], [])).2.length ∧
                  (∀ tr ∈ treesAt d₁, tr.deg = d₁) ∧
                  (treesAt d₁).Pairwise (fun a b => ¬ CommTreeRel a b) ∧
                  (layers.getD d₁ ([], [])).2 =
                    (treesAt d₁).map (fun tr => commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) tr)) :=
                fun d₁ hd₁ => by
                  simp only [treesAt, hd₁]
                  exact Classical.choose_spec (hdeg_trees d₁ hd₁)
              let allCands : List (LabelTree (Fin n) × (Fin C.size → F)) :=
                ds.flatMap fun d₁ =>
                  let d₂ := k + 2 - d₁
                  (treesAt d₁).flatMap fun trL =>
                    (treesAt d₂).map fun trR =>
                      (LabelTree.node trL trR,
                        commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR)))
              have hcands_ok : ∀ p ∈ allCands, p.1.deg = k + 2 ∧
                  p.2 = commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) p.1) := by
                intro p hp
                rcases List.mem_flatMap.mp hp with ⟨d₁, hd₁, hp₁⟩
                have hbd := hds_step d₁ hd₁
                rcases List.mem_flatMap.mp hp₁ with ⟨trL, hL, hp₂⟩
                rcases List.mem_map.mp hp₂ with ⟨trR, hR, rfl⟩
                have hdegL := (htrees_spec d₁ ⟨hbd.1, hbd.2.1⟩).2.1 trL hL
                have hdegR := (htrees_spec (k + 2 - d₁) ⟨hbd.2.2.1, hbd.2.2.2⟩).2.1 trR hR
                exact ⟨by change trL.deg + trR.deg = k + 2; rw [hdegL, hdegR]; omega, rfl⟩
              have heq_fold_all :
                  allCands.foldl (fun cur p => insertBasisVec cur p.2) ([], []) =
                    layers.getD (k + 2) ([], []) := by
                rw [hex_t]
                dsimp only [allCands]
                rw [list_foldl_flatMap]
                have hstep : ∀ d₁ ∈ ds, ∀ cur : LayerBasis F C.size,
                    ((treesAt d₁).flatMap fun trL => (treesAt (k + 2 - d₁)).map fun trR =>
                      (LabelTree.node trL trR,
                        commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR)))).foldl
                      (fun cur p => insertBasisVec cur p.2) cur =
                    (((whiteBoxLayersGo C consts (k + 2) []).getD d₁ ([], [])).2).foldl
                      (fun cur₁ vL =>
                        (((whiteBoxLayersGo C consts (k + 2) []).getD (k + 2 - d₁) ([], [])).2).foldl
                          (fun cur₂ vR =>
                            insertBasisVec cur₂ (evalProdGateVec C consts vL vR
                              (decide (d₁ = k + 2 - d₁) && decide (vL = vR))))
                          cur₁)
                      cur := by
                  intro d₁ hd₁ cur
                  have hbd := hds_step d₁ hd₁
                  let d₂ := k + 2 - d₁
                  rw [hpre_acc d₁ hbd.2.1, hpre_acc d₂ hbd.2.2.2]
                  rw [(htrees_spec d₁ ⟨hbd.1, hbd.2.1⟩).2.2.2,
                    (htrees_spec d₂ ⟨hbd.2.2.1, hbd.2.2.2⟩).2.2.2]
                  rw [list_foldl_flatMap, List.foldl_map]
                  have hvecs_pw : (layers.getD d₁ ([], [])).2.Pairwise (· ≠ ·) :=
                    (ih d₁ hbd.2.1 (by omega) hbd.1).2.2.2.1
                  have htr_fold : ∀ trL ∈ treesAt d₁, ∀ cur₁ : LayerBasis F C.size,
                      ((treesAt d₂).map fun trR =>
                        (LabelTree.node trL trR,
                          commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR)))).foldl
                        (fun c p => insertBasisVec c p.2) cur₁ =
                      ((treesAt d₂).map fun tr =>
                          commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) tr)).foldl
                        (fun c vR => insertBasisVec c (evalProdGateVec C consts
                          (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trL)) vR
                          (decide (d₁ = d₂) &&
                            decide (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trL) = vR))))
                        cur₁ := by
                    intro trL htrL cur₁
                    rw [List.foldl_map, List.foldl_map]
                    suffices hcongr : ∀ ts : List (LabelTree (Fin n)), (∀ trR ∈ ts, trR ∈ treesAt d₂) →
                        ∀ c : LayerBasis F C.size,
                        ts.foldl (fun c trR => insertBasisVec c
                          (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR)))) c =
                        ts.foldl (fun c trR => insertBasisVec c
                          (evalProdGateVec C consts
                            (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trL))
                            (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trR))
                            (decide (d₁ = d₂) &&
                              decide (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trL) =
                                commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trR))))) c from
                      hcongr (treesAt d₂) (fun _ h => h) cur₁
                    intro ts hts c
                    induction ts generalizing c with
                    | nil => rfl
                    | cons trR rest ihr =>
                        have htrR := hts trR List.mem_cons_self
                        simp only [List.foldl_cons]
                        have his : (decide (d₁ = d₂) &&
                            decide (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trL) =
                              commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trR))) = true ↔
                            Quotient.mk (commTreeSetoid (Fin n)) trL =
                              Quotient.mk (commTreeSetoid (Fin n)) trR := by
                          simp only [Bool.and_eq_true, decide_eq_true_eq]
                          constructor
                          · rintro ⟨hd12, hveq⟩
                            have htrR' : trR ∈ treesAt d₁ := hd12 ▸ htrR
                            rw [(htrees_spec d₁ ⟨hbd.1, hbd.2.1⟩).2.2.2] at hvecs_pw
                            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htrL
                            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htrR'
                            have hij : i = j := list_pairwise_getElem_ne hvecs_pw
                              (by simpa using hi) (by simpa using hj) (by simpa using hveq)
                            subst hij; rfl
                          · intro hq
                            have hdeg_eq : CommTree.deg (Quotient.mk (commTreeSetoid (Fin n)) trL) =
                                CommTree.deg (Quotient.mk (commTreeSetoid (Fin n)) trR) :=
                              congrArg CommTree.deg hq
                            change trL.deg = trR.deg at hdeg_eq
                            have hL := (htrees_spec d₁ ⟨hbd.1, hbd.2.1⟩).2.1 trL htrL
                            have hR := (htrees_spec d₂ ⟨hbd.2.2.1, hbd.2.2.2⟩).2.1 trR htrR
                            exact ⟨by rw [← hL, ← hR, hdeg_eq], congrArg (commGateVec C) hq⟩
                        have hev_p := evalProdGateVec_eq C hwf
                          (Quotient.mk (commTreeSetoid (Fin n)) trL)
                          (Quotient.mk (commTreeSetoid (Fin n)) trR)
                          (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trL))
                          (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trR))
                          rfl rfl _ his
                        have hnode_mk :
                            commTreeNode (Quotient.mk (commTreeSetoid (Fin n)) trL)
                              (Quotient.mk (commTreeSetoid (Fin n)) trR) =
                              Quotient.mk (commTreeSetoid (Fin n)) (trL.node trR) := rfl
                        rw [← hnode_mk, hev_p]
                        exact ihr (fun x hx => hts x (List.mem_cons_of_mem _ hx)) _
                  suffices houter : ∀ ts : List (LabelTree (Fin n)), (∀ trL ∈ ts, trL ∈ treesAt d₁) →
                      ∀ c : LayerBasis F C.size,
                      ts.foldl (fun acc trL => ((treesAt d₂).flatMap fun trR =>
                        [(LabelTree.node trL trR,
                          commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR)))]).foldl
                        (fun c p => insertBasisVec c p.2) acc) c =
                      ts.foldl (fun cur₁ trL =>
                        ((treesAt d₂).map fun tr =>
                          commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) tr)).foldl
                          (fun cur₂ vR => insertBasisVec cur₂ (evalProdGateVec C consts
                            (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trL)) vR
                            (decide (d₁ = d₂) &&
                              decide (commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) trL) = vR))))
                          cur₁) c by
                    have hfm_eq : ∀ trL : LabelTree (Fin n),
                        ((treesAt d₂).flatMap fun trR =>
                          [(LabelTree.node trL trR,
                            commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR)))]) =
                        (treesAt d₂).map fun trR =>
                          (LabelTree.node trL trR,
                            commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR))) :=
                      fun trL => by induction treesAt d₂ with | nil => rfl | cons _ _ ih => simp [ih]
                    simpa only [hfm_eq] using houter (treesAt d₁) (fun _ h => h) cur
                  intro ts hts c
                  induction ts generalizing c with
                  | nil => rfl
                  | cons trL rest ihL =>
                      simp only [List.foldl_cons]
                      have hinner := htr_fold trL (hts trL List.mem_cons_self) c
                      have hfm : ((treesAt d₂).flatMap fun trR =>
                          [(LabelTree.node trL trR,
                            commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR)))]) =
                          (treesAt d₂).map fun trR =>
                            (LabelTree.node trL trR,
                              commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR))) := by
                        induction treesAt d₂ with | nil => rfl | cons _ _ ih => simp [ih]
                      rw [hfm, hinner]
                      exact ihL (fun x hx => hts x (List.mem_cons_of_mem _ hx)) _
                have hfold_ds : ∀ l : List Nat, (∀ d₁ ∈ l, d₁ ∈ ds) → ∀ acc0 : LayerBasis F C.size,
                    l.foldl (fun cur d₁ =>
                      ((treesAt d₁).flatMap fun trL => (treesAt (k + 2 - d₁)).map fun trR =>
                        (LabelTree.node trL trR,
                          commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR)))).foldl
                        (fun cur p => insertBasisVec cur p.2) cur) acc0 =
                    l.foldl (fun cur d₁ =>
                      (((whiteBoxLayersGo C consts (k + 2) []).getD d₁ ([], [])).2).foldl
                        (fun cur₁ vL =>
                          (((whiteBoxLayersGo C consts (k + 2) []).getD (k + 2 - d₁) ([], [])).2).foldl
                            (fun cur₂ vR =>
                              insertBasisVec cur₂ (evalProdGateVec C consts vL vR
                                (decide (d₁ = k + 2 - d₁) && decide (vL = vR))))
                            cur₁)
                        cur) acc0 := by
                  intro l hl acc0
                  induction l generalizing acc0 with
                  | nil => rfl
                  | cons d₁ ls ihls =>
                      simp only [List.foldl_cons]
                      rw [hstep d₁ (hl d₁ List.mem_cons_self) acc0]
                      exact ihls (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')) _
                exact hfold_ds ds (fun _ h => h) ([], [])
              have hfold := foldl_insertBasisVec_accumOK C (k + 2) allCands hcands_ok ([], [])
                (layerAccumOK_empty C (k + 2))
              rw [heq_fold_all] at hfold
              obtain ⟨hOK, _, hcands_span⟩ := hfold
              refine ⟨hOK.1, hOK.2.1, hOK.2.2.1, hOK.2.2.2.1, hOK.2.2.2.2, fun u hu => ?_⟩
              have hnode : ∃ L R : CommTree (Fin n),
                  u = commTreeNode L R ∧ 1 ≤ L.deg ∧ L.deg < k + 2 ∧ 1 ≤ R.deg ∧ L.deg + R.deg = k + 2 := by
                refine Quotient.inductionOn u (fun tr htr => ?_) hu
                cases tr with
                | leaf _ => change (1 : Nat) = k + 2 at htr; omega
                | node l r =>
                    change l.deg + r.deg = k + 2 at htr
                    have hl1 := l.one_le_deg; have hr1 := r.one_le_deg
                    exact ⟨Quotient.mk _ l, Quotient.mk _ r, rfl, hl1,
                      by change l.deg < k + 2; omega, hr1, htr⟩
              rcases hnode with ⟨L, R, rfl, hL1, hLlt, hR1, hsum⟩
              let d₁ := L.deg
              let d₂ := k + 2 - d₁
              have hd₂ : d₂ = R.deg := by dsimp only [d₁, d₂]; omega
              have hbd1 : d₁ ∈ ds := List.mem_map.mpr ⟨d₁ - 1, List.mem_range.mpr (by dsimp only [d₁]; omega), by
                dsimp only [d₁]; omega⟩
              have hbd := hds_step d₁ hbd1
              let M_L : List (CommTree (Fin n)) := (treesAt d₁).map (Quotient.mk (commTreeSetoid (Fin n)))
              let M_R : List (CommTree (Fin n)) := (treesAt d₂).map (Quotient.mk (commTreeSetoid (Fin n)))
              have hL_in : InVecSpan (M_L.map (commGateVec C)) (commGateVec C L) := by
                have hihL := ih d₁ hbd.2.1 (by omega) hbd.1
                dsimp only at hihL
                have hspL := hihL.2.2.2.2.2 L rfl
                rw [hihL.2.2.1, (htrees_spec d₁ ⟨hbd.1, hbd.2.1⟩).2.2.2] at hspL
                simpa [M_L, List.map_map, Function.comp_def] using hspL
              have hR_in : InVecSpan (M_R.map (commGateVec C)) (commGateVec C R) := by
                have hihR := ih d₂ hbd.2.2.2 (by omega) hbd.2.2.1
                dsimp only at hihR
                have hspR := hihR.2.2.2.2.2 R hd₂.symm
                rw [hihR.2.2.1, (htrees_spec d₂ ⟨hbd.2.2.1, hbd.2.2.2⟩).2.2.2] at hspR
                simpa [M_R, List.map_map, Function.comp_def] using hspR
              have hLR_eq : L = R → M_R = M_L := fun hLR => by
                have hd12 : d₂ = d₁ := by
                  dsimp only [d₂, d₁]
                  have : L.deg = R.deg := congrArg CommTree.deg hLR
                  omega
                simp [M_L, M_R, hd12]
              have hML_pw : M_L.Pairwise (· ≠ ·) := by
                dsimp only [M_L]
                rw [List.pairwise_map]
                exact (htrees_spec d₁ ⟨hbd.1, hbd.2.1⟩).2.2.1.imp fun hne heq => hne (Quotient.exact heq)
              have hmul := span_mul_commGateVec_mem C hwf L R M_L M_R hML_pw hL_in hR_in hLR_eq
              refine inVecSpan_of_all_inSpan (fun x hx => ?_) hmul
              rcases List.mem_flatMap.mp hx with ⟨e, he, hfx⟩
              rcases List.mem_map.mp hfx with ⟨f, hf, rfl⟩
              rcases List.mem_map.mp he with ⟨trL, htrL, rfl⟩
              rcases List.mem_map.mp hf with ⟨trR, htrR, rfl⟩
              have hmem_c : (LabelTree.node trL trR,
                  commGateVec C (Quotient.mk (commTreeSetoid (Fin n)) (LabelTree.node trL trR))) ∈
                  allCands := List.mem_flatMap.mpr ⟨d₁, hbd1,
                List.mem_flatMap.mpr ⟨trL, htrL, List.mem_map.mpr ⟨trR, htrR, rfl⟩⟩⟩
              exact hcands_span _ hmem_c

/-- **`MRS25 Theorem 3` (`theorem3_whitebox_nonassoc_pit`):**
Over **every** field `[Field F]` (`[DecidableEq F]`, including `ZMod 2`), for any well-formed
commutative nonassociative DAG circuit `C : NonAssocArithCircuit F n` with `C.evalComm.HasDegreeLe d`,
`nonAssocWhiteBoxPIT C d = true ↔ C.evalComm = (0, 0)`. -/
theorem theorem3_whitebox_nonassoc_pit {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (hwf : C.WellFormed = true) (d : Nat)
    (hdeg : C.evalComm.HasDegreeLe d) :
    nonAssocWhiteBoxPIT C d = true ↔ C.evalComm = (0, 0) := by
  have hout : C.out < C.size := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hwf).2
  have hcl := claim14_whitebox_span_invariant C hwf d
  let consts := evalNonAssocConstPart [] C.gates
  let layers := whiteBoxLayersGo C consts (d + 1) []
  have hev_out : C.evalComm = evalCommGate C C.out := rfl
  have hfst_out : C.evalComm.1 = consts.getD C.out 0 := by
    rw [hev_out, evalCommGate_fst_eq_constPart]
  have hdeg0_empty : layers.getD 0 ([], []) = ([], []) := by
    have hstep1 : layers = whiteBoxLayersGo C consts d [([], [])] := rfl
    change (whiteBoxLayersGo C consts d [([], [])]).getD 0 ([], []) = ([], [])
    rw [whiteBoxLayersGo_prefix_getD C consts d [([], [])] (by simp)]
    rfl
  have hall_layers_iff : (layers.all fun st => st.1.all fun row => decide (row.2 ⟨C.out, hout⟩ = 0)) = true ↔
      ∀ k, 1 ≤ k → k ≤ d → ∀ b ∈ basisVecs (layers.getD k ([], [])).1, b ⟨C.out, hout⟩ = 0 := by
    rw [List.all_eq_true]
    constructor
    · intro h k hk1 hkd b hb
      rcases List.mem_map.mp hb with ⟨row, hrow, rfl⟩
      have hmem : layers.getD k ([], []) ∈ layers := by
        have hklt : k < layers.length := by dsimp only [layers]; rw [hcl.1]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
        exact List.getElem_mem hklt
      have hrow_ok := (List.all_eq_true.mp (h _ hmem)) row hrow
      exact decide_eq_true_eq.mp hrow_ok
    · intro h st hst
      rw [List.all_eq_true]
      intro row hrow
      rw [List.mem_iff_getElem] at hst
      rcases hst with ⟨k, hklt, rfl⟩
      have hk_le : k ≤ d := by dsimp only [layers] at hklt; rw [hcl.1] at hklt; omega
      have hget : layers[k]'hklt = layers.getD k ([], []) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]; rfl
      cases k with
      | zero =>
          rw [hget, hdeg0_empty] at hrow; cases hrow
      | succ k' =>
          rw [hget] at hrow
          exact decide_eq_true_eq.mpr (h (k' + 1) (Nat.succ_pos _) hk_le row.2
            (List.mem_map_of_mem hrow))
  have hpit_iff : nonAssocWhiteBoxPIT C d = true ↔
      C.evalComm.1 = 0 ∧
      ∀ k, 1 ≤ k → k ≤ d → ∀ b ∈ basisVecs (layers.getD k ([], [])).1, b ⟨C.out, hout⟩ = 0 := by
    simp only [nonAssocWhiteBoxPIT, hout, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    rw [← hfst_out, hall_layers_iff]
  rw [hpit_iff]
  constructor
  · rintro ⟨hc0, hbasis0⟩
    ext1
    · exact hc0
    · ext u
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hu : u.deg ≤ d
      · have hu1 := commTree_one_le_deg u
        have hinv := hcl.2 u.deg hu1 hu
        dsimp only at hinv
        have hsp := hinv.2.2.2.2.2 u rfl
        rcases hsp with ⟨terms, hmem, heq⟩
        have hcoord : (vecLinComb terms) ⟨C.out, hout⟩ = 0 := by
          clear heq hinv hcl
          induction terms with
          | nil => rfl
          | cons p rest ih =>
              simp only [vecLinComb_cons, vecAdd_apply, vecScale_apply]
              have hp0 : p.2 ⟨C.out, hout⟩ = 0 := hbasis0 u.deg hu1 hu p.2 (hmem p List.mem_cons_self)
              have hr0 : vecLinComb rest ⟨C.out, hout⟩ = 0 := ih fun q hq => hmem q (List.mem_cons_of_mem _ hq)
              rw [hp0, hr0, mul_zero, zero_add]
        have hval := congrFun heq ⟨C.out, hout⟩
        rw [hcoord] at hval
        exact hval.symm
      · by_contra hnz
        exact hu (hdeg u (Finsupp.mem_support_iff.mpr hnz))
  · intro hC0
    have hc1 : C.evalComm.1 = 0 := congrArg Prod.fst hC0
    have hc2 : ∀ u : CommTree (Fin n), commGateVec C u ⟨C.out, hout⟩ = 0 := fun u => by
      change (evalCommGate C C.out).2 u = 0
      rw [← hev_out, hC0]; rfl
    refine ⟨hc1, fun k hk1 hkd b hb => ?_⟩
    have hinv := hcl.2 k hk1 hkd
    dsimp only at hinv
    have hsp : InVecSpan (layers.getD k ([], [])).2 b := (hinv.2.2.2.1 b).mp (inVecSpan_mem hb)
    clear hb
    rcases hsp with ⟨terms, hmem, rfl⟩
    induction terms with
    | nil => rfl
    | cons p rest ih =>
        simp only [vecLinComb_cons, vecAdd_apply, vecScale_apply]
        obtain ⟨u, _, hu⟩ := hinv.2.2.2.2.1 p.2 (hmem p List.mem_cons_self)
        have hp0 : p.2 ⟨C.out, hout⟩ = 0 := by rw [hu, hc2 u]
        have hr0 : vecLinComb rest ⟨C.out, hout⟩ = 0 := ih fun q hq => hmem q (List.mem_cons_of_mem _ hq)
        rw [hp0, hr0, mul_zero, zero_add]

private lemma foldlInsertBasisCounted_ops_and_ok {F : Type} [Field F] [DecidableEq F] {α : Type} {W : Nat}
    (genOps : Nat) (f : α → Fin W → F) (xs : List α) (st : LayerBasis F W)
    (hB : ValidBasis st.1) (hlen : st.1.length = st.2.length) :
    let res := foldlInsertBasisCounted genOps f xs st
    ValidBasis res.val.1 ∧ res.val.1.length = res.val.2.length ∧
    res.ops ≤ xs.length * (genOps + (2 * W * W + W + 1)) := by
  dsimp only [foldlInsertBasisCounted]
  suffices h : ∀ (acc : OpCounted (LayerBasis F W)),
      ValidBasis acc.val.1 → acc.val.1.length = acc.val.2.length →
      let res := xs.foldl (fun a x =>
        let ins := insertBasisVecCounted a.val (f x)
        ⟨ins.val, a.ops + genOps + ins.ops⟩) acc
      ValidBasis res.val.1 ∧ res.val.1.length = res.val.2.length ∧
      res.ops ≤ acc.ops + xs.length * (genOps + (2 * W * W + W + 1)) by
    simpa using h ⟨st, 0⟩ hB hlen
  induction xs with
  | nil => intro acc hB' hlen'; simp [hB', hlen']
  | cons x xs ih =>
      intro acc hB' hlen'
      simp only [List.foldl_cons, List.length_cons]
      have hB1 : ValidBasis (insertBasisVec acc.val (f x)).1 := by
        rw [insertBasisVec_fst]; exact validBasis_insertVec hB' (f x)
      have hlen1 : (insertBasisVec acc.val (f x)).1.length = (insertBasisVec acc.val (f x)).2.length := by
        dsimp only [insertBasisVec]
        cases hp : findPivot? (reduceVec acc.val.1 (f x)) with
        | none => exact hlen'
        | some p =>
            have hins : ∀ B : PivotBasis F W, ∀ row : PivotRow F W,
                (insertPivotRow row B).length = B.length + 1 := fun B row => by
              induction B with
              | nil => rfl
              | cons r bs ihb => simp only [insertPivotRow]; split_ifs <;> simp [ihb]
            simp [hins, hlen']
      have hcost : insertVecOpCost acc.val.1 (f x) ≤ 2 * W * W + W + 1 :=
        insertVecOpCost_le hB'.length_le (f x)
      let acc1 : OpCounted (LayerBasis F W) :=
        ⟨(insertBasisVecCounted acc.val (f x)).val,
          acc.ops + genOps + (insertBasisVecCounted acc.val (f x)).ops⟩
      have hrec := ih acc1 hB1 hlen1
      dsimp only at hrec
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      have hcost' : (insertBasisVecCounted acc.val (f x)).ops ≤ 2 * W * W + W + 1 := hcost
      have hmul : (xs.length + 1) * (genOps + (2 * W * W + W + 1)) =
          (genOps + (2 * W * W + W + 1)) + xs.length * (genOps + (2 * W * W + W + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hle : acc1.ops + xs.length * (genOps + (2 * W * W + W + 1)) ≤
          acc.ops + (xs.length + 1) * (genOps + (2 * W * W + W + 1)) := by
        dsimp only [acc1]; omega
      exact le_trans hrec.2.2 hle

/-- Exact agreement and polynomial field-operation bound `O(n * s^2 + d^2 * s^4)` for
`nonAssocWhiteBoxPITCounted`. -/
theorem nonAssocWhiteBoxPITCounted_spec {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : NonAssocArithCircuit F n) (d : Nat) :
    (nonAssocWhiteBoxPITCounted C d).val = nonAssocWhiteBoxPIT C d ∧
    (nonAssocWhiteBoxPITCounted C d).ops ≤
      3 * C.size + n * (2 * C.size ^ 2 + 5 * C.size + 1) +
        d * d * C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1) := by
  let consts := evalNonAssocConstPart [] C.gates
  let AccInv : List (LayerBasis F C.size) → Prop := fun acc =>
    ∀ st ∈ acc, ValidBasis st.1 ∧ st.1.length = st.2.length
  have hgo : ∀ (rem : Nat) (acc : List (LayerBasis F C.size)),
      AccInv acc → acc.length + rem = d + 1 →
      (whiteBoxLayersGoCounted C consts rem acc).val = whiteBoxLayersGo C consts rem acc ∧
      (whiteBoxLayersGoCounted C consts rem acc).ops ≤
        (if acc.length ≤ 1 ∧ 1 < acc.length + rem then n * (2 * C.size ^ 2 + 5 * C.size + 1) else 0) +
        (if 2 ≤ acc.length then rem else rem - (2 - acc.length)) *
          (d * C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := by
    intro rem
    induction rem with
    | zero =>
        intro acc _ _
        simp [whiteBoxLayersGoCounted, whiteBoxLayersGo]
    | succ rem ih =>
        intro acc hacc hsum
        dsimp only [whiteBoxLayersGoCounted, whiteBoxLayersGo]
        have hstep_ok : ∀ (stepRes : OpCounted (LayerBasis F C.size)),
            stepRes = (match acc.length with
              | 0 => (⟨([], []), 0⟩ : OpCounted (LayerBasis F C.size))
              | 1 => foldlInsertBasisCounted (4 * C.size) (evalLeafGateVec C consts) (List.finRange n) ([], [])
              | k + 2 =>
                  ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
                    let d₂ := acc.length - d₁
                    let vecs₁ := (acc.getD d₁ ([], [])).2
                    let vecs₂ := (acc.getD d₂ ([], [])).2
                    vecs₁.foldl (fun cur₁ vL =>
                      let inner := foldlInsertBasisCounted (6 * C.size)
                        (fun vR =>
                          let isSame := decide (d₁ = d₂) && decide (vL = vR)
                          evalProdGateVec C consts vL vR isSame)
                        vecs₂ cur₁.val
                      ⟨inner.val, cur₁.ops + inner.ops⟩)
                      cur)
                    (⟨([], []), 0⟩ : OpCounted (LayerBasis F C.size))) →
            ValidBasis stepRes.val.1 ∧ stepRes.val.1.length = stepRes.val.2.length ∧
            stepRes.val = (match acc.length with
              | 0 => ([], [])
              | 1 => (List.finRange n).foldl
                  (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], [])
              | k + 2 => ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
                  let d₂ := acc.length - d₁
                  let vecs₁ := (acc.getD d₁ ([], [])).2
                  let vecs₂ := (acc.getD d₂ ([], [])).2
                  vecs₁.foldl (fun cur₁ vL =>
                    vecs₂.foldl (fun cur₂ vR =>
                      let isSame := decide (d₁ = d₂) && decide (vL = vR)
                      insertBasisVec cur₂ (evalProdGateVec C consts vL vR isSame))
                      cur₁)
                    cur)
                  ([], [])) ∧
            stepRes.ops ≤ (match acc.length with
              | 0 => 0
              | 1 => n * (2 * C.size ^ 2 + 5 * C.size + 1)
              | _ + 2 => d * C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := by
          intro stepRes hsr; subst hsr
          cases hlen : acc.length with
          | zero => exact ⟨validBasis_nil, rfl, rfl, Nat.zero_le _⟩
          | succ n' =>
              cases n' with
              | zero =>
                  have hfc := foldlInsertBasisCounted_ops_and_ok (4 * C.size)
                    (evalLeafGateVec C consts) (List.finRange n) ([], []) validBasis_nil rfl
                  dsimp only at hfc
                  refine ⟨hfc.1, hfc.2.1, ?_, ?_⟩
                  · rw [foldlInsertBasisCounted_val]
                  · rw [List.length_finRange] at hfc
                    calc (foldlInsertBasisCounted _ _ _ _).ops
                        ≤ n * (4 * C.size + (2 * C.size * C.size + C.size + 1)) := hfc.2.2
                      _ = n * (2 * C.size ^ 2 + 5 * C.size + 1) := by ring
              | succ k =>
                  have hkd : k + 1 ≤ d := by omega
                  let ds := (List.range (k + 1)).map (· + 1)
                  have hvec_le : ∀ r, (acc.getD r ([], [])).2.length ≤ C.size := fun r => by
                    rw [List.getD_eq_getElem?_getD]
                    cases hg : acc[r]? with
                    | none => simp
                    | some st =>
                        dsimp only [Option.getD]
                        have hst := hacc st (List.mem_of_getElem? hg)
                        rw [← hst.2]; exact hst.1.length_le
                  have hstep_fold : ∀ (ds' : List Nat) (cur₀ : OpCounted (LayerBasis F C.size)),
                      ValidBasis cur₀.val.1 → cur₀.val.1.length = cur₀.val.2.length →
                      let res := ds'.foldl (fun cur d₁ =>
                        let d₂ := acc.length - d₁
                        let vecs₁ := (acc.getD d₁ ([], [])).2
                        let vecs₂ := (acc.getD d₂ ([], [])).2
                        vecs₁.foldl (fun cur₁ vL =>
                          let inner := foldlInsertBasisCounted (6 * C.size)
                            (fun vR =>
                              let isSame := decide (d₁ = d₂) && decide (vL = vR)
                              evalProdGateVec C consts vL vR isSame)
                            vecs₂ cur₁.val
                          ⟨inner.val, cur₁.ops + inner.ops⟩)
                          cur) cur₀
                      ValidBasis res.val.1 ∧ res.val.1.length = res.val.2.length ∧
                      res.val = ds'.foldl (fun cur d₁ =>
                        let d₂ := acc.length - d₁
                        let vecs₁ := (acc.getD d₁ ([], [])).2
                        let vecs₂ := (acc.getD d₂ ([], [])).2
                        vecs₁.foldl (fun cur₁ vL =>
                          vecs₂.foldl (fun cur₂ vR =>
                            let isSame := decide (d₁ = d₂) && decide (vL = vR)
                            insertBasisVec cur₂ (evalProdGateVec C consts vL vR isSame))
                            cur₁)
                          cur) cur₀.val ∧
                      res.ops ≤ cur₀.ops +
                        ds'.length * (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := by
                    intro ds'
                    induction ds' with
                    | nil => intro cur₀ hB0 hl0; simp [hB0, hl0]
                    | cons d₁ ds'' ihds =>
                        intro cur₀ hB0 hl0
                        simp only [List.foldl_cons, List.length_cons]
                        let d₂ := acc.length - d₁
                        let vecs₁ := (acc.getD d₁ ([], [])).2
                        let vecs₂ := (acc.getD d₂ ([], [])).2
                        have hinner_loop : ∀ (vs : List (Fin C.size → F)) (c₀ : OpCounted (LayerBasis F C.size)),
                            ValidBasis c₀.val.1 → c₀.val.1.length = c₀.val.2.length →
                            let r1 := vs.foldl (fun cur₁ vL =>
                              let inner := foldlInsertBasisCounted (6 * C.size)
                                (fun vR =>
                                  let isSame := decide (d₁ = d₂) && decide (vL = vR)
                                  evalProdGateVec C consts vL vR isSame)
                                vecs₂ cur₁.val
                              ⟨inner.val, cur₁.ops + inner.ops⟩) c₀
                            ValidBasis r1.val.1 ∧ r1.val.1.length = r1.val.2.length ∧
                            r1.val = vs.foldl (fun cur₁ vL =>
                              vecs₂.foldl (fun cur₂ vR =>
                                let isSame := decide (d₁ = d₂) && decide (vL = vR)
                                insertBasisVec cur₂ (evalProdGateVec C consts vL vR isSame))
                                cur₁) c₀.val ∧
                            r1.ops ≤ c₀.ops +
                              vs.length * (C.size * (2 * C.size ^ 2 + 7 * C.size + 1)) := by
                          intro vs
                          induction vs with
                          | nil => intro c₀ hBc hlc; simp [hBc, hlc]
                          | cons vL vs' ihvs =>
                              intro c₀ hBc hlc
                              simp only [List.foldl_cons, List.length_cons]
                              have hfc := foldlInsertBasisCounted_ops_and_ok (6 * C.size)
                                (fun vR => evalProdGateVec C consts vL vR
                                  (decide (d₁ = d₂) && decide (vL = vR)))
                                vecs₂ c₀.val hBc hlc
                              dsimp only at hfc
                              let nextC := OpCounted.mk
                                (foldlInsertBasisCounted (6 * C.size)
                                  (fun vR => evalProdGateVec C consts vL vR
                                    (decide (d₁ = d₂) && decide (vL = vR)))
                                  vecs₂ c₀.val).val
                                (c₀.ops + (foldlInsertBasisCounted (6 * C.size)
                                  (fun vR => evalProdGateVec C consts vL vR
                                    (decide (d₁ = d₂) && decide (vL = vR)))
                                  vecs₂ c₀.val).ops)
                              have hrec := ihvs nextC hfc.1 hfc.2.1
                              dsimp only at hrec
                              refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
                              · rw [hrec.2.2.1]
                                dsimp only [nextC]
                                rw [foldlInsertBasisCounted_val]
                              · have hv2 : vecs₂.length ≤ C.size := hvec_le d₂
                                have h1 : vecs₂.length * (6 * C.size + (2 * C.size * C.size + C.size + 1)) ≤
                                    C.size * (2 * C.size ^ 2 + 7 * C.size + 1) := by
                                  have heq : 6 * C.size + (2 * C.size * C.size + C.size + 1) =
                                      2 * C.size ^ 2 + 7 * C.size + 1 := by ring
                                  rw [heq]; exact Nat.mul_le_mul_right _ hv2
                                have h2 : (vs'.length + 1) * (C.size * (2 * C.size ^ 2 + 7 * C.size + 1)) =
                                    C.size * (2 * C.size ^ 2 + 7 * C.size + 1) +
                                      vs'.length * (C.size * (2 * C.size ^ 2 + 7 * C.size + 1)) := by
                                  rw [Nat.add_mul, Nat.one_mul]; omega
                                exact le_trans hrec.2.2.2 (by dsimp only [nextC]; omega)
                        have hr1 := hinner_loop vecs₁ cur₀ hB0 hl0
                        dsimp only [d₂, vecs₁, vecs₂] at hr1
                        have hrec := ihds _ hr1.1 hr1.2.1
                        dsimp only at hrec
                        refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
                        · rw [hrec.2.2.1, hr1.2.2.1]
                        · have hv1 : (acc.getD d₁ ([], [])).2.length ≤ C.size := hvec_le d₁
                          have h1 : (acc.getD d₁ ([], [])).2.length * (C.size * (2 * C.size ^ 2 + 7 * C.size + 1)) ≤
                              C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1) := by
                            calc (acc.getD d₁ ([], [])).2.length * (C.size * (2 * C.size ^ 2 + 7 * C.size + 1))
                                ≤ C.size * (C.size * (2 * C.size ^ 2 + 7 * C.size + 1)) :=
                                  Nat.mul_le_mul_right _ hv1
                              _ = C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1) := by ring
                          have h2 : (ds''.length + 1) * (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) =
                              C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1) +
                                ds''.length * (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := by
                            rw [Nat.add_mul, Nat.one_mul]; omega
                          calc _ ≤ _ + ds''.length * (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := hrec.2.2.2
                            _ ≤ (cur₀.ops + (acc.getD d₁ ([], [])).2.length *
                                  (C.size * (2 * C.size ^ 2 + 7 * C.size + 1))) +
                                ds''.length * (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) :=
                                Nat.add_le_add_right hr1.2.2.2 _
                            _ ≤ cur₀.ops + (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1) +
                                ds''.length * (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1))) := by omega
                            _ = cur₀.ops + (ds''.length + 1) *
                                (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := by rw [h2]
                  have hfin := hstep_fold ds ⟨([], []), 0⟩ validBasis_nil rfl
                  dsimp only at hfin
                  simp only [← hlen]
                  refine ⟨hfin.1, hfin.2.1, ?_, ?_⟩
                  · simpa [hlen] using hfin.2.2.1
                  · have hdl : ds.length ≤ d := by simp [ds]; omega
                    calc ((ds.foldl (fun cur d₁ =>
                            let d₂ := acc.length - d₁
                            let vecs₁ := (acc.getD d₁ ([], [])).2
                            let vecs₂ := (acc.getD d₂ ([], [])).2
                            vecs₁.foldl (fun cur₁ vL =>
                              let inner := foldlInsertBasisCounted (6 * C.size)
                                (fun vR =>
                                  let isSame := decide (d₁ = d₂) && decide (vL = vR)
                                  evalProdGateVec C consts vL vR isSame)
                                vecs₂ cur₁.val
                              ⟨inner.val, cur₁.ops + inner.ops⟩) cur)
                            (⟨([], []), 0⟩ : OpCounted (LayerBasis F C.size))).ops)
                        ≤ 0 + ds.length * (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := hfin.2.2.2
                      _ ≤ d * (C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := by
                          simpa using Nat.mul_le_mul_right _ hdl
                      _ = d * C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1) := by ring
        let stepRes : OpCounted (LayerBasis F C.size) := match acc.length with
          | 0 => ⟨([], []), 0⟩
          | 1 => foldlInsertBasisCounted (4 * C.size) (evalLeafGateVec C consts) (List.finRange n) ([], [])
          | k + 2 =>
              ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
                let d₂ := acc.length - d₁
                let vecs₁ := (acc.getD d₁ ([], [])).2
                let vecs₂ := (acc.getD d₂ ([], [])).2
                vecs₁.foldl (fun cur₁ vL =>
                  let inner := foldlInsertBasisCounted (6 * C.size)
                    (fun vR =>
                      let isSame := decide (d₁ = d₂) && decide (vL = vR)
                      evalProdGateVec C consts vL vR isSame)
                    vecs₂ cur₁.val
                  ⟨inner.val, cur₁.ops + inner.ops⟩)
                  cur)
                ⟨([], []), 0⟩
        obtain ⟨hsB, hslen, hsval, hsops⟩ := hstep_ok stepRes rfl
        have hacc' : AccInv (acc ++ [stepRes.val]) := fun st hst => by
          rcases List.mem_append.mp hst with h | h
          · exact hacc st h
          · rw [List.mem_singleton.mp h]; exact ⟨hsB, hslen⟩
        have hih := ih (acc ++ [stepRes.val]) hacc' (by simp; omega)
        refine ⟨?_, ?_⟩
        · rw [hih.1, hsval]
        · have hlen_next : (acc ++ [stepRes.val]).length = acc.length + 1 := by simp
          rw [hlen_next] at hih
          let cLeaf := n * (2 * C.size ^ 2 + 5 * C.size + 1)
          let cNode := d * C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)
          have hsub : stepRes.ops +
              ((if acc.length + 1 ≤ 1 ∧ 1 < acc.length + 1 + rem then cLeaf else 0) +
                (if 2 ≤ acc.length + 1 then rem else rem - (2 - (acc.length + 1))) * cNode) ≤
              (if acc.length ≤ 1 ∧ 1 < acc.length + (rem + 1) then cLeaf else 0) +
                (if 2 ≤ acc.length then rem + 1 else rem + 1 - (2 - acc.length)) * cNode := by
            rcases Nat.lt_trichotomy acc.length 1 with h0 | h1 | h2
            · have ha0 : acc.length = 0 := by omega
              rw [ha0] at hsops ⊢
              have hs0 : stepRes.ops ≤ 0 := hsops
              have hc1 : (if 0 + 1 ≤ 1 ∧ 1 < 0 + 1 + rem then cLeaf else 0) =
                  (if 0 ≤ 1 ∧ 1 < 0 + (rem + 1) then cLeaf else 0) := by
                split_ifs <;> first | rfl | omega
              have hc2 : (if 2 ≤ 0 + 1 then rem else rem - (2 - (0 + 1))) =
                  (if 2 ≤ 0 then rem + 1 else rem + 1 - (2 - 0)) := by
                split_ifs <;> omega
              rw [hc1, hc2]; omega
            · rw [h1] at hsops ⊢
              have hs1 : stepRes.ops ≤ cLeaf := hsops
              have hc1L : (if 1 + 1 ≤ 1 ∧ 1 < 1 + 1 + rem then cLeaf else 0) = 0 := by
                split_ifs <;> first | rfl | omega
              have hc1R : (if 1 ≤ 1 ∧ 1 < 1 + (rem + 1) then cLeaf else 0) = cLeaf := by
                split_ifs <;> first | rfl | omega
              have hc2L : (if 2 ≤ 1 + 1 then rem else rem - (2 - (1 + 1))) = rem := by
                split_ifs <;> omega
              have hc2R : (if 2 ≤ 1 then rem + 1 else rem + 1 - (2 - 1)) = rem := by
                split_ifs <;> omega
              rw [hc1L, hc1R, hc2L, hc2R]; omega
            · obtain ⟨k, hk⟩ : ∃ k, acc.length = k + 2 := ⟨acc.length - 2, by omega⟩
              rw [hk] at hsops ⊢
              have hs2 : stepRes.ops ≤ cNode := hsops
              have hc1L : (if k + 2 + 1 ≤ 1 ∧ 1 < k + 2 + 1 + rem then cLeaf else 0) = 0 := by
                split_ifs <;> first | rfl | omega
              have hc1R : (if k + 2 ≤ 1 ∧ 1 < k + 2 + (rem + 1) then cLeaf else 0) = 0 := by
                split_ifs <;> first | rfl | omega
              have hc2L : (if 2 ≤ k + 2 + 1 then rem else rem - (2 - (k + 2 + 1))) = rem := by
                split_ifs <;> omega
              have hc2R : (if 2 ≤ k + 2 then rem + 1 else rem + 1 - (2 - (k + 2))) = rem + 1 := by
                split_ifs <;> omega
              have hmul : (rem + 1) * cNode = cNode + rem * cNode := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hc1L, hc1R, hc2L, hc2R, hmul]; omega
          exact le_trans (Nat.add_le_add_left hih.2 _) hsub
  have hroot := hgo (d + 1) [] (fun _ h => nomatch h) (by simp)
  dsimp only [nonAssocWhiteBoxPITCounted, nonAssocWhiteBoxPIT]
  split_ifs with h
  · refine ⟨?_, ?_⟩
    · dsimp only; rw [hroot.1]
    · dsimp only
      have hbd : (whiteBoxLayersGoCounted C consts (d + 1) []).ops ≤
          n * (2 * C.size ^ 2 + 5 * C.size + 1) + d * (d * C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) := by
        refine le_trans hroot.2 ?_
        simp only [List.length_nil, Nat.zero_le, Nat.zero_add, true_and,
          Nat.not_le_of_lt (by decide : 0 < 2), ↓reduceIte]
        have h1 : (if 1 < d + 1 then n * (2 * C.size ^ 2 + 5 * C.size + 1) else 0) ≤
            n * (2 * C.size ^ 2 + 5 * C.size + 1) := by split_ifs <;> omega
        have h2 : d + 1 - 2 ≤ d := by omega
        exact Nat.add_le_add h1 (Nat.mul_le_mul_right _ h2)
      calc 3 * C.size + (whiteBoxLayersGoCounted C consts (d + 1) []).ops
          ≤ 3 * C.size + (n * (2 * C.size ^ 2 + 5 * C.size + 1) +
              d * (d * C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1))) := Nat.add_le_add_left hbd _
        _ = _ := by ring
  · exact ⟨rfl, Nat.zero_le _⟩

/-- **`[MRS25-E2]` Characteristic-2 White-Box PIT Witness (`theorem3_zmod2_x0sq_witness`):**
Over `ZMod 2`, `nonAssocWhiteBoxPIT` rejects `x₀ * x₀` (nonzero even in characteristic `2`!)
and accepts `(x₀ + x₀) * x₀` (`= 0` in characteristic `2`), both certified by `theorem3_whitebox_nonassoc_pit`. -/
theorem theorem3_zmod2_x0sq_witness :
    let C₁ : NonAssocArithCircuit (ZMod 2) 1 := ⟨[.var 0, .mul 0 0], 1⟩
    let C₂ : NonAssocArithCircuit (ZMod 2) 1 := ⟨[.var 0, .linComb 1 0 1 0, .mul 1 0], 2⟩
    nonAssocWhiteBoxPIT C₁ 2 = false ∧ C₁.evalComm ≠ (0, 0) ∧
    nonAssocWhiteBoxPIT C₂ 2 = true ∧ C₂.evalComm = (0, 0) := by
  let C₁ : NonAssocArithCircuit (ZMod 2) 1 := ⟨[.var 0, .mul 0 0], 1⟩
  let C₂ : NonAssocArithCircuit (ZMod 2) 1 := ⟨[.var 0, .linComb 1 0 1 0, .mul 1 0], 2⟩
  have hwf1 : C₁.WellFormed = true := by decide
  have hwf2 : C₂.WellFormed = true := by decide
  have hc1_eq : C₁.evalComm = CommNonAssocPoly.mul (CommNonAssocPoly.var (F := ZMod 2) 0)
      (CommNonAssocPoly.var (F := ZMod 2) 0) := rfl
  have hdeg1 : C₁.evalComm.HasDegreeLe 2 := by
    intro u hu
    rw [hc1_eq] at hu
    have hmul : (CommNonAssocPoly.mul (CommNonAssocPoly.var (F := ZMod 2) 0)
        (CommNonAssocPoly.var (F := ZMod 2) 0)).2 u ≠ 0 := Finsupp.mem_support_iff.mp hu
    have hnot : u = commTreeNode (commTreeLeaf 0) (commTreeLeaf 0) := by
      refine Quotient.inductionOn u (fun tr => ?_) hmul
      intro htr
      cases tr with
      | leaf j =>
          change (CommNonAssocPoly.mul (CommNonAssocPoly.var (F := ZMod 2) 0)
            (CommNonAssocPoly.var (F := ZMod 2) 0)).2 (commTreeLeaf j) ≠ 0 at htr
          exfalso; apply htr
          simp [CommNonAssocPoly.mul, CommNonAssocPoly.var, zero_smul, zero_add,
            mulNonConstComm_apply_leaf]
      | node l r =>
          change (CommNonAssocPoly.mul (CommNonAssocPoly.var (F := ZMod 2) 0)
            (CommNonAssocPoly.var (F := ZMod 2) 0)).2
              (commTreeNode (Quotient.mk (commTreeSetoid (Fin 1)) l)
                (Quotient.mk (commTreeSetoid (Fin 1)) r)) ≠ 0 at htr
          rw [← commProductGateCoeff_eq_mul_coeff] at htr
          have h0 : (CommNonAssocPoly.var (F := ZMod 2) (n := 1) 0).1 = 0 := rfl
          simp only [commProductGateCoeff, h0, zero_mul, mul_zero, add_zero] at htr
          by_cases hL : Quotient.mk (commTreeSetoid (Fin 1)) l = commTreeLeaf 0
          · by_cases hR : Quotient.mk (commTreeSetoid (Fin 1)) r = commTreeLeaf 0
            · exact congrArg₂ commTreeNode hL hR
            · exfalso; apply htr
              have hr0 : (CommNonAssocPoly.var (F := ZMod 2) (n := 1) 0).2
                  (Quotient.mk (commTreeSetoid (Fin 1)) r) = 0 := by
                simp [CommNonAssocPoly.var, Ne.symm hR]
              have hne : Quotient.mk (commTreeSetoid (Fin 1)) l ≠
                  Quotient.mk (commTreeSetoid (Fin 1)) r := fun h => hR (h.symm.trans hL)
              simp [hne, hr0]
          · exfalso; apply htr
            have hl0 : (CommNonAssocPoly.var (F := ZMod 2) (n := 1) 0).2
                (Quotient.mk (commTreeSetoid (Fin 1)) l) = 0 := by
              simp [CommNonAssocPoly.var, Ne.symm hL]
            split_ifs <;> simp [hl0]
    rw [hnot]; decide
  have hc1_ne : C₁.evalComm ≠ (0, 0) := by
    intro h0
    have hc : (CommNonAssocPoly.mul (CommNonAssocPoly.var (F := ZMod 2) (n := 1) 0)
        (CommNonAssocPoly.var (F := ZMod 2) (n := 1) 0)).2
          (commTreeNode (commTreeLeaf 0) (commTreeLeaf 0)) = 0 := by
      rw [← hc1_eq, h0]; rfl
    rw [← commProductGateCoeff_eq_mul_coeff] at hc
    have hv : (CommNonAssocPoly.var (F := ZMod 2) (n := 1) 0).2 (commTreeLeaf 0) = 1 := by
      simp [CommNonAssocPoly.var, commTreeLeaf]
    have h0' : (CommNonAssocPoly.var (F := ZMod 2) (n := 1) 0).1 = 0 := rfl
    simp [commProductGateCoeff, hv, h0'] at hc
  have h1 : nonAssocWhiteBoxPIT C₁ 2 = false := by
    cases hb : nonAssocWhiteBoxPIT C₁ 2 with
    | false => rfl
    | true => exact absurd ((theorem3_whitebox_nonassoc_pit C₁ hwf1 2 hdeg1).mp hb) hc1_ne
  have hc2_0 : C₂.evalComm = (0, 0) := by
    have hsm : CommNonAssocPoly.add (CommNonAssocPoly.smul (1 : ZMod 2) (CommNonAssocPoly.var 0))
        (CommNonAssocPoly.smul (1 : ZMod 2) (CommNonAssocPoly.var 0)) =
        (CommNonAssocPoly.const (0 : ZMod 2) : CommNonAssocPoly (ZMod 2) 1) := by
      ext1
      · simp [CommNonAssocPoly.add, CommNonAssocPoly.smul, CommNonAssocPoly.const,
          CommNonAssocPoly.var]
      · ext u; simp only [CommNonAssocPoly.add, CommNonAssocPoly.smul, CommNonAssocPoly.const,
          Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
          Finsupp.coe_zero, Pi.zero_apply]
        exact CharTwo.add_self_eq_zero _
    have hc2_eval : C₂.evalComm = CommNonAssocPoly.mul
        (CommNonAssocPoly.add (CommNonAssocPoly.smul (1 : ZMod 2) (CommNonAssocPoly.var 0))
          (CommNonAssocPoly.smul (1 : ZMod 2) (CommNonAssocPoly.var 0)))
        (CommNonAssocPoly.var (F := ZMod 2) 0) := rfl
    rw [hc2_eval, hsm]
    ext1
    · simp [CommNonAssocPoly.mul, CommNonAssocPoly.const]
    · ext u; simp [CommNonAssocPoly.mul, CommNonAssocPoly.const, mulNonConstComm]
  have hdeg2 : C₂.evalComm.HasDegreeLe 2 := fun u hu => by
    rw [hc2_0] at hu; simp at hu
  have h2 : nonAssocWhiteBoxPIT C₂ 2 = true :=
    (theorem3_whitebox_nonassoc_pit C₂ hwf2 2 hdeg2).mpr hc2_0
  exact ⟨h1, hc1_ne, h2, hc2_0⟩

end PNP.MRS25WhiteBoxAndClockedPITCore

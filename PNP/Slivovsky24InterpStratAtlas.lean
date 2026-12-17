/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Slivovsky24QBFExpModelCore
import PNP.Slivovsky24SymInterpCore
import PNP.Slivovsky24CoordStratCore
import PNP.Slivovsky24CoordStratTheorem

/-!
# Slivovsky (SAT 2024): Strategy Extraction by Interpolation Atlas (`Section 4.5`)

Master atlas exporting the end-to-end `Section 4.5` strategy extraction theorems, concrete
Figure 3 vs. Figure 4 separation witnesses, and `[Slivovsky24-P2-1..5]` repair
counterexamples/controls for:
- Friedrich Slivovsky, *"Strategy Extraction by Interpolation"*, *SAT 2024*, LIPIcs Vol. 305,
  Article No. 28, pp. 28:1-28:20 (`doi:10.4230/LIPIcs.SAT.2024.28`).

## Main Contents

1. **Master `Section 4.5` Strategy Extraction Theorems:** `slivovsky24_strategy_extraction_proof`,
   `slivovsky24_strategy_extraction_exists`, `slivovsky24_strategy_extraction_tree`,
   `slivovsky24_strategy_extraction_tree_exists`, `slivovsky24_zero_univ_empty`,
   `slivovsky24_zero_univ_winning`, and `slivovsky24_winning_iff_nInterpolant_of_refutes`.
2. **Concrete Figure 3 vs. Figure 4 Witnesses:** `psiFig3_isValidQBF`, `fig3_naive_strategy_fails`,
   `fig4_coordInterp_winning`, `fig4_coordInterp_nInterpolant`, `fig4_coordInterp_size`, and
   `fig4_coordInterp_eval_false_false` (`(u1 = false, u2 = true)` on `(a = false, b = false)`).
3. **`[Slivovsky24-P2-1..5]` Soundness Repair Counterexamples & Controls:** `[Slivovsky24-P2-1]`
   (`k = 0` & `1..i` vs. `1..n`), `[Slivovsky24-P2-2]` (`H^{i-1} && (mu_i <-> p)`),
   `[Slivovsky24-P2-3]` (Footnote-1 full `sigma`), `[Slivovsky24-P2-4]` (prefix consistency),
   and `[Slivovsky24-P2-5]` (shared-DAG `O(mn)` gate count).

All code uses pure Lean 4 core (`ml = 0`, `R = 0`, zero Mathlib imports).
-/

set_option autoImplicit false

namespace PNP.Slivovsky24

open PNP.BussK14

/-! ## Section 1: Master `Section 4.5` Strategy Extraction Theorems -/

/-- **Master `Exp+Res` DAG Strategy Extraction Theorem (`Sections 4.2-4.3`):**
For every valid prenex QBF `Phi` and valid `Exp+Res` DAG refutation `pi` of `Phi`,
`coordInterp Phi pi` builds a well-formed `CircDAG` that is both an `n`-interpolant and
a `WinningStrategy` for `Phi`, with `Phi.univCount` outputs and at most
`12 * pi.length * Phi.univCount` gates. -/
theorem slivovsky24_strategy_extraction_proof {Phi : QBF} (hvalid : IsValidQBF Phi)
    {pi : ExpResProof} (href : pi.Refutes Phi) :
    let S := coordInterp Phi pi
    WinningStrategy Phi S /\ IsNInterpolant Phi S /\ S.wf /\
      S.outputs.length = Phi.univCount /\ S.gateSize <= 12 * pi.length * Phi.univCount :=
  And.intro (coordInterp_is_winningStrategy hvalid href)
    (And.intro (prop13_coordInterp_is_nInterpolant hvalid href)
      (And.intro (coordInterp_wf href.1)
        (And.intro (coordInterp_outputs_length Phi href.1.1)
          (prop12_coordInterp_gateSize_le Phi pi))))

/-- Existential form of `slivovsky24_strategy_extraction_proof`: every valid QBF
refuted by an `m`-line `Exp+Res` DAG `pi` admits a `WinningStrategy` `CircDAG` `S`
of gate size at most `12 * m * Phi.univCount`. -/
theorem slivovsky24_strategy_extraction_exists {Phi : QBF} (hvalid : IsValidQBF Phi)
    {pi : ExpResProof} (href : pi.Refutes Phi) :
    Exists fun S : CircDAG =>
      WinningStrategy Phi S /\ IsNInterpolant Phi S /\
        S.gateSize <= 12 * pi.length * Phi.univCount :=
  Exists.intro (coordInterp Phi pi)
    (And.intro (coordInterp_is_winningStrategy hvalid href)
      (And.intro (prop13_coordInterp_is_nInterpolant hvalid href)
        (prop12_coordInterp_gateSize_le Phi pi)))

/-- **Master `Exp+Res` Tree Strategy Extraction Theorem (`Sections 4.2-4.3`):**
Linearizing any tree-shaped `Exp+Res` refutation `t` via `t.toProof` yields a
`WinningStrategy` and `n`-interpolant `CircDAG` of gate size at most
`12 * t.size * Phi.univCount`. -/
theorem slivovsky24_strategy_extraction_tree {Phi : QBF} (hvalid : IsValidQBF Phi)
    {t : ExpResTree} (href : t.Refutes Phi) :
    let S := coordInterp Phi t.toProof
    WinningStrategy Phi S /\ IsNInterpolant Phi S /\ S.wf /\
      S.outputs.length = Phi.univCount /\ S.gateSize <= 12 * t.size * Phi.univCount := by
  have ht := ExpResTree.Refutes.toProof href
  have hpi := slivovsky24_strategy_extraction_proof hvalid ht.1
  rw [ht.2] at hpi
  exact hpi

/-- Existential form of `slivovsky24_strategy_extraction_tree` for `ExpResTree`
refutations. -/
theorem slivovsky24_strategy_extraction_tree_exists {Phi : QBF} (hvalid : IsValidQBF Phi)
    {t : ExpResTree} (href : t.Refutes Phi) :
    Exists fun S : CircDAG =>
      WinningStrategy Phi S /\ IsNInterpolant Phi S /\
        S.gateSize <= 12 * t.size * Phi.univCount := by
  have ht := ExpResTree.Refutes.toProof href
  refine Exists.intro (coordInterp Phi t.toProof) ?_
  have hpi := slivovsky24_strategy_extraction_proof hvalid ht.1
  rw [ht.2] at hpi
  exact And.intro hpi.1 (And.intro hpi.2.1 hpi.2.2.2.2)

/-- Boundary control (`n = 0` universal variables): `coordInterp Phi pi` collapses
to the empty `0`-gate, `0`-output `CircDAG`. -/
theorem slivovsky24_zero_univ_empty (Phi : QBF) (pi : ExpResProof)
    (hzero : Phi.univCount = 0) :
    coordInterp Phi pi = { nodes := [], outputs := [] } /\
      (coordInterp Phi pi).gateSize = 0 /\ (coordInterp Phi pi).outputs = [] := by
  have hcond : (pi.isEmpty || Phi.univCount == 0) = true := by simp [hzero]
  have hdag : coordInterp Phi pi = { nodes := [], outputs := [] } := by
    dsimp only [coordInterp]; rw [hcond]; rfl
  rw [hdag]
  exact And.intro rfl (And.intro rfl rfl)

/-- When `Phi.univCount = 0` and `pi.Refutes Phi`, the empty `0`-gate `CircDAG`
returned by `coordInterp Phi pi` is a `WinningStrategy` and `0`-interpolant. -/
theorem slivovsky24_zero_univ_winning {Phi : QBF} (hvalid : IsValidQBF Phi)
    (hzero : Phi.univCount = 0) {pi : ExpResProof} (href : pi.Refutes Phi) :
    WinningStrategy Phi (coordInterp Phi pi) /\ IsNInterpolant Phi (coordInterp Phi pi) /\
      (coordInterp Phi pi).gateSize = 0 /\ (coordInterp Phi pi).outputs = [] := by
  have hmain := slivovsky24_strategy_extraction_proof hvalid href
  have hemp := slivovsky24_zero_univ_empty Phi pi hzero
  exact And.intro hmain.1 (And.intro hmain.2.1 hemp.2)

/-- Summary equivalence between `WinningStrategy Phi S` and `IsNInterpolant Phi S`
under an `Exp+Res` refutation (combining `Theorem 10` with `expResProof_refutes_unsat`). -/
theorem slivovsky24_winning_iff_nInterpolant_of_refutes {Phi : QBF}
    (hvalid : IsValidQBF Phi) {pi : ExpResProof} (href : pi.Refutes Phi)
    (S : CircDAG) :
    WinningStrategy Phi S <-> IsNInterpolant Phi S :=
  thm10_winningStrategy_iff_nInterpolant hvalid (expResProof_refutes_unsat href) S

/-! ## Section 2: Concrete Figure 3 vs. Figure 4 Separation Witnesses -/

/-- `psiFig3` satisfies `IsValidQBF`. -/
theorem psiFig3_isValidQBF : IsValidQBF psiFig3 :=
  (isValidQBFBool_eq_true_iff psiFig3).mp rfl

/-- Figure 3 naive separation witness (`fig3_naive_counterexample`): uncoordinated
independent bipartition interpolation yields `(u1 = b, u2 = a)`, which satisfies
`psiFig3.matrix` at `(a = false, b = false, u1 = false, u2 = false, l = true)`. -/
theorem fig3_naive_strategy_fails :
    let dag1 := symInterpDAG (expPart psiFig3 0 false).toBussCNF
      (expPart psiFig3 0 true).toBussCNF
      (fig3Proof.toResRefProofBy (fun s => !(s.getD 0 false)))
    let dag2 := symInterpDAG (expPart psiFig3 1 false).toBussCNF
      (expPart psiFig3 1 true).toBussCNF
      (fig3Proof.toResRefProofBy (fun s => !(s.getD 1 false)))
    Exists fun rho : Nat -> Bool =>
      rho 2 = evalNode dag1.nodes (fun av => rho (decodeAnnVar av).var)
        (dag1.outputs.getD 0 0) /\
      rho 3 = evalNode dag2.nodes (fun av => rho (decodeAnnVar av).var)
        (dag2.outputs.getD 0 0) /\
      CNF.eval rho psiFig3.matrix = true :=
  fig3_naive_counterexample

/-- Figure 4 coordinated extraction produces a verified `WinningStrategy` on `psiFig3`. -/
theorem fig4_coordInterp_winning :
    WinningStrategy psiFig3 (coordInterp psiFig3 fig3Proof) :=
  coordInterp_is_winningStrategy psiFig3_isValidQBF fig3Proof_refutes

/-- Figure 4 coordinated extraction produces a verified `2`-interpolant on `psiFig3`. -/
theorem fig4_coordInterp_nInterpolant :
    IsNInterpolant psiFig3 (coordInterp psiFig3 fig3Proof) :=
  prop13_coordInterp_is_nInterpolant psiFig3_isValidQBF fig3Proof_refutes

/-- Gate-size bound on `coordInterp psiFig3 fig3Proof` (`<= 12 * 7 * 2 = 168`). -/
theorem fig4_coordInterp_size :
    (coordInterp psiFig3 fig3Proof).gateSize <= 12 * 7 * 2 :=
  prop12_coordInterp_gateSize_le psiFig3 fig3Proof

private def evalNodeFuel (nodes : List Gate) (rho : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, _ => false
  | fuel + 1, idx =>
    match nodes[idx]? with
    | none => false
    | some g =>
      match g with
      | .const b => b
      | .var v => rho v
      | .neg a => if a < idx then !(evalNodeFuel nodes rho fuel a) else false
      | .and a b =>
        (if a < idx then evalNodeFuel nodes rho fuel a else false) &&
        (if b < idx then evalNodeFuel nodes rho fuel b else false)
      | .or a b =>
        (if a < idx then evalNodeFuel nodes rho fuel a else false) ||
        (if b < idx then evalNodeFuel nodes rho fuel b else false)
      | .ite c a b =>
        if (if c < idx then evalNodeFuel nodes rho fuel c else false)
        then (if a < idx then evalNodeFuel nodes rho fuel a else false)
        else (if b < idx then evalNodeFuel nodes rho fuel b else false)

private theorem evalChildFuel_eq (nodes : List Gate) (rho : Nat -> Bool) (fuel idx c : Nat)
    (hlt : idx < fuel + 1)
    (ih : forall k : Nat, k < fuel -> evalNodeFuel nodes rho fuel k = evalNode nodes rho k) :
    (if c < idx then evalNodeFuel nodes rho fuel c else false) =
      (if _ : c < idx then evalNode nodes rho c else false) := by
  by_cases hc : c < idx
  . simp [hc, ih c (by omega)]
  . simp [hc]

private theorem evalNodeFuel_eq_evalNode (nodes : List Gate) (rho : Nat -> Bool) :
    forall fuel idx : Nat, idx < fuel ->
      evalNodeFuel nodes rho fuel idx = evalNode nodes rho idx := by
  intro fuel
  induction fuel with
  | zero => intro idx hlt; cases hlt
  | succ fuel ih =>
    intro idx hlt
    cases hg : nodes[idx]? with
    | none => dsimp only [evalNodeFuel]; rw [hg, evalNode, hg]
    | some g =>
      dsimp only [evalNodeFuel]; rw [hg, evalNode, hg]; dsimp only
      cases g with
      | const _ => rfl
      | var _ => rfl
      | neg a =>
        by_cases ha : a < idx
        . simp [ha, ih a (by omega)]
        . simp [ha]
      | and a b =>
        simp only [evalChildFuel_eq nodes rho fuel idx a hlt ih,
          evalChildFuel_eq nodes rho fuel idx b hlt ih]
      | or a b =>
        simp only [evalChildFuel_eq nodes rho fuel idx a hlt ih,
          evalChildFuel_eq nodes rho fuel idx b hlt ih]
      | ite c a b =>
        simp only [evalChildFuel_eq nodes rho fuel idx c hlt ih,
          evalChildFuel_eq nodes rho fuel idx a hlt ih,
          evalChildFuel_eq nodes rho fuel idx b hlt ih]

private theorem evalNode_of_fuel {nodes : List Gate} {rho : Nat -> Bool} {idx : Nat} {b : Bool}
    (hlt : idx < nodes.length) (heq : evalNodeFuel nodes rho nodes.length idx = b) :
    evalNode nodes rho idx = b := by
  rw [<- evalNodeFuel_eq_evalNode nodes rho nodes.length idx hlt]; exact heq

private theorem fig4_out_lt {j : Nat} (hj : j < 2) :
    (coordInterp psiFig3 fig3Proof).outputs.getD j 0 <
      (coordInterp psiFig3 fig3Proof).nodes.length := by
  have hwf := coordInterp_wf fig3Proof_refutes.1
  have hlen := coordInterp_outputs_length psiFig3 fig3Proof_refutes.1.1
  apply hwf.2; dsimp only [List.getD]
  have hlt : j < (coordInterp psiFig3 fig3Proof).outputs.length := by rw [hlen]; exact hj
  rw [List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt

/-- Concrete Figure 4 evaluation on `(a = false, b = false)`: coordinated extraction
outputs `u1 = false` and `u2 = true`, falsifying `psiFig3.matrix` (clause
`[b, u1, -u2]`) for every `l : Bool`, directly separating Figure 4 from Figure 3. -/
theorem fig4_coordInterp_eval_false_false :
    let S := coordInterp psiFig3 fig3Proof
    let tau0 : Nat -> Bool := fun _ => false
    evalNode S.nodes tau0 (S.outputs.getD 0 0) = false /\
      evalNode S.nodes tau0 (S.outputs.getD 1 0) = true /\
      forall l : Bool,
        CNF.eval (fun v => if v = 3 then true else if v = 4 then l else false)
          psiFig3.matrix = false := by
  refine And.intro (evalNode_of_fuel (fig4_out_lt (by decide)) rfl)
    (And.intro (evalNode_of_fuel (fig4_out_lt (by decide)) rfl) ?_)
  intro l; cases l <;> rfl

/-! ## Section 3: `[Slivovsky24-P2-1..5]` Soundness Repair Counterexamples & Controls -/

/-- **`[Slivovsky24-P2-1]` (`k = 0` boundary):** At level `0`, `tauDomain Phi 0` and
`tauUnitClauses Phi 0 sigma tau` are empty, and `annMatchPrefix ... 0 = true`
(`H_mu^0 = top`). -/
theorem p2_1_k0_empty_domain (Phi : QBF) (sigma : List Bool) (tau : Nat -> Bool)
    (ann : List Bool) (nodes : List Gate) (outs : List Nat) :
    tauDomain Phi 0 = [] /\ tauUnitClauses Phi 0 sigma tau = [] /\
      annMatchPrefix ann nodes outs tau 0 = true :=
  And.intro rfl (And.intro rfl rfl)

/-- **`[Slivovsky24-P2-1]` (`1..i` vs. `1..n` prefix bound):** Restricting `H_mu^i` to
`1..i` separates `t = 0` (`true`) from `t = 2` (`false`), and keeps output `0` of
`coordInterp psiFig3 fig3Proof` scoped strictly to `{a, b}` (`{0, 1}`), invariant under
inner variables `u2` and `l`. -/
theorem p2_1_prefix_range_1_to_i_vs_1_to_n :
    annMatchPrefix [false, true] [.const false, .const false] [0, 1] (fun _ => false) 0 = true /\
    annMatchPrefix [false, true] [.const false, .const false] [0, 1] (fun _ => false) 2 = false /\
    GateVarsIn (coordInterp psiFig3 fig3Proof).nodes (fun v => v = 0 \/ v = 1)
      ((coordInterp psiFig3 fig3Proof).outputs.getD 0 0) /\
    (forall tau1 tau2 : Nat -> Bool, tau1 0 = tau2 0 -> tau1 1 = tau2 1 ->
      evalNode (coordInterp psiFig3 fig3Proof).nodes tau1
        ((coordInterp psiFig3 fig3Proof).outputs.getD 0 0) =
      evalNode (coordInterp psiFig3 fig3Proof).nodes tau2
        ((coordInterp psiFig3 fig3Proof).outputs.getD 0 0)) := by
  have hscope : GateVarsIn (coordInterp psiFig3 fig3Proof).nodes (fun v => v = 0 \/ v = 1)
      ((coordInterp psiFig3 fig3Proof).outputs.getD 0 0) := by
    have hs := coordInterp_scope psiFig3_isValidQBF fig3Proof_refutes.1 (i := 0) (by decide)
    refine GateVarsIn.mono (fun v hv => ?_) hs
    have hm : Membership.mem [0, 1] v := by simpa [psiFig3, QBF.univVars, QBF.depVars,
      QBF.prefBefore, List.getD] using hv.2
    simpa using hm
  have hm2 : annMatchPrefix [false, true] [.const false, .const false] [0, 1]
      (fun _ => false) 2 = false := by
    have h0 : evalNode [.const false, .const false] (fun _ => false) 0 = false :=
      evalNode_const (idx := 0) (b := false) rfl
    have h1 : evalNode [.const false, .const false] (fun _ => false) 1 = false :=
      evalNode_const (idx := 1) (b := false) rfl
    simp [annMatchPrefix, List.getD, h0, h1]
  refine And.intro rfl (And.intro hm2 (And.intro hscope ?_))
  intro tau1 tau2 h0 h1
  apply evalNode_congr hscope
  intro v hv
  cases hv with
  | inl hv0 => subst hv0; exact h0
  | inr hv1 => subst hv1; exact h1

/-- **`[Slivovsky24-P2-2]` Boolean separation witness:** Parenthesizing `H^{i-1} && (mu_i <-> p)`
gives `false` at `(h = false, m = false, p = false)`, separating it from left-associated
`(h && m) == p = true`. -/
theorem p2_2_parenthesis_counterexample :
    (false && (false == false)) = false /\ ((false && false) == false) = true /\
      (false && (false == false)) != ((false && false) == false) :=
  And.intro rfl (And.intro rfl rfl)

private theorem getLastD_concat_local {a : Type} (xs : List a) (x d : a) :
    (xs ++ [x]).getLastD d = x := by
  induction xs with
  | nil => rfl
  | cons _ ys ih => cases ys with | nil => rfl | cons _ _ => exact ih

/-- **`[Slivovsky24-P2-2]` `coordHStep` gate semantics:** `coordHStep` computes the
parenthesized conjunction `H^i && (mu[i] <-> out_i)` at every line. -/
theorem p2_2_coordHStep_parenthesized {i outI negOut : Nat}
    {acc : Prod (List Gate) (List (List Nat))} {p : Prod ExpResLine (List Nat)}
    (hwf : wfNodes acc.1) (hhi : p.2.getD i 0 < acc.1.length)
    (hout : outI < acc.1.length) (hneg : negOut < acc.1.length) (tau : Nat -> Bool)
    (hneg_ev : evalNode acc.1 tau negOut = !(evalNode acc.1 tau outI)) :
    let res := coordHStep i outI negOut acc p
    evalNode res.1 tau ((res.2.getLastD []).getLastD 0) =
      (evalNode acc.1 tau (p.2.getD i 0) &&
        ((lineAnn p.1).getD i false == evalNode acc.1 tau outI)) := by
  dsimp only [coordHStep]
  rw [getLastD_concat_local, getLastD_concat_local]
  cases hm : (lineAnn p.1).getD i false
  . simp only [Bool.false_eq_true, ite_false, Bool.false_beq]
    rw [evalNode_and (by simp) hhi hneg, evalNode_append hwf tau hhi,
      evalNode_append hwf tau hneg, hneg_ev]
  . simp only [ite_true, Bool.true_beq]
    rw [evalNode_and (by simp) hhi hout, evalNode_append hwf tau hhi,
      evalNode_append hwf tau hout]

/-- Valid 2-universal QBF for `[Slivovsky24-P2-3]` whose first clause `[e]` omits both
universal variables `u0` and `u1`. -/
def phiP2_3 : QBF :=
  { pref := [{ q := .univ, var := 0 }, { q := .univ, var := 1 }, { q := .exist, var := 2 }]
    matrix := [[{ var := 2, pos := true }], [{ var := 0, pos := false }, { var := 2, pos := false }]] }

/-- Valid 3-line `Exp+Res` refutation of `phiP2_3` tracking full `sigma = [true, false]`
on the universal-omitting axiom `[e]`. -/
def proofP2_3 : ExpResProof :=
  [ .ax [{ var := 2, pos := true }] [true, false]
      [{ av := { var := 2, ann := [true, false] }, pos := true }]
  , .ax [{ var := 0, pos := false }, { var := 2, pos := false }] [true, false]
      [{ av := { var := 2, ann := [true, false] }, pos := false }]
  , .res { var := 2, ann := [true, false] } [] 0 1 ]

/-- **`[Slivovsky24-P2-3]` (Footnote-1 full `sigma` witness):** `expPart phiP2_3 0 true`
retains `e^[true, false]` despite `u0, u1` being absent from `[e]`, whereas defaulting
omitted `u0` to `false` yields `e^[false, false]` which falls outside `expPart phiP2_3 0 true`
and fails `ValidAnnResStep` against `-e^[true, false]`. -/
theorem p2_3_full_sigma_witness :
    IsValidQBF phiP2_3 /\ proofP2_3.Refutes phiP2_3 /\
      Membership.mem (expPart phiP2_3 0 true)
        [{ av := { var := 2, ann := [true, false] }, pos := true }] /\
      Not (Membership.mem (expPart phiP2_3 0 true)
        [{ av := { var := 2, ann := [false, false] }, pos := true }]) /\
      Not (ValidAnnResStep { var := 2, ann := [true, false] }
        [{ av := { var := 2, ann := [false, false] }, pos := true }]
        [{ av := { var := 2, ann := [true, false] }, pos := false }] []) := by
  have hv : IsValidQBF phiP2_3 := (isValidQBFBool_eq_true_iff phiP2_3).mp rfl
  have hr : proofP2_3.Refutes phiP2_3 := expResProof_refutes_of_bool rfl
  have hm1 : Membership.mem (expPart phiP2_3 0 true)
      [{ av := { var := 2, ann := [true, false] }, pos := true }] := by decide
  have hm2 : Not (Membership.mem (expPart phiP2_3 0 true)
      [{ av := { var := 2, ann := [false, false] }, pos := true }]) := by decide
  refine And.intro hv (And.intro hr (And.intro hm1 (And.intro hm2 ?_)))
  intro hstep
  have hev := AnnClause.eval_of_eqv (eta := fun _ => true) hstep.2.2
  have h1 : AnnClause.eval (fun _ => true) [] = false := rfl
  have h2 : AnnClause.eval (fun _ => true) (annResolvent { var := 2, ann := [true, false] }
      [{ av := { var := 2, ann := [false, false] }, pos := true }]
      [{ av := { var := 2, ann := [true, false] }, pos := false }]) = true := rfl
  rw [h1, h2] at hev
  cases hev

private def stBadP2_4 : CoordState :=
  { nodes := [.const true, .const false]
    hTable := fig3Proof.map (fun line => [0, if (lineAnn line).getD 0 false == false then 0 else 1])
    prevOuts := [0] }

/-- **`[Slivovsky24-P2-4]` (Prefix consistency counterexample & repair):** On `psiFig3`
with `tau = (a = false, b = true)` (`S_0(tau) = true`), prefix-inconsistent `sigmaBad = [false]`
makes both `sigmaTauCNF ... false` and `sigmaTauCNF ... true` jointly satisfiable (so no
`IsSigmaTauInterpolant` exists) and causes `coordLevelOutputs` on mismatched `hTable` to yield
`I_1 = true` and `J_1 = true` simultaneously; `prop13_coordInterp_is_nInterpolant` restores
consistency via `evalStratPrefix` (`[true]`). -/
theorem p2_4_prefix_inconsistency_counterexample :
    let tau : Nat -> Bool := fun v => v == 1
    let rho : Nat -> Bool := fun n => (decodeAnnVar n).var == 1
    let resBad := coordLevelOutputs psiFig3 fig3Proof 1 stBadP2_4
    (CNF.eval rho (sigmaTauCNF psiFig3 1 [false] tau false) = true /\
      CNF.eval rho (sigmaTauCNF psiFig3 1 [false] tau true) = true) /\
      Not (Exists fun nodes => Exists fun out =>
        IsSigmaTauInterpolant psiFig3 1 [false] tau nodes out) /\
      (evalNode resBad.1 tau (resBad.2.1.getLastD 0) = true /\
        evalNode resBad.1 tau (resBad.2.2.getLastD 0) = true) /\
      (evalStratPrefix (coordInterp psiFig3 fig3Proof) tau 1 = [true] /\
        IsNInterpolant psiFig3 (coordInterp psiFig3 fig3Proof)) := by
  let tau : Nat -> Bool := fun v => v == 1
  let rho : Nat -> Bool := fun n => (decodeAnnVar n).var == 1
  let resBad := coordLevelOutputs psiFig3 fig3Proof 1 stBadP2_4
  have hfn : (fun av : AnnVar => rho av.toNat) = (fun av : AnnVar => av.var == 1) := by
    funext av; dsimp only [rho]; rw [decodeAnnVar_toNat]
  have hf : CNF.eval rho (sigmaTauCNF psiFig3 1 [false] tau false) = true := by
    dsimp only [sigmaTauCNF]; rw [annCNF_eval_toBussCNF_eq, hfn]; decide
  have ht : CNF.eval rho (sigmaTauCNF psiFig3 1 [false] tau true) = true := by
    dsimp only [sigmaTauCNF]; rw [annCNF_eval_toBussCNF_eq, hfn]; decide
  have hno : Not (Exists fun nodes => Exists fun out =>
      IsSigmaTauInterpolant psiFig3 1 [false] tau nodes out) := by
    intro hex
    match hex with
    | Exists.intro nodes (Exists.intro out hi) =>
      have h1 := hi.2.1 rho hf; have h2 := hi.2.2 rho ht
      rw [h1] at h2; cases h2
  have hi1 : evalNode resBad.1 tau (resBad.2.1.getLastD 0) = true :=
    evalNode_of_fuel (by decide) rfl
  have hj1 : evalNode resBad.1 tau (resBad.2.2.getLastD 0) = true :=
    evalNode_of_fuel (by decide) rfl
  have hs0 : evalStratPrefix (coordInterp psiFig3 fig3Proof) tau 1 = [true] := by
    dsimp only [evalStratPrefix]
    have hev : evalNode (coordInterp psiFig3 fig3Proof).nodes tau
        ((coordInterp psiFig3 fig3Proof).outputs.getD 0 0) = true :=
      evalNode_of_fuel (fig4_out_lt (by decide)) rfl
    rw [hev]; rfl
  exact And.intro (And.intro hf ht) (And.intro hno (And.intro (And.intro hi1 hj1)
    (And.intro hs0 fig4_coordInterp_nInterpolant)))

/-- **`[Slivovsky24-P2-5]` (Linear `O(mn)` shared-DAG gate accounting):** `coordInterp`
avoids exponential tree blowup and emits at most `12 * pi.length * Phi.univCount`
gates, witnessed concretely on `psiFig3` / `fig3Proof` (`<= 168`). -/
theorem p2_5_dag_gateSize_linear_mn (Phi : QBF) (pi : ExpResProof) :
    (coordInterp Phi pi).gateSize <= 12 * pi.length * Phi.univCount /\
      (coordInterp psiFig3 fig3Proof).gateSize <= 12 * fig3Proof.length * psiFig3.univCount :=
  And.intro (prop12_coordInterp_gateSize_le Phi pi) fig4_coordInterp_size

end PNP.Slivovsky24

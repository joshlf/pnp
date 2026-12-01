/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LiTzameretWangFormulaVerify
import PNP.LiTzameretWangEquivalenceAtlasCore
import PNP.IdealProofSystemAndValiant

/-!
# Li-Tzameret-Wang Reverse Simulation, `NCFormula-ExtIPS_{𝔽₂} ≡_p EF`, and 5-Tier Algebraic Atlas

This module completes the reverse polynomial simulation from extension-augmented non-commutative
formula `IPS` over `𝔽₂` (`NCFormula-ExtIPS_{𝔽₂}`) into Extended Frege (`EF`) via explicit Tseitin
simulation of homogeneous `𝔽₂` branching programs and Raz-Shpilka deterministic PIT witnesses,
and synthesizes the full five-tier algebraic and propositional proof-complexity hierarchy:

1. **Structural Axiom & Formula Congruence in `EF` (`Section 1`):**
   - For every `idx` in `ncExtIPSAxiomSubst (ZMod 2) cnf π.extDefs π.commPairs`, derives
     `varAt wL ↔ varAt wR` inside `EF` relating `ncExtIPSZeroSubst` wires to axiom-substituted wires:
     hypothesis clauses (`efWireClauseNilImp`, `efWireClauseSingletonImp`, `efWireClauseConsImp`,
     `efWirePushHyp`), extension definitions (`efWireExtIff`, `efWireExtZeroCancel`, inductive
     `fregeFalsityPoly` compilation), Boolean idempotence (`efWireBoolZero`), and commutators
     (`efWireCommZero`).
   - By structural induction on `π.cert` (`efSubstCongr`), concludes `varAt w(F₀) ↔ varAt w(F₁)`
     with polynomial step and symbol-size overhead.
2. **Complete Reverse Compiler `NCFormula-ExtIPS_{𝔽₂} ≤_p EF` (`Section 2`):**
   - Compiles any `π : NCFormulaExtIPSProof (ZMod 2) cnf` into `EFProof cnf` (`ncFormulaExtIPS_f2_to_ef`)
     via `efVerifyNCFormulaZero` on both `F₀` and `F₁ - 1`, `efSubstCongr` on `π.cert`,
     `efWireXorEqBot`, and `efWireContradict`, proving `O((|π| + |cnf| + n + 2)^12)` upper bounds on
     both step count (`efSystem`) and Cook-Reckhow symbol size (`efSymbolSystem` and
     `IdealProofSystem.efSymbolSystem`), plus corollary `ncFormulaIPS_f2_p_simulates_in_ef`.
3. **Equivalences, Polynomial Boundedness, and Generator Hardness (`Section 3`):**
   - Establishes `NCFormula-ExtIPS_{𝔽₂} ≡_p EF ≡_p ER ≡_p SF ≡_p SF₀₁ ≡_p CF`
     (`li_tzameret_wang_ncFormulaExtIPS_equiv_ef`, `li_tzameret_wang_ncFormulaIPS_equiv_ef`),
     tracks the extension-free sandwich `Frege ≤_p NCFormula-IPS_{𝔽₂} ≤_p EF`, and transfers
     polynomial boundedness (`ncFormulaExtIPS_polyBounded_iff_ef_polyBounded`) and `tauCNF`
     generator hardness (`ncFormulaExtIPS_hardFor_iff_ef_hardFor`).
4. **Complete Five-Tier Algebraic `IPS` Hierarchy Atlas (`Section 4`):**
   - Unites `NS_ℚ, PC_ℚ ⊊_p ROABP-IPS_LIN_ℚ` and `ROABP / ΣΠΣ ⊊_p IPS_LIN_ℚ`
     (Forbes-Shpilka-Tzameret-Wigderson), `TreeRes / DAGRes / PK / Frege ≤_p NCFormula-IPS_{𝔽₂} ≤_p EF`
     and `NCFormula-ExtIPS_{𝔽₂} ≡_p EF ≡_p ER ≡_p SF` (Li-Tzameret-Wang), generator hardness
     invariance, and general commutative `IPS` vs. `VP ≠ VNP` (Grochow-Pitassi) in
     `algebraic_ips_and_ef_grand_atlas`.

## Prior art and references

* Pavel Hrubeš and Iddo Tzameret (2015), *Short proofs for determinant identities*,
  SIAM J. Comput. 44(2):340–383.
* Fu Li, Iddo Tzameret, and Zhengyu Wang (2018), *Non-commutative formulas and their
  applications in propositional proof complexity*, SIAM J. Comput. 47(3):1164–1200.
* Joshua A. Grochow and Toniann Pitassi (2018), *Circuit Complexity, Proof Complexity, and
  Polynomial Identity Testing: The Ideal Proof System*, J. ACM 65(6), Article 37.
* Michael A. Forbes, Amir Shpilka, Iddo Tzameret, and Avi Wigderson (2021), *Proof Complexity
  Lower Bounds from Algebraic Circuit Complexity*, Theory of Computing 17(10):1–88.
* Upstream non-commutative arithmetic ABP/circuit foundations in `cslib-community/cslib-frontier`
  complement the `ZMod 2` proof-complexity translation developed here.
-/

set_option maxHeartbeats 800000

noncomputable section

namespace PNP.LiTzameretWang

open Classical
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.ExtendedAndSubstitutionFrege
open PNP.ExtendedResAndPR
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.IdealProofSystem
open PNP.FunctionalLowerBoundMethodIPS
open PNP.RestrictedVsGeneralIPSSeparations
open PNP.ProofComplexityGenerators hiding PSimulates
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le length_lt_cnfSize pkFregeSystem treeResSystem)
open PNP.PigeonholeTreeResolution (CNF Clause Lit)

/-! ## Section 1: Structural Axiom and Formula Congruence Inside `EF` -/

section ReverseSimHelpers

private lemma formSize_frege_pos_ltw {N : Nat} : ∀ φ : FregeFormula N, 1 ≤ φ.formSize
  | .var _ | .falsum => le_rfl
  | .imp _ _ => by simp [FregeFormula.formSize]; omega

private lemma list_sum_formSize_pos_length {N : Nat} (xs : List (FregeFormula N)) :
    xs.length ≤ (xs.map FregeFormula.formSize).sum := by
  induction xs with
  | nil => simp
  | cons φ rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hpos : 1 ≤ φ.formSize := formSize_frege_pos_ltw φ
      omega

private lemma list_mem_formSize_le_sum {N : Nat} {φ : FregeFormula N}
    {xs : List (FregeFormula N)} (hmem : φ ∈ xs) :
    φ.formSize ≤ (xs.map FregeFormula.formSize).sum := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Nat.le_add_right _ _
      · exact le_trans (ih hrest) (Nat.le_add_left _ _)

private lemma cnf_length_le_cnfSize_ltw {n : Nat} : ∀ cs : CNF n, cs.length ≤ cnfSize cs
  | [] => Nat.zero_le _
  | _ :: tl => by
      simp only [List.length_cons, cnfSize]
      have := cnf_length_le_cnfSize_ltw tl
      omega

private lemma size_litZeroPoly_le {n : Nat} (l : Lit n) :
    (litZeroPoly (ZMod 2) l).size ≤ 4 := by
  cases hsign : l.sign
  · simp [litZeroPoly, hsign, NCFormula.size]
  · simp [litZeroPoly, hsign, NCFormula.sub, NCFormula.size]

private lemma size_listProd_litZeroPoly_le {n : Nat} :
    ∀ ls : List (Lit n),
      (NCFormula.listProd (ls.map (litZeroPoly (ZMod 2)))).size ≤ 5 * ls.length + 1
  | [] => by dsimp only [List.map, NCFormula.listProd, NCFormula.size]; omega
  | [l] => by
      have hl := size_litZeroPoly_le l
      change (litZeroPoly (ZMod 2) l).size ≤ 5 * 1 + 1
      omega
  | l :: a :: rest => by
      have ih := size_listProd_litZeroPoly_le (a :: rest)
      have hl := size_litZeroPoly_le l
      simp only [List.map_cons, NCFormula.listProd, NCFormula.size, List.length_cons] at ih ⊢
      omega

private lemma size_clauseZeroPoly_le {n : Nat} (c : Clause n) :
    (clauseZeroPoly (ZMod 2) c).size ≤ 5 * c.length + 1 :=
  size_listProd_litZeroPoly_le c

private lemma size_fregeFalsityPoly_local {N : Nat} :
    ∀ φ : FregeFormula N, (fregeFalsityPoly (ZMod 2) φ).size ≤ 6 * φ.formSize
  | .var _ => by simp [fregeFalsityPoly, NCFormula.sub, NCFormula.size, FregeFormula.formSize]
  | .falsum => by simp [fregeFalsityPoly, NCFormula.size, FregeFormula.formSize]
  | .imp α β => by
      have h1 := size_fregeFalsityPoly_local α
      have h2 := size_fregeFalsityPoly_local β
      simp only [fregeFalsityPoly, NCFormula.sub, NCFormula.size, FregeFormula.formSize] at h1 h2 ⊢
      omega

private lemma size_extDefAxiomPoly_le {n extCount : Nat}
    (extDefs : List (FregeFormula (n + extCount))) (k : Fin extCount) :
    (extDefAxiomPoly (ZMod 2) extDefs k).size ≤
      6 * (extDefs.getD k.val .falsum).formSize + 7 := by
  have h1 := size_fregeFalsityPoly_local (extDefs.getD k.val .falsum)
  simp only [extDefAxiomPoly, NCFormula.sub, NCFormula.size]
  omega

private lemma size_ncExtIPSZeroSubst_le (N m e k : Nat)
    (idx : Fin (N + m + e + N + k)) :
    (ncExtIPSZeroSubst (ZMod 2) N m e k idx).size ≤ 1 := by
  dsimp only [ncExtIPSZeroSubst]
  split_ifs <;> simp [NCFormula.size]

private lemma size_ncExtIPSAxiomSubst_le {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf)
    (idx : Fin ((n + π.extCount) + cnf.length + π.extCount +
      (n + π.extCount) + π.commPairs.length)) :
    (ncExtIPSAxiomSubst (ZMod 2) cnf π.extDefs π.commPairs idx).size ≤
      6 * π.size + 5 * cnfSize cnf + 10 := by
  let Z := π.size + cnfSize cnf + n + 2
  dsimp only [ncExtIPSAxiomSubst]
  split_ifs with h1 h2 h3 h4
  · simp [NCFormula.size]
  · let ci := idx.val - (n + π.extCount)
    have hci : ci < cnf.length := by dsimp only [ci]; omega
    have hmem : cnf[ci]'hci ∈ cnf := List.getElem_mem hci
    have hcLen : (cnf[ci]'hci).length + 1 ≤ cnfSize cnf := length_lt_cnfSize hmem
    have hcz := size_clauseZeroPoly_le (cnf[ci]'hci)
    dsimp only [ci] at hcz hcLen
    rw [NCFormula.size_mapVars]
    omega
  · let ki : Fin π.extCount := ⟨idx.val - ((n + π.extCount) + cnf.length), by omega⟩
    have hext := size_extDefAxiomPoly_le π.extDefs ki
    have hlt : ki.val < π.extDefs.length := by rw [π.extLen]; exact ki.isLt
    have hmem : π.extDefs.getD ki.val .falsum ∈ π.extDefs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have hfs : (π.extDefs.getD ki.val .falsum).formSize ≤ π.size := by
      have hm := list_mem_formSize_le_sum hmem
      dsimp only [NCFormulaExtIPSProof.size] at *
      omega
    dsimp only [ki] at hext hfs
    omega
  · simp [boolAxiomPoly, NCFormula.sub, NCFormula.size]
  · simp [commAxiomPoly, NCFormula.sub, NCFormula.size]

private lemma varAt_eq_of_lt {N : Nat} (w : Nat) (hw : w < N) :
    varAt (N := N) w = .var ⟨w, hw⟩ := by
  dsimp only [varAt]
  simp only [hw, ↓reduceDIte]

private lemma liftFormula_varAt_lt {n ext : Nat} {v : Fin n} :
    liftFormula ext (.var v : FregeFormula n) = varAt (N := n + ext) v.val := by
  have hv : v.val < n + ext := by omega
  rw [varAt_eq_of_lt v.val hv]
  rfl

private lemma liftExtAdd_var_lt {n e1 e2 : Nat} (v : Fin (n + e1)) :
    liftExtAdd (e2 := e2) (.var v) = varAt (N := n + (e1 + e2)) v.val := by
  have hv : v.val < n + (e1 + e2) := by omega
  simp [liftExtAdd, varAt_eq_of_lt v.val hv]

private lemma formSize_litToFrege_le {n : Nat} (l : Lit n) :
    (litToFrege l).formSize ≤ 3 := by
  cases hsign : l.sign
  · simp [litToFrege, hsign, FregeFormula.neg, FregeFormula.formSize]
  · simp [litToFrege, hsign, FregeFormula.formSize]

private lemma formSize_clauseToFrege_le {n : Nat} :
    ∀ ls : List (Lit n), (clauseToFrege ls).formSize ≤ 6 * ls.length + 1
  | [] => by dsimp only [clauseToFrege, FregeFormula.formSize]; omega
  | l :: ls => by
      have ih := formSize_clauseToFrege_le ls
      have hl := formSize_litToFrege_le l
      simp only [clauseToFrege, FregeFormula.neg, FregeFormula.formSize, List.length_cons] at ih hl ⊢
      omega

private lemma formSize_liftFormula {n ext : Nat} :
    ∀ φ : FregeFormula n, (liftFormula ext φ).formSize = φ.formSize
  | .var _ | .falsum => rfl
  | .imp α β => by
      simp [liftFormula, FregeFormula.formSize, formSize_liftFormula α, formSize_liftFormula β]

private lemma liftFormula_imp {n ext : Nat} (α β : FregeFormula n) :
    liftFormula ext (α.imp β) = (liftFormula ext α).imp (liftFormula ext β) := rfl

private lemma liftFormula_neg {n ext : Nat} (φ : FregeFormula n) :
    liftFormula ext φ.neg = (liftFormula ext φ).neg := rfl

private lemma liftExtAdd_imp {n e1 e2 : Nat} (α β : FregeFormula (n + e1)) :
    liftExtAdd (e2 := e2) (α.imp β) =
      (liftExtAdd (e2 := e2) α).imp (liftExtAdd (e2 := e2) β) := rfl

private lemma liftExtAdd_neg {n e1 e2 : Nat} (φ : FregeFormula (n + e1)) :
    liftExtAdd (e2 := e2) φ.neg = (liftExtAdd (e2 := e2) φ).neg := rfl

private lemma liftExtAdd_falsum {n e1 e2 : Nat} :
    liftExtAdd (n := n) (e1 := e1) (e2 := e2) .falsum = .falsum := rfl

private lemma formSize_liftExtAdd_ltw {n e1 e2 : Nat} (φ : FregeFormula (n + e1)) :
    (liftExtAdd (e2 := e2) φ).formSize = φ.formSize :=
  formSize_liftExtAdd φ

private lemma z2Wire_one_eq {w0 w1 : Nat} : z2Wire w0 w1 (1 : ZMod 2) = w1 := rfl

private lemma z2Wire_zero_eq {w0 w1 : Nat} : z2Wire w0 w1 (0 : ZMod 2) = w0 := rfl

private lemma efLinesSymbolSum_pos_of_ne_nil {N : Nat} {xs : List (FregeFormula N)}
    (hne : xs ≠ []) : 1 ≤ efLinesSymbolSum xs := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton xs φ =>
      rw [efLinesSymbolSum_append_singleton]
      have hpos := formSize_frege_pos_ltw φ
      omega

private lemma cSchemaStep_pos_ltw : 1 ≤ cSchemaStep := by
  let hy : List (FregeFormula 1) := []
  let od : List (FregeFormula (1 + 0)) := []
  let c0 : CircBuilder (1 + 0) := CircBuilder.empty 1
  let b0 : EFBuilder hy (combinedExtDefs od c0) := EFBuilder.empty hy (combinedExtDefs od c0)
  let init := efInitWireCtx od rfl c0 b0
  let ctx0 := init.1
  let r := efWireRefl ctx0 0
  have h1 : r.out.b.steps.length ≤ ctx0.b.steps.length + cSchemaStep := r.stepsBound
  have h0 : ctx0.b.steps.length ≤ 0 := by
    have hinit := init.2.2.1
    simpa [b0, c0, CircBuilder.empty, EFBuilder.empty] using hinit
  have hlt : r.idx < r.out.b.lines.length := r.hasTarget.1
  rw [r.out.b.lines_length] at hlt
  omega

private lemma one_le_cWireSym_ltw : 1 ≤ cWireSym := by
  let hy : List (FregeFormula 1) := []
  let od : List (FregeFormula (1 + 0)) := []
  let c0 : CircBuilder (1 + 0) := CircBuilder.empty 1
  let b0 : EFBuilder hy (combinedExtDefs od c0) := EFBuilder.empty hy (combinedExtDefs od c0)
  let init := efInitWireCtx od rfl c0 b0
  let ctx0 := init.1
  let r := efWireRefl ctx0 0
  have hsym : efLinesSymbolSum r.out.b.lines ≤ efLinesSymbolSum ctx0.b.lines + cWireSym := r.symBound
  have h0 : efLinesSymbolSum ctx0.b.lines ≤ 0 := by
    have hinit := init.2.2.2
    simpa [b0, c0, CircBuilder.empty, EFBuilder.empty, efLinesSymbolSum] using hinit
  have hne : r.out.b.lines ≠ [] := fun h => by
    have hlt := r.hasTarget.1
    rw [h] at hlt
    exact Nat.not_lt_zero _ hlt
  have hpos := efLinesSymbolSum_pos_of_ne_nil hne
  omega

private lemma one_le_cSchemaStep_mul_form : 1 ≤ cSchemaStep * cSchemaForm := by
  have h1 := one_le_cWireSym_ltw
  dsimp only [cWireSym] at h1
  by_contra hlt
  have h0 : cSchemaStep * cSchemaForm = 0 := by omega
  rw [h0, Nat.zero_mul] at h1
  exact absurd h1 (by decide)

private lemma cSchemaStep_le_cRuleStep : cSchemaStep ≤ cRuleStep := by
  dsimp only [cRuleStep]; omega

private lemma cRuleStep_pos : 1 ≤ cRuleStep :=
  le_trans cSchemaStep_pos_ltw cSchemaStep_le_cRuleStep

private lemma cWireSym_le_cRuleSym : cWireSym ≤ cRuleSym := by
  dsimp only [cRuleSym]; omega

private lemma cRuleSym_le_M {M : Nat} (hM : 1 ≤ M) :
    cRuleSym ≤ cRuleSymM (M + 41) := by
  dsimp only [cRuleSym, cRuleSymM, cWireSym]
  have h1 : 41 ≤ M + 41 := by omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

private lemma cRuleSymM_mono {M₁ M₂ : Nat} (h : M₁ ≤ M₂) :
    cRuleSymM M₁ ≤ cRuleSymM M₂ :=
  Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (cSchemaStep * cSchemaForm) h)

private noncomputable def wpToEqv {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    {ctx : WireCtx hyps oldDefs c} {φ : FregeFormula (n + (ext0 + c.gates.length))}
    (wp : WirePushed ctx φ) {S Y : Nat} (hs : wp.stepDelta ≤ S) (hy : wp.symDelta ≤ Y) :
    EqvRes ctx φ S Y :=
  EqvRes.ofWP wp hs hy

private lemma efWirePushHyp_stepDelta {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula n) (hφ : φ ∈ hyps) :
    (efWirePushHyp ctx φ hφ).stepDelta = 1 :=
  rfl

private lemma efWirePushHyp_symDelta {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (φ : FregeFormula n) (hφ : φ ∈ hyps) :
    (efWirePushHyp ctx φ hφ).symDelta = (liftFormula (ext0 + c.gates.length) φ).formSize :=
  rfl

private lemma efWirePushMp_stepDelta {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {iImp iArg : Nat}
    {A B : FregeFormula (n + (ext0 + c.gates.length))}
    (hImp : ctx.b.HasLine iImp (A.imp B)) (hArg : ctx.b.HasLine iArg A) :
    (efWirePushMp ctx hImp hArg).stepDelta = 1 :=
  rfl

private lemma efWirePushMp_symDelta {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {iImp iArg : Nat}
    {A B : FregeFormula (n + (ext0 + c.gates.length))}
    (hImp : ctx.b.HasLine iImp (A.imp B)) (hArg : ctx.b.HasLine iArg A) :
    (efWirePushMp ctx hImp hArg).symDelta = B.formSize := by
  dsimp only [efWirePushMp, EFPushed.toWire, efPushMp, EFPushed.cast, efPushStep, EFStep.formula]
  rw [hImp.2]

private noncomputable def eqvWireRefl {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) (u : Nat) :
    EqvRes ctx (efIff (varAt u) (varAt u)) cRuleStep cRuleSym :=
  wpToEqv (efWireRefl ctx u)
    (by dsimp only [efWireRefl, efFormIffRefl, efWireApply0, efWireApply0M, WirePushed.weaken]
        exact cSchemaStep_le_cRuleStep)
    (by dsimp only [efWireRefl, efFormIffRefl, efWireApply0, efWireApply0M, WirePushed.weaken]
        exact cWireSym_le_cRuleSym)

private noncomputable def eqvWireSymm {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v i : Nat}
    (huv : ctx.b.HasLine i (efIff (varAt u) (varAt v))) :
    EqvRes ctx (efIff (varAt v) (varAt u)) cRuleStep cRuleSym :=
  wpToEqv (efWireSymm ctx huv)
    (by dsimp only [efWireSymm, efFormIffSymm, efWireApply1, efWireApply1M, WirePushed.weaken]
        exact cSchemaStep_le_cRuleStep)
    (by dsimp only [efWireSymm, efFormIffSymm, efWireApply1, efWireApply1M, WirePushed.weaken]
        exact cWireSym_le_cRuleSym)

private noncomputable def eqvWireTrans {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {u v w i1 i2 : Nat}
    (h1 : ctx.b.HasLine i1 (efIff (varAt u) (varAt v)))
    (h2 : ctx.b.HasLine i2 (efIff (varAt v) (varAt w))) :
    EqvRes ctx (efIff (varAt u) (varAt w)) cRuleStep cRuleSym :=
  wpToEqv (efWireTrans ctx h1 h2)
    (by dsimp only [efWireTrans, efFormIffTrans, efWireApply2, efWireApply2M, WirePushed.weaken]
        exact cSchemaStep_le_cRuleStep)
    (by dsimp only [efWireTrans, efFormIffTrans, efWireApply2, efWireApply2M, WirePushed.weaken]
        exact cWireSym_le_cRuleSym)

private noncomputable def unpackWireAnd {N₀ n : Nat} {c : CircBuilder N₀}
    {w0 w1 : Nat} {xWires : Fin n → Nat} {f g : NCFormula (ZMod 2) n} {w : Nat}
    (hw : NCFormulaWireAt c w0 w1 xWires (.mul f g) w) :
    { p : Nat × Nat // NCFormulaWireAt c w0 w1 xWires f p.1 ∧
      NCFormulaWireAt c w0 w1 xWires g p.2 ∧ IsGateAt c w (.and p.1 p.2) } :=
  let wf := Classical.choose hw
  have hw1 := Classical.choose_spec hw
  let wg := Classical.choose hw1
  have hw2 := Classical.choose_spec hw1
  ⟨(wf, wg), hw2⟩

private noncomputable def unpackWireXor {N₀ n : Nat} {c : CircBuilder N₀}
    {w0 w1 : Nat} {xWires : Fin n → Nat} {f g : NCFormula (ZMod 2) n} {w : Nat}
    (hw : NCFormulaWireAt c w0 w1 xWires (.add f g) w) :
    { p : Nat × Nat // NCFormulaWireAt c w0 w1 xWires f p.1 ∧
      NCFormulaWireAt c w0 w1 xWires g p.2 ∧ IsGateAt c w (.xor p.1 p.2) } :=
  let wf := Classical.choose hw
  have hw1 := Classical.choose_spec hw
  let wg := Classical.choose hw1
  have hw2 := Classical.choose_spec hw1
  ⟨(wf, wg), hw2⟩

private noncomputable def efLitZeroWire {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw1 : IsGateAt c w1 .const1)
    {xWires : Fin (n + ext0) → Nat}
    (hxBase : ∀ i : Fin n, xWires (Fin.castAdd ext0 i) = i.val)
    (l : Lit n) {w : Nat}
    (hw : NCFormulaWireAt c w0 w1 xWires
      ((litZeroPoly (ZMod 2) l).mapVars (Fin.castAdd ext0)) w) :
    EqvRes ctx (efIff (varAt w) (liftFormula (ext0 + c.gates.length) (litToFrege l)).neg)
      cRuleStep cRuleSym := by
  cases hsign : l.sign with
  | true =>
      have hl : (litZeroPoly (ZMod 2) l).mapVars (Fin.castAdd ext0) =
          NCFormula.add (.const 1) (.neg (.var (Fin.castAdd ext0 l.var))) := by
        simp [litZeroPoly, hsign, NCFormula.sub, NCFormula.mapVars]
      rw [hl] at hw
      let ⟨⟨wOne, wVar⟩, hwOne, hwVar, hg⟩ := unpackWireXor hw
      have hw1Eq : wOne = w1 := by simpa [NCFormulaWireAt, z2Wire_one_eq] using hwOne
      have hwvEq : wVar = l.var.val := by
        have h1 : wVar = xWires (Fin.castAdd ext0 l.var) := hwVar
        rw [hxBase l.var] at h1
        exact h1
      have hg' : IsGateAt c w (.xor w1 l.var.val) := by rwa [← hw1Eq, ← hwvEq]
      have hLit : liftFormula (ext0 + c.gates.length) (litToFrege l) =
          varAt (N := n + (ext0 + c.gates.length)) l.var.val := by
        simp [litToFrege, hsign, liftFormula_varAt_lt]
      let r0 : EqvRes ctx (efIff (varAt w) (varAt (N := n + (ext0 + c.gates.length)) l.var.val).neg)
          cRuleStep cRuleSym :=
        wpToEqv (efWireXorOneNot ctx gw1 hg')
          (by dsimp only [efWireXorOneNot, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [efWireXorOneNot, WirePushed.weaken]; exact le_rfl)
      exact r0.cast (by rw [hLit])
  | false =>
      have hl : (litZeroPoly (ZMod 2) l).mapVars (Fin.castAdd ext0) =
          NCFormula.var (Fin.castAdd ext0 l.var) := by
        simp [litZeroPoly, hsign, NCFormula.mapVars]
      rw [hl] at hw
      have hwEq : w = l.var.val := by
        have h1 : w = xWires (Fin.castAdd ext0 l.var) := hw
        rw [hxBase l.var] at h1
        exact h1
      have hLit : liftFormula (ext0 + c.gates.length) (litToFrege l) =
          (varAt (N := n + (ext0 + c.gates.length)) l.var.val).neg := by
        simp [litToFrege, hsign, liftFormula_neg, liftFormula_varAt_lt]
      let r0 : EqvRes ctx
          (efIff (varAt (N := n + (ext0 + c.gates.length)) l.var.val)
            (varAt (N := n + (ext0 + c.gates.length)) l.var.val).neg.neg)
          cRuleStep cRuleSym :=
        wpToEqv
          (efWireDoubleNeg ctx (varAt (N := n + (ext0 + c.gates.length)) l.var.val)
            1 le_rfl (by simp))
          (by dsimp only [efWireDoubleNeg, efWireApply0M, WirePushed.weaken]
              exact cSchemaStep_le_cRuleStep)
          (by dsimp only [efWireDoubleNeg, efWireApply0M, WirePushed.weaken]
              have h1 : cSchemaStep * cSchemaForm * 1 ≤ cWireSym := by
                dsimp only [cWireSym]; exact Nat.mul_le_mul_left _ (by decide)
              exact le_trans h1 cWireSym_le_cRuleSym)
      exact r0.cast (by rw [hwEq, hLit])

private noncomputable def efClauseListImpWire {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw1 : IsGateAt c w1 .const1)
    {xWires : Fin (n + ext0) → Nat}
    (hxBase : ∀ i : Fin n, xWires (Fin.castAdd ext0 i) = i.val)
    (M : Nat) (hM : 1 ≤ M) :
    ∀ (ls : List (Lit n)) {w : Nat},
      (clauseToFrege ls).formSize ≤ M →
      NCFormulaWireAt c w0 w1 xWires
        ((NCFormula.listProd (ls.map (litZeroPoly (ZMod 2)))).mapVars (Fin.castAdd ext0)) w →
      EqvRes ctx
        ((liftFormula (ext0 + c.gates.length) (clauseToFrege ls)).imp (efIff (varAt w) .falsum))
        ((2 * ls.length + 1) * cRuleStep) ((2 * ls.length + 1) * cRuleSymM (M + 41))
  | [], w, _, hw =>
      let hw1 : w = w1 := by
        simpa [NCFormula.listProd, NCFormula.mapVars, NCFormulaWireAt, z2Wire_one_eq] using hw
      let r0 : EqvRes ctx ((.falsum : FregeFormula (n + (ext0 + c.gates.length))).imp
          (efIff (varAt w1) .falsum)) cRuleStep cRuleSym :=
        wpToEqv (efWireClauseNilImp ctx gw1)
          (by dsimp only [efWireClauseNilImp, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [efWireClauseNilImp, WirePushed.weaken]; exact le_rfl)
      (r0.cast (by rw [hw1]; rfl)).widen
        (by simp)
        (by simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.one_mul]; exact cRuleSym_le_M hM)
  | [l], w, hSz, hw =>
      have hwL : NCFormulaWireAt c w0 w1 xWires
          ((litZeroPoly (ZMod 2) l).mapVars (Fin.castAdd ext0)) w := by
        simpa [NCFormula.listProd, NCFormula.mapVars] using hw
      let rLit := efLitZeroWire ctx gw1 hxBase l hwL
      let lF := liftFormula (ext0 + c.gates.length) (litToFrege l)
      have hlF : lF.formSize ≤ M := by
        have h1 : (litToFrege l).formSize ≤ (clauseToFrege [l]).formSize := by
          dsimp only [clauseToFrege, FregeFormula.neg, FregeFormula.formSize]; omega
        rw [← formSize_liftFormula (ext := ext0 + c.gates.length) (litToFrege l)] at h1
        exact le_trans h1 hSz
      let rSin : EqvRes rLit.w.out ((lF.neg.imp .falsum).imp (efIff (varAt w) .falsum))
          cRuleStep (cRuleSymM M) :=
        wpToEqv (efWireClauseSingletonImp rLit.w.out lF rLit.w.hasTarget M hM hlF)
          (by dsimp only [efWireClauseSingletonImp, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [efWireClauseSingletonImp, WirePushed.weaken]; exact le_rfl)
      let rBind := rLit.bind rSin
      (rBind.cast rfl).widen
        (by simp only [List.length_singleton]; omega)
        (by
          simp only [List.length_singleton]
          calc cRuleSym + cRuleSymM M ≤ cRuleSymM (M + 41) + cRuleSymM (M + 41) :=
                Nat.add_le_add (cRuleSym_le_M hM) (cRuleSymM_mono (by omega))
            _ ≤ (2 * 1 + 1) * cRuleSymM (M + 41) := by omega)
  | l :: a :: rest, w, hSz, hw => by
      have hwMul : NCFormulaWireAt c w0 w1 xWires
          (NCFormula.mul ((litZeroPoly (ZMod 2) l).mapVars (Fin.castAdd ext0))
            ((NCFormula.listProd ((a :: rest).map (litZeroPoly (ZMod 2)))).mapVars
              (Fin.castAdd ext0))) w := by
        simpa [NCFormula.listProd, NCFormula.mapVars] using hw
      let ⟨⟨wLit, wRest⟩, hwLit, hwRest, hg⟩ := unpackWireAnd hwMul
      let rLit := efLitZeroWire ctx gw1 hxBase l hwLit
      have hRestSz : (clauseToFrege (a :: rest)).formSize ≤ M := by
        have h1 : (clauseToFrege (a :: rest)).formSize ≤
            (clauseToFrege (l :: a :: rest)).formSize := by
          dsimp only [clauseToFrege, FregeFormula.formSize]; omega
        exact le_trans h1 hSz
      let rRest := efClauseListImpWire rLit.w.out gw1 hxBase M hM (a :: rest) hRestSz hwRest
      let lF := liftFormula (ext0 + c.gates.length) (litToFrege l)
      let cF := liftFormula (ext0 + c.gates.length) (clauseToFrege (a :: rest))
      have hlF : lF.formSize ≤ M := by
        have h1 : (litToFrege l).formSize ≤ (clauseToFrege (l :: a :: rest)).formSize := by
          dsimp only [clauseToFrege, FregeFormula.neg, FregeFormula.formSize]; omega
        rw [← formSize_liftFormula (ext := ext0 + c.gates.length) (litToFrege l)] at h1
        exact le_trans h1 hSz
      have hcF : cF.formSize ≤ M := by
        rw [formSize_liftFormula]
        exact hRestSz
      let rCons : EqvRes rRest.w.out ((lF.neg.imp cF).imp (efIff (varAt w) .falsum))
          cRuleStep (cRuleSymM M) :=
        wpToEqv
          (efWireClauseConsImp rRest.w.out hg lF cF (rRest.w.preserve rLit.w.hasTarget)
            rRest.w.hasTarget M hM hlF hcF)
          (by dsimp only [efWireClauseConsImp, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [efWireClauseConsImp, WirePushed.weaken]; exact le_rfl)
      let rBind := rLit.bind (rRest.bind rCons)
      refine (rBind.cast rfl).widen ?_ ?_
      · simp only [List.length_cons]
        have hsum : cRuleStep + ((2 * (rest.length + 1) + 1) * cRuleStep + cRuleStep) =
            (2 * (rest.length + 1 + 1) + 1) * cRuleStep := by ring
        exact le_of_eq hsum
      · simp only [List.length_cons]
        have h1 : cRuleSym ≤ cRuleSymM (M + 41) := cRuleSym_le_M hM
        have h2 : cRuleSymM M ≤ cRuleSymM (M + 41) := cRuleSymM_mono (by omega)
        calc cRuleSym + ((2 * (rest.length + 1) + 1) * cRuleSymM (M + 41) + cRuleSymM M)
            ≤ cRuleSymM (M + 41) + ((2 * (rest.length + 1) + 1) * cRuleSymM (M + 41) +
                cRuleSymM (M + 41)) :=
              Nat.add_le_add h1 (Nat.add_le_add_left h2 _)
          _ = (2 * (rest.length + 1 + 1) + 1) * cRuleSymM (M + 41) := by ring

private lemma le_cRuleSymM_of_le {a M : Nat} (h : a ≤ M) : a ≤ cRuleSymM M := by
  dsimp only [cRuleSymM]
  have hc1 := one_le_cSchemaStep_mul_form
  calc a ≤ M := h
    _ = 1 * (1 * M) := by ring
    _ ≤ 16 * ((cSchemaStep * cSchemaForm) * M) :=
        Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right M hc1)
    _ = 16 * (cSchemaStep * cSchemaForm * M) := by ring

private noncomputable def efClauseZeroLeafWire {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {xWires : Fin (n + ext0) → Nat}
    (hxBase : ∀ i : Fin n, xWires (Fin.castAdd ext0 i) = i.val)
    (cl : Clause n) (hcl : clauseToFrege cl ∈ hyps) {wR : Nat}
    (hwR : NCFormulaWireAt c w0 w1 xWires
      ((clauseZeroPoly (ZMod 2) cl).mapVars (Fin.castAdd ext0)) wR) :
    EqvRes ctx (efIff (varAt w0) (varAt wR))
      ((2 * cl.length + 4) * cRuleStep)
      ((2 * cl.length + 4) * cRuleSymM (6 * cl.length + 42)) :=
  let M := 6 * cl.length + 1
  have hM : 1 ≤ M := by omega
  have hw' : NCFormulaWireAt c w0 w1 xWires
      ((NCFormula.listProd (cl.map (litZeroPoly (ZMod 2)))).mapVars (Fin.castAdd ext0)) wR := hwR
  let rImp := efClauseListImpWire ctx gw1 hxBase M hM cl (formSize_clauseToFrege_le cl) hw'
  let rHyp0 := efWirePushHyp rImp.w.out (clauseToFrege cl) hcl
  have hHypSym : rHyp0.symDelta ≤ cRuleSymM (6 * cl.length + 42) := by
    rw [efWirePushHyp_symDelta]
    have hfs : (liftFormula (ext0 + c.gates.length) (clauseToFrege cl)).formSize ≤ M := by
      rw [formSize_liftFormula]; exact formSize_clauseToFrege_le cl
    exact le_cRuleSymM_of_le (by dsimp only [M] at hfs; omega)
  let rHyp : EqvRes rImp.w.out (liftFormula (ext0 + c.gates.length) (clauseToFrege cl))
      cRuleStep (cRuleSymM (6 * cl.length + 42)) :=
    wpToEqv rHyp0
      (by rw [efWirePushHyp_stepDelta]; exact cRuleStep_pos)
      hHypSym
  let rMp0 := efWirePushMp rHyp.w.out (rHyp.w.preserve rImp.w.hasTarget) rHyp.w.hasTarget
  have hMpSym : rMp0.symDelta ≤ cRuleSymM (6 * cl.length + 42) := by
    rw [efWirePushMp_symDelta]
    have hs1 : (efIff (varAt (N := n + (ext0 + c.gates.length)) wR) .falsum).formSize = 11 := by
      simp [formSize_efIff]
    exact le_cRuleSymM_of_le (by omega)
  let rMp : EqvRes rHyp.w.out (efIff (varAt wR) .falsum)
      cRuleStep (cRuleSymM (6 * cl.length + 42)) :=
    wpToEqv rMp0
      (by rw [efWirePushMp_stepDelta]; exact cRuleStep_pos)
      hMpSym
  let rU0 := efUnfoldGate rMp.w.out gw0
  let rSym := efFormIffSymm rU0.out (rU0.preserve rMp.w.hasTarget) (by simp) (by simp)
  let rTr := efFormIffTrans rSym.out (rSym.preserve rU0.hasTarget) rSym.hasTarget
    (by simp) (by simp) (by simp)
  let rBridge : EqvRes rMp.w.out (efIff (varAt w0) (varAt wR)) cRuleStep cRuleSym :=
    wpToEqv (rU0.bind (rSym.bind rTr))
      (by
        have h1 : (rU0.bind (rSym.bind rTr)).stepDelta = 0 + (cSchemaStep + cSchemaStep) := rfl
        rw [h1]
        dsimp only [cRuleStep]
        omega)
      (by
        have h1 : (rU0.bind (rSym.bind rTr)).symDelta = 0 + (cWireSym + cWireSym) := rfl
        rw [h1]
        dsimp only [cRuleSym]
        omega)
  let rAll := rImp.bind (rHyp.bind (rMp.bind rBridge))
  rAll.widen
    (by
      have hsum : (2 * cl.length + 1) * cRuleStep + (cRuleStep + (cRuleStep + cRuleStep)) =
          (2 * cl.length + 4) * cRuleStep := by ring
      exact le_of_eq hsum)
    (by
      have h1 : cRuleSym ≤ cRuleSymM (6 * cl.length + 42) := cRuleSym_le_M hM
      have hM' : M + 41 = 6 * cl.length + 42 := rfl
      rw [hM']
      calc (2 * cl.length + 1) * cRuleSymM (6 * cl.length + 42) +
            (cRuleSymM (6 * cl.length + 42) +
              (cRuleSymM (6 * cl.length + 42) + cRuleSym))
          ≤ (2 * cl.length + 1) * cRuleSymM (6 * cl.length + 42) +
              (cRuleSymM (6 * cl.length + 42) +
                (cRuleSymM (6 * cl.length + 42) + cRuleSymM (6 * cl.length + 42))) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h1 _) _) _
        _ = (2 * cl.length + 4) * cRuleSymM (6 * cl.length + 42) := by ring)

private noncomputable def efFregeFalsityWire {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw1 : IsGateAt c w1 .const1)
    {xWires : Fin (n + ext0) → Nat}
    (hxId : ∀ i : Fin (n + ext0), xWires i = i.val)
    (M : Nat) (hM : 1 ≤ M) :
    ∀ (φ : FregeFormula (n + ext0)) {w : Nat},
      φ.formSize + 10 ≤ M →
      NCFormulaWireAt c w0 w1 xWires (fregeFalsityPoly (ZMod 2) φ) w →
      EqvRes ctx (efIff (varAt w) (liftExtAdd φ).neg)
        (φ.formSize * (2 * cRuleStep))
        (φ.formSize * (2 * cRuleSymM (M + 41)))
  | .var v, w, _, hw => by
      have hw' : NCFormulaWireAt c w0 w1 xWires (NCFormula.add (.const 1) (.neg (.var v))) w := hw
      let ⟨⟨wOne, wVar⟩, hwOne, hwVar, hg⟩ := unpackWireXor hw'
      have hw1Eq : wOne = w1 := by simpa [NCFormulaWireAt, z2Wire_one_eq] using hwOne
      have hwvEq : wVar = v.val := by
        have h1 : wVar = xWires v := hwVar
        rw [hxId v] at h1
        exact h1
      have hg' : IsGateAt c w (.xor w1 v.val) := by rwa [← hw1Eq, ← hwvEq]
      let r0 : EqvRes ctx (efIff (varAt w) (varAt (N := n + (ext0 + c.gates.length)) v.val).neg)
          cRuleStep cRuleSym :=
        wpToEqv (efWireXorOneNot ctx gw1 hg')
          (by dsimp only [efWireXorOneNot, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [efWireXorOneNot, WirePushed.weaken]; exact le_rfl)
      exact (r0.cast (by rw [liftExtAdd_var_lt v])).widen
        (by simp [FregeFormula.formSize]; omega)
        (by
          simp only [FregeFormula.formSize, Nat.one_mul]
          exact le_trans (cRuleSym_le_M hM) (by omega))
  | .falsum, w, _, hw => by
      have hw1Eq : w = w1 := by simpa [fregeFalsityPoly, NCFormulaWireAt, z2Wire_one_eq] using hw
      let r0 : EqvRes ctx (efIff (varAt w1) FregeFormula.falsum.neg) cRuleStep cRuleSym :=
        wpToEqv (efWireTopIffNotBot ctx gw1)
          (by dsimp only [efWireTopIffNotBot, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [efWireTopIffNotBot, WirePushed.weaken]; exact le_rfl)
      exact (r0.cast (by rw [hw1Eq, liftExtAdd_falsum])).widen
        (by simp [FregeFormula.formSize]; omega)
        (by
          simp only [FregeFormula.formSize, Nat.one_mul]
          exact le_trans (cRuleSym_le_M hM) (by omega))
  | .imp α β, w, hSz, hw => by
      have hw' : NCFormulaWireAt c w0 w1 xWires
          (NCFormula.mul (NCFormula.add (.const 1) (.neg (fregeFalsityPoly (ZMod 2) α)))
            (fregeFalsityPoly (ZMod 2) β)) w := hw
      let ⟨⟨wNotA, wB⟩, hwNotA, hwB, hgMul⟩ := unpackWireAnd hw'
      let ⟨⟨wOne, wA⟩, hwOne, hwA, hgNot⟩ := unpackWireXor hwNotA
      have hw1Eq : wOne = w1 := by simpa [NCFormulaWireAt, z2Wire_one_eq] using hwOne
      have hgNot' : IsGateAt c wNotA (.xor w1 wA) := by rwa [← hw1Eq]
      have hαSz : α.formSize + 10 ≤ M := by
        simp [FregeFormula.formSize] at hSz; omega
      have hβSz : β.formSize + 10 ≤ M := by
        simp [FregeFormula.formSize] at hSz; omega
      let rA := efFregeFalsityWire ctx gw1 hxId M hM α hαSz hwA
      let rB := efFregeFalsityWire rA.w.out gw1 hxId M hM β hβSz hwB
      let αL := liftExtAdd (e2 := c.gates.length) α
      let βL := liftExtAdd (e2 := c.gates.length) β
      have hαL : αL.formSize ≤ M := by rw [formSize_liftExtAdd_ltw]; omega
      have hβL : βL.formSize ≤ M := by rw [formSize_liftExtAdd_ltw]; omega
      have hImpL : (αL.imp βL).neg.formSize ≤ M := by
        have h1 : (αL.imp βL).neg.formSize = 1 + (1 + α.formSize + β.formSize) + 1 := by
          simp only [FregeFormula.neg, FregeFormula.formSize, αL, βL, formSize_liftExtAdd_ltw]
        have h2 : (α.imp β).formSize = 1 + α.formSize + β.formSize := rfl
        omega
      let wpImp := efWireImpFalsity rB.w.out gw1 hgNot' hgMul αL βL
        (rB.w.preserve rA.w.hasTarget) rB.w.hasTarget M hM hαL hβL hImpL
      let rImp : EqvRes rB.w.out (efIff (varAt w) (αL.imp βL).neg)
          (2 * cRuleStep) (2 * cRuleSymM (M + 41)) :=
        wpToEqv wpImp
          (by dsimp only [wpImp, efWireImpFalsity, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [wpImp, efWireImpFalsity, WirePushed.weaken]; exact le_rfl)
      let rAll := rA.bind (rB.bind rImp)
      refine (rAll.cast rfl).widen ?_ ?_
      · simp only [FregeFormula.formSize]
        have hsum : α.formSize * (2 * cRuleStep) + (β.formSize * (2 * cRuleStep) + 2 * cRuleStep) =
            (1 + α.formSize + β.formSize) * (2 * cRuleStep) := by ring
        exact le_of_eq hsum
      · simp only [FregeFormula.formSize]
        have hsum : α.formSize * (2 * cRuleSymM (M + 41)) +
              (β.formSize * (2 * cRuleSymM (M + 41)) + 2 * cRuleSymM (M + 41)) =
            (1 + α.formSize + β.formSize) * (2 * cRuleSymM (M + 41)) := by ring
        exact le_of_eq hsum

private noncomputable def efExtDefLeafWire {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} (hLen : oldDefs.length = ext0)
    {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {xWires : Fin (n + ext0) → Nat}
    (hxId : ∀ i : Fin (n + ext0), xWires i = i.val)
    (k : Fin ext0) {wR : Nat}
    (hwR : NCFormulaWireAt c w0 w1 xWires (extDefAxiomPoly (ZMod 2) oldDefs k) wR) :
    EqvRes ctx (efIff (varAt w0) (varAt wR))
      (((oldDefs[k.val]'(by omega)).formSize + 3) * (2 * cRuleStep))
      (((oldDefs[k.val]'(by omega)).formSize + 3) *
        (2 * cRuleSymM (((oldDefs[k.val]'(by omega)).formSize + 10) + 41))) := by
  let φ := oldDefs[k.val]'(by omega)
  let M := φ.formSize + 10
  have hM : 1 ≤ M := by omega
  have hget : oldDefs.getD k.val .falsum = φ := by
    simp [φ, List.getD_eq_getElem?_getD, show k.val < oldDefs.length by omega]
  have hw' : NCFormulaWireAt c w0 w1 xWires
      (NCFormula.add (NCFormula.add (.const 1) (.neg (.var ⟨n + k.val, by omega⟩)))
        (.neg (fregeFalsityPoly (ZMod 2) φ))) wR := by
    simpa only [extDefAxiomPoly, NCFormula.sub, hget] using hwR
  let ⟨⟨wNot, wF⟩, hwNot, hwF, hgOut⟩ := unpackWireXor hw'
  let ⟨⟨wOne, wExt⟩, hwOne, hwExt, hgNot⟩ := unpackWireXor hwNot
  have hw1Eq : wOne = w1 := by simpa [NCFormulaWireAt, z2Wire_one_eq] using hwOne
  have hwExtEq : wExt = n + k.val := by
    have h1 : wExt = xWires ⟨n + k.val, by omega⟩ := hwExt
    rw [hxId ⟨n + k.val, by omega⟩] at h1
    exact h1
  have hgNot' : IsGateAt c wNot (.xor w1 (n + k.val)) := by rwa [← hw1Eq, ← hwExtEq]
  let rF := efFregeFalsityWire ctx gw1 hxId M hM φ le_rfl hwF
  let rExt : EqvRes rF.w.out (efIff (varAt (n + k.val)) (liftExtAdd φ))
      cRuleStep (cRuleSymM (φ.formSize + 5)) :=
    wpToEqv (efWireExtIff hLen rF.w.out k.val k.isLt)
      (by dsimp only [efWireExtIff, WirePushed.weaken]; exact le_rfl)
      (by
        dsimp only [efWireExtIff, WirePushed.weaken]
        rw [formSize_liftExtAdd_ltw])
  let φL := liftExtAdd (e2 := c.gates.length) φ
  have hφL : φL.formSize ≤ M := by
    rw [formSize_liftExtAdd_ltw]
    dsimp only [M]
    omega
  let rCan : EqvRes rExt.w.out (efIff (varAt wR) (varAt w0))
      (2 * cRuleStep) (2 * cRuleSymM (M + 41)) :=
    wpToEqv
      (efWireExtZeroCancel rExt.w.out gw0 gw1 hgNot' hgOut φL
        rExt.w.hasTarget (rExt.w.preserve rF.w.hasTarget) M hM hφL)
      (by dsimp only [efWireExtZeroCancel, WirePushed.weaken]; exact le_rfl)
      (by dsimp only [efWireExtZeroCancel, WirePushed.weaken]; exact le_rfl)
  let rSym := eqvWireSymm rCan.w.out rCan.w.hasTarget
  let rAll := rF.bind (rExt.bind (rCan.bind rSym))
  refine rAll.widen ?_ ?_
  · dsimp only [φ]
    have hsum : φ.formSize * (2 * cRuleStep) + (cRuleStep + (2 * cRuleStep + cRuleStep)) ≤
        (φ.formSize + 3) * (2 * cRuleStep) := by
      have heq1 : (φ.formSize + 3) * (2 * cRuleStep) =
          φ.formSize * (2 * cRuleStep) + 6 * cRuleStep := by ring
      rw [heq1]
      omega
    exact hsum
  · dsimp only [φ, M]
    have hc1 : cRuleSymM (φ.formSize + 5) ≤ cRuleSymM ((φ.formSize + 10) + 41) :=
      cRuleSymM_mono (by omega)
    have hc2 : cRuleSym ≤ cRuleSymM ((φ.formSize + 10) + 41) := cRuleSym_le_M hM
    calc φ.formSize * (2 * cRuleSymM (φ.formSize + 10 + 41)) +
          (cRuleSymM (φ.formSize + 5) + (2 * cRuleSymM (φ.formSize + 10 + 41) + cRuleSym))
        ≤ φ.formSize * (2 * cRuleSymM (φ.formSize + 10 + 41)) +
            (cRuleSymM (φ.formSize + 10 + 41) +
              (2 * cRuleSymM (φ.formSize + 10 + 41) + cRuleSymM (φ.formSize + 10 + 41))) := by
          exact Nat.add_le_add_left (Nat.add_le_add hc1 (Nat.add_le_add_left hc2 _)) _
      _ ≤ (φ.formSize + 3) * (2 * cRuleSymM (φ.formSize + 10 + 41)) := by
          have heq1 : (φ.formSize + 3) * (2 * cRuleSymM (φ.formSize + 10 + 41)) =
              φ.formSize * (2 * cRuleSymM (φ.formSize + 10 + 41)) +
                6 * cRuleSymM (φ.formSize + 10 + 41) := by ring
          rw [heq1]
          omega

private noncomputable def efBoolLeafWire {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {xWires : Fin (n + ext0) → Nat} (i : Fin (n + ext0)) {wR : Nat}
    (hwR : NCFormulaWireAt c w0 w1 xWires (boolAxiomPoly i) wR) :
    EqvRes ctx (efIff (varAt w0) (varAt wR)) (2 * cRuleStep) (2 * cRuleSym) := by
  have hw' : NCFormulaWireAt c w0 w1 xWires
      (NCFormula.add (NCFormula.mul (.var i) (.var i)) (.neg (.var i))) wR := hwR
  let ⟨⟨waa, wa⟩, hwaa, hwa, gw⟩ := unpackWireXor hw'
  let ⟨⟨wa1, wa2⟩, hwa1, hwa2, gaa⟩ := unpackWireAnd hwaa
  have h1 : wa1 = xWires i := hwa1
  have h2 : wa2 = xWires i := hwa2
  have h3 : wa = xWires i := hwa
  have gaa' : IsGateAt c waa (.and (xWires i) (xWires i)) := by simpa [h1, h2] using gaa
  have gw' : IsGateAt c wR (.xor waa (xWires i)) := by simpa [h3] using gw
  let rZ : EqvRes ctx (efIff (varAt wR) (varAt w0)) cRuleStep cRuleSym :=
    wpToEqv (efWireBoolZero ctx gw0 gaa' gw')
      (by dsimp only [efWireBoolZero, WirePushed.weaken]; exact le_rfl)
      (by dsimp only [efWireBoolZero, WirePushed.weaken]; exact le_rfl)
  let rSym := eqvWireSymm rZ.w.out rZ.w.hasTarget
  exact (rZ.bind rSym).widen (by omega) (by omega)

private noncomputable def efCommLeafWire {n ext0 : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + ext0))} {c : CircBuilder (n + ext0)}
    (ctx : WireCtx hyps oldDefs c) {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0)
    {xWires : Fin (n + ext0) → Nat} (a b : Fin (n + ext0)) {wR : Nat}
    (hwR : NCFormulaWireAt c w0 w1 xWires (commAxiomPoly a b) wR) :
    EqvRes ctx (efIff (varAt w0) (varAt wR)) (2 * cRuleStep) (2 * cRuleSym) := by
  have hw' : NCFormulaWireAt c w0 w1 xWires
      (NCFormula.add (NCFormula.mul (.var a) (.var b))
        (.neg (NCFormula.mul (.var b) (.var a)))) wR := hwR
  let ⟨⟨wab, wba⟩, hwab, hwba, gw⟩ := unpackWireXor hw'
  let ⟨⟨wa1, wb1⟩, hwa1, hwb1, gab⟩ := unpackWireAnd hwab
  let ⟨⟨wb2, wa2⟩, hwb2, hwa2, gba⟩ := unpackWireAnd hwba
  have ha1 : wa1 = xWires a := hwa1
  have hb1 : wb1 = xWires b := hwb1
  have hb2 : wb2 = xWires b := hwb2
  have ha2 : wa2 = xWires a := hwa2
  have gab' : IsGateAt c wab (.and (xWires a) (xWires b)) := by simpa [ha1, hb1] using gab
  have gba' : IsGateAt c wba (.and (xWires b) (xWires a)) := by simpa [hb2, ha2] using gba
  let rZ : EqvRes ctx (efIff (varAt wR) (varAt w0)) cRuleStep cRuleSym :=
    wpToEqv (efWireCommZero ctx gw0 gab' gba' gw)
      (by dsimp only [efWireCommZero, WirePushed.weaken]; exact le_rfl)
      (by dsimp only [efWireCommZero, WirePushed.weaken]; exact le_rfl)
  let rSym := eqvWireSymm rZ.w.out rZ.w.hasTarget
  exact (rZ.bind rSym).widen (by omega) (by omega)

private noncomputable def efAxiomSubstVarLeaf {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf)
    {c : CircBuilder (n + π.extCount)}
    (ctx : WireCtx (cnf.map clauseToFrege) π.extDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {xWires : Fin (n + π.extCount) → Nat}
    (hxId : ∀ i : Fin (n + π.extCount), xWires i = i.val)
    (idx : Fin ((n + π.extCount) + cnf.length + π.extCount +
      (n + π.extCount) + π.commPairs.length))
    {wL wR : Nat}
    (hwL : NCFormulaWireAt c w0 w1 xWires
      (ncExtIPSZeroSubst (ZMod 2) (n + π.extCount) cnf.length π.extCount π.commPairs.length idx) wL)
    (hwR : NCFormulaWireAt c w0 w1 xWires
      (ncExtIPSAxiomSubst (ZMod 2) cnf π.extDefs π.commPairs idx) wR) :
    EqvRes ctx (efIff (varAt wL) (varAt wR))
      (10 * (π.size + cnfSize cnf + n + 2) * cRuleStep)
      (10 * (π.size + cnfSize cnf + n + 2) * cRuleSymM (52 * (π.size + cnfSize cnf + n + 2))) := by
  let Z := π.size + cnfSize cnf + n + 2
  have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
  have hMpos : 1 ≤ 11 * Z := by omega
  have hStepSmall : 2 * cRuleStep ≤ 10 * Z * cRuleStep :=
    Nat.mul_le_mul_right _ (by omega)
  have hSymSmall : 2 * cRuleSym ≤ 10 * Z * cRuleSymM (52 * Z) := by
    have h1 : cRuleSym ≤ cRuleSymM (52 * Z) := by
      have h2 := cRuleSym_le_M hMpos
      exact le_trans h2 (cRuleSymM_mono (by omega))
    calc 2 * cRuleSym ≤ 2 * cRuleSymM (52 * Z) := Nat.mul_le_mul_left 2 h1
      _ ≤ (10 * Z) * cRuleSymM (52 * Z) := Nat.mul_le_mul_right _ (by omega)
  let N := n + π.extCount
  by_cases h1 : idx.val < N
  · have hwL' : wL = xWires ⟨idx.val, h1⟩ := by
      simpa [ncExtIPSZeroSubst, N, h1, NCFormulaWireAt] using hwL
    have hwR' : wR = xWires ⟨idx.val, h1⟩ := by
      simpa [ncExtIPSAxiomSubst, N, h1, NCFormulaWireAt] using hwR
    let r0 := (eqvWireRefl ctx wL).cast
      (show efIff (varAt wL) (varAt wL) = efIff (varAt wL) (varAt wR) by rw [hwL', hwR'])
    exact r0.widen
      (le_trans (Nat.le_mul_of_pos_left _ (by decide)) hStepSmall)
      (le_trans (Nat.le_mul_of_pos_left _ (by decide)) hSymSmall)
  · have hwL0 : wL = w0 := by
      simpa [ncExtIPSZeroSubst, N, h1, NCFormulaWireAt, z2Wire_zero_eq] using hwL
    have hxBase : ∀ i : Fin n, xWires (Fin.castAdd π.extCount i) = i.val := fun i => hxId _
    by_cases h2 : idx.val < N + cnf.length
    · have hwR' : NCFormulaWireAt c w0 w1 xWires
          ((clauseZeroPoly (ZMod 2) (cnf[idx.val - N]'(by omega))).mapVars
            (Fin.castAdd π.extCount)) wR := by
        simpa [ncExtIPSAxiomSubst, N, h1, h2] using hwR
      let cl := cnf[idx.val - N]'(by omega)
      have hcl : clauseToFrege cl ∈ cnf.map clauseToFrege :=
        List.mem_map_of_mem (List.getElem_mem _)
      have hclLen : cl.length + 1 ≤ cnfSize cnf := length_lt_cnfSize (List.getElem_mem _)
      let r0 := efClauseZeroLeafWire ctx gw0 gw1 hxBase cl hcl hwR'
      refine (r0.cast (by rw [hwL0])).widen ?_ ?_
      · exact Nat.mul_le_mul_right cRuleStep (by omega)
      · exact Nat.mul_le_mul (by omega) (cRuleSymM_mono (by omega))
    · by_cases h3 : idx.val < N + cnf.length + π.extCount
      · let ki : Fin π.extCount := ⟨idx.val - (N + cnf.length), by omega⟩
        have hwR' : NCFormulaWireAt c w0 w1 xWires (extDefAxiomPoly (ZMod 2) π.extDefs ki) wR := by
          simpa [ncExtIPSAxiomSubst, N, h1, h2, h3, ki] using hwR
        have hlt : ki.val < π.extDefs.length := by rw [π.extLen]; exact ki.isLt
        let φ := π.extDefs[ki.val]'hlt
        have hφ : φ.formSize ≤ π.size := by
          have hm : φ.formSize ≤ (π.extDefs.map FregeFormula.formSize).sum :=
            list_mem_formSize_le_sum (List.getElem_mem hlt)
          dsimp only [NCFormulaExtIPSProof.size]
          omega
        let r0 := efExtDefLeafWire π.extLen ctx gw0 gw1 hxId ki hwR'
        refine (r0.cast (by rw [hwL0])).widen ?_ ?_
        · have hS1 : (φ.formSize + 3) * 2 ≤ 10 * (π.size + cnfSize cnf + n + 2) := by
            dsimp only [Z] at hZ2; omega
          calc ((π.extDefs[ki.val]'(by omega)).formSize + 3) * (2 * cRuleStep)
              = (φ.formSize + 3) * 2 * cRuleStep := by dsimp only [φ]; ring
            _ ≤ (10 * (π.size + cnfSize cnf + n + 2)) * cRuleStep :=
                Nat.mul_le_mul_right cRuleStep hS1
        · have hS1 : (φ.formSize + 3) * 2 ≤ 10 * (π.size + cnfSize cnf + n + 2) := by
            dsimp only [Z] at hZ2; omega
          have hS2 : φ.formSize + 10 + 41 ≤ 52 * (π.size + cnfSize cnf + n + 2) := by
            dsimp only [Z] at hZ2; omega
          calc ((π.extDefs[ki.val]'(by omega)).formSize + 3) *
                (2 * cRuleSymM ((π.extDefs[ki.val]'(by omega)).formSize + 10 + 41))
              = ((φ.formSize + 3) * 2) * cRuleSymM (φ.formSize + 10 + 41) := by dsimp only [φ]; ring
            _ ≤ (10 * (π.size + cnfSize cnf + n + 2)) *
                  cRuleSymM (52 * (π.size + cnfSize cnf + n + 2)) :=
                Nat.mul_le_mul hS1 (cRuleSymM_mono hS2)
      · by_cases h4 : idx.val < N + cnf.length + π.extCount + N
        · let vi : Fin N := ⟨idx.val - (N + cnf.length + π.extCount), by omega⟩
          have hwR' : NCFormulaWireAt c w0 w1 xWires (boolAxiomPoly vi) wR := by
            simpa [ncExtIPSAxiomSubst, N, h1, h2, h3, h4, vi] using hwR
          let r0 := efBoolLeafWire ctx gw0 vi hwR'
          exact (r0.cast (by rw [hwL0])).widen hStepSmall hSymSmall
        · have hwR' : NCFormulaWireAt c w0 w1 xWires
              (commAxiomPoly (π.commPairs[idx.val - (N + cnf.length + π.extCount + N)]'(by omega)).1
                (π.commPairs[idx.val - (N + cnf.length + π.extCount + N)]'(by omega)).2) wR := by
            simpa [ncExtIPSAxiomSubst, N, h1, h2, h3, h4] using hwR
          let p := π.commPairs[idx.val - (N + cnf.length + π.extCount + N)]'(by omega)
          let r0 := efCommLeafWire ctx gw0 p.1 p.2 hwR'
          exact (r0.cast (by rw [hwL0])).widen hStepSmall hSymSmall

private noncomputable def efSubstCongr {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf)
    {c : CircBuilder (n + π.extCount)}
    (ctx : WireCtx (cnf.map clauseToFrege) π.extDefs c) {w0 w1 : Nat}
    (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {xWires : Fin (n + π.extCount) → Nat}
    (hxId : ∀ i : Fin (n + π.extCount), xWires i = i.val) :
    ∀ (G : NCFormula (ZMod 2) ((n + π.extCount) + cnf.length + π.extCount +
        (n + π.extCount) + π.commPairs.length))
      {wL wR : Nat},
      NCFormulaWireAt c w0 w1 xWires
        (substFormula (ncExtIPSZeroSubst (ZMod 2) (n + π.extCount) cnf.length
          π.extCount π.commPairs.length) G) wL →
      NCFormulaWireAt c w0 w1 xWires
        (substFormula (ncExtIPSAxiomSubst (ZMod 2) cnf π.extDefs π.commPairs) G) wR →
      EqvRes ctx (efIff (varAt wL) (varAt wR))
        (G.size * (10 * (π.size + cnfSize cnf + n + 2) * cRuleStep))
        (G.size * (10 * (π.size + cnfSize cnf + n + 2) *
          cRuleSymM (52 * (π.size + cnfSize cnf + n + 2))))
  | .const k, wL, wR, hwL, hwR => by
      have hL : wL = z2Wire w0 w1 k := hwL
      have hR : wR = z2Wire w0 w1 k := hwR
      let r0 := (eqvWireRefl ctx wL).cast
        (show efIff (varAt wL) (varAt wL) = efIff (varAt wL) (varAt wR) by rw [hL, hR])
      have hS : cRuleStep ≤ 1 * (10 * (π.size + cnfSize cnf + n + 2) * cRuleStep) := by
        rw [Nat.one_mul]
        exact Nat.le_mul_of_pos_left _ (by omega)
      have hY : cRuleSym ≤ 1 * (10 * (π.size + cnfSize cnf + n + 2) *
          cRuleSymM (52 * (π.size + cnfSize cnf + n + 2))) := by
        rw [Nat.one_mul]
        have h1 : cRuleSym ≤ cRuleSymM (52 * (π.size + cnfSize cnf + n + 2)) :=
          le_trans (cRuleSym_le_M (M := 1) le_rfl) (cRuleSymM_mono (by omega))
        exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
      exact r0.widen hS hY
  | .var idx, wL, wR, hwL, hwR =>
      let r0 := efAxiomSubstVarLeaf π ctx gw0 gw1 hxId idx hwL hwR
      r0.widen (by simp [NCFormula.size]) (by simp [NCFormula.size])
  | .neg f, wL, wR, hwL, hwR =>
      let rf := efSubstCongr π ctx gw0 gw1 hxId f hwL hwR
      rf.widen
        (Nat.mul_le_mul_right _ (by simp [NCFormula.size]))
        (Nat.mul_le_mul_right _ (by simp [NCFormula.size]))
  | .mul f g, wL, wR, hwL, hwR => by
      let ⟨⟨wfL, wgL⟩, hwfL, hwgL, hgL⟩ := unpackWireAnd hwL
      let ⟨⟨wfR, wgR⟩, hwfR, hwgR, hgR⟩ := unpackWireAnd hwR
      let rf := efSubstCongr π ctx gw0 gw1 hxId f hwfL hwfR
      let rg := efSubstCongr π rf.w.out gw0 gw1 hxId g hwgL hwgR
      let rc : EqvRes rg.w.out (efIff (varAt wL) (varAt wR)) cRuleStep cRuleSym :=
        wpToEqv
          (efWireAndCongr rg.w.out hgL hgR (rg.w.preserve rf.w.hasTarget) rg.w.hasTarget)
          (by dsimp only [efWireAndCongr, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [efWireAndCongr, WirePushed.weaken]; exact le_rfl)
      have hS1 : cRuleStep ≤ 10 * (π.size + cnfSize cnf + n + 2) * cRuleStep :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hY1 : cRuleSym ≤ 10 * (π.size + cnfSize cnf + n + 2) *
          cRuleSymM (52 * (π.size + cnfSize cnf + n + 2)) := by
        have h1 : cRuleSym ≤ cRuleSymM (52 * (π.size + cnfSize cnf + n + 2)) :=
          le_trans (cRuleSym_le_M (M := 1) le_rfl) (cRuleSymM_mono (by omega))
        exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
      exact (rf.bind (rg.bind rc)).widen
        (by simp only [NCFormula.size, Nat.add_mul, Nat.one_mul]; omega)
        (by simp only [NCFormula.size, Nat.add_mul, Nat.one_mul]; omega)
  | .add f g, wL, wR, hwL, hwR => by
      let ⟨⟨wfL, wgL⟩, hwfL, hwgL, hgL⟩ := unpackWireXor hwL
      let ⟨⟨wfR, wgR⟩, hwfR, hwgR, hgR⟩ := unpackWireXor hwR
      let rf := efSubstCongr π ctx gw0 gw1 hxId f hwfL hwfR
      let rg := efSubstCongr π rf.w.out gw0 gw1 hxId g hwgL hwgR
      let rc : EqvRes rg.w.out (efIff (varAt wL) (varAt wR)) cRuleStep cRuleSym :=
        wpToEqv
          (efWireXorCongr rg.w.out hgL hgR (rg.w.preserve rf.w.hasTarget) rg.w.hasTarget)
          (by dsimp only [efWireXorCongr, WirePushed.weaken]; exact le_rfl)
          (by dsimp only [efWireXorCongr, WirePushed.weaken]; exact le_rfl)
      have hS1 : cRuleStep ≤ 10 * (π.size + cnfSize cnf + n + 2) * cRuleStep :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hY1 : cRuleSym ≤ 10 * (π.size + cnfSize cnf + n + 2) *
          cRuleSymM (52 * (π.size + cnfSize cnf + n + 2)) := by
        have h1 : cRuleSym ≤ cRuleSymM (52 * (π.size + cnfSize cnf + n + 2)) :=
          le_trans (cRuleSym_le_M (M := 1) le_rfl) (cRuleSymM_mono (by omega))
        exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
      exact (rf.bind (rg.bind rc)).widen
        (by simp only [NCFormula.size, Nat.add_mul, Nat.one_mul]; omega)
        (by simp only [NCFormula.size, Nat.add_mul, Nat.one_mul]; omega)

end ReverseSimHelpers

/-! ## Section 2: Reverse Simulation Compiler `NCFormula-ExtIPS_{𝔽₂} ≤_p EF` -/

section ReverseCompiler

private structure CircExtIPSPack {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) where
  w0 : Nat
  w1 : Nat
  xWires : Fin (n + π.extCount) → Nat
  hxId : ∀ i : Fin (n + π.extCount), xWires i = i.val
  f0 : NCFormula (ZMod 2) (n + π.extCount)
  f1 : NCFormula (ZMod 2) (n + π.extCount)
  f1Sub : NCFormula (ZMod 2) (n + π.extCount)
  hf0Eq : f0 = substFormula
    (ncExtIPSZeroSubst (ZMod 2) (n + π.extCount) cnf.length π.extCount π.commPairs.length) π.cert
  hf1Eq : f1 = substFormula (ncExtIPSAxiomSubst (ZMod 2) cnf π.extDefs π.commPairs) π.cert
  hf1SubEq : f1Sub = f1.sub .one
  c0 : CircBuilder (n + π.extCount)
  cv0 : CircNCFormulaZeroRes c0 w0 w1 xWires f0
  cv1 : CircNCFormulaZeroRes cv0.cOut w0 w1 xWires f1Sub
  gw0 : IsGateAt cv1.cOut w0 .const0
  gw1 : IsGateAt cv1.cOut w1 .const1
  f0SizeLe : f0.size ≤ π.size
  f1SubSizeLe : f1Sub.size ≤ 23 * (π.size + cnfSize cnf + n + 2) ^ 2
  gatesBound : cv1.cOut.gates.length ≤ 2 ^ 37 * (π.size + cnfSize cnf + n + 2) ^ 11

private def buildCircExtIPSPack {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) : CircExtIPSPack π :=
  let N := n + π.extCount
  let cInit := CircBuilder.empty N
  let p0 := circConst0 cInit
  let p1 := circConst1 p0.1
  let w0 := p0.2
  let w1 := p1.2
  let ext01 : CircExtends p0.1 p1.1 := CircBuilder.addGate_extends p0.1 _ _
  have gw0_p1 : IsGateAt p1.1 w0 .const0 := (addGate_isGateAt cInit _ _).mono ext01
  have gw1_p1 : IsGateAt p1.1 w1 .const1 := addGate_isGateAt p0.1 _ _
  let xWires : Fin N → Nat := fun i => i.val
  have hxId : ∀ i : Fin N, xWires i = i.val := fun _ => rfl
  have hxW : ∀ i : Fin N, xWires i < p1.1.numWires := fun i => by
    dsimp only [xWires, CircBuilder.numWires]
    omega
  let σ₀ := ncExtIPSZeroSubst (ZMod 2) N cnf.length π.extCount π.commPairs.length
  let σ₁ := ncExtIPSAxiomSubst (ZMod 2) cnf π.extDefs π.commPairs
  let f0 := substFormula σ₀ π.cert
  let f1 := substFormula σ₁ π.cert
  let f1Sub := f1.sub .one
  let cv0 := circNCFormulaZeroVerify p1.1 w0 w1 gw0_p1.lt gw1_p1.lt xWires hxW f0
  let cv1 := circNCFormulaZeroVerify cv0.cOut w0 w1
    (cv0.ext.lt_numWires gw0_p1.lt) (cv0.ext.lt_numWires gw1_p1.lt)
    xWires (fun i => cv0.ext.lt_numWires (hxW i)) f1Sub
  let Z := π.size + cnfSize cnf + n + 2
  have hZ : 2 ≤ Z := by dsimp only [Z]; omega
  have hExtLen : π.extCount ≤ π.size := by
    have h1 := list_sum_formSize_pos_length π.extDefs
    rw [π.extLen] at h1
    dsimp only [NCFormulaExtIPSProof.size]
    omega
  have hCertLe : π.cert.size ≤ Z := by
    dsimp only [Z, NCFormulaExtIPSProof.size]
    omega
  have hf0Le : f0.size ≤ π.size := by
    have hs : f0.size ≤ π.cert.size := by
      have hs0 := size_substFormula_le σ₀ 1 (size_ncExtIPSZeroSubst_le N cnf.length π.extCount
        π.commPairs.length) le_rfl π.cert
      rw [Nat.one_mul] at hs0
      exact hs0
    dsimp only [NCFormulaExtIPSProof.size]
    omega
  have hf1Le : f1Sub.size ≤ 23 * Z ^ 2 := by
    have hB : ∀ idx, (σ₁ idx).size ≤ 11 * Z := fun idx => by
      have h1 : (σ₁ idx).size ≤ 6 * π.size + 5 * cnfSize cnf + 10 := size_ncExtIPSAxiomSubst_le π idx
      dsimp only [Z]
      omega
    have hs : f1.size ≤ 11 * Z * π.cert.size :=
      size_substFormula_le σ₁ (11 * Z) hB (by omega) π.cert
    have h1 : f1.size ≤ 11 * Z * Z :=
      le_trans hs (Nat.mul_le_mul_left _ hCertLe)
    have h1sq : f1.size ≤ 11 * Z ^ 2 := by
      simpa [Nat.pow_two, Nat.mul_assoc] using h1
    have h2 : f1Sub.size = f1.size + 3 := by
      simp [f1Sub, NCFormula.sub, NCFormula.one, NCFormula.size]
    have h2Z : 2 ≤ Z ^ 2 := by
      calc 2 ≤ Z := hZ
        _ ≤ Z * Z := Nat.le_mul_of_pos_right Z (by omega)
        _ = Z ^ 2 := by ring
    calc f1Sub.size = f1.size + 3 := h2
      _ ≤ 11 * Z ^ 2 + 3 := by omega
      _ ≤ 11 * Z ^ 2 + 2 * Z ^ 2 := by nlinarith
      _ ≤ 23 * Z ^ 2 := by omega
  have hN1 : N + 1 ≤ 2 * Z := by dsimp only [N, Z]; omega
  have hf0p1 : f0.size + 1 ≤ 24 * Z ^ 2 := by
    have hZ2 : Z ≤ Z ^ 2 := by
      calc Z = Z * 1 := (Nat.mul_one Z).symm
        _ ≤ Z * Z := Nat.mul_le_mul_left Z (by omega)
        _ = Z ^ 2 := by ring
    dsimp only [Z] at *
    omega
  have hf1p1 : f1Sub.size + 1 ≤ 24 * Z ^ 2 := by
    have hZ1 : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z (by omega)
    omega
  have hgBound : cv1.cOut.gates.length ≤ 2 ^ 37 * Z ^ 11 := by
    have h0 := cv0.gatesBound
    have h1 := cv1.gatesBound
    have hp1Len : p1.1.gates.length = 2 := by simp [p1, p0, cInit, circConst0, circConst1,
      CircBuilder.addGate, CircBuilder.empty]
    have h5a : (f0.size + 1) ^ 5 ≤ (24 * Z ^ 2) ^ 5 := Nat.pow_le_pow_left hf0p1 5
    have h5b : (f1Sub.size + 1) ^ 5 ≤ (24 * Z ^ 2) ^ 5 := Nat.pow_le_pow_left hf1p1 5
    have hpow : (24 * Z ^ 2) ^ 5 = 7962624 * Z ^ 10 := by ring
    have hMulA : 4000 * (N + 1) * (f0.size + 1) ^ 5 ≤ 4000 * (2 * Z) * (7962624 * Z ^ 10) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hN1) (hpow ▸ h5a)
    have hMulB : 4000 * (N + 1) * (f1Sub.size + 1) ^ 5 ≤ 4000 * (2 * Z) * (7962624 * Z ^ 10) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hN1) (hpow ▸ h5b)
    have hZ11 : 1 ≤ Z ^ 11 := Nat.one_le_pow 11 Z (by omega)
    have hC : 127401984002 ≤ 2 ^ 37 := by decide
    calc cv1.cOut.gates.length
        ≤ p1.1.gates.length + 4000 * (N + 1) * (f0.size + 1) ^ 5 +
            4000 * (N + 1) * (f1Sub.size + 1) ^ 5 := by omega
      _ ≤ 2 + 4000 * (2 * Z) * (7962624 * Z ^ 10) +
            4000 * (2 * Z) * (7962624 * Z ^ 10) := by rw [hp1Len]; omega
      _ = 127401984000 * Z ^ 11 + 2 := by ring
      _ ≤ 127401984000 * Z ^ 11 + 2 * Z ^ 11 := Nat.add_le_add_left (by omega) _
      _ = 127401984002 * Z ^ 11 := by ring
      _ ≤ 2 ^ 37 * Z ^ 11 := Nat.mul_le_mul_right _ hC
  { w0 := w0
    w1 := w1
    xWires := xWires
    hxId := hxId
    f0 := f0
    f1 := f1
    f1Sub := f1Sub
    hf0Eq := rfl
    hf1Eq := rfl
    hf1SubEq := rfl
    c0 := p1.1
    cv0 := cv0
    cv1 := cv1
    gw0 := gw0_p1.mono (cv0.ext.trans cv1.ext)
    gw1 := gw1_p1.mono (cv0.ext.trans cv1.ext)
    f0SizeLe := hf0Le
    f1SubSizeLe := hf1Le
    gatesBound := hgBound }

private def efFinishFalsum {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {iBot : Nat} (hBot : b.HasLine iBot (liftFormula m .falsum)) :
    { b' : EFBuilder hyps extDefs //
      b'.steps ≠ [] ∧
      b'.HasLine (b'.lines.length - 1) (liftFormula m .falsum) ∧
      b'.steps.length ≤ b.steps.length + 3 ∧
      efLinesSymbolSum b'.lines ≤ efLinesSymbolSum b.lines + 9 } :=
  let s1 : EFStep n m := .axK .falsum .falsum
  have hs1 : s1.isValid hyps extDefs b.lines = true := rfl
  let r1 := efPushStep b s1 hs1
  let hImp1 : r1.builder.HasLine r1.idx
      ((.falsum : FregeFormula (n + m)).imp ((.falsum : FregeFormula (n + m)).imp .falsum)) :=
    r1.hasTarget
  let r2 := efPushMp r1.builder hImp1 (r1.preserve hBot)
  let hImp2 : r2.builder.HasLine r2.idx
      ((.falsum : FregeFormula (n + m)).imp .falsum) := r2.hasTarget
  let r3 := efPushMp r2.builder hImp2 (r2.preserve (r1.preserve hBot))
  have hNe : r3.builder.steps ≠ [] := fun h => by
    have hlt := r3.hasTarget.1
    rw [r3.builder.lines_length, h] at hlt
    exact Nat.not_lt_zero _ hlt
  have hIdxEq : r3.idx = r3.builder.lines.length - 1 := by
    dsimp only [r3, efPushMp, efPushStep, EFPushed.cast, EFBuilder.push]
    simp only [List.length_append, List.length_singleton]
    omega
  have hLast : r3.builder.HasLine (r3.builder.lines.length - 1) (liftFormula m .falsum) :=
    hIdxEq ▸ r3.hasTarget
  have hSteps : r3.builder.steps.length ≤ b.steps.length + 3 := by
    have h1 := r1.stepsBound
    have h2 := r2.stepsBound
    have h3 := r3.stepsBound
    have d1 : r1.stepDelta = 1 := rfl
    have d2 : r2.stepDelta = 1 := rfl
    have d3 : r3.stepDelta = 1 := rfl
    omega
  have hSym : efLinesSymbolSum r3.builder.lines ≤ efLinesSymbolSum b.lines + 9 := by
    have h1 := r1.symBound
    have h2 := r2.symBound
    have h3 := r3.symBound
    have d1 : r1.symDelta = 5 := rfl
    have d2 : r2.symDelta = 3 := by
      dsimp only [r2, efPushMp, EFPushed.cast, efPushStep, EFStep.formula]
      rw [hImp1.2]
      rfl
    have d3 : r3.symDelta = 1 := by
      dsimp only [r3, efPushMp, EFPushed.cast, efPushStep, EFStep.formula]
      rw [hImp2.2]
      rfl
    omega
  ⟨r3.builder, hNe, hLast, hSteps, hSym⟩

private noncomputable def efCloseContradictionChain {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf)
    (pk : CircExtIPSPack π)
    (ctx3 : WireCtx (cnf.map clauseToFrege) π.extDefs pk.cv1.cOut)
    {wF1 iZ0 iZ1 iEq : Nat}
    (gwSub : IsGateAt pk.cv1.cOut pk.cv1.cf.outWire (.xor wF1 pk.w1))
    (hZ0 : ctx3.b.HasLine iZ0 (efIff (varAt pk.cv0.cf.outWire) (varAt pk.w0)))
    (hZ1 : ctx3.b.HasLine iZ1 (efIff (varAt pk.cv1.cf.outWire) (varAt pk.w0)))
    (hEq : ctx3.b.HasLine iEq (efIff (varAt pk.cv0.cf.outWire) (varAt wF1))) :
    EqvRes ctx3 .falsum (6 * cRuleStep) (6 * cRuleSym) :=
  let rS1 := eqvWireSymm ctx3 hEq
  let rT1 := eqvWireTrans rS1.w.out rS1.w.hasTarget (rS1.w.preserve hZ0)
  let rX0 : EqvRes rT1.w.out (efIff (varAt wF1) (varAt pk.w1)) cRuleStep cRuleSym :=
    wpToEqv
      (efWireXorEqBot rT1.w.out pk.gw0 gwSub (rT1.w.preserve (rS1.w.preserve hZ1)))
      (by dsimp only [efWireXorEqBot, WirePushed.weaken]; exact le_rfl)
      (by dsimp only [efWireXorEqBot, WirePushed.weaken]; exact le_rfl)
  let rS2 := eqvWireSymm rX0.w.out rX0.w.hasTarget
  let rT2 := eqvWireTrans rS2.w.out rS2.w.hasTarget (rS2.w.preserve (rX0.w.preserve rT1.w.hasTarget))
  let rBot : EqvRes rT2.w.out .falsum cRuleStep cRuleSym :=
    wpToEqv
      (efWireContradict rT2.w.out pk.gw0 pk.gw1 rT2.w.hasTarget)
      (by dsimp only [efWireContradict, WirePushed.weaken]; exact le_rfl)
      (by dsimp only [efWireContradict, WirePushed.weaken]; exact le_rfl)
  (rS1.bind (rT1.bind (rX0.bind (rS2.bind (rT2.bind rBot))))).widen
    (by
      have hsum : cRuleStep + (cRuleStep + (cRuleStep + (cRuleStep + (cRuleStep + cRuleStep)))) =
          6 * cRuleStep := by ring
      exact le_of_eq hsum)
    (by
      have hsum : cRuleSym + (cRuleSym + (cRuleSym + (cRuleSym + (cRuleSym + cRuleSym)))) =
          6 * cRuleSym := by ring
      exact le_of_eq hsum)

private noncomputable def ltwefBaseC : Nat :=
  cSchemaStep + cWireSym + cRuleStep + cRuleSym + cLtwBridgeStep + cLtwBridgeSym +
    cSchemaStep * cSchemaForm + 1

/-- Explicit polynomial-size multiplier constant for `ncFormulaExtIPS_f2_to_ef`. -/
def ltwefSimConst : Nat :=
  2 ^ 45 * ltwefBaseC

private lemma ltwefBaseC_pos : 1 ≤ ltwefBaseC := by
  dsimp only [ltwefBaseC]; omega

private lemma ncExtIPS_to_ef_sum_bound (Z extSum certSz gLen n extCount : Nat)
    (hZ : 2 ≤ Z) (hExtLe : extCount ≤ extSum) (hExtZ : extSum ≤ Z)
    (hCert : certSz ≤ Z) (hg : gLen ≤ 2 ^ 37 * Z ^ 11) (hN1 : n + extCount + 1 ≤ 2 * Z)
    {f0Sz f1Sz : Nat} (hf0 : f0Sz ≤ Z) (hf1 : f1Sz ≤ 23 * Z ^ 2)
    {extDefSym stepsFin linesSymFin : Nat}
    (hExtDef : extDefSym ≤ extSum + 9 * gLen)
    (hSteps : stepsFin ≤ gLen * (4 * cSchemaStep) +
      cVerifyNCFormulaZero (n + extCount) f0Sz +
      cVerifyNCFormulaZero (n + extCount) f1Sz +
      certSz * (10 * Z * cRuleStep) + 6 * cRuleStep + 3)
    (hLines : linesSymFin ≤ gLen * (4 * cWireSym) +
      cVerifyNCFormulaZeroSym (n + extCount) f0Sz +
      cVerifyNCFormulaZeroSym (n + extCount) f1Sz +
      certSz * (10 * Z * cRuleSymM (52 * Z)) + 6 * cRuleSym + 9) :
    (extCount + gLen) + stepsFin ≤ ltwefSimConst * Z ^ 11 ∧
      extDefSym + linesSymFin + (extCount + gLen + stepsFin) + 1 ≤ ltwefSimConst * Z ^ 11 := by
  have hZ1 : 1 ≤ Z := by omega
  have hZ11 : 1 ≤ Z ^ 11 := Nat.one_le_pow 11 Z hZ1
  have hZ2_11 : Z ^ 2 ≤ Z ^ 11 := Nat.pow_le_pow_right hZ1 (by decide)
  have hZ3_11 : Z ^ 3 ≤ Z ^ 11 := Nat.pow_le_pow_right hZ1 (by decide)
  have hZ6_11 : Z ^ 6 ≤ Z ^ 11 := Nat.pow_le_pow_right hZ1 (by decide)
  have hC0 : 1 ≤ ltwefBaseC := ltwefBaseC_pos
  have hcSS : cSchemaStep ≤ ltwefBaseC := by dsimp only [ltwefBaseC]; omega
  have hcWS : cWireSym ≤ ltwefBaseC := by dsimp only [ltwefBaseC]; omega
  have hcRS : cRuleStep ≤ ltwefBaseC := by dsimp only [ltwefBaseC]; omega
  have hcRY : cRuleSym ≤ ltwefBaseC := by dsimp only [ltwefBaseC]; omega
  have hcBS : cLtwBridgeStep ≤ ltwefBaseC := by dsimp only [ltwefBaseC]; omega
  have hcBY : cLtwBridgeSym ≤ ltwefBaseC := by dsimp only [ltwefBaseC]; omega
  have hcSF : cSchemaStep * cSchemaForm ≤ ltwefBaseC := by dsimp only [ltwefBaseC]; omega
  have hf0p1 : f0Sz + 1 ≤ 2 * Z := by omega
  have hf1p1 : f1Sz + 1 ≤ 24 * Z ^ 2 := by
    have hZ2 : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z hZ1
    omega
  have hv0Base : 80000 * (n + extCount + 1) * (f0Sz + 1) ^ 5 ≤ 5120000 * Z ^ 11 := by
    have h5 : (f0Sz + 1) ^ 5 ≤ (2 * Z) ^ 5 := Nat.pow_le_pow_left hf0p1 5
    have hpow : (2 * Z) ^ 5 = 32 * Z ^ 5 := by ring
    calc 80000 * (n + extCount + 1) * (f0Sz + 1) ^ 5
        ≤ 80000 * (2 * Z) * (32 * Z ^ 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 80000 hN1) (hpow ▸ h5)
      _ = 5120000 * Z ^ 6 := by ring
      _ ≤ 5120000 * Z ^ 11 := Nat.mul_le_mul_left _ hZ6_11
  have hv1Base : 80000 * (n + extCount + 1) * (f1Sz + 1) ^ 5 ≤ 1274019840000 * Z ^ 11 := by
    have h5 : (f1Sz + 1) ^ 5 ≤ (24 * Z ^ 2) ^ 5 := Nat.pow_le_pow_left hf1p1 5
    have hpow : (24 * Z ^ 2) ^ 5 = 7962624 * Z ^ 10 := by ring
    calc 80000 * (n + extCount + 1) * (f1Sz + 1) ^ 5
        ≤ 80000 * (2 * Z) * (7962624 * Z ^ 10) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 80000 hN1) (hpow ▸ h5)
      _ = 1274019840000 * Z ^ 11 := by ring
  have hS_init : gLen * (4 * cSchemaStep) ≤ 2 ^ 39 * ltwefBaseC * Z ^ 11 := by
    calc gLen * (4 * cSchemaStep)
        ≤ (2 ^ 37 * Z ^ 11) * (4 * ltwefBaseC) :=
          Nat.mul_le_mul hg (Nat.mul_le_mul_left 4 hcSS)
      _ = 2 ^ 39 * ltwefBaseC * Z ^ 11 := by ring
  have hY_init : gLen * (4 * cWireSym) ≤ 2 ^ 39 * ltwefBaseC * Z ^ 11 := by
    calc gLen * (4 * cWireSym)
        ≤ (2 ^ 37 * Z ^ 11) * (4 * ltwefBaseC) :=
          Nat.mul_le_mul hg (Nat.mul_le_mul_left 4 hcWS)
      _ = 2 ^ 39 * ltwefBaseC * Z ^ 11 := by ring
  have hS_v0 : cVerifyNCFormulaZero (n + extCount) f0Sz ≤ 5120000 * ltwefBaseC * Z ^ 11 := by
    dsimp only [cVerifyNCFormulaZero]
    calc 80000 * (n + extCount + 1) * (f0Sz + 1) ^ 5 * cLtwBridgeStep
        ≤ (5120000 * Z ^ 11) * ltwefBaseC := Nat.mul_le_mul hv0Base hcBS
      _ = 5120000 * ltwefBaseC * Z ^ 11 := by ring
  have hY_v0 : cVerifyNCFormulaZeroSym (n + extCount) f0Sz ≤ 5120000 * ltwefBaseC * Z ^ 11 := by
    dsimp only [cVerifyNCFormulaZeroSym]
    calc 80000 * (n + extCount + 1) * (f0Sz + 1) ^ 5 * cLtwBridgeSym
        ≤ (5120000 * Z ^ 11) * ltwefBaseC := Nat.mul_le_mul hv0Base hcBY
      _ = 5120000 * ltwefBaseC * Z ^ 11 := by ring
  have hS_v1 : cVerifyNCFormulaZero (n + extCount) f1Sz ≤
      1274019840000 * ltwefBaseC * Z ^ 11 := by
    dsimp only [cVerifyNCFormulaZero]
    calc 80000 * (n + extCount + 1) * (f1Sz + 1) ^ 5 * cLtwBridgeStep
        ≤ (1274019840000 * Z ^ 11) * ltwefBaseC := Nat.mul_le_mul hv1Base hcBS
      _ = 1274019840000 * ltwefBaseC * Z ^ 11 := by ring
  have hY_v1 : cVerifyNCFormulaZeroSym (n + extCount) f1Sz ≤
      1274019840000 * ltwefBaseC * Z ^ 11 := by
    dsimp only [cVerifyNCFormulaZeroSym]
    calc 80000 * (n + extCount + 1) * (f1Sz + 1) ^ 5 * cLtwBridgeSym
        ≤ (1274019840000 * Z ^ 11) * ltwefBaseC := Nat.mul_le_mul hv1Base hcBY
      _ = 1274019840000 * ltwefBaseC * Z ^ 11 := by ring
  have hS_c : certSz * (10 * Z * cRuleStep) ≤ 10 * ltwefBaseC * Z ^ 11 := by
    calc certSz * (10 * Z * cRuleStep)
        ≤ Z * (10 * Z * ltwefBaseC) :=
          Nat.mul_le_mul hCert (Nat.mul_le_mul_left _ hcRS)
      _ = 10 * ltwefBaseC * Z ^ 2 := by ring
      _ ≤ 10 * ltwefBaseC * Z ^ 11 := Nat.mul_le_mul_left _ hZ2_11
  have hY_c : certSz * (10 * Z * cRuleSymM (52 * Z)) ≤ 8320 * ltwefBaseC * Z ^ 11 := by
    calc certSz * (10 * Z * cRuleSymM (52 * Z))
        = certSz * (10 * Z * (16 * (cSchemaStep * cSchemaForm * (52 * Z)))) := rfl
      _ ≤ Z * (10 * Z * (16 * (ltwefBaseC * (52 * Z)))) :=
          Nat.mul_le_mul hCert
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hcSF)))
      _ = 8320 * ltwefBaseC * Z ^ 3 := by ring
      _ ≤ 8320 * ltwefBaseC * Z ^ 11 := Nat.mul_le_mul_left _ hZ3_11
  have hStepsTot : stepsFin ≤
      (2 ^ 39 + 5120000 + 1274019840000 + 10 + 9) * ltwefBaseC * Z ^ 11 := by
    have h1 : 6 * cRuleStep + 3 ≤ 9 * ltwefBaseC * Z ^ 11 := by
      calc 6 * cRuleStep + 3 ≤ 6 * ltwefBaseC + 3 * ltwefBaseC := by omega
        _ = 9 * ltwefBaseC * 1 := by ring
        _ ≤ 9 * ltwefBaseC * Z ^ 11 := Nat.mul_le_mul_left _ hZ11
    have hsum := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hS_init hS_v0) (Nat.add_le_add hS_v1 hS_c)) h1
    have hfin := le_trans hSteps (le_trans (by omega) hsum)
    have hring : 2 ^ 39 * ltwefBaseC * Z ^ 11 + 5120000 * ltwefBaseC * Z ^ 11 +
        (1274019840000 * ltwefBaseC * Z ^ 11 + 10 * ltwefBaseC * Z ^ 11) +
        9 * ltwefBaseC * Z ^ 11 =
        (2 ^ 39 + 5120000 + 1274019840000 + 10 + 9) * ltwefBaseC * Z ^ 11 := by ring
    exact hring ▸ hfin
  have hLinesTot : linesSymFin ≤
      (2 ^ 39 + 5120000 + 1274019840000 + 8320 + 15) * ltwefBaseC * Z ^ 11 := by
    have h1 : 6 * cRuleSym + 9 ≤ 15 * ltwefBaseC * Z ^ 11 := by
      calc 6 * cRuleSym + 9 ≤ 6 * ltwefBaseC + 9 * ltwefBaseC := by omega
        _ = 15 * ltwefBaseC * 1 := by ring
        _ ≤ 15 * ltwefBaseC * Z ^ 11 := Nat.mul_le_mul_left _ hZ11
    have hsum := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hY_init hY_v0) (Nat.add_le_add hY_v1 hY_c)) h1
    have hfin := le_trans hLines (le_trans (by omega) hsum)
    have hring : 2 ^ 39 * ltwefBaseC * Z ^ 11 + 5120000 * ltwefBaseC * Z ^ 11 +
        (1274019840000 * ltwefBaseC * Z ^ 11 + 8320 * ltwefBaseC * Z ^ 11) +
        15 * ltwefBaseC * Z ^ 11 =
        (2 ^ 39 + 5120000 + 1274019840000 + 8320 + 15) * ltwefBaseC * Z ^ 11 := by ring
    exact hring ▸ hfin
  have hExtCnt : extCount + gLen ≤ (1 + 2 ^ 37) * ltwefBaseC * Z ^ 11 := by
    have hZ11' : Z ≤ Z ^ 11 := Nat.le_self_pow (by decide) Z
    calc extCount + gLen ≤ Z + 2 ^ 37 * Z ^ 11 := by omega
      _ ≤ Z ^ 11 + 2 ^ 37 * Z ^ 11 := by omega
      _ = (1 + 2 ^ 37) * 1 * Z ^ 11 := by ring
      _ ≤ (1 + 2 ^ 37) * ltwefBaseC * Z ^ 11 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC0)
  have hExtSym : extDefSym ≤ (1 + 9 * 2 ^ 37) * ltwefBaseC * Z ^ 11 := by
    have hZ11' : Z ≤ Z ^ 11 := Nat.le_self_pow (by decide) Z
    calc extDefSym ≤ extSum + 9 * gLen := hExtDef
      _ ≤ Z + 9 * (2 ^ 37 * Z ^ 11) := by omega
      _ ≤ Z ^ 11 + 9 * 2 ^ 37 * Z ^ 11 := by omega
      _ = (1 + 9 * 2 ^ 37) * 1 * Z ^ 11 := by ring
      _ ≤ (1 + 9 * 2 ^ 37) * ltwefBaseC * Z ^ 11 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC0)
  have hNum1 : (1 + 2 ^ 37) + (2 ^ 39 + 5120000 + 1274019840000 + 10 + 9) ≤ 2 ^ 45 := by
    decide
  have hNum2 : (1 + 9 * 2 ^ 37) + (2 ^ 39 + 5120000 + 1274019840000 + 8320 + 15) +
      ((1 + 2 ^ 37) + (2 ^ 39 + 5120000 + 1274019840000 + 10 + 9)) + 1 ≤ 2 ^ 45 := by
    decide
  constructor
  · calc (extCount + gLen) + stepsFin
        ≤ (1 + 2 ^ 37) * ltwefBaseC * Z ^ 11 +
            (2 ^ 39 + 5120000 + 1274019840000 + 10 + 9) * ltwefBaseC * Z ^ 11 :=
          Nat.add_le_add hExtCnt hStepsTot
      _ = ((1 + 2 ^ 37) + (2 ^ 39 + 5120000 + 1274019840000 + 10 + 9)) * ltwefBaseC * Z ^ 11 := by
          ring
      _ ≤ 2 ^ 45 * ltwefBaseC * Z ^ 11 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hNum1)
      _ = ltwefSimConst * Z ^ 11 := by dsimp only [ltwefSimConst]
  · have hOne : 1 ≤ 1 * ltwefBaseC * Z ^ 11 := by nlinarith
    calc extDefSym + linesSymFin + (extCount + gLen + stepsFin) + 1
        ≤ (1 + 9 * 2 ^ 37) * ltwefBaseC * Z ^ 11 +
            (2 ^ 39 + 5120000 + 1274019840000 + 8320 + 15) * ltwefBaseC * Z ^ 11 +
            ((1 + 2 ^ 37) * ltwefBaseC * Z ^ 11 +
              (2 ^ 39 + 5120000 + 1274019840000 + 10 + 9) * ltwefBaseC * Z ^ 11) +
            1 * ltwefBaseC * Z ^ 11 := by
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hExtSym hLinesTot)
            (Nat.add_le_add hExtCnt hStepsTot)) hOne
      _ = ((1 + 9 * 2 ^ 37) + (2 ^ 39 + 5120000 + 1274019840000 + 8320 + 15) +
            ((1 + 2 ^ 37) + (2 ^ 39 + 5120000 + 1274019840000 + 10 + 9)) + 1) *
            ltwefBaseC * Z ^ 11 := by ring
      _ ≤ 2 ^ 45 * ltwefBaseC * Z ^ 11 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hNum2)
      _ = ltwefSimConst * Z ^ 11 := by dsimp only [ltwefSimConst]

private lemma fregeFormSize_eq_formSize_ltw {N : Nat} :
    ∀ φ : FregeFormula N, PNP.IdealProofSystem.fregeFormSize φ = φ.formSize
  | .var _ | .falsum => rfl
  | .imp α β => by
      simp [PNP.IdealProofSystem.fregeFormSize, FregeFormula.formSize,
        fregeFormSize_eq_formSize_ltw α, fregeFormSize_eq_formSize_ltw β]

private def castFormFlat {n e g : Nat} :
    FregeFormula ((n + e) + (0 + g)) → FregeFormula (n + (e + g))
  | .var i => .var ⟨i.val, by omega⟩
  | .falsum => .falsum
  | .imp α β => .imp (castFormFlat α) (castFormFlat β)

private lemma castFormFlat_formSize {n e g : Nat} :
    ∀ φ : FregeFormula ((n + e) + (0 + g)), (castFormFlat φ).formSize = φ.formSize
  | .var _ | .falsum => rfl
  | .imp α β => by
      simp [castFormFlat, FregeFormula.formSize,
        castFormFlat_formSize α, castFormFlat_formSize β]

private lemma castFormFlat_varAt {n e g : Nat} (u : Nat) :
    castFormFlat (n := n) (e := e) (g := g) (varAt u) = varAt u := by
  by_cases hu : u < n + (e + g)
  · have hu' : u < (n + e) + (0 + g) := by omega
    simp only [varAt, hu, hu', ↓reduceDIte, castFormFlat]
  · have hu' : ¬ u < (n + e) + (0 + g) := by omega
    simp only [varAt, hu, hu', ↓reduceDIte, castFormFlat]

private lemma castFormFlat_gateDef_toFrege {n e g : Nat} (gd : GateDef) :
    castFormFlat (n := n) (e := e) (g := g) gd.toFrege = gd.toFrege := by
  cases gd <;>
    simp [GateDef.toFrege, efTop, efAnd, efXor, FregeFormula.neg,
      castFormFlat, castFormFlat_varAt]

private lemma combinedExtDefs_flat_getD {n e : Nat} (c : CircBuilder (n + e))
    (i : Nat) (hi : i < c.gates.length) :
    (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c).getD i .falsum =
      c.gates[i].toFrege := by
  unfold combinedExtDefs
  simp only [List.map_nil, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private lemma combinedExtDefs_getD_cast {n e : Nat}
    (oldDefs : List (FregeFormula (n + e))) (hLen : oldDefs.length = e)
    (c : CircBuilder (n + e)) (i : Nat) (hi : i < c.gates.length) :
    (combinedExtDefs oldDefs c).getD (e + i) .falsum =
      castFormFlat ((combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c).getD i .falsum) := by
  have h1 : (combinedExtDefs oldDefs c).getD (e + i) .falsum = c.gates[i].toFrege := by
    unfold combinedExtDefs
    have hL : (oldDefs.map (liftExtAdd (e2 := c.gates.length))).length = e := by simp [hLen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL,
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  rw [h1, combinedExtDefs_flat_getD c i hi, castFormFlat_gateDef_toFrege]

private def mapFlatStep {n e g : Nat} (base : Nat) :
    EFStep (n + e) (0 + g) → EFStep n (e + g)
  | .hyp _ => .axK .falsum .falsum
  | .extFwd i => .extFwd (e + i)
  | .extBwd i => .extBwd (e + i)
  | .axK φ ψ => .axK (castFormFlat φ) (castFormFlat ψ)
  | .axS φ ψ χ => .axS (castFormFlat φ) (castFormFlat ψ) (castFormFlat χ)
  | .axDN φ => .axDN (castFormFlat φ)
  | .mp i j => .mp (base + i) (base + j)

private lemma mapFlatStep_valid_formula {n e : Nat}
    (hyps : List (FregeFormula n)) (oldDefs : List (FregeFormula (n + e)))
    (hLen : oldDefs.length = e) (c : CircBuilder (n + e))
    (base : Nat)
    (prevN : List (FregeFormula (n + (e + c.gates.length))))
    (prevF : List (FregeFormula ((n + e) + (0 + c.gates.length))))
    (hLenP : prevN.length = base + prevF.length)
    (hMapP : ∀ k, k < prevF.length →
      prevN.getD (base + k) .falsum = castFormFlat (prevF.getD k .falsum))
    (s : EFStep (n + e) (0 + c.gates.length))
    (hs : s.isValid [] (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c) prevF = true) :
    (mapFlatStep base s).isValid hyps (combinedExtDefs oldDefs c) prevN = true ∧
      (mapFlatStep base s).formula (combinedExtDefs oldDefs c) prevN =
        castFormFlat (s.formula (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c) prevF) := by
  let extN := combinedExtDefs oldDefs c
  let extF := combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c
  have hExtNLen : extN.length = e + c.gates.length := combinedExtDefs_length oldDefs hLen c
  have hExtFLen : extF.length = 0 + c.gates.length := combinedExtDefs_length [] rfl c
  cases s with
  | hyp φ => simp [EFStep.isValid] at hs
  | extFwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hi : i < c.gates.length := by omega
      have h1 : e + i < e + c.gates.length := by omega
      have h2 : e + i < extN.length := by rw [hExtNLen]; omega
      refine ⟨by simp [mapFlatStep, EFStep.isValid, extN, h1, h2], ?_⟩
      simp only [mapFlatStep, EFStep.formula, h1, hs.1, ↓reduceDIte]
      change (FregeFormula.var ⟨n + (e + i), _⟩).imp (extN.getD (e + i) .falsum) =
        .imp (.var ⟨(n + e) + i, _⟩) (castFormFlat (extF.getD i .falsum))
      congr 1
      · exact congrArg FregeFormula.var (Fin.ext (Nat.add_assoc n e i).symm)
      · exact combinedExtDefs_getD_cast oldDefs hLen c i hi
  | extBwd i =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hi : i < c.gates.length := by omega
      have h1 : e + i < e + c.gates.length := by omega
      have h2 : e + i < extN.length := by rw [hExtNLen]; omega
      refine ⟨by simp [mapFlatStep, EFStep.isValid, extN, h1, h2], ?_⟩
      simp only [mapFlatStep, EFStep.formula, h1, hs.1, ↓reduceDIte]
      change (extN.getD (e + i) .falsum).imp (.var ⟨n + (e + i), _⟩) =
        .imp (castFormFlat (extF.getD i .falsum)) (.var ⟨(n + e) + i, _⟩)
      congr 1
      · exact combinedExtDefs_getD_cast oldDefs hLen c i hi
      · exact congrArg FregeFormula.var (Fin.ext (Nat.add_assoc n e i).symm)
  | axK φ ψ => exact ⟨rfl, rfl⟩
  | axS φ ψ χ => exact ⟨rfl, rfl⟩
  | axDN φ => exact ⟨rfl, rfl⟩
  | mp i j =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨hi, hj⟩, hmatch⟩
      cases hmj : prevF.getD j .falsum with
      | var _ | falsum => rw [hmj] at hmatch; simp at hmatch
      | imp φ ψ =>
          rw [hmj] at hmatch
          simp only [decide_eq_true_eq] at hmatch
          have hni : base + i < prevN.length := by omega
          have hnj : base + j < prevN.length := by omega
          have hgj : prevN.getD (base + j) .falsum =
              .imp (castFormFlat φ) (castFormFlat ψ) := by
            rw [hMapP j hj, hmj]; rfl
          have hgi : prevN.getD (base + i) .falsum = castFormFlat φ := by
            rw [hMapP i hi, hmatch]
          constructor
          · dsimp only [mapFlatStep, EFStep.isValid]
            rw [hgj, hgi]
            simp [hni, hnj]
          · dsimp only [mapFlatStep, EFStep.formula]
            rw [hgj, hmj]

private lemma replayFlatSteps_spec {n e : Nat}
    (hyps : List (FregeFormula n)) (oldDefs : List (FregeFormula (n + e)))
    (hLen : oldDefs.length = e) (c : CircBuilder (n + e))
    (base : Nat) (ss : List (EFStep (n + e) (0 + c.gates.length))) :
    ∀ (prevN : List (FregeFormula (n + (e + c.gates.length))))
      (prevF : List (FregeFormula ((n + e) + (0 + c.gates.length)))),
      prevN.length = base + prevF.length →
      (∀ k, k < prevF.length →
        prevN.getD (base + k) .falsum = castFormFlat (prevF.getD k .falsum)) →
      efStepsValid [] (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c) prevF ss = true →
      efStepsValid hyps (combinedExtDefs oldDefs c) prevN (ss.map (mapFlatStep base)) = true ∧
      (efRun (combinedExtDefs oldDefs c) prevN (ss.map (mapFlatStep base))).length =
        base + (efRun (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c) prevF ss).length ∧
      (∀ k, k < (efRun (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c) prevF ss).length →
        (efRun (combinedExtDefs oldDefs c) prevN (ss.map (mapFlatStep base))).getD (base + k) .falsum =
          castFormFlat ((efRun (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c) prevF ss).getD k .falsum)) ∧
      efLinesSymbolSum (efRun (combinedExtDefs oldDefs c) prevN (ss.map (mapFlatStep base))) +
          efLinesSymbolSum prevF =
        efLinesSymbolSum prevN +
          efLinesSymbolSum (efRun (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c) prevF ss) := by
  induction ss with
  | nil =>
      intro prevN prevF hL hM _
      simp only [List.map_nil, efStepsValid, efRun]
      exact ⟨trivial, hL, hM, trivial⟩
  | cons s ss ih =>
      intro prevN prevF hL hM hVal
      simp only [efStepsValid, Bool.and_eq_true] at hVal
      have hStep := mapFlatStep_valid_formula hyps oldDefs hLen c base prevN prevF hL hM s hVal.1
      let extN := combinedExtDefs oldDefs c
      let extF := combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c
      let fN := (mapFlatStep base s).formula extN prevN
      let fF := s.formula extF prevF
      have hfLen : (prevN ++ [fN]).length = base + (prevF ++ [fF]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hfMap : ∀ k, k < (prevF ++ [fF]).length →
          (prevN ++ [fN]).getD (base + k) .falsum =
            castFormFlat ((prevF ++ [fF]).getD k .falsum) := fun k hk => by
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prevF.length
        · have h1 : (prevN ++ [fN]).getD (base + k) .falsum = prevN.getD (base + k) .falsum := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          have h2 : (prevF ++ [fF]).getD k .falsum = prevF.getD k .falsum := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              ← List.getD_eq_getElem?_getD]
          rw [h1, h2, hM k hlt]
        · have heq : k = prevF.length := by omega
          subst heq
          have hb : base + prevF.length = prevN.length := hL.symm
          rw [hb, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hStep.2
      have hRec := ih (prevN ++ [fN]) (prevF ++ [fF]) hfLen hfMap hVal.2
      have hSz : fN.formSize = fF.formSize := by
        dsimp only [fN, fF]
        rw [hStep.2, castFormFlat_formSize]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, efStepsValid, Bool.and_eq_true]
        exact ⟨hStep.1, hRec.1⟩
      · simpa only [List.map_cons, efRun] using hRec.2.1
      · simpa only [List.map_cons, efRun] using hRec.2.2.1
      · have hsum := hRec.2.2.2
        rw [efLinesSymbolSum_append_singleton, efLinesSymbolSum_append_singleton, hSz] at hsum
        dsimp only [extN, extF, fN, fF] at hsum
        simp only [List.map_cons, efRun]
        omega

private def efReplayFlat {n e : Nat} {hyps : List (FregeFormula n)}
    {oldDefs : List (FregeFormula (n + e))} (hLen : oldDefs.length = e)
    {c : CircBuilder (n + e)} (ctx : WireCtx hyps oldDefs c)
    (bFlat : EFBuilder ([] : List (FregeFormula (n + e)))
      (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c)) :
    Σ' ctx' : WireCtx hyps oldDefs c,
      (∀ {i φ}, ctx.b.HasLine i φ → ctx'.b.HasLine i φ) ∧
      (∀ {k φ}, bFlat.HasLine k φ →
        ctx'.b.HasLine (ctx.b.lines.length + k) (castFormFlat φ)) ∧
      ctx'.b.steps.length = ctx.b.steps.length + bFlat.steps.length ∧
      efLinesSymbolSum ctx'.b.lines = efLinesSymbolSum ctx.b.lines + efLinesSymbolSum bFlat.lines :=
  let base := ctx.b.lines.length
  let ss' := bFlat.steps.map (mapFlatStep base)
  have hSpec := replayFlatSteps_spec hyps oldDefs hLen c base bFlat.steps ctx.b.lines []
    (by simp [base]) (fun _ hk => by simp at hk) bFlat.valid
  let b' := ctx.b.appendSteps ss' hSpec.1
  let ctx' : WireCtx hyps oldDefs c :=
    { b := b'
      gateLine := ctx.gateLine
      gateOk := fun j hj => ctx.b.hasLine_appendSteps_old ss' hSpec.1 (ctx.gateOk j hj) }
  have hFlatMap : ∀ {k φ}, bFlat.HasLine k φ →
      b'.HasLine (base + k) (castFormFlat φ) := by
    intro k φ ⟨hkLen, hkEq⟩
    have hkRun : k < (efRun (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c)
        [] bFlat.steps).length := by
      rwa [← bFlat.lines_eq]
    have hRunLen : b'.lines.length = base + bFlat.lines.length := by
      dsimp only [b', EFBuilder.appendSteps]
      rw [hSpec.2.1, ← bFlat.lines_eq]
    refine ⟨Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hkLen base) hRunLen.symm, ?_⟩
    have hGet := hSpec.2.2.1 k hkRun
    dsimp only [b', EFBuilder.appendSteps]
    rw [hGet, ← bFlat.lines_eq, hkEq]
  have hStepsEq : ctx'.b.steps.length = ctx.b.steps.length + bFlat.steps.length := by
    dsimp only [ctx', b', EFBuilder.appendSteps, ss']
    rw [List.length_append, List.length_map]
  have hSymEq : efLinesSymbolSum b'.lines =
      efLinesSymbolSum ctx.b.lines + efLinesSymbolSum bFlat.lines := by
    have h4 := hSpec.2.2.2
    have hNil : efLinesSymbolSum ([] : List (FregeFormula ((n + e) + (0 + c.gates.length)))) = 0 :=
      rfl
    dsimp only [b', EFBuilder.appendSteps]
    rw [← bFlat.lines_eq, hNil] at h4
    omega
  ⟨ctx', fun hi => ctx.b.hasLine_appendSteps_old ss' hSpec.1 hi, hFlatMap, hStepsEq, hSymEq⟩

private lemma sum_formSize_eq_efLinesSymbolSum {N : Nat} (xs : List (FregeFormula N)) :
    (xs.map FregeFormula.formSize).sum = efLinesSymbolSum xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs φ ih =>
      rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        efLinesSymbolSum_append_singleton, ih]

private lemma efProof_idealSymbolSize_eq {n : Nat} {cnf : CNF n} (π' : EFProof cnf) :
    PNP.IdealProofSystem.efDerivSymbolSize π' = π'.symbolSize + π'.size + 1 := by
  dsimp only [PNP.IdealProofSystem.efDerivSymbolSize, EFProof.symbolSize, EFDeriv.symbolSize,
    EFProof.size, EFDeriv.size]
  have hma : (π'.extDefs.map PNP.IdealProofSystem.fregeFormSize).sum =
      (π'.extDefs.map FregeFormula.formSize).sum := by
    congr 1; apply List.map_congr_left; intro φ _; exact fregeFormSize_eq_formSize_ltw φ
  have hmb : ((efRun π'.extDefs [] π'.steps).map PNP.IdealProofSystem.fregeFormSize).sum =
      ((efRun π'.extDefs [] π'.steps).map FregeFormula.formSize).sum := by
    congr 1; apply List.map_congr_left; intro φ _; exact fregeFormSize_eq_formSize_ltw φ
  have hfa : (π'.extDefs.map FregeFormula.formSize).sum = fregeListFormSize π'.extDefs := by
    rw [sum_formSize_eq_efLinesSymbolSum, efLinesSymbolSum_eq_fregeListFormSize]
  have hfb : ((efRun π'.extDefs [] π'.steps).map FregeFormula.formSize).sum =
      fregeListFormSize (efRun π'.extDefs [] π'.steps) := by
    rw [sum_formSize_eq_efLinesSymbolSum, efLinesSymbolSum_eq_fregeListFormSize]
  rw [hma, hmb, hfa, hfb]

private structure NCExtIPSPhase1 {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) (pk : CircExtIPSPack π) where
  ctxV : WireCtx (cnf.map clauseToFrege) π.extDefs pk.cv1.cOut
  iV0 : Nat
  iV1 : Nat
  hZ0Flat : ctxV.b.HasLine iV0 (efIff (varAt pk.cv0.cf.outWire) (varAt pk.w0))
  hZ1Flat : ctxV.b.HasLine iV1 (efIff (varAt pk.cv1.cf.outWire) (varAt pk.w0))
  stepsLe : ctxV.b.steps.length ≤
    pk.cv1.cOut.gates.length * (4 * cSchemaStep) +
    cVerifyNCFormulaZero (n + π.extCount) pk.f0.size +
    cVerifyNCFormulaZero (n + π.extCount) pk.f1Sub.size
  symLe : efLinesSymbolSum ctxV.b.lines ≤
    pk.cv1.cOut.gates.length * (4 * cWireSym) +
    cVerifyNCFormulaZeroSym (n + π.extCount) pk.f0.size +
    cVerifyNCFormulaZeroSym (n + π.extCount) pk.f1Sub.size

private lemma ltwef_add_pair_bound {c d e G A B C : Nat}
    (hc : c ≤ G * (2 * A) + B + C) (hd : d ≤ G * (2 * A)) (he : e = d + c) :
    e ≤ G * (4 * A) + B + C := by
  have hG : G * (2 * A) + G * (2 * A) = G * (4 * A) := by
    rw [← Nat.mul_add, show 2 * A + 2 * A = 4 * A by omega]
  omega

private structure FlatVerifyPair {n e : Nat} {c : CircBuilder (n + e)}
    {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {c0 : CircBuilder (n + e)} {xWires : Fin (n + e) → Nat}
    {f0 f1Sub : NCFormula (ZMod 2) (n + e)}
    (cv0 : CircNCFormulaZeroRes c0 w0 w1 xWires f0)
    (cv1 : CircNCFormulaZeroRes cv0.cOut w0 w1 xWires f1Sub) where
  bFlat : EFBuilder ([] : List (FregeFormula (n + e)))
    (combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c)
  i0 : Nat
  i1 : Nat
  h0 : bFlat.HasLine i0 (efIff (varAt cv0.cf.outWire) (varAt w0))
  h1 : bFlat.HasLine i1 (efIff (varAt cv1.cf.outWire) (varAt w0))
  stepsLe : bFlat.steps.length ≤
    c.gates.length * (2 * cSchemaStep) +
    cVerifyNCFormulaZero (n + e) f0.size +
    cVerifyNCFormulaZero (n + e) f1Sub.size
  symLe : efLinesSymbolSum bFlat.lines ≤
    c.gates.length * (2 * cWireSym) +
    cVerifyNCFormulaZeroSym (n + e) f0.size +
    cVerifyNCFormulaZeroSym (n + e) f1Sub.size

private structure FlatInitCtx {n e : Nat} (c : CircBuilder (n + e)) where
  ctx : WireCtx ([] : List (FregeFormula (n + e))) ([] : List (FregeFormula ((n + e) + 0))) c
  stepsLe : ctx.b.steps.length ≤ c.gates.length * (2 * cSchemaStep)
  symLe : efLinesSymbolSum ctx.b.lines ≤ c.gates.length * (2 * cWireSym)

private noncomputable def buildFlatInitCtx {n e : Nat} (c : CircBuilder (n + e)) :
    FlatInitCtx c :=
  let extDefsFlat := combinedExtDefs ([] : List (FregeFormula ((n + e) + 0))) c
  let bFlat0 : EFBuilder ([] : List (FregeFormula (n + e))) extDefsFlat :=
    EFBuilder.empty [] extDefsFlat
  let flatInit := efInitWireCtx ([] : List (FregeFormula ((n + e) + 0))) rfl c bFlat0
  have hSteps : flatInit.1.b.steps.length ≤ c.gates.length * (2 * cSchemaStep) := by
    have h := flatInit.2.2.1
    simpa [bFlat0, EFBuilder.empty] using h
  have hSym : efLinesSymbolSum flatInit.1.b.lines ≤ c.gates.length * (2 * cWireSym) := by
    have h := flatInit.2.2.2
    simpa [bFlat0, EFBuilder.empty, efLinesSymbolSum] using h
  ⟨flatInit.1, hSteps, hSym⟩

private structure FlatVerifyOne {n e : Nat} {c : CircBuilder (n + e)}
    {w0 w1 : Nat} {c0 : CircBuilder (n + e)} {xWires : Fin (n + e) → Nat}
    {f0 : NCFormula (ZMod 2) (n + e)}
    (cv0 : CircNCFormulaZeroRes c0 w0 w1 xWires f0) where
  ctx : WireCtx ([] : List (FregeFormula (n + e))) ([] : List (FregeFormula ((n + e) + 0))) c
  i0 : Nat
  h0 : ctx.b.HasLine i0 (efIff (varAt cv0.cf.outWire) (varAt w0))
  stepsLe : ctx.b.steps.length ≤
    c.gates.length * (2 * cSchemaStep) + cVerifyNCFormulaZero (n + e) f0.size
  symLe : efLinesSymbolSum ctx.b.lines ≤
    c.gates.length * (2 * cWireSym) + cVerifyNCFormulaZeroSym (n + e) f0.size

private noncomputable def buildFlatVerifyOne {n e : Nat} {c : CircBuilder (n + e)}
    {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {c0 : CircBuilder (n + e)} {xWires : Fin (n + e) → Nat}
    {f0 : NCFormula (ZMod 2) (n + e)}
    (cv0 : CircNCFormulaZeroRes c0 w0 w1 xWires f0) (hExt0 : CircExtends cv0.cOut c)
    (hZero0 : f0.evalFormal = 0) : FlatVerifyOne (c := c) cv0 :=
  let fi := buildFlatInitCtx c
  let rV0 := efVerifyNCFormulaZero fi.ctx gw0 gw1 cv0 hExt0 hZero0
  have hSteps : rV0.w.out.b.steps.length ≤
      c.gates.length * (2 * cSchemaStep) + cVerifyNCFormulaZero (n + e) f0.size := by
    have hfi := fi.stepsLe
    have h0 := le_trans rV0.w.stepsBound (Nat.add_le_add_left rV0.hs _)
    omega
  have hSym : efLinesSymbolSum rV0.w.out.b.lines ≤
      c.gates.length * (2 * cWireSym) + cVerifyNCFormulaZeroSym (n + e) f0.size := by
    have hfi := fi.symLe
    have h0 := le_trans rV0.w.symBound (Nat.add_le_add_left rV0.hy _)
    omega
  ⟨rV0.w.out, rV0.w.idx, rV0.w.hasTarget, hSteps, hSym⟩

private noncomputable def buildFlatVerifyPair {n e : Nat} {c : CircBuilder (n + e)}
    {w0 w1 : Nat} (gw0 : IsGateAt c w0 .const0) (gw1 : IsGateAt c w1 .const1)
    {c0 : CircBuilder (n + e)} {xWires : Fin (n + e) → Nat}
    {f0 f1Sub : NCFormula (ZMod 2) (n + e)}
    (cv0 : CircNCFormulaZeroRes c0 w0 w1 xWires f0)
    (cv1 : CircNCFormulaZeroRes cv0.cOut w0 w1 xWires f1Sub)
    (hExt0 : CircExtends cv0.cOut c) (hExt1 : CircExtends cv1.cOut c)
    (hZero0 : f0.evalFormal = 0) (hOne0 : f1Sub.evalFormal = 0) :
    FlatVerifyPair gw0 gw1 cv0 cv1 :=
  let v0 := buildFlatVerifyOne gw0 gw1 cv0 hExt0 hZero0
  let rV1 := efVerifyNCFormulaZero v0.ctx gw0 gw1 cv1 hExt1 hOne0
  have hStepsLe : rV1.w.out.b.steps.length ≤
      c.gates.length * (2 * cSchemaStep) +
      cVerifyNCFormulaZero (n + e) f0.size +
      cVerifyNCFormulaZero (n + e) f1Sub.size := by
    have h0 := v0.stepsLe
    have h1 := le_trans rV1.w.stepsBound (Nat.add_le_add_left rV1.hs _)
    omega
  have hSymLe : efLinesSymbolSum rV1.w.out.b.lines ≤
      c.gates.length * (2 * cWireSym) +
      cVerifyNCFormulaZeroSym (n + e) f0.size +
      cVerifyNCFormulaZeroSym (n + e) f1Sub.size := by
    have h0 := v0.symLe
    have h1 := le_trans rV1.w.symBound (Nat.add_le_add_left rV1.hy _)
    omega
  ⟨rV1.w.out.b, v0.i0, rV1.w.idx, rV1.w.preserve v0.h0, rV1.w.hasTarget,
    hStepsLe, hSymLe⟩

private noncomputable def buildNCExtIPSPhase1 {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) (pk : CircExtIPSPack π) :
    NCExtIPSPhase1 π pk :=
  let hyps := cnf.map clauseToFrege
  let extDefsFin := combinedExtDefs π.extDefs pk.cv1.cOut
  let b0 : EFBuilder hyps extDefsFin := EFBuilder.empty hyps extDefsFin
  let init := efInitWireCtx π.extDefs π.extLen pk.cv1.cOut b0
  let ctx0 := init.1
  have hZero0 : pk.f0.evalFormal = 0 := by rw [pk.hf0Eq]; exact π.zero_eq
  have hOne0 : pk.f1Sub.evalFormal = 0 := by rw [pk.hf1SubEq, pk.hf1Eq]; exact π.one_eq
  let fv := buildFlatVerifyPair pk.gw0 pk.gw1 pk.cv0 pk.cv1 pk.cv1.ext (CircExtends.refl _)
    hZero0 hOne0
  let rep := efReplayFlat π.extLen ctx0 fv.bFlat
  let ctxV := rep.1
  let iV0 := ctx0.b.lines.length + fv.i0
  let iV1 := ctx0.b.lines.length + fv.i1
  have hZ0Flat : ctxV.b.HasLine iV0 (efIff (varAt pk.cv0.cf.outWire) (varAt pk.w0)) := by
    have h1 := rep.2.2.1 fv.h0
    have hCast : castFormFlat (n := n) (e := π.extCount) (g := pk.cv1.cOut.gates.length)
        (efIff (varAt pk.cv0.cf.outWire) (varAt pk.w0)) =
        efIff (varAt pk.cv0.cf.outWire) (varAt pk.w0) := by
      simp [efIff, efAnd, FregeFormula.neg, castFormFlat, castFormFlat_varAt]
    rwa [hCast] at h1
  have hZ1Flat : ctxV.b.HasLine iV1 (efIff (varAt pk.cv1.cf.outWire) (varAt pk.w0)) := by
    have h1 := rep.2.2.1 fv.h1
    have hCast : castFormFlat (n := n) (e := π.extCount) (g := pk.cv1.cOut.gates.length)
        (efIff (varAt pk.cv1.cf.outWire) (varAt pk.w0)) =
        efIff (varAt pk.cv1.cf.outWire) (varAt pk.w0) := by
      simp [efIff, efAnd, FregeFormula.neg, castFormFlat, castFormFlat_varAt]
    rwa [hCast] at h1
  have hStepsLe : ctxV.b.steps.length ≤
      pk.cv1.cOut.gates.length * (4 * cSchemaStep) +
      cVerifyNCFormulaZero (n + π.extCount) pk.f0.size +
      cVerifyNCFormulaZero (n + π.extCount) pk.f1Sub.size := by
    have hi : ctx0.b.steps.length ≤ pk.cv1.cOut.gates.length * (2 * cSchemaStep) := by
      have h0 := init.2.2.1
      simpa [b0, EFBuilder.empty] using h0
    have hrep : ctxV.b.steps.length = ctx0.b.steps.length + fv.bFlat.steps.length :=
      rep.2.2.2.1
    exact ltwef_add_pair_bound fv.stepsLe hi hrep
  have hSymLe : efLinesSymbolSum ctxV.b.lines ≤
      pk.cv1.cOut.gates.length * (4 * cWireSym) +
      cVerifyNCFormulaZeroSym (n + π.extCount) pk.f0.size +
      cVerifyNCFormulaZeroSym (n + π.extCount) pk.f1Sub.size := by
    have hi : efLinesSymbolSum ctx0.b.lines ≤ pk.cv1.cOut.gates.length * (2 * cWireSym) := by
      have h0 := init.2.2.2
      simpa [b0, EFBuilder.empty, efLinesSymbolSum] using h0
    have hrep : efLinesSymbolSum ctxV.b.lines =
        efLinesSymbolSum ctx0.b.lines + efLinesSymbolSum fv.bFlat.lines :=
      rep.2.2.2.2
    exact ltwef_add_pair_bound fv.symLe hi hrep
  ⟨ctxV, iV0, iV1, hZ0Flat, hZ1Flat, hStepsLe, hSymLe⟩

private noncomputable def buildNCExtIPSPhase2 {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) (pk : CircExtIPSPack π)
    (p1 : NCExtIPSPhase1 π pk) :
    { π' : EFProof cnf //
      π'.size ≤ ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 ∧
      π'.symbolSize ≤ ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 ∧
      PNP.IdealProofSystem.efDerivSymbolSize π' ≤
        ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 } := by
  let extDefsFin := combinedExtDefs π.extDefs pk.cv1.cOut
  have hw0Root : NCFormulaWireAt pk.cv1.cOut pk.w0 pk.w1 pk.xWires
      (substFormula (ncExtIPSZeroSubst (ZMod 2) (n + π.extCount) cnf.length
        π.extCount π.commPairs.length) π.cert) pk.cv0.cf.outWire := by
    rw [← pk.hf0Eq]
    exact pk.cv0.cf.wireAt.mono (pk.cv0.extCf.trans (pk.cv0.extSt.trans pk.cv1.ext))
  have hw1SubRoot : NCFormulaWireAt pk.cv1.cOut pk.w0 pk.w1 pk.xWires
      (NCFormula.add (substFormula (ncExtIPSAxiomSubst (ZMod 2) cnf π.extDefs π.commPairs) π.cert)
        (.neg (.const 1))) pk.cv1.cf.outWire := by
    have h1 := pk.cv1.cf.wireAt.mono (pk.cv1.extCf.trans pk.cv1.extSt)
    simpa only [pk.hf1SubEq, pk.hf1Eq, NCFormula.sub, NCFormula.one] using h1
  let ⟨⟨wF1, wOne⟩, hwF1, hwOne, gwSub⟩ := unpackWireXor hw1SubRoot
  have hw1Eq : wOne = pk.w1 := by simpa [NCFormulaWireAt, z2Wire_one_eq] using hwOne
  have gwSub' : IsGateAt pk.cv1.cOut pk.cv1.cf.outWire (.xor wF1 pk.w1) := by
    simpa [hw1Eq] using gwSub
  let rCongr := efSubstCongr π p1.ctxV pk.gw0 pk.gw1 pk.hxId π.cert hw0Root hwF1
  let hZ0 : rCongr.w.out.b.HasLine p1.iV0 (efIff (varAt pk.cv0.cf.outWire) (varAt pk.w0)) :=
    rCongr.w.preserve p1.hZ0Flat
  let hZ1 : rCongr.w.out.b.HasLine p1.iV1 (efIff (varAt pk.cv1.cf.outWire) (varAt pk.w0)) :=
    rCongr.w.preserve p1.hZ1Flat
  let rClose := efCloseContradictionChain π pk rCongr.w.out gwSub' hZ0 hZ1 rCongr.w.hasTarget
  let fin := efFinishFalsum rClose.w.out.b rClose.w.hasTarget
  let bFin := fin.1
  have hLenFin : extDefsFin.length = π.extCount + pk.cv1.cOut.gates.length :=
    combinedExtDefs_length π.extDefs π.extLen pk.cv1.cOut
  have hValidFin : extDefsValid n (π.extCount + pk.cv1.cOut.gates.length) 0 extDefsFin = true :=
    combinedExtDefs_valid π.extDefs π.extLen π.extValid pk.cv1.cOut
  let π' : EFProof cnf := bFin.toDeriv hLenFin hValidFin fin.2.1 fin.2.2.1
  refine ⟨π', ?_⟩
  let Z := π.size + cnfSize cnf + n + 2
  have hZ : 2 ≤ Z := by dsimp only [Z]; omega
  have hExtSumDef : (π.extDefs.map FregeFormula.formSize).sum ≤ Z := by
    dsimp only [Z, NCFormulaExtIPSProof.size]; omega
  have hExtLe : π.extCount ≤ (π.extDefs.map FregeFormula.formSize).sum := by
    have h1 := list_sum_formSize_pos_length π.extDefs
    have h2 := π.extLen
    omega
  have hCert : π.cert.size ≤ Z := by dsimp only [Z, NCFormulaExtIPSProof.size]; omega
  have hN1 : n + π.extCount + 1 ≤ 2 * Z := by dsimp only [Z]; omega
  have hf0 : pk.f0.size ≤ Z := le_trans pk.f0SizeLe (by dsimp only [Z]; omega)
  have hf1 : pk.f1Sub.size ≤ 23 * Z ^ 2 := pk.f1SubSizeLe
  have hExtDefSym : efLinesSymbolSum extDefsFin ≤
      (π.extDefs.map FregeFormula.formSize).sum + 9 * pk.cv1.cOut.gates.length := by
    have h1 : efLinesSymbolSum extDefsFin ≤
        efLinesSymbolSum π.extDefs + 9 * pk.cv1.cOut.gates.length :=
      efLinesSymbolSum_combinedExtDefs π.extDefs pk.cv1.cOut
    have hπ := sum_formSize_eq_efLinesSymbolSum π.extDefs
    omega
  have hStepsTot : bFin.steps.length ≤
      pk.cv1.cOut.gates.length * (4 * cSchemaStep) +
      cVerifyNCFormulaZero (n + π.extCount) pk.f0.size +
      cVerifyNCFormulaZero (n + π.extCount) pk.f1Sub.size +
      π.cert.size * (10 * Z * cRuleStep) + 6 * cRuleStep + 3 := by
    have h1 := p1.stepsLe
    have h2 : rCongr.w.out.b.steps.length ≤
        p1.ctxV.b.steps.length + π.cert.size * (10 * Z * cRuleStep) := by
      simpa only [Z] using le_trans rCongr.w.stepsBound (Nat.add_le_add_left rCongr.hs _)
    have h3 : rClose.w.out.b.steps.length ≤ rCongr.w.out.b.steps.length + 6 * cRuleStep :=
      le_trans rClose.w.stepsBound (Nat.add_le_add_left rClose.hs _)
    have h4 : bFin.steps.length ≤ rClose.w.out.b.steps.length + 3 := fin.2.2.2.1
    omega
  have hLinesTot : efLinesSymbolSum bFin.lines ≤
      pk.cv1.cOut.gates.length * (4 * cWireSym) +
      cVerifyNCFormulaZeroSym (n + π.extCount) pk.f0.size +
      cVerifyNCFormulaZeroSym (n + π.extCount) pk.f1Sub.size +
      π.cert.size * (10 * Z * cRuleSymM (52 * Z)) + 6 * cRuleSym + 9 := by
    have h1 := p1.symLe
    have h2 : efLinesSymbolSum rCongr.w.out.b.lines ≤
        efLinesSymbolSum p1.ctxV.b.lines + π.cert.size * (10 * Z * cRuleSymM (52 * Z)) := by
      simpa only [Z] using le_trans rCongr.w.symBound (Nat.add_le_add_left rCongr.hy _)
    have h3 : efLinesSymbolSum rClose.w.out.b.lines ≤
        efLinesSymbolSum rCongr.w.out.b.lines + 6 * cRuleSym :=
      le_trans rClose.w.symBound (Nat.add_le_add_left rClose.hy _)
    have h4 : efLinesSymbolSum bFin.lines ≤ efLinesSymbolSum rClose.w.out.b.lines + 9 :=
      fin.2.2.2.2
    omega
  have hMain := ncExtIPS_to_ef_sum_bound Z (π.extDefs.map FregeFormula.formSize).sum
    π.cert.size pk.cv1.cOut.gates.length n π.extCount hZ hExtLe hExtSumDef hCert
    pk.gatesBound hN1 hf0 hf1 hExtDefSym hStepsTot hLinesTot
  have hSizeEq : π'.size = (π.extCount + pk.cv1.cOut.gates.length) + bFin.steps.length := rfl
  have hSymEq : π'.symbolSize = efLinesSymbolSum extDefsFin + efLinesSymbolSum bFin.lines := by
    dsimp only [EFProof.symbolSize, EFDeriv.symbolSize, π', EFBuilder.toDeriv]
    rw [← efLinesSymbolSum_eq_fregeListFormSize, ← efLinesSymbolSum_eq_fregeListFormSize,
      ← bFin.lines_eq]
  have hIdealEq : PNP.IdealProofSystem.efDerivSymbolSize π' =
      π'.symbolSize + π'.size + 1 := efProof_idealSymbolSize_eq π'
  refine ⟨?_, ?_, ?_⟩
  · rw [hSizeEq]; exact hMain.1
  · rw [hSymEq]; exact le_trans (by omega) hMain.2
  · rw [hIdealEq, hSymEq, hSizeEq]; exact hMain.2

private noncomputable def ncFormulaExtIPS_f2_to_ef_with_bounds {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) :
    { π' : EFProof cnf //
      π'.size ≤ ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 ∧
      π'.symbolSize ≤ ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 ∧
      PNP.IdealProofSystem.efDerivSymbolSize π' ≤
        ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 } :=
  let pk := buildCircExtIPSPack π
  buildNCExtIPSPhase2 π pk (buildNCExtIPSPhase1 π pk)

/-- **Li–Tzameret–Wang Converse Compiler (`NCFormula-ExtIPS_{𝔽₂} → EF`):**
constructively compiles any `NCFormulaExtIPSProof (ZMod 2) cnf` into an Extended Frege
refutation `EFProof cnf` via Tseitin circuit verification of the homogeneous `𝔽₂` ABP and
Raz–Shpilka PIT certificate. -/
def ncFormulaExtIPS_f2_to_ef {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) : EFProof cnf :=
  (ncFormulaExtIPS_f2_to_ef_with_bounds π).1

/-- Polynomial symbol-size bound for `ncFormulaExtIPS_f2_to_ef`. -/
theorem ncFormulaExtIPS_f2_to_ef_symbolSize_bound {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) :
    (ncFormulaExtIPS_f2_to_ef π).symbolSize ≤
      ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 :=
  (ncFormulaExtIPS_f2_to_ef_with_bounds π).2.2.1

/-- Polynomial line/extension-count bound for `ncFormulaExtIPS_f2_to_ef`. -/
theorem ncFormulaExtIPS_f2_to_ef_size_bound {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) :
    (ncFormulaExtIPS_f2_to_ef π).size ≤
      ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 :=
  (ncFormulaExtIPS_f2_to_ef_with_bounds π).2.1

/-- Polynomial `IdealProofSystem` symbol-size bound for `ncFormulaExtIPS_f2_to_ef`. -/
theorem ncFormulaExtIPS_f2_to_ef_idealSymbolSize_bound {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof (ZMod 2) cnf) :
    PNP.IdealProofSystem.efDerivSymbolSize (ncFormulaExtIPS_f2_to_ef π) ≤
      ltwefSimConst * (π.size + cnfSize cnf + n + 2) ^ 11 :=
  (ncFormulaExtIPS_f2_to_ef_with_bounds π).2.2.2

/-- **Extended Frege `p`-Simulates `NCFormula-ExtIPS_{𝔽₂}` (Symbol Size, Cook–Reckhow):**
`PNP.ExtendedResAndPR.efSymbolSystem` polynomially simulates `ncFormulaExtIPSSystem (ZMod 2)`. -/
theorem ef_p_simulates_ncFormulaExtIPS_f2 :
    PSimulates PNP.ExtendedResAndPR.efSymbolSystem (ncFormulaExtIPSSystem (ZMod 2)) :=
  ⟨ltwefSimConst, 11, fun π =>
    ⟨ncFormulaExtIPS_f2_to_ef π, ncFormulaExtIPS_f2_to_ef_symbolSize_bound π⟩⟩

/-- **Extended Frege `p`-Simulates `NCFormula-ExtIPS_{𝔽₂}` (Line/Extension Count `efSystem`):**
`efSystem` polynomially simulates `ncFormulaExtIPSSystem (ZMod 2)`. -/
theorem ef_step_p_simulates_ncFormulaExtIPS_f2 :
    PSimulates efSystem (ncFormulaExtIPSSystem (ZMod 2)) :=
  ⟨ltwefSimConst, 11, fun π =>
    ⟨ncFormulaExtIPS_f2_to_ef π, ncFormulaExtIPS_f2_to_ef_size_bound π⟩⟩

/-- **Extended Frege `p`-Simulates `NCFormula-ExtIPS_{𝔽₂}` (`IdealProofSystem.efSymbolSystem`).** -/
theorem idealEF_p_simulates_ncFormulaExtIPS_f2 :
    PSimulates PNP.IdealProofSystem.efSymbolSystem (ncFormulaExtIPSSystem (ZMod 2)) :=
  ⟨ltwefSimConst, 11, fun π =>
    ⟨ncFormulaExtIPS_f2_to_ef π, ncFormulaExtIPS_f2_to_ef_idealSymbolSize_bound π⟩⟩

/-- **Reverse Simulation `NCFormula-IPS_{𝔽₂} ≤_p EF` (`ncFormulaIPS_f2_p_simulates_in_ef`):**
Extended Frege (`efSymbolSystem`, `efSystem`, and `IdealProofSystem.efSymbolSystem`)
polynomially simulates pure (extension-free) `NCFormula-IPS` over `𝔽₂`. -/
theorem ncFormulaIPS_f2_p_simulates_in_ef :
    PSimulates PNP.ExtendedResAndPR.efSymbolSystem (ncFormulaIPSSystem (ZMod 2)) ∧
    PSimulates efSystem (ncFormulaIPSSystem (ZMod 2)) ∧
    PSimulates PNP.IdealProofSystem.efSymbolSystem (ncFormulaIPSSystem (ZMod 2)) := by
  have hsz : ∀ {n : Nat} {cnf : CNF n} (π : NCFormulaIPSProof (ZMod 2) cnf),
      (ncFormulaIPSToExtIPS π).size = π.size := fun π => by
    simp [NCFormulaExtIPSProof.size, NCFormulaIPSProof.size, ncFormulaIPSToExtIPS]
  refine ⟨⟨ltwefSimConst, 11, fun π => ?_⟩, ⟨ltwefSimConst, 11, fun π => ?_⟩,
      ⟨ltwefSimConst, 11, fun π => ?_⟩⟩
  · refine ⟨ncFormulaExtIPS_f2_to_ef (ncFormulaIPSToExtIPS π), ?_⟩
    have h1 := ncFormulaExtIPS_f2_to_ef_symbolSize_bound (ncFormulaIPSToExtIPS π)
    rwa [hsz π] at h1
  · refine ⟨ncFormulaExtIPS_f2_to_ef (ncFormulaIPSToExtIPS π), ?_⟩
    have h1 := ncFormulaExtIPS_f2_to_ef_size_bound (ncFormulaIPSToExtIPS π)
    rwa [hsz π] at h1
  · refine ⟨ncFormulaExtIPS_f2_to_ef (ncFormulaIPSToExtIPS π), ?_⟩
    have h1 := ncFormulaExtIPS_f2_to_ef_idealSymbolSize_bound (ncFormulaIPSToExtIPS π)
    rwa [hsz π] at h1

end ReverseCompiler

/-! ## Section 3: Bidirectional `≡_p` Equivalences, Boundedness, and `HardFor` Transfers -/

section EquivalenceAndHardness

/-- Polynomial boundedness of a `CNFProofSystem` measured in total CNF formula size `cnfSize cnf + n`. -/
def PolyBoundedCNFSize (P : CNFProofSystem) : Prop :=
  ∃ c d : Nat, ∀ (n : Nat) (cnf : CNF n), cnf.Unsatisfiable →
    ∃ π : P.Proof cnf, P.size π ≤ c * (cnfSize cnf + n + 2) ^ d

/-- `PolyBoundedCNFSize` is invariant under mutual `BussFregePHP.PSimulates` equivalence. -/
theorem polyBoundedCNFSize_iff_of_pEquiv {S T : CNFProofSystem}
    (hST : PSimulates S T) (hTS : PSimulates T S) :
    PolyBoundedCNFSize S ↔ PolyBoundedCNFSize T := by
  have aux : ∀ {A B : CNFProofSystem}, PSimulates A B →
      PolyBoundedCNFSize B → PolyBoundedCNFSize A := by
    intro A B ⟨c2, k2, hAB⟩ ⟨c1, k1, hB⟩
    let d := max k1 1 * k2
    refine ⟨c2 * (c1 + 2) ^ k2, d, fun n cnf hunsat => ?_⟩
    obtain ⟨πB, hπB⟩ := hB n cnf hunsat
    obtain ⟨πA, hπA⟩ := hAB πB
    let X := cnfSize cnf + n + 2
    have hX : 2 ≤ X := by dsimp only [X]; omega
    have hX1 : 1 ≤ X ^ max k1 1 := Nat.one_le_pow _ X (by omega)
    have hk1 : k1 ≤ max k1 1 := le_max_left k1 1
    have h1 : B.size πB + X ≤ c1 * X ^ max k1 1 + X := by
      have hpow := Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right (by omega : 1 ≤ X) hk1)
      exact Nat.add_le_add_right (le_trans hπB hpow) _
    have hXle : X ≤ X ^ max k1 1 := Nat.le_self_pow (by have := le_max_right k1 1; omega) X
    have h2 : B.size πB + X ≤ (c1 + 2) * X ^ max k1 1 := by
      have h2' : c1 * X ^ max k1 1 + X ≤ c1 * X ^ max k1 1 + 2 * X ^ max k1 1 := by omega
      calc B.size πB + X ≤ c1 * X ^ max k1 1 + X := h1
        _ ≤ c1 * X ^ max k1 1 + 2 * X ^ max k1 1 := h2'
        _ = (c1 + 2) * X ^ max k1 1 := by ring
    have hpow2 : (B.size πB + X) ^ k2 ≤ ((c1 + 2) * X ^ max k1 1) ^ k2 :=
      Nat.pow_le_pow_left h2 k2
    have hmulpow : ((c1 + 2) * X ^ max k1 1) ^ k2 = (c1 + 2) ^ k2 * X ^ d := by
      dsimp only [d]; rw [Nat.mul_pow, ← Nat.pow_mul]
    have h3 : A.size πA ≤ c2 * (c1 + 2) ^ k2 * X ^ d := by
      have hB' : B.size πB + cnfSize cnf + n + 2 = B.size πB + X := by
        dsimp only [X]; omega
      rw [hB'] at hπA
      exact le_trans hπA (le_trans (Nat.mul_le_mul_left c2 (hmulpow ▸ hpow2)) (by
        rw [Nat.mul_assoc]))
    exact ⟨πA, h3⟩
  exact ⟨aux hTS, aux hST⟩

/-- Transfer `HardFor` downward along `PNP.BussFregePHP.PSimulates`. -/
theorem hardFor_of_bussPSimulates {Q P : CNFProofSystem}
    (hsim : PSimulates Q P) {g : PCGen} (h : HardFor Q g) :
    HardFor P g := by
  obtain ⟨c2, k2, hQP⟩ := hsim
  intro c1 d1
  let d' := max d1 1 * k2
  obtain ⟨n₀, hn₀⟩ := h (c2 * (c1 + 14) ^ k2) d'
  refine ⟨n₀, fun n hn b hb π => Nat.lt_of_not_le fun hle => ?_⟩
  obtain ⟨π', hπ'⟩ := hQP π
  let T := g.tauSize n + 1
  have hT1 : 1 ≤ T := by dsimp only [T]; omega
  have hTpow : 1 ≤ T ^ max d1 1 := Nat.one_le_pow _ T hT1
  have hLen := g.tauCNF_length_le n b
  have hWidth : ∀ cl ∈ tauCNF (g.circ n) b, cl.length + 1 ≤ 4 := fun cl hcl => by
    have := tauCNF_width_le (g.circ n) b cl hcl; omega
  have hCnf : cnfSize (tauCNF (g.circ n) b) ≤ 12 * g.tauSize n := by
    have hc := cnfSize_le 4 (tauCNF (g.circ n) b) hWidth
    calc cnfSize (tauCNF (g.circ n) b) ≤ (tauCNF (g.circ n) b).length * 4 := hc
      _ ≤ (3 * g.tauSize n) * 4 := Nat.mul_le_mul_right 4 hLen
      _ = 12 * g.tauSize n := by ring
  have hVar : (g.circ n).inLen + (g.circ n).gates.length ≤ g.tauSize n := by
    dsimp only [PCGen.tauSize]; omega
  have hExtra : cnfSize (tauCNF (g.circ n) b) +
      ((g.circ n).inLen + (g.circ n).gates.length) + 2 ≤ 14 * T := by
    dsimp only [T]; omega
  have hTle : T ≤ T ^ max d1 1 := Nat.le_self_pow (by have := le_max_right d1 1; omega) T
  have hSum : P.size π + cnfSize (tauCNF (g.circ n) b) +
      ((g.circ n).inLen + (g.circ n).gates.length) + 2 ≤ (c1 + 14) * T ^ max d1 1 := by
    have hP : P.size π ≤ c1 * T ^ max d1 1 :=
      le_trans hle (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right hT1 (le_max_left d1 1)))
    have hE : cnfSize (tauCNF (g.circ n) b) +
        ((g.circ n).inLen + (g.circ n).gates.length) + 2 ≤ 14 * T ^ max d1 1 :=
      le_trans hExtra (Nat.mul_le_mul_left 14 hTle)
    calc P.size π + cnfSize (tauCNF (g.circ n) b) +
          ((g.circ n).inLen + (g.circ n).gates.length) + 2
        ≤ c1 * T ^ max d1 1 + 14 * T ^ max d1 1 := by omega
      _ = (c1 + 14) * T ^ max d1 1 := by ring
  have hBound : Q.size π' ≤ c2 * (c1 + 14) ^ k2 * T ^ d' := by
    have hpow := Nat.pow_le_pow_left hSum k2
    have hmul : ((c1 + 14) * T ^ max d1 1) ^ k2 = (c1 + 14) ^ k2 * T ^ d' := by
      dsimp only [d']; rw [Nat.mul_pow, ← Nat.pow_mul]
    calc Q.size π' ≤ c2 * (P.size π + cnfSize (tauCNF (g.circ n) b) +
          ((g.circ n).inLen + (g.circ n).gates.length) + 2) ^ k2 := hπ'
      _ ≤ c2 * ((c1 + 14) ^ k2 * T ^ d') := Nat.mul_le_mul_left c2 (hmul ▸ hpow)
      _ = c2 * (c1 + 14) ^ k2 * T ^ d' := by rw [Nat.mul_assoc]
  exact absurd (hn₀ n hn b hb π') (Nat.not_lt.mpr hBound)

/-- **`NCFormula-ExtIPS_{𝔽₂} ≡_p EF ≡_p ER`:**
`ncFormulaExtIPSSystem (ZMod 2)`, Extended Frege (`efSymbolSystem`), and Tseitin Extended
Resolution (`erSystem`) mutually `p`-simulate one another. -/
theorem li_tzameret_wang_ncFormulaExtIPS_equiv_ef :
    (PSimulates (ncFormulaExtIPSSystem (ZMod 2)) PNP.ExtendedResAndPR.efSymbolSystem ∧
      PSimulates PNP.ExtendedResAndPR.efSymbolSystem (ncFormulaExtIPSSystem (ZMod 2))) ∧
    (PSimulates (ncFormulaExtIPSSystem (ZMod 2)) erSystem ∧
      PSimulates erSystem (ncFormulaExtIPSSystem (ZMod 2))) :=
  ⟨⟨ncFormulaExtIPS_p_simulates_ef (ZMod 2), ef_p_simulates_ncFormulaExtIPS_f2⟩,
   ⟨ncFormulaExtIPS_p_simulates_er (ZMod 2),
     PNP.IdealProofSystem.pSimulates_trans er_p_equiv_ef.2 ef_p_simulates_ncFormulaExtIPS_f2⟩⟩

/-- **Li–Tzameret–Wang Equivalence Package (`li_tzameret_wang_ncFormulaIPS_equiv_ef`):**
unites:
1. Full bidirectional `≡_p` between `NCFormula-ExtIPS_{𝔽₂}`, Extended Frege (`efSymbolSystem`),
   and Extended Resolution (`erSystem`), together with `EF ≡_p SF ≡_p SF₀₁ ≡_p CF` (`PForm`).
2. The deterministic extension-free sandwich `TreeRes, DAGRes, PK-Frege, Frege ≤_p NCFormula-IPS_{𝔽₂} ≤_p EF`
   via Raz–Shpilka PIT.
3. Exact equivalence of `PolyBoundedCNFSize` across `NCFormula-ExtIPS_{𝔽₂}`, `EF`, and `ER`,
   plus `ef_poly_bounded_iff_sf_poly_bounded`. -/
theorem li_tzameret_wang_ncFormulaIPS_equiv_ef :
    (PSimulates (ncFormulaExtIPSSystem (ZMod 2)) PNP.ExtendedResAndPR.efSymbolSystem ∧
      PSimulates PNP.ExtendedResAndPR.efSymbolSystem (ncFormulaExtIPSSystem (ZMod 2))) ∧
    (PSimulates (ncFormulaExtIPSSystem (ZMod 2)) erSystem ∧
      PSimulates erSystem (ncFormulaExtIPSSystem (ZMod 2))) ∧
    (PSimulates (ncFormulaIPSSystem (ZMod 2)) PNP.IdealProofSystem.fregeSymbolSystem ∧
      PSimulates PNP.ExtendedResAndPR.efSymbolSystem (ncFormulaIPSSystem (ZMod 2))) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : SFDeriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : PForm} (π : SFDeriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : CFDeriv goal, π'.proofSize ≤ efToCFConst * (π.proofSize + 1)) ∧
      (∀ {goal : PForm} (π : CFDeriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ cfToEFConst * (π.proofSize + goal.formSize + 1) ^ 2)) ∧
    (PolyBoundedCNFSize (ncFormulaExtIPSSystem (ZMod 2)) ↔
      PolyBoundedCNFSize PNP.ExtendedResAndPR.efSymbolSystem) :=
  ⟨li_tzameret_wang_ncFormulaExtIPS_equiv_ef.1,
   li_tzameret_wang_ncFormulaExtIPS_equiv_ef.2,
   ⟨ncFormulaIPS_p_simulates_fregeSymbol (ZMod 2), ncFormulaIPS_f2_p_simulates_in_ef.1⟩,
   ef_p_equiv_sf,
   ef_p_equivalent_cf,
   polyBoundedCNFSize_iff_of_pEquiv
     (ncFormulaExtIPS_p_simulates_ef (ZMod 2)) ef_p_simulates_ncFormulaExtIPS_f2⟩

/-- `NCFormula-ExtIPS_{𝔽₂}` is polynomially bounded on `UNSAT` CNFs iff Extended Frege (`efSymbolSystem`)
and Extended Resolution (`erSystem`) are. -/
theorem ncFormulaExtIPS_polyBounded_iff_ef_polyBounded :
    (PolyBoundedCNFSize (ncFormulaExtIPSSystem (ZMod 2)) ↔
      PolyBoundedCNFSize PNP.ExtendedResAndPR.efSymbolSystem) ∧
    (PolyBoundedCNFSize PNP.ExtendedResAndPR.efSymbolSystem ↔ PolyBoundedCNFSize erSystem) :=
  ⟨polyBoundedCNFSize_iff_of_pEquiv
     (ncFormulaExtIPS_p_simulates_ef (ZMod 2)) ef_p_simulates_ncFormulaExtIPS_f2,
   polyBoundedCNFSize_iff_of_pEquiv er_p_equiv_ef.1 er_p_equiv_ef.2⟩

/-- A proof complexity generator `g : PCGen` is hard for `NCFormula-ExtIPS_{𝔽₂}` if and only if
it is hard for Extended Frege (`efSymbolSystem`), and hardness for `efSymbolSystem` implies hardness
for `erSystem` and pure `NCFormula-IPS_{𝔽₂}`. -/
theorem ncFormulaExtIPS_hardFor_iff_ef_hardFor (g : PCGen) :
    (HardFor (ncFormulaExtIPSSystem (ZMod 2)) g ↔
      HardFor PNP.ExtendedResAndPR.efSymbolSystem g) ∧
    (HardFor PNP.ExtendedResAndPR.efSymbolSystem g →
      HardFor erSystem g ∧ HardFor (ncFormulaIPSSystem (ZMod 2)) g) :=
  ⟨⟨fun h => hardFor_of_bussPSimulates (ncFormulaExtIPS_p_simulates_ef (ZMod 2)) h,
    fun h => hardFor_of_bussPSimulates ef_p_simulates_ncFormulaExtIPS_f2 h⟩,
   fun h => ⟨hardFor_of_bussPSimulates er_p_equiv_ef.1 h,
     hardFor_of_bussPSimulates ncFormulaIPS_f2_p_simulates_in_ef.1 h⟩⟩

end EquivalenceAndHardness

/-! ## Section 4: Complete Five-Tier Algebraic `IPS` Hierarchy Atlas -/

section GrandAtlas

/-- **Complete 5-Tier Algebraic `IPS` & Extended Frege Hierarchy Atlas (`algebraic_ips_and_ef_grand_atlas`):**
unites all five tiers of algebraic and propositional proof complexity:
1. **Tier 1 (`NS_ℚ, PC_ℚ ⊊_p FixedOrder-ROABP-IPS_LIN_ℚ ⊆_p ROABP-IPS_LIN_ℚ`)**:
   exponential separations via `FPHP_n^{n+1}` (`fstw_restricted_ips_hierarchy_atlas`).
2. **Tier 2 (`ROABP-IPS_LIN_ℚ, Depth3-ΣΠΣ-IPS_LIN_ℚ(d), Multilinear-ΣΠΣ-IPS_LIN_ℚ ⊊_p IPS_LIN_ℚ`)**:
   exponential separations against general linear `IPS` via `Subset-Sum`.
3. **Tier 3 (Li–Tzameret–Wang Non-Commutative Frontier via Raz–Shpilka PIT)**:
   - Deterministic polynomial-time Raz–Shpilka PIT verifier (`ncFormulaIPS_is_cook_reckhow_system`),
   - `TreeRes, DAGRes, PK-Frege, Frege ≤_p NCFormula-IPS_{𝔽₂} ≤_p EF`,
   - Exact bidirectional equivalence `NCFormula-ExtIPS_{𝔽₂} ≡_p EF ≡_p ER ≡_p SF ≡_p CF`.
4. **Tier 4 (Polynomial-Boundedness & Generator Hardness Invariance)**:
   `PolyBoundedCNFSize` equivalence across `NCFormula-ExtIPS_{𝔽₂}`, `EF`, `ER`,
   `ef_poly_bounded_iff_sf_poly_bounded`, and `HardFor` transfer on every `PCGen`.
5. **Tier 5 (General Commutative `IPS_F` vs. `VP ≠ VNP` Frontier)**:
   `IPS_R` `p`-simulating `EF`, `Frege`, `PK-Frege`, explicit `O(n^3)` `IPS Rat` refutations of
   `PHP_n`, unconditional separations from `TreeRes`, `DAGRes`, and `AC⁰-PK-Frege`, Valiant's
   `permanent_in_vnp`, conditional `RequiresSuperpolyIPS R F → VP ≠ VNP`, and
   `CookReckhow` / `InNP unSatWord` optimality bridge (`ips_hierarchy_synthesis`). -/
theorem algebraic_ips_and_ef_grand_atlas :
    (StrictlyPDominatesCircuit (fixedOrderROABPIPSCircuitSystem ℚ) (nsCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (roabpIPSLinCircuitSystem ℚ) (nsCircuitSystem ℚ) ∧
      ¬ PSimulatesCircuit (pcCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
      ¬ PSimulatesCircuit (pcCircuitSystem ℚ) (roabpIPSLinCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (pcCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (nsCircuitSystem ℚ)) ∧
    (PSimulatesCircuit (roabpIPSLinCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (fixedOrderROABPIPSCircuitSystem ℚ) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (roabpIPSLinCircuitSystem ℚ) ∧
      (∀ d : Nat,
        StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (depth3SPSIPSLinCircuitSystem ℚ d)) ∧
      StrictlyPDominatesCircuit (linearIPSCircuitSystem ℚ) (multilinearSPSIPSLinCircuitSystem ℚ)) ∧
    (PSimulates (ncFormulaIPSSystem (ZMod 2)) treeResSystem ∧
      PSimulates (ncFormulaIPSSystem (ZMod 2)) dagResSystem ∧
      PSimulates (ncFormulaIPSSystem (ZMod 2)) pkFregeSystem ∧
      PSimulates (ncFormulaIPSSystem (ZMod 2)) PNP.IdealProofSystem.fregeSymbolSystem ∧
      PSimulates PNP.ExtendedResAndPR.efSymbolSystem (ncFormulaIPSSystem (ZMod 2)) ∧
      PSimulates (ncFormulaExtIPSSystem (ZMod 2)) PNP.ExtendedResAndPR.efSymbolSystem ∧
      PSimulates PNP.ExtendedResAndPR.efSymbolSystem (ncFormulaExtIPSSystem (ZMod 2)) ∧
      PSimulates (ncFormulaExtIPSSystem (ZMod 2)) erSystem ∧
      PSimulates erSystem (ncFormulaExtIPSSystem (ZMod 2))) ∧
    ((PolyBoundedCNFSize (ncFormulaExtIPSSystem (ZMod 2)) ↔
        PolyBoundedCNFSize PNP.ExtendedResAndPR.efSymbolSystem) ∧
      (∀ F : Nat → PForm,
        ((∃ c d : Nat, ∀ n, ∃ π : PEFDeriv [] (F n), π.proofSize ≤ c * (n + 1) ^ d) ↔
         (∃ c d : Nat, ∀ n, ∃ π : SFDeriv (F n), π.proofSize ≤ c * (n + 1) ^ d))) ∧
      (∀ g : PCGen,
        (HardFor (ncFormulaExtIPSSystem (ZMod 2)) g ↔
          HardFor PNP.ExtendedResAndPR.efSymbolSystem g))) ∧
    ((∀ (R : Type) [CommRing R] [Nontrivial R],
        PSimulates (PNP.IdealProofSystem.ipsCNFSystem R) PNP.IdealProofSystem.efSymbolSystem ∧
        PSimulates (PNP.IdealProofSystem.ipsCNFSystem R) PNP.IdealProofSystem.fregeSymbolSystem ∧
        PSimulates (PNP.IdealProofSystem.ipsCNFSystem R) pkFregeSystem) ∧
      (∀ n : Nat, ∃ π : PNP.IdealProofSystem.IPSProof Rat
          (PNP.IdealProofSystem.cnfToPolySystem Rat (PNP.PigeonholeTreeResolution.phpCNF n)),
        π.size ≤ 49 * (n + 2) ^ 3) ∧
      (∀ (R : Type) [CommRing R],
        PNP.IdealProofSystem.InVNP R (PNP.IdealProofSystem.permanentFamily R)) ∧
      (∀ (R : Type) [CommRing R] (F : PNP.IdealProofSystem.ExplicitUnsatCNFFamily),
        (PNP.IdealProofSystem.RequiresSuperpolyIPS R F →
          PNP.IdealProofSystem.VNPNotInAlgPolySize R ∧ PNP.IdealProofSystem.VPNeVNP R) ∧
        (PNP.IdealProofSystem.RequiresSuperpolyPolyDegIPS R F →
          PNP.IdealProofSystem.VPNeVNP R))) :=
  let hFSTW := fstw_restricted_ips_hierarchy_atlas
  let hIPS := PNP.IdealProofSystem.ips_hierarchy_synthesis
  ⟨⟨hFSTW.1, hFSTW.2.1, hFSTW.2.2.1, hFSTW.2.2.2.1, hFSTW.2.2.2.2.1, hFSTW.2.2.2.2.2.1⟩,
   ⟨hFSTW.2.2.2.2.2.2.1, hFSTW.2.2.2.2.2.2.2.1, hFSTW.2.2.2.2.2.2.2.2.1,
     hFSTW.2.2.2.2.2.2.2.2.2.1, hFSTW.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨ncFormulaIPS_p_simulates_treeRes (ZMod 2), ncFormulaIPS_p_simulates_dagRes (ZMod 2),
     ncFormulaIPS_p_simulates_pkFrege (ZMod 2), ncFormulaIPS_p_simulates_fregeSymbol (ZMod 2),
     ncFormulaIPS_f2_p_simulates_in_ef.1,
     li_tzameret_wang_ncFormulaExtIPS_equiv_ef.1.1,
     li_tzameret_wang_ncFormulaExtIPS_equiv_ef.1.2,
     li_tzameret_wang_ncFormulaExtIPS_equiv_ef.2.1,
     li_tzameret_wang_ncFormulaExtIPS_equiv_ef.2.2⟩,
   ⟨ncFormulaExtIPS_polyBounded_iff_ef_polyBounded.1,
     fun F => (ef_poly_bounded_iff_sf_poly_bounded F).1,
     fun g => (ncFormulaExtIPS_hardFor_iff_ef_hardFor g).1⟩,
   ⟨hIPS.1, hIPS.2.1, hIPS.2.2.2.2.2.1, hIPS.2.2.2.2.2.2.1⟩⟩

end GrandAtlas

end PNP.LiTzameretWang

end



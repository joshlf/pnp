/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.V0AndV1LocalSearchWitnessing
import PNP.V0ExtSubstCong

/-!
# Search-Principle Extensions (`V⁰ + LOCAL-SEARCH`, `SoD`, `EoL`) and `V¹` `LOCAL-SEARCH`

This module splits out Sections 3 and 4 of `PNP.V0AndV1LocalSearchWitnessing` for the
second-order Kołodziejczyk–Nguyen–Thapen (*Ann. Pure Appl. Logic* 162(6):419–445, 2011) and Cook–Morioka
(*Arch. Math. Logic* 44(6):711–747, 2005, `doi:10.1007/s00153-005-0282-2`) formalization:

1. **Exact-Length `LOCAL-SEARCH` & Search-Principle Calculi (`Section 1`):**
   Defines `LocalSearchAC0Instance.exactLenVer` (`exactLen_equiv_toSearchProblem`),
   `SoDAC0Instance.paddedVer`, the search-principle sequent calculus `SOPlusSearchProof P`
   for `P ∈ {.localSearch, .sod, .eol}` (`soPlusSearchProof_sound`), proves `V⁰ ⊢ SoD`
   (`v0Calc_proves_sod`), and translates `SOPlusSearchProof .sod ⊆ SOPlusSearchProof .localSearch`.
2. **`V¹ ⊢ LOCAL-SEARCH` (`Section 2`):** Proves the syntactic `V0ExtProof` string-substitution
   bridges `v0Ext_substStr_idStrDef_iff`, `v0Ext_def_substStr_rename`, and `v0Ext_substStr_substNumVar_iff`,
   then derives exact-length `LOCAL-SEARCH` totality inside `V¹` (`v1_proves_localSearch_exact`) by a single
   `Σ^B_1`-induction on the cost potential `c + i ≤ costBound`, and translates every `V⁰ + LOCAL-SEARCH`
   derivation into a `V¹` derivation (`soPlusLocalSearch_to_v1`). The converse direction of the
   Kołodziejczyk–Nguyen–Thapen characterization (witnessing `∀Σ^B_1(V¹)` by `AC⁰` many-one reductions to
   `LOCAL-SEARCH`) is not formalized here.
-/

namespace PNP.KNTSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.HeytingFPBinaryBridge
open PNP.SecondOrderPHHierarchy (v0Ext_substStr_extCong v0Ext_freshen_iff)

/-! ## Section 1: Search-Principle Extensions (`V⁰ + LOCAL-SEARCH`, `SoD`, `EoL`) & Exact-Length Local Search -/

/-- Exact-length local-optimality formula for `LocalSearchAC0Instance` (omitting `y = []` so `|1| = L.stateLen`
unconditionally for `SecondOrderProof`). -/
def LocalSearchAC0Instance.localOptForm (L : LocalSearchAC0Instance) : SigmaB0Form :=
  let c2 := max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1
  let c1 := c2 + 1
  let costNext := (L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)
  let costCur := L.costForm.substNum L.cVar (.var c1)
  .and L.validForm
    (.or (.neg (L.validForm.substStr 1 L.nextMap))
      (.bAll c2 L.costBound (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur))))

/-- Exact-length verifier `L.exactLenVer`: string `1` has length `L.stateLen` and either `init(x)` is
invalid or `1` is a local optimum. -/
def LocalSearchAC0Instance.exactLenVer (L : LocalSearchAC0Instance) : SigmaB0Form :=
  .and (.eq (.len 1) L.stateLen) (.or (.neg (L.validForm.substStr 1 L.initMap)) L.localOptForm)

/-- String variable bound on `L.exactLenVer`. -/
theorem LocalSearchAC0Instance.exactLenVer_str01 (L : LocalSearchAC0Instance) :
    sigmaB0MaxStrVar L.exactLenVer ≤ 1 := by
  have hi := sigmaB0MaxStrVar_substStr L.validForm 1 L.initMap
  have hn := sigmaB0MaxStrVar_substStr L.validForm 1 L.nextMap
  have hc := sigmaB0MaxStrVar_substStr L.costForm 1 L.nextMap
  have hc2 := sigmaB0MaxStrVar_substNum (L.costForm.substStr 1 L.nextMap) L.cVar
    (.var (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1))
  have hc1 := sigmaB0MaxStrVar_substNum L.costForm L.cVar
    (.var (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1))
  have h0 := L.initMap_str0; have h1 := L.nextMap_str01; have hv := L.validForm_str01
  have hcf := L.costForm_str01; have hcb := L.costBound_str0; have hsl := L.stateLen_str0
  simp only [numTermMaxStrVar] at hc2 hc1
  dsimp only [LocalSearchAC0Instance.exactLenVer, LocalSearchAC0Instance.localOptForm, SigmaB0Form.imp]
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar]
  omega

/-- Exact-length `AC0SearchProblem` corresponding to `L : LocalSearchAC0Instance`. -/
def LocalSearchAC0Instance.exactLenSearchProblem (L : LocalSearchAC0Instance) : AC0SearchProblem where
  witLen := L.stateLen
  witLen_str0 := L.stateLen_str0
  ver := L.exactLenVer
  ver_str01 := L.exactLenVer_str01

private theorem satSigmaB0_congr_str_upto1 (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word) (φ : SigmaB0Form)
    (hφ : sigmaB0MaxStrVar φ ≤ 1) (h0 : σ₁ 0 = σ₂ 0) (h1 : σ₁ 1 = σ₂ 1) :
    satSigmaB0 ρ σ₁ φ = satSigmaB0 ρ σ₂ φ :=
  satSigmaB0_congr_str ρ σ₁ σ₂ φ fun q hq => by
    have : q ≤ 1 := Nat.le_trans hq hφ
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with rfl | rfl <;> assumption

private theorem strDef_eval_upto1 (F : SigmaB0StrDef) (hF : strDefMaxStrVar F ≤ 1)
    (hlen : numTermFreeVarsIn [] F.lenTerm = true) (hbit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true)
    (ρ : Nat → Nat) (σ : Nat → Word) (y : Word) :
    F.eval ρ (updateEnv σ 1 y) = F.eval zeroNumEnv (pairStrEnv (σ 0) y) := by
  have h1 : F.eval ρ (updateEnv σ 1 y) = F.eval ρ (pairStrEnv (σ 0) y) :=
    strDef_eval_congr_str ρ _ _ F fun q hq => by
      have hle : q ≤ 1 := Nat.le_trans hq hF
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;> simp [updateEnv, pairStrEnv]
  rw [h1]; exact strDef_eval_closed F hlen hbit ρ zeroNumEnv _

/-- Environment-independence lemma: `L.exactLenVer` at `(ρ, updateEnv σ 1 y)` depends only on `(σ 0, y)`. -/
theorem LocalSearchAC0Instance.sat_exactLenVer_congr (L : LocalSearchAC0Instance)
    (ρ : Nat → Nat) (σ : Nat → Word) (y : Word) :
    satSigmaB0 ρ (updateEnv σ 1 y) L.exactLenVer =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) L.exactLenVer := by
  have hst : L.stateLen.eval ρ (updateEnv σ 1 y) = L.stateLen.eval zeroNumEnv (pairStrEnv (σ 0) y) := by
    have h1 : L.stateLen.eval ρ (updateEnv σ 1 y) = L.stateLen.eval ρ (pairStrEnv (σ 0) y) :=
      numTerm_eval_congr_str ρ (updateEnv σ 1 y) (pairStrEnv (σ 0) y) L.stateLen fun q hq => by
        rw [L.stateLen_str0] at hq; have : q = 0 := Nat.le_zero.mp hq; subst this; simp [updateEnv, pairStrEnv]
    rw [h1, numTerm_closed_eval_pair L.stateLen L.stateLen_str0 L.stateLen_closed ρ (σ 0) y]
    exact (numTerm_closed_eval_pair L.stateLen L.stateLen_str0 L.stateLen_closed zeroNumEnv (σ 0) y).symm
  have hcb : L.costBound.eval ρ (updateEnv σ 1 y) = L.costBound.eval zeroNumEnv (pairStrEnv (σ 0) y) := by
    have h1 : L.costBound.eval ρ (updateEnv σ 1 y) = L.costBound.eval ρ (pairStrEnv (σ 0) y) :=
      numTerm_eval_congr_str ρ (updateEnv σ 1 y) (pairStrEnv (σ 0) y) L.costBound fun q hq => by
        rw [L.costBound_str0] at hq; have : q = 0 := Nat.le_zero.mp hq; subst this; simp [updateEnv, pairStrEnv]
    rw [h1, numTerm_closed_eval_pair L.costBound L.costBound_str0 L.costBound_closed ρ (σ 0) y]
    exact (numTerm_closed_eval_pair L.costBound L.costBound_str0 L.costBound_closed zeroNumEnv (σ 0) y).symm
  have hinit_ev : L.initMap.eval ρ (updateEnv σ 1 y) = L.init (σ 0) := by
    have h0 : L.initMap.eval ρ (updateEnv σ 1 y) = L.initMap.eval ρ (pairStrEnv (σ 0) []) :=
      strDef_eval_congr_str ρ _ _ L.initMap fun q hq => by
        have : q = 0 := by rw [L.initMap_str0] at hq; omega
        subst this; simp [updateEnv, pairStrEnv]
    rw [h0]; exact strDef_eval_closed L.initMap (L.initMap_len ▸ L.stateLen_closed) L.initMap_closed ρ zeroNumEnv _
  have hnext_ev : L.nextMap.eval ρ (updateEnv σ 1 y) = L.next (σ 0) y := by
    have h1 : L.nextMap.eval ρ (updateEnv σ 1 y) = L.nextMap.eval ρ (pairStrEnv (σ 0) y) :=
      strDef_eval_congr_str ρ _ _ L.nextMap fun q hq => by
        have hle : q ≤ 1 := Nat.le_trans hq L.nextMap_str01
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;> simp [updateEnv, pairStrEnv]
    rw [h1]; exact strDef_eval_closed L.nextMap (L.nextMap_len ▸ L.stateLen_closed) L.nextMap_closed ρ zeroNumEnv _
  have hvf : ∀ ρ' σ' w, satSigmaB0 ρ' (updateEnv σ' 1 w) L.validForm =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ' 0) w) L.validForm := fun ρ' σ' w => by
    rw [satSigmaB0_congr_str_upto1 ρ' _ (pairStrEnv (σ' 0) w) L.validForm L.validForm_str01
      (by simp [updateEnv, pairStrEnv]) (by simp [updateEnv, pairStrEnv])]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv (σ' 0) w) L.validForm [] ρ' zeroNumEnv L.validForm_closed
      fun q hq => by simp at hq
  have hiv : satSigmaB0 ρ (updateEnv σ 1 y) (L.validForm.substStr 1 L.initMap) =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) (L.validForm.substStr 1 L.initMap) := by
    rw [satSigmaB0_substStr, satSigmaB0_substStr, hinit_ev, hvf, hvf]
    dsimp [LocalSearchAC0Instance.init, LocalSearchAC0Instance.initMap]
    have hi2 := strDef_eval_congr_str zeroNumEnv (pairStrEnv (σ 0) y) (pairStrEnv (σ 0) []) L.initMap fun q hq => by
      have : q = 0 := by rw [L.initMap_str0] at hq; omega
      subst this; rfl
    rw [hi2, updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1)]
  have hnv : satSigmaB0 ρ (updateEnv σ 1 y) (L.validForm.substStr 1 L.nextMap) =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) (L.validForm.substStr 1 L.nextMap) := by
    rw [satSigmaB0_substStr, satSigmaB0_substStr, hnext_ev, hvf, hvf]
    simp [updateEnv, pairStrEnv, LocalSearchAC0Instance.next]
  let c2 := max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1
  let c1 := c2 + 1
  have hvf0 : satSigmaB0 ρ (updateEnv σ 1 y) L.validForm =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) L.validForm := hvf ρ σ y
  have hcost_all : satSigmaB0 ρ (updateEnv σ 1 y) (.bAll c2 L.costBound (.imp
        ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2))
        (.bEx c1 (.add (.var c2) .one) (L.costForm.substNum L.cVar (.var c1))))) =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) (.bAll c2 L.costBound (.imp
        ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2))
        (.bEx c1 (.add (.var c2) .one) (L.costForm.substNum L.cVar (.var c1))))) := by
    dsimp only [satSigmaB0, SigmaB0Form.imp]
    rw [show L.costBound.eval ρ (updateEnv σ 1 y) = L.costBound.eval zeroNumEnv (pairStrEnv (σ 0) y) from hcb]
    refine congrArg (List.all _) (funext fun k => ?_)
    have h1 : satSigmaB0 (updateEnv ρ c2 k) (updateEnv σ 1 y)
        ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)) =
        satSigmaB0 (updateEnv zeroNumEnv c2 k) (pairStrEnv (σ 0) y)
          ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)) := by
      rw [satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_substStr, satSigmaB0_substStr]
      have hn1 : ∀ ρ', L.nextMap.eval ρ' (updateEnv σ 1 y) = L.next (σ 0) y := fun ρ' =>
        strDef_eval_upto1 L.nextMap L.nextMap_str01 (L.nextMap_len ▸ L.stateLen_closed) L.nextMap_closed ρ' σ y
      have hn2 : ∀ ρ', L.nextMap.eval ρ' (pairStrEnv (σ 0) y) = L.next (σ 0) y := fun ρ' =>
        strDef_eval_closed L.nextMap (L.nextMap_len ▸ L.stateLen_closed) L.nextMap_closed ρ' zeroNumEnv _
      have hstrL : ∀ ρ', satSigmaB0 ρ'
          (updateEnv (updateEnv σ 1 y) 1 (L.next (σ 0) y)) L.costForm =
          satSigmaB0 ρ' (pairStrEnv (σ 0) (L.next (σ 0) y)) L.costForm := fun ρ' =>
        satSigmaB0_congr_str_upto1 ρ'
          (updateEnv (updateEnv σ 1 y) 1 (L.next (σ 0) y)) (pairStrEnv (σ 0) (L.next (σ 0) y))
          L.costForm L.costForm_str01 (by simp [updateEnv, pairStrEnv]) (by simp [updateEnv, pairStrEnv])
      have hstrR : ∀ ρ', satSigmaB0 ρ'
          (updateEnv (pairStrEnv (σ 0) y) 1 (L.next (σ 0) y)) L.costForm =
          satSigmaB0 ρ' (pairStrEnv (σ 0) (L.next (σ 0) y)) L.costForm := fun ρ' =>
        satSigmaB0_congr_str_upto1 ρ'
          (updateEnv (pairStrEnv (σ 0) y) 1 (L.next (σ 0) y)) (pairStrEnv (σ 0) (L.next (σ 0) y))
          L.costForm L.costForm_str01 (by simp [pairStrEnv]) (by simp [pairStrEnv])
      rw [hn1 _, hn2 _, hstrL _, hstrR _]
      exact satSigmaB0_freeVarsIn_congr (pairStrEnv (σ 0) (L.next (σ 0) y)) L.costForm [L.cVar] _ _ L.costForm_closed
        fun q hq => by rcases List.mem_singleton.mp hq with rfl; simp [NumTerm.eval, updateEnv]
    have hbnd : (NumTerm.add (.var c2) .one).eval (updateEnv ρ c2 k) (updateEnv σ 1 y) = k + 1 := by
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
    have hbnd0 : (NumTerm.add (.var c2) .one).eval (updateEnv zeroNumEnv c2 k) (pairStrEnv (σ 0) y) = k + 1 := by
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
    rw [h1, hbnd, hbnd0]; congr 1; refine congrArg (List.any _) (funext fun m => ?_)
    have hstrL : ∀ ρ', satSigmaB0 ρ' (updateEnv σ 1 y) L.costForm =
        satSigmaB0 ρ' (pairStrEnv (σ 0) y) L.costForm := fun ρ' =>
      satSigmaB0_congr_str_upto1 ρ' (updateEnv σ 1 y) (pairStrEnv (σ 0) y) L.costForm L.costForm_str01
        (by simp [updateEnv, pairStrEnv]) (by simp [updateEnv, pairStrEnv])
    rw [satSigmaB0_substNum, satSigmaB0_substNum, hstrL _]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv (σ 0) y) L.costForm [L.cVar] _ _ L.costForm_closed
      fun q hq => by rcases List.mem_singleton.mp hq with rfl; simp [NumTerm.eval, updateEnv]
  have hlen_eq : satSigmaB0 ρ (updateEnv σ 1 y) (.eq (.len 1) L.stateLen) =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) (.eq (.len 1) L.stateLen) := by
    dsimp only [satSigmaB0, NumTerm.eval] at hst ⊢
    simp only [NumTerm.evalLen, updateEnv_same, pairStrEnv_one, hst]
    rfl
  dsimp only [LocalSearchAC0Instance.exactLenVer, LocalSearchAC0Instance.localOptForm]
  exact congrArg₂ (· && ·) hlen_eq
    (congrArg₂ (· || ·) (congrArg Bool.not hiv)
      (congrArg₂ (· && ·) hvf0 (congrArg₂ (· || ·) (congrArg Bool.not hnv) hcost_all)))

/-- Semantic characterization of `L.exactLenSearchProblem.Sol x y = true`. -/
theorem LocalSearchAC0Instance.exactLen_Sol_iff (L : LocalSearchAC0Instance) (x y : Word) :
    L.exactLenSearchProblem.Sol x y = true ↔
      y.length = L.stateLen.eval zeroNumEnv (pairStrEnv x []) ∧
        (L.valid x (L.init x) = false ∨
          (L.valid x y = true ∧ (L.valid x (L.next x y) = false ∨ L.cost x y ≤ L.cost x (L.next x y)))) := by
  dsimp only [AC0SearchProblem.Sol, LocalSearchAC0Instance.exactLenSearchProblem,
    LocalSearchAC0Instance.exactLenVer, LocalSearchAC0Instance.localOptForm]
  have hst : L.stateLen.eval zeroNumEnv (pairStrEnv x y) = L.stateLen.eval zeroNumEnv (pairStrEnv x []) :=
    numTerm_closed_eval_pair L.stateLen L.stateLen_str0 L.stateLen_closed zeroNumEnv x y
  have hcb : L.costBound.eval zeroNumEnv (pairStrEnv x y) = L.costBound.eval zeroNumEnv (pairStrEnv x []) :=
    numTerm_closed_eval_pair L.costBound L.costBound_str0 L.costBound_closed zeroNumEnv x y
  have hiv : satSigmaB0 zeroNumEnv (pairStrEnv x y) (L.validForm.substStr 1 L.initMap) = L.valid x (L.init x) := by
    rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one]; congr 2
    exact strDef_eval_congr_str zeroNumEnv _ _ L.initMap fun q hq => by
      have : q = 0 := by rw [L.initMap_str0] at hq; omega
      subst this; rfl
  have hnv : satSigmaB0 zeroNumEnv (pairStrEnv x y) (L.validForm.substStr 1 L.nextMap) = L.valid x (L.next x y) := by
    rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one]; rfl
  have hnext_c : ∀ ρ', L.nextMap.eval ρ' (pairStrEnv x y) = L.next x y := fun ρ' =>
    strDef_eval_closed L.nextMap (L.nextMap_len ▸ L.stateLen_closed) L.nextMap_closed ρ' zeroNumEnv _
  have hcf_sub : ∀ ρ' v w, ρ' L.cVar = v →
      satSigmaB0 ρ' (pairStrEnv x w) L.costForm =
        satSigmaB0 (updateEnv zeroNumEnv L.cVar v) (pairStrEnv x w) L.costForm :=
    fun ρ' v w h => satSigmaB0_freeVarsIn_congr (pairStrEnv x w) L.costForm [L.cVar] _ _ L.costForm_closed
      fun q hq => by rcases List.mem_singleton.mp hq with rfl; rw [h, updateEnv_same]
  let c2 := max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1
  let c1 := c2 + 1
  have hcn : ∀ c, satSigmaB0 (updateEnv zeroNumEnv c2 c) (pairStrEnv x y)
      ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)) =
      satSigmaB0 (updateEnv zeroNumEnv L.cVar c) (pairStrEnv x (L.next x y)) L.costForm := fun c => by
    rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one, hnext_c]
    exact hcf_sub _ c _ (by simp [NumTerm.eval, updateEnv])
  have hcc : ∀ c val, satSigmaB0 (updateEnv (updateEnv zeroNumEnv c2 c) c1 val) (pairStrEnv x y)
      (L.costForm.substNum L.cVar (.var c1)) =
      satSigmaB0 (updateEnv zeroNumEnv L.cVar val) (pairStrEnv x y) L.costForm := fun c val => by
    rw [satSigmaB0_substNum]; exact hcf_sub _ val _ (by simp [NumTerm.eval, updateEnv])
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, satSigmaB0,
    SigmaB0Form.imp, List.all_eq_true, List.any_eq_true, List.mem_range, hiv, hnv, hst, hcb]
  have hcost_iff : (∀ c < L.costBound.eval zeroNumEnv (pairStrEnv x []),
      satSigmaB0 (updateEnv zeroNumEnv c2 c) (pairStrEnv x y)
        ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)) = true →
      ∃ c' < (NumTerm.add (.var c2) .one).eval (updateEnv zeroNumEnv c2 c) (pairStrEnv x y),
        satSigmaB0 (updateEnv (updateEnv zeroNumEnv c2 c) c1 c') (pairStrEnv x y)
          (L.costForm.substNum L.cVar (.var c1)) = true) ↔
      L.cost x y ≤ L.cost x (L.next x y) := by
    rw [LocalSearchAC0Instance.cost, LocalSearchAC0Instance.cost, firstSatFrom_le_iff]
    refine ⟨fun h c hc hqc => ?_, fun h c hc hqc => ?_⟩
    · rcases h c hc (hcn c ▸ hqc) with ⟨c', hc', hpc'⟩
      exact ⟨c', by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_iff.mp hc', (hcc c c').symm.trans hpc'⟩
    · rcases h c hc (hcn c ▸ hqc) with ⟨c', hc'le, hpc'⟩
      exact ⟨c', by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le hc'le, (hcc c c').trans hpc'⟩
  constructor
  · rintro ⟨_, hyeq, hno | ⟨hval, hnv' | hball⟩⟩
    · exact ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hyeq, Or.inl hno⟩
    · exact ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hyeq, Or.inr ⟨hval, Or.inl hnv'⟩⟩
    · exact ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hyeq,
        Or.inr ⟨hval, Or.inr (hcost_iff.mp fun c hc hqc => (hball c hc).resolve_left (by rw [hqc]; decide))⟩⟩
  · rintro ⟨hlen, hno | ⟨hval, hnv' | hle⟩⟩
    · exact ⟨Nat.le_of_eq hlen, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hlen, Or.inl hno⟩
    · exact ⟨Nat.le_of_eq hlen,
        by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hlen, Or.inr ⟨hval, Or.inl hnv'⟩⟩
    · refine ⟨Nat.le_of_eq hlen,
        by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hlen, Or.inr ⟨hval, Or.inr fun c hc => ?_⟩⟩
      exact if hqc : satSigmaB0 (updateEnv zeroNumEnv c2 c) (pairStrEnv x y)
          ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)) = true
        then Or.inr ((hcost_iff.mpr hle) c hc hqc) else Or.inl (Bool.eq_false_iff.mpr hqc)

/-- Mutual `AC⁰` many-one equivalence between `L.exactLenSearchProblem` and `L.toSearchProblem`. -/
def LocalSearchAC0Instance.exactLen_equiv_toSearchProblem (L : LocalSearchAC0Instance) :
    AC0ManyOneReduces L.exactLenSearchProblem L.toSearchProblem ×
      AC0ManyOneReduces L.toSearchProblem L.exactLenSearchProblem :=
  let lv := max L.stateLen.maxVar L.validForm.maxVar + 1
  have hst0 : numTermMaxStrVar L.stateLen = 0 := L.stateLen_str0
  have hs_eval : ∀ x w, L.stateLen.eval zeroNumEnv (pairStrEnv x w) = L.stateLen.eval zeroNumEnv (pairStrEnv x []) :=
    fun x w => numTerm_closed_eval_pair L.stateLen L.stateLen_str0 L.stateLen_closed zeroNumEnv x w
  have hiv_eval : ∀ x y' c, satSigmaB0 (updateEnv zeroNumEnv lv c) (pairStrEnv x y')
      (L.validForm.substStr 1 L.initMap) = L.valid x (L.init x) := fun x y' c => by
    rw [satSigmaB0_substStr]
    have h0 := strDef_eval_closed L.initMap (L.initMap_len ▸ L.stateLen_closed) L.initMap_closed
      (updateEnv zeroNumEnv lv c) zeroNumEnv (pairStrEnv x y')
    have hc0 : L.initMap.eval zeroNumEnv (pairStrEnv x y') = L.init x :=
      strDef_eval_congr_str zeroNumEnv _ _ L.initMap fun q hq => by
        have : q = 0 := by rw [L.initMap_str0] at hq; omega
        subst this; rfl
    rw [h0, hc0, satSigmaB0_congr_str_upto1 _ _ (pairStrEnv x (L.init x)) L.validForm L.validForm_str01
      (by simp [updateEnv, pairStrEnv]) (by simp [updateEnv, pairStrEnv])]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv x (L.init x)) L.validForm [] _ zeroNumEnv
      L.validForm_closed fun q hq => by simp at hq
  ( { instMap := idStrFn 0,
      instMap_str0 := rfl,
      witMap :=
        { maxLen := L.stateLen,
          lenVar := L.stateLen.maxVar + 1,
          lenForm := .eq (.var (L.stateLen.maxVar + 1)) L.stateLen,
          bitVar := 0,
          bitForm := .mem (.var 0) 1 },
      witMap_str01 := by simp [AC0StrFn.maxStrVar, sigmaB0MaxStrVar, numTermMaxStrVar, hst0],
      correct := fun x y' hy' => by
        have hy'' : L.toSearchProblem.Sol x y' = true := by simpa [idStrFn_eval] using hy'
        rw [L.Sol_iff] at hy''; rw [L.exactLen_Sol_iff]
        let F : AC0StrFn :=
          { maxLen := L.stateLen,
            lenVar := L.stateLen.maxVar + 1,
            lenForm := .eq (.var (L.stateLen.maxVar + 1)) L.stateLen,
            bitVar := 0,
            bitForm := .mem (.var 0) 1 }
        have hlenF : F.evalLen zeroNumEnv (pairStrEnv x y') = L.stateLen.eval zeroNumEnv (pairStrEnv x []) := by
          dsimp [F, AC0StrFn.evalLen]; rw [hs_eval]; symm; rw [eq_firstSatFrom_iff]
          refine ⟨Nat.zero_le _, by omega, Or.inl ⟨?_, fun k _ hk => ?_⟩⟩
          · have ht : L.stateLen.eval (updateEnv zeroNumEnv (L.stateLen.maxVar + 1)
                (L.stateLen.eval zeroNumEnv (pairStrEnv x []))) (pairStrEnv x y') =
                L.stateLen.eval zeroNumEnv (pairStrEnv x []) :=
              (evalLen_update_above L.stateLen zeroNumEnv (fun U => (pairStrEnv x y' U).length)
                (L.stateLen.maxVar + 1) (L.stateLen.eval zeroNumEnv (pairStrEnv x [])) (by omega)).trans (hs_eval x y')
            dsimp only [satSigmaB0]; rw [ht]
            simp [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          · have ht : L.stateLen.eval (updateEnv zeroNumEnv (L.stateLen.maxVar + 1) k) (pairStrEnv x y') =
                L.stateLen.eval zeroNumEnv (pairStrEnv x []) :=
              (evalLen_update_above L.stateLen zeroNumEnv (fun U => (pairStrEnv x y' U).length)
                (L.stateLen.maxVar + 1) k (by omega)).trans (hs_eval x y')
            dsimp only [satSigmaB0]; rw [ht]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            exact decide_eq_false (Nat.ne_of_lt hk)
        rcases hy'' with ⟨hno, _⟩ | ⟨hlen, hval, hopt⟩
        · exact ⟨(AC0StrFn.eval_length _ _ _).trans hlenF, Or.inl hno⟩
        · have heq : F.eval zeroNumEnv (pairStrEnv x y') = y' := by
            apply word_eq_of_lookup_eq ((AC0StrFn.eval_length _ _ _).trans (hlenF.trans hlen.symm))
            intro i hi
            rw [F.lookup_eval _ _ (by rw [← AC0StrFn.eval_length]; exact hi)]
            simp [F, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv]
          rw [heq]; exact ⟨hlen, Or.inr ⟨hval, hopt⟩⟩ },
    { instMap := idStrFn 0,
      instMap_str0 := rfl,
      witMap :=
        { maxLen := L.stateLen,
          lenVar := lv,
          lenForm := .neg (L.validForm.substStr 1 L.initMap),
          bitVar := 0,
          bitForm := .mem (.var 0) 1 },
      witMap_str01 := by
        have hi := sigmaB0MaxStrVar_substStr L.validForm 1 L.initMap
        have hv1 : sigmaB0MaxStrVar L.validForm ≤ 1 := L.validForm_str01
        have hin0 : strDefMaxStrVar L.initMap = 0 := L.initMap_str0
        simp [AC0StrFn.maxStrVar, sigmaB0MaxStrVar, numTermMaxStrVar, hst0]; omega,
      correct := fun x y' hy' => by
        have hy'' : L.exactLenSearchProblem.Sol x y' = true := by simpa [idStrFn_eval] using hy'
        rw [L.exactLen_Sol_iff] at hy''; rw [L.Sol_iff]
        let F : AC0StrFn :=
          { maxLen := L.stateLen,
            lenVar := lv,
            lenForm := .neg (L.validForm.substStr 1 L.initMap),
            bitVar := 0,
            bitForm := .mem (.var 0) 1 }
        rcases hy'' with ⟨hlen, hno | ⟨hval, hopt⟩⟩
        · have hlenF : F.evalLen zeroNumEnv (pairStrEnv x y') = 0 := by
            dsimp [F, AC0StrFn.evalLen]; symm; rw [eq_firstSatFrom_iff]
            refine ⟨Nat.zero_le _, Nat.zero_le _, Or.inl ⟨by simp [satSigmaB0, hiv_eval, hno], fun k hk => by omega⟩⟩
          exact Or.inl ⟨hno, List.eq_nil_of_length_eq_zero ((AC0StrFn.eval_length _ _ _).trans hlenF)⟩
        · by_cases hinit : L.valid x (L.init x) = true
          · have hlenF : F.evalLen zeroNumEnv (pairStrEnv x y') = L.stateLen.eval zeroNumEnv (pairStrEnv x []) := by
              dsimp [F, AC0StrFn.evalLen]; rw [hs_eval]; symm; rw [eq_firstSatFrom_iff]
              exact ⟨Nat.zero_le _, by omega,
                Or.inr ⟨(Nat.zero_add _).symm, fun k _ _ => by simp [satSigmaB0, hiv_eval, hinit]⟩⟩
            have heq : F.eval zeroNumEnv (pairStrEnv x y') = y' := by
              apply word_eq_of_lookup_eq ((AC0StrFn.eval_length _ _ _).trans (hlenF.trans hlen.symm))
              intro i hi; rw [F.lookup_eval _ _ (by rw [← AC0StrFn.eval_length]; exact hi)]
              simp [F, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv]
            rw [heq]; exact Or.inr ⟨hlen, hval, hopt⟩
          · have hno : L.valid x (L.init x) = false := Bool.eq_false_iff.mpr hinit
            have hlenF : F.evalLen zeroNumEnv (pairStrEnv x y') = 0 := by
              dsimp [F, AC0StrFn.evalLen]; symm; rw [eq_firstSatFrom_iff]
              refine ⟨Nat.zero_le _, Nat.zero_le _, Or.inl ⟨by simp [satSigmaB0, hiv_eval, hno], fun k hk => by omega⟩⟩
            exact Or.inl ⟨hno, List.eq_nil_of_length_eq_zero ((AC0StrFn.eval_length _ _ _).trans hlenF)⟩ } )

/-- Canonical `BoundedIterInstance` underlying a `SoDAC0Instance` (reusing `edgeAt` and its
`SameArithShapeEnv` lemmas). -/
def SoDAC0Instance.toBoundedIter (S : SoDAC0Instance) : BoundedIterInstance where
  mTerm := S.mTerm; mTerm_str0 := S.mTerm_str0; mTerm_closed := S.mTerm_closed
  uVar := S.uVar; vVar := S.vVar; uv_ne := S.uv_ne
  edgeForm := S.edgeForm; edgeForm_str0 := S.edgeForm_str0; edgeForm_closed := S.edgeForm_closed

/-- Numeric incoming-edge predicate (`u = 0 ∨ ∃ w < u, edge w u`) for `SoDAC0Instance`. -/
def SoDAC0Instance.hasInNumForm (S : SoDAC0Instance) (uT : NumTerm) : SigmaB0Form :=
  let wVar := max S.toBoundedIter.baseVar uT.maxVar + 1
  .or (.eq uT .zero) (.bEx wVar uT (S.toBoundedIter.edgeAt (.var wVar) uT))

/-- Numeric sink predicate (`hasIn u ∧ ∀ v ≤ S.mTerm, ¬(u < v ∧ edge u v)`) for `SoDAC0Instance`. -/
def SoDAC0Instance.sinkNumForm (S : SoDAC0Instance) (uT : NumTerm) : SigmaB0Form :=
  let vVar := max S.toBoundedIter.baseVar uT.maxVar + 2
  .and (S.hasInNumForm uT)
    (.bAll vVar (.add S.mTerm .one) (.neg (.and (.lt uT (.var vVar)) (S.toBoundedIter.edgeAt uT (.var vVar)))))

/-- Fixed-length unary-padded verifier `S.paddedVer` asserting string `1` encodes `fixedUnaryWord u S.mTerm`
for a valid sink `u ≤ S.mTerm`. -/
def SoDAC0Instance.paddedVer (S : SoDAC0Instance) : SigmaB0Form :=
  let u := S.toBoundedIter.baseVar
  let i := u + 3
  .bEx u (.add S.mTerm .one)
    (.and (.bAll i S.mTerm (.iff (.mem (.var i) 1) (.lt (.var i) (.var u)))) (S.sinkNumForm (.var u)))

/-- String variable bound on `S.sinkNumForm`. -/
theorem SoDAC0Instance.sinkNumForm_str0 (S : SoDAC0Instance) (uT : NumTerm) :
    sigmaB0MaxStrVar (S.sinkNumForm uT) ≤ numTermMaxStrVar uT := by
  have he1 := S.toBoundedIter.edgeAt_str0 (.var (max S.toBoundedIter.baseVar uT.maxVar + 1)) uT
  have he2 := S.toBoundedIter.edgeAt_str0 uT (.var (max S.toBoundedIter.baseVar uT.maxVar + 2))
  simp only [numTermMaxStrVar] at he1 he2
  dsimp only [SoDAC0Instance.sinkNumForm, SoDAC0Instance.hasInNumForm]
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar, S.mTerm_str0]; omega

/-- String variable bound on `S.paddedVer`. -/
theorem SoDAC0Instance.paddedVer_str01 (S : SoDAC0Instance) :
    sigmaB0MaxStrVar S.paddedVer ≤ 1 := by
  have hs := S.sinkNumForm_str0 (.var S.toBoundedIter.baseVar)
  simp only [numTermMaxStrVar] at hs
  dsimp only [SoDAC0Instance.paddedVer, SigmaB0Form.iff, SigmaB0Form.imp]
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar, S.mTerm_str0]; omega

/-- Search-principle axioms extending `V⁰` (`V⁰ + LOCAL-SEARCH`, `V⁰ + SoD`, `V⁰ + EoL`). -/
inductive SOPlusSearchPrinciple : Type where
  | localSearch
  | sod
  | eol
  deriving DecidableEq, Repr

/-- Second-order `Σ^B_1` sequent calculus `SOPlusSearchProof P L Γ Δ` extending `V⁰` with
totality axioms for `P ∈ {localSearch, sod, eol}`. -/
inductive SOPlusSearchProof (P : SOPlusSearchPrinciple) :
    List (Nat × NumTerm) → List SigmaB0Form → List SigmaB1Form → Type where
  | ofV0 {L Γ Δ} : V0Proof Γ Δ → SOPlusSearchProof P L Γ (Δ.map .s0)
  | ofV0Ext {L Γ Δ} : V0ExtProof Γ Δ → SOPlusSearchProof P L Γ (Δ.map .s0)
  | lenAx {L Γ Δ} (X : Nat) (t : NumTerm) (hL : (X, t) ∈ L) :
      SOPlusSearchProof P L Γ (.s0 (.eq (.len X) t) :: Δ)
  | weakLen {L Γ Δ} (p : Nat × NumTerm) :
      SOPlusSearchProof P L Γ Δ → SOPlusSearchProof P (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SigmaB0Form) :
      SOPlusSearchProof P L Γ Δ → SOPlusSearchProof P L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1Form) :
      SOPlusSearchProof P L Γ Δ → SOPlusSearchProof P L Γ (δ :: Δ)
  | contrL {L Γ Δ} (φ : SigmaB0Form) :
      SOPlusSearchProof P L (φ :: φ :: Γ) Δ → SOPlusSearchProof P L (φ :: Γ) Δ
  | contrR {L Γ Δ} (δ : SigmaB1Form) :
      SOPlusSearchProof P L Γ (δ :: δ :: Δ) → SOPlusSearchProof P L Γ (δ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SigmaB0Form) :
      SOPlusSearchProof P L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → SOPlusSearchProof P L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (δ₁ δ₂ : SigmaB1Form) :
      SOPlusSearchProof P L Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → SOPlusSearchProof P L Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | exStrR {L Γ Δ} (Y : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (F : SigmaB0StrDef) (hlen : F.lenTerm = t) :
      SOPlusSearchProof P L Γ (.s0 (φ.substStr Y F) :: Δ) →
      SOPlusSearchProof P L Γ (.bExStr Y t φ :: Δ)
  | exStrRename {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form) (hL : (Z, t) ∈ L) :
      SOPlusSearchProof P L Γ (.s0 (sigmaB0RenameStr Y Z φ) :: Δ) →
      SOPlusSearchProof P L Γ (.bExStr Y t φ :: Δ)
  | comp {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
      (hx : t.maxVar < x) (hY_t : t.hasStrVar Y = false) (hY_ψ : ψ.hasStrVar Y = false) :
      SOPlusSearchProof P L Γ (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0Form) :
      SOPlusSearchProof P L Γ (.s0 φ :: Δ) →
      SOPlusSearchProof P L (φ :: Γ) Δ →
      SOPlusSearchProof P L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_t : t.hasStrVar Z = false) (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
      (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false) (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) :
      SOPlusSearchProof P L Γ (.bExStr Y t φ :: Δ) →
      SOPlusSearchProof P ((Z, t) :: L) (sigmaB0RenameStr Y Z φ :: Γ) Δ →
      SOPlusSearchProof P L Γ Δ
  | localSearchAx {L Γ Δ} (hP : P = .localSearch) (I : LocalSearchAC0Instance) :
      SOPlusSearchProof P L Γ (.bExStr 1 I.stateLen I.exactLenVer :: Δ)
  | sodAx {L Γ Δ} (hP : P = .sod) (S : SoDAC0Instance) :
      SOPlusSearchProof P L Γ (.bExStr 1 S.mTerm S.paddedVer :: Δ)
  | eolAx {L Γ Δ} (hP : P = .eol) (E : EoLAC0Instance) :
      SOPlusSearchProof P L Γ (.bExStr 1 E.vertLen E.toSearchProblem.ver :: Δ)

/-- Choice-free specification for `LocalSearchAC0Instance.findOptimum` when `init` is valid. -/
private theorem LocalSearchAC0Instance.findOptimum_valid_spec (L : LocalSearchAC0Instance) (x : Word)
    (hinit : L.valid x (L.init x) = true) :
    (L.findOptimum x).length = L.stateLen.eval zeroNumEnv (pairStrEnv x []) ∧
      L.valid x (L.findOptimum x) = true ∧
      (L.valid x (L.next x (L.findOptimum x)) = false ∨
        L.cost x (L.findOptimum x) ≤ L.cost x (L.next x (L.findOptimum x))) := by
  dsimp only [LocalSearchAC0Instance.findOptimum]; rw [ite_eq_left_iff.mpr fun hf => absurd hinit hf]
  set m := L.stateLen.eval zeroNumEnv (pairStrEnv x [])
  set cand := (allWords m).filter (L.valid x)
  have hne : cand ≠ [] := List.ne_nil_of_mem
    (List.mem_filter.mpr ⟨(mem_allWords_iff m (L.init x)).mpr (L.init_length x), hinit⟩)
  have hs := List.mem_filter.mp (argMinNat_mem (L.cost x) hne)
  refine ⟨(mem_allWords_iff m _).mp hs.1, hs.2, ?_⟩
  by_cases hnv : L.valid x (L.next x (argMinNat (L.cost x) cand)) = true
  · exact Or.inr (argMinNat_min (L.cost x) cand _
      (List.mem_filter.mpr ⟨(mem_allWords_iff m _).mpr (L.next_length x _), hnv⟩))
  · exact Or.inl (Bool.eq_false_iff.mpr hnv)

/-- Semantic evaluation of `S.toBoundedIter.edgeAt uT vT` as `S.edge (σ 0)`. -/
theorem SoDAC0Instance.sat_edgeAt (S : SoDAC0Instance) (ρ : Nat → Nat) (σ : Nat → Word)
    (uT vT : NumTerm) :
    satSigmaB0 ρ σ (S.toBoundedIter.edgeAt uT vT) = S.edge (σ 0) (uT.eval ρ σ) (vT.eval ρ σ) := by
  dsimp only [BoundedIterInstance.edgeAt, SoDAC0Instance.edge, SoDAC0Instance.toBoundedIter] at *
  set uB := max S.toBoundedIter.baseVar (max uT.maxVar vT.maxVar) + 1
  set vB := uB + 1
  have huB_gt_base : S.toBoundedIter.baseVar < uB := by dsimp [uB]; omega
  have hu_lt_base : S.uVar < S.toBoundedIter.baseVar := by
    dsimp [SoDAC0Instance.toBoundedIter, BoundedIterInstance.baseVar]; omega
  have hv_lt_base : S.vVar < S.toBoundedIter.baseVar := by
    dsimp [SoDAC0Instance.toBoundedIter, BoundedIterInstance.baseVar]; omega
  rw [satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_substNum]
  rw [satSigmaB0_congr_str _ σ (pairStrEnv (σ 0) []) S.edgeForm fun q hq => by
    have : q = 0 := by rw [S.edgeForm_str0] at hq; omega
    subst this; rfl]
  refine satSigmaB0_freeVarsIn_congr (pairStrEnv (σ 0) []) S.edgeForm [S.uVar, S.vVar] _ _
    S.edgeForm_closed fun z hz => ?_
  have hu_eval : uT.eval (updateEnv ρ vB (vT.eval ρ σ)) σ = uT.eval ρ σ :=
    evalLen_congr_upto _ _ _ uT fun y hy => updateEnv_ne _ _ (by dsimp [vB, uB]; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
    repeat' split_ifs
    all_goals first
      | exact absurd ‹_› S.uv_ne
      | exact absurd ‹_› S.uv_ne.symm
      | (exfalso; dsimp only [uB, vB, SoDAC0Instance.toBoundedIter, BoundedIterInstance.baseVar] at *; omega)
      | exact hu_eval
  · dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
    repeat' split_ifs
    all_goals first
      | exact absurd ‹_› S.uv_ne
      | exact absurd ‹_› S.uv_ne.symm
      | (exfalso; dsimp only [uB, vB, SoDAC0Instance.toBoundedIter, BoundedIterInstance.baseVar] at *; omega)
      | rfl

/-- `S.paddedVer` holds in arbitrary `(ρ, updateEnv σ 1 (fixedUnaryWord u m))` for any sink `u ≤ m`. -/
private theorem SoDAC0Instance.sat_paddedVer_fixedUnary (S : SoDAC0Instance)
    (ρ : Nat → Nat) (σ : Nat → Word) {u : Nat}
    (hu : u ≤ S.mTerm.eval zeroNumEnv (pairStrEnv (σ 0) []))
    (hsink : (u = 0 ∧ ∀ v ≤ S.mTerm.eval zeroNumEnv (pairStrEnv (σ 0) []), 0 < v → S.edge (σ 0) 0 v = false) ∨
      (0 < u ∧ (∃ w < u, S.edge (σ 0) w u = true) ∧
        ∀ v ≤ S.mTerm.eval zeroNumEnv (pairStrEnv (σ 0) []), u < v → S.edge (σ 0) u v = false)) :
    satSigmaB0 ρ (updateEnv σ 1 (fixedUnaryWord u (S.mTerm.eval zeroNumEnv (pairStrEnv (σ 0) [])))) S.paddedVer =
      true := by
  set m := S.mTerm.eval zeroNumEnv (pairStrEnv (σ 0) [])
  set y := fixedUnaryWord u m
  have hm_eq : ∀ ρ', S.mTerm.eval ρ' (updateEnv σ 1 y) = m := fun ρ' => by
    have h1 : S.mTerm.eval ρ' (updateEnv σ 1 y) = S.mTerm.eval ρ' (pairStrEnv (σ 0) []) :=
      numTerm_eval_congr_str ρ' (updateEnv σ 1 y) (pairStrEnv (σ 0) []) S.mTerm fun q hq => by
        have : q = 0 := by rw [S.mTerm_str0] at hq; omega
        subst this; rfl
    exact h1.trans (numTerm_closed_eval_pair S.mTerm S.mTerm_str0 S.mTerm_closed ρ' (σ 0) [])
  have hm_add : (S.mTerm.add .one).eval ρ (updateEnv σ 1 y) = m + 1 := by
    dsimp only [NumTerm.eval, NumTerm.evalLen]; exact congrArg (· + 1) (hm_eq ρ)
  have hy0 : (updateEnv σ 1 y) 0 = σ 0 := updateEnv_ne _ _ (by decide)
  dsimp only [SoDAC0Instance.paddedVer]
  set uVar := S.toBoundedIter.baseVar; set iVar := uVar + 3
  simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, hm_add]
  refine ⟨u, Nat.lt_succ_of_le hu, ?_, ?_⟩
  · simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq, hm_eq]
    intro k hk
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
      updateEnv_ne _ _ (by omega : uVar ≠ iVar)]
    exact fixedUnaryWord_lookup hu hk
  · dsimp only [SoDAC0Instance.sinkNumForm, SoDAC0Instance.hasInNumForm]
    set ρ₁ := updateEnv ρ uVar u
    have hρ₁_u : ρ₁ uVar = u := updateEnv_same _ _ _
    simp only [satSigmaB0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rcases hsink with ⟨rfl, _⟩ | ⟨_, ⟨w, hw, he⟩, _⟩
      · exact Or.inl (by simp [NumTerm.eval, hρ₁_u])
      · refine Or.inr ⟨w, by simpa [NumTerm.eval, hρ₁_u] using hw, ?_⟩
        rw [S.sat_edgeAt]; simpa [NumTerm.eval, updateEnv, hy0, hρ₁_u,
          show uVar ≠ max S.toBoundedIter.baseVar (NumTerm.var uVar).maxVar + 1 by dsimp [uVar]; omega] using he
    · intro v hv
      have hv_le : v ≤ m := by
        change v < S.mTerm.evalLen ρ₁ (fun X => (updateEnv σ 1 y X).length) + 1 at hv
        have hm1 : S.mTerm.evalLen ρ₁ (fun X => (updateEnv σ 1 y X).length) = m := hm_eq ρ₁
        rw [hm1] at hv; exact Nat.lt_succ_iff.mp hv
      by_cases huv : u < v
      · rw [Bool.and_eq_false_iff]; right
        rw [S.sat_edgeAt]
        have he_f : S.edge (σ 0) u v = false := by
          rcases hsink with ⟨rfl, h0⟩ | ⟨_, _, h1⟩
          · exact h0 v hv_le huv
          · exact h1 v hv_le huv
        simpa [NumTerm.eval, updateEnv, hy0, hρ₁_u,
          show uVar ≠ max S.toBoundedIter.baseVar (NumTerm.var uVar).maxVar + 2 by dsimp [uVar]; omega] using he_f
      · rw [Bool.and_eq_false_iff]; left
        simp [NumTerm.eval, updateEnv, hρ₁_u,
          show uVar ≠ max S.toBoundedIter.baseVar (NumTerm.var uVar).maxVar + 2 by dsimp [uVar]; omega, huv]

private theorem satSigmaB0_iff_bool (ρ : Nat → Nat) (σ : Nat → Word) (A B : SigmaB0Form) :
    satSigmaB0 ρ σ (.iff A B) =
      ((!satSigmaB0 ρ σ A || satSigmaB0 ρ σ B) && (!satSigmaB0 ρ σ B || satSigmaB0 ρ σ A)) := rfl

/-- Environment-independence lemma for `EoLAC0Instance.toSearchProblem.ver`. -/
theorem EoLAC0Instance.sat_ver_congr (E : EoLAC0Instance) (ρ : Nat → Nat) (σ : Nat → Word) (y : Word) :
    satSigmaB0 ρ (updateEnv σ 1 y) E.toSearchProblem.ver =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) E.toSearchProblem.ver := by
  have hm : ∀ ρ', E.vertLen.eval ρ' (updateEnv σ 1 y) = E.vertLen.eval zeroNumEnv (pairStrEnv (σ 0) y) := fun ρ' => by
    rw [numTerm_eval_congr_str ρ' _ (pairStrEnv (σ 0) y) E.vertLen fun q hq => by
      have : q = 0 := by rw [E.vertLen_str0] at hq; omega
      subst this; simp [updateEnv, pairStrEnv]]
    exact numTerm_freeVarsIn_congr ρ' zeroNumEnv _ [] E.vertLen E.vertLen_closed fun _ h => by cases h
  have hmem0 : ∀ i ρ', satSigmaB0 (updateEnv ρ' 0 i) (updateEnv σ 1 y) (.mem (.var 0) 1) =
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y) (.mem (.var 0) 1) := fun i ρ' => by
    simp [satSigmaB0, NumTerm.eval, updateEnv, pairStrEnv]
  have hs0_s1 : sigmaB0MaxStrVar E.succMap.bitForm ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) E.succMap_str01
  have hp0_s1 : sigmaB0MaxStrVar E.predMap.bitForm ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) E.predMap_str01
  have hs0 : ∀ i, satSigmaB0 (updateEnv ρ 0 i) (updateEnv σ 1 y)
      (E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)) =
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y)
        (E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)) := fun i => by
    have hstr : ∀ ρ', satSigmaB0 ρ' (updateEnv σ 1 y) E.succMap.bitForm =
        satSigmaB0 ρ' (pairStrEnv (σ 0) y) E.succMap.bitForm := fun ρ' =>
      satSigmaB0_congr_str_upto1 ρ' (updateEnv σ 1 y) (pairStrEnv (σ 0) y) E.succMap.bitForm hs0_s1
        (by simp [updateEnv, pairStrEnv]) (by simp [updateEnv, pairStrEnv])
    rw [satSigmaB0_substNum, satSigmaB0_substNum, hstr _]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv (σ 0) y) E.succMap.bitForm [E.succMap.bitVar] _ _
      E.succMap_closed fun q hq => by rcases List.mem_singleton.mp hq with rfl; simp [NumTerm.eval, updateEnv]
  have hp0 : ∀ i, satSigmaB0 (updateEnv ρ 0 i) (updateEnv σ 1 y)
      (E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)) =
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y)
        (E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)) := fun i => by
    have hstr : ∀ ρ', satSigmaB0 ρ' (updateEnv σ 1 y) E.predMap.bitForm =
        satSigmaB0 ρ' (pairStrEnv (σ 0) y) E.predMap.bitForm := fun ρ' =>
      satSigmaB0_congr_str_upto1 ρ' (updateEnv σ 1 y) (pairStrEnv (σ 0) y) E.predMap.bitForm hp0_s1
        (by simp [updateEnv, pairStrEnv]) (by simp [updateEnv, pairStrEnv])
    rw [satSigmaB0_substNum, satSigmaB0_substNum, hstr _]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv (σ 0) y) E.predMap.bitForm [E.predMap.bitVar] _ _
      E.predMap_closed fun q hq => by rcases List.mem_singleton.mp hq with rfl; simp [NumTerm.eval, updateEnv]
  have hps : ∀ i, satSigmaB0 (updateEnv ρ 0 i) (updateEnv σ 1 y)
      ((E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)).substStr 1 E.succMap) =
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y)
        ((E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)).substStr 1 E.succMap) := fun i => by
    have hs_ev1 : ∀ ρ', E.succMap.eval ρ' (updateEnv σ 1 y) = E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y) :=
      fun ρ' => strDef_eval_upto1 E.succMap E.succMap_str01 (E.succMap_len ▸ E.vertLen_closed)
        E.succMap_closed ρ' σ y
    have hs_ev2 : ∀ ρ', E.succMap.eval ρ' (pairStrEnv (σ 0) y) = E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y) :=
      fun ρ' => strDef_eval_closed E.succMap (E.succMap_len ▸ E.vertLen_closed) E.succMap_closed
        ρ' zeroNumEnv (pairStrEnv (σ 0) y)
    have hstrL : ∀ ρ', satSigmaB0 ρ'
        (updateEnv (updateEnv σ 1 y) 1 (E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y))) E.predMap.bitForm =
        satSigmaB0 ρ' (pairStrEnv (σ 0) (E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y))) E.predMap.bitForm :=
      fun ρ' => satSigmaB0_congr_str_upto1 ρ'
        (updateEnv (updateEnv σ 1 y) 1 (E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y)))
        (pairStrEnv (σ 0) (E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y)))
        E.predMap.bitForm hp0_s1 (by simp [updateEnv, pairStrEnv]) (by simp [updateEnv, pairStrEnv])
    have hstrR : ∀ ρ', satSigmaB0 ρ'
        (updateEnv (pairStrEnv (σ 0) y) 1 (E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y))) E.predMap.bitForm =
        satSigmaB0 ρ' (pairStrEnv (σ 0) (E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y))) E.predMap.bitForm :=
      fun ρ' => satSigmaB0_congr_str_upto1 ρ'
        (updateEnv (pairStrEnv (σ 0) y) 1 (E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y)))
        (pairStrEnv (σ 0) (E.succMap.eval zeroNumEnv (pairStrEnv (σ 0) y)))
        E.predMap.bitForm hp0_s1 (by simp [pairStrEnv]) (by simp [pairStrEnv])
    rw [satSigmaB0_substStr, satSigmaB0_substStr, satSigmaB0_substNum, satSigmaB0_substNum,
      hs_ev1 (updateEnv ρ 0 i), hs_ev2 (updateEnv zeroNumEnv 0 i), hstrL _, hstrR _]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv (σ 0) _) E.predMap.bitForm [E.predMap.bitVar] _ _
      E.predMap_closed fun q hq => by rcases List.mem_singleton.mp hq with rfl; simp [NumTerm.eval, updateEnv]
  have hsp : ∀ i, satSigmaB0 (updateEnv ρ 0 i) (updateEnv σ 1 y)
      ((E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)).substStr 1 E.predMap) =
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y)
        ((E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)).substStr 1 E.predMap) := fun i => by
    have hp_ev1 : ∀ ρ', E.predMap.eval ρ' (updateEnv σ 1 y) = E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y) :=
      fun ρ' => strDef_eval_upto1 E.predMap E.predMap_str01 (E.predMap_len ▸ E.vertLen_closed)
        E.predMap_closed ρ' σ y
    have hp_ev2 : ∀ ρ', E.predMap.eval ρ' (pairStrEnv (σ 0) y) = E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y) :=
      fun ρ' => strDef_eval_closed E.predMap (E.predMap_len ▸ E.vertLen_closed) E.predMap_closed
        ρ' zeroNumEnv (pairStrEnv (σ 0) y)
    have hstrL : ∀ ρ', satSigmaB0 ρ'
        (updateEnv (updateEnv σ 1 y) 1 (E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y))) E.succMap.bitForm =
        satSigmaB0 ρ' (pairStrEnv (σ 0) (E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y))) E.succMap.bitForm :=
      fun ρ' => satSigmaB0_congr_str_upto1 ρ'
        (updateEnv (updateEnv σ 1 y) 1 (E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y)))
        (pairStrEnv (σ 0) (E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y)))
        E.succMap.bitForm hs0_s1 (by simp [updateEnv, pairStrEnv]) (by simp [updateEnv, pairStrEnv])
    have hstrR : ∀ ρ', satSigmaB0 ρ'
        (updateEnv (pairStrEnv (σ 0) y) 1 (E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y))) E.succMap.bitForm =
        satSigmaB0 ρ' (pairStrEnv (σ 0) (E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y))) E.succMap.bitForm :=
      fun ρ' => satSigmaB0_congr_str_upto1 ρ'
        (updateEnv (pairStrEnv (σ 0) y) 1 (E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y)))
        (pairStrEnv (σ 0) (E.predMap.eval zeroNumEnv (pairStrEnv (σ 0) y)))
        E.succMap.bitForm hs0_s1 (by simp [pairStrEnv]) (by simp [pairStrEnv])
    rw [satSigmaB0_substStr, satSigmaB0_substStr, satSigmaB0_substNum, satSigmaB0_substNum,
      hp_ev1 (updateEnv ρ 0 i), hp_ev2 (updateEnv zeroNumEnv 0 i), hstrL _, hstrR _]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv (σ 0) _) E.succMap.bitForm [E.succMap.bitVar] _ _
      E.succMap_closed fun q hq => by rcases List.mem_singleton.mp hq with rfl; simp [NumTerm.eval, updateEnv]
  let s0 := E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)
  let p0 := E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)
  let notZero := SigmaB0Form.bEx 0 E.vertLen (.mem (.var 0) 1)
  let hasOutF := SigmaB0Form.and (.neg (.bAll 0 E.vertLen (.iff s0 (.mem (.var 0) 1))))
    (.and (.bEx 0 E.vertLen s0) (.bAll 0 E.vertLen (.iff (p0.substStr 1 E.succMap) (.mem (.var 0) 1))))
  let hasInF := SigmaB0Form.and notZero
    (.and (.neg (.bAll 0 E.vertLen (.iff p0 (.mem (.var 0) 1))))
      (.bAll 0 E.vertLen (.iff (s0.substStr 1 E.predMap) (.mem (.var 0) 1))))
  have hnz : satSigmaB0 ρ (updateEnv σ 1 y) notZero = satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) notZero := by
    dsimp only [notZero, satSigmaB0]; rw [hm]; exact congrArg (List.any _) (funext fun i => hmem0 i ρ)
  have hout : satSigmaB0 ρ (updateEnv σ 1 y) hasOutF = satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) hasOutF := by
    have hiff1 : ∀ i, satSigmaB0 (updateEnv ρ 0 i) (updateEnv σ 1 y) (.iff s0 (.mem (.var 0) 1)) =
        satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y) (.iff s0 (.mem (.var 0) 1)) := fun i => by
      rw [satSigmaB0_iff_bool, satSigmaB0_iff_bool]; dsimp only [s0]; rw [hs0 i, hmem0 i ρ]
    have hiff2 : ∀ i, satSigmaB0 (updateEnv ρ 0 i) (updateEnv σ 1 y)
          (.iff (p0.substStr 1 E.succMap) (.mem (.var 0) 1)) =
        satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y)
          (.iff (p0.substStr 1 E.succMap) (.mem (.var 0) 1)) := fun i => by
      rw [satSigmaB0_iff_bool, satSigmaB0_iff_bool]; dsimp only [p0]; rw [hps i, hmem0 i ρ]
    dsimp only [hasOutF, satSigmaB0]
    rw [hm, congrArg (List.all _) (funext hiff1), congrArg (List.any _) (funext hs0),
      congrArg (List.all _) (funext hiff2)]
  have hin : satSigmaB0 ρ (updateEnv σ 1 y) hasInF = satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) hasInF := by
    have hiff1 : ∀ i, satSigmaB0 (updateEnv ρ 0 i) (updateEnv σ 1 y) (.iff p0 (.mem (.var 0) 1)) =
        satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y) (.iff p0 (.mem (.var 0) 1)) := fun i => by
      rw [satSigmaB0_iff_bool, satSigmaB0_iff_bool]; dsimp only [p0]; rw [hp0 i, hmem0 i ρ]
    have hiff2 : ∀ i, satSigmaB0 (updateEnv ρ 0 i) (updateEnv σ 1 y)
          (.iff (s0.substStr 1 E.predMap) (.mem (.var 0) 1)) =
        satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv (σ 0) y)
          (.iff (s0.substStr 1 E.predMap) (.mem (.var 0) 1)) := fun i => by
      rw [satSigmaB0_iff_bool, satSigmaB0_iff_bool]; dsimp only [s0]; rw [hsp i, hmem0 i ρ]
    dsimp only [hasInF]; change (satSigmaB0 ρ (updateEnv σ 1 y) notZero && _) = _
    rw [hnz]; congr 1
    dsimp only [satSigmaB0]
    rw [hm, congrArg (List.all _) (funext hiff1), congrArg (List.all _) (funext hiff2)]
  have hlen : satSigmaB0 ρ (updateEnv σ 1 y) (.eq (.len 1) E.vertLen) =
      satSigmaB0 zeroNumEnv (pairStrEnv (σ 0) y) (.eq (.len 1) E.vertLen) := by
    have hm0 := hm ρ; dsimp only [satSigmaB0, NumTerm.eval] at hm0 ⊢
    simp only [NumTerm.evalLen, updateEnv_same, pairStrEnv_one, hm0]; rfl
  exact congrArg₂ (· && ·) hlen
    (congrArg₂ (· || ·) (congrArg₂ (· && ·) (congrArg Bool.not hnz) (congrArg Bool.not hout))
      (congrArg₂ (· && ·) hnz
        (congrArg Bool.not (by rw [satSigmaB0_iff_bool, satSigmaB0_iff_bool, hin, hout]))))

private theorem numTerm_eval_updateStr_unused' (Z : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, t.hasStrVar Z = false → t.eval ρ (updateEnv σ Z w) = t.eval ρ σ := by
  intro t; induction t with
  | var _ | zero | one => intro _; rfl
  | len U => intro h; dsimp only [NumTerm.hasStrVar] at h
             have hne : U ≠ Z := fun he => by subst he; simp at h
             dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ hne]
  | add a b iha ihb | mul a b iha ihb =>
      intro h; simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.eval, NumTerm.evalLen] at *; rw [iha h.1, ihb h.2]

/-- Standard two-sorted soundness of `SOPlusSearchProof P` for `P ∈ {localSearch, sod, eol}`. -/
theorem soPlusSearchProof_sound {P : SOPlusSearchPrinciple} {L Γ Δ}
    (π : SOPlusSearchProof P L Γ Δ) : ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSigmaB1Sequent ρ σ L Γ Δ := by
  induction π with
  | ofV0 π₀ =>
      intro ρ σ _ hΓ; obtain ⟨φ, hφ, hsat⟩ := v0Proof_sound π₀ ρ σ hΓ
      exact ⟨.s0 φ, List.mem_map_of_mem hφ, hsat⟩
  | ofV0Ext π₀ =>
      intro ρ σ _ hΓ; obtain ⟨φ, hφ, hsat⟩ := v0ExtProof_sound π₀ ρ σ hΓ
      exact ⟨.s0 φ, List.mem_map_of_mem hφ, hsat⟩
  | lenAx X t hL =>
      intro ρ σ hLen _; exact ⟨.s0 (.eq (.len X) t), List.mem_cons_self, by
        dsimp [satSigmaB1, satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true (hLen (X, t) hL)⟩
  | weakLen _ _ ih => exact fun ρ σ hLen hΓ => ih ρ σ (fun p hp => hLen p (List.mem_cons_of_mem _ hp)) hΓ
  | weakL _ _ ih => exact fun ρ σ hLen hΓ => ih ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
  | weakR _ _ ih => exact fun ρ σ hLen hΓ => let ⟨δ, hδ, hs⟩ := ih ρ σ hLen hΓ; ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | contrL _ _ ih => exact fun ρ σ hLen hΓ => ih ρ σ hLen fun γ hγ => (by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact hΓ γ List.mem_cons_self
      · exact hΓ γ h1)
  | contrR _ _ ih =>
      intro ρ σ hLen hΓ; obtain ⟨δ, hδ, hs⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | h1; exact ⟨δ, List.mem_cons_self, hs⟩; exact ⟨δ, h1, hs⟩
  | exchL _ _ _ ih => exact fun ρ σ hLen hΓ => ih ρ σ hLen fun γ hγ => hΓ γ (by
      simp only [List.mem_append, List.mem_cons] at hγ ⊢
      exact hγ.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
        fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr))
  | exchR _ _ _ ih =>
      intro ρ σ hLen hΓ; obtain ⟨δ, hδ, hs⟩ := ih ρ σ hLen hΓ
      refine ⟨δ, ?_, hs⟩; simp only [List.mem_append, List.mem_cons] at hδ ⊢
      exact hδ.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
        fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr)
  | exStrR Y t φ F hlen _ ih =>
      intro ρ σ hLen hΓ; obtain ⟨δ, hδ, hs⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · refine ⟨.bExStr Y t φ, List.mem_cons_self, F.eval ρ σ, by rw [SigmaB0StrDef.eval_length, hlen], ?_⟩
        dsimp [satSigmaB1] at hs; rwa [satSigmaB0_substStr] at hs
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hs⟩
  | exStrRename Y Z t φ hL _ ih =>
      intro ρ σ hLen hΓ; obtain ⟨δ, hδ, hs⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · refine ⟨.bExStr Y t φ, List.mem_cons_self, σ Z, hLen (Z, t) hL, ?_⟩
        dsimp [satSigmaB1] at hs; rwa [satSigmaB0_renameStr] at hs
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hs⟩
  | comp Y t ψ x hx hY_t hY_ψ =>
      intro ρ σ _ _
      let w : Word := (List.range (t.eval ρ σ)).map fun i => satSigmaB0 (updateEnv ρ x i) σ ψ
      refine ⟨.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)), List.mem_cons_self, w, by simp [w], ?_⟩
      dsimp [satSigmaB0]; rw [numTerm_eval_updateStr_unused' Y w ρ σ t hY_t]
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq]
      intro i hi; dsimp [satSigmaB0]; simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      rw [satSigmaB0_updateStr_unused Y w σ ψ (updateEnv ρ x i) hY_ψ]
      dsimp [OracleCircuit.lookup, w]; rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  | cutSigmaB0 φ _ _ ih₁ ih₂ =>
      intro ρ σ hLen hΓ; obtain ⟨δ, hδ, hs⟩ := ih₁ ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ih₂ ρ σ hLen fun γ hγ => by rcases List.mem_cons.mp hγ with rfl | h'; exact hs; exact hΓ γ h'
      · exact ⟨δ, hrest, hs⟩
  | @cutSigmaB1 Lc Γc Δc Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ _ _ ih₁ ih₂ =>
      intro ρ σ hLen hΓ; obtain ⟨δ, hδ, hs⟩ := ih₁ ρ σ hLen hΓ
      rcases List.mem_cons.mp hδ with rfl | hrest
      · obtain ⟨w, hwlen, hwsat⟩ := hs; let σ' := updateEnv σ Z w
        have hLen' : ∀ p ∈ (Z, t) :: Lc, (σ' p.1).length = p.2.eval ρ σ' := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp [σ']; rw [updateEnv_same, numTerm_eval_updateStr_unused' Z w ρ σ t hZ_t]; exact hwlen
          · obtain ⟨hne, hnu⟩ := hZ_L p hp'
            dsimp [σ']; rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused' Z w ρ σ p.2 hnu]; exact hLen p hp'
        have hΓ' : ∀ γ ∈ sigmaB0RenameStr Y Z φ :: Γc, satSigmaB0 ρ σ' γ = true := fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ'
          · rw [satSigmaB0_renameStr_update Y Z w φ hZ_φ ρ σ]; exact hwsat
          · rw [satSigmaB0_updateStr_unused Z w σ γ ρ (hZ_Γ γ hγ')]; exact hΓ γ hγ'
        obtain ⟨δ', hδ', hs'⟩ := ih₂ ρ σ' hLen' hΓ'
        exact ⟨δ', hδ', (satSigmaB1_updateStr_unused Z w ρ σ δ' (hZ_Δ δ' hδ')).mp hs'⟩
      · exact ⟨δ, hrest, hs⟩
  | localSearchAx _ I =>
      intro ρ σ _ _
      let x := σ 0
      have hm_eq : I.stateLen.eval ρ σ = I.stateLen.eval zeroNumEnv (pairStrEnv x []) := by
        rw [numTerm_eval_congr_str ρ σ (pairStrEnv x []) I.stateLen fun q hq => by
          rw [I.stateLen_str0] at hq; have : q = 0 := Nat.le_zero.mp hq; subst this; rfl]
        exact numTerm_closed_eval_pair I.stateLen I.stateLen_str0 I.stateLen_closed ρ x []
      by_cases hinit : I.valid x (I.init x) = true
      · obtain ⟨hlen_y, hval_y, hopt_y⟩ := I.findOptimum_valid_spec x hinit
        refine ⟨.bExStr 1 I.stateLen I.exactLenVer, List.mem_cons_self, I.findOptimum x,
          hm_eq ▸ hlen_y, ?_⟩
        rw [I.sat_exactLenVer_congr ρ σ]
        have hsol : I.exactLenSearchProblem.Sol x (I.findOptimum x) = true :=
          (I.exactLen_Sol_iff x (I.findOptimum x)).mpr ⟨hlen_y, Or.inr ⟨hval_y, hopt_y⟩⟩
        exact ((Bool.and_eq_true _ _).mp hsol).2
      · refine ⟨.bExStr 1 I.stateLen I.exactLenVer, List.mem_cons_self, I.init x,
          hm_eq ▸ I.init_length x, ?_⟩
        rw [I.sat_exactLenVer_congr ρ σ]
        have hsol : I.exactLenSearchProblem.Sol x (I.init x) = true :=
          (I.exactLen_Sol_iff x (I.init x)).mpr ⟨I.init_length x, Or.inl (Bool.eq_false_iff.mpr hinit)⟩
        exact ((Bool.and_eq_true _ _).mp hsol).2
  | sodAx _ S =>
      intro ρ σ _ _
      obtain ⟨y₀, hy₀⟩ := S.total (σ 0)
      rcases (S.Sol_iff (σ 0) y₀).mp hy₀ with ⟨u, hu, _, hsink⟩
      have hm_eq : S.mTerm.eval ρ σ = S.mTerm.eval zeroNumEnv (pairStrEnv (σ 0) []) := by
        rw [numTerm_eval_congr_str ρ σ (pairStrEnv (σ 0) []) S.mTerm fun q hq => by
          rw [S.mTerm_str0] at hq; have : q = 0 := Nat.le_zero.mp hq; subst this; rfl]
        exact numTerm_closed_eval_pair S.mTerm S.mTerm_str0 S.mTerm_closed ρ (σ 0) []
      let y := fixedUnaryWord u (S.mTerm.eval zeroNumEnv (pairStrEnv (σ 0) []))
      refine ⟨.bExStr 1 S.mTerm S.paddedVer, List.mem_cons_self, y, hm_eq ▸ fixedUnaryWord_length hu, ?_⟩
      exact S.sat_paddedVer_fixedUnary ρ σ hu hsink
  | eolAx _ E =>
      intro ρ σ _ _
      obtain ⟨y, hy⟩ := E.total (σ 0)
      have hlen_y0 : y.length = E.vertLen.eval zeroNumEnv (pairStrEnv (σ 0) []) :=
        ((E.Sol_iff (σ 0) y).mp hy).1
      have hm_eq : E.vertLen.eval ρ σ = E.vertLen.eval zeroNumEnv (pairStrEnv (σ 0) []) := by
        rw [numTerm_eval_congr_str ρ σ (pairStrEnv (σ 0) []) E.vertLen fun q hq => by
          rw [E.vertLen_str0] at hq; have : q = 0 := Nat.le_zero.mp hq; subst this; rfl]
        exact numTerm_closed_eval_pair E.vertLen E.vertLen_str0 E.vertLen_closed ρ (σ 0) []
      refine ⟨.bExStr 1 E.vertLen E.toSearchProblem.ver, List.mem_cons_self, y, hm_eq ▸ hlen_y0, ?_⟩
      rw [E.sat_ver_congr ρ σ y]
      exact ((Bool.and_eq_true _ _).mp hy).2

/-- Embeds any `V0CalcProof` (`V⁰`) into `SOPlusSearchProof P` for `P ∈ {localSearch, sod, eol}`. -/
def v0Calc_to_soPlusSearch (P : SOPlusSearchPrinciple) :
    {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} →
    V0CalcProof L Γ Δ → SOPlusSearchProof P L Γ Δ
  | _, _, _, .ofV0 π₀ => .ofV0 π₀
  | _, _, _, .ofV0Ext π₀ => .ofV0Ext π₀
  | _, _, _, .lenAx X t hL => .lenAx X t hL
  | _, _, _, .weakLen p π => .weakLen p (v0Calc_to_soPlusSearch P π)
  | _, _, _, .weakL φ π => .weakL φ (v0Calc_to_soPlusSearch P π)
  | _, _, _, .weakR δ π => .weakR δ (v0Calc_to_soPlusSearch P π)
  | _, _, _, .contrL φ π => .contrL φ (v0Calc_to_soPlusSearch P π)
  | _, _, _, .contrR δ π => .contrR δ (v0Calc_to_soPlusSearch P π)
  | _, _, _, .exchL φ ψ π => .exchL φ ψ (v0Calc_to_soPlusSearch P π)
  | _, _, _, .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (v0Calc_to_soPlusSearch P π)
  | _, _, _, .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (v0Calc_to_soPlusSearch P π)
  | _, _, _, .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (v0Calc_to_soPlusSearch P π)
  | _, _, _, .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | _, _, _, .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (v0Calc_to_soPlusSearch P p1) (v0Calc_to_soPlusSearch P p2)
  | _, _, _, .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 p1 p2 =>
      .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 (v0Calc_to_soPlusSearch P p1) (v0Calc_to_soPlusSearch P p2)
  | _, _, _, .numOnesAx hT .. => nomatch hT
  | _, _, _, .bfvAx hT .. => nomatch hT
  | _, _, _, .indSigmaB1 hT .. => nomatch hT

/-- Weakens the length, `Σ^B_0`-antecedent, and `Σ^B_1`-succedent contexts of `SOPlusSearchProof P`. -/
def soPlusWeakenLen {P : SOPlusSearchPrinciple} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (L' : List (Nat × NumTerm)) → SOPlusSearchProof P L Γ Δ → SOPlusSearchProof P (L' ++ L) Γ Δ
  | [], π => π
  | p :: L', π => .weakLen p (soPlusWeakenLen L' π)

/-- Prepends `Σ^B_0` antecedents to a `SOPlusSearchProof P`. -/
def soPlusWeakenL {P : SOPlusSearchPrinciple} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (Γ' : List SigmaB0Form) → SOPlusSearchProof P L Γ Δ → SOPlusSearchProof P L (Γ' ++ Γ) Δ
  | [], π => π
  | φ :: Γ', π => .weakL φ (soPlusWeakenL Γ' π)

/-- Prepends `Σ^B_1` succedents to a `SOPlusSearchProof P`. -/
def soPlusWeakenR {P : SOPlusSearchPrinciple} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (Δ' : List SigmaB1Form) → SOPlusSearchProof P L Γ Δ → SOPlusSearchProof P L Γ (Δ' ++ Δ)
  | [], π => π
  | δ :: Δ', π => .weakR δ (soPlusWeakenR Δ' π)

/-- Lifts a closed singleton `SOPlusSearchProof P [] [] [δ]` into `(L, Γ, δ :: Δ)`. -/
def soPlusLiftSingleton {P : SOPlusSearchPrinciple} {δ : SigmaB1Form}
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form)
    (π : SOPlusSearchProof P [] [] [δ]) : SOPlusSearchProof P L Γ (δ :: Δ) := by
  have h1 : SOPlusSearchProof P L Γ [δ] := by
    have a := soPlusWeakenLen L π; rw [List.append_nil] at a
    have b := soPlusWeakenL Γ a; rw [List.append_nil] at b
    exact b
  induction Δ with
  | nil => exact h1
  | cons d Δ ih => exact .exchR (Δ₁ := []) d δ (.weakR d ih)

private def v0_bEx_or_bAll_neg {Γ : List SigmaB0Form} (x : Nat) (b : NumTerm)
    (body : SigmaB0Form) (mkBody : Nat → SigmaB0Form)
    (hshape : ∀ k, max b.maxVar (max body.maxVar (max (listMaxVar Γ) (listMaxVar [.bEx x b body]))) < k →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var k)) NumTerm.var body (mkBody k)) :
    V0ExtProof Γ [.bEx x b body, .bAll x b (.neg body)] := by
  have h0 : V0ExtProof Γ [.bAll x b (.neg body), .bEx x b body] :=
    v0BAllIntro x b (.neg body) (fun k => .neg (mkBody k))
      (fun k hk => hshape k (by
        have h1 : listMaxVar [.bEx x b body] ≤ listMaxVar [SigmaB0Form.bEx x b body] := le_refl _
        dsimp [SigmaB0Form.maxVar] at hk ⊢; omega))
      fun k hk => by
        have hk' : max b.maxVar (max body.maxVar (max (listMaxVar Γ) (listMaxVar [.bEx x b body]))) < k := by
          dsimp [SigmaB0Form.maxVar] at hk ⊢; omega
        refine v0CaseSplit (mkBody k) ?_ (v0w_ (.ax (.neg (mkBody k))))
        have hwit : V0ExtProof [.lt (.var k) b, mkBody k] [.bEx x b body] :=
          v0BExWit x b (.var k) body (mkBody k) (hshape k hk')
            (v0wL_ (.ax (.lt (.var k) b))) (v0wL_ (.ax (mkBody k)))
        exact v0w_ hwit
  exact v0W h0 (mem_refl_ Γ) (by v0mem)

/-- General two-sided shape equivalence for `S.hasInNumForm`. -/
theorem sameArithShapeEnv_hasInNumForm (S : SoDAC0Instance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (u₁ u₂ : NumTerm)
    (hbase : ∀ y < S.toBoundedIter.baseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) :
    SameArithShapeEnv A s₁ s₂ (S.hasInNumForm u₁) (S.hasInNumForm u₂) := by
  dsimp only [SoDAC0Instance.hasInNumForm]
  set w₁ := max S.toBoundedIter.baseVar u₁.maxVar + 1
  set w₂ := max S.toBoundedIter.baseVar u₂.maxVar + 1
  refine ⟨evalSub_eq_iff u₁ u₂ .zero .zero s₁ s₂ hu (fun _ _ _ => rfl), hu, fun tw => ?_⟩
  refine sameArithShapeEnv_edgeAt S.toBoundedIter A (updateEnv s₁ w₁ tw) (updateEnv s₂ w₂ tw)
    (.var w₁) u₁ (.var w₂) u₂
    (fun y hy ρ L hA => by
      have hbase_le : S.toBoundedIter.edgeBaseVar ≤ S.toBoundedIter.baseVar := by
        dsimp [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega
      simp only [updateEnv, show y ≠ w₁ by omega, show y ≠ w₂ by omega, ite_false]
      exact hbase y (Nat.lt_of_lt_of_le hy hbase_le) ρ L hA)
    (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
    fun ρ L hA => by
      have h1 : evalSub (updateEnv s₁ w₁ tw) ρ L u₁ = evalSub s₁ ρ L u₁ :=
        evalLen_congr_upto _ _ L u₁ fun y hy => by simp [updateEnv, show y ≠ w₁ by omega]
      have h2 : evalSub (updateEnv s₂ w₂ tw) ρ L u₂ = evalSub s₂ ρ L u₂ :=
        evalLen_congr_upto _ _ L u₂ fun y hy => by simp [updateEnv, show y ≠ w₂ by omega]
      rw [h1, h2]; exact hu ρ L hA

/-- General two-sided shape equivalence for `S.sinkNumForm`. -/
theorem sameArithShapeEnv_sinkNumForm (S : SoDAC0Instance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (u₁ u₂ : NumTerm)
    (hbase : ∀ y < S.toBoundedIter.baseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) :
    SameArithShapeEnv A s₁ s₂ (S.sinkNumForm u₁) (S.sinkNumForm u₂) := by
  dsimp only [SoDAC0Instance.sinkNumForm]
  set v₁ := max S.toBoundedIter.baseVar u₁.maxVar + 2
  set v₂ := max S.toBoundedIter.baseVar u₂.maxVar + 2
  have hm_lt : S.mTerm.maxVar < S.toBoundedIter.baseVar := by
    dsimp [SoDAC0Instance.toBoundedIter, BoundedIterInstance.baseVar]; omega
  refine ⟨sameArithShapeEnv_hasInNumForm S A s₁ s₂ u₁ u₂ hbase hu,
    fun ρ L hA => congrArg (· + 1) (evalLen_congr_upto _ _ L S.mTerm fun y hy =>
      hbase y (Nat.lt_of_le_of_lt hy hm_lt) ρ L hA),
    fun tv => ?_⟩
  have h1 : ∀ ρ L, satArithList A ρ L →
      evalSub (updateEnv s₁ v₁ tv) ρ L u₁ = evalSub (updateEnv s₂ v₂ tv) ρ L u₂ :=
    fun ρ L hA => by
      have ha : evalSub (updateEnv s₁ v₁ tv) ρ L u₁ = evalSub s₁ ρ L u₁ :=
        evalLen_congr_upto _ _ L u₁ fun y hy => by simp [updateEnv, show y ≠ v₁ by omega]
      have hb : evalSub (updateEnv s₂ v₂ tv) ρ L u₂ = evalSub s₂ ρ L u₂ :=
        evalLen_congr_upto _ _ L u₂ fun y hy => by simp [updateEnv, show y ≠ v₂ by omega]
      rw [ha, hb]; exact hu ρ L hA
  refine ⟨evalSub_lt_iff u₁ u₂ (.var v₁) (.var v₂) _ _ h1 (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
    sameArithShapeEnv_edgeAt S.toBoundedIter A (updateEnv s₁ v₁ tv) (updateEnv s₂ v₂ tv) u₁ (.var v₁) u₂ (.var v₂)
      (fun y hy ρ L hA => by
        have hbase_le : S.toBoundedIter.edgeBaseVar ≤ S.toBoundedIter.baseVar := by
          dsimp [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega
        simp only [updateEnv, show y ≠ v₁ by omega, show y ≠ v₂ by omega, ite_false]
        exact hbase y (Nat.lt_of_lt_of_le hy hbase_le) ρ L hA)
      h1 (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩

/-- **Theorem (`V⁰ ⊢ SoD`, `V0ExtProof` form):** `V⁰` proves existence of a sink `u ≤ S.mTerm`. -/
def v0Ext_proves_sod (S : SoDAC0Instance) :
    V0ExtProof []
      [.bEx S.toBoundedIter.baseVar (.add S.mTerm .one) (S.sinkNumForm (.var S.toBoundedIter.baseVar))] := by
  let u := S.toBoundedIter.baseVar
  let m := S.mTerm
  have hm_lt : m.maxVar < u := by dsimp [u, m, SoDAC0Instance.toBoundedIter, BoundedIterInstance.baseVar]; omega
  let wit : SigmaB0Form := .bEx u (.add m .one) (S.sinkNumForm (.var u))
  let strict (rT : NumTerm) : SigmaB0Form := .bEx u (.add m .one) (.and (.le rT (.var u)) (S.hasInNumForm (.var u)))
  let invBody (rT : NumTerm) : SigmaB0Form := .or wit (strict rT)
  let rVar := (invBody .zero).maxVar + 1
  let inv := invBody (.var rVar)
  let z := inv.maxVar + 1
  have hr_gt_u : u + 2 < rVar := by
    have hsink_ge : u + 2 ≤ (S.sinkNumForm (.var u)).maxVar := by
      dsimp [SoDAC0Instance.sinkNumForm, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    dsimp [rVar, invBody, wit, SigmaB0Form.maxVar] at *; omega
  have hr_gt_m : m.maxVar < rVar := Nat.lt_trans hm_lt (by omega)
  have hz_gt_r : rVar < z := by
    have : rVar ≤ inv.maxVar := by dsimp [inv, invBody, strict, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    omega
  have hs_var : ∀ (X : Nat) (_hX : u ≤ X) (t : NumTerm),
      SameArithShapeEnv [] (updateEnv NumTerm.var X t) NumTerm.var (S.sinkNumForm (.var X)) (S.sinkNumForm t) :=
    fun X _ t => sameArithShapeEnv_sinkNumForm S [] _ _ (.var X) t
      (fun y hy _ _ _ => by simp [updateEnv, show y ≠ X by omega])
      fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]
  have hhasIn_var : ∀ (X : Nat) (_hX : u ≤ X) (t : NumTerm),
      SameArithShapeEnv [] (updateEnv NumTerm.var X t) NumTerm.var (S.hasInNumForm (.var X)) (S.hasInNumForm t) :=
    fun X _ t => sameArithShapeEnv_hasInNumForm S [] _ _ (.var X) t
      (fun y hy _ _ _ => by simp [updateEnv, show y ≠ X by omega])
      fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]
  have hinv_shape : ∀ s : NumTerm, numTermAvoidsVar u s →
      SameArithShapeEnv [] (updateEnv NumTerm.var rVar s) NumTerm.var inv (invBody s) := fun s hs =>
    ⟨sameArithShapeEnv_self [] wit _ _ (fun y hy _ _ _ => by
        have hlt : wit.maxVar < rVar := by dsimp [rVar, invBody, SigmaB0Form.maxVar]; omega
        simp [updateEnv, show y ≠ rVar by omega]),
     ⟨fun ρ L _ => congrArg (· + 1) (evalLen_congr_upto _ _ L m fun y hy => by
        simp [updateEnv, show y ≠ rVar by omega]),
      fun tu => ⟨evalSub_le_iff (.var rVar) s (.var u) (.var u) _ _
          (fun ρ L _ => by
            rw [evalSub_update_avoids NumTerm.var u tu ρ L s hs]
            simp [evalSub, NumTerm.evalLen, updateEnv, show rVar ≠ u by omega])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
        sameArithShapeEnv_hasInNumForm S [] _ _ (.var u) (.var u)
          (fun y hy _ _ _ => by simp [updateEnv, show y ≠ u by omega, show y ≠ rVar by omega])
          fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩⟩⟩
  have strict_intro : ∀ (rT uT : NumTerm) (_hr : numTermAvoidsVar u rT),
      V0ExtProof [.lt uT (.add m .one), .le rT uT, S.hasInNumForm uT] [strict rT] := fun rT uT hr =>
    v0BExWit u (.add m .one) uT (.and (.le rT (.var u)) (S.hasInNumForm (.var u)))
      (.and (.le rT uT) (S.hasInNumForm uT))
      ⟨evalSub_le_iff rT rT (.var u) uT _ _
          (fun ρ L _ => evalSub_update_avoids NumTerm.var u uT ρ L rT hr)
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
       hhasIn_var u (le_refl u) uT⟩
      (v0wL_ (.ax (.lt uT (.add m .one))))
      (.andR _ _ (v0wL_ (.ax (.le rT uT))) (v0wL_ (.ax (S.hasInNumForm uT))))
  have hbase : V0ExtProof [] [inv.substNum rVar .zero] := by
    have h0m : V0ExtProof [] [.lt .zero (.add m .one)] :=
      v0ArithTrue (.lt .zero (.add m .one)) rfl fun _ _ => by
        dsimp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.zero_lt_succ _)
    have h00 : V0ExtProof [] [.le .zero .zero] :=
      v0ArithTrue (.le .zero .zero) rfl fun _ _ => by dsimp [satArithAtom, NumTerm.evalLen]; rfl
    have h0eq : V0ExtProof [] [.eq .zero .zero] :=
      v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by dsimp [satArithAtom, NumTerm.evalLen]; rfl
    have hhas0 : V0ExtProof [] [S.hasInNumForm .zero] := .orR₁ _ _ h0eq
    have hst0 : V0ExtProof [] [strict .zero] :=
      v0Cut1 (.lt .zero (.add m .one)) h0m (v0Cut1 (.le .zero .zero) (v0wL_ h00)
        (v0Cut1 (S.hasInNumForm .zero) (v0wL_ hhas0) (v0wL_ (strict_intro .zero .zero trivial))))
    exact v0Cut1 (invBody .zero) (.orR₂ _ _ hst0)
      (v0SubstShape rVar .zero inv (invBody .zero) (hinv_shape .zero trivial)).2
  have hstep : V0ExtProof [.lt (.var z) m, inv.substNum rVar (.var z)]
      [inv.substNum rVar (.add (.var z) .one)] := by
    refine v0Cut1 (invBody (.var z)) (v0wL_ (v0SubstShape rVar (.var z) inv (invBody (.var z))
      (hinv_shape (.var z) (by dsimp [numTermAvoidsVar]; omega))).1) ?_
    refine v0Cut1 (invBody (.add (.var z) .one)) ?_
      (v0wL_ (v0SubstShape rVar (.add (.var z) .one) inv (invBody (.add (.var z) .one))
        (hinv_shape (.add (.var z) .one) (by dsimp [numTermAvoidsVar]; exact ⟨by omega, trivial⟩))).2)
    refine .orL wit (strict (.var z)) (.orR₁ _ _ (v0wL_ (.ax wit))) ?_
    refine v0BExElim u (.add m .one) (.and (.le (.var z) (.var u)) (S.hasInNumForm (.var u)))
      (fun u' => .and (.le (.var z) (.var u')) (S.hasInNumForm (.var u')))
      (fun u' hu' => by
        have hzu' : z < u' := by
          have := (Nat.max_lt.mp hu').2
          have : z ≤ (SigmaB0Form.and (.le (.var z) (.var u)) (S.hasInNumForm (.var u))).maxVar := by
            dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
          omega
        exact ⟨evalSub_le_iff (.var z) (.var z) (.var u) (.var u') _ _
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show z ≠ u by omega])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
          hhasIn_var u (le_refl u) (.var u')⟩)
      fun u' hu' => ?_
    have hu'_gt_z : z < u' := by
      have := (Nat.max_lt.mp hu').2
      have : z ≤ (SigmaB0Form.and (.le (.var z) (.var u)) (S.hasInNumForm (.var u))).maxVar := by
        dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      omega
    refine v0SwapL _ _ (v0AndL _ _ ?_)
    let vB := max u (NumTerm.var u').maxVar + 2
    let outBody (vT : NumTerm) : SigmaB0Form := .and (.lt (.var u') vT) (S.toBoundedIter.edgeAt (.var u') vT)
    have hsplit : V0ExtProof [] [.bEx vB (.add m .one) (outBody (.var vB)),
        .bAll vB (.add m .one) (.neg (outBody (.var vB)))] :=
      v0_bEx_or_bAll_neg vB (.add m .one) (outBody (.var vB)) (fun k => outBody (.var k)) fun k hk =>
        ⟨fun _ _ _ => by
            simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ vB by dsimp [vB, NumTerm.maxVar]; omega],
         sameArithShapeEnv_edgeAt S.toBoundedIter [] (updateEnv NumTerm.var vB (.var k)) NumTerm.var
           (.var u') (.var vB) (.var u') (.var k)
           (fun y hy _ _ _ => by
              have : S.toBoundedIter.edgeBaseVar ≤ u := by
                dsimp [u, SoDAC0Instance.toBoundedIter, BoundedIterInstance.edgeBaseVar,
                  BoundedIterInstance.baseVar]
                omega
              simp [updateEnv, show y ≠ vB by omega])
           (fun _ _ _ => by
              simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ vB by dsimp [vB, NumTerm.maxVar]; omega])
           (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩
    refine .cut (.bEx vB (.add m .one) (outBody (.var vB)))
      (.cut (.bAll vB (.add m .one) (.neg (outBody (.var vB))))
        (v0w_ hsplit)
        (by
          have hwit_ok : V0ExtProof [S.hasInNumForm (.var u'),
              .bAll vB (.add m .one) (.neg (outBody (.var vB))), .lt (.var u') (.add m .one)] [wit] :=
            v0BExWit u (.add m .one) (.var u') (S.sinkNumForm (.var u)) (S.sinkNumForm (.var u'))
              (hs_var u (le_refl u) (.var u'))
              (v0wL_ (.ax (.lt (.var u') (.add m .one))))
              (.andR _ _ (v0wL_ (.ax (S.hasInNumForm (.var u'))))
                (v0wL_ (.ax (.bAll vB (.add m .one) (.neg (outBody (.var vB)))))))
          exact v0w_ (.orR₁ _ _ hwit_ok)))
      (v0BExElim vB (.add m .one) (outBody (.var vB)) (fun v' => outBody (.var v'))
        (fun v' _ => ⟨fun _ _ _ => by
            simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ vB by dsimp [vB, NumTerm.maxVar]; omega],
          sameArithShapeEnv_edgeAt S.toBoundedIter [] (updateEnv NumTerm.var vB (.var v')) NumTerm.var
            (.var u') (.var vB) (.var u') (.var v')
            (fun y hy _ _ _ => by
              have : S.toBoundedIter.edgeBaseVar ≤ u := by
                dsimp [u, SoDAC0Instance.toBoundedIter, BoundedIterInstance.edgeBaseVar,
                  BoundedIterInstance.baseVar]
                omega
              simp [updateEnv, show y ≠ vB by omega])
            (fun _ _ _ => by
              simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ vB by dsimp [vB, NumTerm.maxVar]; omega])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩)
        fun v' hv' => by
          have hv'_gt_u' : u' < v' := by
            have := (Nat.max_lt.mp hv').2
            have : u' ≤ (outBody (.var vB)).maxVar := by dsimp [outBody, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
            omega
          refine v0SwapL _ _ (v0AndL _ _ ?_)
          let wBv := max u (NumTerm.var v').maxVar + 1
          have hhasIn_v' : V0ExtProof [.lt (.var u') (.var v'), S.toBoundedIter.edgeAt (.var u') (.var v')]
              [S.hasInNumForm (.var v')] :=
            .orR₂ _ _ (v0BExWit wBv (.var v') (.var u')
              (S.toBoundedIter.edgeAt (.var wBv) (.var v')) (S.toBoundedIter.edgeAt (.var u') (.var v'))
              (sameArithShapeEnv_edgeAt S.toBoundedIter [] (updateEnv NumTerm.var wBv (.var u')) NumTerm.var
                (.var wBv) (.var v') (.var u') (.var v')
                (fun y hy _ _ _ => by
                  have : S.toBoundedIter.edgeBaseVar ≤ u := by
                    dsimp [u, SoDAC0Instance.toBoundedIter, BoundedIterInstance.edgeBaseVar,
                      BoundedIterInstance.baseVar]
                    omega
                  simp [updateEnv, show y ≠ wBv by omega])
                (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
                (fun _ _ _ => by
                  simp [evalSub, NumTerm.evalLen, updateEnv, show v' ≠ wBv by dsimp [wBv, NumTerm.maxVar]; omega]))
              (v0wL_ (.ax (.lt (.var u') (.var v'))))
              (v0wL_ (.ax (S.toBoundedIter.edgeAt (.var u') (.var v')))))
          exact .orR₂ _ _ (v0Cut1 (.le (.add (.var z) .one) (.var v'))
            (v0wL_ (arithImp2 (.le (.var z) (.var u')) (.lt (.var u') (.var v')) (.le (.add (.var z) .one) (.var v'))
              rfl rfl rfl fun ρ L h1 h2 => by
                dsimp [satArithAtom, NumTerm.evalLen] at h1 h2 ⊢
                exact decide_eq_true (Nat.lt_of_le_of_lt (of_decide_eq_true h1) (of_decide_eq_true h2))))
            (v0Cut1 (S.hasInNumForm (.var v')) (v0wL_ hhasIn_v')
              (v0wL_ (strict_intro (.add (.var z) .one) (.var v')
                (by dsimp [numTermAvoidsVar]; exact ⟨by omega, trivial⟩))))))
  have hind : V0ExtProof [] [inv.substNum rVar m] :=
    v0Cut1 (.le m m) (v0ArithTrue (.le m m) rfl fun _ _ => decide_eq_true (Nat.le_refl _))
      (v0IndBounded rVar z m m inv (fun ρ L _ => evalLen_update_above m ρ L rVar _ hr_gt_m)
        hz_gt_r (Nat.lt_trans hr_gt_m hz_gt_r) (Nat.lt_succ_self _) (fun _ h => by cases h) hbase hstep)
  refine v0Cut1 (inv.substNum rVar m) hind
    (v0Cut1 (invBody m) (v0wL_ (v0SubstShape rVar m inv (invBody m)
      (hinv_shape m (numTermAvoidsVar_of_maxVar_lt m hm_lt))).1) ?_)
  refine .orL wit (strict m) (v0wL_ (.ax wit)) ?_
  refine v0BExElim u (.add m .one) (.and (.le m (.var u)) (S.hasInNumForm (.var u)))
    (fun u' => .and (.le m (.var u')) (S.hasInNumForm (.var u')))
    (fun u' hu' => ⟨evalSub_le_iff m m (.var u) (.var u') _ _
        (fun ρ L _ => evalLen_congr_upto _ _ L m fun y hy => by simp [updateEnv, show y ≠ u by omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
      hhasIn_var u (le_refl u) (.var u')⟩)
    fun u' hu' => ?_
  have hu'_gt : u < u' := by
    have := (Nat.max_lt.mp hu').2
    have : u ≤ (SigmaB0Form.and (.le m (.var u)) (S.hasInNumForm (.var u))).maxVar := by
      dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    omega
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  let vB := max u (NumTerm.var u').maxVar + 2
  have hall_no_out : V0ExtProof [.lt (.var u') (.add m .one), .le m (.var u')]
      [.bAll vB (.add m .one) (.neg (.and (.lt (.var u') (.var vB)) (S.toBoundedIter.edgeAt (.var u') (.var vB))))] :=
    v0BAllIntro vB (.add m .one) (.neg (.and (.lt (.var u') (.var vB)) (S.toBoundedIter.edgeAt (.var u') (.var vB))))
      (fun k => .neg (.and (.lt (.var u') (.var k)) (S.toBoundedIter.edgeAt (.var u') (.var k))))
      (fun k _ => ⟨fun _ _ _ => by
          simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ vB by dsimp [vB, NumTerm.maxVar]; omega],
        sameArithShapeEnv_edgeAt S.toBoundedIter [] (updateEnv NumTerm.var vB (.var k)) NumTerm.var
          (.var u') (.var vB) (.var u') (.var k)
          (fun y hy _ _ _ => by
            have : S.toBoundedIter.edgeBaseVar ≤ u := by
              dsimp [u, SoDAC0Instance.toBoundedIter, BoundedIterInstance.edgeBaseVar,
                BoundedIterInstance.baseVar]
              omega
            simp [updateEnv, show y ≠ vB by omega])
          (fun _ _ _ => by
            simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ vB by dsimp [vB, NumTerm.maxVar]; omega])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩)
      fun k _ => .negR _ (v0AndL _ _ (v0w_ (arithBot3 (.le m (.var u')) (.lt (.var u') (.var k))
        (.lt (.var k) (.add m .one)) rfl rfl rfl fun ρ L ha hb hc => by
          dsimp [satArithAtom, NumTerm.evalLen] at ha hb hc
          have h1 := of_decide_eq_true ha; have h2 := of_decide_eq_true hb; have h3 := of_decide_eq_true hc
          omega)))
  exact v0BExWit u (.add m .one) (.var u') (S.sinkNumForm (.var u)) (S.sinkNumForm (.var u'))
    (hs_var u (le_refl u) (.var u')) (v0wL_ (.ax (.lt (.var u') (.add m .one))))
    (.andR _ _ (v0wL_ (.ax (S.hasInNumForm (.var u')))) (v0wL_ hall_no_out))

/-- **Theorem (`V⁰ ⊢ SoD`, `V0CalcProof` form):** Every `SoDAC0Instance` is already provably
total in pure `V⁰` (`V0CalcProof [] [] [.bExStr 1 S.mTerm S.paddedVer]`). -/
def v0Calc_proves_sod (S : SoDAC0Instance) :
    V0CalcProof [] [] [.bExStr 1 S.mTerm S.paddedVer] :=
  v0Calc_least_to_padded_unary (fun t => S.sinkNumForm t) S.mTerm
    S.toBoundedIter.baseVar S.toBoundedIter.baseVar (S.toBoundedIter.baseVar + 3)
    S.mTerm_str0 (by dsimp [SoDAC0Instance.toBoundedIter, BoundedIterInstance.baseVar]; omega)
    (le_refl _) (by omega) (fun t => S.sinkNumForm_str0 t)
    (fun A s₁ s₂ t₁ t₂ => sameArithShapeEnv_sinkNumForm S A s₁ s₂ t₁ t₂)
    (fun x _ => by
      dsimp [SoDAC0Instance.sinkNumForm, SoDAC0Instance.hasInNumForm, SigmaB0Form.maxVar, NumTerm.maxVar]
      omega)
    (v0Ext_proves_sod S)

/-- Every `SoDAC0Instance` is provably total in `V⁰ + LOCAL-SEARCH` (because `V⁰` already proves `SoD`). -/
def v0LocalSearch_proves_sod (S : SoDAC0Instance) :
    SOPlusSearchProof .localSearch [] [] [.bExStr 1 S.mTerm S.paddedVer] :=
  v0Calc_to_soPlusSearch .localSearch (v0Calc_proves_sod S)

/-- Exact proof translation `SOPlusSearchProof .sod ⊆ SOPlusSearchProof .localSearch`. -/
def soPlus_sod_to_localSearch :
    {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} →
    SOPlusSearchProof .sod L Γ Δ → SOPlusSearchProof .localSearch L Γ Δ
  | _, _, _, .ofV0 π₀ => .ofV0 π₀
  | _, _, _, .ofV0Ext π₀ => .ofV0Ext π₀
  | _, _, _, .lenAx X t hL => .lenAx X t hL
  | _, _, _, .weakLen p π => .weakLen p (soPlus_sod_to_localSearch π)
  | _, _, _, .weakL φ π => .weakL φ (soPlus_sod_to_localSearch π)
  | _, _, _, .weakR δ π => .weakR δ (soPlus_sod_to_localSearch π)
  | _, _, _, .contrL φ π => .contrL φ (soPlus_sod_to_localSearch π)
  | _, _, _, .contrR δ π => .contrR δ (soPlus_sod_to_localSearch π)
  | _, _, _, .exchL φ ψ π => .exchL φ ψ (soPlus_sod_to_localSearch π)
  | _, _, _, .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (soPlus_sod_to_localSearch π)
  | _, _, _, .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (soPlus_sod_to_localSearch π)
  | _, _, _, .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (soPlus_sod_to_localSearch π)
  | _, _, _, .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | _, _, _, .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (soPlus_sod_to_localSearch p1) (soPlus_sod_to_localSearch p2)
  | _, _, _, .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 p1 p2 =>
      .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 (soPlus_sod_to_localSearch p1) (soPlus_sod_to_localSearch p2)
  | _, _, _, .localSearchAx hP _ => nomatch hP
  | _, _, _, .sodAx _ S => soPlusLiftSingleton _ _ _ (v0LocalSearch_proves_sod S)
  | _, _, _, .eolAx hP _ => nomatch hP

/-! ## Section 2: `V¹ ⊢ LOCAL-SEARCH` & Exact `∀Σ^B_1(V¹)` Characterization -/

private theorem numTermRenameStr_eq_substStrLen (Y Z : Nat) :
    ∀ t : NumTerm, numTermRenameStr Y Z t = t.substStrLen Y (.len Z)
  | .var _ | .zero | .one => rfl
  | .len X => by
      dsimp only [numTermRenameStr, NumTerm.substStrLen]
      split_ifs <;> rfl
  | .add a b | .mul a b => by
      dsimp only [numTermRenameStr, NumTerm.substStrLen]
      rw [numTermRenameStr_eq_substStrLen Y Z a, numTermRenameStr_eq_substStrLen Y Z b]

private theorem sameArithShapeEnv_idStrDef_substNumRaw (Y Z x z : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n : Nat) (s₁ s₂ : Nat → NumTerm),
      x < n → z < n →
      (∀ v ≤ φ.maxVar, ren v < n ∧
        ∀ ρ L, (s₁ v).evalLen ρ L =
          (if ren v = x then (s₂ z).evalLen ρ L else (s₂ (ren v)).evalLen ρ L)) →
      SameArithShapeEnv [] s₁ s₂ (φ.substStrRaw Y (idStrDef Z))
        (((φ.freshen ren n).1.substNumRaw x (.var z)).substStrRaw Y (idStrDef Z)) := by
  intro φ
  induction φ with
  | eq a b | le a b | lt a b =>
      intro ren n s₁ s₂ _ _ hmap ρ L _
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw, idStrDef, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar b.maxVar →
          (u.substStrLen Y (.len Z)).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          (((u.mapVar ren).substNum x (.var z)).substStrLen Y (.len Z)).evalLen
            (fun v => (s₂ v).evalLen ρ L) L := by
        intro u hu
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren _ _ _ u (fun _ _ => rfl)]
        simp only [NumTerm.evalLen]
        refine evalLen_congr_upto _ _ _ u fun v hv => ?_
        rw [(hmap v (Nat.le_trans hv hu)).2 ρ L]
        by_cases hrx : ren v = x <;> simp [hrx]
      rw [hl a (Nat.le_max_left _ _), hl b (Nat.le_max_right _ _)]
  | mem u X =>
      intro ren n s₁ s₂ _ _ hmap
      have huEq : ∀ ρ L,
          (u.substStrLen Y (.len Z)).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          (((u.mapVar ren).substNum x (.var z)).substStrLen Y (.len Z)).evalLen
            (fun v => (s₂ v).evalLen ρ L) L := by
        intro ρ L
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren _ _ _ u (fun _ _ => rfl)]
        simp only [NumTerm.evalLen]
        refine evalLen_congr_upto _ _ _ u fun v hv => ?_
        rw [(hmap v hv).2 ρ L]
        by_cases hrx : ren v = x <;> simp [hrx]
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw]
      by_cases hXY : X = Y
      · subst hXY
        simp only [↓reduceIte, idStrDef, SigmaB0Form.substNum, SigmaB0Form.freshen,
          SigmaB0Form.substNumRaw, NumTerm.mapVar, NumTerm.substNum, SameArithShapeEnv]
        exact ⟨fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [huEq ρ L],
          ⟨trivial, fun ρ L _ => huEq ρ L⟩⟩
      · simp only [hXY, ↓reduceIte]
        exact ⟨rfl, fun ρ L _ => huEq ρ L⟩
  | const _ => intros; rfl
  | neg _ ih =>
      intro ren n s₁ s₂ hxn hzn hmap
      exact ih ren n s₁ s₂ hxn hzn hmap
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro ren n s₁ s₂ hxn hzn hmap
      refine ⟨ih1 ren n s₁ s₂ hxn hzn (fun v hv => hmap v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ih2 ren (φ₁.freshen ren n).2 s₁ s₂
          (Nat.lt_of_lt_of_le hxn (φ₁.freshen_le_snd ren n))
          (Nat.lt_of_lt_of_le hzn (φ₁.freshen_le_snd ren n)) fun v hv => ?_⟩
      have hm := hmap v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren n), hm.2⟩
  | bAll y b body ih | bEx y b body ih =>
      intro ren n s₁ s₂ hxn hzn hmap
      have hnx : n ≠ x := Nat.ne_of_gt hxn
      simp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw,
        hnx, ↓reduceIte, SameArithShapeEnv]
      refine ⟨fun ρ L _ => ?_, fun arg => ?_⟩
      · dsimp only [evalSub]
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren _ _ _ b (fun _ _ => rfl)]
        simp only [NumTerm.evalLen]
        refine evalLen_congr_upto _ _ _ b fun v hv => ?_
        rw [(hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2 ρ L]
        by_cases hrx : ren v = x <;> simp [hrx]
      · refine ih (updateEnv ren y n) (n + 1) (updateEnv s₁ y arg) (updateEnv s₂ n arg)
          (Nat.lt_succ_of_lt hxn) (Nat.lt_succ_of_lt hzn) fun v hv => ?_
        have hvφ : v ≤ max y (max b.maxVar body.maxVar) :=
          Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        by_cases hvy : v = y
        · subst hvy; simp only [updateEnv_same, hnx, ↓reduceIte]
          exact ⟨Nat.lt_succ_self n, fun _ _ => trivial⟩
        · have hm := hmap v hvφ
          have hrn : ren v ≠ n := Nat.ne_of_lt hm.1
          have hzn' : z ≠ n := Nat.ne_of_lt hzn
          simp only [updateEnv_ne _ _ hvy]
          refine ⟨Nat.lt_succ_of_lt hm.1, fun ρ L => ?_⟩
          rw [hm.2 ρ L]
          by_cases hrx : ren v = x
          · simp [hrx, updateEnv_ne _ _ hzn']
          · simp [hrx, updateEnv_ne _ _ hrn]

private def v0BExMono {Γ Δ : List SigmaB0Form} (x z : Nat) (b : NumTerm) (φ ψ : SigmaB0Form)
    (hfresh : x < z ∧ b.maxVar < z ∧ φ.maxVar < z ∧ ψ.maxVar < z ∧
      (∀ γ ∈ Γ, γ.maxVar < z) ∧ (∀ δ ∈ Δ, δ.maxVar < z))
    (hstep : V0ExtProof (.lt (.var z) b :: φ.substNum x (.var z) :: Γ)
      (ψ.substNum x (.var z) :: Δ)) :
    V0ExtProof (.bEx x b φ :: Γ) (.bEx x b ψ :: Δ) :=
  .bExL x z b φ
    ⟨hfresh.2.1, hfresh.2.2.1, hfresh.2.2.2.2.1, fun δ hδ => by
      rcases List.mem_cons.mp hδ with rfl | hr
      · dsimp only [SigmaB0Form.maxVar]
        exact Nat.max_lt.mpr ⟨hfresh.1, Nat.max_lt.mpr ⟨hfresh.2.1, hfresh.2.2.2.1⟩⟩
      · exact hfresh.2.2.2.2.2 δ hr⟩
    (v0w_ (.bExR x b (.var z) ψ hstep)
      (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hr
        · exact List.mem_cons_self
        · exact hr)
      (fun _ h => h))

private def v0Ext_substStrRaw_idStrDef_iffAux (Y Z : Nat) :
    ∀ n (ψ : SigmaB0Form), formSize ψ ≤ n →
      V0ExtProof [ψ.substStrRaw Y (idStrDef Z)] [sigmaB0RenameStr Y Z ψ] ×
        V0ExtProof [sigmaB0RenameStr Y Z ψ] [ψ.substStrRaw Y (idStrDef Z)]
  | _, .eq a b, _ => by
      dsimp only [SigmaB0Form.substStrRaw, idStrDef, sigmaB0RenameStr]
      rw [numTermRenameStr_eq_substStrLen Y Z a, numTermRenameStr_eq_substStrLen Y Z b]
      exact ⟨.ax _, .ax _⟩
  | _, .le a b, _ => by
      dsimp only [SigmaB0Form.substStrRaw, idStrDef, sigmaB0RenameStr]
      rw [numTermRenameStr_eq_substStrLen Y Z a, numTermRenameStr_eq_substStrLen Y Z b]
      exact ⟨.ax _, .ax _⟩
  | _, .lt a b, _ => by
      dsimp only [SigmaB0Form.substStrRaw, idStrDef, sigmaB0RenameStr]
      rw [numTermRenameStr_eq_substStrLen Y Z a, numTermRenameStr_eq_substStrLen Y Z b]
      exact ⟨.ax _, .ax _⟩
  | _, .mem t X, _ => by
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [numTermRenameStr_eq_substStrLen Y Z t]
      by_cases hXY : X = Y
      · subst hXY
        have hlen : (idStrDef Z).lenTerm = .len Z := rfl
        have hbv : (idStrDef Z).bitVar = 0 := rfl
        have hbit : (idStrDef Z).bitForm.substNum 0 (t.substStrLen X (.len Z)) =
            .mem (t.substStrLen X (.len Z)) Z := by
          simp [idStrDef, SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
            NumTerm.mapVar, NumTerm.substNum]
        simp only [↓reduceIte]
        rw [hlen, hbv, hbit]
        exact ⟨.andL₂ _ _ (.ax _), .andR _ _ (.basicMemLtLen _ _) (.ax _)⟩
      · simp only [hXY, ↓reduceIte]
        exact ⟨.ax _, .ax _⟩
  | _, .const _, _ => ⟨.ax _, .ax _⟩
  | n, .neg φ, h => by
      have ih := v0Ext_substStrRaw_idStrDef_iffAux Y Z n φ (Nat.le_trans (Nat.le_succ _) h)
      exact ⟨.negR _ (v0SwapL _ _ (.negL _ (v0w_ ih.2))),
        .negR _ (v0SwapL _ _ (.negL _ (v0w_ ih.1)))⟩
  | n, .and φ₁ φ₂, h => by
      have ih1 := v0Ext_substStrRaw_idStrDef_iffAux Y Z n φ₁ (by dsimp [formSize] at h; omega)
      have ih2 := v0Ext_substStrRaw_idStrDef_iffAux Y Z n φ₂ (by dsimp [formSize] at h; omega)
      let p1 := φ₁.substStrRaw Y (idStrDef Z)
      let p2 := φ₂.substStrRaw Y (idStrDef Z)
      let q1 := sigmaB0RenameStr Y Z φ₁
      let q2 := sigmaB0RenameStr Y Z φ₂
      exact ⟨.andR q1 q2 (.andL₁ p1 p2 ih1.1) (.andL₂ p1 p2 ih2.1),
        .andR p1 p2 (.andL₁ q1 q2 ih1.2) (.andL₂ q1 q2 ih2.2)⟩
  | n, .or φ₁ φ₂, h => by
      have ih1 := v0Ext_substStrRaw_idStrDef_iffAux Y Z n φ₁ (by dsimp [formSize] at h; omega)
      have ih2 := v0Ext_substStrRaw_idStrDef_iffAux Y Z n φ₂ (by dsimp [formSize] at h; omega)
      let p1 := φ₁.substStrRaw Y (idStrDef Z)
      let p2 := φ₂.substStrRaw Y (idStrDef Z)
      let q1 := sigmaB0RenameStr Y Z φ₁
      let q2 := sigmaB0RenameStr Y Z φ₂
      exact ⟨.orL p1 p2 (.orR₁ q1 q2 ih1.1) (.orR₂ q1 q2 ih2.1),
        .orL q1 q2 (.orR₁ p1 p2 ih1.2) (.orR₂ p1 p2 ih2.2)⟩
  | 0, .bAll _ _ _, h => by dsimp [formSize] at h; omega
  | 0, .bEx _ _ _, h => by dsimp [formSize] at h; omega
  | n + 1, .bAll x b body, h => by
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [show (idStrDef Z).lenTerm = .len Z from rfl, ← numTermRenameStr_eq_substStrLen Y Z b]
      let b' := numTermRenameStr Y Z b
      let bodyL := body.substStrRaw Y (idStrDef Z)
      let bodyR := sigmaB0RenameStr Y Z body
      let z := max x (max b'.maxVar (max bodyL.maxVar bodyR.maxVar)) + 1
      have hxz : x < z := by dsimp only [z]; omega
      have hBridge : V0ExtProof [bodyL.substNum x (.var z)]
            [(body.substNum x (.var z)).substStrRaw Y (idStrDef Z)] ×
          V0ExtProof [(body.substNum x (.var z)).substStrRaw Y (idStrDef Z)]
            [bodyL.substNum x (.var z)] :=
        v0SubstShape x (.var z) bodyL ((body.substNum x (.var z)).substStrRaw Y (idStrDef Z))
          (sameArithShapeEnv_idStrDef_substNumRaw Y Z x z body id (max body.maxVar z + 1)
            (updateEnv NumTerm.var x (.var z)) NumTerm.var (by dsimp only [z]; omega) (by omega)
            (fun v _ => ⟨by dsimp [id]; omega, fun ρ L => by
              dsimp [id]; by_cases hvx : v = x <;> simp [hvx, updateEnv]⟩))
      have ih := v0Ext_substStrRaw_idStrDef_iffAux Y Z n (body.substNum x (.var z))
        (by dsimp [formSize] at h; rw [formSize_substNum]; omega)
      have hr : sigmaB0RenameStr Y Z (body.substNum x (.var z)) = bodyR.substNum x (.var z) := by
        rw [sigmaB0RenameStr_substNum Y Z x (.var z) body]; rfl
      rw [hr] at ih
      have hFwd := v0BAllMono (Γ := []) (Δ := []) x z b' bodyL bodyR
        ⟨hxz, by dsimp [z, b']; omega, by dsimp [z, bodyL]; omega, by dsimp [z, bodyR]; omega,
          (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
        (v0Cut1 ((body.substNum x (.var z)).substStrRaw Y (idStrDef Z))
          (v0wL_ hBridge.1) (v0wL_ ih.1))
      have hBwd := v0BAllMono (Γ := []) (Δ := []) x z b' bodyR bodyL
        ⟨hxz, by dsimp [z, b']; omega, by dsimp [z, bodyR]; omega, by dsimp [z, bodyL]; omega,
          (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
        (v0Cut1 ((body.substNum x (.var z)).substStrRaw Y (idStrDef Z))
          (v0wL_ ih.2) (v0wL_ hBridge.2))
      exact ⟨hFwd, hBwd⟩
  | n + 1, .bEx x b body, h => by
      dsimp only [SigmaB0Form.substStrRaw, sigmaB0RenameStr]
      rw [show (idStrDef Z).lenTerm = .len Z from rfl, ← numTermRenameStr_eq_substStrLen Y Z b]
      let b' := numTermRenameStr Y Z b
      let bodyL := body.substStrRaw Y (idStrDef Z)
      let bodyR := sigmaB0RenameStr Y Z body
      let z := max x (max b'.maxVar (max bodyL.maxVar bodyR.maxVar)) + 1
      have hxz : x < z := by dsimp only [z]; omega
      have hBridge : V0ExtProof [bodyL.substNum x (.var z)]
            [(body.substNum x (.var z)).substStrRaw Y (idStrDef Z)] ×
          V0ExtProof [(body.substNum x (.var z)).substStrRaw Y (idStrDef Z)]
            [bodyL.substNum x (.var z)] :=
        v0SubstShape x (.var z) bodyL ((body.substNum x (.var z)).substStrRaw Y (idStrDef Z))
          (sameArithShapeEnv_idStrDef_substNumRaw Y Z x z body id (max body.maxVar z + 1)
            (updateEnv NumTerm.var x (.var z)) NumTerm.var (by dsimp only [z]; omega) (by omega)
            (fun v _ => ⟨by dsimp [id]; omega, fun ρ L => by
              dsimp [id]; by_cases hvx : v = x <;> simp [hvx, updateEnv]⟩))
      have ih := v0Ext_substStrRaw_idStrDef_iffAux Y Z n (body.substNum x (.var z))
        (by dsimp [formSize] at h; rw [formSize_substNum]; omega)
      have hr : sigmaB0RenameStr Y Z (body.substNum x (.var z)) = bodyR.substNum x (.var z) := by
        rw [sigmaB0RenameStr_substNum Y Z x (.var z) body]; rfl
      rw [hr] at ih
      have hFwd := v0BExMono (Γ := []) (Δ := []) x z b' bodyL bodyR
        ⟨hxz, by dsimp [z, b']; omega, by dsimp [z, bodyL]; omega, by dsimp [z, bodyR]; omega,
          (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
        (v0Cut1 ((body.substNum x (.var z)).substStrRaw Y (idStrDef Z))
          (v0wL_ hBridge.1) (v0wL_ ih.1))
      have hBwd := v0BExMono (Γ := []) (Δ := []) x z b' bodyR bodyL
        ⟨hxz, by dsimp [z, b']; omega, by dsimp [z, bodyR]; omega, by dsimp [z, bodyL]; omega,
          (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
        (v0Cut1 ((body.substNum x (.var z)).substStrRaw Y (idStrDef Z))
          (v0wL_ ih.2) (v0wL_ hBridge.2))
      exact ⟨hFwd, hBwd⟩

private theorem numTermRenameStr_maxVar (Y Z : Nat) :
    ∀ t : NumTerm, (numTermRenameStr Y Z t).maxVar = t.maxVar
  | .var _ | .zero | .one => rfl
  | .len X => by dsimp only [numTermRenameStr]; split_ifs <;> rfl
  | .add a b | .mul a b => by
      dsimp only [numTermRenameStr, NumTerm.maxVar]
      rw [numTermRenameStr_maxVar Y Z a, numTermRenameStr_maxVar Y Z b]

private theorem sigmaB0RenameStr_maxVar (Y Z : Nat) :
    ∀ φ : SigmaB0Form, (sigmaB0RenameStr Y Z φ).maxVar = φ.maxVar
  | .eq a b | .le a b | .lt a b => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [numTermRenameStr_maxVar Y Z a, numTermRenameStr_maxVar Y Z b]
  | .mem t _ => by dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]; exact numTermRenameStr_maxVar Y Z t
  | .const _ => rfl
  | .neg φ => sigmaB0RenameStr_maxVar Y Z φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [sigmaB0RenameStr_maxVar Y Z φ, sigmaB0RenameStr_maxVar Y Z ψ]
  | .bAll _ b φ | .bEx _ b φ => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.maxVar]
      rw [numTermRenameStr_maxVar Y Z b, sigmaB0RenameStr_maxVar Y Z φ]

private theorem numTermRenameStr_mapVar (Y Z : Nat) (ren : Nat → Nat) :
    ∀ t : NumTerm, numTermRenameStr Y Z (t.mapVar ren) = (numTermRenameStr Y Z t).mapVar ren
  | .var _ | .zero | .one => rfl
  | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [numTermRenameStr, NumTerm.mapVar]
      rw [numTermRenameStr_mapVar Y Z ren a, numTermRenameStr_mapVar Y Z ren b]

private theorem sigmaB0RenameStr_freshen (Y Z : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      (sigmaB0RenameStr Y Z φ).freshen ren next =
        (sigmaB0RenameStr Y Z (φ.freshen ren next).1, (φ.freshen ren next).2)
  | .eq a b, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [numTermRenameStr_mapVar Y Z ren a, numTermRenameStr_mapVar Y Z ren b]
  | .le a b, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [numTermRenameStr_mapVar Y Z ren a, numTermRenameStr_mapVar Y Z ren b]
  | .lt a b, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [numTermRenameStr_mapVar Y Z ren a, numTermRenameStr_mapVar Y Z ren b]
  | .mem t _, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [numTermRenameStr_mapVar Y Z ren t]
  | .const _, _, _ => rfl
  | .neg φ, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [sigmaB0RenameStr_freshen Y Z φ ren next]
  | .and φ ψ, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [sigmaB0RenameStr_freshen Y Z φ ren next,
        sigmaB0RenameStr_freshen Y Z ψ ren (φ.freshen ren next).2]
  | .or φ ψ, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [sigmaB0RenameStr_freshen Y Z φ ren next,
        sigmaB0RenameStr_freshen Y Z ψ ren (φ.freshen ren next).2]
  | .bAll x b φ, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [numTermRenameStr_mapVar Y Z ren b,
        sigmaB0RenameStr_freshen Y Z φ (updateEnv ren x next) (next + 1)]
  | .bEx x b φ, ren, next => by
      dsimp only [sigmaB0RenameStr, SigmaB0Form.freshen]
      rw [numTermRenameStr_mapVar Y Z ren b,
        sigmaB0RenameStr_freshen Y Z φ (updateEnv ren x next) (next + 1)]

/-- Syntactic `V0ExtProof` equivalence between `φ.substStr Y (idStrDef Z)` and
`sigmaB0RenameStr Y Z φ`. -/
def v0Ext_substStr_idStrDef_iff (Y Z : Nat) (φ : SigmaB0Form) :
    V0ExtProof [φ.substStr Y (idStrDef Z)] [sigmaB0RenameStr Y Z φ] ×
      V0ExtProof [sigmaB0RenameStr Y Z φ] [φ.substStr Y (idStrDef Z)] := by
  dsimp only [SigmaB0Form.substStr]
  let next := max φ.maxVar (idStrDef Z).maxVar + 1
  let ψ := (φ.freshen id next).1
  have hraw := v0Ext_substStrRaw_idStrDef_iffAux Y Z (formSize ψ) ψ (Nat.le_refl _)
  have h1 : sigmaB0RenameStr Y Z ψ = ((sigmaB0RenameStr Y Z φ).freshen id next).1 := by
    dsimp only [ψ]; rw [sigmaB0RenameStr_freshen Y Z φ id next]
  rw [h1] at hraw
  have hf := v0Ext_freshen_iff (sigmaB0RenameStr Y Z φ) next
    (by rw [sigmaB0RenameStr_maxVar]; exact Nat.lt_succ_of_le (Nat.le_max_left _ _))
  exact ⟨v0Cut1 ((sigmaB0RenameStr Y Z φ).freshen id next).1 hraw.1
      (v0wL_ hf.1 (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self)),
    v0Cut1 ((sigmaB0RenameStr Y Z φ).freshen id next).1 hf.2
      (v0wL_ hraw.2 (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_self))⟩

private theorem numTermFreeVarsIn_mono {a₁ a₂ : List Nat} (hsub : ∀ x ∈ a₁, x ∈ a₂) :
    ∀ t : NumTerm, numTermFreeVarsIn a₁ t = true → numTermFreeVarsIn a₂ t = true
  | .var x, h => by
      simp only [numTermFreeVarsIn, decide_eq_true_eq] at h ⊢; exact hsub x h
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h | .mul a b, h => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h ⊢
      exact ⟨numTermFreeVarsIn_mono hsub a h.1, numTermFreeVarsIn_mono hsub b h.2⟩

private theorem sigmaB0FreeVarsIn_mono {a₁ a₂ : List Nat} (hsub : ∀ x ∈ a₁, x ∈ a₂) :
    ∀ φ : SigmaB0Form, sigmaB0FreeVarsIn a₁ φ = true → sigmaB0FreeVarsIn a₂ φ = true
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      exact ⟨numTermFreeVarsIn_mono hsub a h.1, numTermFreeVarsIn_mono hsub b h.2⟩
  | .mem t _, h => by
      simp only [sigmaB0FreeVarsIn] at h ⊢; exact numTermFreeVarsIn_mono hsub t h
  | .const _, h => h
  | .neg φ, h => sigmaB0FreeVarsIn_mono hsub φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      exact ⟨sigmaB0FreeVarsIn_mono hsub φ h.1, sigmaB0FreeVarsIn_mono hsub ψ h.2⟩
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      exact ⟨numTermFreeVarsIn_mono hsub b h.1,
        sigmaB0FreeVarsIn_mono (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub y hr)) φ h.2⟩

private theorem numTermFreeVarsIn_mapVar {t : NumTerm} {ren : Nat → Nat} {a₁ a₂ : List Nat}
    (ht : numTermFreeVarsIn a₁ t = true) (h : ∀ x ∈ a₁, ren x ∈ a₂) :
    numTermFreeVarsIn a₂ (t.mapVar ren) = true := by
  induction t with
  | var x =>
      simp only [NumTerm.mapVar, numTermFreeVarsIn, decide_eq_true_eq] at ht ⊢; exact h x ht
  | zero | one | len _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
      simp only [NumTerm.mapVar, numTermFreeVarsIn, Bool.and_eq_true] at ht ⊢
      exact ⟨iha ht.1, ihb ht.2⟩

private theorem sigmaB0FreeVarsIn_freshen :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (a₁ a₂ : List Nat),
      sigmaB0FreeVarsIn a₁ φ = true → (∀ x ∈ a₁, ren x ∈ a₂) →
      sigmaB0FreeVarsIn a₂ (φ.freshen ren next).1 = true
  | .eq a b, ren, _, a₁, a₂, h, hr | .le a b, ren, _, a₁, a₂, h, hr
  | .lt a b, ren, _, a₁, a₂, h, hr => by
      simp only [SigmaB0Form.freshen, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      exact ⟨numTermFreeVarsIn_mapVar h.1 hr, numTermFreeVarsIn_mapVar h.2 hr⟩
  | .mem t _, ren, _, a₁, a₂, h, hr => by
      simp only [SigmaB0Form.freshen, sigmaB0FreeVarsIn] at h ⊢
      exact numTermFreeVarsIn_mapVar h hr
  | .const _, _, _, _, _, h, _ => h
  | .neg φ, ren, next, a₁, a₂, h, hr =>
      sigmaB0FreeVarsIn_freshen φ ren next a₁ a₂ h hr
  | .and φ ψ, ren, next, a₁, a₂, h, hr | .or φ ψ, ren, next, a₁, a₂, h, hr => by
      simp only [SigmaB0Form.freshen, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      exact ⟨sigmaB0FreeVarsIn_freshen φ ren next a₁ a₂ h.1 hr,
        sigmaB0FreeVarsIn_freshen ψ ren (φ.freshen ren next).2 a₁ a₂ h.2 hr⟩
  | .bAll x b φ, ren, next, a₁, a₂, h, hr | .bEx x b φ, ren, next, a₁, a₂, h, hr => by
      simp only [SigmaB0Form.freshen, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      refine ⟨numTermFreeVarsIn_mapVar h.1 hr,
        sigmaB0FreeVarsIn_freshen φ (updateEnv ren x next) (next + 1) (x :: a₁) (next :: a₂) h.2 ?_⟩
      intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
      · simp [updateEnv]
      · by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · simp [updateEnv, hyx]; exact Or.inr (hr y hy')

private theorem numTermFreeVarsIn_substNum (x : Nat) (s : NumTerm) {t : NumTerm} {a₁ a₂ : List Nat}
    (ht : numTermFreeVarsIn (x :: a₁) t = true) (hs : numTermFreeVarsIn a₂ s = true)
    (hsub : ∀ y ∈ a₁, y ∈ a₂) : numTermFreeVarsIn a₂ (t.substNum x s) = true := by
  induction t with
  | var y =>
      simp only [numTermFreeVarsIn, List.mem_cons, decide_eq_true_eq] at ht
      dsimp only [NumTerm.substNum]; split_ifs with hy
      · exact hs
      · simp only [numTermFreeVarsIn, decide_eq_true_eq]
        exact hsub y (ht.resolve_left hy)
  | zero | one | len _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at ht
      simp only [NumTerm.substNum, numTermFreeVarsIn, Bool.and_eq_true]
      exact ⟨iha ht.1, ihb ht.2⟩

private theorem sigmaB0FreeVarsIn_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0Form) (allowed : List Nat),
      sigmaB0FreeVarsIn (x :: allowed) φ = true → numTermFreeVarsIn allowed s = true →
      φ.boundVarsGe (s.maxVar + 1) →
      sigmaB0FreeVarsIn allowed (φ.substNumRaw x s) = true
  | .eq a b, allowed, hφ, hs, _ | .le a b, allowed, hφ, hs, _
  | .lt a b, allowed, hφ, hs, _ => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hφ
      simp only [SigmaB0Form.substNumRaw, sigmaB0FreeVarsIn, Bool.and_eq_true]
      exact ⟨numTermFreeVarsIn_substNum x s hφ.1 hs (fun _ h => h),
        numTermFreeVarsIn_substNum x s hφ.2 hs (fun _ h => h)⟩
  | .mem t _, allowed, hφ, hs, _ => by
      simp only [sigmaB0FreeVarsIn] at hφ ⊢
      exact numTermFreeVarsIn_substNum x s hφ hs (fun _ h => h)
  | .const b, _, _, _, _ => rfl
  | .neg φ, allowed, hφ, hs, hbv => sigmaB0FreeVarsIn_substNumRaw x s φ allowed hφ hs hbv
  | .and φ ψ, allowed, hφ, hs, hbv | .or φ ψ, allowed, hφ, hs, hbv => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hφ
      simp only [SigmaB0Form.substNumRaw, sigmaB0FreeVarsIn, Bool.and_eq_true]
      exact ⟨sigmaB0FreeVarsIn_substNumRaw x s φ allowed hφ.1 hs hbv.1,
        sigmaB0FreeVarsIn_substNumRaw x s ψ allowed hφ.2 hs hbv.2⟩
  | .bAll y b φ, allowed, hφ, hs, hbv | .bEx y b φ, allowed, hφ, hs, hbv => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hφ
      simp only [SigmaB0Form.substNumRaw, sigmaB0FreeVarsIn, Bool.and_eq_true]
      refine ⟨numTermFreeVarsIn_substNum x s hφ.1 hs (fun _ h => h), ?_⟩
      split_ifs with hyx
      · subst hyx
        exact sigmaB0FreeVarsIn_mono (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | h'
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ h'') φ hφ.2
      · refine sigmaB0FreeVarsIn_substNumRaw x s φ (y :: allowed) ?_
          (numTermFreeVarsIn_mono (fun _ => List.mem_cons_of_mem _) s hs) hbv.2
        exact sigmaB0FreeVarsIn_mono (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | h'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'')) φ hφ.2

private theorem sigmaB0FreeVarsIn_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) (allowed : List Nat)
    (hφ : sigmaB0FreeVarsIn (x :: allowed) φ = true) (hs : numTermFreeVarsIn allowed s = true) :
    sigmaB0FreeVarsIn allowed (φ.substNum x s) = true := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  exact sigmaB0FreeVarsIn_substNumRaw x s _ allowed
    (sigmaB0FreeVarsIn_freshen φ id next (x :: allowed) (x :: allowed) hφ (fun _ h => h)) hs hbv

private theorem numTermFreeVarsIn_substStrLen (Y : Nat) (lenT : NumTerm)
    (hlen : numTermFreeVarsIn [] lenT = true) :
    ∀ (t : NumTerm) (allowed : List Nat),
      numTermFreeVarsIn allowed t = true → numTermFreeVarsIn allowed (t.substStrLen Y lenT) = true
  | .var _, _, h => h
  | .zero, _, h | .one, _, h => h
  | .len X, allowed, _ => by
      dsimp only [NumTerm.substStrLen]; split_ifs
      · exact numTermFreeVarsIn_mono (fun _ h => by cases h) lenT hlen
      · rfl
  | .add a b, allowed, h | .mul a b, allowed, h => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      simp only [NumTerm.substStrLen, numTermFreeVarsIn, Bool.and_eq_true]
      exact ⟨numTermFreeVarsIn_substStrLen Y lenT hlen a allowed h.1,
        numTermFreeVarsIn_substStrLen Y lenT hlen b allowed h.2⟩

private theorem sigmaB0FreeVarsIn_substStrRaw (Y : Nat) (F : SigmaB0StrDef)
    (hlen : numTermFreeVarsIn [] F.lenTerm = true)
    (hbit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true) :
    ∀ (φ : SigmaB0Form) (allowed : List Nat),
      sigmaB0FreeVarsIn allowed φ = true →
      sigmaB0FreeVarsIn allowed (φ.substStrRaw Y F) = true
  | .eq a b, allowed, h | .le a b, allowed, h | .lt a b, allowed, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      simp only [SigmaB0Form.substStrRaw, sigmaB0FreeVarsIn, Bool.and_eq_true]
      exact ⟨numTermFreeVarsIn_substStrLen Y F.lenTerm hlen a allowed h.1,
        numTermFreeVarsIn_substStrLen Y F.lenTerm hlen b allowed h.2⟩
  | .mem t X, allowed, h => by
      simp only [sigmaB0FreeVarsIn] at h
      dsimp only [SigmaB0Form.substStrRaw]; split_ifs
      · simp only [sigmaB0FreeVarsIn, Bool.and_eq_true]
        exact ⟨⟨numTermFreeVarsIn_substStrLen Y F.lenTerm hlen t allowed h,
            numTermFreeVarsIn_mono (fun _ hc => by cases hc) F.lenTerm hlen⟩,
          sigmaB0FreeVarsIn_substNum F.bitVar (t.substStrLen Y F.lenTerm) F.bitForm allowed
            (sigmaB0FreeVarsIn_mono (fun y hy => by
              rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) F.bitForm hbit)
            (numTermFreeVarsIn_substStrLen Y F.lenTerm hlen t allowed h)⟩
      · exact numTermFreeVarsIn_substStrLen Y F.lenTerm hlen t allowed h
  | .const _, _, h => h
  | .neg φ, allowed, h => sigmaB0FreeVarsIn_substStrRaw Y F hlen hbit φ allowed h
  | .and φ ψ, allowed, h | .or φ ψ, allowed, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      simp only [SigmaB0Form.substStrRaw, sigmaB0FreeVarsIn, Bool.and_eq_true]
      exact ⟨sigmaB0FreeVarsIn_substStrRaw Y F hlen hbit φ allowed h.1,
        sigmaB0FreeVarsIn_substStrRaw Y F hlen hbit ψ allowed h.2⟩
  | .bAll x b φ, allowed, h | .bEx x b φ, allowed, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h
      simp only [SigmaB0Form.substStrRaw, sigmaB0FreeVarsIn, Bool.and_eq_true]
      exact ⟨numTermFreeVarsIn_substStrLen Y F.lenTerm hlen b allowed h.1,
        sigmaB0FreeVarsIn_substStrRaw Y F hlen hbit φ (x :: allowed) h.2⟩

private theorem sigmaB0FreeVarsIn_substStr (Y : Nat) (F : SigmaB0StrDef)
    (hlen : numTermFreeVarsIn [] F.lenTerm = true)
    (hbit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true)
    (φ : SigmaB0Form) (allowed : List Nat) (hφ : sigmaB0FreeVarsIn allowed φ = true) :
    sigmaB0FreeVarsIn allowed (φ.substStr Y F) = true :=
  sigmaB0FreeVarsIn_substStrRaw Y F hlen hbit _ allowed
    (sigmaB0FreeVarsIn_freshen φ id (max φ.maxVar F.maxVar + 1) allowed allowed hφ (fun _ h => h))

private theorem evalSub_freeVarsIn_congr {A : List SigmaB0Form} (s₁ s₂ : Nat → NumTerm) :
    ∀ (t : NumTerm) (allowed : List Nat),
      numTermFreeVarsIn allowed t = true →
      (∀ v ∈ allowed, ∀ ρ L, satArithList A ρ L → (s₁ v).evalLen ρ L = (s₂ v).evalLen ρ L) →
      ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L t = evalSub s₂ ρ L t
  | .var v, allowed, hv, h, ρ, L, hA => by
      simp only [numTermFreeVarsIn, decide_eq_true_eq] at hv; exact h v hv ρ L hA
  | .zero, _, _, _, _, _, _ | .one, _, _, _, _, _, _ | .len _, _, _, _, _, _, _ => rfl
  | .add a b, allowed, hab, h, ρ, L, hA => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at hab
      dsimp only [evalSub]; simp only [NumTerm.evalLen]
      rw [show a.evalLen (fun v => (s₁ v).evalLen ρ L) L = evalSub s₁ ρ L a from rfl,
        show a.evalLen (fun v => (s₂ v).evalLen ρ L) L = evalSub s₂ ρ L a from rfl,
        show b.evalLen (fun v => (s₁ v).evalLen ρ L) L = evalSub s₁ ρ L b from rfl,
        show b.evalLen (fun v => (s₂ v).evalLen ρ L) L = evalSub s₂ ρ L b from rfl,
        evalSub_freeVarsIn_congr s₁ s₂ a allowed hab.1 h ρ L hA,
        evalSub_freeVarsIn_congr s₁ s₂ b allowed hab.2 h ρ L hA]
  | .mul a b, allowed, hab, h, ρ, L, hA => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at hab
      dsimp only [evalSub]; simp only [NumTerm.evalLen]
      rw [show a.evalLen (fun v => (s₁ v).evalLen ρ L) L = evalSub s₁ ρ L a from rfl,
        show a.evalLen (fun v => (s₂ v).evalLen ρ L) L = evalSub s₂ ρ L a from rfl,
        show b.evalLen (fun v => (s₁ v).evalLen ρ L) L = evalSub s₁ ρ L b from rfl,
        show b.evalLen (fun v => (s₂ v).evalLen ρ L) L = evalSub s₂ ρ L b from rfl,
        evalSub_freeVarsIn_congr s₁ s₂ a allowed hab.1 h ρ L hA,
        evalSub_freeVarsIn_congr s₁ s₂ b allowed hab.2 h ρ L hA]

private theorem sameArithShapeEnv_freeVarsIn (A : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) :
    ∀ (φ : SigmaB0Form) (allowed : List Nat),
      sigmaB0FreeVarsIn allowed φ = true →
      (∀ v ∈ allowed, ∀ ρ L, satArithList A ρ L → (s₁ v).evalLen ρ L = (s₂ v).evalLen ρ L) →
      SameArithShapeEnv A s₁ s₂ φ φ
  | .eq a b, allowed, hφ, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hφ
      exact evalSub_eq_iff a a b b s₁ s₂
        (evalSub_freeVarsIn_congr s₁ s₂ a allowed hφ.1 h)
        (evalSub_freeVarsIn_congr s₁ s₂ b allowed hφ.2 h)
  | .le a b, allowed, hφ, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hφ
      exact evalSub_le_iff a a b b s₁ s₂
        (evalSub_freeVarsIn_congr s₁ s₂ a allowed hφ.1 h)
        (evalSub_freeVarsIn_congr s₁ s₂ b allowed hφ.2 h)
  | .lt a b, allowed, hφ, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hφ
      exact evalSub_lt_iff a a b b s₁ s₂
        (evalSub_freeVarsIn_congr s₁ s₂ a allowed hφ.1 h)
        (evalSub_freeVarsIn_congr s₁ s₂ b allowed hφ.2 h)
  | .mem t _, allowed, hφ, h => by
      simp only [sigmaB0FreeVarsIn] at hφ
      exact ⟨rfl, evalSub_freeVarsIn_congr s₁ s₂ t allowed hφ h⟩
  | .const _, _, _, _ => rfl
  | .neg φ, allowed, hφ, h => sameArithShapeEnv_freeVarsIn A s₁ s₂ φ allowed hφ h
  | .and φ ψ, allowed, hφ, h | .or φ ψ, allowed, hφ, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hφ
      exact ⟨sameArithShapeEnv_freeVarsIn A s₁ s₂ φ allowed hφ.1 h,
        sameArithShapeEnv_freeVarsIn A s₁ s₂ ψ allowed hφ.2 h⟩
  | .bAll x b φ, allowed, hφ, h | .bEx x b φ, allowed, hφ, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hφ
      refine ⟨evalSub_freeVarsIn_congr s₁ s₂ b allowed hφ.1 h, fun t =>
        sameArithShapeEnv_freeVarsIn A (updateEnv s₁ x t) (updateEnv s₂ x t) φ (x :: allowed) hφ.2 ?_⟩
      intro v hv ρ L hA
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp [updateEnv]
      · by_cases hvx : v = x
        · subst hvx; simp [updateEnv]
        · rw [updateEnv_ne _ _ hvx, updateEnv_ne _ _ hvx]; exact h v hv' ρ L hA

private theorem evalLen_closed_env_irrel :
    ∀ t : NumTerm, numTermFreeVarsIn [] t = true → ∀ ρ₁ ρ₂ L : Nat → Nat, t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var _, h, _, _, _ => by simp [numTermFreeVarsIn] at h
  | .zero, _, _, _, _ | .one, _, _, _, _ | .len _, _, _, _, _ => rfl
  | .add a b, h, ρ₁, ρ₂, L => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      dsimp only [NumTerm.evalLen]
      rw [evalLen_closed_env_irrel a h.1 ρ₁ ρ₂ L, evalLen_closed_env_irrel b h.2 ρ₁ ρ₂ L]
  | .mul a b, h, ρ₁, ρ₂, L => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at h
      dsimp only [NumTerm.evalLen]
      rw [evalLen_closed_env_irrel a h.1 ρ₁ ρ₂ L, evalLen_closed_env_irrel b h.2 ρ₁ ρ₂ L]

private theorem sameArithShapeEnv_freshen_closed :
    ∀ (χ : SigmaB0Form) (allowed : List Nat) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat)
      (s₁ s₂ : Nat → NumTerm),
      sigmaB0FreeVarsIn allowed χ = true →
      (∀ v ∈ allowed, ren₁ v < n₁ ∧ ren₂ v < n₂ ∧
        ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ (χ.freshen ren₁ n₁).1 (χ.freshen ren₂ n₂).1 := by
  have evalU : ∀ (allowed : List Nat) (ren₁ ren₂ : Nat → Nat) (s₁ s₂ : Nat → NumTerm)
      (u : NumTerm), numTermFreeVarsIn allowed u = true →
      (∀ v ∈ allowed, ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L) →
      ∀ ρ L,
        (u.mapVar ren₁).evalLen (fun v => (s₁ v).evalLen ρ L) L =
        (u.mapVar ren₂).evalLen (fun v => (s₂ v).evalLen ρ L) L := by
    intro allowed ren₁ ren₂ s₁ s₂ u
    induction u with
    | var v =>
        intro hu hv ρ L
        simp only [numTermFreeVarsIn, decide_eq_true_eq] at hu
        exact hv v hu ρ L
    | zero | one | len _ => intro _ _ _ _; rfl
    | add a b iha ihb =>
        intro hu hv ρ L
        simp only [numTermFreeVarsIn, Bool.and_eq_true] at hu
        simp only [NumTerm.mapVar, NumTerm.evalLen]
        rw [iha hu.1 hv ρ L, ihb hu.2 hv ρ L]
    | mul a b iha ihb =>
        intro hu hv ρ L
        simp only [numTermFreeVarsIn, Bool.and_eq_true] at hu
        simp only [NumTerm.mapVar, NumTerm.evalLen]
        rw [iha hu.1 hv ρ L, ihb hu.2 hv ρ L]
  intro χ
  induction χ with
  | eq a b | le a b | lt a b =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hvar ρ L _
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hχ
      dsimp only [SigmaB0Form.freshen, evalSub]
      rw [evalU allowed ren₁ ren₂ s₁ s₂ a hχ.1 (fun v hv => (hvar v hv).2.2) ρ L,
        evalU allowed ren₁ ren₂ s₁ s₂ b hχ.2 (fun v hv => (hvar v hv).2.2) ρ L]
  | mem u X =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hvar
      dsimp only [sigmaB0FreeVarsIn] at hχ
      dsimp only [SigmaB0Form.freshen]
      exact ⟨rfl, fun ρ L _ => evalU allowed ren₁ ren₂ s₁ s₂ u hχ (fun v hv => (hvar v hv).2.2) ρ L⟩
  | const _ => intros; rfl
  | neg _ ih =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hvar
      exact ih allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hvar
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hvar
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hχ
      refine ⟨ih1 allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ.1 hvar,
        ih2 allowed ren₁ ren₂ (φ₁.freshen ren₁ n₁).2 (φ₁.freshen ren₂ n₂).2 s₁ s₂ hχ.2
          fun v hv => ?_⟩
      have hm := hvar v hv
      exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren₁ n₁),
        Nat.lt_of_lt_of_le hm.2.1 (φ₁.freshen_le_snd ren₂ n₂), hm.2.2⟩
  | bAll y b body ih | bEx y b body ih =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hvar
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hχ
      simp only [SigmaB0Form.freshen, SameArithShapeEnv]
      refine ⟨fun ρ L _ =>
          evalU allowed ren₁ ren₂ s₁ s₂ b hχ.1 (fun v hv => (hvar v hv).2.2) ρ L,
        fun arg => ?_⟩
      refine ih (y :: allowed) (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂)
        (n₁ + 1) (n₂ + 1) (updateEnv s₁ n₁ arg) (updateEnv s₂ n₂ arg) hχ.2 fun v hv => ?_
      by_cases hvy : v = y
      · subst hvy; simp only [updateEnv_same]
        exact ⟨Nat.lt_succ_self n₁, Nat.lt_succ_self n₂, fun _ _ => trivial⟩
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact False.elim (hvy rfl)
        · have hm := hvar v hv'
          simp only [updateEnv_ne _ _ hvy]
          refine ⟨Nat.lt_succ_of_lt hm.1, Nat.lt_succ_of_lt hm.2.1, fun ρ L => ?_⟩
          rw [updateEnv_ne _ _ (Nat.ne_of_lt hm.1), updateEnv_ne _ _ (Nat.ne_of_lt hm.2.1)]
          exact hm.2.2 ρ L

private theorem substNumRaw_unused_id (x : Nat) (t : NumTerm) :
    ∀ (χ : SigmaB0Form) (ren : Nat → Nat) (n : Nat),
      (∀ v ≤ χ.maxVar, ren v ≠ x) →
      (χ.freshen ren n).1.substNumRaw x t = (χ.freshen ren n).1 := by
  have subU : ∀ (ren : Nat → Nat) (u : NumTerm),
      (∀ v ≤ u.maxVar, ren v ≠ x) → (u.mapVar ren).substNum x t = u.mapVar ren := by
    intro ren u
    induction u with
    | var v =>
        intro hv
        have hne := hv v (Nat.le_refl _)
        dsimp only [NumTerm.mapVar, NumTerm.substNum]
        simp [hne]
    | zero | one | len _ => intro _; rfl
    | add a b iha ihb =>
        intro hv
        dsimp only [NumTerm.mapVar, NumTerm.substNum]
        rw [iha (fun v h => hv v (Nat.le_trans h (Nat.le_max_left _ _))),
          ihb (fun v h => hv v (Nat.le_trans h (Nat.le_max_right _ _)))]
    | mul a b iha ihb =>
        intro hv
        dsimp only [NumTerm.mapVar, NumTerm.substNum]
        rw [iha (fun v h => hv v (Nat.le_trans h (Nat.le_max_left _ _))),
          ihb (fun v h => hv v (Nat.le_trans h (Nat.le_max_right _ _)))]
  intro χ
  induction χ with
  | eq a b | le a b | lt a b =>
      intro ren n hv
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [subU ren a (fun v h => hv v (Nat.le_trans h (Nat.le_max_left _ _))),
        subU ren b (fun v h => hv v (Nat.le_trans h (Nat.le_max_right _ _)))]
  | mem u X =>
      intro ren n hv
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [subU ren u hv]
  | const _ => intros; rfl
  | neg _ ih => intro ren n hv; exact congrArg SigmaB0Form.neg (ih ren n hv)
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro ren n hv
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [ih1 ren n (fun v h => hv v (Nat.le_trans h (Nat.le_max_left _ _))),
        ih2 ren (φ₁.freshen ren n).2 (fun v h => hv v (Nat.le_trans h (Nat.le_max_right _ _)))]
  | bAll y b body ih | bEx y b body ih =>
      intro ren n hv
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      rw [subU ren b (fun v h =>
        hv v (Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      by_cases hnx : n = x
      · simp [hnx]
      · simp only [hnx, ↓reduceIte]
        rw [ih (updateEnv ren y n) (n + 1) fun v h => by
          by_cases hvy : v = y
          · subst hvy; simpa [updateEnv_same] using hnx
          · rw [updateEnv_ne _ _ hvy]
            exact hv v (Nat.le_trans h (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]

private theorem sameArithShapeEnv_substNum_freeVars (x : Nat) (t₁ t₂ : NumTerm) :
    ∀ (χ : SigmaB0Form) (allowed : List Nat) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat)
      (s₁ s₂ : Nat → NumTerm),
      sigmaB0FreeVarsIn allowed χ = true →
      x < n₁ → x < n₂ → t₁.maxVar < n₁ → t₂.maxVar < n₂ →
      (∀ v ∈ allowed,
        (ren₁ v = x ∧ ren₂ v = x ∧ ∀ ρ L, evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) ∨
        (ren₁ v ≠ x ∧ ren₂ v ≠ x ∧ ren₁ v < n₁ ∧ ren₂ v < n₂ ∧
          ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L)) →
      SameArithShapeEnv [] s₁ s₂
        ((χ.freshen ren₁ n₁).1.substNumRaw x t₁)
        ((χ.freshen ren₂ n₂).1.substNumRaw x t₂) := by
  have evalU : ∀ (allowed : List Nat) (ren₁ ren₂ : Nat → Nat) (s₁ s₂ : Nat → NumTerm)
      (u : NumTerm), numTermFreeVarsIn allowed u = true →
      (∀ v ∈ allowed,
        (ren₁ v = x ∧ ren₂ v = x ∧ ∀ ρ L, evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) ∨
        (ren₁ v ≠ x ∧ ren₂ v ≠ x ∧ ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L)) →
      ∀ ρ L,
        ((u.mapVar ren₁).substNum x t₁).evalLen (fun v => (s₁ v).evalLen ρ L) L =
        ((u.mapVar ren₂).substNum x t₂).evalLen (fun v => (s₂ v).evalLen ρ L) L := by
    intro allowed ren₁ ren₂ s₁ s₂ u
    induction u with
    | var v =>
        intro hu hv ρ L
        simp only [numTermFreeVarsIn, decide_eq_true_eq] at hu
        dsimp only [NumTerm.mapVar]
        rcases hv v hu with ⟨r1, r2, ht⟩ | ⟨ne1, ne2, hs⟩
        · rw [r1, r2]; simp only [NumTerm.substNum, ↓reduceIte]; exact ht ρ L
        · simp only [NumTerm.substNum, ne1, ne2, ↓reduceIte, NumTerm.evalLen]; exact hs ρ L
    | zero | one | len _ => intro _ _ _ _; rfl
    | add a b iha ihb =>
        intro hu hv ρ L
        simp only [numTermFreeVarsIn, Bool.and_eq_true] at hu
        simp only [NumTerm.mapVar, NumTerm.substNum, NumTerm.evalLen]
        rw [iha hu.1 hv ρ L, ihb hu.2 hv ρ L]
    | mul a b iha ihb =>
        intro hu hv ρ L
        simp only [numTermFreeVarsIn, Bool.and_eq_true] at hu
        simp only [NumTerm.mapVar, NumTerm.substNum, NumTerm.evalLen]
        rw [iha hu.1 hv ρ L, ihb hu.2 hv ρ L]
  have stripVar : ∀ {allowed : List Nat} {ren₁ ren₂ : Nat → Nat} {n₁ n₂ : Nat}
      {s₁ s₂ : Nat → NumTerm},
      (∀ v ∈ allowed,
        (ren₁ v = x ∧ ren₂ v = x ∧ ∀ ρ L, evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) ∨
        (ren₁ v ≠ x ∧ ren₂ v ≠ x ∧ ren₁ v < n₁ ∧ ren₂ v < n₂ ∧
          ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L)) →
      (∀ v ∈ allowed,
        (ren₁ v = x ∧ ren₂ v = x ∧ ∀ ρ L, evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) ∨
        (ren₁ v ≠ x ∧ ren₂ v ≠ x ∧
          ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L)) := by
    intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ h v hv
    rcases h v hv with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨h2.1, h2.2.1, h2.2.2.2.2⟩
  intro χ
  induction χ with
  | eq a b | le a b | lt a b =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ _ _ _ _ hvar ρ L _
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hχ
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, evalSub]
      rw [evalU allowed ren₁ ren₂ s₁ s₂ a hχ.1 (stripVar hvar) ρ L,
        evalU allowed ren₁ ren₂ s₁ s₂ b hχ.2 (stripVar hvar) ρ L]
  | mem u X =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ _ _ _ _ hvar
      dsimp only [sigmaB0FreeVarsIn] at hχ
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
      exact ⟨rfl, fun ρ L _ => evalU allowed ren₁ ren₂ s₁ s₂ u hχ (stripVar hvar) ρ L⟩
  | const _ => intros; rfl
  | neg _ ih =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hx1 hx2 ht1 ht2 hvar
      exact ih allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hx1 hx2 ht1 ht2 hvar
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hx1 hx2 ht1 ht2 hvar
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hχ
      refine ⟨ih1 allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ.1 hx1 hx2 ht1 ht2 hvar,
        ih2 allowed ren₁ ren₂ (φ₁.freshen ren₁ n₁).2 (φ₁.freshen ren₂ n₂).2 s₁ s₂ hχ.2
          (Nat.lt_of_lt_of_le hx1 (φ₁.freshen_le_snd ren₁ n₁))
          (Nat.lt_of_lt_of_le hx2 (φ₁.freshen_le_snd ren₂ n₂))
          (Nat.lt_of_lt_of_le ht1 (φ₁.freshen_le_snd ren₁ n₁))
          (Nat.lt_of_lt_of_le ht2 (φ₁.freshen_le_snd ren₂ n₂)) fun v hv => ?_⟩
      rcases hvar v hv with h1 | ⟨ne1, ne2, l1, l2, hs⟩
      · exact Or.inl h1
      · exact Or.inr ⟨ne1, ne2,
          Nat.lt_of_lt_of_le l1 (φ₁.freshen_le_snd ren₁ n₁),
          Nat.lt_of_lt_of_le l2 (φ₁.freshen_le_snd ren₂ n₂), hs⟩
  | bAll y b body ih | bEx y b body ih =>
      intro allowed ren₁ ren₂ n₁ n₂ s₁ s₂ hχ hx1 hx2 ht1 ht2 hvar
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hχ
      have hnx1 : n₁ ≠ x := Nat.ne_of_gt hx1
      have hnx2 : n₂ ≠ x := Nat.ne_of_gt hx2
      simp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, hnx1, hnx2, ↓reduceIte,
        SameArithShapeEnv]
      refine ⟨fun ρ L _ => ?_, fun arg => ?_⟩
      · dsimp only [evalSub]
        exact evalU allowed ren₁ ren₂ s₁ s₂ b hχ.1 (stripVar hvar) ρ L
      · refine ih (y :: allowed) (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂)
          (n₁ + 1) (n₂ + 1) (updateEnv s₁ n₁ arg) (updateEnv s₂ n₂ arg) hχ.2
          (Nat.lt_succ_of_lt hx1) (Nat.lt_succ_of_lt hx2)
          (Nat.lt_succ_of_lt ht1) (Nat.lt_succ_of_lt ht2) fun v hv => ?_
        by_cases hvy : v = y
        · subst hvy; simp only [updateEnv_same]
          exact Or.inr ⟨hnx1, hnx2, Nat.lt_succ_self n₁, Nat.lt_succ_self n₂, fun _ _ => trivial⟩
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact False.elim (hvy rfl)
          · simp only [updateEnv_ne _ _ hvy]
            rcases hvar v hv' with ⟨r1, r2, ht⟩ | ⟨ne1, ne2, l1, l2, hs⟩
            · refine Or.inl ⟨r1, r2, fun ρ L => ?_⟩
              have hte1 : evalSub (updateEnv s₁ n₁ arg) ρ L t₁ = evalSub s₁ ρ L t₁ := by
                dsimp only [evalSub]
                exact evalLen_congr_upto _ _ L t₁ fun w hw => by
                  rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hw ht1))]
              have hte2 : evalSub (updateEnv s₂ n₂ arg) ρ L t₂ = evalSub s₂ ρ L t₂ := by
                dsimp only [evalSub]
                exact evalLen_congr_upto _ _ L t₂ fun w hw => by
                  rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hw ht2))]
              rw [hte1, hte2]; exact ht ρ L
            · refine Or.inr ⟨ne1, ne2, Nat.lt_succ_of_lt l1, Nat.lt_succ_of_lt l2, fun ρ L => ?_⟩
              rw [updateEnv_ne _ _ (Nat.ne_of_lt l1), updateEnv_ne _ _ (Nat.ne_of_lt l2)]
              exact hs ρ L

private theorem numTermFreeVarsIn_drop (x : Nat) :
    ∀ (u : NumTerm) (l : List Nat),
      numTermFreeVarsIn (x :: l) u = true → u.maxVar < x → numTermFreeVarsIn l u = true
  | .var _, l, hu, hmu => by
      simp only [numTermFreeVarsIn, decide_eq_true_eq, List.mem_cons] at hu ⊢
      rcases hu with rfl | hr
      · exact False.elim (Nat.lt_irrefl _ hmu)
      · exact hr
  | .zero, _, _, _ | .one, _, _, _ | .len _, _, _, _ => rfl
  | .add a b, l, hu, hmu | .mul a b, l, hu, hmu => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at hu ⊢
      exact ⟨numTermFreeVarsIn_drop x a l hu.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmu),
        numTermFreeVarsIn_drop x b l hu.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmu)⟩

private theorem sigmaB0FreeVarsIn_drop (x : Nat) :
    ∀ (χ : SigmaB0Form) (l : List Nat),
      sigmaB0FreeVarsIn (x :: l) χ = true → χ.maxVar < x → sigmaB0FreeVarsIn l χ = true
  | .eq a b, l, hχ, hm | .le a b, l, hχ, hm | .lt a b, l, hχ, hm => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hχ ⊢
      exact ⟨numTermFreeVarsIn_drop x a l hχ.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hm),
        numTermFreeVarsIn_drop x b l hχ.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hm)⟩
  | .mem u _, l, hχ, hm => numTermFreeVarsIn_drop x u l hχ hm
  | .const _, _, h, _ => h
  | .neg χ, l, h, hm => sigmaB0FreeVarsIn_drop x χ l h hm
  | .and a b, l, h, hm | .or a b, l, h, hm => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      exact ⟨sigmaB0FreeVarsIn_drop x a l h.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hm),
        sigmaB0FreeVarsIn_drop x b l h.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hm)⟩
  | .bAll y b body, l, h, hm | .bEx y b body, l, h, hm => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      refine ⟨numTermFreeVarsIn_drop x b l h.1
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hm), ?_⟩
      have hswap : sigmaB0FreeVarsIn (x :: y :: l) body = true :=
        sigmaB0FreeVarsIn_mono (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hr
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hr with rfl | hr2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2)) body h.2
      exact sigmaB0FreeVarsIn_drop x body (y :: l) hswap
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hm)

private theorem sameArithShapeEnv_closedSubstNum (F : SigmaB0StrDef)
    (hF_bit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true) (t₁ t₂ : NumTerm)
    (s₁ s₂ : Nat → NumTerm) (ht : ∀ ρ L, evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) :
    SameArithShapeEnv [] s₁ s₂ (F.bitForm.substNum F.bitVar t₁) (F.bitForm.substNum F.bitVar t₂) := by
  dsimp only [SigmaB0Form.substNum]
  by_cases hbv : F.bitVar ≤ F.bitForm.maxVar
  · exact sameArithShapeEnv_substNum_freeVars F.bitVar t₁ t₂ F.bitForm [F.bitVar] id id
      (max F.bitForm.maxVar t₁.maxVar + 1) (max F.bitForm.maxVar t₂.maxVar + 1) s₁ s₂ hF_bit
      (Nat.lt_succ_of_le (Nat.le_trans hbv (Nat.le_max_left _ _)))
      (Nat.lt_succ_of_le (Nat.le_trans hbv (Nat.le_max_left _ _)))
      (by omega) (by omega) fun v hv => by
        rcases List.mem_singleton.mp hv with rfl; exact Or.inl ⟨rfl, rfl, ht⟩
  · have hlt : F.bitForm.maxVar < F.bitVar := Nat.lt_of_not_le hbv
    rw [substNumRaw_unused_id F.bitVar t₁ F.bitForm id _ (fun v h => Nat.ne_of_lt (Nat.lt_of_le_of_lt h hlt)),
      substNumRaw_unused_id F.bitVar t₂ F.bitForm id _ (fun v h => Nat.ne_of_lt (Nat.lt_of_le_of_lt h hlt))]
    exact sameArithShapeEnv_freshen_closed F.bitForm [] id id _ _ s₁ s₂
      (sigmaB0FreeVarsIn_drop F.bitVar F.bitForm [] hF_bit hlt) fun _ hm => by cases hm

private theorem sameArithShapeEnv_closed_substNumVar (φ : SigmaB0Form) (x y₁ y₂ : Nat)
    (hφ : sigmaB0FreeVarsIn [x] φ = true) :
    SameArithShapeEnv [] (updateEnv NumTerm.var y₁ (.var y₂)) NumTerm.var
      (φ.substNum x (.var y₁)) (φ.substNum x (.var y₂)) := by
  dsimp only [SigmaB0Form.substNum]
  by_cases hxp : x ≤ φ.maxVar
  · exact sameArithShapeEnv_substNum_freeVars x (.var y₁) (.var y₂) φ [x] id id
      (max φ.maxVar (NumTerm.var y₁).maxVar + 1) (max φ.maxVar (NumTerm.var y₂).maxVar + 1)
      (updateEnv NumTerm.var y₁ (.var y₂)) NumTerm.var hφ
      (Nat.lt_succ_of_le (Nat.le_trans hxp (Nat.le_max_left _ _)))
      (Nat.lt_succ_of_le (Nat.le_trans hxp (Nat.le_max_left _ _)))
      (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega) fun v hv => by
        rcases List.mem_singleton.mp hv with rfl
        exact Or.inl ⟨rfl, rfl, fun ρ L => by simp [evalSub, updateEnv]⟩
  · have hlt : φ.maxVar < x := Nat.lt_of_not_le hxp
    rw [substNumRaw_unused_id x (.var y₁) φ id _ (fun v h => Nat.ne_of_lt (Nat.lt_of_le_of_lt h hlt)),
      substNumRaw_unused_id x (.var y₂) φ id _ (fun v h => Nat.ne_of_lt (Nat.lt_of_le_of_lt h hlt))]
    exact sameArithShapeEnv_freshen_closed φ [] id id _ _
      (updateEnv NumTerm.var y₁ (.var y₂)) NumTerm.var
      (sigmaB0FreeVarsIn_drop x φ [] hφ hlt) fun _ hm => by cases hm

private theorem sameArithShapeEnv_substStrRaw_closed_freshen (Y : Nat) (F : SigmaB0StrDef)
    (hF_len : numTermFreeVarsIn [] F.lenTerm = true)
    (hF_bit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true) :
    ∀ (φ : SigmaB0Form) (ren₁ ren₂ : Nat → Nat) (n₁ n₂ : Nat) (s₁ s₂ : Nat → NumTerm),
      F.maxVar < n₁ → F.maxVar < n₂ →
      (∀ v ≤ φ.maxVar, ren₁ v < n₁ ∧ ren₂ v < n₂ ∧
        ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L = (s₂ (ren₂ v)).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂
        ((φ.freshen ren₁ n₁).1.substStrRaw Y F)
        ((φ.freshen ren₂ n₂).1.substStrRaw Y F) := by
  intro φ
  induction φ with
  | eq a b | le a b | lt a b =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ _ _ hmap ρ L _
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar b.maxVar →
          ((u.mapVar ren₁).substStrLen Y F.lenTerm).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          ((u.mapVar ren₂).substStrLen Y F.lenTerm).evalLen (fun v => (s₂ v).evalLen ρ L) L := by
        intro u hu
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ _ u (fun _ _ => rfl),
          evalLen_closed_env_irrel F.lenTerm hF_len _ (fun v => (s₂ v).evalLen ρ L) L]
        exact evalLen_congr_upto _ _ _ u fun v hv => (hmap v (Nat.le_trans hv hu)).2.2 ρ L
      rw [hl a (Nat.le_max_left _ _), hl b (Nat.le_max_right _ _)]
  | mem u X =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ _ _ hmap
      have huEq : ∀ ρ L,
          evalSub s₁ ρ L ((u.mapVar ren₁).substStrLen Y F.lenTerm) =
          evalSub s₂ ρ L ((u.mapVar ren₂).substStrLen Y F.lenTerm) := by
        intro ρ L
        dsimp only [evalSub]
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ _ u (fun _ _ => rfl),
          evalLen_closed_env_irrel F.lenTerm hF_len _ (fun v => (s₂ v).evalLen ρ L) L]
        exact evalLen_congr_upto _ _ _ u fun v hv => (hmap v hv).2.2 ρ L
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw]
      split_ifs
      · exact ⟨evalSub_lt_iff _ _ _ _ s₁ s₂ (fun ρ L _ => huEq ρ L)
          (fun ρ L _ => evalLen_closed_env_irrel F.lenTerm hF_len _ _ L),
          sameArithShapeEnv_closedSubstNum F hF_bit _ _ s₁ s₂ huEq⟩
      · exact ⟨rfl, fun ρ L _ => huEq ρ L⟩
  | const _ => intros; rfl
  | neg _ ih => intro ren₁ ren₂ n₁ n₂ s₁ s₂ h1 h2 hmap; exact ih ren₁ ren₂ n₁ n₂ s₁ s₂ h1 h2 hmap
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ h1 h2 hmap
      refine ⟨ih1 ren₁ ren₂ n₁ n₂ s₁ s₂ h1 h2
          (fun v hv => hmap v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ih2 ren₁ ren₂ (φ₁.freshen ren₁ n₁).2 (φ₁.freshen ren₂ n₂).2 s₁ s₂
          (Nat.lt_of_lt_of_le h1 (φ₁.freshen_le_snd ren₁ n₁))
          (Nat.lt_of_lt_of_le h2 (φ₁.freshen_le_snd ren₂ n₂)) fun v hv => ?_⟩
      have hm := hmap v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hm.1 (φ₁.freshen_le_snd ren₁ n₁),
        Nat.lt_of_lt_of_le hm.2.1 (φ₁.freshen_le_snd ren₂ n₂), hm.2.2⟩
  | bAll y b body ih | bEx y b body ih =>
      intro ren₁ ren₂ n₁ n₂ s₁ s₂ h1 h2 hmap
      simp only [SigmaB0Form.freshen, SigmaB0Form.substStrRaw, SameArithShapeEnv]
      refine ⟨fun ρ L _ => ?_, fun arg => ?_⟩
      · dsimp only [evalSub]
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ b (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₂ _ _ _ b (fun _ _ => rfl),
          evalLen_closed_env_irrel F.lenTerm hF_len _ (fun v => (s₂ v).evalLen ρ L) L]
        exact evalLen_congr_upto _ _ _ b fun v hv =>
          (hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2.2 ρ L
      · refine ih (updateEnv ren₁ y n₁) (updateEnv ren₂ y n₂) (n₁ + 1) (n₂ + 1)
          (updateEnv s₁ n₁ arg) (updateEnv s₂ n₂ arg)
          (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) fun v hv => ?_
        by_cases hvy : v = y
        · subst hvy; simp only [updateEnv_same]
          exact ⟨Nat.lt_succ_self n₁, Nat.lt_succ_self n₂, fun _ _ => trivial⟩
        · have hm := hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          simp only [updateEnv_ne _ _ hvy]
          refine ⟨Nat.lt_succ_of_lt hm.1, Nat.lt_succ_of_lt hm.2.1, fun ρ L => ?_⟩
          rw [updateEnv_ne _ _ (Nat.ne_of_lt hm.1), updateEnv_ne _ _ (Nat.ne_of_lt hm.2.1)]
          exact hm.2.2 ρ L

private theorem sameArithShapeEnv_substStrRaw_closed_substNumVar (Y : Nat) (F : SigmaB0StrDef)
    (hF_len : numTermFreeVarsIn [] F.lenTerm = true)
    (hF_bit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true) (x k : Nat) :
    ∀ (φ : SigmaB0Form) (ren₁ ren₂ ren₃ : Nat → Nat) (m₁ m₂ m₃ : Nat) (s₁ s₂ : Nat → NumTerm),
      F.maxVar < m₁ → x < m₂ → k < m₂ → F.maxVar < m₃ → k < m₃ →
      (∀ v ≤ φ.maxVar, ren₁ v < m₁ ∧ ren₂ v < m₂ ∧
        ren₃ (if ren₂ v = x then k else ren₂ v) < m₃ ∧
        ∀ ρ L, (s₁ (ren₁ v)).evalLen ρ L =
          (s₂ (ren₃ (if ren₂ v = x then k else ren₂ v))).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂
        ((φ.freshen ren₁ m₁).1.substStrRaw Y F)
        ((((φ.freshen ren₂ m₂).1.substNumRaw x (.var k)).freshen ren₃ m₃).1.substStrRaw Y F) := by
  intro φ
  induction φ with
  | eq a b | le a b | lt a b =>
      intro ren₁ ren₂ ren₃ m₁ m₂ m₃ s₁ s₂ _ _ _ _ _ hmap ρ L _
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw, evalSub]
      have hl : ∀ u : NumTerm, u.maxVar ≤ max a.maxVar b.maxVar →
          ((u.mapVar ren₁).substStrLen Y F.lenTerm).evalLen (fun v => (s₁ v).evalLen ρ L) L =
          (((((u.mapVar ren₂).substNum x (.var k)).mapVar ren₃)).substStrLen Y F.lenTerm).evalLen
            (fun v => (s₂ v).evalLen ρ L) L := by
        intro u hu
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₃ _ _ _ ((u.mapVar ren₂).substNum x (.var k)) (fun _ _ => rfl),
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren₂ _ _ _ u (fun _ _ => rfl),
          evalLen_closed_env_irrel F.lenTerm hF_len _ (fun v => (s₂ v).evalLen ρ L) L]
        refine evalLen_congr_upto _ _ _ u fun v hv => ?_
        rw [(hmap v (Nat.le_trans hv hu)).2.2.2 ρ L]
        by_cases hrx : ren₂ v = x <;> simp [hrx, NumTerm.evalLen]
      rw [hl a (Nat.le_max_left _ _), hl b (Nat.le_max_right _ _)]
  | mem u X =>
      intro ren₁ ren₂ ren₃ m₁ m₂ m₃ s₁ s₂ _ _ _ _ _ hmap
      have huEq : ∀ ρ L,
          evalSub s₁ ρ L ((u.mapVar ren₁).substStrLen Y F.lenTerm) =
          evalSub s₂ ρ L ((((u.mapVar ren₂).substNum x (.var k)).mapVar ren₃).substStrLen Y F.lenTerm) := by
        intro ρ L
        dsimp only [evalSub]
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ u (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₃ _ _ _ ((u.mapVar ren₂).substNum x (.var k)) (fun _ _ => rfl),
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren₂ _ _ _ u (fun _ _ => rfl),
          evalLen_closed_env_irrel F.lenTerm hF_len _ (fun v => (s₂ v).evalLen ρ L) L]
        refine evalLen_congr_upto _ _ _ u fun v hv => ?_
        rw [(hmap v hv).2.2.2 ρ L]
        by_cases hrx : ren₂ v = x <;> simp [hrx, NumTerm.evalLen]
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, SigmaB0Form.substStrRaw]
      split_ifs
      · exact ⟨evalSub_lt_iff _ _ _ _ s₁ s₂ (fun ρ L _ => huEq ρ L)
          (fun ρ L _ => evalLen_closed_env_irrel F.lenTerm hF_len _ _ L),
          sameArithShapeEnv_closedSubstNum F hF_bit _ _ s₁ s₂ huEq⟩
      · exact ⟨rfl, fun ρ L _ => huEq ρ L⟩
  | const _ => intros; rfl
  | neg _ ih =>
      intro ren₁ ren₂ ren₃ m₁ m₂ m₃ s₁ s₂ h1 hx2 hk2 h3 hk3 hmap
      exact ih ren₁ ren₂ ren₃ m₁ m₂ m₃ s₁ s₂ h1 hx2 hk2 h3 hk3 hmap
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
      intro ren₁ ren₂ ren₃ m₁ m₂ m₃ s₁ s₂ h1 hx2 hk2 h3 hk3 hmap
      let m2' := (φ₁.freshen ren₂ m₂).2
      let s1f := ((φ₁.freshen ren₂ m₂).1.substNumRaw x (.var k))
      let m3' := (s1f.freshen ren₃ m₃).2
      have hm1 : m₁ ≤ (φ₁.freshen ren₁ m₁).2 := φ₁.freshen_le_snd ren₁ m₁
      have hm2 : m₂ ≤ m2' := φ₁.freshen_le_snd ren₂ m₂
      have hm3 : m₃ ≤ m3' := s1f.freshen_le_snd ren₃ m₃
      refine ⟨ih1 ren₁ ren₂ ren₃ m₁ m₂ m₃ s₁ s₂ h1 hx2 hk2 h3 hk3
          (fun v hv => hmap v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ih2 ren₁ ren₂ ren₃ (φ₁.freshen ren₁ m₁).2 m2' m3' s₁ s₂
          (Nat.lt_of_lt_of_le h1 hm1) (Nat.lt_of_lt_of_le hx2 hm2) (Nat.lt_of_lt_of_le hk2 hm2)
          (Nat.lt_of_lt_of_le h3 hm3) (Nat.lt_of_lt_of_le hk3 hm3) fun v hv => ?_⟩
      have hm := hmap v (Nat.le_trans hv (Nat.le_max_right _ _))
      exact ⟨Nat.lt_of_lt_of_le hm.1 hm1, Nat.lt_of_lt_of_le hm.2.1 hm2,
        Nat.lt_of_lt_of_le hm.2.2.1 hm3, hm.2.2.2⟩
  | bAll y b body ih | bEx y b body ih =>
      intro ren₁ ren₂ ren₃ m₁ m₂ m₃ s₁ s₂ h1 hx2 hk2 h3 hk3 hmap
      have hmx2 : m₂ ≠ x := Nat.ne_of_gt hx2
      simp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw, hmx2, ↓reduceIte,
        SigmaB0Form.substStrRaw, SameArithShapeEnv]
      refine ⟨fun ρ L _ => ?_, fun arg => ?_⟩
      · dsimp only [evalSub]
        rw [NumTerm.evalLen_substStrLen, NumTerm.evalLen_substStrLen,
          NumTerm.evalLen_mapVar ren₁ _ _ _ b (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren₃ _ _ _ ((b.mapVar ren₂).substNum x (.var k)) (fun _ _ => rfl),
          NumTerm.evalLen_substNum, NumTerm.evalLen_mapVar ren₂ _ _ _ b (fun _ _ => rfl),
          evalLen_closed_env_irrel F.lenTerm hF_len _ (fun v => (s₂ v).evalLen ρ L) L]
        refine evalLen_congr_upto _ _ _ b fun v hv => ?_
        rw [(hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))).2.2.2 ρ L]
        by_cases hrx : ren₂ v = x <;> simp [hrx, NumTerm.evalLen]
      · refine ih (updateEnv ren₁ y m₁) (updateEnv ren₂ y m₂) (updateEnv ren₃ m₂ m₃)
          (m₁ + 1) (m₂ + 1) (m₃ + 1) (updateEnv s₁ m₁ arg) (updateEnv s₂ m₃ arg)
          (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt hx2) (Nat.lt_succ_of_lt hk2)
          (Nat.lt_succ_of_lt h3) (Nat.lt_succ_of_lt hk3) fun v hv => ?_
        by_cases hvy : v = y
        · subst hvy; simp only [updateEnv_same, hmx2, ↓reduceIte]
          exact ⟨Nat.lt_succ_self m₁, Nat.lt_succ_self m₂, Nat.lt_succ_self m₃, fun _ _ => trivial⟩
        · have hm := hmap v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          simp only [updateEnv_ne _ _ hvy]
          have hwm2 : (if ren₂ v = x then k else ren₂ v) ≠ m₂ := by
            split_ifs
            · exact Nat.ne_of_lt hk2
            · exact Nat.ne_of_lt hm.2.1
          rw [updateEnv_ne _ _ hwm2]
          refine ⟨Nat.lt_succ_of_lt hm.1, Nat.lt_succ_of_lt hm.2.1, Nat.lt_succ_of_lt hm.2.2.1, fun ρ L => ?_⟩
          rw [updateEnv_ne _ _ (Nat.ne_of_lt hm.1), updateEnv_ne _ _ (Nat.ne_of_lt hm.2.2.1)]
          exact hm.2.2.2 ρ L

private def v0Ext_substStr_substNumVar_iff (Y : Nat) (F : SigmaB0StrDef)
    (hF_len : numTermFreeVarsIn [] F.lenTerm = true)
    (hF_bit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true)
    (x k : Nat) (hxk : x < k) (φ : SigmaB0Form) :
    V0ExtProof [(φ.substStr Y F).substNum x (.var k)] [(φ.substNum x (.var k)).substStr Y F] ×
      V0ExtProof [(φ.substNum x (.var k)).substStr Y F] [(φ.substStr Y F).substNum x (.var k)] := by
  let α := φ.substNum x (.var k)
  let m₀ := max α.maxVar (max F.maxVar (max φ.maxVar k)) + 1
  let mid := (α.freshen id m₀).1.substStrRaw Y F
  have hL : V0ExtProof [(φ.substStr Y F).substNum x (.var k)] [mid] ×
      V0ExtProof [mid] [(φ.substStr Y F).substNum x (.var k)] := by
    refine v0SubstShape x (.var k) (φ.substStr Y F) mid ?_
    exact sameArithShapeEnv_substStrRaw_closed_substNumVar Y F hF_len hF_bit x k φ id id id
      (max φ.maxVar F.maxVar + 1) (max φ.maxVar (NumTerm.var k).maxVar + 1) m₀
      (updateEnv NumTerm.var x (.var k)) NumTerm.var
      (by omega) (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)
      (by dsimp [m₀]; omega) (by dsimp [m₀]; omega)
      fun v hv => ⟨by dsimp [id]; omega, by dsimp [id, NumTerm.maxVar]; omega,
        by dsimp [id, m₀]; split_ifs <;> omega,
        fun ρ L => by dsimp [id]; by_cases hvx : v = x <;> simp [hvx, updateEnv]⟩
  have hR : V0ExtProof [mid] [α.substStr Y F] × V0ExtProof [α.substStr Y F] [mid] := by
    refine v0ShapeEq mid (α.substStr Y F) ?_
    exact sameArithShapeEnv_substStrRaw_closed_freshen Y F hF_len hF_bit α id id m₀
      (max α.maxVar F.maxVar + 1) NumTerm.var NumTerm.var
      (by dsimp [m₀]; omega) (by omega)
      fun v hv => ⟨by dsimp [id, m₀]; omega, by dsimp [id]; omega, fun _ _ => rfl⟩
  exact ⟨v0Cut1 mid hL.1 (v0wL_ hR.1), v0Cut1 mid hR.2 (v0wL_ hL.2)⟩

private theorem numTermFreeVarsIn_range (t : NumTerm) :
    numTermFreeVarsIn (List.range (t.maxVar + 1)) t = true := by
  induction t with
  | var x => simp [numTermFreeVarsIn, NumTerm.maxVar]
  | zero | one | len _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
      simp only [numTermFreeVarsIn, Bool.and_eq_true]
      exact ⟨numTermFreeVarsIn_mono (fun v hv => by simp only [List.mem_range] at hv ⊢; dsimp [NumTerm.maxVar]; omega)
          a iha,
        numTermFreeVarsIn_mono (fun v hv => by simp only [List.mem_range] at hv ⊢; dsimp [NumTerm.maxVar]; omega)
          b ihb⟩

private theorem sigmaB0FreeVarsIn_range (φ : SigmaB0Form) :
    sigmaB0FreeVarsIn (List.range (φ.maxVar + 1)) φ = true := by
  induction φ with
  | eq a b | le a b | lt a b =>
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true]
      exact ⟨numTermFreeVarsIn_mono (fun v hv => by
            simp only [List.mem_range] at hv ⊢; dsimp [SigmaB0Form.maxVar]; omega)
          a (numTermFreeVarsIn_range a),
        numTermFreeVarsIn_mono (fun v hv => by simp only [List.mem_range] at hv ⊢; dsimp [SigmaB0Form.maxVar]; omega)
          b (numTermFreeVarsIn_range b)⟩
  | mem t _ => exact numTermFreeVarsIn_range t
  | const _ => rfl
  | neg _ ih => exact ih
  | and a b iha ihb | or a b iha ihb =>
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true]
      exact ⟨sigmaB0FreeVarsIn_mono (fun v hv => by
            simp only [List.mem_range] at hv ⊢; dsimp [SigmaB0Form.maxVar]; omega)
          a iha,
        sigmaB0FreeVarsIn_mono (fun v hv => by simp only [List.mem_range] at hv ⊢; dsimp [SigmaB0Form.maxVar]; omega)
          b ihb⟩
  | bAll y b body ih | bEx y b body ih =>
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true]
      refine ⟨numTermFreeVarsIn_mono (fun v hv => by
          simp only [List.mem_range] at hv ⊢; dsimp [SigmaB0Form.maxVar]; omega) b (numTermFreeVarsIn_range b),
        sigmaB0FreeVarsIn_mono (fun v hv => by
          rcases List.mem_range.mp hv with hv_lt
          by_cases hvy : v = y
          · subst hvy; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_range.mpr (by dsimp [SigmaB0Form.maxVar]; omega))) body ih⟩

/-- Syntactic `V0ExtProof` transfer along an `AC⁰` comprehension definition `defZ` of string `Z`:
given `defZ : ∀ j < |L.stateLen|, j ∈ Z ↔ F.bitForm(j)` and `|Z| = L.stateLen`, proves
`φ.substStr 1 F ↔ sigmaB0RenameStr 1 Z φ` for every `φ : SigmaB0Form`. -/
def v0Ext_def_substStr_rename (L : LocalSearchAC0Instance) (F : SigmaB0StrDef)
    (hF_len : F.lenTerm = L.stateLen) (Z jVar : Nat) (hj : max F.maxVar L.stateLen.maxVar < jVar)
    (φ : SigmaB0Form) :
    V0ExtProof [.bAll jVar L.stateLen (.iff (.mem (.var jVar) Z) (F.bitForm.substNum F.bitVar (.var jVar))),
      .eq (.len Z) L.stateLen] [(φ.substStr 1 F).iff (sigmaB0RenameStr 1 Z φ)] := by
  let defZ := SigmaB0Form.bAll jVar L.stateLen
    (.iff (.mem (.var jVar) Z) (F.bitForm.substNum F.bitVar (.var jVar)))
  let eqZ := SigmaB0Form.eq (.len Z) L.stateLen
  let Γ₀ := [defZ, eqZ]
  have hLen : V0ExtProof Γ₀ [.eq F.lenTerm (idStrDef Z).lenTerm] := by
    have hlenId : (idStrDef Z).lenTerm = .len Z := rfl
    rw [hF_len, hlenId]
    exact v0W (V0ExtProof.basicArith (Γ := [eqZ]) (Δ := [.eq L.stateLen (.len Z)])
      (fun ψ hψ => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl <;> rfl)
      fun ρ L' h => ⟨.eq L.stateLen (.len Z), List.mem_cons_self, by
        have he := h eqZ List.mem_cons_self
        dsimp [eqZ, satArithAtom, NumTerm.evalLen] at he ⊢
        exact decide_eq_true (of_decide_eq_true he).symm⟩)
      (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hm => hm)
  have hBit : ∀ s : NumTerm, V0ExtProof (.lt s F.lenTerm :: Γ₀)
      [(F.bitForm.substNum F.bitVar s).iff ((idStrDef Z).bitForm.substNum 0 s)] := fun s => by
    have hlt_s : V0ExtProof (.lt s F.lenTerm :: Γ₀) [.lt s L.stateLen] := by
      rw [← hF_len]; exact v0wL_ (.ax (.lt s F.lenTerm))
    have hfb : F.bitForm.maxVar < jVar := by dsimp [SigmaB0StrDef.maxVar] at hj; omega
    have hm : SameArithShapeEnv [] (updateEnv NumTerm.var jVar s) NumTerm.var
        (.mem (.var jVar) Z) (.mem s Z) :=
      ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩
    have hf : SameArithShapeEnv [] (updateEnv NumTerm.var jVar s) NumTerm.var
        (F.bitForm.substNum F.bitVar (.var jVar)) (F.bitForm.substNum F.bitVar s) := by
      dsimp only [SigmaB0Form.substNum]
      by_cases hbv : F.bitVar ≤ F.bitForm.maxVar
      · refine sameArithShapeEnv_substNum_freeVars F.bitVar (.var jVar) s F.bitForm
          (List.range (F.bitForm.maxVar + 1)) id id
          (max F.bitForm.maxVar (NumTerm.var jVar).maxVar + 1) (max F.bitForm.maxVar s.maxVar + 1)
          (updateEnv NumTerm.var jVar s) NumTerm.var (sigmaB0FreeVarsIn_range F.bitForm)
          (by dsimp [NumTerm.maxVar]; omega) (by omega)
          (by dsimp [NumTerm.maxVar]; omega) (by omega) fun v hv => ?_
        have hv_le : v ≤ F.bitForm.maxVar := by simp only [List.mem_range] at hv; omega
        by_cases hvb : v = F.bitVar
        · exact Or.inl ⟨hvb, hvb, fun ρ L => by simp [evalSub, updateEnv]⟩
        · exact Or.inr ⟨hvb, hvb, by dsimp [id, NumTerm.maxVar]; omega, by dsimp [id]; omega, fun ρ L => by
            simp [updateEnv_ne _ _ (by omega : v ≠ jVar)]⟩
      · have hlt : F.bitForm.maxVar < F.bitVar := Nat.lt_of_not_le hbv
        rw [substNumRaw_unused_id F.bitVar (.var jVar) F.bitForm id _
            (fun v h => Nat.ne_of_lt (Nat.lt_of_le_of_lt h hlt)),
          substNumRaw_unused_id F.bitVar s F.bitForm id _
            (fun v h => Nat.ne_of_lt (Nat.lt_of_le_of_lt h hlt))]
        refine sameArithShapeEnv_freshen_closed F.bitForm (List.range (F.bitForm.maxVar + 1)) id id _ _
          (updateEnv NumTerm.var jVar s) NumTerm.var (sigmaB0FreeVarsIn_range F.bitForm) fun v hv => ?_
        have hv_le : v ≤ F.bitForm.maxVar := by simp only [List.mem_range] at hv; omega
        exact ⟨by dsimp [id, NumTerm.maxVar]; omega, by dsimp [id]; omega, fun ρ L => by
          simp [updateEnv_ne _ _ (by omega : v ≠ jVar)]⟩
    have hshape : SameArithShapeEnv [] (updateEnv NumTerm.var jVar s) NumTerm.var
        (.iff (.mem (.var jVar) Z) (F.bitForm.substNum F.bitVar (.var jVar)))
        (.iff (.mem s Z) (F.bitForm.substNum F.bitVar s)) :=
      ⟨⟨hm, hf⟩, ⟨hf, hm⟩⟩
    have huse : V0ExtProof (.lt s F.lenTerm :: Γ₀)
        [(SigmaB0Form.mem s Z).iff (F.bitForm.substNum F.bitVar s)] :=
      v0Cut1 defZ (v0wL_ (.ax defZ) (fun _ hm => by
          rcases List.mem_singleton.mp hm with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self))
        (v0BAllUse jVar L.stateLen s
          ((SigmaB0Form.mem (.var jVar) Z).iff (F.bitForm.substNum F.bitVar (.var jVar)))
          ((SigmaB0Form.mem s Z).iff (F.bitForm.substNum F.bitVar s)) hshape
          (v0w_ hlt_s) (v0wL_ (.ax _)))
    have hswap : V0ExtProof [(SigmaB0Form.mem s Z).iff (F.bitForm.substNum F.bitVar s)]
        [(F.bitForm.substNum F.bitVar s).iff ((idStrDef Z).bitForm.substNum 0 s)] := by
      have hmid : (idStrDef Z).bitForm.substNum 0 s = .mem s Z := by
        simp [idStrDef, SigmaB0Form.substNum, SigmaB0Form.freshen, SigmaB0Form.substNumRaw,
          NumTerm.mapVar, NumTerm.substNum]
      rw [hmid]
      exact v0IffSymm (SigmaB0Form.mem s Z) (F.bitForm.substNum F.bitVar s)
    exact v0Cut1 ((SigmaB0Form.mem s Z).iff (F.bitForm.substNum F.bitVar s)) huse (v0wL_ hswap)
  have hExt := v0Ext_substStr_extCong 1 F (idStrDef Z) Γ₀ hLen hBit φ
  have hId := v0Ext_substStr_idStrDef_iff 1 Z φ
  exact v0Cut1 ((φ.substStr 1 F).iff (φ.substStr 1 (idStrDef Z))) hExt
    (v0Cut1 ((φ.substStr 1 (idStrDef Z)).iff (sigmaB0RenameStr 1 Z φ))
      (v0wL_ (v0IffR _ _ hId.1 hId.2))
      (v0wL_ (v0IffTrans (φ.substStr 1 F) (φ.substStr 1 (idStrDef Z)) (sigmaB0RenameStr 1 Z φ))))

/-- Auxiliary `V⁰` local-search step deduction on `(Z = 2, L.nextMap)`: given
`[def2, .eq (.len 2) L.stateLen, L.validForm, .neg L.localOptForm]`, produces a witness `c2 < L.costBound`
satisfying `(sigmaB0RenameStr 1 2 L.costForm)(c2)` alongside `sigmaB0RenameStr 1 2 L.validForm` and
`∀ c1 < c2 + 1, ¬ L.costForm(c1)`. -/
private def v0Ext_stepNext_from_neg_localOpt (L : LocalSearchAC0Instance) (kBase : Nat)
    (hkBase : max L.stateLen.maxVar (max L.costBound.maxVar (max L.exactLenVer.maxVar
      (max L.validForm.maxVar (max L.costForm.maxVar (max L.cVar
        (max L.initMap.maxVar L.nextMap.maxVar)))))) < kBase) :
    let c2 := max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1
    let c1 := c2 + 1
    let jVar := kBase + 1
    let def2 := SigmaB0Form.bAll jVar L.stateLen
      (.iff (.mem (.var jVar) 2) (L.nextMap.bitForm.substNum L.nextMap.bitVar (.var jVar)))
    V0ExtProof [def2, .eq (.len 2) L.stateLen, L.validForm, .neg L.localOptForm]
      [.and (sigmaB0RenameStr 1 2 L.validForm)
        (.bEx c2 L.costBound
          (.and ((sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var c2))
            (.bAll c1 (.add (.var c2) .one) (.neg (L.costForm.substNum L.cVar (.var c1))))))] := by
  let c2 := max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1
  let c1 := c2 + 1
  let jVar := kBase + 1
  let def2 := SigmaB0Form.bAll jVar L.stateLen
    (.iff (.mem (.var jVar) 2) (L.nextMap.bitForm.substNum L.nextMap.bitVar (.var jVar)))
  let costNext := (L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)
  let costCur := L.costForm.substNum L.cVar (.var c1)
  let allCost := SigmaB0Form.bAll c2 L.costBound (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur))
  have hnv_to_ball : V0ExtProof [L.validForm, .neg L.localOptForm]
      [.and (L.validForm.substStr 1 L.nextMap) (.neg allCost)] :=
    buildV0ExtTT (v0EnvOf [L.validForm, L.validForm.substStr 1 L.nextMap, allCost]) 3
      [.atom 0, .neg (.and (.atom 0) (.or (.neg (.atom 1)) (.atom 2)))]
      [.and (.atom 1) (.neg (.atom 2))] rfl
  have hcNext_closed : sigmaB0FreeVarsIn [L.cVar] (L.costForm.substStr 1 L.nextMap) = true :=
    sigmaB0FreeVarsIn_substStr 1 L.nextMap (L.nextMap_len ▸ L.stateLen_closed) L.nextMap_closed
      L.costForm [L.cVar] L.costForm_closed
  have hsplit_ball : V0ExtProof []
      [.bEx c2 L.costBound (.neg (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur))), allCost] := by
    let bodyNeg := SigmaB0Form.neg (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur))
    have hsplit_raw : V0ExtProof [] [.bEx c2 L.costBound bodyNeg, .bAll c2 L.costBound (.neg bodyNeg)] :=
      v0_bEx_or_bAll_neg c2 L.costBound bodyNeg
        (fun k => .neg (.imp ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k))
          (.bEx c1 (.add (.var k) .one) costCur)))
        fun k _ => ⟨sameArithShapeEnv_closed_substNumVar (L.costForm.substStr 1 L.nextMap) L.cVar c2 k hcNext_closed,
          fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
          fun tc => sameArithShapeEnv_freeVarsIn [] _ _ costCur [c1]
            (sigmaB0FreeVarsIn_substNum L.cVar (.var c1) L.costForm [c1]
              (sigmaB0FreeVarsIn_mono (fun y hy => by
                rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ L.costForm_closed)
              (by simp [numTermFreeVarsIn]))
            fun v hv ρ L' _ => by
              rcases List.mem_singleton.mp hv with rfl; simp [updateEnv]⟩
    let z := max c2 (max L.costBound.maxVar
      ((SigmaB0Form.imp costNext (.bEx c1 (.add (.var c2) .one) costCur)).maxVar)) + 1
    have hconv : V0ExtProof [.bAll c2 L.costBound (.neg bodyNeg)] [allCost] :=
      v0BAllMono (Γ := []) (Δ := []) c2 z L.costBound (.neg bodyNeg)
        (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur))
        ⟨by dsimp [z]; omega, by dsimp [z]; omega, by dsimp [SigmaB0Form.maxVar, bodyNeg, z]; omega,
          by dsimp [SigmaB0Form.maxVar, z]; omega,
          (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
        (v0WeakL (.lt (.var z) L.costBound)
          (buildV0ExtTT (v0EnvOf [((SigmaB0Form.imp costNext (.bEx c1 (.add (.var c2) .one) costCur)).substNum
            c2 (.var z))]) 1 [.neg (.neg (.atom 0))] [.atom 0] rfl))
    exact V0ExtProof.cut (.bAll c2 L.costBound (.neg bodyNeg)) (v0w_ hsplit_raw) (v0w_ hconv)
  have hex_neg : V0ExtProof [L.validForm, .neg L.localOptForm]
      [.bEx c2 L.costBound (.and costNext (.bAll c1 (.add (.var c2) .one) (.neg costCur)))] := by
    refine v0Cut1 (.and (L.validForm.substStr 1 L.nextMap) (.neg allCost)) hnv_to_ball (v0AndL _ _ ?_)
    refine v0Cut1 (.bEx c2 L.costBound (.neg (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur))))
      (v0wL_ (.negL (Γ := []) allCost (v0w_ hsplit_ball))) ?_
    refine v0BExElim c2 L.costBound (.neg (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur)))
        (fun k => .neg (.imp ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k))
          (.bEx c1 (.add (.var k) .one) costCur)))
        (fun k _ => ⟨sameArithShapeEnv_closed_substNumVar (L.costForm.substStr 1 L.nextMap) L.cVar c2 k hcNext_closed,
          fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
          fun tc => sameArithShapeEnv_freeVarsIn [] _ _ costCur [c1]
            (sigmaB0FreeVarsIn_substNum L.cVar (.var c1) L.costForm [c1]
              (sigmaB0FreeVarsIn_mono (fun y hy => by
                rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ L.costForm_closed)
              (by simp [numTermFreeVarsIn]))
            fun v hv ρ L' _ => by
              rcases List.mem_singleton.mp hv with rfl; simp [updateEnv]⟩)
        fun k hk => ?_
    have hk_gt : c1 < k := by
      have := (Nat.max_lt.mp hk).2
      have hc1_le : c1 ≤ (SigmaB0Form.neg (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur))).maxVar := by
        dsimp [SigmaB0Form.imp, SigmaB0Form.maxVar]; omega
      omega
    have hall_k : V0ExtProof [.neg (.bEx c1 (.add (.var k) .one) costCur)]
        [.bAll c1 (.add (.var k) .one) (.neg costCur)] := by
      have hba := v0_bEx_or_bAll_neg (Γ := []) c1 (.add (.var k) .one) costCur
        (fun m => L.costForm.substNum L.cVar (.var m))
        fun m _ => sameArithShapeEnv_closed_substNumVar L.costForm L.cVar c1 m L.costForm_closed
      exact .negL _ hba
    have hpair : V0ExtProof [.neg (.imp ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k))
          (.bEx c1 (.add (.var k) .one) costCur))]
        [.and ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k))
          (.bAll c1 (.add (.var k) .one) (.neg costCur))] :=
      .andR _ _
        (buildV0ExtTT (v0EnvOf [((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k)),
          (.bEx c1 (.add (.var k) .one) costCur)]) 2
          [.neg (.imp (.atom 0) (.atom 1))] [.atom 0] rfl)
        (v0Cut1 (.neg (.bEx c1 (.add (.var k) .one) costCur))
          (buildV0ExtTT (v0EnvOf [((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k)),
            (.bEx c1 (.add (.var k) .one) costCur)]) 2
            [.neg (.imp (.atom 0) (.atom 1))] [.neg (.atom 1)] rfl)
          (v0wL_ hall_k))
    exact v0BExWit c2 L.costBound (.var k)
      (.and costNext (.bAll c1 (.add (.var c2) .one) (.neg costCur)))
      (.and ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k))
        (.bAll c1 (.add (.var k) .one) (.neg costCur)))
      ⟨sameArithShapeEnv_closed_substNumVar (L.costForm.substStr 1 L.nextMap) L.cVar c2 k hcNext_closed,
        fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
        fun tc => sameArithShapeEnv_freeVarsIn [] _ _ costCur [c1]
          (sigmaB0FreeVarsIn_substNum L.cVar (.var c1) L.costForm [c1]
            (sigmaB0FreeVarsIn_mono (fun y hy => by
              rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ L.costForm_closed)
            (by simp [numTermFreeVarsIn]))
          fun v hv ρ L' _ => by rcases List.mem_singleton.mp hv with rfl; simp [updateEnv]⟩
      (v0wL_ (.ax (.lt (.var k) L.costBound))) (v0wL_ hpair)
  have htrV := v0Ext_def_substStr_rename L L.nextMap L.nextMap_len 2 jVar
    (by dsimp [jVar]; omega) L.validForm
  have htrC := v0Ext_def_substStr_rename L L.nextMap L.nextMap_len 2 jVar
    (by dsimp [jVar]; omega) L.costForm
  have hval2 : V0ExtProof [def2, .eq (.len 2) L.stateLen, L.validForm, .neg L.localOptForm]
      [sigmaB0RenameStr 1 2 L.validForm] :=
    v0Cut1 (.and (L.validForm.substStr 1 L.nextMap) (.neg allCost)) (v0wL_ hnv_to_ball)
      (v0AndL _ _ (v0Cut1 ((L.validForm.substStr 1 L.nextMap).iff (sigmaB0RenameStr 1 2 L.validForm))
        (v0wL_ htrV) (v0AndL _ _ (.orL _ _ (v0w_ (.negL _ (.ax _))) (v0wL_ (.ax _))))))
  have hcost_ex2 : V0ExtProof [def2, .eq (.len 2) L.stateLen, L.validForm, .neg L.localOptForm]
      [.bEx c2 L.costBound (.and ((sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var c2))
        (.bAll c1 (.add (.var c2) .one) (.neg costCur)))] := by
    refine v0Cut1 (.bEx c2 L.costBound (.and costNext (.bAll c1 (.add (.var c2) .one) (.neg costCur))))
      (v0wL_ hex_neg) ?_
    refine v0BExElim c2 L.costBound (.and costNext (.bAll c1 (.add (.var c2) .one) (.neg costCur)))
      (fun k => .and ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k))
        (.bAll c1 (.add (.var k) .one) (.neg costCur)))
      (fun k _ => ⟨sameArithShapeEnv_closed_substNumVar (L.costForm.substStr 1 L.nextMap) L.cVar c2 k hcNext_closed,
        fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
        fun tc => sameArithShapeEnv_freeVarsIn [] _ _ costCur [c1]
          (sigmaB0FreeVarsIn_substNum L.cVar (.var c1) L.costForm [c1]
            (sigmaB0FreeVarsIn_mono (fun y hy => by
              rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ L.costForm_closed)
            (by simp [numTermFreeVarsIn]))
          fun v hv ρ L' _ => by rcases List.mem_singleton.mp hv with rfl; simp [updateEnv]⟩)
      fun k hk => ?_
    have hk_cx : L.cVar < k := by
      have h1 : (costNext.and (.bAll c1 (.add (.var c2) .one) costCur.neg)).maxVar < k :=
        (Nat.max_lt.mp (Nat.max_lt.mp hk).2).1
      have h2 : (SigmaB0Form.bAll c1 (.add (.var c2) .one) costCur.neg).maxVar < k :=
        (Nat.max_lt.mp h1).2
      dsimp [c1, c2, SigmaB0Form.maxVar, NumTerm.maxVar] at h2
      omega
    have hr2_closed : sigmaB0FreeVarsIn [L.cVar] (sigmaB0RenameStr 1 2 L.costForm) = true := by
      have : ∀ (ψ : SigmaB0Form) (allowed : List Nat),
          sigmaB0FreeVarsIn allowed ψ = true → sigmaB0FreeVarsIn allowed (sigmaB0RenameStr 1 2 ψ) = true := by
        intro ψ; induction ψ with
        | eq a b | le a b | lt a b =>
            intro allowed h; simp only [sigmaB0RenameStr, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
            rw [numTermRenameStr_eq_substStrLen, numTermRenameStr_eq_substStrLen]
            exact ⟨numTermFreeVarsIn_substStrLen 1 (.len 2) rfl a allowed h.1,
              numTermFreeVarsIn_substStrLen 1 (.len 2) rfl b allowed h.2⟩
        | mem t X =>
            intro allowed h; simp only [sigmaB0RenameStr, sigmaB0FreeVarsIn] at h ⊢
            rw [numTermRenameStr_eq_substStrLen]; exact numTermFreeVarsIn_substStrLen 1 (.len 2) rfl t allowed h
        | const _ => intro _ h; exact h
        | neg ψ ih => intro allowed h; exact ih allowed h
        | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 =>
            intro allowed h; simp only [sigmaB0RenameStr, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
            exact ⟨ih1 allowed h.1, ih2 allowed h.2⟩
        | bAll x b ψ ih | bEx x b ψ ih =>
            intro allowed h; simp only [sigmaB0RenameStr, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
            rw [numTermRenameStr_eq_substStrLen]
            exact ⟨numTermFreeVarsIn_substStrLen 1 (.len 2) rfl b allowed h.1, ih (x :: allowed) h.2⟩
      exact this L.costForm [L.cVar] L.costForm_closed
    have hswap_c : V0ExtProof [def2, .eq (.len 2) L.stateLen,
          (L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var k)]
        [(sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var k)] := by
      have hcomm := (v0Ext_substStr_substNumVar_iff 1 L.nextMap
        (L.nextMap_len ▸ L.stateLen_closed) L.nextMap_closed L.cVar k hk_cx L.costForm).1
      have htrCk := v0Ext_def_substStr_rename L L.nextMap L.nextMap_len 2 jVar
        (by dsimp [jVar]; omega) (L.costForm.substNum L.cVar (.var k))
      have hrw : sigmaB0RenameStr 1 2 (L.costForm.substNum L.cVar (.var k)) =
          (sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var k) := by
        rw [sigmaB0RenameStr_substNum]; rfl
      rw [hrw] at htrCk
      exact v0Cut1 ((L.costForm.substNum L.cVar (.var k)).substStr 1 L.nextMap) (v0wL_ hcomm)
        (v0Cut1 (((L.costForm.substNum L.cVar (.var k)).substStr 1 L.nextMap).iff
            ((sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var k)))
          (v0wL_ htrCk) (v0AndL _ _ (.orL _ _ (v0w_ (.negL _ (.ax _))) (v0wL_ (.ax _)))))
    exact v0BExWit c2 L.costBound (.var k)
      (.and ((sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var c2))
        (.bAll c1 (.add (.var c2) .one) (.neg costCur)))
      (.and ((sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var k))
        (.bAll c1 (.add (.var k) .one) (.neg costCur)))
      ⟨sameArithShapeEnv_closed_substNumVar (sigmaB0RenameStr 1 2 L.costForm) L.cVar c2 k hr2_closed,
        fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
        fun tc => sameArithShapeEnv_freeVarsIn [] _ _ costCur [c1]
          (sigmaB0FreeVarsIn_substNum L.cVar (.var c1) L.costForm [c1]
            (sigmaB0FreeVarsIn_mono (fun y hy => by
              rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ L.costForm_closed)
            (by simp [numTermFreeVarsIn]))
          fun v hv ρ L' _ => by rcases List.mem_singleton.mp hv with rfl; simp [updateEnv]⟩
      (v0wL_ (.ax (.lt (.var k) L.costBound)))
      (v0SwapL _ _ (v0AndL _ _ (.andR _ _ (v0wL_ hswap_c)
        (v0wL_ (.ax (.bAll c1 (.add (.var k) .one) (.neg costCur)))))))
  exact .andR _ _ hval2 hcost_ex2

/-! ### `V¹ ⊢ LOCAL-SEARCH` by `Σ^B_1`-induction on the cost potential -/

private theorem sigmaB0FreeVarsIn_renameStr (Y Z : Nat) :
    ∀ (ψ : SigmaB0Form) (allowed : List Nat),
      sigmaB0FreeVarsIn allowed ψ = true → sigmaB0FreeVarsIn allowed (sigmaB0RenameStr Y Z ψ) = true := by
  intro ψ; induction ψ with
  | eq a b | le a b | lt a b =>
      intro allowed h; simp only [sigmaB0RenameStr, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      rw [numTermRenameStr_eq_substStrLen, numTermRenameStr_eq_substStrLen]
      exact ⟨numTermFreeVarsIn_substStrLen Y (.len Z) rfl a allowed h.1,
        numTermFreeVarsIn_substStrLen Y (.len Z) rfl b allowed h.2⟩
  | mem t X =>
      intro allowed h; simp only [sigmaB0RenameStr, sigmaB0FreeVarsIn] at h ⊢
      rw [numTermRenameStr_eq_substStrLen]; exact numTermFreeVarsIn_substStrLen Y (.len Z) rfl t allowed h
  | const _ => intro _ h; exact h
  | neg ψ ih => intro allowed h; exact ih allowed h
  | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 =>
      intro allowed h; simp only [sigmaB0RenameStr, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 allowed h.1, ih2 allowed h.2⟩
  | bAll x b ψ ih | bEx x b ψ ih =>
      intro allowed h; simp only [sigmaB0RenameStr, sigmaB0FreeVarsIn, Bool.and_eq_true] at h ⊢
      rw [numTermRenameStr_eq_substStrLen]
      exact ⟨numTermFreeVarsIn_substStrLen Y (.len Z) rfl b allowed h.1, ih (x :: allowed) h.2⟩

private theorem numTerm_hasStrVar_substStrLen_self (Y : Nat) (lenT : NumTerm)
    (hl : lenT.hasStrVar Y = false) : ∀ t : NumTerm, (t.substStrLen Y lenT).hasStrVar Y = false
  | .var _ | .zero | .one => rfl
  | .len X => by
      dsimp only [NumTerm.substStrLen]; split_ifs with h
      · exact hl
      · simp [NumTerm.hasStrVar, h]
  | .add a b | .mul a b => by
      simp only [NumTerm.substStrLen, NumTerm.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_substStrLen_self Y lenT hl a, numTerm_hasStrVar_substStrLen_self Y lenT hl b⟩

private theorem sigmaB0_hasStrVar_substStrRaw_self (Y : Nat) (F : SigmaB0StrDef)
    (hl : F.lenTerm.hasStrVar Y = false) (hb : F.bitForm.hasStrVar Y = false) :
    ∀ φ : SigmaB0Form, (φ.substStrRaw Y F).hasStrVar Y = false
  | .eq a b | .le a b | .lt a b => by
      simp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_substStrLen_self Y _ hl a, numTerm_hasStrVar_substStrLen_self Y _ hl b⟩
  | .mem t X => by
      dsimp only [SigmaB0Form.substStrRaw]; split_ifs with h
      · simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
        exact ⟨⟨numTerm_hasStrVar_substStrLen_self Y _ hl t, hl⟩,
          sigmaB0_hasStrVar_substNum Y F.bitVar _ (numTerm_hasStrVar_substStrLen_self Y _ hl t) F.bitForm hb⟩
      · simp [SigmaB0Form.hasStrVar, numTerm_hasStrVar_substStrLen_self Y _ hl t, h]
  | .const _ => rfl
  | .neg φ => sigmaB0_hasStrVar_substStrRaw_self Y F hl hb φ
  | .and φ ψ | .or φ ψ => by
      simp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨sigmaB0_hasStrVar_substStrRaw_self Y F hl hb φ, sigmaB0_hasStrVar_substStrRaw_self Y F hl hb ψ⟩
  | .bAll _ b φ | .bEx _ b φ => by
      simp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_hasStrVar_substStrLen_self Y _ hl b, sigmaB0_hasStrVar_substStrRaw_self Y F hl hb φ⟩

private theorem LocalSearchAC0Instance.exactLenVer_closed (L : LocalSearchAC0Instance) :
    sigmaB0FreeVarsIn [] L.exactLenVer = true := by
  have hv := L.validForm_closed
  have hi := sigmaB0FreeVarsIn_substStr 1 L.initMap (L.initMap_len ▸ L.stateLen_closed)
    L.initMap_closed L.validForm [] hv
  have hn := sigmaB0FreeVarsIn_substStr 1 L.nextMap (L.nextMap_len ▸ L.stateLen_closed)
    L.nextMap_closed L.validForm [] hv
  have hc := sigmaB0FreeVarsIn_substStr 1 L.nextMap (L.nextMap_len ▸ L.stateLen_closed)
    L.nextMap_closed L.costForm [L.cVar] L.costForm_closed
  have hc2 := sigmaB0FreeVarsIn_substNum L.cVar (.var (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1))
    (L.costForm.substStr 1 L.nextMap) [max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1]
    (sigmaB0FreeVarsIn_mono (fun y hy => by
      rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ hc)
    (by simp [numTermFreeVarsIn])
  have hc1 := sigmaB0FreeVarsIn_substNum L.cVar
    (.var (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1)) L.costForm
    [max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1,
      max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1]
    (sigmaB0FreeVarsIn_mono (fun y hy => by
      rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ L.costForm_closed)
    (by simp [numTermFreeVarsIn])
  simp only [LocalSearchAC0Instance.exactLenVer, LocalSearchAC0Instance.localOptForm, SigmaB0Form.imp,
    sigmaB0FreeVarsIn, Bool.and_eq_true, numTermFreeVarsIn, Bool.true_and, Bool.and_true]
  exact ⟨L.stateLen_closed, hi, hv, hn, L.costBound_closed, hc2, by simp, hc1⟩

private theorem sameArithShapeEnv_substNum_self (ψ : SigmaB0Form) (y : Nat) (s : NumTerm) :
    SameArithShapeEnv [] (updateEnv NumTerm.var y s) NumTerm.var ψ (ψ.substNum y s) :=
  sameArithShapeEnv_symm_pub (sameArithShapeEnv_substNum_left y s ψ ψ (updateEnv NumTerm.var y s)
    (sameArithShapeEnv_self [] ψ _ _ fun _ _ _ _ _ => rfl))

/-- Cost-potential invariant `ev ∨ (vf ∧ ∃ c ≤ cb, c + k ≤ cb ∧ (cf(c) ∨ c = cb))` used for `V¹ ⊢ LOCAL-SEARCH`. -/
private def potGen (ev vf cf : SigmaB0Form) (cb : NumTerm) (cVar cNew : Nat) (k : NumTerm) : SigmaB0Form :=
  .or ev (.and vf (.bEx cNew (.add cb .one)
    (.and (.le (.add (.var cNew) k) cb) (.or (cf.substNum cVar (.var cNew)) (.eq (.var cNew) cb)))))

private theorem potGen_hasStrVar (Y : Nat) (ev vf cf : SigmaB0Form) (cb : NumTerm) (cVar cNew : Nat)
    (k : NumTerm) (hev : ev.hasStrVar Y = false) (hvf : vf.hasStrVar Y = false) (hcf : cf.hasStrVar Y = false)
    (hcb : cb.hasStrVar Y = false) (hk : k.hasStrVar Y = false) :
    (potGen ev vf cf cb cVar cNew k).hasStrVar Y = false := by
  simp [potGen, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hev, hvf, hcb, hk,
    sigmaB0_hasStrVar_substNum Y cVar (.var cNew) rfl cf hcf]

private theorem renameStr_potGen (Y Z : Nat) (ev vf cf : SigmaB0Form) (cb : NumTerm) (cVar cNew : Nat)
    (k : NumTerm) (hcb : cb.hasStrVar Y = false) (hk : k.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (potGen ev vf cf cb cVar cNew k) =
      potGen (sigmaB0RenameStr Y Z ev) (sigmaB0RenameStr Y Z vf) (sigmaB0RenameStr Y Z cf) cb cVar cNew k := by
  simp only [potGen, sigmaB0RenameStr, numTermRenameStr, sigmaB0RenameStr_substNum,
    numTermRenameStr_unused Y Z cb hcb, numTermRenameStr_unused Y Z k hk]

private theorem sameArithShapeEnv_potGen (ev vf cf : SigmaB0Form) (cb : NumTerm) (cVar cNew kVar : Nat)
    (hev : sigmaB0FreeVarsIn [] ev = true) (hvf : sigmaB0FreeVarsIn [] vf = true)
    (hcf : sigmaB0FreeVarsIn [cVar] cf = true) (hcb : numTermFreeVarsIn [] cb = true)
    (hk : kVar < cNew) (t : NumTerm) (ht : t.maxVar < cNew) :
    SameArithShapeEnv [] (updateEnv NumTerm.var kVar t) NumTerm.var
      (potGen ev vf cf cb cVar cNew (.var kVar)) (potGen ev vf cf cb cVar cNew t) := by
  have hcbE : ∀ s₁ s₂ : Nat → NumTerm, ∀ ρ L, satArithList [] ρ L → evalSub s₁ ρ L cb = evalSub s₂ ρ L cb :=
    fun s₁ s₂ => evalSub_freeVarsIn_congr (A := []) s₁ s₂ cb [] hcb (fun _ h => by cases h)
  refine ⟨sameArithShapeEnv_freeVarsIn [] _ _ ev [] hev (fun _ h => by cases h),
    sameArithShapeEnv_freeVarsIn [] _ _ vf [] hvf (fun _ h => by cases h),
    evalSub_freeVarsIn_congr (A := []) _ _ (.add cb .one) [] (by simp [numTermFreeVarsIn, hcb])
      (fun _ h => by cases h), fun tc => ⟨evalSub_le_iff _ _ cb cb _ _ (fun ρ L' _ => ?_) (hcbE _ _),
    sameArithShapeEnv_freeVarsIn [] _ _ (cf.substNum cVar (.var cNew)) [cNew]
      (sigmaB0FreeVarsIn_substNum cVar (.var cNew) cf [cNew]
        (sigmaB0FreeVarsIn_mono (fun y hy => by
          rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ hcf)
        (by simp [numTermFreeVarsIn]))
      (fun v hv ρ L' _ => by rcases List.mem_singleton.mp hv with rfl; simp),
    evalSub_eq_iff _ _ cb cb _ _ (fun ρ L' _ => by simp [evalSub]) (hcbE _ _)⟩⟩
  dsimp only [evalSub]
  simp only [NumTerm.evalLen, updateEnv_same]
  rw [show updateEnv (updateEnv NumTerm.var kVar t) cNew tc kVar = t by
    simp [updateEnv, Nat.ne_of_lt hk]]
  congr 1
  exact evalLen_congr_upto _ _ L' t fun w hw => by
    simp [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hw ht)]

/-- Fresh-variable base `max(...) + 1` for the `V¹ ⊢ LOCAL-SEARCH` derivation. -/
private def lsK (L : LocalSearchAC0Instance) : Nat :=
  max L.stateLen.maxVar (max L.costBound.maxVar (max L.exactLenVer.maxVar
    (max L.validForm.maxVar (max L.costForm.maxVar (max L.cVar
      (max L.initMap.maxVar L.nextMap.maxVar)))))) + 1

/-- Abbreviation for the cost-potential invariant of `L : LocalSearchAC0Instance`. -/
private abbrev potL (L : LocalSearchAC0Instance) (k : NumTerm) : SigmaB0Form :=
  potGen L.exactLenVer L.validForm L.costForm L.costBound L.cVar (lsK L + 3) k

/-- Abbreviation for the `AC⁰` comprehension definition of string `Z` from `F` (length `L.stateLen`). -/
private abbrev lsDef (L : LocalSearchAC0Instance) (F : SigmaB0StrDef) (Z : Nat) : SigmaB0Form :=
  .bAll (lsK L + 1) L.stateLen (.iff (.mem (.var (lsK L + 1)) Z) (F.bitForm.substNum F.bitVar (.var (lsK L + 1))))

private def v0Ext_potStep (L : LocalSearchAC0Instance) :
    V0ExtProof [potL L (.var (lsK L + 2)), lsDef L L.nextMap 2, .eq (.len 2) L.stateLen,
        .eq (.len 1) L.stateLen]
      [potL L (.add (.var (lsK L + 2)) .one),
        potGen (sigmaB0RenameStr 1 2 L.exactLenVer) (sigmaB0RenameStr 1 2 L.validForm)
          (sigmaB0RenameStr 1 2 L.costForm) L.costBound L.cVar (lsK L + 3) (.add (.var (lsK L + 2)) .one)] := by
  have hK : max L.stateLen.maxVar (max L.costBound.maxVar (max L.exactLenVer.maxVar
      (max L.validForm.maxVar (max L.costForm.maxVar (max L.cVar
        (max L.initMap.maxVar L.nextMap.maxVar)))))) < lsK L := Nat.lt_succ_self _
  have hst := v0Ext_stepNext_from_neg_localOpt L (lsK L) hK
  have hcx : lsK L + 2 ≠ lsK L + 3 := by omega
  have hr2 : sigmaB0FreeVarsIn [L.cVar] (sigmaB0RenameStr 1 2 L.costForm) = true :=
    sigmaB0FreeVarsIn_renameStr 1 2 _ _ L.costForm_closed
  have hcbE : ∀ s₁ s₂ : Nat → NumTerm, ∀ ρ L', satArithList [] ρ L' →
      evalSub s₁ ρ L' L.costBound = evalSub s₂ ρ L' L.costBound :=
    fun s₁ s₂ => evalSub_freeVarsIn_congr (A := []) s₁ s₂ _ [] L.costBound_closed (fun _ h => by cases h)
  have hcc : sigmaB0FreeVarsIn [max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1]
      (L.costForm.substNum L.cVar (.var (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1))) =
        true :=
    sigmaB0FreeVarsIn_substNum L.cVar _ L.costForm _ (sigmaB0FreeVarsIn_mono (fun y hy => by
      rcases List.mem_singleton.mp hy with rfl; exact List.mem_cons_self) _ L.costForm_closed)
      (by simp [numTermFreeVarsIn])
  dsimp only [potL, potGen]
  refine .orL _ _ (.orR₁ _ _ (v0w_ (.ax L.exactLenVer))) (v0AndL _ _ ?_)
  refine v0CaseSplit L.localOptForm ?_ ?_
  · refine .orR₁ _ _ ?_
    dsimp only [LocalSearchAC0Instance.exactLenVer]
    exact .andR _ _ (v0w_ (.ax (.eq (.len 1) L.stateLen))) (.orR₂ _ _ (v0w_ (.ax L.localOptForm)))
  refine v0Cut1 _ (v0wL_ hst) (v0AndL _ _ ?_)
  refine v0SwapR _ _ (.orR₂ _ _ (.andR _ _ (v0w_ (.ax (sigmaB0RenameStr 1 2 L.validForm))) ?_))
  refine v0SwapL _ _ (v0BExElim _ L.costBound _
    (fun k => .and ((sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var k))
      (.bAll (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1) (.add (.var k) .one)
        (.neg (L.costForm.substNum L.cVar
          (.var (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1))))))
    (fun k _ => ⟨sameArithShapeEnv_closed_substNumVar _ L.cVar _ k hr2,
      fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
      fun tc => sameArithShapeEnv_freeVarsIn [] _ _ _ _ hcc
        fun v hv ρ L' _ => by rcases List.mem_singleton.mp hv with rfl; simp [updateEnv]⟩)
    fun k _ => ?_)
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0Cut1 (.bEx (lsK L + 3) (.add L.costBound .one)
    (.and (.le (.add (.var (lsK L + 3)) (.var (lsK L + 2))) L.costBound)
      (.or (L.costForm.substNum L.cVar (.var (lsK L + 3))) (.eq (.var (lsK L + 3)) L.costBound))))
    (v0wL_ (.ax _)) ?_
  refine v0BExElim _ _ _
    (fun m => .and (.le (.add (.var m) (.var (lsK L + 2))) L.costBound)
      (.or (L.costForm.substNum L.cVar (.var m)) (.eq (.var m) L.costBound)))
    (fun m _ => ⟨evalSub_le_iff _ _ _ _ _ _ (fun ρ L' _ => by simp [evalSub, updateEnv]) (hcbE _ _),
      sameArithShapeEnv_closed_substNumVar _ L.cVar _ m L.costForm_closed,
      evalSub_eq_iff _ _ _ _ _ _ (fun ρ L' _ => by simp [evalSub]) (hcbE _ _)⟩)
    fun m _ => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0BExWit _ _ (.var k) _
    (.and (.le (.add (.var k) (.add (.var (lsK L + 2)) .one)) L.costBound)
      (.or ((sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var k)) (.eq (.var k) L.costBound)))
    ⟨evalSub_le_iff _ _ _ _ _ _ (fun ρ L' _ => by simp [evalSub, updateEnv]) (hcbE _ _),
      sameArithShapeEnv_closed_substNumVar _ L.cVar _ k hr2,
      evalSub_eq_iff _ _ _ _ _ _ (fun ρ L' _ => by simp [evalSub]) (hcbE _ _)⟩
    (v0w_ (V0ExtProof.basicArith (Γ := [.lt (.var k) L.costBound])
      (Δ := [.lt (.var k) (.add L.costBound .one)])
      (fun φ hφ => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl <;> rfl)
      fun ρ L' h => ⟨_, List.mem_cons_self, by
        have h1 := of_decide_eq_true (h _ List.mem_cons_self)
        refine decide_eq_true ?_
        simp only [NumTerm.evalLen] at h1 ⊢; omega⟩))
    (.andR _ _ ?_ (.orR₁ _ _ (v0w_ (.ax ((sigmaB0RenameStr 1 2 L.costForm).substNum L.cVar (.var k))))))
  refine v0SwapL _ _ (.orL _ _ ?_ ?_)
  · refine v0Cut1 (.bAll (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1) (.add (.var k) .one)
        (.neg (L.costForm.substNum L.cVar
          (.var (max L.cVar (max L.costBound.maxVar L.costForm.maxVar) + 1 + 1))))) (v0wL_ (.ax _)) ?_
    refine v0BAllUse _ _ (.var m) _ (.neg (L.costForm.substNum L.cVar (.var m)))
      (sameArithShapeEnv_closed_substNumVar _ L.cVar _ m L.costForm_closed) ?_
      (.negL _ (v0w_ (.ax (L.costForm.substNum L.cVar (.var m)))))
    exact v0w_ (V0ExtProof.basicArith (Γ := [.le (.add (.var m) (.var (lsK L + 2))) L.costBound])
      (Δ := [.lt (.var m) (.add (.var k) .one), .le (.add (.var k) (.add (.var (lsK L + 2)) .one)) L.costBound])
      (fun φ hφ => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl <;> rfl)
      fun ρ L' h => by
        have h1 := of_decide_eq_true (h _ List.mem_cons_self)
        simp only [NumTerm.evalLen] at h1
        by_cases hc : ρ m < ρ k + 1
        · exact ⟨_, List.mem_cons_self, decide_eq_true (by simp only [NumTerm.evalLen]; omega)⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
            decide_eq_true (by simp only [NumTerm.evalLen]; omega)⟩)
  · exact v0w_ (V0ExtProof.basicArith (Γ := [.eq (.var m) L.costBound,
        .le (.add (.var m) (.var (lsK L + 2))) L.costBound, .lt (.var k) L.costBound])
      (Δ := [.le (.add (.var k) (.add (.var (lsK L + 2)) .one)) L.costBound])
      (fun φ hφ => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl | rfl <;> rfl)
      fun ρ L' h => ⟨_, List.mem_cons_self, by
        have h1 := of_decide_eq_true (h _ List.mem_cons_self)
        have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have h3 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        refine decide_eq_true ?_
        simp only [NumTerm.evalLen] at h1 h2 h3 ⊢; omega⟩)

/-- **`V¹ ⊢ LOCAL-SEARCH` (exact-length form):** for every `L : LocalSearchAC0Instance`, the theory `V¹`
proves `∃ Y (|Y| = L.stateLen), L.exactLenVer(Y)`, by `Σ^B_1`-induction on the potential `c + i ≤ costBound`
(Kołodziejczyk–Nguyen–Thapen, *Ann. Pure Appl. Logic* 162(6):419–445, 2011). -/
def v1_proves_localSearch_exact (L : LocalSearchAC0Instance) :
    V1Proof [] [] [.bExStr 1 L.stateLen L.exactLenVer] := by
  have hK : max L.stateLen.maxVar (max L.costBound.maxVar (max L.exactLenVer.maxVar
      (max L.validForm.maxVar (max L.costForm.maxVar (max L.cVar
        (max L.initMap.maxVar L.nextMap.maxVar)))))) < lsK L := Nat.lt_succ_self _
  have hsl : ∀ Y, 0 < Y → L.stateLen.hasStrVar Y = false := fun Y hY =>
    numTerm_hasStrVar_of_gt _ (by rw [L.stateLen_str0]; exact hY)
  have hcb : ∀ Y, 0 < Y → L.costBound.hasStrVar Y = false := fun Y hY =>
    numTerm_hasStrVar_of_gt _ (by rw [L.costBound_str0]; exact hY)
  have hbnd : ∀ Y, 0 < Y → (NumTerm.add L.costBound .one).hasStrVar Y = false := fun Y hY => by
    simp [NumTerm.hasStrVar, hcb Y hY]
  have hev : ∀ Y, 1 < Y → L.exactLenVer.hasStrVar Y = false := fun Y hY =>
    sigmaB0_hasStrVar_of_gt _ (Nat.lt_of_le_of_lt L.exactLenVer_str01 hY)
  have hvf : ∀ Y, 1 < Y → L.validForm.hasStrVar Y = false := fun Y hY =>
    sigmaB0_hasStrVar_of_gt _ (Nat.lt_of_le_of_lt L.validForm_str01 hY)
  have hcf : ∀ Y, 1 < Y → L.costForm.hasStrVar Y = false := fun Y hY =>
    sigmaB0_hasStrVar_of_gt _ (Nat.lt_of_le_of_lt L.costForm_str01 hY)
  have hφ : ∀ Y, 1 < Y → ∀ t : NumTerm, t.hasStrVar Y = false →
      ((potL L (.var (lsK L + 2))).substNum (lsK L + 2) t).hasStrVar Y = false := fun Y hY t ht =>
    sigmaB0_hasStrVar_substNum Y _ t ht _
      (potGen_hasStrVar Y _ _ _ _ _ _ _ (hev Y hY) (hvf Y hY) (hcf Y hY) (hcb Y (by omega)) rfl)
  have hbndc : numTermFreeVarsIn [] (NumTerm.add L.costBound .one) = true := by
    simp [numTermFreeVarsIn, L.costBound_closed]
  have hshape : ∀ (ev vf cf : SigmaB0Form), sigmaB0FreeVarsIn [] ev = true → sigmaB0FreeVarsIn [] vf = true →
      sigmaB0FreeVarsIn [L.cVar] cf = true → ∀ t : NumTerm, t.maxVar < lsK L + 3 →
      SameArithShapeEnv [] (updateEnv NumTerm.var (lsK L + 2) t) NumTerm.var
        (potGen ev vf cf L.costBound L.cVar (lsK L + 3) (.var (lsK L + 2)))
        (potGen ev vf cf L.costBound L.cVar (lsK L + 3) t) := fun ev vf cf h1 h2 h3 t ht =>
    sameArithShapeEnv_potGen ev vf cf L.costBound L.cVar (lsK L + 3) (lsK L + 2) h1 h2 h3
      L.costBound_closed (by omega) t ht
  have hren : ∀ Z t, 1 < Z → t.hasStrVar 1 = false →
      sigmaB0RenameStr 1 Z ((potL L (.var (lsK L + 2))).substNum (lsK L + 2) t) =
        (potGen (sigmaB0RenameStr 1 Z L.exactLenVer) (sigmaB0RenameStr 1 Z L.validForm)
          (sigmaB0RenameStr 1 Z L.costForm) L.costBound L.cVar (lsK L + 3) (.var (lsK L + 2))).substNum
          (lsK L + 2) t := fun Z t _ ht => by
    rw [sigmaB0RenameStr_substNum, numTermRenameStr_unused 1 Z t ht, renameStr_potGen 1 Z _ _ _ _ _ _ _
      (hcb 1 (by omega)) rfl]
  have hshapeR : ∀ Z t, t.maxVar < lsK L + 3 → SameArithShapeEnv [] (updateEnv NumTerm.var (lsK L + 2) t)
      NumTerm.var (potGen (sigmaB0RenameStr 1 Z L.exactLenVer) (sigmaB0RenameStr 1 Z L.validForm)
          (sigmaB0RenameStr 1 Z L.costForm) L.costBound L.cVar (lsK L + 3) (.var (lsK L + 2)))
        (potGen (sigmaB0RenameStr 1 Z L.exactLenVer) (sigmaB0RenameStr 1 Z L.validForm)
          (sigmaB0RenameStr 1 Z L.costForm) L.costBound L.cVar (lsK L + 3) t) := fun Z t ht =>
    hshape _ _ _ (sigmaB0FreeVarsIn_renameStr 1 Z _ _ L.exactLenVer_closed)
      (sigmaB0FreeVarsIn_renameStr 1 Z _ _ L.validForm_closed)
      (sigmaB0FreeVarsIn_renameStr 1 Z _ _ L.costForm_closed) t ht
  have hbndmv : (NumTerm.add L.costBound .one).maxVar < lsK L + 3 := by
    dsimp only [NumTerm.maxVar]; omega
  have hψ : ∀ (F : SigmaB0StrDef), strDefMaxStrVar F ≤ 1 → ∀ Y, 1 < Y →
      (F.bitForm.substNum F.bitVar (.var (lsK L + 1))).hasStrVar Y = false := fun F hF Y hY =>
    sigmaB0_hasStrVar_substNum Y _ _ rfl _ (sigmaB0_hasStrVar_of_gt _ (by
      unfold strDefMaxStrVar at hF; omega))
  -- Base case `i = 0`: comprehension `3 := init(x)`.
  have hbase : V1Proof [] [] [.bExStr 1 L.stateLen ((potL L (.var (lsK L + 2))).substNum (lsK L + 2) .zero)] := by
    have hψI1 : (L.initMap.bitForm.substNum L.initMap.bitVar (.var (lsK L + 1))).hasStrVar 1 = false :=
      sigmaB0_hasStrVar_substNum 1 _ _ rfl _ (sigmaB0_hasStrVar_of_gt _ (by
        have := L.initMap_str0; unfold strDefMaxStrVar at this; omega))
    refine .cutSigmaB1 1 3 L.stateLen (.bAll (lsK L + 1) L.stateLen (.iff (.mem (.var (lsK L + 1)) 1)
        (L.initMap.bitForm.substNum L.initMap.bitVar (.var (lsK L + 1)))))
      (fun _ h => by cases h) (hsl 3 (by omega)) (fun _ h => by cases h)
      (fun δ hδ => by
        rcases List.mem_singleton.mp hδ with rfl
        simp [SigmaB1Form.hasStrVar, hsl 3 (by omega), hφ 3 (by omega) .zero rfl])
      (Or.inr (by simp [SigmaB0Form.hasStrVar, SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.hasStrVar,
        hsl 3 (by omega), hψ L.initMap (by have := L.initMap_str0; omega) 3 (by omega)]))
      (.comp 1 L.stateLen _ (lsK L + 1) (by omega) (hsl 1 (by omega)) hψI1) ?_
    have hd : sigmaB0RenameStr 1 3 (.bAll (lsK L + 1) L.stateLen (.iff (.mem (.var (lsK L + 1)) 1)
        (L.initMap.bitForm.substNum L.initMap.bitVar (.var (lsK L + 1))))) = lsDef L L.initMap 3 := by
      simp only [lsDef, sigmaB0RenameStr, numTermRenameStr, SigmaB0Form.iff, SigmaB0Form.imp, ↓reduceIte,
        numTermRenameStr_unused 1 3 _ (hsl 1 (by omega)), sigmaB0RenameStr_unused 1 3 _ hψI1]
    rw [hd]
    refine .cutSigmaB0 (.eq (.len 3) L.stateLen) (.lenAx 3 L.stateLen List.mem_cons_self) ?_
    refine .exStrRename 1 3 L.stateLen _ List.mem_cons_self ?_
    rw [hren 3 .zero (by omega) rfl]
    refine .ofV0Ext (Δ := [_]) (v0Cut1 (potGen (sigmaB0RenameStr 1 3 L.exactLenVer)
      (sigmaB0RenameStr 1 3 L.validForm) (sigmaB0RenameStr 1 3 L.costForm) L.costBound L.cVar (lsK L + 3) .zero)
      ?_ (v0wL_ (v0SubstShape (lsK L + 2) .zero _ _
      (hshapeR 3 .zero (by dsimp only [NumTerm.maxVar]; omega))).2))
    have hiff := v0Ext_def_substStr_rename L L.initMap L.initMap_len 3 (lsK L + 1) (by omega) L.validForm
    have hinit1 : (L.validForm.substStr 1 L.initMap).hasStrVar 1 = false := by
      dsimp only [SigmaB0Form.substStr]
      exact sigmaB0_hasStrVar_substStrRaw_self 1 L.initMap (by rw [L.initMap_len]; exact hsl 1 (by omega))
        (sigmaB0_hasStrVar_of_gt _ (by have := L.initMap_str0; unfold strDefMaxStrVar at this; omega)) _
    have hev13 : sigmaB0RenameStr 1 3 L.exactLenVer = .and (.eq (.len 3) L.stateLen)
        (.or (.neg (L.validForm.substStr 1 L.initMap)) (sigmaB0RenameStr 1 3 L.localOptForm)) := by
      simp only [LocalSearchAC0Instance.exactLenVer, sigmaB0RenameStr, numTermRenameStr, ↓reduceIte,
        numTermRenameStr_unused 1 3 _ (hsl 1 (by omega)), sigmaB0RenameStr_unused 1 3 _ hinit1]
    dsimp only [potGen]
    refine v0CaseSplit (sigmaB0RenameStr 1 3 L.validForm) ?_ ?_
    · refine .orR₂ _ _ (.andR _ _ (v0w_ (.ax (sigmaB0RenameStr 1 3 L.validForm))) ?_)
      refine v0BExWit _ _ L.costBound _
        (.and (.le (.add L.costBound .zero) L.costBound)
          (.or (((sigmaB0RenameStr 1 3 L.costForm).substNum L.cVar (.var (lsK L + 3))).substNum
            (lsK L + 3) L.costBound) (.eq L.costBound L.costBound)))
        ⟨evalSub_le_iff _ _ _ _ _ _ (fun ρ L' _ => by
            simp only [evalSub, NumTerm.evalLen, updateEnv_same])
          (fun ρ L' _ => evalSub_freeVarsIn_congr (A := []) _ _ _ [] L.costBound_closed
            (fun _ h => by cases h) ρ L' (fun _ h => by cases h)),
          sameArithShapeEnv_substNum_self _ _ _,
          evalSub_eq_iff _ _ _ _ _ _ (fun ρ L' _ => by
            simp only [evalSub, NumTerm.evalLen, updateEnv_same])
          (fun ρ L' _ => evalSub_freeVarsIn_congr (A := []) _ _ _ [] L.costBound_closed
            (fun _ h => by cases h) ρ L' (fun _ h => by cases h))⟩
        (v0w_ (V0ExtProof.basicArith (Γ := []) (Δ := [.lt L.costBound (.add L.costBound .one)])
          (fun φ hφ => by
            simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hφ; subst hφ; rfl)
          fun ρ L' _ => ⟨_, List.mem_cons_self, decide_eq_true (by simp only [NumTerm.evalLen]; omega)⟩))
        (.andR _ _ (v0w_ (V0ExtProof.basicArith (Γ := []) (Δ := [.le (.add L.costBound .zero) L.costBound])
          (fun φ hφ => by
            simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hφ; subst hφ; rfl)
          fun ρ L' _ => ⟨_, List.mem_cons_self, decide_eq_true (by simp only [NumTerm.evalLen]; omega)⟩))
          (.orR₂ _ _ (v0w_ (V0ExtProof.basicArith (Γ := []) (Δ := [.eq L.costBound L.costBound])
          (fun φ hφ => by
            simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hφ; subst hφ; rfl)
          fun ρ L' _ => ⟨_, List.mem_cons_self, decide_eq_true rfl⟩))))
    · refine .orR₁ _ _ ?_
      rw [hev13]
      refine .andR _ _ (v0w_ (.ax (.eq (.len 3) L.stateLen))) (.orR₁ _ _ (.negR _ ?_))
      exact v0Cut1 _ (v0wL_ hiff) (v0w_ (buildV0ExtTT
        (v0EnvOf [L.validForm.substStr 1 L.initMap, sigmaB0RenameStr 1 3 L.validForm]) 2
        [.iff (.atom 0) (.atom 1), .atom 0, .neg (.atom 1)] [] rfl))
  -- Induction step `i → i + 1`: comprehension `2 := next(1)`.
  have hstep : V1Proof [(1, L.stateLen)]
      [.lt (.var (lsK L + 2)) (.add L.costBound .one), sigmaB0RenameStr 1 1 (potL L (.var (lsK L + 2)))]
      [.bExStr 1 L.stateLen ((potL L (.var (lsK L + 2))).substNum (lsK L + 2) (.add (.var (lsK L + 2)) .one))] := by
    rw [sigmaB0RenameStr_self]
    have hψN2 := hψ L.nextMap L.nextMap_str01 2 (by omega)
    refine .cutSigmaB0 (.eq (.len 1) L.stateLen) (.lenAx 1 L.stateLen List.mem_cons_self) ?_
    refine .cutSigmaB1 2 2 L.stateLen (lsDef L L.nextMap 2)
      (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨(by decide : (1 : Nat) ≠ 2), hsl 2 (by omega)⟩)
      (hsl 2 (by omega))
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl | rfl
        · simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hsl 2 (by omega)]
        · simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hcb 2 (by omega)]
        · exact potGen_hasStrVar 2 _ _ _ _ _ _ _ (hev 2 (by omega)) (hvf 2 (by omega)) (hcf 2 (by omega))
            (hcb 2 (by omega)) rfl)
      (fun δ hδ => by
        rcases List.mem_singleton.mp hδ with rfl
        simp [SigmaB1Form.hasStrVar, hsl 2 (by omega), hφ 2 (by omega) (.add (.var (lsK L + 2)) .one) rfl])
      (Or.inl rfl) (.comp 2 L.stateLen _ (lsK L + 1) (by omega) (hsl 2 (by omega)) hψN2) ?_
    rw [sigmaB0RenameStr_self]
    refine .cutSigmaB0 (.eq (.len 2) L.stateLen) (.lenAx 2 L.stateLen List.mem_cons_self) ?_
    refine .contrR _ (.exStrRename 1 1 L.stateLen _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_)
    rw [sigmaB0RenameStr_self]
    refine .exchR (Δ₁ := []) _ _ (.exStrRename 1 2 L.stateLen _ List.mem_cons_self ?_)
    rw [hren 2 _ (by omega) rfl]
    refine .ofV0Ext (Δ := [_, _]) ?_
    have hP := v0Ext_potStep L
    have hA := (v0SubstShape (lsK L + 2) (.add (.var (lsK L + 2)) .one) _ _
      (hshape _ _ _ L.exactLenVer_closed L.validForm_closed L.costForm_closed _
        (by dsimp only [NumTerm.maxVar]; omega))).2
    have hB := (v0SubstShape (lsK L + 2) (.add (.var (lsK L + 2)) .one) _ _
      (hshapeR 2 _ (by dsimp only [NumTerm.maxVar]; omega))).2
    exact .cut (potL L (.add (.var (lsK L + 2)) .one))
      (.cut (potGen (sigmaB0RenameStr 1 2 L.exactLenVer) (sigmaB0RenameStr 1 2 L.validForm)
          (sigmaB0RenameStr 1 2 L.costForm) L.costBound L.cVar (lsK L + 3) (.add (.var (lsK L + 2)) .one))
        (v0w_ hP) (v0w_ hB)) (v0w_ hA)
  have hind : V1Proof [] [] [.bExStr 1 L.stateLen
      ((potL L (.var (lsK L + 2))).substNum (lsK L + 2) (.add L.costBound .one))] :=
    .indSigmaB1 rfl (lsK L + 2) (.add L.costBound .one) L.stateLen 1 1 (potL L (.var (lsK L + 2)))
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (by dsimp only [NumTerm.maxVar]; omega) (by omega) (fun _ h => by cases h) (hbnd 1 (by omega))
      (hsl 1 (by omega)) (fun _ h => by cases h) (fun _ h => by cases h) (Or.inl rfl) (hbnd 1 (by omega))
      hbase hstep
  -- Final case `i = costBound + 1`: the potential is exhausted, so `exactLenVer` holds.
  refine .cutSigmaB1 1 3 L.stateLen _ (fun _ h => by cases h) (hsl 3 (by omega)) (fun _ h => by cases h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      simp [SigmaB1Form.hasStrVar, hsl 3 (by omega), hev 3 (by omega)])
    (Or.inr (hφ 3 (by omega) _ (hbnd 3 (by omega)))) (soLiftSingleton [] [] _ hind) ?_
  refine .exStrRename 1 3 L.stateLen L.exactLenVer List.mem_cons_self ?_
  rw [hren 3 _ (by omega) (hbnd 1 (by omega))]
  refine .ofV0Ext (Δ := [_]) (v0Cut1 _ (v0wL_ (v0SubstShape (lsK L + 2) _ _ _
    (hshapeR 3 _ hbndmv)).1) ?_)
  dsimp only [potGen]
  refine .orL _ _ (v0w_ (.ax (sigmaB0RenameStr 1 3 L.exactLenVer))) (v0AndL _ _ (v0SwapL _ _ (v0BExElim _ _ _
    (fun m => .and (.le (.add (.var m) (.add L.costBound .one)) L.costBound)
      (.or ((sigmaB0RenameStr 1 3 L.costForm).substNum L.cVar (.var m)) (.eq (.var m) L.costBound)))
    (fun m _ => ⟨evalSub_le_iff _ _ _ _ _ _ (fun ρ L' _ => by
        simp only [evalSub, NumTerm.evalLen, updateEnv_same]
        congr 1; exact evalLen_closed_env_irrel _ hbndc _ _ L')
      (fun ρ L' _ => evalSub_freeVarsIn_congr (A := []) _ _ _ [] L.costBound_closed
        (fun _ h => by cases h) ρ L' (fun _ h => by cases h)),
      sameArithShapeEnv_closed_substNumVar _ L.cVar _ m
        (sigmaB0FreeVarsIn_renameStr 1 3 _ _ L.costForm_closed),
      evalSub_eq_iff _ _ _ _ _ _ (fun ρ L' _ => by simp [evalSub])
        (fun ρ L' _ => evalSub_freeVarsIn_congr (A := []) _ _ _ [] L.costBound_closed
          (fun _ h => by cases h) ρ L' (fun _ h => by cases h))⟩)
    fun m _ => v0SwapL _ _ (v0AndL _ _ (v0w_ (V0ExtProof.basicArith
      (Γ := [.le (.add (.var m) (.add L.costBound .one)) L.costBound]) (Δ := [])
      (fun φ hφ => by
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hφ; subst hφ; rfl)
      fun ρ L' h => absurd (of_decide_eq_true (h _ List.mem_cons_self)) (by
        simp only [NumTerm.evalLen]; omega)))))))

/-- Exact proof translation `SOPlusSearchProof .localSearch ⊆ V1Proof`: every `V⁰ + LOCAL-SEARCH` derivation
is a `V¹` derivation, replacing each `LOCAL-SEARCH` axiom instance by `v1_proves_localSearch_exact`. -/
def soPlusLocalSearch_to_v1 :
    {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} →
    SOPlusSearchProof .localSearch L Γ Δ → V1Proof L Γ Δ
  | _, _, _, .ofV0 π₀ => .ofV0 π₀
  | _, _, _, .ofV0Ext π₀ => .ofV0Ext π₀
  | _, _, _, .lenAx X t hL => .lenAx X t hL
  | _, _, _, .weakLen p π => .weakLen p (soPlusLocalSearch_to_v1 π)
  | _, _, _, .weakL φ π => .weakL φ (soPlusLocalSearch_to_v1 π)
  | _, _, _, .weakR δ π => .weakR δ (soPlusLocalSearch_to_v1 π)
  | _, _, _, .contrL φ π => .contrL φ (soPlusLocalSearch_to_v1 π)
  | _, _, _, .contrR δ π => .contrR δ (soPlusLocalSearch_to_v1 π)
  | _, _, _, .exchL φ ψ π => .exchL φ ψ (soPlusLocalSearch_to_v1 π)
  | _, _, _, .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (soPlusLocalSearch_to_v1 π)
  | _, _, _, .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (soPlusLocalSearch_to_v1 π)
  | _, _, _, .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (soPlusLocalSearch_to_v1 π)
  | _, _, _, .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | _, _, _, .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (soPlusLocalSearch_to_v1 p1) (soPlusLocalSearch_to_v1 p2)
  | _, _, _, .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 p1 p2 =>
      .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 (soPlusLocalSearch_to_v1 p1) (soPlusLocalSearch_to_v1 p2)
  | _, _, _, .localSearchAx _ I => soLiftSingleton _ _ _ (v1_proves_localSearch_exact I)
  | _, _, _, .sodAx hP _ => nomatch hP
  | _, _, _, .eolAx hP _ => nomatch hP

end PNP.KNTSecondOrder

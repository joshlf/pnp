/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFProofComplexityCore
import PNP.AC0ParityLowerBound
import PNP.TC0FregeCore
import PNP.ExtendedAndSubstitutionFregeCore

/-!
# Line-Based QBF Proof Calculi (`C-Frege + ∀-red`), Soundness, & Circuit `∀`-Strategy Extraction

This module formalizes the Beyersdorff–Bonacina–Chew–Janjic (*ITCS 2016* / *JACM 2019*,
`ECCC TR16-005` & `TR16-048`) line-based Quantified Boolean Formula (QBF) proof systems
`C-Frege + ∀-red` over prenex CNFs (`PCNF`), proves unconditional soundness, and establishes
**Theorem 1 (Round-by-Round `C`-Circuit `∀`-Strategy Extraction)** with `100%` computable
constructions:

1. **Line-Based QBF Proof Calculi (`C-Frege + ∀-red`):**
   - `QTC0FregeProof d Φ`: constant-depth (`≤ d`) Gentzen threshold-gate `TC⁰`-Frege (`PKT`)
     extended with the sound universal-reduction rule `∀-red` substituting a Boolean constant
     `b ∈ {false, true}` for an innermost-permitted universal variable `u`.
   - `QAC0FregeProof d Φ`: constant-depth (`≤ d`) threshold-free (`hasNoThreshold = true`)
     `AC⁰`-Frege + `∀-red` restriction of `QTC0FregeProof d Φ`.
   - `QEFProof Φ` and `QFregeProof Φ`: unrestricted `PForm` Hilbert `Frege + ∀-red` and Extended
     Frege `EF + ∀-red` with quantifier-prefix dependency levels `extDepLevel` restricting
     extension variables inside `∀-red` steps so that no extension variable depending on `u` or
     deeper variables may appear in a `∀-red` premise on `u`.

2. **Unconditional Soundness:**
   - `qTC0Frege_sound`, `qAC0Frege_sound`, `qFrege_sound`, and `qEF_sound`: every refutation in
     any of these calculi certifies `evalPCNF Φ = false` via Skolem–Herbrand game duality
     (`evalPCNF_eq_true_iff_exists_existStrategy`).

3. **Theorem 1 — Round-by-Round `C`-Circuit `∀`-Strategy Extraction:**
   - **Winning Semantic Strategy Extraction** (`qTC0Frege_extracts_winning_strategy`,
     `qAC0Frege_extracts_winning_strategy`, `qEF_extracts_winning_strategy`,
     `qFrege_extracts_winning_strategy`): extracts a winning `UnivStrategy Φ` via the
     first-falsified `∀-red` selector invariant across arbitrary quantifier alternation.
   - **Constant-Depth `AC⁰` Strategy Compilation** (`qAC0Frege_extracts_ac0_strategy`,
     `qAC0Frege_extracts_multi_univ_ac0_strategy`): compiles every depth-`d` `QAC0FregeProof d Φ`
     into an explicit well-formed `AC0Circuit` of constant depth `≤ d + 3` (independent of proof
     size `S`!) and linear size `O(S + n)` for outer universal blocks (and shared-DAG `AC0Circuit`
     of size `O(S + N)` across arbitrary quantifier alternation).
   - **Polynomial-Size General Boolean Circuit Strategy Compilation** (`qEF_extracts_circuit_strategy`,
     `qFrege_extracts_circuit_strategy`): compiles every `QEFProof Φ` / `QFregeProof Φ` into a
     well-formed oracle-free `PureCircuit` (`OracleCircuit.Circuit`) of linear size `O(S + N)`
     computing the winning `UnivStrategy Φ`.

## Related Mechanizations

Complements `cslib-frontier` (`Logics/Propositional/QBF/{Arithmetization,Assignment,Blocks}.lean`,
`Computability/Complexity/Classes/Space/TQBF/*`, covering QBF syntax and `IP = PSPACE` for `TQBF`)
and Axel Bergström & Tjark Weber's Isabelle AFP `QBF_Solver_Verification` (March 2024, covering
verified QBF solvers and QDIMACS parsing), with zero prior overlap on line-based QBF Frege proof
complexity, `∀-red` strategy extraction, or `AC⁰`/`TC⁰`/`EF` transfer theorems.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QBFFregeStrategyCore

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.QBFProofComplexityCore
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege

/-! ## Section 1: `PCNF` Variable Bounds, Substitutions, & `C-Frege + ∀-red` Calculi -/

/-- Strict upper bound exceeding every variable identifier bound in `Φ.qprefix`. -/
def pcnfVarBound (Φ : PCNF) : Nat :=
  (prefixVars Φ.qprefix).foldr (fun v acc => max (v + 1) acc) 0

private theorem lt_foldr_max_succ : ∀ (vs : List Nat) {v : Nat},
    v ∈ vs → v < vs.foldr (fun w acc => max (w + 1) acc) 0
  | [], _, h => by cases h
  | w :: ws, v, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (lt_foldr_max_succ ws hrest) (Nat.le_max_right _ _)

/-- Every variable in `prefixVars Φ.qprefix` lies strictly below `pcnfVarBound Φ`. -/
theorem lt_pcnfVarBound_of_mem_prefixVars {Φ : PCNF} {v : Nat}
    (hv : v ∈ prefixVars Φ.qprefix) : v < pcnfVarBound Φ :=
  lt_foldr_max_succ (prefixVars Φ.qprefix) hv

/-- Every variable occurring in a clause of `Φ.matrix` lies strictly below `pcnfVarBound Φ`. -/
theorem lt_pcnfVarBound_of_mem_matrix {Φ : PCNF} {c : QClause} (hc : c ∈ Φ.matrix)
    {l : QLit} (hl : l ∈ c) : l.var < pcnfVarBound Φ :=
  lt_pcnfVarBound_of_mem_prefixVars (Φ.wf_matrix c hc l hl)

/-- Restrict a total `QAssign` (`Nat → Bool`) to a finite `Assignment N` (`Fin N → Bool`). -/
def qAssignToFin {N : Nat} (a : QAssign) : Assignment N :=
  fun v => a v.val

/-- Lift a finite `Assignment N` to a total `QAssign`, defaulting variables `≥ N` to `false`. -/
def finToQAssign {N : Nat} (a : Assignment N) : QAssign :=
  fun v => if h : v < N then a ⟨v, h⟩ else false

/-- `qAssignToFin` after `finToQAssign` recovers the original finite assignment. -/
@[simp] theorem qAssignToFin_finToQAssign {N : Nat} (a : Assignment N) :
    qAssignToFin (finToQAssign a) = a := by
  funext v
  simp only [qAssignToFin, finToQAssign, v.isLt, ↓reduceDIte, Fin.eta]

/-- Convert a `QClause` into a bounded `PigeonholeTreeResolution.Clause N`, dropping any
out-of-range literals (none exist for well-formed `PCNF` clauses when `N = pcnfVarBound Φ`). -/
def qClauseToClause (N : Nat) : QClause → PigeonholeTreeResolution.Clause N
  | [] => []
  | l :: ls =>
      if h : l.var < N then ⟨⟨l.var, h⟩, l.sign⟩ :: qClauseToClause N ls
      else qClauseToClause N ls

/-- Convert a closed `PCNF`'s matrix into a propositional `CNF (pcnfVarBound Φ)`. -/
def pcnfToCNF (Φ : PCNF) : PigeonholeTreeResolution.CNF (pcnfVarBound Φ) :=
  Φ.matrix.map (qClauseToClause (pcnfVarBound Φ))

/-- Length of `qClauseToClause N c` equals `c.length` when all literals lie below `N`. -/
theorem length_qClauseToClause {N : Nat} : ∀ (c : QClause),
    (∀ l ∈ c, l.var < N) → (qClauseToClause N c).length = c.length
  | [], _ => rfl
  | l :: ls, h => by
      have hl : l.var < N := h l List.mem_cons_self
      simp only [qClauseToClause, hl, ↓reduceDIte, List.length_cons,
        length_qClauseToClause ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]

/-- Evaluation of `qClauseToClause N c` agrees with `QClause.eval c` when all variables are `< N`. -/
theorem eval_qClauseToClause {N : Nat} (a : QAssign) : ∀ (c : QClause),
    (∀ l ∈ c, l.var < N) →
    PigeonholeTreeResolution.Clause.eval (qClauseToClause N c) (qAssignToFin a) = QClause.eval c a
  | [], _ => rfl
  | l :: ls, h => by
      have hl : l.var < N := h l List.mem_cons_self
      have ih := eval_qClauseToClause a ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
      simp only [qClauseToClause, hl, ↓reduceDIte, PigeonholeTreeResolution.Clause.eval_cons,
        PigeonholeTreeResolution.Lit.eval, qAssignToFin, QClause.eval, List.any_cons, QLit.eval]
      dsimp only [QClause.eval, QLit.eval] at ih
      cases l.sign <;> cases ha : a l.var <;>
        simp only [ha, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
          Bool.true_or, Bool.false_or, beq_self_eq_true, ih]

/-- Evaluation of `pcnfToCNF Φ` under `qAssignToFin a` equals `evalMatrix Φ.matrix a`. -/
theorem eval_pcnfToCNF (Φ : PCNF) (a : QAssign) :
    PigeonholeTreeResolution.CNF.eval (pcnfToCNF Φ) (qAssignToFin a) = evalMatrix Φ.matrix a := by
  have haux : ∀ (ms : List QClause), (∀ c ∈ ms, ∀ l ∈ c, l.var < pcnfVarBound Φ) →
      PigeonholeTreeResolution.CNF.eval (ms.map (qClauseToClause (pcnfVarBound Φ)))
        (qAssignToFin a) = evalMatrix ms a := by
    intro ms; induction ms with
    | nil => intro _; rfl
    | cons c cs ih =>
        intro hms
        simp only [PigeonholeTreeResolution.CNF.eval, List.map_cons, List.all_cons, evalMatrix,
          eval_qClauseToClause a c (hms c List.mem_cons_self)]
        exact congrArg (QClause.eval c a && ·)
          (ih fun c' hc' => hms c' (List.mem_cons_of_mem _ hc'))
  exact haux Φ.matrix (fun c hc l hl => lt_pcnfVarBound_of_mem_matrix hc hl)

/-- Membership of a converted matrix clause in `pcnfToCNF Φ`. -/
theorem mem_pcnfToCNF_of_mem {Φ : PCNF} {c : QClause} (hc : c ∈ Φ.matrix) :
    qClauseToClause (pcnfVarBound Φ) c ∈ pcnfToCNF Φ :=
  List.mem_map_of_mem hc

/-! ### Variable Occurrences and Boolean Substitution on `PKTFormula` and `PKTSequent` -/

/-- Decidable check whether variable `v : Fin n` occurs anywhere in a `PKTFormula n`. -/
def pktOccursIn {n : Nat} (v : Fin n) : PKTFormula n → Bool
  | .var w => decide (v = w)
  | .const _ => false
  | .neg φ => pktOccursIn v φ
  | .andList fs | .orList fs | .th _ fs => anyOccurs v fs
where
  anyOccurs {n : Nat} (v : Fin n) : List (PKTFormula n) → Bool
    | [] => false
    | f :: fs => pktOccursIn v f || anyOccurs v fs

/-- `pktOccursIn.anyOccurs v fs` agrees with `fs.any (pktOccursIn v)`. -/
theorem pktOccursIn_anyOccurs_eq_any {n : Nat} (v : Fin n) :
    ∀ fs : List (PKTFormula n), pktOccursIn.anyOccurs v fs = fs.any (pktOccursIn v)
  | [] => rfl
  | f :: fs => by simp only [pktOccursIn.anyOccurs, List.any_cons, pktOccursIn_anyOccurs_eq_any v fs]

/-- Substitute Boolean constant `b` for variable `u` throughout `PKTFormula n`. -/
def pktSubstVar {n : Nat} (u : Fin n) (b : Bool) : PKTFormula n → PKTFormula n
  | .var w => if w = u then .const b else .var w
  | .const c => .const c
  | .neg φ => .neg (pktSubstVar u b φ)
  | .andList fs => .andList (mapSubst u b fs)
  | .orList fs => .orList (mapSubst u b fs)
  | .th k fs => .th k (mapSubst u b fs)
where
  mapSubst {n : Nat} (u : Fin n) (b : Bool) : List (PKTFormula n) → List (PKTFormula n)
    | [] => []
    | f :: fs => pktSubstVar u b f :: mapSubst u b fs

/-- `pktSubstVar.mapSubst u b fs` agrees with `fs.map (pktSubstVar u b)`. -/
theorem pktSubstVar_mapSubst_eq_map {n : Nat} (u : Fin n) (b : Bool) :
    ∀ fs : List (PKTFormula n), pktSubstVar.mapSubst u b fs = fs.map (pktSubstVar u b)
  | [] => rfl
  | f :: fs => by simp only [pktSubstVar.mapSubst, List.map_cons, pktSubstVar_mapSubst_eq_map u b fs]

/-- Evaluation of `PKTFormula n` depends only on variables occurring in it. -/
theorem pktFormula_eval_congr_occurs {n : Nat} {a₁ a₂ : Assignment n} :
    ∀ (φ : PKTFormula n), (∀ v : Fin n, pktOccursIn v φ = true → a₁ v = a₂ v) →
      φ.eval a₁ = φ.eval a₂
  | .var w, h => h w (decide_eq_true rfl)
  | .const _, _ => rfl
  | .neg φ, h => congrArg (!·) (pktFormula_eval_congr_occurs φ h)
  | .andList fs, h => by
      simp only [PKTFormula.eval, PKTFormula.evalAnd_eq_all]
      exact evalList_all fs h
  | .orList fs, h => by
      simp only [PKTFormula.eval, PKTFormula.evalOr_eq_any]
      exact evalList_any fs h
  | .th k fs, h => by
      simp only [PKTFormula.eval_th]
      exact congrArg (fun m => decide (k ≤ m)) (evalList_count fs h)
where
  evalList_all {n : Nat} {a₁ a₂ : Assignment n} :
      ∀ (fs : List (PKTFormula n)),
        (∀ v : Fin n, pktOccursIn.anyOccurs v fs = true → a₁ v = a₂ v) →
        fs.all (PKTFormula.eval a₁) = fs.all (PKTFormula.eval a₂)
    | [], _ => rfl
    | f :: fs, h => by
        simp only [List.all_cons]
        rw [pktFormula_eval_congr_occurs f (fun v hv => h v (by simp [pktOccursIn.anyOccurs, hv])),
          evalList_all fs (fun v hv => h v (by simp [pktOccursIn.anyOccurs, hv]))]
  evalList_any {n : Nat} {a₁ a₂ : Assignment n} :
      ∀ (fs : List (PKTFormula n)),
        (∀ v : Fin n, pktOccursIn.anyOccurs v fs = true → a₁ v = a₂ v) →
        fs.any (PKTFormula.eval a₁) = fs.any (PKTFormula.eval a₂)
    | [], _ => rfl
    | f :: fs, h => by
        simp only [List.any_cons]
        rw [pktFormula_eval_congr_occurs f (fun v hv => h v (by simp [pktOccursIn.anyOccurs, hv])),
          evalList_any fs (fun v hv => h v (by simp [pktOccursIn.anyOccurs, hv]))]
  evalList_count {n : Nat} {a₁ a₂ : Assignment n} :
      ∀ (fs : List (PKTFormula n)),
        (∀ v : Fin n, pktOccursIn.anyOccurs v fs = true → a₁ v = a₂ v) →
        countTrue (PKTFormula.eval a₁) fs = countTrue (PKTFormula.eval a₂) fs
    | [], _ => rfl
    | f :: fs, h => by
        simp only [countTrue_cons]
        rw [pktFormula_eval_congr_occurs f (fun v hv => h v (by simp [pktOccursIn.anyOccurs, hv])),
          evalList_count fs (fun v hv => h v (by simp [pktOccursIn.anyOccurs, hv]))]

/-- Semantic substitution law for `pktSubstVar`. -/
theorem eval_pktSubstVar {n : Nat} (a : Assignment n) (u : Fin n) (b : Bool) :
    ∀ φ : PKTFormula n,
      (pktSubstVar u b φ).eval a = φ.eval (fun v => if v = u then b else a v)
  | .var w => by
      dsimp only [pktSubstVar]
      by_cases hwu : w = u <;> simp [hwu, PKTFormula.eval]
  | .const _ => rfl
  | .neg φ => congrArg (!·) (eval_pktSubstVar a u b φ)
  | .andList fs => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map, PKTFormula.eval,
        PKTFormula.evalAnd_eq_all, List.all_map]
      exact evalAll fs
  | .orList fs => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map, PKTFormula.eval,
        PKTFormula.evalOr_eq_any, List.any_map]
      exact evalAny fs
  | .th k fs => by
      simp only [pktSubstVar, pktSubstVar_mapSubst_eq_map, PKTFormula.eval_th, countTrue_map]
      exact congrArg (fun m => decide (k ≤ m)) (evalCount fs)
where
  evalAll {n : Nat} {a : Assignment n} {u : Fin n} {b : Bool} :
      ∀ fs : List (PKTFormula n),
        fs.all (PKTFormula.eval a ∘ pktSubstVar u b) =
          fs.all (PKTFormula.eval (fun v => if v = u then b else a v))
    | [] => rfl
    | f :: fs => by
        simp only [List.all_cons, Function.comp_apply, eval_pktSubstVar a u b f, evalAll fs]
  evalAny {n : Nat} {a : Assignment n} {u : Fin n} {b : Bool} :
      ∀ fs : List (PKTFormula n),
        fs.any (PKTFormula.eval a ∘ pktSubstVar u b) =
          fs.any (PKTFormula.eval (fun v => if v = u then b else a v))
    | [] => rfl
    | f :: fs => by
        simp only [List.any_cons, Function.comp_apply, eval_pktSubstVar a u b f, evalAny fs]
  evalCount {n : Nat} {a : Assignment n} {u : Fin n} {b : Bool} :
      ∀ fs : List (PKTFormula n),
        countTrue (fun f => (pktSubstVar u b f).eval a) fs =
          countTrue (PKTFormula.eval (fun v => if v = u then b else a v)) fs
    | [] => rfl
    | f :: fs => by
        simp only [countTrue_cons, eval_pktSubstVar a u b f, evalCount fs]

/-- Substituting `u` removes all occurrences of `u` from a `PKTFormula n`. -/
theorem pktOccursIn_substVar_self {n : Nat} (u : Fin n) (b : Bool) :
    ∀ φ : PKTFormula n, pktOccursIn u (pktSubstVar u b φ) = false
  | .var w => by
      dsimp only [pktSubstVar]
      by_cases hwu : w = u
      · simp [hwu, pktOccursIn]
      · simp [hwu, pktOccursIn, Ne.symm hwu]
  | .const _ => rfl
  | .neg φ => pktOccursIn_substVar_self u b φ
  | .andList fs => by
      simp only [pktSubstVar, pktOccursIn, pktOccursIn_anyOccurs_eq_any, pktSubstVar_mapSubst_eq_map]
      exact selfList fs
  | .orList fs => by
      simp only [pktSubstVar, pktOccursIn, pktOccursIn_anyOccurs_eq_any, pktSubstVar_mapSubst_eq_map]
      exact selfList fs
  | .th _ fs => by
      simp only [pktSubstVar, pktOccursIn, pktOccursIn_anyOccurs_eq_any, pktSubstVar_mapSubst_eq_map]
      exact selfList fs
where
  selfList {n : Nat} {u : Fin n} {b : Bool} :
      ∀ fs : List (PKTFormula n), (fs.map (pktSubstVar u b)).any (pktOccursIn u) = false
    | [] => rfl
    | f :: fs => by
        simp only [List.map_cons, List.any_cons, pktOccursIn_substVar_self u b f, Bool.false_or,
          selfList fs]

/-- Substituting `u` preserves occurrences of every variable `v ≠ u`. -/
theorem pktOccursIn_substVar_of_ne {n : Nat} {v u : Fin n} (hne : v ≠ u) (b : Bool) :
    ∀ φ : PKTFormula n, pktOccursIn v (pktSubstVar u b φ) = pktOccursIn v φ
  | .var w => by
      dsimp only [pktSubstVar]
      by_cases hwu : w = u
      · subst hwu; simp [pktOccursIn, hne]
      · simp [hwu, pktOccursIn]
  | .const _ => rfl
  | .neg φ => pktOccursIn_substVar_of_ne hne b φ
  | .andList fs => by
      simp only [pktSubstVar, pktOccursIn, pktOccursIn_anyOccurs_eq_any, pktSubstVar_mapSubst_eq_map]
      exact neList hne b fs
  | .orList fs => by
      simp only [pktSubstVar, pktOccursIn, pktOccursIn_anyOccurs_eq_any, pktSubstVar_mapSubst_eq_map]
      exact neList hne b fs
  | .th _ fs => by
      simp only [pktSubstVar, pktOccursIn, pktOccursIn_anyOccurs_eq_any, pktSubstVar_mapSubst_eq_map]
      exact neList hne b fs
where
  neList {n : Nat} {v u : Fin n} (hne : v ≠ u) (b : Bool) :
      ∀ fs : List (PKTFormula n),
        (fs.map (pktSubstVar u b)).any (pktOccursIn v) = fs.any (pktOccursIn v)
    | [] => rfl
    | f :: fs => by
        simp only [List.map_cons, List.any_cons, pktOccursIn_substVar_of_ne hne b f, neList hne b fs]

/-- Substituting a Boolean constant preserves `PKTFormula.depth` identically. -/
theorem depth_pktSubstVar {n : Nat} (u : Fin n) (b : Bool) :
    ∀ φ : PKTFormula n, (pktSubstVar u b φ).depth = φ.depth
  | .var w => by dsimp only [pktSubstVar]; split <;> rfl
  | .const _ => rfl
  | .neg φ => depth_pktSubstVar u b φ
  | .andList fs => by
      simp only [pktSubstVar, PKTFormula.depth, pktSubstVar_mapSubst_eq_map, maxDepthList fs]
  | .orList fs => by
      simp only [pktSubstVar, PKTFormula.depth, pktSubstVar_mapSubst_eq_map, maxDepthList fs]
  | .th _ fs => by
      simp only [pktSubstVar, PKTFormula.depth, pktSubstVar_mapSubst_eq_map, maxDepthList fs]
where
  maxDepthList {n : Nat} {u : Fin n} {b : Bool} :
      ∀ fs : List (PKTFormula n),
        PKTFormula.depth.maxDepth (fs.map (pktSubstVar u b)) = PKTFormula.depth.maxDepth fs
    | [] => rfl
    | f :: fs => by
        simp only [List.map_cons, PKTFormula.depth.maxDepth, depth_pktSubstVar u b f,
          maxDepthList fs]

/-- Substituting a Boolean constant preserves `PKTFormula.size` identically. -/
theorem size_pktSubstVar {n : Nat} (u : Fin n) (b : Bool) :
    ∀ φ : PKTFormula n, (pktSubstVar u b φ).size = φ.size
  | .var w => by dsimp only [pktSubstVar]; split <;> rfl
  | .const _ => rfl
  | .neg φ => congrArg (1 + ·) (size_pktSubstVar u b φ)
  | .andList fs => by
      simp only [pktSubstVar, PKTFormula.size, pktSubstVar_mapSubst_eq_map, sumSizeList fs]
  | .orList fs => by
      simp only [pktSubstVar, PKTFormula.size, pktSubstVar_mapSubst_eq_map, sumSizeList fs]
  | .th _ fs => by
      simp only [pktSubstVar, PKTFormula.size, pktSubstVar_mapSubst_eq_map, sumSizeList fs]
where
  sumSizeList {n : Nat} {u : Fin n} {b : Bool} :
      ∀ fs : List (PKTFormula n),
        PKTFormula.size.sumSize (fs.map (pktSubstVar u b)) = PKTFormula.size.sumSize fs
    | [] => rfl
    | f :: fs => by
        simp only [List.map_cons, PKTFormula.size.sumSize, size_pktSubstVar u b f, sumSizeList fs]

/-- Substituting a Boolean constant preserves `PKTFormula.hasNoThreshold` identically. -/
theorem hasNoThreshold_pktSubstVar {n : Nat} (u : Fin n) (b : Bool) :
    ∀ φ : PKTFormula n, (pktSubstVar u b φ).hasNoThreshold = φ.hasNoThreshold
  | .var w => by dsimp only [pktSubstVar]; split <;> rfl
  | .const _ => rfl
  | .neg φ => hasNoThreshold_pktSubstVar u b φ
  | .andList fs => by
      simp only [pktSubstVar, PKTFormula.hasNoThreshold, pktSubstVar_mapSubst_eq_map, noThList fs]
  | .orList fs => by
      simp only [pktSubstVar, PKTFormula.hasNoThreshold, pktSubstVar_mapSubst_eq_map, noThList fs]
  | .th _ _ => rfl
where
  noThList {n : Nat} {u : Fin n} {b : Bool} :
      ∀ fs : List (PKTFormula n),
        PKTFormula.hasNoThreshold.allNoTh (fs.map (pktSubstVar u b)) =
          PKTFormula.hasNoThreshold.allNoTh fs
    | [] => rfl
    | f :: fs => by
        simp only [List.map_cons, PKTFormula.hasNoThreshold.allNoTh,
          hasNoThreshold_pktSubstVar u b f, noThList fs]

/-- Decidable check whether variable `v` occurs in either cedent of `PKTSequent n`. -/
def pktSeqOccursIn {n : Nat} (v : Fin n) (S : PKTSequent n) : Bool :=
  S.lhs.any (pktOccursIn v) || S.rhs.any (pktOccursIn v)

/-- Substitute Boolean constant `b` for variable `u` across both cedents of `PKTSequent n`. -/
def pktSeqSubstVar {n : Nat} (u : Fin n) (b : Bool) (S : PKTSequent n) : PKTSequent n :=
  ⟨S.lhs.map (pktSubstVar u b), S.rhs.map (pktSubstVar u b)⟩

/-- Pure `AC⁰` check on a `PKTSequent n`: no formula in `lhs` or `rhs` contains a `.th` gate. -/
def pktSeqHasNoTh {n : Nat} (S : PKTSequent n) : Bool :=
  S.lhs.all PKTFormula.hasNoThreshold && S.rhs.all PKTFormula.hasNoThreshold

/-- Evaluation of `PKTSequent n` depends only on variables occurring in `S`. -/
theorem pktSeq_eval_congr_occurs {n : Nat} {a₁ a₂ : Assignment n} (S : PKTSequent n)
    (h : ∀ v : Fin n, pktSeqOccursIn v S = true → a₁ v = a₂ v) :
    S.eval a₁ = S.eval a₂ := by
  have hL : S.lhs.all (PKTFormula.eval a₁) = S.lhs.all (PKTFormula.eval a₂) := by
    have haux : ∀ (fs : List (PKTFormula n)),
        (∀ v : Fin n, fs.any (pktOccursIn v) = true → a₁ v = a₂ v) →
        fs.all (PKTFormula.eval a₁) = fs.all (PKTFormula.eval a₂) := by
      intro fs; induction fs with
      | nil => intro _; rfl
      | cons f fs ih =>
          intro hf
          simp only [List.all_cons]
          rw [pktFormula_eval_congr_occurs f (fun v hv => hf v (by simp [hv])),
            ih (fun v hv => hf v (by simp [hv]))]
    exact haux S.lhs (fun v hv => h v (by simp [pktSeqOccursIn, hv]))
  have hR : S.rhs.any (PKTFormula.eval a₁) = S.rhs.any (PKTFormula.eval a₂) := by
    have haux : ∀ (fs : List (PKTFormula n)),
        (∀ v : Fin n, fs.any (pktOccursIn v) = true → a₁ v = a₂ v) →
        fs.any (PKTFormula.eval a₁) = fs.any (PKTFormula.eval a₂) := by
      intro fs; induction fs with
      | nil => intro _; rfl
      | cons f fs ih =>
          intro hf
          simp only [List.any_cons]
          rw [pktFormula_eval_congr_occurs f (fun v hv => hf v (by simp [hv])),
            ih (fun v hv => hf v (by simp [hv]))]
    exact haux S.rhs (fun v hv => h v (by simp [pktSeqOccursIn, hv]))
  simp only [PKTSequent.eval, hL, hR]

/-- Semantic substitution law for `pktSeqSubstVar`. -/
theorem eval_pktSeqSubstVar {n : Nat} (a : Assignment n) (u : Fin n) (b : Bool) (S : PKTSequent n) :
    (pktSeqSubstVar u b S).eval a = S.eval (fun v => if v = u then b else a v) := by
  have hL : (S.lhs.map (pktSubstVar u b)).all (PKTFormula.eval a) =
      S.lhs.all (PKTFormula.eval (fun v => if v = u then b else a v)) := by
    induction S.lhs with
    | nil => rfl
    | cons f fs ih => simp only [List.map_cons, List.all_cons, eval_pktSubstVar, ih]
  have hR : (S.rhs.map (pktSubstVar u b)).any (PKTFormula.eval a) =
      S.rhs.any (PKTFormula.eval (fun v => if v = u then b else a v)) := by
    induction S.rhs with
    | nil => rfl
    | cons f fs ih => simp only [List.map_cons, List.any_cons, eval_pktSubstVar, ih]
  simp only [pktSeqSubstVar, PKTSequent.eval, hL, hR]

/-- Substituting `u` removes `u` from `pktSeqOccursIn`. -/
theorem pktSeqOccursIn_substVar_self {n : Nat} (u : Fin n) (b : Bool) (S : PKTSequent n) :
    pktSeqOccursIn u (pktSeqSubstVar u b S) = false := by
  have hL : (S.lhs.map (pktSubstVar u b)).any (pktOccursIn u) = false := by
    induction S.lhs with
    | nil => rfl
    | cons f fs ih =>
        simp only [List.map_cons, List.any_cons, pktOccursIn_substVar_self, Bool.false_or, ih]
  have hR : (S.rhs.map (pktSubstVar u b)).any (pktOccursIn u) = false := by
    induction S.rhs with
    | nil => rfl
    | cons f fs ih =>
        simp only [List.map_cons, List.any_cons, pktOccursIn_substVar_self, Bool.false_or, ih]
  simp only [pktSeqOccursIn, pktSeqSubstVar, hL, hR, Bool.false_or]

/-- Substituting `u` preserves `pktSeqOccursIn` for every `v ≠ u`. -/
theorem pktSeqOccursIn_substVar_of_ne {n : Nat} {v u : Fin n} (hne : v ≠ u) (b : Bool)
    (S : PKTSequent n) : pktSeqOccursIn v (pktSeqSubstVar u b S) = pktSeqOccursIn v S := by
  have hL : (S.lhs.map (pktSubstVar u b)).any (pktOccursIn v) = S.lhs.any (pktOccursIn v) := by
    induction S.lhs with
    | nil => rfl
    | cons f fs ih => simp only [List.map_cons, List.any_cons, pktOccursIn_substVar_of_ne hne, ih]
  have hR : (S.rhs.map (pktSubstVar u b)).any (pktOccursIn v) = S.rhs.any (pktOccursIn v) := by
    induction S.rhs with
    | nil => rfl
    | cons f fs ih => simp only [List.map_cons, List.any_cons, pktOccursIn_substVar_of_ne hne, ih]
  simp only [pktSeqOccursIn, pktSeqSubstVar, hL, hR]

/-- Substituting a Boolean constant preserves `PKTSequent.depth` identically. -/
theorem depth_pktSeqSubstVar {n : Nat} (u : Fin n) (b : Bool) (S : PKTSequent n) :
    (pktSeqSubstVar u b S).depth = S.depth := by
  simp only [pktSeqSubstVar, PKTSequent.depth, depth_pktSubstVar.maxDepthList]

/-- Substituting a Boolean constant preserves `PKTSequent.size` identically. -/
theorem size_pktSeqSubstVar {n : Nat} (u : Fin n) (b : Bool) (S : PKTSequent n) :
    (pktSeqSubstVar u b S).size = S.size := by
  simp only [pktSeqSubstVar, PKTSequent.size, size_pktSubstVar.sumSizeList]

/-- Substituting a Boolean constant preserves `pktSeqHasNoTh` identically. -/
theorem hasNoTh_pktSeqSubstVar {n : Nat} (u : Fin n) (b : Bool) (S : PKTSequent n) :
    pktSeqHasNoTh (pktSeqSubstVar u b S) = pktSeqHasNoTh S := by
  have haux : ∀ fs : List (PKTFormula n),
      (fs.map (pktSubstVar u b)).all PKTFormula.hasNoThreshold = fs.all PKTFormula.hasNoThreshold := by
    intro fs; induction fs with
    | nil => rfl
    | cons f fs ih => simp only [List.map_cons, List.all_cons, hasNoThreshold_pktSubstVar, ih]
  simp only [pktSeqHasNoTh, pktSeqSubstVar, haux]

/-! ### Line-Based `TC⁰-Frege + ∀-red` and `AC⁰-Frege + ∀-red` Calculi -/

/-- Single derivation step in `TC⁰-Frege + ∀-red` (and its threshold-free fragment
`AC⁰-Frege + ∀-red`) over a closed `PCNF` `Φ`: either a propositional `PKT` step over
`pcnfToCNF Φ`, or a universal-reduction step `∀-red` substituting `u := b` into an earlier line
whose variables all lie at quantifier level `≤ levelOf Φ.qprefix u.val`. -/
inductive QPKTStep (Φ : PCNF) where
  | prop (s : PKTStep (pcnfVarBound Φ))
  | univRed (u : Fin (pcnfVarBound Φ)) (b : Bool) (idx : Nat)
      (concl : PKTSequent (pcnfVarBound Φ))
  deriving DecidableEq, Repr

/-- Sequent derived by a `QPKTStep Φ`. -/
def QPKTStep.sequent {Φ : PCNF} : QPKTStep Φ → PKTSequent (pcnfVarBound Φ)
  | .prop s => s.sequent
  | .univRed _ _ _ concl => concl

/-- Decidable local validity of a `QPKTStep Φ` relative to prior derived sequents `prev`. -/
def QPKTStep.isValid (Φ : PCNF) (prev : List (PKTSequent (pcnfVarBound Φ))) :
    QPKTStep Φ → Bool
  | .prop s => s.isValid (pcnfToCNF Φ) prev
  | .univRed u b idx concl =>
      match prev[idx]? with
      | none => false
      | some S₀ =>
          (quantOf Φ.qprefix u.val == some .univ) &&
          (List.finRange (pcnfVarBound Φ)).all (fun v =>
            !pktSeqOccursIn v S₀ ||
              decide (levelOf Φ.qprefix v.val ≤ levelOf Φ.qprefix u.val)) &&
          decide (concl = pktSeqSubstVar u b S₀)

/-- Execute a list of `QPKTStep Φ`s starting from `prev`, accumulating all derived sequents. -/
def qpktRun {Φ : PCNF} (prev : List (PKTSequent (pcnfVarBound Φ))) :
    List (QPKTStep Φ) → List (PKTSequent (pcnfVarBound Φ))
  | [] => prev
  | s :: ss => qpktRun (prev ++ [s.sequent]) ss

/-- Sequential validity checker for a list of `QPKTStep Φ`s. -/
def qpktStepsValid (Φ : PCNF) (prev : List (PKTSequent (pcnfVarBound Φ))) :
    List (QPKTStep Φ) → Bool
  | [] => true
  | s :: ss => s.isValid Φ prev && qpktStepsValid Φ (prev ++ [s.sequent]) ss

/-- `qpktRun prev ss` equals `prev ++ ss.map QPKTStep.sequent`. -/
theorem qpktRun_eq_append_map {Φ : PCNF} (prev : List (PKTSequent (pcnfVarBound Φ)))
    (ss : List (QPKTStep Φ)) :
    qpktRun prev ss = prev ++ ss.map QPKTStep.sequent := by
  induction ss generalizing prev with
  | nil => exact (List.append_nil prev).symm
  | cons s ss ih =>
      rw [qpktRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

/-- `qpktRun [] ss` equals `ss.map QPKTStep.sequent`. -/
theorem qpktRun_nil_eq_map {Φ : PCNF} (ss : List (QPKTStep Φ)) :
    qpktRun [] ss = ss.map QPKTStep.sequent := by
  rw [qpktRun_eq_append_map, List.nil_append]

/-- Append law for `qpktRun`. -/
theorem qpktRun_append {Φ : PCNF} (prev : List (PKTSequent (pcnfVarBound Φ)))
    (s₁ s₂ : List (QPKTStep Φ)) :
    qpktRun prev (s₁ ++ s₂) = qpktRun (qpktRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, qpktRun, ih]

/-- Append law for `qpktStepsValid`. -/
theorem qpktStepsValid_append (Φ : PCNF) (prev : List (PKTSequent (pcnfVarBound Φ)))
    (s₁ s₂ : List (QPKTStep Φ)) :
    qpktStepsValid Φ prev (s₁ ++ s₂) =
      (qpktStepsValid Φ prev s₁ && qpktStepsValid Φ (qpktRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, qpktStepsValid, qpktRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, qpktStepsValid, qpktRun, ih, Bool.and_assoc]

/-- Constant-depth `TC⁰-Frege + ∀-red` refutation of a closed `PCNF` `Φ` at alternation depth
bound `d`, deriving the empty sequent `⟨[], []⟩`. -/
structure QTC0FregeProof (d : Nat) (Φ : PCNF) where
  steps : List (QPKTStep Φ)
  valid : qpktStepsValid Φ [] steps = true
  nonempty : steps ≠ []
  last_empty : (steps.getLast nonempty).sequent = ⟨[], []⟩
  depth_le : ∀ s ∈ steps, s.sequent.depth ≤ d

/-- Total symbol size of a `QTC0FregeProof`: sum of sizes of all derived sequents, plus `1`. -/
def QTC0FregeProof.symbolSize {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ) : Nat :=
  (π.steps.map QPKTStep.sequent).foldl (fun acc S => acc + S.size) 0 + 1

/-- Number of derivation steps in a `QTC0FregeProof`. -/
def QTC0FregeProof.stepCount {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ) : Nat :=
  π.steps.length

/-- Depth monotonicity for `QTC0FregeProof`: a depth-`d₁` refutation is also a depth-`d₂`
refutation for `d₁ ≤ d₂`, with identical steps and symbol size. -/
def QTC0FregeProof.monoDepth {d₁ d₂ : Nat} {Φ : PCNF} (π : QTC0FregeProof d₁ Φ)
    (hd : d₁ ≤ d₂) : QTC0FregeProof d₂ Φ where
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_empty := π.last_empty
  depth_le := fun s hs => Nat.le_trans (π.depth_le s hs) hd

/-- Constant-depth `AC⁰-Frege + ∀-red` refutation of `Φ` at alternation depth bound `d`:
a threshold-free (`pktSeqHasNoTh = true`) `QTC0FregeProof d Φ`. -/
structure QAC0FregeProof (d : Nat) (Φ : PCNF) where
  steps : List (QPKTStep Φ)
  valid : qpktStepsValid Φ [] steps = true
  nonempty : steps ≠ []
  last_empty : (steps.getLast nonempty).sequent = ⟨[], []⟩
  depth_le : ∀ s ∈ steps, s.sequent.depth ≤ d
  no_th : ∀ s ∈ steps, pktSeqHasNoTh s.sequent = true

/-- Total symbol size of a `QAC0FregeProof`. -/
def QAC0FregeProof.symbolSize {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ) : Nat :=
  (π.steps.map QPKTStep.sequent).foldl (fun acc S => acc + S.size) 0 + 1

/-- Embed any `QAC0FregeProof d Φ` into `QTC0FregeProof d Φ` with identical steps and size. -/
def QAC0FregeProof.toQTC0Frege {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ) :
    QTC0FregeProof d Φ where
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_empty := π.last_empty
  depth_le := π.depth_le

/-- Embedding `AC⁰-Frege + ∀-red` into `TC⁰-Frege + ∀-red` preserves symbol size identically. -/
@[simp] theorem QAC0FregeProof.toQTC0Frege_symbolSize {d : Nat} {Φ : PCNF}
    (π : QAC0FregeProof d Φ) : π.toQTC0Frege.symbolSize = π.symbolSize := rfl

/-! ### Line-Based `Frege + ∀-red` and `EF + ∀-red` Calculi over `PForm` -/

/-- Encode a `QLit` as a `PForm` literal (`var v` or `neg (var v)`). -/
def qLitToPForm (l : QLit) : PForm :=
  if l.sign then PForm.var l.var else (PForm.var l.var).neg

/-- Evaluation of `qLitToPForm l` agrees with `QLit.eval l`. -/
@[simp] theorem eval_qLitToPForm (l : QLit) (a : QAssign) :
    (qLitToPForm l).eval a = l.eval a := by
  dsimp only [qLitToPForm, QLit.eval]
  cases l.sign <;> cases ha : a l.var <;>
    simp only [↓reduceIte, Bool.false_eq_true, PForm.eval, PForm.neg, ha] <;> rfl

/-- Encode a `QClause` as a right-nested `PForm.or` disjunction (`PForm.bot` for the empty clause). -/
def qClauseToPForm : QClause → PForm
  | [] => PForm.bot
  | l :: ls => PForm.or (qLitToPForm l) (qClauseToPForm ls)

/-- Evaluation of `qClauseToPForm c` agrees with `QClause.eval c`. -/
theorem eval_qClauseToPForm (c : QClause) (a : QAssign) :
    (qClauseToPForm c).eval a = QClause.eval c a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [qClauseToPForm, PForm.eval_or, eval_qLitToPForm, ih, QClause.eval, List.any_cons]

/-- `maxVarSucc` of `qLitToPForm l` equals `l.var + 1`. -/
theorem maxVarSucc_qLitToPForm (l : QLit) : (qLitToPForm l).maxVarSucc = l.var + 1 := by
  dsimp only [qLitToPForm]
  cases l.sign <;> simp only [↓reduceIte, Bool.false_eq_true, PForm.neg, PForm.maxVarSucc, Nat.max_zero]

/-- `maxVarSucc` of `qClauseToPForm c` is bounded by `N` whenever all literals have `var < N`. -/
theorem maxVarSucc_qClauseToPForm_le {N : Nat} : ∀ (c : QClause),
    (∀ l ∈ c, l.var < N) → (qClauseToPForm c).maxVarSucc ≤ N
  | [], _ => Nat.zero_le N
  | l :: ls, h => by
      have hl : l.var < N := h l List.mem_cons_self
      have ih := maxVarSucc_qClauseToPForm_le ls (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
      simp only [qClauseToPForm, PForm.or, PForm.neg, PForm.maxVarSucc, maxVarSucc_qLitToPForm]
      omega

/-- Encode all matrix clauses of `Φ : PCNF` as a list of `PForm` hypotheses. -/
def pcnfMatrixPForms (Φ : PCNF) : List PForm :=
  Φ.matrix.map qClauseToPForm

/-- All matrix hypotheses `pcnfMatrixPForms Φ` hold under `a` iff `evalMatrix Φ.matrix a = true`. -/
theorem pcnfMatrixPForms_eval_iff (Φ : PCNF) (a : QAssign) :
    (∀ h ∈ pcnfMatrixPForms Φ, h.eval a = true) ↔ evalMatrix Φ.matrix a = true := by
  rw [evalMatrix_eq_true_iff]
  constructor
  · intro hall c hc
    have h := hall (qClauseToPForm c) (List.mem_map_of_mem hc)
    rwa [eval_qClauseToPForm] at h
  · intro hall h hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    rw [eval_qClauseToPForm]
    exact hall c hc

/-- Every matrix hypothesis in `pcnfMatrixPForms Φ` has `maxVarSucc ≤ pcnfVarBound Φ`. -/
theorem pcnfMatrixPForms_maxVarSucc_le (Φ : PCNF) :
    ∀ h ∈ pcnfMatrixPForms Φ, h.maxVarSucc ≤ pcnfVarBound Φ := by
  intro h hm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  exact maxVarSucc_qClauseToPForm_le c (fun l hl => lt_pcnfVarBound_of_mem_matrix hc hl)

/-- Substitute Boolean constant `b` (`PForm.top` or `PForm.bot`) for variable `u` in `PForm`. -/
def pformSubstBool (u : Nat) (b : Bool) (φ : PForm) : PForm :=
  φ.subst (fun v => if v = u then (if b then PForm.top else PForm.bot) else PForm.var v)

/-- Semantic substitution law for `pformSubstBool`. -/
theorem eval_pformSubstBool (u : Nat) (b : Bool) (φ : PForm) (ρ : Nat → Bool) :
    (pformSubstBool u b φ).eval ρ = φ.eval (updateAssign ρ u b) := by
  rw [pformSubstBool, PForm.eval_subst]
  congr 1; funext v
  dsimp only [updateAssign]
  by_cases hvu : v = u
  · subst hvu; cases b <;> simp [PForm.eval]
  · simp [hvu, PForm.eval]

/-- Substituting `u` removes all occurrences of `u` from `PForm`. -/
theorem occursIn_pformSubstBool_self (u : Nat) (b : Bool) :
    ∀ φ : PForm, (pformSubstBool u b φ).occursIn u = false
  | .var w => by
      dsimp only [pformSubstBool, PForm.subst]
      by_cases hwu : w = u
      · subst hwu; cases b <;> simp [PForm.occursIn, PForm.top]
      · simp [hwu, PForm.occursIn, Ne.symm hwu]
  | .bot => rfl
  | .imp α β => by
      change ((pformSubstBool u b α).occursIn u || (pformSubstBool u b β).occursIn u) = false
      rw [occursIn_pformSubstBool_self u b α, occursIn_pformSubstBool_self u b β]
      rfl

/-- Substituting `u` preserves `occursIn v` for every `v ≠ u`. -/
theorem occursIn_pformSubstBool_of_ne {v u : Nat} (hne : v ≠ u) (b : Bool) :
    ∀ φ : PForm, (pformSubstBool u b φ).occursIn v = φ.occursIn v
  | .var w => by
      dsimp only [pformSubstBool, PForm.subst]
      by_cases hwu : w = u
      · subst hwu; cases b <;> simp [PForm.occursIn, PForm.top, hne]
      · simp [hwu, PForm.occursIn]
  | .bot => rfl
  | .imp α β => by
      change ((pformSubstBool u b α).occursIn v || (pformSubstBool u b β).occursIn v) =
        (α.occursIn v || β.occursIn v)
      rw [occursIn_pformSubstBool_of_ne hne b α, occursIn_pformSubstBool_of_ne hne b β]

/-- Maximum quantifier dependency level of a `PForm` relative to variable-level map `lvl`. -/
def pformDepLevel (lvl : Nat → Nat) : PForm → Nat
  | .var v => lvl v
  | .bot => 0
  | .imp α β => max (pformDepLevel lvl α) (pformDepLevel lvl β)

/-- `pformDepLevel lvl φ ≤ k` iff every variable occurring in `φ` has `lvl v ≤ k`. -/
theorem pformDepLevel_le_iff (lvl : Nat → Nat) (k : Nat) :
    ∀ φ : PForm, pformDepLevel lvl φ ≤ k ↔ ∀ v : Nat, φ.occursIn v = true → lvl v ≤ k
  | .var w => by
      simp only [pformDepLevel, PForm.occursIn, decide_eq_true_eq]
      exact ⟨fun h v hv => hv ▸ h, fun h => h w rfl⟩
  | .bot => by simp [pformDepLevel, PForm.occursIn]
  | .imp α β => by
      simp only [pformDepLevel, Nat.max_le, PForm.occursIn, Bool.or_eq_true,
        pformDepLevel_le_iff lvl k α, pformDepLevel_le_iff lvl k β]
      exact ⟨fun ⟨h1, h2⟩ v hv => hv.elim (h1 v) (h2 v),
        fun h => ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩⟩

/-- Lookup dependency level of variable `v`: original variables `< base` get
`levelOf Φ.qprefix v + 1`, while extension variables `base + j` look up entry `j` in `tbl`. -/
def lookupExtLevel (Φ : PCNF) (base : Nat) (tbl : List Nat) (v : Nat) : Nat :=
  if v < base then levelOf Φ.qprefix v + 1 else tbl.getD (v - base) 0

/-- Sequentially compute the transitive quantifier dependency level table for extension
definitions `defs` starting at variable index `base`. -/
def buildExtLevels (Φ : PCNF) (base : Nat) : List PForm → List Nat → List Nat
  | [], acc => acc
  | D :: rest, acc =>
      buildExtLevels Φ base rest (acc ++ [pformDepLevel (lookupExtLevel Φ base acc) D])

/-- Transitive quantifier dependency level (`1`-indexed for original variables, `0` for closed
constants) assigned to every original or extension variable `v` in a `QEFProof Φ`. -/
def extDepLevel (Φ : PCNF) (base : Nat) (defs : List PForm) (v : Nat) : Nat :=
  lookupExtLevel Φ base (buildExtLevels Φ base defs []) v

private theorem buildExtLevels_length (Φ : PCNF) (base : Nat) (defs : List PForm) (acc : List Nat) :
    (buildExtLevels Φ base defs acc).length = acc.length + defs.length := by
  induction defs generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons D rest ih =>
      simp only [buildExtLevels, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem buildExtLevels_getD_prefix (Φ : PCNF) (base : Nat) (defs : List PForm)
    (acc : List Nat) (i : Nat) (hi : i < acc.length) :
    (buildExtLevels Φ base defs acc).getD i 0 = acc.getD i 0 := by
  induction defs generalizing acc with
  | nil => rfl
  | cons D rest ih =>
      dsimp only [buildExtLevels]
      rw [ih (acc ++ [_]) (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem pformDepLevel_congr {lvl₁ lvl₂ : Nat → Nat} (φ : PForm)
    (h : ∀ v, φ.occursIn v = true → lvl₁ v = lvl₂ v) :
    pformDepLevel lvl₁ φ = pformDepLevel lvl₂ φ := by
  induction φ with
  | var w => exact h w (decide_eq_true rfl)
  | bot => rfl
  | imp α β ih₁ ih₂ =>
      simp only [pformDepLevel]
      rw [ih₁ (fun v hv => h v (by simp [PForm.occursIn, hv])),
        ih₂ (fun v hv => h v (by simp [PForm.occursIn, hv]))]

/-- For every original variable `v < base`, `extDepLevel Φ base defs v = levelOf Φ.qprefix v + 1`. -/
theorem extDepLevel_lt_base (Φ : PCNF) (base : Nat) (defs : List PForm) {v : Nat} (hv : v < base) :
    extDepLevel Φ base defs v = levelOf Φ.qprefix v + 1 := by
  simp only [extDepLevel, lookupExtLevel, hv, ↓reduceIte]

/-- For every acyclic extension `base + j ↔ defs[j]`, `extDepLevel Φ base defs (base + j)` equals
`pformDepLevel (extDepLevel Φ base defs) defs[j]`. -/
theorem extDepLevel_ext_eq (Φ : PCNF) (base : Nat) (defs : List PForm)
    (hvalid : pefExtValid base defs) (j : Nat) (hj : j < defs.length) :
    extDepLevel Φ base defs (base + j) =
      pformDepLevel (extDepLevel Φ base defs) (defs[j]'hj) := by
  suffices haux : ∀ (ds : List PForm) (acc : List Nat),
      pefExtValid (base + acc.length) ds →
      ∀ (k : Nat) (hk : k < ds.length),
        (buildExtLevels Φ base ds acc).getD (acc.length + k) 0 =
          pformDepLevel (lookupExtLevel Φ base (buildExtLevels Φ base ds acc)) (ds[k]'hk) by
    have h0 := haux defs [] (by simpa only [List.length_nil, Nat.add_zero] using hvalid) j hj
    dsimp only [extDepLevel]
    simp only [lookupExtLevel, show ¬(base + j < base) from by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    change (buildExtLevels Φ base defs []).getD j 0 =
      pformDepLevel (lookupExtLevel Φ base (buildExtLevels Φ base defs [])) (defs[j]'hj)
    simpa only [List.length_nil, Nat.zero_add] using h0
  intro ds; induction ds with
  | nil => intro _ _ _ hk; cases hk
  | cons D rest ih =>
      intro acc hval k hk
      rcases hval with ⟨hD_lt, hrest⟩
      let acc' := acc ++ [pformDepLevel (lookupExtLevel Φ base acc) D]
      have hlen' : acc'.length = acc.length + 1 := by
        simp only [acc', List.length_append, List.length_singleton]
      cases k with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, buildExtLevels]
          have hpre := buildExtLevels_getD_prefix Φ base rest acc' acc.length (by omega)
          rw [hpre]
          have hlast : acc'.getD acc.length 0 = pformDepLevel (lookupExtLevel Φ base acc) D := by
            simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hlast]
          apply pformDepLevel_congr D
          intro v hv
          have hv_lt : v < base + acc.length :=
            Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hD_lt
          dsimp only [lookupExtLevel]
          by_cases hvb : v < base
          · simp only [hvb, ↓reduceIte]
          · simp only [hvb, ↓reduceIte]
            have hsub_lt : v - base < acc.length := by omega
            have hpre1 := buildExtLevels_getD_prefix Φ base rest acc' (v - base) (by omega)
            rw [hpre1]
            simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_append_left hsub_lt]
      | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          have hih := ih acc' (by rw [hlen', ← Nat.add_assoc]; exact hrest) k' hk'
          have hidx : acc.length + (k' + 1) = acc'.length + k' := by omega
          simpa only [buildExtLevels, List.getElem_cons_succ, hidx] using hih

private theorem pefExtValid_maxVarSucc_getElem : ∀ (base : Nat) (defs : List PForm),
    pefExtValid base defs → ∀ (j : Nat) (hj : j < defs.length),
      (defs[j]'hj).maxVarSucc ≤ base + j
  | _, [], _, _, hj => by cases hj
  | base, D :: rest, ⟨hD, hrest⟩, 0, _ => by simpa using hD
  | base, D :: rest, ⟨_, hrest⟩, j' + 1, hj => by
      have h := pefExtValid_maxVarSucc_getElem (base + 1) rest hrest j' (Nat.lt_of_succ_lt_succ hj)
      simpa only [List.getElem_cons_succ, show base + 1 + j' = base + (j' + 1) by omega] using h

/-- **Dependency Isolation for `pefExtEval`:** if two assignments `ρ₁, ρ₂` agree on all original
variables `< base` of quantifier level `< k`, then `pefExtEval base defs ρ₁` and
`pefExtEval base defs ρ₂` agree on every variable `v` with `extDepLevel Φ base defs v ≤ k`. -/
theorem pefExtEval_congr_depLevel (Φ : PCNF) (base : Nat) (defs : List PForm)
    (hvalid : pefExtValid base defs) (k : Nat) {ρ₁ ρ₂ : Nat → Bool}
    (hρ : ∀ w : Nat, w < base → levelOf Φ.qprefix w + 1 ≤ k → ρ₁ w = ρ₂ w) :
    ∀ v : Nat, v < base + defs.length → extDepLevel Φ base defs v ≤ k →
      pefExtEval base defs ρ₁ v = pefExtEval base defs ρ₂ v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv_lt hv_dep
      by_cases hvb : v < base
      · rw [pefExtEval_lt base defs ρ₁ hvb, pefExtEval_lt base defs ρ₂ hvb]
        rw [extDepLevel_lt_base Φ base defs hvb] at hv_dep
        exact hρ v hvb hv_dep
      · let j := v - base
        have hj : j < defs.length := by omega
        have hv_eq : v = base + j := by omega
        have hsat₁ := pefExtEval_satisfies base defs ρ₁ hvalid _ (mem_pefExtHyps_getElem base defs j hj)
        have hsat₂ := pefExtEval_satisfies base defs ρ₂ hvalid _ (mem_pefExtHyps_getElem base defs j hj)
        simp only [PForm.eval_iff, PForm.eval, beq_iff_eq] at hsat₁ hsat₂
        rw [hv_eq, hsat₁, hsat₂]
        have hD_dep : pformDepLevel (extDepLevel Φ base defs) (defs[j]'hj) ≤ k := by
          rw [← extDepLevel_ext_eq Φ base defs hvalid j hj, ← hv_eq]
          exact hv_dep
        have hD_max : (defs[j]'hj).maxVarSucc ≤ base + j :=
          pefExtValid_maxVarSucc_getElem base defs hvalid j hj
        apply PForm.eval_congr_occurs
        intro w hw
        have hw_lt_v : w < v := by
          have := PForm.lt_maxVarSucc_of_occursIn hw
          omega
        have hw_dep : extDepLevel Φ base defs w ≤ k :=
          (pformDepLevel_le_iff (extDepLevel Φ base defs) k (defs[j]'hj)).mp hD_dep w hw
        exact ih w hw_lt_v (by omega) hw_dep

/-- Decidable check that every variable `v` occurring in `φ` is either `u` itself or satisfies
`lvl v < uLev + 1` (the `EF + ∀-red` soundness and strategy-extraction side condition). -/
def pformVarsAllowed (u : Nat) (lvl : Nat → Nat) (uLev : Nat) : PForm → Bool
  | .var v => decide (v = u) || decide (lvl v < uLev + 1)
  | .bot => true
  | .imp α β => pformVarsAllowed u lvl uLev α && pformVarsAllowed u lvl uLev β

/-- Exact specification of `pformVarsAllowed`. -/
theorem pformVarsAllowed_iff (u : Nat) (lvl : Nat → Nat) (uLev : Nat) :
    ∀ φ : PForm, pformVarsAllowed u lvl uLev φ = true ↔
      ∀ v : Nat, φ.occursIn v = true → v = u ∨ lvl v < uLev + 1
  | .var w => by
      simp only [pformVarsAllowed, Bool.or_eq_true, decide_eq_true_eq, PForm.occursIn]
      exact ⟨fun h v hv => hv ▸ h, fun h => h w rfl⟩
  | .bot => by
      simp only [pformVarsAllowed, PForm.occursIn, Bool.false_eq_true, false_implies, implies_true]
  | .imp α β => by
      simp only [pformVarsAllowed, Bool.and_eq_true, PForm.occursIn, Bool.or_eq_true,
        pformVarsAllowed_iff u lvl uLev α, pformVarsAllowed_iff u lvl uLev β]
      exact ⟨fun ⟨h1, h2⟩ v hv => hv.elim (h1 v) (h2 v),
        fun h => ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩⟩

/-- Single derivation step in `EF + ∀-red` (and `Frege + ∀-red` when `defs = []`) over `PForm`:
either a propositional `stdPFormRules` Frege step (`hyp` or `[K, S, DN, MP]`), or a `∀-red` step
substituting Boolean constant `b` for universal variable `u`. -/
inductive QEFStep where
  | prop (s : GenFregeStep pformLang)
  | univRed (u : Nat) (b : Bool) (idx : Nat) (concl : PForm)

/-- Formula derived by a `QEFStep`. -/
def QEFStep.formula : QEFStep → PForm
  | .prop s => s.formula stdPFormRules
  | .univRed _ _ _ concl => concl

/-- Decidable local validity of a `QEFStep` relative to `Φ`, extension block `(base, defs)`, and
prior derived lines `prev`. -/
def QEFStep.isValid (Φ : PCNF) (base : Nat) (defs : List PForm) (prev : List PForm) :
    QEFStep → Bool
  | .prop s =>
      s.isValid (pefExtHyps base defs ++ pcnfMatrixPForms Φ) stdPFormRules prev &&
      decide ((s.formula stdPFormRules).maxVarSucc ≤ base + defs.length)
  | .univRed u b idx concl =>
      match prev[idx]? with
      | none => false
      | some φ₀ =>
          (quantOf Φ.qprefix u == some .univ) &&
          pformVarsAllowed u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) φ₀ &&
          decide (concl = pformSubstBool u b φ₀)

/-- Execute a list of `QEFStep`s starting from `prev`, accumulating all derived `PForm` lines. -/
def qefRun (prev : List PForm) : List QEFStep → List PForm
  | [] => prev
  | s :: ss => qefRun (prev ++ [s.formula]) ss

/-- Sequential validity checker for a list of `QEFStep`s. -/
def qefStepsValid (Φ : PCNF) (base : Nat) (defs : List PForm) (prev : List PForm) :
    List QEFStep → Bool
  | [] => true
  | s :: ss => s.isValid Φ base defs prev && qefStepsValid Φ base defs (prev ++ [s.formula]) ss

/-- `qefRun prev ss` equals `prev ++ ss.map QEFStep.formula`. -/
theorem qefRun_eq_append_map (prev : List PForm) (ss : List QEFStep) :
    qefRun prev ss = prev ++ ss.map QEFStep.formula := by
  induction ss generalizing prev with
  | nil => exact (List.append_nil prev).symm
  | cons s ss ih =>
      rw [qefRun, ih, List.map_cons, List.append_assoc, List.singleton_append]

/-- `qefRun [] ss` equals `ss.map QEFStep.formula`. -/
theorem qefRun_nil_eq_map (ss : List QEFStep) :
    qefRun [] ss = ss.map QEFStep.formula := by
  rw [qefRun_eq_append_map, List.nil_append]

/-- Append law for `qefRun`. -/
theorem qefRun_append (prev : List PForm) (s₁ s₂ : List QEFStep) :
    qefRun prev (s₁ ++ s₂) = qefRun (qefRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, qefRun, ih]

/-- Append law for `qefStepsValid`. -/
theorem qefStepsValid_append (Φ : PCNF) (base : Nat) (defs : List PForm) (prev : List PForm)
    (s₁ s₂ : List QEFStep) :
    qefStepsValid Φ base defs prev (s₁ ++ s₂) =
      (qefStepsValid Φ base defs prev s₁ && qefStepsValid Φ base defs (qefRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, qefStepsValid, qefRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, qefStepsValid, qefRun, ih, Bool.and_assoc]

/-- **`EF + ∀-red` Refutation (`QEFProof Φ`):**
Extended Frege over `PForm` with acyclic quantifier-level-tracked extension variables
`e_{base+j} ↔ defs[j]` and sound universal reduction `∀-red`, deriving `PForm.bot`. -/
structure QEFProof (Φ : PCNF) where
  base : Nat
  base_ge : pcnfVarBound Φ ≤ base
  defs : List PForm
  extValid : pefExtValid base defs
  steps : List QEFStep
  valid : qefStepsValid Φ base defs [] steps = true
  nonempty : steps ≠ []
  last_bot : (steps.getLast nonempty).formula = PForm.bot

/-- Total formula symbol size of a `QEFProof Φ`: extension axioms plus all derived lines, plus `1`. -/
def QEFProof.proofSize {Φ : PCNF} (π : QEFProof Φ) : Nat :=
  PForm.listFormSize (pefExtHyps π.base π.defs) +
    (π.steps.map QEFStep.formula).foldl (fun acc φ => acc + φ.formSize) 0 + 1

/-- **`Frege + ∀-red` Refutation (`QFregeProof Φ`):**
Unrestricted Hilbert Frege over `PForm` (`defs = []`) extended with `∀-red`, deriving `PForm.bot`. -/
structure QFregeProof (Φ : PCNF) where
  steps : List QEFStep
  valid : qefStepsValid Φ (pcnfVarBound Φ) [] [] steps = true
  nonempty : steps ≠ []
  last_bot : (steps.getLast nonempty).formula = PForm.bot

/-- Total formula symbol size of a `QFregeProof Φ`. -/
def QFregeProof.proofSize {Φ : PCNF} (π : QFregeProof Φ) : Nat :=
  (π.steps.map QEFStep.formula).foldl (fun acc φ => acc + φ.formSize) 0 + 1

/-- Embed any `QFregeProof Φ` into `QEFProof Φ` with zero extension definitions and equal size. -/
def QFregeProof.toQEF {Φ : PCNF} (π : QFregeProof Φ) : QEFProof Φ where
  base := pcnfVarBound Φ
  base_ge := Nat.le_refl _
  defs := []
  extValid := trivial
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_bot := π.last_bot

/-- Embedding `Frege + ∀-red` into `EF + ∀-red` preserves `proofSize` identically. -/
@[simp] theorem QFregeProof.toQEF_proofSize {Φ : PCNF} (π : QFregeProof Φ) :
    π.toQEF.proofSize = π.proofSize := by
  simp [QFregeProof.toQEF, QEFProof.proofSize, QFregeProof.proofSize, pefExtHyps, PForm.listFormSize]

/-! ## Section 2: Unconditional Soundness of `C-Frege + ∀-red` -/

private theorem qpktStep_sound_existStrategy {Φ : PCNF} (E : ExistStrategy Φ) (hE : E.satisfies)
    {prev : List (PKTSequent (pcnfVarBound Φ))} {s : QPKTStep Φ}
    (hprev : ∀ S ∈ prev, ∀ α : QAssign, S.eval (qAssignToFin (E.playAssign α)) = true)
    (hv : s.isValid Φ prev = true) :
    ∀ α : QAssign, s.sequent.eval (qAssignToFin (E.playAssign α)) = true := by
  intro α
  cases s with
  | prop ps =>
      dsimp only [QPKTStep.isValid, QPKTStep.sequent] at hv ⊢
      have hcnf : PigeonholeTreeResolution.CNF.eval (pcnfToCNF Φ)
          (qAssignToFin (E.playAssign α)) = true := by
        rw [eval_pcnfToCNF]; exact hE α
      exact PKTStep.sound hv hcnf (fun S hS => hprev S hS α)
  | univRed u b idx concl =>
      dsimp only [QPKTStep.isValid, QPKTStep.sequent] at hv ⊢
      rcases hget : prev[idx]? with _ | S₀ <;> rw [hget] at hv
      · cases hv
      · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq] at hv
        obtain ⟨⟨hu_univ, hlev⟩, rfl⟩ := hv
        let α' : QAssign := updateAssign α u.val b
        have hS₀ := hprev S₀ (List.mem_of_getElem? hget) α'
        rw [eval_pktSeqSubstVar]
        rw [← hS₀]
        apply pktSeq_eval_congr_occurs S₀
        intro v hv_occ
        have hv_fin : v ∈ List.finRange (pcnfVarBound Φ) := List.mem_finRange v
        have hv_le : levelOf Φ.qprefix v.val ≤ levelOf Φ.qprefix u.val := by
          rcases hlev v hv_fin with hno | hle
          · rw [hv_occ] at hno; cases hno
          · exact hle
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, qAssignToFin, ExistStrategy.playAssign, hu_univ]
          simp only [show (some Quant.univ == some Quant.exist) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, α', updateAssign_self]
        · have hval_ne : v.val ≠ u.val := fun heq => hvu (Fin.ext heq)
          simp only [hvu, ↓reduceIte, qAssignToFin, ExistStrategy.playAssign]
          cases hqv : quantOf Φ.qprefix v.val with
          | none =>
              simp only [show (none == some Quant.exist) = false from rfl, Bool.false_eq_true,
                ↓reduceIte, α', updateAssign_ne _ hval_ne]
          | some q =>
              cases q with
              | univ =>
                  simp only [show (some Quant.univ == some Quant.exist) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte, α', updateAssign_ne _ hval_ne]
              | exist =>
                  simp only [beq_self_eq_true, ↓reduceIte]
                  have hv_lt : levelOf Φ.qprefix v.val < levelOf Φ.qprefix u.val := by
                    have hne_lev : levelOf Φ.qprefix v.val ≠ levelOf Φ.qprefix u.val := fun heq =>
                      hval_ne (levelOf_inj_of_nodup Φ.wf_prefix
                        (mem_vars_of_quantOf_eq_some hqv)
                        (mem_vars_of_quantOf_eq_some hu_univ) heq)
                    omega
                  exact E.respects_prefix v.val hqv α α' fun w _ hw_lt =>
                    (updateAssign_ne α (fun heq => by rw [heq] at hw_lt; omega) b).symm

private theorem qpktSteps_sound_existStrategy {Φ : PCNF} (E : ExistStrategy Φ) (hE : E.satisfies) :
    ∀ (steps : List (QPKTStep Φ)) (prev : List (PKTSequent (pcnfVarBound Φ))),
      qpktStepsValid Φ prev steps = true →
      (∀ S ∈ prev, ∀ α : QAssign, S.eval (qAssignToFin (E.playAssign α)) = true) →
      ∀ S ∈ qpktRun prev steps, ∀ α : QAssign, S.eval (qAssignToFin (E.playAssign α)) = true
  | [], _, _, hprev, S, hS, α => hprev S hS α
  | s :: ss, prev, hv, hprev, S, hS, α => by
      simp only [qpktStepsValid, Bool.and_eq_true] at hv
      refine qpktSteps_sound_existStrategy E hE ss (prev ++ [s.sequent]) hv.2 (fun T hT => ?_) S hS α
      rcases List.mem_append.mp hT with h1 | h2
      · exact hprev T h1
      · rw [List.mem_singleton.mp h2]
        exact qpktStep_sound_existStrategy E hE hprev hv.1

/-- **Unconditional Soundness of `TC⁰-Frege + ∀-red`:**
Every `QTC0FregeProof d Φ` refutation certifies `evalPCNF Φ = false`. -/
theorem qTC0Frege_sound {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ) :
    evalPCNF Φ = false := by
  cases hev : evalPCNF Φ with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨E, hE⟩ := (evalPCNF_eq_true_iff_exists_existStrategy Φ).mp hev
      have hall := qpktSteps_sound_existStrategy E hE π.steps [] π.valid (fun _ h => by cases h)
      have hlast_mem : (π.steps.getLast π.nonempty).sequent ∈ qpktRun [] π.steps := by
        rw [qpktRun_nil_eq_map]
        exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
      have hbot := hall _ hlast_mem (fun _ => false)
      rw [π.last_empty] at hbot
      cases hbot

/-- **Unconditional Soundness of `AC⁰-Frege + ∀-red`:**
Every `QAC0FregeProof d Φ` refutation certifies `evalPCNF Φ = false`. -/
theorem qAC0Frege_sound {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ) :
    evalPCNF Φ = false :=
  qTC0Frege_sound π.toQTC0Frege

private theorem maxVarSucc_pformSubstBool_le {u N : Nat} (b : Bool) :
    ∀ {φ : PForm}, φ.maxVarSucc ≤ N → (pformSubstBool u b φ).maxVarSucc ≤ N
  | .var w, h => by
      dsimp only [pformSubstBool, PForm.subst]
      by_cases hwu : w = u
      · subst hwu; cases b <;> simp [PForm.top, PForm.maxVarSucc]
      · simpa [hwu] using h
  | .bot, _ => Nat.zero_le N
  | .imp α β, h => by
      simp only [PForm.maxVarSucc, Nat.max_le] at h
      simp only [pformSubstBool, PForm.subst, PForm.maxVarSucc, Nat.max_le]
      exact ⟨maxVarSucc_pformSubstBool_le b h.1, maxVarSucc_pformSubstBool_le b h.2⟩

private theorem qefStep_sound_existStrategy {Φ : PCNF} {base : Nat} (hge : pcnfVarBound Φ ≤ base)
    {defs : List PForm} (hvalid : pefExtValid base defs)
    (E : ExistStrategy Φ) (hE : E.satisfies)
    {prev : List PForm} {s : QEFStep}
    (hprev_max : ∀ φ ∈ prev, φ.maxVarSucc ≤ base + defs.length)
    (hprev : ∀ φ ∈ prev, ∀ α : QAssign, φ.eval (pefExtEval base defs (E.playAssign α)) = true)
    (hv : s.isValid Φ base defs prev = true) :
    s.formula.maxVarSucc ≤ base + defs.length ∧
      ∀ α : QAssign, s.formula.eval (pefExtEval base defs (E.playAssign α)) = true := by
  cases s with
  | prop gs =>
      simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨hv.2, fun α => ?_⟩
      let ρ := pefExtEval base defs (E.playAssign α)
      have hhyps : ∀ h ∈ pefExtHyps base defs ++ pcnfMatrixPForms Φ, pformLang.eval ρ h = true := by
        intro h hm
        rcases List.mem_append.mp hm with hext | hmat
        · exact pefExtEval_satisfies base defs (E.playAssign α) hvalid h hext
        · have hmv := Nat.le_trans (pcnfMatrixPForms_maxVarSucc_le Φ h hmat) hge
          have hcongr : h.eval ρ = h.eval (E.playAssign α) :=
            PForm.eval_congr_occurs h fun v hv_occ =>
              pefExtEval_lt base defs (E.playAssign α)
                (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hmv)
          rw [show pformLang.eval ρ h = h.eval ρ from rfl, hcongr]
          exact (pcnfMatrixPForms_eval_iff Φ (E.playAssign α)).mpr (hE α) h hmat
      exact genFregeStep_sound stdPFormRules_sound hv.1 hhyps fun i hi => by
        have hi' : i < prev.length := hi
        change (prev.getD i PForm.bot).eval ρ = true
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact hprev _ (List.getElem_mem hi') α
  | univRed u b idx concl =>
      dsimp only [QEFStep.isValid, QEFStep.formula] at hv ⊢
      rcases hget : prev[idx]? with _ | φ₀ <;> rw [hget] at hv
      · cases hv
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
        obtain ⟨⟨hu_univ, hall⟩, rfl⟩ := hv
        have hφ₀_mem := List.mem_of_getElem? hget
        have hφ₀_max := hprev_max φ₀ hφ₀_mem
        refine ⟨maxVarSucc_pformSubstBool_le b hφ₀_max, fun α => ?_⟩
        let α' : QAssign := updateAssign α u b
        have hφ₀ := hprev φ₀ hφ₀_mem α'
        rw [eval_pformSubstBool, ← hφ₀]
        apply PForm.eval_congr_occurs φ₀
        intro v hv_occ
        have hv_lt_tot : v < base + defs.length :=
          Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hφ₀_max
        rcases (pformVarsAllowed_iff u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) φ₀).mp hall v
            hv_occ with heq_vu | hv_dep
        · subst heq_vu
          have hv_lt : v < base :=
            Nat.lt_of_lt_of_le
              (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu_univ)) hge
          rw [updateAssign_self, pefExtEval_lt base defs (E.playAssign α') hv_lt]
          dsimp only [ExistStrategy.playAssign]
          rw [hu_univ]
          simp only [show (some Quant.univ == some Quant.exist) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, α', updateAssign_self]
        · have hv_ne : v ≠ u := by
            intro heq; subst heq
            have hv_lt : v < base :=
              Nat.lt_of_lt_of_le
                (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hu_univ)) hge
            rw [extDepLevel_lt_base Φ base defs hv_lt] at hv_dep
            omega
          rw [updateAssign_ne _ hv_ne]
          apply pefExtEval_congr_depLevel Φ base defs hvalid (levelOf Φ.qprefix u)
            (fun w _ hw_lev => ?_) v hv_lt_tot (by omega)
          have hwu : w ≠ u := by
            intro heq; subst heq; omega
          dsimp only [ExistStrategy.playAssign]
          cases hqw : quantOf Φ.qprefix w with
          | none =>
              simp only [show (none == some Quant.exist) = false from rfl, Bool.false_eq_true,
                ↓reduceIte, α', updateAssign_ne _ hwu]
          | some q =>
              cases q with
              | univ =>
                  simp only [show (some Quant.univ == some Quant.exist) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte, α', updateAssign_ne _ hwu]
              | exist =>
                  simp only [beq_self_eq_true, ↓reduceIte]
                  exact E.respects_prefix w hqw α α' fun z _ hz_lt =>
                    (updateAssign_ne α (fun heq => by rw [heq] at hz_lt; omega) b).symm

private theorem qefSteps_sound_existStrategy {Φ : PCNF} {base : Nat} (hge : pcnfVarBound Φ ≤ base)
    {defs : List PForm} (hvalid : pefExtValid base defs)
    (E : ExistStrategy Φ) (hE : E.satisfies) :
    ∀ (steps : List QEFStep) (prev : List PForm),
      qefStepsValid Φ base defs prev steps = true →
      (∀ φ ∈ prev, φ.maxVarSucc ≤ base + defs.length) →
      (∀ φ ∈ prev, ∀ α : QAssign, φ.eval (pefExtEval base defs (E.playAssign α)) = true) →
      ∀ φ ∈ qefRun prev steps, ∀ α : QAssign, φ.eval (pefExtEval base defs (E.playAssign α)) = true
  | [], _, _, _, hprev, φ, hφ, α => hprev φ hφ α
  | s :: ss, prev, hv, hpm, hprev, φ, hφ, α => by
      simp only [qefStepsValid, Bool.and_eq_true] at hv
      have hs := qefStep_sound_existStrategy hge hvalid E hE hpm hprev hv.1
      refine qefSteps_sound_existStrategy hge hvalid E hE ss (prev ++ [s.formula]) hv.2
        (fun ψ hψ => ?_) (fun ψ hψ => ?_) φ hφ α
      · rcases List.mem_append.mp hψ with h1 | h2
        · exact hpm ψ h1
        · rw [List.mem_singleton.mp h2]; exact hs.1
      · rcases List.mem_append.mp hψ with h1 | h2
        · exact hprev ψ h1
        · rw [List.mem_singleton.mp h2]; exact hs.2

/-- **Unconditional Soundness of `EF + ∀-red` (`[propext, Quot.sound]`):**
Every `QEFProof Φ` refutation certifies `evalPCNF Φ = false`. -/
theorem qEF_sound {Φ : PCNF} (π : QEFProof Φ) : evalPCNF Φ = false := by
  cases hev : evalPCNF Φ with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨E, hE⟩ := (evalPCNF_eq_true_iff_exists_existStrategy Φ).mp hev
      have hall := qefSteps_sound_existStrategy π.base_ge π.extValid E hE π.steps [] π.valid
        (fun _ h => by cases h) (fun _ h => by cases h)
      have hlast_mem : (π.steps.getLast π.nonempty).formula ∈ qefRun [] π.steps := by
        rw [qefRun_nil_eq_map]
        exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
      have hbot := hall _ hlast_mem (fun _ => false)
      rw [π.last_bot] at hbot
      cases hbot

/-- **Unconditional Soundness of `Frege + ∀-red` (`[propext, Quot.sound]`):**
Every `QFregeProof Φ` refutation certifies `evalPCNF Φ = false`. -/
theorem qFrege_sound {Φ : PCNF} (π : QFregeProof Φ) : evalPCNF Φ = false :=
  qEF_sound π.toQEF

/-! ## Section 3: Theorem 1 — BBCJ Round-by-Round `∀`-Strategy Extraction -/

/-! ### Part 3A: Semantic Round-by-Round `∀`-Strategy Extraction (`QPKT` and `QEF`) -/

/-- Scan `steps` for the first `∀-red` step on universal variable `u` whose derived sequent
evaluates to `false` under `a`, returning its substituted Boolean constant `b` (or `none`). -/
def firstFalsifiedQPKT {Φ : PCNF} (u : Nat) (a : QAssign) : List (QPKTStep Φ) → Option Bool
  | [] => none
  | s :: ss =>
      match s with
      | .univRed u' b _ concl =>
          if u'.val = u && !concl.eval (qAssignToFin a) then some b
          else firstFalsifiedQPKT u a ss
      | .prop _ => firstFalsifiedQPKT u a ss

private theorem mem_prefixVars_append {P₁ P₂ : Prefix} {v : Nat}
    (h : v ∈ prefixVars (P₁ ++ P₂)) : v ∈ prefixVars P₁ ∨ v ∈ prefixVars P₂ :=
  List.mem_append.mp (by simpa only [prefixVars, List.map_append] using h)

/-- Every `QPKTStep` at index `i < steps.length` in a valid `QPKT` trace satisfies `isValid`
against the prefix of earlier sequents `steps.take i`. -/
theorem qpktStepsValid_getElem {Φ : PCNF} :
    ∀ (steps : List (QPKTStep Φ)) (prev : List (PKTSequent (pcnfVarBound Φ))),
      qpktStepsValid Φ prev steps = true →
      ∀ (i : Nat) (hi : i < steps.length),
        (steps[i]'hi).isValid Φ (prev ++ (steps.take i).map QPKTStep.sequent) = true
  | [], _, _, _, hi => by cases hi
  | s :: ss, prev, hv, 0, _ => by
      simp only [qpktStepsValid, Bool.and_eq_true] at hv
      simpa only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] using hv.1
  | s :: ss, prev, hv, i + 1, hi => by
      simp only [qpktStepsValid, Bool.and_eq_true] at hv
      have ih := qpktStepsValid_getElem ss (prev ++ [s.sequent]) hv.2 i (Nat.lt_of_succ_lt_succ hi)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using ih

private theorem qpktStep_univRed_vars_lt {Φ : PCNF} {prev : List (PKTSequent (pcnfVarBound Φ))}
    {u : Fin (pcnfVarBound Φ)} {b : Bool} {idx : Nat} {concl : PKTSequent (pcnfVarBound Φ)}
    (hv : (QPKTStep.univRed u b idx concl).isValid Φ prev = true) :
    quantOf Φ.qprefix u.val = some .univ ∧
    (∃ S₀, prev[idx]? = some S₀ ∧ concl = pktSeqSubstVar u b S₀ ∧
      ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v S₀ = true →
        levelOf Φ.qprefix v.val ≤ levelOf Φ.qprefix u.val) ∧
    (∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v concl = true →
      levelOf Φ.qprefix v.val < levelOf Φ.qprefix u.val) := by
  dsimp only [QPKTStep.isValid] at hv
  cases hget : prev[idx]? with
  | none => rw [hget] at hv; cases hv
  | some S₀ =>
      rw [hget] at hv
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at hv
      obtain ⟨⟨hu, hlev⟩, rfl⟩ := hv
      have hS₀_le : ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v S₀ = true →
          levelOf Φ.qprefix v.val ≤ levelOf Φ.qprefix u.val := by
        intro v hv_occ
        rcases hlev v (List.mem_finRange v) with hno | hle
        · rw [hv_occ] at hno; cases hno
        · exact hle
      refine ⟨hu, ⟨S₀, rfl, rfl, hS₀_le⟩, fun v hv_occ => ?_⟩
      by_cases hvu : v = u
      · subst hvu; rw [pktSeqOccursIn_substVar_self] at hv_occ; cases hv_occ
      · rw [pktSeqOccursIn_substVar_of_ne hvu] at hv_occ
        have hle := hS₀_le v hv_occ
        have hv_ne : v.val ≠ u.val := fun h => hvu (Fin.ext h)
        have hu_mem : u.val ∈ prefixVars Φ.qprefix := mem_vars_of_quantOf_eq_some hu
        have hu_lt : levelOf Φ.qprefix u.val < Φ.qprefix.length :=
          levelOf_lt_length_iff_mem_vars.mpr hu_mem
        have hv_lt_len : levelOf Φ.qprefix v.val < Φ.qprefix.length := Nat.lt_of_le_of_lt hle hu_lt
        have hv_mem : v.val ∈ prefixVars Φ.qprefix :=
          levelOf_lt_length_iff_mem_vars.mp hv_lt_len
        have hne_lev : levelOf Φ.qprefix v.val ≠ levelOf Φ.qprefix u.val := fun heq =>
          hv_ne (levelOf_inj_of_nodup Φ.wf_prefix hv_mem hu_mem heq)
        omega

/-- Exact index characterization of `firstFalsifiedQPKT`: returns `some b` iff there exists a
smallest `i < steps.length` whose step is `univRed u' b _ concl` with `u'.val = u` and
`concl.eval (qAssignToFin a) = false`. -/
theorem firstFalsifiedQPKT_spec {Φ : PCNF} (u : Nat) (a : QAssign) :
    ∀ steps : List (QPKTStep Φ),
      (match firstFalsifiedQPKT u a steps with
       | none =>
           ∀ (i : Nat) (hi : i < steps.length),
             match steps[i]'hi with
             | .univRed u' _ _ concl => u'.val = u → concl.eval (qAssignToFin a) = true
             | .prop _ => True
       | some b =>
           ∃ (i : Nat) (hi : i < steps.length) (u' : Fin (pcnfVarBound Φ)) (idx : Nat)
             (concl : PKTSequent (pcnfVarBound Φ)),
             steps[i]'hi = .univRed u' b idx concl ∧
             u'.val = u ∧
             concl.eval (qAssignToFin a) = false ∧
             ∀ (j : Nat) (hj : j < i),
               match steps[j]'(Nat.lt_trans hj hi) with
               | .univRed u'' _ _ c'' => u''.val = u → c''.eval (qAssignToFin a) = true
               | .prop _ => True)
  | [] => fun _ hi => by cases hi
  | s :: ss => by
      cases s with
      | prop ps =>
          dsimp only [firstFalsifiedQPKT]
          have ih := firstFalsifiedQPKT_spec u a ss
          cases hf : firstFalsifiedQPKT u a ss with
          | none =>
              rw [hf] at ih
              intro i hi
              cases i with
              | zero => trivial
              | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
          | some b =>
              rw [hf] at ih
              obtain ⟨i, hi, u', idx, concl, hget, hu', hfal, hmin⟩ := ih
              refine ⟨i + 1, Nat.succ_lt_succ hi, u', idx, concl, hget, hu', hfal, ?_⟩
              intro j hj
              cases j with
              | zero => trivial
              | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)
      | univRed u' b idx concl =>
          dsimp only [firstFalsifiedQPKT]
          cases hcond : (u'.val = u && !concl.eval (qAssignToFin a)) with
          | true =>
              simp only [hcond, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
              exact ⟨0, Nat.zero_lt_succ _, u', idx, concl, rfl, hcond.1, hcond.2,
                fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
          | false =>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              have h0_ok : u'.val = u → concl.eval (qAssignToFin a) = true := by
                intro heq
                cases hev : concl.eval (qAssignToFin a) with
                | true => rfl
                | false =>
                    rw [decide_eq_true heq, hev] at hcond; cases hcond
              have ih := firstFalsifiedQPKT_spec u a ss
              cases hf : firstFalsifiedQPKT u a ss with
              | none =>
                  rw [hf] at ih
                  intro i hi
                  cases i with
                  | zero => exact h0_ok
                  | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
              | some b' =>
                  rw [hf] at ih
                  obtain ⟨i, hi, u'', idx'', concl'', hget, hu'', hfal, hmin⟩ := ih
                  refine ⟨i + 1, Nat.succ_lt_succ hi, u'', idx'', concl'', hget, hu'', hfal, ?_⟩
                  intro j hj
                  cases j with
                  | zero => exact h0_ok
                  | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)

private theorem firstFalsifiedQPKT_congr {Φ : PCNF} {steps : List (QPKTStep Φ)}
    (hsteps : ∀ s ∈ steps, ∀ u' b idx concl, s = .univRed u' b idx concl →
      ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v concl = true →
        levelOf Φ.qprefix v.val < levelOf Φ.qprefix u'.val)
    {u : Nat} {a₁ a₂ : QAssign}
    (hag : ∀ w : Nat, levelOf Φ.qprefix w < levelOf Φ.qprefix u → a₁ w = a₂ w) :
    firstFalsifiedQPKT u a₁ steps = firstFalsifiedQPKT u a₂ steps := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
      have ih' := ih (fun s' hs' => hsteps s' (List.mem_cons_of_mem _ hs'))
      cases s with
      | prop _ => exact ih'
      | univRed u' b idx concl =>
          dsimp only [firstFalsifiedQPKT]
          by_cases hu' : u'.val = u
          · have hev : concl.eval (qAssignToFin a₁) = concl.eval (qAssignToFin a₂) := by
              apply pktSeq_eval_congr_occurs concl
              intro v hv
              have hlt := hsteps _ List.mem_cons_self u' b idx concl rfl v hv
              rw [hu'] at hlt
              exact hag v.val hlt
            simp only [hu', decide_true, Bool.true_and, hev, ih']
          · simp only [decide_eq_false hu', Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih']

/-- Round-by-round universal strategy evaluator extracted from a `QPKT` refutation trace `steps`,
walking prefix suffix `P` left-to-right from partial play assignment `cur`. -/
def extractQPKTRespAux {Φ : PCNF} (steps : List (QPKTStep Φ)) :
    Prefix → QAssign → Nat → QAssign → Bool
  | [], _, _, _ => false
  | (.exist, x) :: rest, cur, targetU, e =>
      extractQPKTRespAux steps rest (updateAssign cur x (e x)) targetU e
  | (.univ, u) :: rest, cur, targetU, e =>
      let b := (firstFalsifiedQPKT u cur steps).getD false
      if targetU = u then b
      else extractQPKTRespAux steps rest (updateAssign cur u b) targetU e

private theorem extractQPKTRespAux_congr {Φ : PCNF} {steps : List (QPKTStep Φ)}
    (hsteps : ∀ s ∈ steps, ∀ u' b idx concl, s = .univRed u' b idx concl →
      ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v concl = true →
        levelOf Φ.qprefix v.val < levelOf Φ.qprefix u'.val)
    (P₁ P₂ : Prefix) (heqP : Φ.qprefix = P₁ ++ P₂)
    {cur₁ cur₂ : QAssign}
    (hcur : ∀ w : Nat, levelOf Φ.qprefix w < P₁.length → cur₁ w = cur₂ w)
    {targetU : Nat} (htU : quantOf Φ.qprefix targetU = some .univ)
    (htU_in : targetU ∈ prefixVars P₂)
    {e₁ e₂ : QAssign} (he : AgreeBeforeExist Φ.qprefix targetU e₁ e₂) :
    extractQPKTRespAux steps P₂ cur₁ targetU e₁ = extractQPKTRespAux steps P₂ cur₂ targetU e₂ := by
  induction P₂ generalizing P₁ cur₁ cur₂ with
  | nil => cases htU_in
  | cons hd rest ih =>
      have hnd : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        have h1 := Φ.wf_prefix; rw [heqP] at h1; simpa only [prefixVars, List.map_append] using h1
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have heqP' : Φ.qprefix = (P₁ ++ [hd]) ++ rest := by
        rw [heqP, List.append_assoc, List.singleton_append]
      rcases hd with ⟨q, w⟩
      have hlev_w : levelOf Φ.qprefix w = P₁.length := by
        rw [heqP, levelOf_append_right hw_not_P₁]
        simp only [levelOf, ↓reduceIte, Nat.add_zero]
      have hqw : quantOf Φ.qprefix w = some q := by
        rw [heqP, quantOf_append_right hw_not_P₁]
        simp only [quantOf, ↓reduceIte]
      have hupd_cur : ∀ b₁ b₂ : Bool, b₁ = b₂ →
          ∀ z : Nat, levelOf Φ.qprefix z < (P₁ ++ [(q, w)]).length →
            updateAssign cur₁ w b₁ z = updateAssign cur₂ w b₂ z := by
        intro b₁ b₂ hb z hz
        simp only [List.length_append, List.length_singleton] at hz
        by_cases hzw : z = w
        · subst hzw; simp only [updateAssign_self, hb]
        · rw [updateAssign_ne _ hzw, updateAssign_ne _ hzw]
          have hne_lev : levelOf Φ.qprefix z ≠ P₁.length := by
            intro hzl
            have hplen : Φ.qprefix.length = P₁.length + (rest.length + 1) := by
              rw [heqP, List.length_append, List.length_cons]
            have hz_lt : levelOf Φ.qprefix z < Φ.qprefix.length := by omega
            have hz_mem := levelOf_lt_length_iff_mem_vars.mp hz_lt
            have hw_mem := mem_vars_of_quantOf_eq_some hqw
            exact hzw (levelOf_inj_of_nodup Φ.wf_prefix hz_mem hw_mem (hzl.trans hlev_w.symm))
          exact hcur z (by omega)
      cases q with
      | exist =>
          dsimp only [extractQPKTRespAux]
          have htw_ne : targetU ≠ w := fun heq => by
            subst heq; rw [hqw] at htU; cases htU
          have htU_rest : targetU ∈ prefixVars rest :=
            (List.mem_cons.mp htU_in).resolve_left htw_ne
          have htU_gt : P₁.length < levelOf Φ.qprefix targetU := by
            have htU_not_P₁ : targetU ∉ prefixVars P₁ := fun hm =>
              (List.nodup_append.mp hnd).2.2 targetU hm targetU htU_in rfl
            rw [heqP, levelOf_append_right htU_not_P₁]
            simp only [levelOf, htw_ne, ↓reduceIte]; omega
          have he_w : e₁ w = e₂ w := he w hqw (by omega)
          exact ih (P₁ ++ [(.exist, w)]) heqP' (hupd_cur _ _ he_w) htU_rest
      | univ =>
          dsimp only [extractQPKTRespAux]
          have hff : firstFalsifiedQPKT w cur₁ steps = firstFalsifiedQPKT w cur₂ steps :=
            firstFalsifiedQPKT_congr hsteps fun z hz => hcur z (by omega)
          rw [hff]
          by_cases htw : targetU = w
          · simp only [htw, ↓reduceIte]
          · simp only [htw, ↓reduceIte]
            have htU_rest : targetU ∈ prefixVars rest :=
              (List.mem_cons.mp htU_in).resolve_left htw
            exact ih (P₁ ++ [(.univ, w)]) heqP' (hupd_cur _ _ rfl) htU_rest

private theorem qpktSteps_all_univRed_vars_lt {Φ : PCNF} {steps : List (QPKTStep Φ)}
    (hv : qpktStepsValid Φ [] steps = true) :
    ∀ s ∈ steps, ∀ u' b idx concl, s = .univRed u' b idx concl →
      ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v concl = true →
        levelOf Φ.qprefix v.val < levelOf Φ.qprefix u'.val := by
  intro s hs u' b idx concl hseq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hvi := qpktStepsValid_getElem steps [] hv i hi
  rw [hseq] at hvi
  exact (qpktStep_univRed_vars_lt hvi).2.2

/-- Constructive causal `UnivStrategy Φ` extracted round-by-round from any `QTC0FregeProof d Φ`. -/
def extractQPKTStrategy {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ) : UnivStrategy Φ where
  resp u e := extractQPKTRespAux π.steps Φ.qprefix (fun _ => false) u e
  respects_prefix _u hu _a₁ _a₂ hag :=
    extractQPKTRespAux_congr (qpktSteps_all_univRed_vars_lt π.valid)
      [] Φ.qprefix (List.nil_append _).symm
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) hu (mem_vars_of_quantOf_eq_some hu) hag

/-- Exact BBCJ round-by-round invariant for `QPKT` strategy extraction at prefix depth `k`:
there exists a step index `t < steps.length` whose sequent only mentions variables of level `< k`
and evaluates to `false` under `cur`, while every `∀-red` step `i ≤ t` on a universal variable of
level `< k` evaluates to `true` under `cur`. -/
private def QPKTExtractInv {Φ : PCNF} (steps : List (QPKTStep Φ)) (k : Nat) (cur : QAssign) : Prop :=
  ∃ (t : Nat) (ht : t < steps.length),
    (∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v (steps[t]'ht).sequent = true →
      levelOf Φ.qprefix v.val < k) ∧
    (steps[t]'ht).sequent.eval (qAssignToFin cur) = false ∧
    (∀ (i : Nat) (hi : i < steps.length), i ≤ t →
      match steps[i]'hi with
      | .univRed u' _ _ concl => levelOf Φ.qprefix u'.val < k → concl.eval (qAssignToFin cur) = true
      | .prop _ => True)

private theorem updateAssign_prefix_agree {Φ : PCNF} {P₁ : Prefix} {q qTarget : Quant} {w : Nat}
    {cur f : QAssign} {b : Bool} (hw_not : w ∉ prefixVars P₁)
    (hqw : quantOf Φ.qprefix w = some q)
    (hprev : ∀ v ∈ prefixVars P₁, quantOf Φ.qprefix v = some qTarget → cur v = f v)
    (hself : q = qTarget → b = f w) :
    ∀ v ∈ prefixVars (P₁ ++ [(q, w)]),
      quantOf Φ.qprefix v = some qTarget → updateAssign cur w b v = f v := by
  intro v hv hqv
  rcases mem_prefixVars_append hv with hv1 | hv2
  · rw [updateAssign_ne _ (fun (h : v = w) => hw_not (h ▸ hv1))]
    exact hprev v hv1 hqv
  · have hvw : v = w := by
      simpa only [prefixVars, List.map_singleton, List.mem_singleton] using hv2
    subst hvw
    rw [hqw] at hqv
    obtain rfl : q = qTarget := Option.some.inj hqv
    rw [updateAssign_self]
    exact hself rfl

private theorem qpktExtract_prefix_walk {Φ : PCNF} {steps : List (QPKTStep Φ)}
    (hval : qpktStepsValid Φ [] steps = true) (e : QAssign) :
    ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ → ∀ (cur : QAssign),
      (∀ v ∈ prefixVars P₁, quantOf Φ.qprefix v = some .exist → cur v = e v) →
      (∀ v ∈ prefixVars P₁, quantOf Φ.qprefix v = some .univ →
        cur v = extractQPKTRespAux steps Φ.qprefix (fun _ => false) v e) →
      (∀ v ∈ prefixVars P₂, quantOf Φ.qprefix v = some .univ →
        extractQPKTRespAux steps P₂ cur v e =
          extractQPKTRespAux steps Φ.qprefix (fun _ => false) v e) →
      QPKTExtractInv steps P₁.length cur →
      evalMatrix Φ.matrix (fun v =>
        if quantOf Φ.qprefix v == some .univ then
          extractQPKTRespAux steps Φ.qprefix (fun _ => false) v e
        else e v) = false := by
  intro P₁ P₂; induction P₂ generalizing P₁ with
  | nil =>
      intro heqP cur hcurE hcurU _ hinv
      rw [List.append_nil] at heqP
      obtain ⟨t, ht, _, ht_fal, hred_ok⟩ := hinv
      let play : QAssign := fun v =>
        if quantOf Φ.qprefix v == some .univ then
          extractQPKTRespAux steps Φ.qprefix (fun _ => false) v e
        else e v
      have hplay_eq_cur : ∀ v : Nat, v ∈ prefixVars Φ.qprefix → cur v = play v := by
        intro v hv
        have hv1 : v ∈ prefixVars P₁ := heqP ▸ hv
        dsimp only [play]
        rcases hq : quantOf Φ.qprefix v with _ | q
        · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) hv)
        · cases q with
          | exist =>
              simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              exact hcurE v hv1 hq
          | univ =>
              simp only [beq_self_eq_true, ↓reduceIte]
              exact hcurU v hv1 hq
      cases hmat : evalMatrix Φ.matrix play with
      | false => rfl
      | true =>
          exfalso
          have hmat_cur : evalMatrix Φ.matrix cur = true := by
            rw [evalMatrix_congr fun c hc l hl => hplay_eq_cur l.var (Φ.wf_matrix c hc l hl)]
            exact hmat
          have hcnf_cur : PigeonholeTreeResolution.CNF.eval (pcnfToCNF Φ) (qAssignToFin cur) = true := by
            rw [eval_pcnfToCNF]; exact hmat_cur
          have hall_true : ∀ i : Nat, ∀ hi : i < steps.length, i ≤ t →
              (steps[i]'hi).sequent.eval (qAssignToFin cur) = true := by
            intro i
            induction i using Nat.strong_induction_on with
            | h i ihi =>
                intro hi hit
                have hvi := qpktStepsValid_getElem steps [] hval i hi
                rw [List.nil_append] at hvi
                cases hs : steps[i]'hi with
                | prop ps =>
                    rw [hs] at hvi
                    dsimp only [QPKTStep.sequent, QPKTStep.isValid] at hvi ⊢
                    refine PKTStep.sound hvi hcnf_cur fun S hS => ?_
                    obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hS
                    rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at hj_len
                    have hj_lt : j < steps.length := Nat.lt_trans hj_len hi
                    have hseq_eq : S = (steps[j]'hj_lt).sequent := by
                      rw [← hj_eq, List.getElem_map, List.getElem_take]
                    rw [hseq_eq]
                    exact ihi j hj_len hj_lt (Nat.le_trans (Nat.le_of_lt hj_len) hit)
                | univRed u' b idx concl =>
                    rw [hs] at hvi
                    have hu_univ := (qpktStep_univRed_vars_lt hvi).1
                    have hu_lt : levelOf Φ.qprefix u'.val < P₁.length := by
                      rw [← heqP]; exact levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hu_univ)
                    have hok := hred_ok i hi hit
                    rw [hs] at hok
                    exact hok hu_lt
          have ht_true := hall_true t ht (Nat.le_refl t)
          rw [ht_true] at ht_fal; cases ht_fal
  | cons hd rest ih =>
      intro heqP cur hcurE hcurU htrace hinv
      have hnd : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        have h1 := Φ.wf_prefix; rw [heqP] at h1; simpa only [prefixVars, List.map_append] using h1
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have hw_not_rest : hd.2 ∉ prefixVars rest :=
        (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have heqP' : Φ.qprefix = (P₁ ++ [hd]) ++ rest := by
        rw [heqP, List.append_assoc, List.singleton_append]
      rcases hd with ⟨q, w⟩
      dsimp only at hw_not_P₁ hw_not_rest
      have hlev_w : levelOf Φ.qprefix w = P₁.length := by
        rw [heqP, levelOf_append_right hw_not_P₁]; simp only [levelOf, ↓reduceIte, Nat.add_zero]
      have hqw : quantOf Φ.qprefix w = some q := by
        rw [heqP, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
      have hlen' : (P₁ ++ [(q, w)]).length = P₁.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hsteps_vars := qpktSteps_all_univRed_vars_lt hval
      cases q with
      | exist =>
          refine ih (P₁ ++ [(.exist, w)]) heqP' (updateAssign cur w (e w))
            (updateAssign_prefix_agree hw_not_P₁ hqw hcurE fun _ => rfl)
            (updateAssign_prefix_agree hw_not_P₁ hqw hcurU fun h => by cases h)
            (fun v hv hqv => htrace v (List.mem_cons_of_mem _ hv) hqv) ?_
          · obtain ⟨t, ht, ht_vars, ht_fal, hred_ok⟩ := hinv
            refine ⟨t, ht, fun v hv => by rw [hlen']; exact Nat.lt_succ_of_lt (ht_vars v hv), ?_, ?_⟩
            · rw [← ht_fal]
              apply pktSeq_eval_congr_occurs
              intro v hv
              have hv_ne : v.val ≠ w := fun heq => by
                have := ht_vars v hv; rw [heq, hlev_w] at this; omega
              exact updateAssign_ne cur hv_ne (e w)
            · intro i hi hit
              cases hs : steps[i]'hi with
              | prop _ => trivial
              | univRed u' b idx concl =>
                  intro hu_lt
                  rw [hlen'] at hu_lt
                  have hu_ne : u'.val ≠ w := fun heq => by
                    have hvi := qpktStepsValid_getElem steps [] hval i hi
                    rw [hs] at hvi
                    have hu_q := (qpktStep_univRed_vars_lt hvi).1
                    rw [heq, hqw] at hu_q; cases hu_q
                  have hu_lt' : levelOf Φ.qprefix u'.val < P₁.length := by
                    have hne_lev : levelOf Φ.qprefix u'.val ≠ P₁.length := fun heq => by
                      have hvi := qpktStepsValid_getElem steps [] hval i hi
                      rw [hs] at hvi
                      have hu_mem := mem_vars_of_quantOf_eq_some (qpktStep_univRed_vars_lt hvi).1
                      have hw_mem := mem_vars_of_quantOf_eq_some hqw
                      exact hu_ne (levelOf_inj_of_nodup Φ.wf_prefix hu_mem hw_mem (heq.trans hlev_w.symm))
                    omega
                  have hok := hred_ok i hi hit
                  rw [hs] at hok
                  rw [← hok hu_lt']
                  apply pktSeq_eval_congr_occurs
                  intro v hv
                  have hv_lt := hsteps_vars _ (List.getElem_mem hi) u' b idx concl hs v hv
                  have hv_ne : v.val ≠ w := fun heq => by rw [heq, hlev_w] at hv_lt; omega
                  exact updateAssign_ne cur hv_ne (e w)
      | univ =>
          let bStar := (firstFalsifiedQPKT w cur steps).getD false
          have hself : extractQPKTRespAux steps Φ.qprefix (fun _ => false) w e = bStar := by
            have ht := htrace w List.mem_cons_self hqw
            dsimp only [extractQPKTRespAux] at ht
            simpa only [↓reduceIte] using ht.symm
          refine ih (P₁ ++ [(.univ, w)]) heqP' (updateAssign cur w bStar)
            (updateAssign_prefix_agree hw_not_P₁ hqw hcurE fun h => by cases h)
            (updateAssign_prefix_agree hw_not_P₁ hqw hcurU fun _ => hself.symm)
            (fun v hv hqv => by
              have hvw : v ≠ w := fun h => hw_not_rest (h ▸ hv)
              have ht := htrace v (List.mem_cons_of_mem _ hv) hqv
              dsimp only [extractQPKTRespAux] at ht
              simpa only [hvw, ↓reduceIte] using ht) ?_
          · obtain ⟨t, ht, ht_vars, ht_fal, hred_ok⟩ := hinv
            have hff_spec := firstFalsifiedQPKT_spec w cur steps
            have hkeep : (∀ (i : Nat) (hi : i < steps.length), i ≤ t →
                match steps[i]'hi with
                | .univRed u' _ _ concl => u'.val = w → concl.eval (qAssignToFin cur) = true
                | .prop _ => True) →
                QPKTExtractInv steps (P₁ ++ [(Quant.univ, w)]).length (updateAssign cur w bStar) := by
              intro hall_w
              refine ⟨t, ht, fun v hv => by rw [hlen']; exact Nat.lt_succ_of_lt (ht_vars v hv), ?_, ?_⟩
              · rw [← ht_fal]
                apply pktSeq_eval_congr_occurs
                intro v hv
                have hv_ne : v.val ≠ w := fun heq => by
                  have := ht_vars v hv; rw [heq, hlev_w] at this; omega
                exact updateAssign_ne cur hv_ne bStar
              · intro i hi hit
                cases hs : steps[i]'hi with
                | prop _ => trivial
                | univRed u' b idx concl =>
                    intro hu_lt
                    rw [hlen'] at hu_lt
                    have hconcl_old : concl.eval (qAssignToFin cur) = true := by
                      by_cases huw : u'.val = w
                      · have hw_ok := hall_w i hi hit
                        rw [hs] at hw_ok
                        exact hw_ok huw
                      · have hu_lt' : levelOf Φ.qprefix u'.val < P₁.length := by
                          have hne_lev : levelOf Φ.qprefix u'.val ≠ P₁.length := fun heq => by
                            have hvi := qpktStepsValid_getElem steps [] hval i hi
                            rw [hs] at hvi
                            have hu_mem := mem_vars_of_quantOf_eq_some (qpktStep_univRed_vars_lt hvi).1
                            have hw_mem := mem_vars_of_quantOf_eq_some hqw
                            exact huw (levelOf_inj_of_nodup Φ.wf_prefix hu_mem hw_mem (heq.trans hlev_w.symm))
                          omega
                        have hok := hred_ok i hi hit
                        rw [hs] at hok
                        exact hok hu_lt'
                    rw [← hconcl_old]
                    apply pktSeq_eval_congr_occurs
                    intro v hv
                    have hv_lt := hsteps_vars _ (List.getElem_mem hi) u' b idx concl hs v hv
                    have hv_ne : v.val ≠ w := fun heq => by rw [heq, hlev_w] at hv_lt; omega
                    exact updateAssign_ne cur hv_ne bStar
            cases hff : firstFalsifiedQPKT w cur steps with
            | none =>
                rw [hff] at hff_spec
                exact hkeep fun i hi _ => hff_spec i hi
            | some bFound =>
                rw [hff] at hff_spec
                obtain ⟨iStar, hiStar, uStar, idxStar, conclStar, hgetStar, huStar, hfalStar, hminStar⟩ :=
                  hff_spec
                by_cases hi_le_t : iStar ≤ t
                · have hbStar_eq : bStar = bFound := by simp only [bStar, hff, Option.getD_some]
                  have hviStar := qpktStepsValid_getElem steps [] hval iStar hiStar
                  rw [hgetStar, List.nil_append] at hviStar
                  obtain ⟨_, ⟨S₀, hgetS₀, hconcl_eq, hS₀_vars⟩, _⟩ := qpktStep_univRed_vars_lt hviStar
                  have hidx_lt_take : idxStar < ((steps.take iStar).map QPKTStep.sequent).length :=
                    (List.getElem?_eq_some_iff.mp hgetS₀).1
                  rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hiStar)] at hidx_lt_take
                  have hidx_lt : idxStar < steps.length := Nat.lt_trans hidx_lt_take hiStar
                  have hS₀_eq : (steps[idxStar]'hidx_lt).sequent = S₀ := by
                    have h2 := (List.getElem?_eq_some_iff.mp hgetS₀).2
                    simpa only [List.getElem_map, List.getElem_take] using h2
                  refine ⟨idxStar, hidx_lt, ?_, ?_, ?_⟩
                  · intro v hv
                    rw [hS₀_eq] at hv
                    have := hS₀_vars v hv
                    rw [huStar, hlev_w] at this
                    rw [hlen']; omega
                  · rw [hS₀_eq]
                    rw [hconcl_eq, eval_pktSeqSubstVar] at hfalStar
                    rw [← hfalStar]
                    apply pktSeq_eval_congr_occurs
                    intro v _
                    dsimp only [qAssignToFin, updateAssign]
                    by_cases hvu : v = uStar
                    · subst hvu
                      simp only [↓reduceIte, huStar, hbStar_eq]
                    · have hv_ne : v.val ≠ w := fun h => hvu (Fin.ext (h.trans huStar.symm))
                      simp only [hvu, hv_ne, ↓reduceIte]
                  · intro i hi hi_le_idx
                    have hi_lt_star : i < iStar := Nat.lt_of_le_of_lt hi_le_idx hidx_lt_take
                    have hi_le_t' : i ≤ t := Nat.le_trans (Nat.le_of_lt hi_lt_star) hi_le_t
                    cases hs : steps[i]'hi with
                    | prop _ => trivial
                    | univRed u' b idx concl =>
                        intro hu_lt
                        rw [hlen'] at hu_lt
                        have hconcl_old : concl.eval (qAssignToFin cur) = true := by
                          by_cases huw : u'.val = w
                          · have hm := hminStar i hi_lt_star
                            rw [hs] at hm
                            exact hm huw
                          · have hu_lt' : levelOf Φ.qprefix u'.val < P₁.length := by
                              have hne_lev : levelOf Φ.qprefix u'.val ≠ P₁.length := fun heq => by
                                have hvi := qpktStepsValid_getElem steps [] hval i hi
                                rw [hs] at hvi
                                have hu_mem := mem_vars_of_quantOf_eq_some (qpktStep_univRed_vars_lt hvi).1
                                have hw_mem := mem_vars_of_quantOf_eq_some hqw
                                exact huw (levelOf_inj_of_nodup Φ.wf_prefix hu_mem hw_mem (heq.trans hlev_w.symm))
                              omega
                            have hok := hred_ok i hi hi_le_t'
                            rw [hs] at hok
                            exact hok hu_lt'
                        rw [← hconcl_old]
                        apply pktSeq_eval_congr_occurs
                        intro v hv
                        have hv_lt := hsteps_vars _ (List.getElem_mem hi) u' b idx concl hs v hv
                        have hv_ne : v.val ≠ w := fun heq => by rw [heq, hlev_w] at hv_lt; omega
                        exact updateAssign_ne cur hv_ne bStar
                · exact hkeep fun i hi hit => hminStar i (by omega)

/-- **Winning Universal Strategy Extraction for `TC⁰-Frege + ∀-red`:**
Every `QTC0FregeProof d Φ` refutation yields a winning causal universal countermodel strategy
`extractQPKTStrategy π` falsifying `Φ.matrix` on every existential assignment `e`. -/
theorem qTC0Frege_extracts_winning_strategy {d : Nat} {Φ : PCNF} (π : QTC0FregeProof d Φ) :
    (extractQPKTStrategy π).falsifies := by
  intro e
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_eq : (π.steps[π.steps.length - 1]'hlast_idx).sequent = ⟨[], []⟩ := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_empty
  have hinv0 : QPKTExtractInv π.steps ([] : Prefix).length (fun _ => false) := by
    refine ⟨π.steps.length - 1, hlast_idx, ?_, ?_, ?_⟩
    · intro v hv; rw [hlast_eq] at hv; cases hv
    · rw [hlast_eq]; rfl
    · intro i hi _
      cases π.steps[i]'hi with
      | prop _ => trivial
      | univRed _ _ _ _ => intro hlt; exact False.elim (Nat.not_lt_zero _ hlt)
  exact qpktExtract_prefix_walk π.valid e [] Φ.qprefix (List.nil_append _).symm (fun _ => false)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ => rfl) hinv0

/-- **Winning Universal Strategy Extraction for `AC⁰-Frege + ∀-red`:**
Every `QAC0FregeProof d Φ` refutation yields a winning causal universal strategy. -/
theorem qAC0Frege_extracts_winning_strategy {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ) :
    (extractQPKTStrategy π.toQTC0Frege).falsifies :=
  qTC0Frege_extracts_winning_strategy π.toQTC0Frege

/-- Scan `steps` for the first `∀-red` step on universal variable `u` whose derived `PForm`
evaluates to `false` under `ρ`, returning its substituted Boolean constant `b` (or `none`). -/
def firstFalsifiedQEF (u : Nat) (ρ : QAssign) : List QEFStep → Option Bool
  | [] => none
  | s :: ss =>
      match s with
      | .univRed u' b _ concl =>
          if u' = u && !concl.eval ρ then some b
          else firstFalsifiedQEF u ρ ss
      | .prop _ => firstFalsifiedQEF u ρ ss

/-- Every `QEFStep` at index `i < steps.length` in a valid `QEF` trace satisfies `isValid`
against the prefix of earlier formulas `steps.take i`. -/
theorem qefStepsValid_getElem {Φ : PCNF} {base : Nat} {defs : List PForm} :
    ∀ (steps : List QEFStep) (prev : List PForm),
      qefStepsValid Φ base defs prev steps = true →
      ∀ (i : Nat) (hi : i < steps.length),
        (steps[i]'hi).isValid Φ base defs (prev ++ (steps.take i).map QEFStep.formula) = true
  | [], _, _, _, hi => by cases hi
  | s :: ss, prev, hv, 0, _ => by
      simp only [qefStepsValid, Bool.and_eq_true] at hv
      simpa only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] using hv.1
  | s :: ss, prev, hv, i + 1, hi => by
      simp only [qefStepsValid, Bool.and_eq_true] at hv
      have ih := qefStepsValid_getElem ss (prev ++ [s.formula]) hv.2 i (Nat.lt_of_succ_lt_succ hi)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.singleton_append] using ih

private theorem qefSteps_maxVarSucc_le {Φ : PCNF} {base : Nat} {defs : List PForm} :
    ∀ (steps : List QEFStep) (prev : List PForm),
      qefStepsValid Φ base defs prev steps = true →
      (∀ φ ∈ prev, φ.maxVarSucc ≤ base + defs.length) →
      ∀ φ ∈ qefRun prev steps, φ.maxVarSucc ≤ base + defs.length
  | [], _, _, hprev, φ, hφ => hprev φ hφ
  | s :: ss, prev, hv, hprev, φ, hφ => by
      simp only [qefStepsValid, Bool.and_eq_true] at hv
      have hs : s.formula.maxVarSucc ≤ base + defs.length := by
        cases s with
        | prop gs =>
            simp only [QEFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hv.1.2
        | univRed u b idx concl =>
            dsimp only [QEFStep.isValid, QEFStep.formula] at hv ⊢
            rcases hget : prev[idx]? with _ | φ₀ <;> rw [hget] at hv
            · cases hv.1
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              rw [hv.1.2]
              exact maxVarSucc_pformSubstBool_le b (hprev φ₀ (List.mem_of_getElem? hget))
      refine qefSteps_maxVarSucc_le ss (prev ++ [s.formula]) hv.2 (fun ψ hψ => ?_) φ hφ
      rcases List.mem_append.mp hψ with h1 | h2
      · exact hprev ψ h1
      · rw [List.mem_singleton.mp h2]; exact hs

private theorem qefStep_univRed_vars_lt {Φ : PCNF} {base : Nat} {defs : List PForm}
    {prev : List PForm} {u : Nat} {b : Bool} {idx : Nat} {concl : PForm}
    (hv : (QEFStep.univRed u b idx concl).isValid Φ base defs prev = true) :
    quantOf Φ.qprefix u = some .univ ∧
    (∃ φ₀, prev[idx]? = some φ₀ ∧ concl = pformSubstBool u b φ₀ ∧
      ∀ v : Nat, φ₀.occursIn v = true →
        v = u ∨ extDepLevel Φ base defs v < levelOf Φ.qprefix u + 1) ∧
    (∀ v : Nat, concl.occursIn v = true →
      extDepLevel Φ base defs v < levelOf Φ.qprefix u + 1) := by
  dsimp only [QEFStep.isValid] at hv
  cases hget : prev[idx]? with
  | none => rw [hget] at hv; cases hv
  | some φ₀ =>
      rw [hget] at hv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨⟨hu, hall⟩, rfl⟩ := hv
      have hall' := (pformVarsAllowed_iff u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) φ₀).mp hall
      refine ⟨hu, ⟨φ₀, rfl, rfl, hall'⟩, fun v hv_occ => ?_⟩
      by_cases hvu : v = u
      · subst hvu; rw [occursIn_pformSubstBool_self] at hv_occ; cases hv_occ
      · rw [occursIn_pformSubstBool_of_ne hvu] at hv_occ
        exact (hall' v hv_occ).resolve_left hvu

/-- Exact index characterization of `firstFalsifiedQEF`. -/
theorem firstFalsifiedQEF_spec (u : Nat) (ρ : QAssign) :
    ∀ steps : List QEFStep,
      (match firstFalsifiedQEF u ρ steps with
       | none =>
           ∀ (i : Nat) (hi : i < steps.length),
             match steps[i]'hi with
             | .univRed u' _ _ concl => u' = u → concl.eval ρ = true
             | .prop _ => True
       | some b =>
           ∃ (i : Nat) (hi : i < steps.length) (idx : Nat) (concl : PForm),
             steps[i]'hi = .univRed u b idx concl ∧
             concl.eval ρ = false ∧
             ∀ (j : Nat) (hj : j < i),
               match steps[j]'(Nat.lt_trans hj hi) with
               | .univRed u'' _ _ c'' => u'' = u → c''.eval ρ = true
               | .prop _ => True)
  | [] => fun _ hi => by cases hi
  | s :: ss => by
      cases s with
      | prop _ =>
          dsimp only [firstFalsifiedQEF]
          have ih := firstFalsifiedQEF_spec u ρ ss
          cases hf : firstFalsifiedQEF u ρ ss with
          | none =>
              rw [hf] at ih
              intro i hi
              cases i with
              | zero => trivial
              | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
          | some b =>
              rw [hf] at ih
              obtain ⟨i, hi, idx, concl, hget, hfal, hmin⟩ := ih
              refine ⟨i + 1, Nat.succ_lt_succ hi, idx, concl, hget, hfal, ?_⟩
              intro j hj
              cases j with
              | zero => trivial
              | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)
      | univRed u' b idx concl =>
          dsimp only [firstFalsifiedQEF]
          cases hcond : (u' = u && !concl.eval ρ) with
          | true =>
              simp only [hcond, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
              rcases hcond with ⟨rfl, hfal⟩
              exact ⟨0, Nat.zero_lt_succ _, idx, concl, rfl, hfal,
                fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
          | false =>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              have h0_ok : u' = u → concl.eval ρ = true := by
                intro heq
                cases hev : concl.eval ρ with
                | true => rfl
                | false => rw [decide_eq_true heq, hev] at hcond; cases hcond
              have ih := firstFalsifiedQEF_spec u ρ ss
              cases hf : firstFalsifiedQEF u ρ ss with
              | none =>
                  rw [hf] at ih
                  intro i hi
                  cases i with
                  | zero => exact h0_ok
                  | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
              | some b' =>
                  rw [hf] at ih
                  obtain ⟨i, hi, idx'', concl'', hget, hfal, hmin⟩ := ih
                  refine ⟨i + 1, Nat.succ_lt_succ hi, idx'', concl'', hget, hfal, ?_⟩
                  intro j hj
                  cases j with
                  | zero => exact h0_ok
                  | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)

private theorem firstFalsifiedQEF_congr {Φ : PCNF} {base : Nat} {defs : List PForm}
    (hvalid : pefExtValid base defs) {steps : List QEFStep}
    (hsteps : ∀ s ∈ steps, s.formula.maxVarSucc ≤ base + defs.length ∧
      ∀ u' b idx concl, s = .univRed u' b idx concl →
        ∀ v : Nat, concl.occursIn v = true →
          extDepLevel Φ base defs v < levelOf Φ.qprefix u' + 1)
    {u : Nat} {a₁ a₂ : QAssign}
    (hag : ∀ w : Nat, w < base → levelOf Φ.qprefix w < levelOf Φ.qprefix u → a₁ w = a₂ w) :
    firstFalsifiedQEF u (pefExtEval base defs a₁) steps =
      firstFalsifiedQEF u (pefExtEval base defs a₂) steps := by
  induction steps with
  | nil => rfl
  | cons s ss ih =>
      have ih' := ih (fun s' hs' => hsteps s' (List.mem_cons_of_mem _ hs'))
      cases s with
      | prop _ => exact ih'
      | univRed u' b idx concl =>
          dsimp only [firstFalsifiedQEF]
          by_cases hu' : u' = u
          · subst hu'
            have hcur := hsteps _ List.mem_cons_self
            have hev : concl.eval (pefExtEval base defs a₁) = concl.eval (pefExtEval base defs a₂) := by
              apply PForm.eval_congr_occurs concl
              intro v hv
              have hv_lt : v < base + defs.length :=
                Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hcur.1
              have hv_dep := hcur.2 u' b idx concl rfl v hv
              exact pefExtEval_congr_depLevel Φ base defs hvalid (levelOf Φ.qprefix u')
                (fun w hw hlev => hag w hw (by omega)) v hv_lt (by omega)
            simp only [decide_true, Bool.true_and, hev, ih']
          · simp only [decide_eq_false hu', Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih']

/-- Round-by-round universal strategy evaluator extracted from a `QEFProof Φ`. -/
def extractQEFRespAux (base : Nat) (defs : List PForm) (steps : List QEFStep) :
    Prefix → QAssign → Nat → QAssign → Bool
  | [], _, _, _ => false
  | (.exist, x) :: rest, cur, targetU, e =>
      extractQEFRespAux base defs steps rest (updateAssign cur x (e x)) targetU e
  | (.univ, u) :: rest, cur, targetU, e =>
      let b := (firstFalsifiedQEF u (pefExtEval base defs cur) steps).getD false
      if targetU = u then b
      else extractQEFRespAux base defs steps rest (updateAssign cur u b) targetU e

private theorem qefSteps_all_info {Φ : PCNF} {base : Nat} {defs : List PForm}
    {steps : List QEFStep} (hval : qefStepsValid Φ base defs [] steps = true) :
    ∀ s ∈ steps, s.formula.maxVarSucc ≤ base + defs.length ∧
      ∀ u' b idx concl, s = .univRed u' b idx concl →
        ∀ v : Nat, concl.occursIn v = true →
          extDepLevel Φ base defs v < levelOf Φ.qprefix u' + 1 := by
  have hmax_all := qefSteps_maxVarSucc_le steps [] hval (fun _ h => by cases h)
  rw [qefRun_nil_eq_map] at hmax_all
  intro s hs
  refine ⟨hmax_all s.formula (List.mem_map_of_mem hs), fun u' b idx concl hseq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have hvi := qefStepsValid_getElem steps [] hval i hi
  rw [hseq] at hvi
  exact (qefStep_univRed_vars_lt hvi).2.2

private theorem extractQEFRespAux_congr {Φ : PCNF} {base : Nat} {defs : List PForm}
    (hvalid : pefExtValid base defs) {steps : List QEFStep}
    (hval : qefStepsValid Φ base defs [] steps = true)
    (P₁ P₂ : Prefix) (heqP : Φ.qprefix = P₁ ++ P₂)
    {cur₁ cur₂ : QAssign}
    (hcur : ∀ w : Nat, levelOf Φ.qprefix w < P₁.length → cur₁ w = cur₂ w)
    {targetU : Nat} (htU : quantOf Φ.qprefix targetU = some .univ)
    (htU_in : targetU ∈ prefixVars P₂)
    {e₁ e₂ : QAssign} (he : AgreeBeforeExist Φ.qprefix targetU e₁ e₂) :
    extractQEFRespAux base defs steps P₂ cur₁ targetU e₁ =
      extractQEFRespAux base defs steps P₂ cur₂ targetU e₂ := by
  have hinfo := qefSteps_all_info hval
  induction P₂ generalizing P₁ cur₁ cur₂ with
  | nil => cases htU_in
  | cons hd rest ih =>
      have hnd : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        have h1 := Φ.wf_prefix; rw [heqP] at h1; simpa only [prefixVars, List.map_append] using h1
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have heqP' : Φ.qprefix = (P₁ ++ [hd]) ++ rest := by
        rw [heqP, List.append_assoc, List.singleton_append]
      rcases hd with ⟨q, w⟩
      have hlev_w : levelOf Φ.qprefix w = P₁.length := by
        rw [heqP, levelOf_append_right hw_not_P₁]; simp only [levelOf, ↓reduceIte, Nat.add_zero]
      have hqw : quantOf Φ.qprefix w = some q := by
        rw [heqP, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
      have hupd_cur : ∀ b₁ b₂ : Bool, b₁ = b₂ →
          ∀ z : Nat, levelOf Φ.qprefix z < (P₁ ++ [(q, w)]).length →
            updateAssign cur₁ w b₁ z = updateAssign cur₂ w b₂ z := by
        intro b₁ b₂ hb z hz
        simp only [List.length_append, List.length_singleton] at hz
        by_cases hzw : z = w
        · subst hzw; simp only [updateAssign_self, hb]
        · rw [updateAssign_ne _ hzw, updateAssign_ne _ hzw]
          have hne_lev : levelOf Φ.qprefix z ≠ P₁.length := by
            intro hzl
            have hplen : Φ.qprefix.length = P₁.length + (rest.length + 1) := by
              rw [heqP, List.length_append, List.length_cons]
            have hz_lt : levelOf Φ.qprefix z < Φ.qprefix.length := by omega
            have hz_mem := levelOf_lt_length_iff_mem_vars.mp hz_lt
            have hw_mem := mem_vars_of_quantOf_eq_some hqw
            exact hzw (levelOf_inj_of_nodup Φ.wf_prefix hz_mem hw_mem (hzl.trans hlev_w.symm))
          exact hcur z (by omega)
      cases q with
      | exist =>
          dsimp only [extractQEFRespAux]
          have htw_ne : targetU ≠ w := fun heq => by subst heq; rw [hqw] at htU; cases htU
          have htU_rest : targetU ∈ prefixVars rest := (List.mem_cons.mp htU_in).resolve_left htw_ne
          have htU_gt : P₁.length < levelOf Φ.qprefix targetU := by
            have htU_not_P₁ : targetU ∉ prefixVars P₁ := fun hm =>
              (List.nodup_append.mp hnd).2.2 targetU hm targetU htU_in rfl
            rw [heqP, levelOf_append_right htU_not_P₁]
            simp only [levelOf, htw_ne, ↓reduceIte]; omega
          have he_w : e₁ w = e₂ w := he w hqw (by omega)
          exact ih (P₁ ++ [(.exist, w)]) heqP' (hupd_cur _ _ he_w) htU_rest
      | univ =>
          dsimp only [extractQEFRespAux]
          have hff := firstFalsifiedQEF_congr hvalid hinfo (u := w)
            (fun z _ hz => hcur z (by omega))
          rw [hff]
          by_cases htw : targetU = w
          · simp only [htw, ↓reduceIte]
          · simp only [htw, ↓reduceIte]
            have htU_rest : targetU ∈ prefixVars rest := (List.mem_cons.mp htU_in).resolve_left htw
            exact ih (P₁ ++ [(.univ, w)]) heqP' (hupd_cur _ _ rfl) htU_rest

/-- Constructive causal `UnivStrategy Φ` extracted round-by-round from any `QEFProof Φ`. -/
def extractQEFStrategy {Φ : PCNF} (π : QEFProof Φ) : UnivStrategy Φ where
  resp u e := extractQEFRespAux π.base π.defs π.steps Φ.qprefix (fun _ => false) u e
  respects_prefix _u hu _a₁ _a₂ hag :=
    extractQEFRespAux_congr π.extValid π.valid [] Φ.qprefix (List.nil_append _).symm
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) hu (mem_vars_of_quantOf_eq_some hu) hag

private def QEFExtractInv {Φ : PCNF} (base : Nat) (defs : List PForm)
    (steps : List QEFStep) (k : Nat) (cur : QAssign) : Prop :=
  ∃ (t : Nat) (ht : t < steps.length),
    (∀ v : Nat, (steps[t]'ht).formula.occursIn v = true →
      extDepLevel Φ base defs v ≤ k) ∧
    (steps[t]'ht).formula.eval (pefExtEval base defs cur) = false ∧
    (∀ (i : Nat) (hi : i < steps.length), i ≤ t →
      match steps[i]'hi with
      | .univRed u' _ _ concl =>
          levelOf Φ.qprefix u' < k → concl.eval (pefExtEval base defs cur) = true
      | .prop _ => True)

private theorem qefExtract_prefix_walk {Φ : PCNF} {base : Nat} (hge : pcnfVarBound Φ ≤ base)
    {defs : List PForm} (hvalid : pefExtValid base defs) {steps : List QEFStep}
    (hval : qefStepsValid Φ base defs [] steps = true) (e : QAssign) :
    ∀ (P₁ P₂ : Prefix), Φ.qprefix = P₁ ++ P₂ → ∀ (cur : QAssign),
      (∀ v ∈ prefixVars P₁, quantOf Φ.qprefix v = some .exist → cur v = e v) →
      (∀ v ∈ prefixVars P₁, quantOf Φ.qprefix v = some .univ →
        cur v = extractQEFRespAux base defs steps Φ.qprefix (fun _ => false) v e) →
      (∀ v ∈ prefixVars P₂, quantOf Φ.qprefix v = some .univ →
        extractQEFRespAux base defs steps P₂ cur v e =
          extractQEFRespAux base defs steps Φ.qprefix (fun _ => false) v e) →
      QEFExtractInv (Φ := Φ) base defs steps P₁.length cur →
      evalMatrix Φ.matrix (fun v =>
        if quantOf Φ.qprefix v == some .univ then
          extractQEFRespAux base defs steps Φ.qprefix (fun _ => false) v e
        else e v) = false := by
  have hinfo := qefSteps_all_info hval
  intro P₁ P₂; induction P₂ generalizing P₁ with
  | nil =>
      intro heqP cur hcurE hcurU _ hinv
      rw [List.append_nil] at heqP
      obtain ⟨t, ht, _, ht_fal, hred_ok⟩ := hinv
      let play : QAssign := fun v =>
        if quantOf Φ.qprefix v == some .univ then
          extractQEFRespAux base defs steps Φ.qprefix (fun _ => false) v e
        else e v
      have hplay_eq_cur : ∀ v : Nat, v ∈ prefixVars Φ.qprefix → cur v = play v := by
        intro v hv
        have hv1 : v ∈ prefixVars P₁ := heqP ▸ hv
        dsimp only [play]
        rcases hq : quantOf Φ.qprefix v with _ | q
        · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) hv)
        · cases q with
          | exist =>
              simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              exact hcurE v hv1 hq
          | univ =>
              simp only [beq_self_eq_true, ↓reduceIte]
              exact hcurU v hv1 hq
      cases hmat : evalMatrix Φ.matrix play with
      | false => rfl
      | true =>
          exfalso
          have hmat_cur : evalMatrix Φ.matrix cur = true := by
            rw [evalMatrix_congr fun c hc l hl => hplay_eq_cur l.var (Φ.wf_matrix c hc l hl)]
            exact hmat
          let ρ := pefExtEval base defs cur
          have hhyps : ∀ h ∈ pefExtHyps base defs ++ pcnfMatrixPForms Φ, pformLang.eval ρ h = true := by
            intro h hm
            rcases List.mem_append.mp hm with hext | hmat_h
            · exact pefExtEval_satisfies base defs cur hvalid h hext
            · have hmv := Nat.le_trans (pcnfMatrixPForms_maxVarSucc_le Φ h hmat_h) hge
              have hcongr : h.eval ρ = h.eval cur :=
                PForm.eval_congr_occurs h fun v hv_occ =>
                  pefExtEval_lt base defs cur
                    (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv_occ) hmv)
              rw [show pformLang.eval ρ h = h.eval ρ from rfl, hcongr]
              exact (pcnfMatrixPForms_eval_iff Φ cur).mpr hmat_cur h hmat_h
          have hall_true : ∀ i : Nat, ∀ hi : i < steps.length, i ≤ t →
              (steps[i]'hi).formula.eval ρ = true := by
            intro i
            induction i using Nat.strong_induction_on with
            | h i ihi =>
                intro hi hit
                have hvi := qefStepsValid_getElem steps [] hval i hi
                rw [List.nil_append] at hvi
                cases hs : steps[i]'hi with
                | prop gs =>
                    rw [hs] at hvi
                    simp only [QEFStep.isValid, Bool.and_eq_true] at hvi
                    exact genFregeStep_sound stdPFormRules_sound hvi.1 hhyps fun j hj => by
                      have hj' : j < ((steps.take i).map QEFStep.formula).length := hj
                      rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at hj'
                      have hj_lt : j < steps.length := Nat.lt_trans hj' hi
                      change (((steps.take i).map QEFStep.formula).getD j PForm.bot).eval ρ = true
                      have hget : ((steps.take i).map QEFStep.formula).getD j PForm.bot =
                          (steps[j]'hj_lt).formula := by
                        have hlen_m : j < ((steps.take i).map QEFStep.formula).length := by
                          rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]; exact hj'
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_m, Option.getD_some,
                          List.getElem_map, List.getElem_take]
                      rw [hget]
                      exact ihi j hj' hj_lt (Nat.le_trans (Nat.le_of_lt hj') hit)
                | univRed u' b idx concl =>
                    rw [hs] at hvi
                    have hu_univ := (qefStep_univRed_vars_lt hvi).1
                    have hu_lt : levelOf Φ.qprefix u' < P₁.length := by
                      rw [← heqP]; exact levelOf_lt_length_iff_mem_vars.mpr (mem_vars_of_quantOf_eq_some hu_univ)
                    have hok := hred_ok i hi hit
                    rw [hs] at hok
                    exact hok hu_lt
          have ht_true := hall_true t ht (Nat.le_refl t)
          rw [ht_true] at ht_fal; cases ht_fal
  | cons hd rest ih =>
      intro heqP cur hcurE hcurU htrace hinv
      have hnd : (prefixVars P₁ ++ prefixVars (hd :: rest)).Nodup := by
        have h1 := Φ.wf_prefix; rw [heqP] at h1; simpa only [prefixVars, List.map_append] using h1
      have hw_not_P₁ : hd.2 ∉ prefixVars P₁ := fun hm =>
        (List.nodup_append.mp hnd).2.2 hd.2 hm hd.2 List.mem_cons_self rfl
      have hw_not_rest : hd.2 ∉ prefixVars rest :=
        (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have heqP' : Φ.qprefix = (P₁ ++ [hd]) ++ rest := by
        rw [heqP, List.append_assoc, List.singleton_append]
      rcases hd with ⟨q, w⟩
      dsimp only at hw_not_P₁ hw_not_rest
      have hlev_w : levelOf Φ.qprefix w = P₁.length := by
        rw [heqP, levelOf_append_right hw_not_P₁]; simp only [levelOf, ↓reduceIte, Nat.add_zero]
      have hqw : quantOf Φ.qprefix w = some q := by
        rw [heqP, quantOf_append_right hw_not_P₁]; simp only [quantOf, ↓reduceIte]
      have hlen' : (P₁ ++ [(q, w)]).length = P₁.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hcongr_upd : ∀ (b : Bool) (φ : PForm),
          φ.maxVarSucc ≤ base + defs.length →
          (∀ v : Nat, φ.occursIn v = true → extDepLevel Φ base defs v ≤ P₁.length) →
          φ.eval (pefExtEval base defs (updateAssign cur w b)) = φ.eval (pefExtEval base defs cur) := by
        intro b φ hmax hdep
        apply PForm.eval_congr_occurs φ
        intro v hv
        have hv_lt : v < base + defs.length :=
          Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hmax
        exact pefExtEval_congr_depLevel Φ base defs hvalid P₁.length
          (fun z _ hz_lev => updateAssign_ne cur (fun heq => by rw [heq, hlev_w] at hz_lev; omega) b)
          v hv_lt (hdep v hv)
      cases q with
      | exist =>
          refine ih (P₁ ++ [(.exist, w)]) heqP' (updateAssign cur w (e w))
            (updateAssign_prefix_agree hw_not_P₁ hqw hcurE fun _ => rfl)
            (updateAssign_prefix_agree hw_not_P₁ hqw hcurU fun h => by cases h)
            (fun v hv hqv => htrace v (List.mem_cons_of_mem _ hv) hqv) ?_
          · obtain ⟨t, ht, ht_vars, ht_fal, hred_ok⟩ := hinv
            refine ⟨t, ht, fun v hv => by rw [hlen']; exact Nat.le_succ_of_le (ht_vars v hv), ?_, ?_⟩
            · rw [hcongr_upd (e w) _ (hinfo _ (List.getElem_mem ht)).1 ht_vars]; exact ht_fal
            · intro i hi hit
              cases hs : steps[i]'hi with
              | prop _ => trivial
              | univRed u' b idx concl =>
                  intro hu_lt
                  rw [hlen'] at hu_lt
                  have hu_ne : u' ≠ w := fun heq => by
                    have hvi := qefStepsValid_getElem steps [] hval i hi
                    rw [hs] at hvi
                    have hu_q := (qefStep_univRed_vars_lt hvi).1
                    rw [heq, hqw] at hu_q; cases hu_q
                  have hu_lt' : levelOf Φ.qprefix u' < P₁.length := by
                    have hne_lev : levelOf Φ.qprefix u' ≠ P₁.length := fun heq => by
                      have hvi := qefStepsValid_getElem steps [] hval i hi
                      rw [hs] at hvi
                      have hu_mem := mem_vars_of_quantOf_eq_some (qefStep_univRed_vars_lt hvi).1
                      have hw_mem := mem_vars_of_quantOf_eq_some hqw
                      exact hu_ne (levelOf_inj_of_nodup Φ.wf_prefix hu_mem hw_mem (heq.trans hlev_w.symm))
                    omega
                  have hok := hred_ok i hi hit
                  rw [hs] at hok
                  have hci := hinfo _ (List.getElem_mem hi)
                  rw [hs] at hci
                  rw [hcongr_upd (e w) concl hci.1 (fun v hv => by
                    have := hci.2 u' b idx concl rfl v hv; omega)]
                  exact hok hu_lt'
      | univ =>
          let bStar := (firstFalsifiedQEF w (pefExtEval base defs cur) steps).getD false
          have hself : extractQEFRespAux base defs steps Φ.qprefix (fun _ => false) w e = bStar := by
            have ht := htrace w List.mem_cons_self hqw
            dsimp only [extractQEFRespAux] at ht
            simpa only [↓reduceIte] using ht.symm
          refine ih (P₁ ++ [(.univ, w)]) heqP' (updateAssign cur w bStar)
            (updateAssign_prefix_agree hw_not_P₁ hqw hcurE fun h => by cases h)
            (updateAssign_prefix_agree hw_not_P₁ hqw hcurU fun _ => hself.symm)
            (fun v hv hqv => by
              have hvw : v ≠ w := fun h => hw_not_rest (h ▸ hv)
              have ht := htrace v (List.mem_cons_of_mem _ hv) hqv
              dsimp only [extractQEFRespAux] at ht
              simpa only [hvw, ↓reduceIte] using ht) ?_
          · obtain ⟨t, ht, ht_vars, ht_fal, hred_ok⟩ := hinv
            have hff_spec := firstFalsifiedQEF_spec w (pefExtEval base defs cur) steps
            have hkeep : (∀ (i : Nat) (hi : i < steps.length), i ≤ t →
                match steps[i]'hi with
                | .univRed u' _ _ concl => u' = w → concl.eval (pefExtEval base defs cur) = true
                | .prop _ => True) →
                QEFExtractInv (Φ := Φ) base defs steps
                  (P₁ ++ [(Quant.univ, w)]).length (updateAssign cur w bStar) := by
              intro hall_w
              refine ⟨t, ht, fun v hv => by rw [hlen']; exact Nat.le_succ_of_le (ht_vars v hv), ?_, ?_⟩
              · rw [hcongr_upd bStar _ (hinfo _ (List.getElem_mem ht)).1 ht_vars]; exact ht_fal
              · intro i hi hit
                cases hs : steps[i]'hi with
                | prop _ => trivial
                | univRed u' b idx concl =>
                    intro hu_lt
                    rw [hlen'] at hu_lt
                    have hci := hinfo _ (List.getElem_mem hi)
                    rw [hs] at hci
                    rw [hcongr_upd bStar concl hci.1 (fun v hv => by
                      have := hci.2 u' b idx concl rfl v hv; omega)]
                    by_cases huw : u' = w
                    · have hw_ok := hall_w i hi hit
                      rw [hs] at hw_ok
                      exact hw_ok huw
                    · have hu_lt' : levelOf Φ.qprefix u' < P₁.length := by
                        have hne_lev : levelOf Φ.qprefix u' ≠ P₁.length := fun heq => by
                          have hvi := qefStepsValid_getElem steps [] hval i hi
                          rw [hs] at hvi
                          have hu_mem := mem_vars_of_quantOf_eq_some (qefStep_univRed_vars_lt hvi).1
                          have hw_mem := mem_vars_of_quantOf_eq_some hqw
                          exact huw (levelOf_inj_of_nodup Φ.wf_prefix hu_mem hw_mem (heq.trans hlev_w.symm))
                        omega
                      have hok := hred_ok i hi hit
                      rw [hs] at hok
                      exact hok hu_lt'
            cases hff : firstFalsifiedQEF w (pefExtEval base defs cur) steps with
            | none =>
                rw [hff] at hff_spec
                exact hkeep fun i hi _ => hff_spec i hi
            | some bFound =>
                rw [hff] at hff_spec
                obtain ⟨iStar, hiStar, idxStar, conclStar, hgetStar, hfalStar, hminStar⟩ := hff_spec
                by_cases hi_le_t : iStar ≤ t
                · have hbStar_eq : bStar = bFound := by simp only [bStar, hff, Option.getD_some]
                  have hviStar := qefStepsValid_getElem steps [] hval iStar hiStar
                  rw [hgetStar, List.nil_append] at hviStar
                  obtain ⟨_, ⟨φ₀, hgetφ₀, hconcl_eq, hφ₀_vars⟩, _⟩ := qefStep_univRed_vars_lt hviStar
                  have hidx_lt_take : idxStar < ((steps.take iStar).map QEFStep.formula).length :=
                    (List.getElem?_eq_some_iff.mp hgetφ₀).1
                  rw [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hiStar)] at hidx_lt_take
                  have hidx_lt : idxStar < steps.length := Nat.lt_trans hidx_lt_take hiStar
                  have hφ₀_eq : (steps[idxStar]'hidx_lt).formula = φ₀ := by
                    have h2 := (List.getElem?_eq_some_iff.mp hgetφ₀).2
                    simpa only [List.getElem_map, List.getElem_take] using h2
                  have hφ₀_max : φ₀.maxVarSucc ≤ base + defs.length := by
                    rw [← hφ₀_eq]; exact (hinfo _ (List.getElem_mem hidx_lt)).1
                  have hw_lt_base : w < base :=
                    Nat.lt_of_lt_of_le (lt_pcnfVarBound_of_mem_prefixVars (mem_vars_of_quantOf_eq_some hqw)) hge
                  refine ⟨idxStar, hidx_lt, ?_, ?_, ?_⟩
                  · intro v hv
                    rw [hφ₀_eq] at hv
                    rcases hφ₀_vars v hv with rfl | hdep
                    · rw [extDepLevel_lt_base Φ base defs hw_lt_base, hlev_w, hlen']
                    · rw [hlev_w, hlen'] at *; omega
                  · rw [hφ₀_eq]
                    rw [hconcl_eq, eval_pformSubstBool] at hfalStar
                    rw [← hfalStar]
                    apply PForm.eval_congr_occurs φ₀
                    intro v hv
                    have hv_lt : v < base + defs.length :=
                      Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hφ₀_max
                    rcases hφ₀_vars v hv with rfl | hdep
                    · rw [pefExtEval_lt base defs (updateAssign cur v bStar) hw_lt_base,
                        updateAssign_self, updateAssign_self, hbStar_eq]
                    · have hvw : v ≠ w := by
                        intro heq; subst heq
                        rw [extDepLevel_lt_base Φ base defs hw_lt_base] at hdep; omega
                      rw [updateAssign_ne _ hvw]
                      exact pefExtEval_congr_depLevel Φ base defs hvalid P₁.length
                        (fun z _ hz_lev => updateAssign_ne cur
                          (fun heq => by rw [heq, hlev_w] at hz_lev; omega) bStar)
                        v hv_lt (by rw [hlev_w] at hdep; omega)
                  · intro i hi hi_le_idx
                    have hi_lt_star : i < iStar := Nat.lt_of_le_of_lt hi_le_idx hidx_lt_take
                    have hi_le_t' : i ≤ t := Nat.le_trans (Nat.le_of_lt hi_lt_star) hi_le_t
                    cases hs : steps[i]'hi with
                    | prop _ => trivial
                    | univRed u' b idx concl =>
                        intro hu_lt
                        rw [hlen'] at hu_lt
                        have hci := hinfo _ (List.getElem_mem hi)
                        rw [hs] at hci
                        rw [hcongr_upd bStar concl hci.1 (fun v hv => by
                          have := hci.2 u' b idx concl rfl v hv; omega)]
                        by_cases huw : u' = w
                        · have hm := hminStar i hi_lt_star
                          rw [hs] at hm
                          exact hm huw
                        · have hu_lt' : levelOf Φ.qprefix u' < P₁.length := by
                            have hne_lev : levelOf Φ.qprefix u' ≠ P₁.length := fun heq => by
                              have hvi := qefStepsValid_getElem steps [] hval i hi
                              rw [hs] at hvi
                              have hu_mem := mem_vars_of_quantOf_eq_some (qefStep_univRed_vars_lt hvi).1
                              have hw_mem := mem_vars_of_quantOf_eq_some hqw
                              exact huw (levelOf_inj_of_nodup Φ.wf_prefix hu_mem hw_mem (heq.trans hlev_w.symm))
                            omega
                          have hok := hred_ok i hi hi_le_t'
                          rw [hs] at hok
                          exact hok hu_lt'
                · exact hkeep fun i hi hit => hminStar i (by omega)

/-- **Winning Universal Strategy Extraction for `EF + ∀-red` (`[propext, Quot.sound]`):**
Every `QEFProof Φ` refutation yields a winning causal universal countermodel strategy
`extractQEFStrategy π` falsifying `Φ.matrix` on every existential assignment `e`. -/
theorem qEF_extracts_winning_strategy {Φ : PCNF} (π : QEFProof Φ) :
    (extractQEFStrategy π).falsifies := by
  intro e
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast_eq : (π.steps[π.steps.length - 1]'hlast_idx).formula = PForm.bot := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_bot
  have hinv0 : QEFExtractInv (Φ := Φ) π.base π.defs π.steps ([] : Prefix).length (fun _ => false) := by
    refine ⟨π.steps.length - 1, hlast_idx, ?_, ?_, ?_⟩
    · intro v hv; rw [hlast_eq] at hv; cases hv
    · rw [hlast_eq]; rfl
    · intro i hi _
      cases π.steps[i]'hi with
      | prop _ => trivial
      | univRed _ _ _ _ => intro hlt; exact False.elim (Nat.not_lt_zero _ hlt)
  exact qefExtract_prefix_walk π.base_ge π.extValid π.valid e [] Φ.qprefix
    (List.nil_append _).symm (fun _ => false)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ => rfl) hinv0

/-- **Winning Universal Strategy Extraction for `Frege + ∀-red` (`[propext, Quot.sound]`):**
Every `QFregeProof Φ` refutation yields a winning causal universal strategy. -/
theorem qFrege_extracts_winning_strategy {Φ : PCNF} (π : QFregeProof Φ) :
    (extractQEFStrategy π.toQEF).falsifies :=
  qEF_extracts_winning_strategy π.toQEF

/-! ### Part 3B: Constant-Depth `AC⁰` Strategy Compilation (`qAC0Frege_extracts_ac0_strategy`) -/

private theorem ac0EvalGates_length_local (x : OracleCircuit.Word) (gs : List AC0GateOp)
    (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold ac0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem ac0EvalGates_append_local (x : OracleCircuit.Word) (gs₁ gs₂ : List AC0GateOp)
    (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) := by
  unfold ac0EvalGates; exact List.foldl_append

private theorem ac0EvalGates_lookup_prefix_local (x : OracleCircuit.Word)
    (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) (i : Nat) (hi : i < prev.length + gs₁.length) :
    OracleCircuit.lookup (ac0EvalGates x (gs₁ ++ gs₂) prev) i =
      OracleCircuit.lookup (ac0EvalGates x gs₁ prev) i := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, ac0EvalGates_append_local, ac0EvalGates]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [OracleCircuit.lookup, List.getElem?_append_left
        (by rw [ac0EvalGates_length_local, List.length_append]; omega)]
      exact ih

private theorem ac0Depths_length_local (gs : List AC0GateOp) : (ac0Depths gs).length = gs.length := by
  unfold ac0Depths
  suffices h : ∀ (l : List AC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + l.length by
    simpa using h gs []
  intro l; induction l with
  | nil => intro ds; rfl
  | cons g gs ih =>
      intro ds
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem ac0Depths_append_local (gs₁ gs₂ : List AC0GateOp) :
    ac0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) (ac0Depths gs₁) := by
  unfold ac0Depths; exact List.foldl_append

private theorem ac0Depths_getD_prefix_local (gs₁ gs₂ : List AC0GateOp) (i : Nat) (hi : i < gs₁.length) :
    (ac0Depths (gs₁ ++ gs₂)).getD i 0 = (ac0Depths gs₁).getD i 0 := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, ac0Depths_append_local, List.foldl_cons, List.foldl_nil,
        List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [ac0Depths_length_local, List.length_append]; omega),
        ← List.getD_eq_getElem?_getD]
      exact ih

private theorem ac0Depths_snoc_last (gs : List AC0GateOp) (g : AC0GateOp) :
    (ac0Depths (gs ++ [g])).getD gs.length 0 = ac0GateDepth (ac0Depths gs) g := by
  rw [ac0Depths_append_local, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [ac0Depths_length_local]),
    ac0Depths_length_local, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem ac0EvalGates_snoc_last (x : OracleCircuit.Word) (gs : List AC0GateOp)
    (g : AC0GateOp) :
    OracleCircuit.lookup (ac0EvalGates x (gs ++ [g]) []) gs.length =
      g.eval x (ac0EvalGates x gs []) := by
  rw [ac0EvalGates_append_local, ac0EvalGates, List.foldl_cons, List.foldl_nil,
    OracleCircuit.lookup, List.getElem?_append_right (by rw [ac0EvalGates_length_local]; simp),
    ac0EvalGates_length_local, List.length_nil, Nat.zero_add, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private def AC0StateOK (vc dMax : Nat) (gs : List AC0GateOp) : Prop :=
  (∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).valid vc i = true) ∧
  (∀ (i : Nat), i < gs.length → (ac0Depths gs).getD i 0 ≤ dMax)

private theorem ac0StateOK_snoc {vc dMax : Nat} {gs : List AC0GateOp} {g : AC0GateOp}
    (h : AC0StateOK vc dMax gs) (hvg : g.valid vc gs.length = true)
    (hdg : ac0GateDepth (ac0Depths gs) g ≤ dMax) :
    AC0StateOK vc dMax (gs ++ [g]) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]; exact h.1 i hlt
    · have hieq : i = gs.length := by omega
      subst hieq
      simpa only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] using hvg
  · rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · rw [ac0Depths_getD_prefix_local gs [g] i hlt]; exact h.2 i hlt
    · have hieq : i = gs.length := by omega
      subst hieq; rw [ac0Depths_snoc_last]; exact hdg

private theorem ac0GateDepth_le_of_srcs {ds : List Nat} {srcs : List Nat} {B : Nat}
    (h : ∀ s ∈ srcs, ds.getD s 0 ≤ B) :
    srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ B := by
  suffices hgen : ∀ (l : List Nat) (acc : Nat), acc ≤ B → (∀ s ∈ l, ds.getD s 0 ≤ B) →
      l.foldl (fun a s => max a (ds.getD s 0)) acc ≤ B from hgen srcs 0 (Nat.zero_le B) h
  intro l; induction l with
  | nil => intro acc ha _; exact ha
  | cons s ss ih =>
      intro acc ha hall
      exact ih _ (Nat.max_le.mpr ⟨ha, hall s List.mem_cons_self⟩)
        (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs'))

private theorem ac0Depth_le_of_stateOK {C : AC0Circuit} {dMax : Nat}
    (h : AC0StateOK C.varCount dMax C.gates) : C.depth ≤ dMax := by
  unfold AC0Circuit.depth
  suffices hgen : ∀ (l : List Nat) (acc : Nat), acc ≤ dMax → (∀ x ∈ l, x ≤ dMax) →
      l.foldl max acc ≤ dMax by
    refine hgen (ac0Depths C.gates) 0 (Nat.zero_le dMax) fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < C.gates.length := (ac0Depths_length_local C.gates) ▸ hi
    have hget := h.2 i hi'
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
  intro l; induction l with
  | nil => intro acc ha _; exact ha
  | cons y ys ih =>
      intro acc ha hall
      exact ih _ (Nat.max_le.mpr ⟨ha, hall y List.mem_cons_self⟩)
        (fun z hz => hall z (List.mem_cons_of_mem _ hz))

/-- Compile a threshold-free `PKTFormula N` into unbounded-fan-in `AC0GateOp`s appended to `gs`,
using wire map `wireOf : Fin N → Nat` for variables. -/
def compileNoThPKT {N : Nat} (wireOf : Fin N → Nat) :
    PKTFormula N → List AC0GateOp → List AC0GateOp × Nat
  | .var v, gs => (gs, wireOf v)
  | .const b, gs => (gs ++ [.const b], gs.length)
  | .neg φ, gs =>
      let r := compileNoThPKT wireOf φ gs
      (r.1 ++ [.neg r.2], r.1.length)
  | .andList fs, gs =>
      let r := compileList wireOf fs gs
      (r.1 ++ [.andGate r.2], r.1.length)
  | .orList fs, gs =>
      let r := compileList wireOf fs gs
      (r.1 ++ [.orGate r.2], r.1.length)
  | .th _ _, gs => (gs ++ [.const false], gs.length)
where
  compileList {N : Nat} (wireOf : Fin N → Nat) :
      List (PKTFormula N) → List AC0GateOp → List AC0GateOp × List Nat
    | [], gs => (gs, [])
    | f :: fs, gs =>
        let r₁ := compileNoThPKT wireOf f gs
        let r₂ := compileList wireOf fs r₁.1
        (r₂.1, r₁.2 :: r₂.2)

mutual
  private theorem compileNoThPKT_spec {N vc dBase dMax : Nat} (wireOf : Fin N → Nat)
      (x : OracleCircuit.Word) (a : Assignment N) :
      ∀ (φ : PKTFormula N) (gs : List AC0GateOp),
        AC0StateOK vc dMax gs →
        φ.hasNoThreshold = true →
        dBase + φ.depth ≤ dMax →
        (∀ v : Fin N, pktOccursIn v φ = true →
          wireOf v < gs.length ∧
          (ac0Depths gs).getD (wireOf v) 0 ≤ dBase ∧
          OracleCircuit.lookup (ac0EvalGates x gs []) (wireOf v) = a v) →
        let r := compileNoThPKT wireOf φ gs
        (∃ extra, r.1 = gs ++ extra) ∧
        r.1.length ≤ gs.length + φ.size ∧
        AC0StateOK vc dMax r.1 ∧
        r.2 < r.1.length ∧
        (ac0Depths r.1).getD r.2 0 ≤ dBase + φ.depth ∧
        OracleCircuit.lookup (ac0EvalGates x r.1 []) r.2 = φ.eval a
    | .var v, gs, hok, _, _, hwire => by
        obtain ⟨hv_lt, hv_d, hv_ev⟩ := hwire v (decide_eq_true rfl)
        dsimp only [compileNoThPKT]
        exact ⟨⟨[], (List.append_nil gs).symm⟩, by simp [PKTFormula.size], hok, hv_lt,
          by simpa only [PKTFormula.depth, Nat.add_zero] using hv_d, hv_ev⟩
    | .const b, gs, hok, _, _, _ => by
        dsimp only [compileNoThPKT]
        refine ⟨⟨[.const b], rfl⟩, by simp [PKTFormula.size], ac0StateOK_snoc hok rfl (Nat.zero_le _),
          by simp, by rw [ac0Depths_snoc_last]; exact Nat.zero_le _, by rw [ac0EvalGates_snoc_last]; rfl⟩
    | .neg φ, gs, hok, hnt, hd, hwire => by
        have ih := compileNoThPKT_spec wireOf x a φ gs hok hnt hd hwire
        obtain ⟨⟨ex, hex⟩, hlen, hok1, hout_lt, hout_d, hout_ev⟩ := ih
        dsimp only [compileNoThPKT]
        refine ⟨⟨ex ++ [.neg (compileNoThPKT wireOf φ gs).2], by rw [hex, List.append_assoc]⟩,
          by simp only [List.length_append, List.length_singleton, PKTFormula.size]; omega,
          ac0StateOK_snoc hok1 (decide_eq_true hout_lt) (Nat.le_trans hout_d hd), by simp,
          by rw [ac0Depths_snoc_last]; exact hout_d,
          by rw [ac0EvalGates_snoc_last]; simp only [AC0GateOp.eval, hout_ev, PKTFormula.eval]⟩
    | .andList fs, gs, hok, hnt, hd, hwire => by
        have hlist := compileNoThPKTList_spec (dBase := dBase) wireOf x a fs gs hok hnt
          (by simp [PKTFormula.depth] at hd; omega) hwire
        obtain ⟨⟨ex, hex⟩, hlen, hok1, houts_lt, houts_d, houts_ev⟩ := hlist
        dsimp only [compileNoThPKT]
        have hvg : (AC0GateOp.andGate (compileNoThPKT.compileList wireOf fs gs).2).valid vc
            (compileNoThPKT.compileList wireOf fs gs).1.length = true :=
          List.all_eq_true.mpr fun s hs => decide_eq_true (houts_lt s hs)
        have hdg : ac0GateDepth (ac0Depths (compileNoThPKT.compileList wireOf fs gs).1)
            (.andGate (compileNoThPKT.compileList wireOf fs gs).2) ≤ dBase + (PKTFormula.andList fs).depth := by
          dsimp only [ac0GateDepth, PKTFormula.depth]
          have hf := ac0GateDepth_le_of_srcs houts_d
          omega
        refine ⟨⟨ex ++ [.andGate (compileNoThPKT.compileList wireOf fs gs).2],
          by rw [hex, List.append_assoc]⟩,
          by simp only [List.length_append, List.length_singleton, PKTFormula.size]; omega,
          ac0StateOK_snoc hok1 hvg (Nat.le_trans hdg hd), by simp,
          by rw [ac0Depths_snoc_last]; exact hdg, ?_⟩
        rw [ac0EvalGates_snoc_last]
        simp only [AC0GateOp.eval, PKTFormula.eval, PKTFormula.evalAnd_eq_all]
        have hall : (compileNoThPKT.compileList wireOf fs gs).2.map
            (OracleCircuit.lookup (ac0EvalGates x (compileNoThPKT.compileList wireOf fs gs).1 [])) =
            fs.map (PKTFormula.eval a) := houts_ev
        simpa only [List.all_map, Function.id_comp] using congrArg (fun l => l.all id) hall
    | .orList fs, gs, hok, hnt, hd, hwire => by
        have hlist := compileNoThPKTList_spec (dBase := dBase) wireOf x a fs gs hok hnt
          (by simp [PKTFormula.depth] at hd; omega) hwire
        obtain ⟨⟨ex, hex⟩, hlen, hok1, houts_lt, houts_d, houts_ev⟩ := hlist
        dsimp only [compileNoThPKT]
        have hvg : (AC0GateOp.orGate (compileNoThPKT.compileList wireOf fs gs).2).valid vc
            (compileNoThPKT.compileList wireOf fs gs).1.length = true :=
          List.all_eq_true.mpr fun s hs => decide_eq_true (houts_lt s hs)
        have hdg : ac0GateDepth (ac0Depths (compileNoThPKT.compileList wireOf fs gs).1)
            (.orGate (compileNoThPKT.compileList wireOf fs gs).2) ≤ dBase + (PKTFormula.orList fs).depth := by
          dsimp only [ac0GateDepth, PKTFormula.depth]
          have hf := ac0GateDepth_le_of_srcs houts_d
          omega
        refine ⟨⟨ex ++ [.orGate (compileNoThPKT.compileList wireOf fs gs).2],
          by rw [hex, List.append_assoc]⟩,
          by simp only [List.length_append, List.length_singleton, PKTFormula.size]; omega,
          ac0StateOK_snoc hok1 hvg (Nat.le_trans hdg hd), by simp,
          by rw [ac0Depths_snoc_last]; exact hdg, ?_⟩
        rw [ac0EvalGates_snoc_last]
        simp only [AC0GateOp.eval, PKTFormula.eval, PKTFormula.evalOr_eq_any]
        have hall : (compileNoThPKT.compileList wireOf fs gs).2.map
            (OracleCircuit.lookup (ac0EvalGates x (compileNoThPKT.compileList wireOf fs gs).1 [])) =
            fs.map (PKTFormula.eval a) := houts_ev
        simpa only [List.any_map, Function.id_comp] using congrArg (fun l => l.any id) hall
    | .th _ _, _, _, hnt, _, _ => by cases hnt

  private theorem compileNoThPKTList_spec {N vc dBase dMax : Nat} (wireOf : Fin N → Nat)
      (x : OracleCircuit.Word) (a : Assignment N) :
      ∀ (fs : List (PKTFormula N)) (gs : List AC0GateOp),
        AC0StateOK vc dMax gs →
        PKTFormula.hasNoThreshold.allNoTh fs = true →
        dBase + PKTFormula.depth.maxDepth fs ≤ dMax →
        (∀ v : Fin N, pktOccursIn.anyOccurs v fs = true →
          wireOf v < gs.length ∧
          (ac0Depths gs).getD (wireOf v) 0 ≤ dBase ∧
          OracleCircuit.lookup (ac0EvalGates x gs []) (wireOf v) = a v) →
        let r := compileNoThPKT.compileList wireOf fs gs
        (∃ extra, r.1 = gs ++ extra) ∧
        r.1.length ≤ gs.length + PKTFormula.size.sumSize fs ∧
        AC0StateOK vc dMax r.1 ∧
        (∀ s ∈ r.2, s < r.1.length) ∧
        (∀ s ∈ r.2, (ac0Depths r.1).getD s 0 ≤ dBase + PKTFormula.depth.maxDepth fs) ∧
        r.2.map (OracleCircuit.lookup (ac0EvalGates x r.1 [])) = fs.map (PKTFormula.eval a)
    | [], gs, hok, _, _, _ =>
        ⟨⟨[], (List.append_nil gs).symm⟩, Nat.le_refl _, hok,
          (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩
    | f :: fs, gs, hok, hnt, hd, hwire => by
        simp only [PKTFormula.hasNoThreshold.allNoTh, Bool.and_eq_true] at hnt
        simp only [PKTFormula.depth.maxDepth] at hd
        set r1 := compileNoThPKT wireOf f gs
        have hf := compileNoThPKT_spec (dBase := dBase) wireOf x a f gs hok hnt.1 (by omega)
          (fun v hv => hwire v (by simp [pktOccursIn.anyOccurs, hv]))
        obtain ⟨⟨ex1, hex1⟩, hlen1, hok1, ho1_lt, ho1_d, ho1_ev⟩ := hf
        have hwire2 : ∀ v : Fin N, pktOccursIn.anyOccurs v fs = true →
            wireOf v < r1.1.length ∧
            (ac0Depths r1.1).getD (wireOf v) 0 ≤ dBase ∧
            OracleCircuit.lookup (ac0EvalGates x r1.1 []) (wireOf v) = a v := by
          intro v hv
          obtain ⟨hv_lt, hv_d, hv_ev⟩ := hwire v (by simp [pktOccursIn.anyOccurs, hv])
          refine ⟨by rw [hex1, List.length_append]; omega, ?_, ?_⟩
          · rw [hex1, ac0Depths_getD_prefix_local gs ex1 _ hv_lt]; exact hv_d
          · rw [hex1, ac0EvalGates_lookup_prefix_local x gs ex1 [] _ (by simpa using hv_lt)]
            exact hv_ev
        have hfs := compileNoThPKTList_spec (dBase := dBase) wireOf x a fs r1.1 hok1 hnt.2 (by omega) hwire2
        obtain ⟨⟨ex2, hex2⟩, hlen2, hok2, ho2_lt, ho2_d, ho2_ev⟩ := hfs
        dsimp only [compileNoThPKT.compileList, r1] at *
        refine ⟨⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩,
          by simp only [PKTFormula.size.sumSize]; omega, hok2, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · rw [hex2, List.length_append]; omega
          · exact ho2_lt s hs'
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · rw [hex2, ac0Depths_getD_prefix_local _ ex2 _ ho1_lt]
            simp only [PKTFormula.depth.maxDepth]; omega
          · have := ho2_d s hs'
            simp only [PKTFormula.depth.maxDepth]; omega
        · simp only [List.map_cons, ho2_ev]
          congr 1
          rw [hex2, ac0EvalGates_lookup_prefix_local x _ ex2 [] _ (by simpa using ho1_lt)]
          exact ho1_ev
end

private theorem allNoTh_eq_all {N : Nat} : ∀ fs : List (PKTFormula N),
    PKTFormula.hasNoThreshold.allNoTh fs = fs.all PKTFormula.hasNoThreshold
  | [] => rfl
  | f :: fs => by simp only [PKTFormula.hasNoThreshold.allNoTh, List.all_cons, allNoTh_eq_all fs]

/-- Append `.neg` gates for every wire index in `ws`, returning the extended gate list and the
corresponding negated wire indices (preserving circuit depth). -/
def appendNegWires : List Nat → List AC0GateOp → List AC0GateOp × List Nat
  | [], gs => (gs, [])
  | w :: ws, gs =>
      let gs1 := gs ++ [.neg w]
      let r := appendNegWires ws gs1
      (r.1, gs.length :: r.2)

private theorem appendNegWires_spec {vc dMax dW : Nat} (x : OracleCircuit.Word) :
    ∀ (ws : List Nat) (gs : List AC0GateOp),
      AC0StateOK vc dMax gs →
      dW ≤ dMax →
      (∀ w ∈ ws, w < gs.length ∧ (ac0Depths gs).getD w 0 ≤ dW) →
      let r := appendNegWires ws gs
      (∃ extra, r.1 = gs ++ extra) ∧
      r.1.length = gs.length + ws.length ∧
      AC0StateOK vc dMax r.1 ∧
      (∀ s ∈ r.2, s < r.1.length ∧ (ac0Depths r.1).getD s 0 ≤ dW) ∧
      r.2.map (OracleCircuit.lookup (ac0EvalGates x r.1 [])) =
        ws.map (fun w => !OracleCircuit.lookup (ac0EvalGates x gs []) w)
  | [], gs, hok, _, _ => by
      dsimp only [appendNegWires]
      exact ⟨⟨[], (List.append_nil gs).symm⟩, by simp, hok, (fun _ h => by cases h), rfl⟩
  | w :: ws, gs, hok, hdW, hws => by
      obtain ⟨hw_lt, hw_d⟩ := hws w List.mem_cons_self
      let gs1 := gs ++ [.neg w]
      have hok1 : AC0StateOK vc dMax gs1 :=
        ac0StateOK_snoc hok (decide_eq_true hw_lt) (Nat.le_trans hw_d hdW)
      have hws' : ∀ w' ∈ ws, w' < gs1.length ∧ (ac0Depths gs1).getD w' 0 ≤ dW := by
        intro w' hw'
        obtain ⟨h1, h2⟩ := hws w' (List.mem_cons_of_mem _ hw')
        refine ⟨by simp only [gs1, List.length_append, List.length_singleton]; omega, ?_⟩
        rw [ac0Depths_getD_prefix_local gs [.neg w] w' h1]; exact h2
      have ih := appendNegWires_spec (dW := dW) x ws gs1 hok1 hdW hws'
      obtain ⟨⟨ex, hex⟩, hlen, hok2, hneg_ok, hneg_ev⟩ := ih
      dsimp only [appendNegWires]
      refine ⟨⟨.neg w :: ex, by rw [hex]; simp [gs1]⟩,
        by simp only [hlen, gs1, List.length_append, List.length_cons, List.length_nil]; omega,
        hok2, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · refine ⟨by simp only [hlen, gs1, List.length_append, List.length_singleton]; omega, ?_⟩
          rw [hex, ac0Depths_getD_prefix_local gs1 ex gs.length
            (by simp only [gs1, List.length_append, List.length_singleton]; omega),
            ac0Depths_snoc_last]
          exact hw_d
        · exact hneg_ok s hs'
      · simp only [List.map_cons]
        congr 1
        · rw [hex, ac0EvalGates_lookup_prefix_local x gs1 ex [] gs.length
            (by simp only [List.length_nil, Nat.zero_add, gs1, List.length_append, List.length_singleton]; omega),
            ac0EvalGates_snoc_last]
          rfl
        · rw [hneg_ev]
          refine List.map_congr_left fun w' hw' => ?_
          have h1 := (hws w' (List.mem_cons_of_mem _ hw')).1
          rw [ac0EvalGates_lookup_prefix_local x gs [.neg w] [] w' (by simpa using h1)]

/-- Compile a threshold-free `PKTSequent N` (`Γ ⇒ Δ`) into an `AC0GateOp` wire computing
`!(⋀ Γ) || (⋁ Δ)` at depth `≤ dBase + S.depth + 1` and added gate count `≤ 2 * S.size`. -/
def compileNoThSeq {N : Nat} (wireOf : Fin N → Nat) (S : PKTSequent N) (gs : List AC0GateOp) :
    List AC0GateOp × Nat :=
  let rL := compileNoThPKT.compileList wireOf S.lhs gs
  let rN := appendNegWires rL.2 rL.1
  let rR := compileNoThPKT.compileList wireOf S.rhs rN.1
  (rR.1 ++ [.orGate (rN.2 ++ rR.2)], rR.1.length)

private theorem compileNoThSeq_spec {N vc dBase dMax : Nat} (wireOf : Fin N → Nat)
    (x : OracleCircuit.Word) (a : Assignment N) (S : PKTSequent N) (gs : List AC0GateOp)
    (hok : AC0StateOK vc dMax gs)
    (hnt : pktSeqHasNoTh S = true)
    (hd : dBase + S.depth + 1 ≤ dMax)
    (hwire : ∀ v : Fin N, pktSeqOccursIn v S = true →
      wireOf v < gs.length ∧
      (ac0Depths gs).getD (wireOf v) 0 ≤ dBase ∧
      OracleCircuit.lookup (ac0EvalGates x gs []) (wireOf v) = a v) :
    let r := compileNoThSeq wireOf S gs
    (∃ extra, r.1 = gs ++ extra) ∧
    r.1.length ≤ gs.length + 2 * S.size ∧
    AC0StateOK vc dMax r.1 ∧
    r.2 < r.1.length ∧
    (ac0Depths r.1).getD r.2 0 ≤ dBase + S.depth + 1 ∧
    OracleCircuit.lookup (ac0EvalGates x r.1 []) r.2 = S.eval a := by
  simp only [pktSeqHasNoTh, Bool.and_eq_true] at hnt
  simp only [PKTSequent.depth] at hd
  have hL := compileNoThPKTList_spec (dBase := dBase) wireOf x a S.lhs gs hok
    (by rw [allNoTh_eq_all]; exact hnt.1) (by omega)
    (fun v hv => hwire v (by rw [pktSeqOccursIn, ← pktOccursIn_anyOccurs_eq_any, hv, Bool.true_or]))
  obtain ⟨⟨exL, hexL⟩, hlenL, hokL, hL_lt, hL_d, hL_ev⟩ := hL
  let rL := compileNoThPKT.compileList wireOf S.lhs gs
  have hN := appendNegWires_spec (dW := dBase + PKTFormula.depth.maxDepth S.lhs) x rL.2 rL.1 hokL
    (by omega) (fun w hw => ⟨hL_lt w hw, hL_d w hw⟩)
  obtain ⟨⟨exN, hexN⟩, hlenN, hokN, hN_ok, hN_ev⟩ := hN
  let rN := appendNegWires rL.2 rL.1
  have hwireR : ∀ v : Fin N, pktOccursIn.anyOccurs v S.rhs = true →
      wireOf v < rN.1.length ∧
      (ac0Depths rN.1).getD (wireOf v) 0 ≤ dBase ∧
      OracleCircuit.lookup (ac0EvalGates x rN.1 []) (wireOf v) = a v := by
    intro v hv
    obtain ⟨hv_lt, hv_d, hv_ev⟩ := hwire v (by
      rw [pktOccursIn_anyOccurs_eq_any] at hv; rw [pktSeqOccursIn, hv, Bool.or_true])
    have heq_gs : rN.1 = gs ++ (exL ++ exN) := by rw [hexN, hexL, List.append_assoc]
    refine ⟨by rw [heq_gs, List.length_append]; omega, ?_, ?_⟩
    · rw [heq_gs, ac0Depths_getD_prefix_local gs _ _ hv_lt]; exact hv_d
    · rw [heq_gs, ac0EvalGates_lookup_prefix_local x gs _ [] _ (by simpa using hv_lt)]; exact hv_ev
  have hR := compileNoThPKTList_spec (dBase := dBase) wireOf x a S.rhs rN.1 hokN
    (by rw [allNoTh_eq_all]; exact hnt.2) (by omega) hwireR
  obtain ⟨⟨exR, hexR⟩, hlenR, hokR, hR_lt, hR_d, hR_ev⟩ := hR
  let rR := compileNoThPKT.compileList wireOf S.rhs rN.1
  have hlen_rL2 : rL.2.length = S.lhs.length := by
    have h := congrArg List.length hL_ev
    simp only [List.length_map] at h; exact h
  have hvg : (AC0GateOp.orGate (rN.2 ++ rR.2)).valid vc rR.1.length = true := by
    refine List.all_eq_true.mpr fun s hs => decide_eq_true ?_
    rcases List.mem_append.mp hs with hsN | hsR
    · have := (hN_ok s hsN).1
      dsimp only [rN, rR] at this hexR ⊢
      rw [hexR, List.length_append]; omega
    · exact hR_lt s hsR
  have hdg : ac0GateDepth (ac0Depths rR.1) (.orGate (rN.2 ++ rR.2)) ≤ dBase + S.depth + 1 := by
    dsimp only [ac0GateDepth, PKTSequent.depth]
    have hf : (rN.2 ++ rR.2).foldl (fun acc s => max acc ((ac0Depths rR.1).getD s 0)) 0 ≤
        dBase + max (PKTFormula.depth.maxDepth S.lhs) (PKTFormula.depth.maxDepth S.rhs) := by
      apply ac0GateDepth_le_of_srcs
      intro s hs
      rcases List.mem_append.mp hs with hsN | hsR
      · obtain ⟨h1, h2⟩ := hN_ok s hsN
        dsimp only [rN, rR] at h1 h2 hexR ⊢
        rw [hexR, ac0Depths_getD_prefix_local _ exR s h1]; omega
      · have := hR_d s hsR; dsimp only [rR]; omega
    omega
  have hex_all : rR.1 = gs ++ (exL ++ exN ++ exR) := by
    rw [hexR, hexN, hexL]; simp [List.append_assoc]
  dsimp only [compileNoThSeq]
  refine ⟨⟨exL ++ exN ++ exR ++ [.orGate (rN.2 ++ rR.2)], by
    change rR.1 ++ [.orGate (rN.2 ++ rR.2)] = _; rw [hex_all]; simp [List.append_assoc]⟩, ?_,
    ac0StateOK_snoc hokR hvg (Nat.le_trans hdg hd), by simp, ?_, ?_⟩
  · have hlen_lhs := PKTFormula.length_le_sumSize S.lhs
    dsimp only [rL, rN, rR] at hlenL hlenN hlenR hlen_rL2 ⊢
    simp only [List.length_append, List.length_singleton, PKTSequent.size]
    omega
  · rw [ac0Depths_snoc_last]; exact hdg
  · rw [ac0EvalGates_snoc_last]
    simp only [AC0GateOp.eval, List.any_append, PKTSequent.eval]
    have hevN_rR : rN.2.any (OracleCircuit.lookup (ac0EvalGates x rR.1 [])) =
        !(S.lhs.all (PKTFormula.eval a)) := by
      have hmapN : rN.2.map (OracleCircuit.lookup (ac0EvalGates x rR.1 [])) =
          S.lhs.map (fun f => !f.eval a) := by
        have h1 : rN.2.map (OracleCircuit.lookup (ac0EvalGates x rR.1 [])) =
            rN.2.map (OracleCircuit.lookup (ac0EvalGates x rN.1 [])) := by
          refine List.map_congr_left fun s hs => ?_
          rw [hexR, ac0EvalGates_lookup_prefix_local x rN.1 exR [] s (by simpa using (hN_ok s hs).1)]
        rw [h1, hN_ev]
        have hnotL := congrArg (List.map not) hL_ev
        simpa only [List.map_map, Function.comp_def] using hnotL
      have hnot_all : ∀ l : List Bool, l.any not = !(l.all id) := by
        intro l; induction l with
        | nil => rfl
        | cons b bs ih => cases b <;> simp [ih]
      have hLHS : rN.2.any (OracleCircuit.lookup (ac0EvalGates x rR.1 [])) =
          (rN.2.map (OracleCircuit.lookup (ac0EvalGates x rR.1 []))).any id := by
        simp [List.any_map]
      rw [hLHS, hmapN]
      have h2 : (S.lhs.map (fun f => !f.eval a)).any id = (S.lhs.map (PKTFormula.eval a)).any not := by
        simp only [List.any_map]; rfl
      rw [h2, hnot_all, List.all_map]; rfl
    have hevR_rR : rR.2.any (OracleCircuit.lookup (ac0EvalGates x rR.1 [])) =
        S.rhs.any (PKTFormula.eval a) := by
      simpa only [List.any_map, Function.id_comp] using congrArg (fun l => l.any id) hR_ev
    rw [hevN_rR, hevR_rR]

/-- Extract the ordered list of `(b, concl)` pairs for all `∀-red` steps on universal variable `u`. -/
def filterUnivRedQPKT {Φ : PCNF} (u : Nat) :
    List (QPKTStep Φ) → List (Bool × PKTSequent (pcnfVarBound Φ))
  | [] => []
  | s :: ss =>
      match s with
      | .univRed u' b _ concl =>
          if u'.val = u then (b, concl) :: filterUnivRedQPKT u ss
          else filterUnivRedQPKT u ss
      | .prop _ => filterUnivRedQPKT u ss

/-- First-falsified `Option Bool` directly on the filtered `(b, S)` list. -/
def firstFalsifiedPairs {N : Nat} (a : Assignment N) : List (Bool × PKTSequent N) → Option Bool
  | [] => none
  | (b, S) :: rest => if !S.eval a then some b else firstFalsifiedPairs a rest

private theorem firstFalsifiedQPKT_eq_pairs {Φ : PCNF} (u : Nat) (a : QAssign) :
    ∀ steps : List (QPKTStep Φ),
      firstFalsifiedQPKT u a steps =
        firstFalsifiedPairs (qAssignToFin a) (filterUnivRedQPKT u steps)
  | [] => rfl
  | s :: ss => by
      cases s with
      | prop _ => exact firstFalsifiedQPKT_eq_pairs u a ss
      | univRed u' b _ concl =>
          dsimp only [firstFalsifiedQPKT, filterUnivRedQPKT]
          by_cases hu : u'.val = u
          · simp only [hu, decide_true, Bool.true_and, ↓reduceIte, firstFalsifiedPairs,
              firstFalsifiedQPKT_eq_pairs u a ss]
          · simp only [hu, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              firstFalsifiedQPKT_eq_pairs u a ss]

/-- Compile a list of `(b_r, S_r)` `∀-red` pairs into wire indices `[(b_r, w_r)]`. -/
def compileSeqPairs {N : Nat} (wireOf : Fin N → Nat) :
    List (Bool × PKTSequent N) → List AC0GateOp → List AC0GateOp × List (Bool × Nat)
  | [], gs => (gs, [])
  | (b, S) :: rest, gs =>
      let r1 := compileNoThSeq wireOf S gs
      let r2 := compileSeqPairs wireOf rest r1.1
      (r2.1, (b, r1.2) :: r2.2)

/-- Build the parallel depth-`+2` first-falsified selector gates: for each `(true, w_r)` with
prior wires `prevW`, emit `neg w_r` and `andGate (neg_w_r :: prevW)`. -/
def buildSelectorTerms : List (Bool × Nat) → List Nat → List AC0GateOp → List AC0GateOp × List Nat
  | [], _, gs => (gs, [])
  | (b, w) :: rest, prevW, gs =>
      if b then
        let negIdx := gs.length
        let gs1 := gs ++ [.neg w]
        let andIdx := gs1.length
        let gs2 := gs1 ++ [.andGate (negIdx :: prevW)]
        let r := buildSelectorTerms rest (prevW ++ [w]) gs2
        (r.1, andIdx :: r.2)
      else
        buildSelectorTerms rest (prevW ++ [w]) gs

/-- Compile the constant-depth (`≤ dBase + d + 3`) parallel First-Falsified `∀-red` Selector MUX
for universal variable `u` in `AC0GateOp`s. -/
def compileFirstFalsifiedAC0 {Φ : PCNF} (u : Nat) (wireOf : Fin (pcnfVarBound Φ) → Nat)
    (steps : List (QPKTStep Φ)) (gs : List AC0GateOp) : List AC0GateOp × Nat :=
  let pairs := filterUnivRedQPKT u steps
  let rSeqs := compileSeqPairs wireOf pairs gs
  let rSel := buildSelectorTerms rSeqs.2 [] rSeqs.1
  (rSel.1 ++ [.orGate rSel.2], rSel.1.length)

private theorem buildSelectorTerms_spec {vc dW dMax : Nat} (x : OracleCircuit.Word) :
    ∀ (ps : List (Bool × Nat)) (prevW : List Nat) (gs : List AC0GateOp),
      AC0StateOK vc dMax gs →
      dW + 1 ≤ dMax →
      (∀ w ∈ prevW, w < gs.length ∧ (ac0Depths gs).getD w 0 ≤ dW) →
      (∀ p ∈ ps, p.2 < gs.length ∧ (ac0Depths gs).getD p.2 0 ≤ dW) →
      let r := buildSelectorTerms ps prevW gs
      (∃ extra, r.1 = gs ++ extra) ∧
      r.1.length ≤ gs.length + 2 * ps.length ∧
      AC0StateOK vc dMax r.1 ∧
      (∀ s ∈ r.2, s < r.1.length ∧ (ac0Depths r.1).getD s 0 ≤ dW + 1) ∧
      r.2.any (OracleCircuit.lookup (ac0EvalGates x r.1 [])) =
        (prevW.all (OracleCircuit.lookup (ac0EvalGates x gs [])) &&
          (ps.foldr (fun p acc =>
            if !OracleCircuit.lookup (ac0EvalGates x gs []) p.2 then p.1 else acc) false))
  | [], prevW, gs, hok, _, _, _ => by
      dsimp only [buildSelectorTerms]
      refine ⟨⟨[], (List.append_nil gs).symm⟩, by simp, hok, (fun _ h => by cases h), ?_⟩
      simp
  | (b, w) :: rest, prevW, gs, hok, hdW, hprev, hps => by
      obtain ⟨hw_lt, hw_d⟩ := hps (b, w) List.mem_cons_self
      cases b with
      | false =>
          dsimp only [buildSelectorTerms]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hprev' : ∀ w' ∈ prevW ++ [w], w' < gs.length ∧ (ac0Depths gs).getD w' 0 ≤ dW := by
            intro w' hw'
            rcases List.mem_append.mp hw' with h1 | h2
            · exact hprev w' h1
            · rw [List.mem_singleton.mp h2]; exact ⟨hw_lt, hw_d⟩
          have ih := buildSelectorTerms_spec (dW := dW) x rest (prevW ++ [w]) gs hok hdW hprev'
            (fun p hp => hps p (List.mem_cons_of_mem _ hp))
          obtain ⟨hex, hlen, hok1, hs_ok, hev⟩ := ih
          refine ⟨hex, by simp only [List.length_cons]; omega, hok1, hs_ok, ?_⟩
          rw [hev, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
          simp only [List.foldr_cons]
          cases hevw : OracleCircuit.lookup (ac0EvalGates x gs []) w <;> simp
      | true =>
          dsimp only [buildSelectorTerms]
          simp only [↓reduceIte]
          let gs1 := gs ++ [.neg w]
          let gs2 := gs1 ++ [.andGate (gs.length :: prevW)]
          have hok1 : AC0StateOK vc dMax gs1 :=
            ac0StateOK_snoc hok (decide_eq_true hw_lt) (Nat.le_trans hw_d (by omega))
          have hvg2 : (AC0GateOp.andGate (gs.length :: prevW)).valid vc gs1.length = true := by
            refine List.all_eq_true.mpr fun s hs => decide_eq_true ?_
            rcases List.mem_cons.mp hs with rfl | hs'
            · simp only [gs1, List.length_append, List.length_singleton]; omega
            · have := (hprev s hs').1; simp only [gs1, List.length_append, List.length_singleton]; omega
          have hneg_d : (ac0Depths gs1).getD gs.length 0 ≤ dW := by
            rw [ac0Depths_snoc_last]; exact hw_d
          have hdg2 : ac0GateDepth (ac0Depths gs1) (.andGate (gs.length :: prevW)) ≤ dW + 1 := by
            dsimp only [ac0GateDepth]
            have hf : (gs.length :: prevW).foldl (fun acc s => max acc ((ac0Depths gs1).getD s 0)) 0 ≤ dW := by
              apply ac0GateDepth_le_of_srcs
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact hneg_d
              · obtain ⟨h1, h2⟩ := hprev s hs'
                rw [ac0Depths_getD_prefix_local gs [.neg w] s h1]; exact h2
            omega
          have hok2 : AC0StateOK vc dMax gs2 :=
            ac0StateOK_snoc hok1 hvg2 (Nat.le_trans hdg2 hdW)
          have hgs2_eq : gs2 = gs ++ [.neg w, .andGate (gs.length :: prevW)] := by
            simp [gs2, gs1]
          have hprev' : ∀ w' ∈ prevW ++ [w], w' < gs2.length ∧ (ac0Depths gs2).getD w' 0 ≤ dW := by
            intro w' hw'
            have h12 : w' < gs.length ∧ (ac0Depths gs).getD w' 0 ≤ dW := by
              rcases List.mem_append.mp hw' with h1 | h2
              · exact hprev w' h1
              · rw [List.mem_singleton.mp h2]; exact ⟨hw_lt, hw_d⟩
            refine ⟨by rw [hgs2_eq, List.length_append]; omega, ?_⟩
            rw [hgs2_eq, ac0Depths_getD_prefix_local gs _ w' h12.1]; exact h12.2
          have hps' : ∀ p ∈ rest, p.2 < gs2.length ∧ (ac0Depths gs2).getD p.2 0 ≤ dW := by
            intro p hp
            obtain ⟨h1, h2⟩ := hps p (List.mem_cons_of_mem _ hp)
            refine ⟨by rw [hgs2_eq, List.length_append]; omega, ?_⟩
            rw [hgs2_eq, ac0Depths_getD_prefix_local gs _ p.2 h1]; exact h2
          have ih := buildSelectorTerms_spec (dW := dW) x rest (prevW ++ [w]) gs2 hok2 hdW hprev' hps'
          obtain ⟨⟨ex, hex⟩, hlen, hok3, hs_ok, hev⟩ := ih
          have hgs2_len : gs2.length = gs.length + 2 := by
            simp [hgs2_eq]
          refine ⟨⟨[.neg w, .andGate (gs.length :: prevW)] ++ ex, by
            change (buildSelectorTerms rest (prevW ++ [w]) gs2).1 = _
            rw [hex, hgs2_eq, List.append_assoc]⟩,
            by change (buildSelectorTerms rest (prevW ++ [w]) gs2).1.length ≤ _
               simp only [List.length_cons]; omega,
            hok3, ?_, ?_⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · change gs1.length < (buildSelectorTerms rest (prevW ++ [w]) gs2).1.length ∧
                (ac0Depths (buildSelectorTerms rest (prevW ++ [w]) gs2).1).getD gs1.length 0 ≤ dW + 1
              refine ⟨by
                rw [hex]; simp only [gs2, gs1, List.length_append, List.length_singleton]; omega, ?_⟩
              rw [hex, ac0Depths_getD_prefix_local gs2 ex gs1.length (by simp [gs2]),
                ac0Depths_snoc_last]
              exact hdg2
            · exact hs_ok s hs'
          · change (gs1.length :: (buildSelectorTerms rest (prevW ++ [w]) gs2).2).any
              (OracleCircuit.lookup (ac0EvalGates x (buildSelectorTerms rest (prevW ++ [w]) gs2).1 [])) = _
            simp only [List.any_cons, hev]
            have hall_pref : ∀ (ext : List AC0GateOp) (l : List Nat), (∀ s ∈ l, s < gs.length) →
                l.all (OracleCircuit.lookup (ac0EvalGates x (gs ++ ext) [])) =
                  l.all (OracleCircuit.lookup (ac0EvalGates x gs [])) := by
              intro ext l; induction l with
              | nil => intro _; rfl
              | cons s ss ihs =>
                  intro hl
                  simp only [List.all_cons,
                    ac0EvalGates_lookup_prefix_local x gs ext [] s (by simpa using hl s List.mem_cons_self),
                    ihs fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')]
            have hand_ev : OracleCircuit.lookup (ac0EvalGates x (buildSelectorTerms rest (prevW ++ [w]) gs2).1 [])
                gs1.length =
                (!OracleCircuit.lookup (ac0EvalGates x gs []) w &&
                  prevW.all (OracleCircuit.lookup (ac0EvalGates x gs []))) := by
              rw [hex, ac0EvalGates_lookup_prefix_local x gs2 ex [] gs1.length
                (by simp only [List.length_nil, Nat.zero_add, gs2, List.length_append, List.length_singleton]; omega),
                ac0EvalGates_snoc_last]
              simp only [AC0GateOp.eval, List.all_cons]
              exact congrArg₂ (· && ·) (by rw [ac0EvalGates_snoc_last]; rfl)
                (hall_pref [.neg w] prevW fun s hs => (hprev s hs).1)
            have hprev_eq : (prevW ++ [w]).all (OracleCircuit.lookup (ac0EvalGates x gs2 [])) =
                (prevW.all (OracleCircuit.lookup (ac0EvalGates x gs [])) &&
                  OracleCircuit.lookup (ac0EvalGates x gs []) w) := by
              rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hgs2_eq]
              exact congrArg₂ (· && ·)
                (hall_pref _ prevW fun s hs => (hprev s hs).1)
                (ac0EvalGates_lookup_prefix_local x gs _ [] w (by simpa using hw_lt))
            have hfold_eq :
                rest.foldr (fun p acc =>
                  if !OracleCircuit.lookup (ac0EvalGates x gs2 []) p.2 then p.1 else acc) false =
                rest.foldr (fun p acc =>
                  if !OracleCircuit.lookup (ac0EvalGates x gs []) p.2 then p.1 else acc) false := by
              clear * - hps hgs2_eq
              induction rest with
              | nil => rfl
              | cons p ps ih =>
                  simp only [List.foldr_cons]
                  have hp_lt := (hps p (List.mem_cons_of_mem _ List.mem_cons_self)).1
                  have hpeq : OracleCircuit.lookup (ac0EvalGates x gs2 []) p.2 =
                      OracleCircuit.lookup (ac0EvalGates x gs []) p.2 := by
                    rw [hgs2_eq, ac0EvalGates_lookup_prefix_local x gs _ [] p.2 (by simpa using hp_lt)]
                  rw [hpeq, ih (fun q hq => hps q (by
                    rcases List.mem_cons.mp hq with rfl | hq'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq')))]
            rw [hand_ev, hprev_eq, hfold_eq]
            simp only [List.foldr_cons]
            cases OracleCircuit.lookup (ac0EvalGates x gs []) w <;>
              cases prevW.all (OracleCircuit.lookup (ac0EvalGates x gs [])) <;> simp

private theorem foldl_add_shift {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0
  | [], init => (Nat.add_zero init).symm
  | x :: xs, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x), Nat.add_assoc]

private theorem compileSeqPairs_spec {N vc dBase d dMax : Nat} (wireOf : Fin N → Nat)
    (x : OracleCircuit.Word) (a : Assignment N) :
    ∀ (ps : List (Bool × PKTSequent N)) (gs : List AC0GateOp),
      AC0StateOK vc dMax gs →
      dBase + d + 1 ≤ dMax →
      (∀ p ∈ ps, p.2.depth ≤ d ∧ pktSeqHasNoTh p.2 = true) →
      (∀ p ∈ ps, ∀ v : Fin N, pktSeqOccursIn v p.2 = true →
        wireOf v < gs.length ∧
        (ac0Depths gs).getD (wireOf v) 0 ≤ dBase ∧
        OracleCircuit.lookup (ac0EvalGates x gs []) (wireOf v) = a v) →
      let r := compileSeqPairs wireOf ps gs
      (∃ extra, r.1 = gs ++ extra) ∧
      r.1.length ≤ gs.length + 2 * ps.foldl (fun acc p => acc + p.2.size) 0 ∧
      r.2.length = ps.length ∧
      AC0StateOK vc dMax r.1 ∧
      (∀ q ∈ r.2, q.2 < r.1.length ∧ (ac0Depths r.1).getD q.2 0 ≤ dBase + d + 1) ∧
      r.2.foldr (fun q acc => if !OracleCircuit.lookup (ac0EvalGates x r.1 []) q.2 then q.1 else acc) false =
        (firstFalsifiedPairs a ps).getD false
  | [], gs, hok, _, _, _ =>
      ⟨⟨[], (List.append_nil gs).symm⟩, Nat.le_refl _, rfl, hok, (fun _ h => by cases h), rfl⟩
  | (b, S) :: rest, gs, hok, hdMax, hps, hwire => by
      obtain ⟨hSd, hSnt⟩ := hps (b, S) List.mem_cons_self
      dsimp only at hSd hSnt
      have h1 := compileNoThSeq_spec (dBase := dBase) wireOf x a S gs hok hSnt (by omega)
        (hwire (b, S) List.mem_cons_self)
      obtain ⟨⟨ex1, hex1⟩, hlen1, hok1, ho1_lt, ho1_d, ho1_ev⟩ := h1
      let r1 := compileNoThSeq wireOf S gs
      have hwire2 : ∀ p ∈ rest, ∀ v : Fin N, pktSeqOccursIn v p.2 = true →
          wireOf v < r1.1.length ∧
          (ac0Depths r1.1).getD (wireOf v) 0 ≤ dBase ∧
          OracleCircuit.lookup (ac0EvalGates x r1.1 []) (wireOf v) = a v := by
        intro p hp v hv
        obtain ⟨h1, h2, h3⟩ := hwire p (List.mem_cons_of_mem _ hp) v hv
        refine ⟨by rw [hex1, List.length_append]; omega, ?_, ?_⟩
        · rw [hex1, ac0Depths_getD_prefix_local gs ex1 _ h1]; exact h2
        · rw [hex1, ac0EvalGates_lookup_prefix_local x gs ex1 [] _ (by simpa using h1)]; exact h3
      have h2 := compileSeqPairs_spec (dBase := dBase) (d := d) wireOf x a rest r1.1 hok1 hdMax
        (fun p hp => hps p (List.mem_cons_of_mem _ hp)) hwire2
      obtain ⟨⟨ex2, hex2⟩, hlen2, hlenP, hok2, hq_ok, hq_ev⟩ := h2
      dsimp only [compileSeqPairs, r1] at *
      refine ⟨⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩, ?_,
        by simp only [List.length_cons, hlenP], hok2, ?_, ?_⟩
      · simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift (fun p : Bool × PKTSequent N => p.2.size) rest S.size]; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · refine ⟨by rw [hex2, List.length_append]; omega, ?_⟩
          rw [hex2, ac0Depths_getD_prefix_local _ ex2 _ ho1_lt]; omega
        · exact hq_ok q hq'
      · simp only [List.foldr_cons, firstFalsifiedPairs]
        rw [hq_ev, hex2, ac0EvalGates_lookup_prefix_local x _ ex2 [] _ (by simpa using ho1_lt), ho1_ev]
        cases S.eval a <;> simp

private theorem filterUnivRedQPKT_size_le {Φ : PCNF} (u : Nat) :
    ∀ steps : List (QPKTStep Φ),
      (filterUnivRedQPKT u steps).length ≤ steps.length ∧
      (filterUnivRedQPKT u steps).foldl (fun acc p => acc + p.2.size) 0 ≤
        (steps.map QPKTStep.sequent).foldl (fun acc S => acc + S.size) 0
  | [] => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | s :: ss => by
      have ih := filterUnivRedQPKT_size_le u ss
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift PKTSequent.size (ss.map QPKTStep.sequent) s.sequent.size]
      cases s with
      | prop _ =>
          dsimp only [filterUnivRedQPKT]
          exact ⟨Nat.le_trans ih.1 (Nat.le_succ _), Nat.le_trans ih.2 (Nat.le_add_left _ _)⟩
      | univRed u' b idx concl =>
          dsimp only [filterUnivRedQPKT, QPKTStep.sequent]
          by_cases hu : u'.val = u
          · simp only [hu, ↓reduceIte, List.length_cons, List.foldl_cons, Nat.zero_add]
            rw [foldl_add_shift (fun p : Bool × PKTSequent (pcnfVarBound Φ) => p.2.size)
              (filterUnivRedQPKT u ss) concl.size]
            exact ⟨Nat.succ_le_succ ih.1, Nat.add_le_add_left ih.2 concl.size⟩
          · simp only [hu, ↓reduceIte]
            exact ⟨Nat.le_trans ih.1 (Nat.le_succ _), Nat.le_trans ih.2 (Nat.le_add_left _ _)⟩

private theorem steps_length_le_symbolSize {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ) :
    π.steps.length ≤ π.symbolSize := by
  have haux : ∀ (l : List (PKTSequent (pcnfVarBound Φ))) (init : Nat),
      init + l.length ≤ l.foldl (fun acc S => acc + S.size) init := by
    intro l; induction l with
    | nil => intro init; simp
    | cons S ls ih =>
        intro init
        have hpos : 1 ≤ S.size := by simp [PKTSequent.size]
        have h1 := ih (init + S.size)
        simp only [List.foldl_cons, List.length_cons]; omega
  have h0 := haux (π.steps.map QPKTStep.sequent) 0
  rw [List.length_map, Nat.zero_add] at h0
  dsimp only [QAC0FregeProof.symbolSize]; omega

/-- Constant-depth (`≤ d + 3`) `AC0Circuit` extracted from a `QAC0FregeProof d Φ` for the first
universal variable `zVar` immediately following `n` outer existential variables `0 .. n - 1`. -/
def extractQAC0CircuitForFirstUniv {d : Nat} {Φ : PCNF} (n zVar : Nat)
    (π : QAC0FregeProof d Φ) : AC0Circuit :=
  let gs₀ := (List.range n).map AC0GateOp.input
  let r := compileFirstFalsifiedAC0 zVar (fun v => v.val) π.steps gs₀
  { varCount := n, gates := r.1, output := r.2 }

private theorem extractQPKTRespAux_exist_list {Φ : PCNF} (steps : List (QPKTStep Φ))
    (zVar : Nat) (rest : Prefix) (e : QAssign) :
    ∀ (xs : List Nat) (cur : QAssign),
      extractQPKTRespAux steps (xs.map (Quant.exist, ·) ++ (.univ, zVar) :: rest) cur zVar e =
        (firstFalsifiedQPKT zVar
          (fun v => if decide (v ∈ xs) then e v else cur v) steps).getD false
  | [], cur => by
      simp only [List.map_nil, List.nil_append, extractQPKTRespAux, ↓reduceIte,
        List.not_mem_nil, decide_false, Bool.false_eq_true]
  | x :: xs, cur => by
      simp only [List.map_cons, List.cons_append, extractQPKTRespAux]
      rw [extractQPKTRespAux_exist_list steps zVar rest e xs (updateAssign cur x (e x))]
      congr 2; funext v
      by_cases hv : v ∈ xs
      · simp [hv]
      · by_cases hvx : v = x
        · subst hvx; simp [hv]
        · simp [hv, hvx]

private theorem extractQPKTRespAux_first_univ {Φ : PCNF} (n zVar : Nat) (rest : Prefix)
    (hpref : Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest)
    (steps : List (QPKTStep Φ)) (e : QAssign) :
    extractQPKTRespAux steps Φ.qprefix (fun _ => false) zVar e =
      (firstFalsifiedQPKT zVar (fun v => if v < n then e v else false) steps).getD false := by
  rw [hpref]
  have h := extractQPKTRespAux_exist_list steps zVar rest e (List.range n) (fun _ => false)
  simpa only [embedExistentialPrefix, List.mem_range, decide_eq_true_eq] using h

private theorem ac0StateOK_inputs (n dMax : Nat) :
    AC0StateOK n dMax ((List.range n).map AC0GateOp.input) ∧
    ∀ i < n,
      (ac0Depths ((List.range n).map AC0GateOp.input)).getD i 0 = 0 ∧
      ∀ x : OracleCircuit.Word,
        OracleCircuit.lookup (ac0EvalGates x ((List.range n).map AC0GateOp.input) []) i =
          OracleCircuit.lookup x i := by
  suffices h : ∀ m ≤ n,
      AC0StateOK n dMax ((List.range m).map AC0GateOp.input) ∧
      ∀ i < m,
        (ac0Depths ((List.range m).map AC0GateOp.input)).getD i 0 = 0 ∧
        ∀ x : OracleCircuit.Word,
          OracleCircuit.lookup (ac0EvalGates x ((List.range m).map AC0GateOp.input) []) i =
            OracleCircuit.lookup x i from h n (Nat.le_refl n)
  intro m; induction m with
  | zero =>
      intro _
      refine ⟨⟨(fun _ hi => by cases hi), (fun _ hi => by cases hi)⟩,
        fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
      intro hk
      obtain ⟨hok, hinfo⟩ := ih (by omega)
      have happ : (List.range (k + 1)).map AC0GateOp.input =
          (List.range k).map AC0GateOp.input ++ [AC0GateOp.input k] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      rw [happ]
      have hlen : ((List.range k).map AC0GateOp.input).length = k := by simp
      refine ⟨ac0StateOK_snoc hok (decide_eq_true (by omega)) (Nat.zero_le _), fun i hi => ?_⟩
      by_cases hik : i < k
      · obtain ⟨hd, hev⟩ := hinfo i hik
        refine ⟨?_, fun x => ?_⟩
        · rw [ac0Depths_getD_prefix_local _ _ i (by rw [hlen]; exact hik)]; exact hd
        · rw [ac0EvalGates_lookup_prefix_local x _ _ [] i (by simp [hlen, hik])]; exact hev x
      · have hieq : i = k := by omega
        subst hieq
        refine ⟨?_, fun x => ?_⟩
        · have h1 := ac0Depths_snoc_last ((List.range i).map AC0GateOp.input) (AC0GateOp.input i)
          rw [hlen] at h1; exact h1
        · have h1 := ac0EvalGates_snoc_last x ((List.range i).map AC0GateOp.input) (AC0GateOp.input i)
          rw [hlen] at h1; exact h1

private theorem levelOf_embedExistential_lt {Φ : PCNF} {n zVar : Nat} {rest : Prefix}
    (hpref : Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest)
    {v : Nat} (hlt : levelOf Φ.qprefix v < levelOf Φ.qprefix zVar) : v < n := by
  have hz_not_E : zVar ∉ prefixVars (embedExistentialPrefix n) := by
    have hnd := Φ.wf_prefix
    rw [hpref, List.map_append] at hnd
    exact fun hm => (List.nodup_append.mp hnd).2.2 zVar hm zVar List.mem_cons_self rfl
  have hz_lev : levelOf Φ.qprefix zVar = n := by
    rw [hpref, levelOf_append_right hz_not_E]
    simp [embedExistentialPrefix, levelOf]
  rw [hz_lev] at hlt
  by_cases hvn : v < n
  · exact hvn
  · exfalso
    have hv_not_E : v ∉ prefixVars (embedExistentialPrefix n) := by
      rw [prefixVars_embedExistentialPrefix]; intro hm; exact hvn (List.mem_range.mp hm)
    rw [hpref, levelOf_append_right hv_not_E] at hlt
    simp only [embedExistentialPrefix, List.length_map, List.length_range] at hlt
    omega

/-- **Theorem 1A — BBCJ Constant-Depth `AC⁰` Strategy Extraction from `AC⁰-Frege + ∀-red`:**
Given any depth-`d` `QAC0FregeProof d Φ` of a `PCNF` `Φ` whose prefix begins with `n` existential
variables `0 .. n - 1` followed by a universal variable `zVar`, the circuit
`C := extractQAC0CircuitForFirstUniv n zVar π` is well-formed on `n` inputs, has **constant depth
`≤ d + 3`** (independent of proof size), **linear gate count `≤ n + 4 * π.symbolSize + 2`**, and
computes the winning universal strategy `(extractQPKTStrategy π.toQTC0Frege).resp zVar` identically
on every `n`-bit input word. -/
theorem qAC0Frege_extracts_ac0_strategy {d n zVar : Nat} {rest : Prefix} {Φ : PCNF}
    (hpref : Φ.qprefix = embedExistentialPrefix n ++ (.univ, zVar) :: rest)
    (π : QAC0FregeProof d Φ) :
    let C := extractQAC0CircuitForFirstUniv n zVar π
    (extractQPKTStrategy π.toQTC0Frege).falsifies ∧
    C.WellFormed ∧
    C.varCount = n ∧
    C.depth ≤ d + 3 ∧
    C.gates.length ≤ n + 4 * π.symbolSize + 2 ∧
    ∀ (x : OracleCircuit.Word) (e : QAssign),
      (∀ i < n, e i = OracleCircuit.lookup x i) →
      C.eval x = (extractQPKTStrategy π.toQTC0Frege).resp zVar e := by
  intro C
  have hfals := qAC0Frege_extracts_winning_strategy π
  let gs₀ := (List.range n).map AC0GateOp.input
  have hgs₀_len : gs₀.length = n := by simp [gs₀]
  obtain ⟨hok₀, hinp₀⟩ := ac0StateOK_inputs n (d + 3)
  let pairs := filterUnivRedQPKT zVar π.steps
  have hpairs_info : ∀ p ∈ pairs, p.2.depth ≤ d ∧ pktSeqHasNoTh p.2 = true ∧
      ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v p.2 = true → v.val < n := by
    have hvars_all := qpktSteps_all_univRed_vars_lt π.valid
    have haux : ∀ (ss : List (QPKTStep Φ)),
        (∀ s ∈ ss, s.sequent.depth ≤ d ∧ pktSeqHasNoTh s.sequent = true ∧
          ∀ u' b idx concl, s = .univRed u' b idx concl →
            ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v concl = true →
              levelOf Φ.qprefix v.val < levelOf Φ.qprefix u'.val) →
        ∀ p ∈ filterUnivRedQPKT zVar ss, p.2.depth ≤ d ∧ pktSeqHasNoTh p.2 = true ∧
          ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v p.2 = true → v.val < n := by
      intro ss; induction ss with
      | nil => intro _ _ hp; cases hp
      | cons s tl ih =>
          intro hall p hp
          have iht := ih (fun s' hs' => hall s' (List.mem_cons_of_mem _ hs'))
          cases s with
          | prop _ => exact iht p hp
          | univRed u' b idx concl =>
              dsimp only [filterUnivRedQPKT] at hp
              by_cases hu : u'.val = zVar
              · simp only [hu, ↓reduceIte, List.mem_cons] at hp
                rcases hp with rfl | hp'
                · obtain ⟨hd', hnt', hvars'⟩ := hall _ List.mem_cons_self
                  refine ⟨hd', hnt', fun v hv => ?_⟩
                  have hlt := hvars' u' b idx concl rfl v hv
                  rw [hu] at hlt
                  exact levelOf_embedExistential_lt hpref hlt
                · exact iht p hp'
              · simp only [hu, ↓reduceIte] at hp; exact iht p hp
    exact haux π.steps (fun s hs => ⟨π.depth_le s hs, π.no_th s hs, hvars_all s hs⟩)
  have hcompile : ∀ (x : OracleCircuit.Word),
      let r := compileFirstFalsifiedAC0 zVar (fun v => v.val) π.steps gs₀
      AC0StateOK n (d + 3) r.1 ∧
      r.2 < r.1.length ∧
      r.1.length ≤ n + 4 * π.symbolSize + 2 ∧
      OracleCircuit.lookup (ac0EvalGates x r.1 []) r.2 =
        (firstFalsifiedQPKT zVar (fun v => if v < n then OracleCircuit.lookup x v else false)
          π.steps).getD false := by
    intro x
    let a : Assignment (pcnfVarBound Φ) :=
      qAssignToFin (fun v => if v < n then OracleCircuit.lookup x v else false)
    have hwire : ∀ p ∈ pairs, ∀ v : Fin (pcnfVarBound Φ), pktSeqOccursIn v p.2 = true →
        v.val < gs₀.length ∧
        (ac0Depths gs₀).getD v.val 0 ≤ 0 ∧
        OracleCircuit.lookup (ac0EvalGates x gs₀ []) v.val = a v := by
      intro p hp v hv
      have hvn := (hpairs_info p hp).2.2 v hv
      obtain ⟨hd0, hev0⟩ := hinp₀ v.val hvn
      refine ⟨by rw [hgs₀_len]; exact hvn, by dsimp only [gs₀]; omega, ?_⟩
      rw [hev0 x]; simp [a, qAssignToFin, hvn]
    have hseqs := compileSeqPairs_spec (dBase := 0) (d := d) (dMax := d + 3)
      (fun v => v.val) x a pairs gs₀ hok₀ (by omega)
      (fun p hp => ⟨(hpairs_info p hp).1, (hpairs_info p hp).2.1⟩) hwire
    obtain ⟨_, hlen_seqs, hlen_pairs, hok_seqs, hq_ok, hq_ev⟩ := hseqs
    have hsel := buildSelectorTerms_spec (dW := d + 1) (dMax := d + 3) x
      (compileSeqPairs (fun v => v.val) pairs gs₀).2 []
      (compileSeqPairs (fun v => v.val) pairs gs₀).1
      hok_seqs (by omega) (fun _ h => by cases h)
      (fun q hq => by obtain ⟨h1, h2⟩ := hq_ok q hq; exact ⟨h1, by omega⟩)
    obtain ⟨_, hlen_sel, hok_sel, hsel_ok, hsel_ev⟩ := hsel
    obtain ⟨hfilt_len, hfilt_sz⟩ := filterUnivRedQPKT_size_le zVar π.steps
    have hst_le := steps_length_le_symbolSize π
    dsimp only [compileFirstFalsifiedAC0]
    refine ⟨ac0StateOK_snoc hok_sel
      (List.all_eq_true.mpr fun s hs => decide_eq_true (hsel_ok s hs).1)
      (by
        dsimp only [ac0GateDepth]
        have hf := ac0GateDepth_le_of_srcs (B := d + 2) (fun s hs => (hsel_ok s hs).2)
        dsimp only [pairs] at hf
        omega),
      by simp, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      have hss : (π.steps.map QPKTStep.sequent).foldl (fun acc S => acc + S.size) 0 ≤ π.symbolSize := by
        dsimp only [QAC0FregeProof.symbolSize]; omega
      dsimp only [pairs] at hlen_seqs hlen_pairs hlen_sel
      omega
    · rw [ac0EvalGates_snoc_last]
      simp only [AC0GateOp.eval, firstFalsifiedQPKT_eq_pairs]
      dsimp only [pairs] at hsel_ev hq_ev
      rw [hsel_ev, List.all_nil, Bool.true_and, hq_ev]
  obtain ⟨hok_c, hout_lt, hlen_c, _⟩ := hcompile []
  refine ⟨hfals, ⟨hout_lt, fun i => hok_c.1 i.val i.isLt⟩, rfl,
    ac0Depth_le_of_stateOK hok_c, hlen_c, fun x e he => ?_⟩
  have hev := (hcompile x).2.2.2
  dsimp only [C, extractQAC0CircuitForFirstUniv, AC0Circuit.eval]
  rw [hev]
  dsimp only [extractQPKTStrategy, QAC0FregeProof.toQTC0Frege]
  rw [extractQPKTRespAux_first_univ n zVar rest hpref π.steps e]
  congr 2; funext v
  by_cases hvn : v < n
  · simp [hvn, he v hvn]
  · simp [hvn]

end PNP.QBFFregeStrategyCore

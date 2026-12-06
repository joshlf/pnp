/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ArithmeticOracleSchedule
import PNP.OracleCounterexample
import PNP.AlgebrizationBarrier
import PNP.ComputablePeanoProof
import PNP.OracleTrigger

/-!
# Hartmanis–Hopcroft Two-Sided Oracle Independence and Internalized Separating Family

This module formalizes the two-sided relativized `P vs NP` independence construction of
Hartmanis and Hopcroft (1976, `doi:10.1145/1008335.1008336`) inside Peano arithmetic (`Peano`),
backed by a genuine `Peano`-internalized Baker–Gill–Solovay (1975, `doi:10.1145/800105.803412`)
separating oracle family `bgsSepFamily` (`bgsSepDef`):

1. **Internalized Separating Family (`bgsSepDef`, `bgsSepAt`, `pa_bgsSep_not_relPeqNP`):**
   Unlike the `Nat`-level algebrizing separation oracle `PNP.AlgebrizationBarrier.sepOracle`
   (which operates purely on external `List Bool → Bool` functions and is not internalized inside
   `Peano`), `bgsSepVal` / `bgsSepDef` internalizes the cutoff diagonalization `cutoffBstar p q`
   (`if |q| < p then B*(q) else 0`, modified by a reserved-prefix finite extension table `S_j`
   across stages `j = 0, 1, ..., |q|`) as a `𝚺ᴬ₁` PR-blueprint construction `sepBlueprint` inside
   every model `V↓[ℒₒᵣ] ⊧* Peano`. In every model `M↓[ℒₒᵣ] ⊧* Peano`, `bgsSepAt p` agrees with
   `B*` on words of length `< p` and defeats **every** clocked candidate `w : M` (`∀ p w : M`).
   Its standard-`Nat` realization `bgsSepNat` is jointly `Primrec₂`, proves
   `InNPA (bgsSepNat p) (satBool (bgsSepNat p)) ∧ ¬InPA (bgsSepNat p) (satBool (bgsSepNat p))`,
   and explicitly contrasts with `PNP.AlgebrizationBarrier.sepOracle`.
2. **Parameterized Certificate & Self-Referential Switch (`hhOracleParam`, `hhRelSentence`):**
   Using a parameterized oracle certificate `oracleSpecCertParam O` matching
   `oracleSpecCertOf (substFirst σ O)` at every sentence `σ` together with
   `Bootstrapping.fixedpoint`, we obtain a sentence `hhRelSentence` satisfying
   `Peano ⊢ hhRelSentence 🡘 relPeqNP hh76OracleDef`, where `hh76OracleDef` switches on bounded
   proof codes `r ≤ |q|` of `⌜hhRelSentence⌝` avoiding earlier refutations `⌜∼hhRelSentence⌝`.
3. **Two-Sided Relativized Independence (`hh76_two_sided_oracle_independence`):**
   Assuming `[Entailment.Consistent Peano]`, `hh76Oracle` is `Primrec` and extensionally equal
   to `CircuitClosureOracle.bstar` on `Nat` (so `NP^{hh76Oracle} = P^{hh76Oracle}` holds truly via
   `baselineSolverCode`), yet neither `relPeqNP hh76OracleDef` nor `∼relPeqNP hh76OracleDef` is
   provable in `Peano`.

**Scope boundary.** Every theorem here concerns relativized oracle circuit-SAT (`satBool` /
`satFormula`) with an oracle explicitly constructed to depend on bounded `Peano` proofs of a
relativized collapse sentence; it does not establish independence of unrelativized `P vs NP`.
-/

namespace PNP.HH76TwoSidedOracleIndependence

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bounding.HierarchySymbol
open LogicalConnective (HomClass)
open LogicalConnective.HomClass (map_and map_or map_imply map_iff)
open LogicalConnective.Prop (and_eq or_eq arrow_eq iff_eq neg_eq)
open FirstOrder.Semiformula (Evalb eval_all eval_ex eval_substs eval_operator
  eval_bexsLT eval_ballLT eval_bexsLTSucc eval_ballLTSucc eval_rew)
open Matrix (comp₁ comp₂ comp₃ comp₄ cons_val_zero cons_val_one cons_val_succ
  fun_eq_vec_one fun_eq_vec_two fun_eq_vec_three fun_eq_vec_four constant_eq_singleton)
open Semiterm (val_operator val_bvar)
open PNP.ArithmeticCoding
open PNP.ArithmeticEvaluator (clock clockDef clock_defined)
open PNP.WordNormalization
open PNP.HFSWordTable
open PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure
open PNP.ArithmeticOracleSchedule
open PNP.CircuitClosureOracle (bstar bstar_primrec satBool satBool_iff_sat)
open PNP.CircuitClosureCollapse (solverCode solverCoeff solver_eval)
open PNP.OracleComplexityClasses (InPA InNPA inPA_iff_evalCode_eq)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec checkProofPeanoNat_iff)
open PNP.OracleCounterexample (baselineSolverCode baselineCertIndex baselineSolverCode_decides_bstar)
open PNP.OracleTrigger (triggeredOracle firstTrigger firstTrigger_none_iff firstTrigger_some_spec
  no_trigger_eq_baseline)

local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩

section Helpers
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {Γ : SigmaPiDelta} {k : Nat} {a b : (Fin k → V) → V}
private abbrev HPred (Γ : SigmaPiDelta) {k : Nat} (P : (Fin k → V) → Prop) :=
  (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P
private abbrev S1Fun {k : Nat} (f : (Fin k → V) → V) := 𝚺ᴬ₁.DefinableFunction f
private abbrev S1Pred {k : Nat} (P : (Fin k → V) → Prop) := HPred 𝚺 P
private abbrev fv := @DefinableFunction.var
private abbrev fc := @DefinableFunction.const
private abbrev f1 := @DefinableFunction₁.comp
private abbrev f2 := @DefinableFunction₂.comp
private abbrev f3 := @DefinableFunction₃.comp
private abbrev pA := @Definable.and
private abbrev pI := @Definable.imp
private abbrev pNot := @Definable.not
private abbrev pAll := @Definable.all
private abbrev pBall := @Definable.arithmetic_ball_lt
private abbrev pBexs := @Definable.arithmetic_bexs_lt
private abbrev pS1 {P : V → Prop} [𝚺ᴬ₁-Predicate[V] P] :
    S1Fun a → S1Pred (fun v => P (a v)) := DefinablePred.comp inferInstance
private theorem pE : S1Fun a → S1Fun b → HPred Γ (fun v => a v = b v) :=
  DefinableRel.comp DefinableRel.eq
private theorem pL : S1Fun a → S1Fun b → HPred Γ (fun v => a v < b v) :=
  DefinableRel.comp DefinableRel.lt
private theorem pLe (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => a v ≤ b v) :=
  (show (fun v => ¬b v < a v) = _ from funext fun _ => propext not_lt) ▸ pNot (pL hb ha)
private theorem pD2 {P : V → V → Prop} [h : 𝚫ᴬ₁-Relation[V] P] :
    S1Fun a → S1Fun b → HPred Γ (fun v => P (a v) (b v)) := DefinableRel.comp h.of_deltaOne
local instance : 𝚺ᴬ₁-Function₁[V] (π₁ ·) :=
  (inferInstance : 𝚺ᴬ₀-Function₁[V] (π₁ ·) via pi₁Def).to_definable.of_zero
local instance : 𝚺ᴬ₁-Function₁[V] (π₂ ·) :=
  (inferInstance : 𝚺ᴬ₀-Function₁[V] (π₂ ·) via pi₂Def).to_definable.of_zero
private theorem fun_eq_vec_five {α : Type*} (v : Fin 5 → α) :
    v = ![v 0, v 1, v 2, v 3, v 4] :=
  funext fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
private theorem comp₅ {α β : Type*} (f : α → β) (a b c d e : α) :
    f ∘ ![a, b, c, d, e] = ![f a, f b, f c, f d, f e] := by
  rw [fun_eq_vec_five (f ∘ _)]; rfl
private theorem fin1_eq {α : Type*} {f g : Fin 1 → α} (h0 : f 0 = g 0) : f = g :=
  funext (Fin.cases h0 fun i => i.elim0)
private theorem fin2_eq {α : Type*} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g :=
  funext (Fin.cases h0 (Fin.cases h1 fun i => i.elim0))
private theorem oLt (w : Fin 2 → V) :
    (FirstOrder.Semiformula.Operator.LT.lt (L := ℒₒᵣ)).val w ↔ w 0 < w 1 := by
  rw [fun_eq_vec_two w]; simp
private theorem oLe (w : Fin 2 → V) :
    (FirstOrder.Semiformula.Operator.LE.le (L := ℒₒᵣ)).val w ↔ w 0 ≤ w 1 := by
  rw [fun_eq_vec_two w]; simp
private theorem oAdd (w : Fin 2 → V) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val w = w 0 + w 1 := by
  rw [fun_eq_vec_two w]; simp
private theorem oZ (w : Fin 0 → V) : (Semiterm.Operator.Zero.zero (L := ℒₒᵣ)).val w = 0 := by
  rw [Matrix.empty_eq w]; simp
private theorem oO (w : Fin 0 → V) : (Semiterm.Operator.One.one (L := ℒₒᵣ)).val w = 1 := by
  rw [Matrix.empty_eq w]; simp
private theorem oN (n : Nat) (w : Fin 0 → V) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val w = (n : V) := by
  rw [Matrix.empty_eq w]; simp [numeral_eq_natCast]
private theorem lh_z : lh (0 : V) = 0 := by simp [emptyset_def]
private theorem not_lt0 {x : V} {P : Prop} (h : x < 0) : P :=
  (not_lt_of_ge (Arithmetic.zero_le x) h).elim
private theorem b01_cases {x : V} (h : x < 2) : x = 0 ∨ x = 1 :=
  le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp h)
private theorem succ_ne0 {x : V} (h : x ≠ 0) : ∃ y : V, x = y + 1 := by
  rcases zero_or_succ x with rfl | ⟨y, hy⟩
  · exact absurd rfl h
  · exact ⟨y, hy⟩
end Helpers

/-! ## Section 1: Parameterized Certificate & Self-Referential Diagonalization -/

section ParameterizedCert

/-- Relativized `P^O = NP^O` sentence asserting that some packed oracle machine `(e, c, k)`
decides `satFormula O` within polynomial clock `c * (|x| + 1)^k`. -/
def relPeqNP (O : ArithmeticSemisentence 1) : ArithmeticSentence :=
  ∃¹ (oracleSpecCertOf O)

/-- Substitutes a closed quoted sentence `⌜σ⌝` into the first parameter slot of a 2-ary
arithmetic semisentence `O`, yielding a 1-ary oracle predicate. -/
noncomputable def substFirst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 1 :=
  Rew.subst ![(⌜σ⌝ : FirstOrder.Semiterm ℒₒᵣ Empty 1), (#0 : FirstOrder.Semiterm ℒₒᵣ Empty 1)] ▹ O

/-- Parameterized single-gate evaluation relation threading parameter `s : V` into `O s q`. -/
def evalGateRelParam (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 5 :=
  “s b z vs g. ∃ tg i1 j2 is,
    !programDef.val tg g ∧ !coefficientDef.val i1 g ∧ !gIdx2Def.val j2 g ∧ !gSourcesDef.val is g ∧
    ((tg = 0 ∧ b = 0) ∨
     (tg ≠ 0 ∧ tg = 1 ∧ b = 1) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg = 2 ∧ !lookupBitHFSDef.val b z i1) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg = 3 ∧ ∃ b3, !lookupBitHFSDef.val b3 vs i1 ∧ !subDef.val b 1 b3) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg = 4 ∧ ∃ bl br,
       !lookupBitHFSDef.val bl vs i1 ∧ !lookupBitHFSDef.val br vs j2 ∧
       ((bl = 1 ∧ br = 1 ∧ b = 1) ∨ (¬(bl = 1 ∧ br = 1) ∧ b = 0))) ∨
     (tg ≠ 0 ∧ tg ≠ 1 ∧ tg ≠ 2 ∧ tg ≠ 3 ∧ tg ≠ 4 ∧ ∃ q,
       !mapLookupHFSDef.val q vs is ∧ ((!O s q ∧ b = 1) ∨ (¬!O s q ∧ b = 0))))”

/-- Parameterized circuit wire-trace relation threading `s`. -/
def gateTraceAtParam (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 5 :=
  “s k z gs tr. :Seq tr ∧ !lhDef.val (k + 1) tr ∧ !znthDef.val 0 tr 0 ∧
    ∀ st < k, ∃ vs vs' g b, !znthDef.val vs tr st ∧ !znthDef.val vs' tr (st + 1) ∧
      !znthDef.val g gs st ∧ !(evalGateRelParam O) s b z vs g ∧ !seqConsDef.val vs' vs b”

/-- Parameterized circuit satisfiability formula `satFormulaParam O s xs`. -/
def satFormulaParam (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 2 :=
  “s xs. ∃ pc c vc gs lgs out z tr vs,
    !parseCircuitHFSDef.val pc xs ∧ pc ≠ 0 ∧ !subDef.val c pc 1 ∧
    !programDef.val vc c ∧ !coefficientDef.val gs c ∧ !lhDef.val lgs gs ∧ !exponentDef.val out c ∧
    !wordDef.val z ∧ !lhDef.val vc z ∧
    !(gateTraceAtParam O) s lgs z gs tr ∧ !znthDef.val vs tr lgs ∧ !lookupBitHFSDef.val 1 vs out”

/-- Parameterized single-step oracle-machine transition relation threading `s`. -/
def stepRelParam (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 4 :=
  “s e cfg cfg'. ∃ m q, !oracleBranchModeDef.val m e cfg ∧ !cfgQueryWordDef.val q cfg ∧
    ((m = 2 ∧ ((!O s q ∧ !stepCfgByAnswerDef.val cfg' e cfg 1) ∨
      (¬!O s q ∧ !stepCfgByAnswerDef.val cfg' e cfg 0))) ∨
     (m ≠ 2 ∧ !stepCfgByAnswerDef.val cfg' e cfg 0))”

/-- Parameterized `(t + 1)`-step HFS execution trace relation threading `s`. -/
def oracleTraceAtParam (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 5 :=
  “s t e x tr. :Seq tr ∧ !lhDef.val (t + 1) tr ∧ (∃ c₀, !znthDef.val c₀ tr 0 ∧ !initOracleDef.val c₀ x) ∧
    ∀ st < t, ∃ c₁ c₂, !znthDef.val c₁ tr st ∧ !znthDef.val c₂ tr (st + 1) ∧ !(stepRelParam O) s e c₁ c₂”

/-- Parameterized fuel-bounded oracle evaluator relation threading `s`. -/
def oracleRunTraceParam (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 5 :=
  “s z e x t. z < 3 ∧ ∃ tr, !(oracleTraceAtParam O) s t e x tr ∧
    ∃ cf, !znthDef.val cf tr t ∧ !observeOracleDef.val z e cf”

/-- Parameterized clocked evaluation relation threading `s`. -/
def oracleClockedRelParam (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 4 :=
  “s w x b. b < 2 ∧ ∃ e t, !programDef.val e w ∧ !clockDef.val t w x ∧
    !(oracleRunTraceParam O) s (b + 1) e x t”

/-- Parameterized `(e, c, k)` certificate formula `oracleSpecCertParam O s w`. -/
def oracleSpecCertParam (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 2 :=
  “s w. ∀ x, (!(satFormulaParam O) s x → !(oracleClockedRelParam O) s w x 1) ∧
    (¬!(satFormulaParam O) s x → !(oracleClockedRelParam O) s w x 0)”

/-- Diagonal template `∃ w, oracleSpecCertParam O s w` fed to `Bootstrapping.fixedpoint`. -/
def hhFixedTheta (O : ArithmeticSemisentence 2) : ArithmeticSemisentence 1 :=
  “s. ∃ w, !(oracleSpecCertParam O) s w”

section ParamSubstProofs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem substFirst_eval (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2) (q : V) :
    (substFirst σ O).Evalb ![q] ↔ O.Evalb ![⌜σ⌝, q] := by
  have hv : (FirstOrder.Semiterm.val (M := V) ![q] Empty.elim ∘
      ⇑(Rew.subst ![(⌜σ⌝ : FirstOrder.Semiterm ℒₒᵣ Empty 1),
        (#0 : FirstOrder.Semiterm ℒₒᵣ Empty 1)]) ∘ FirstOrder.Semiterm.bvar) = ![⌜σ⌝, q] :=
    fin2_eq (by simp) rfl
  have hf : (FirstOrder.Semiterm.val (M := V) ![q] Empty.elim ∘
      ⇑(Rew.subst ![(⌜σ⌝ : FirstOrder.Semiterm ℒₒᵣ Empty 1),
        (#0 : FirstOrder.Semiterm ℒₒᵣ Empty 1)]) ∘ FirstOrder.Semiterm.fvar) = Empty.elim :=
    funext fun x => x.elim
  simp only [substFirst, Evalb, eval_rew, hv, hf]

private theorem evalGateRelParam_subst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2)
    (b z vs g : V) :
    (evalGateRelParam O).Evalb ![⌜σ⌝, b, z, vs, g] ↔
      (evalGateRel (substFirst σ O)).Evalb ![b, z, vs, g] := by
  simp only [evalGateRelParam, evalGateRel, Evalb, eval_ex, map_and, map_or, HomClass.map_neg,
    eval_substs, and_eq, or_eq, neg_eq, substFirst_eval, comp₁, comp₂, comp₃,
    val_bvar, val_operator, cons_val_zero, cons_val_one, cons_val_succ, oZ, oO, oN,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  refine or_congr Iff.rfl <| or_congr Iff.rfl <| or_congr Iff.rfl <|
    or_congr Iff.rfl <| or_congr Iff.rfl ?_
  rfl

private theorem gateTraceAtParam_subst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2)
    (k z gs tr : V) :
    (gateTraceAtParam O).Evalb ![⌜σ⌝, k, z, gs, tr] ↔
      (gateTraceAt (substFirst σ O)).Evalb ![k, z, gs, tr] := by
  simp only [gateTraceAtParam, gateTraceAt, Evalb, eval_ex, eval_ballLT, map_and, eval_substs,
    and_eq, comp₁, comp₂, comp₃, comp₄, comp₅, val_bvar, val_operator,
    cons_val_zero, cons_val_one, cons_val_succ, oZ, oO, oAdd, Nat.cast_zero, Nat.cast_one]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl ?_
  refine forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    and_congr (evalGateRelParam_subst σ O _ _ _ _) Iff.rfl

private theorem satFormulaParam_subst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2)
    (xs : V) :
    (satFormulaParam O).Evalb ![⌜σ⌝, xs] ↔ (satFormula (substFirst σ O)).Evalb ![xs] := by
  simp only [satFormulaParam, satFormula, Evalb, eval_ex, map_and, HomClass.map_neg, eval_substs,
    and_eq, neg_eq, comp₁, comp₂, comp₃, comp₄, comp₅, val_bvar, val_operator,
    cons_val_zero, cons_val_one, cons_val_succ, oZ, oO, Nat.cast_zero, Nat.cast_one]
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    and_congr (gateTraceAtParam_subst σ O _ _ _ _) Iff.rfl

private theorem stepRelParam_subst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2)
    (e cfg cfg' : V) :
    (stepRelParam O).Evalb ![⌜σ⌝, e, cfg, cfg'] ↔
      (stepRelDef (substFirst σ O)).Evalb ![e, cfg, cfg'] := by
  simp only [stepRelParam, stepRelDef, Evalb, eval_ex, map_and, map_or, HomClass.map_neg,
    eval_substs, and_eq, or_eq, neg_eq, substFirst_eval, comp₁, comp₂, comp₃, comp₄,
    val_bvar, val_operator, cons_val_zero, cons_val_one, cons_val_succ, oZ, oO, oN,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rfl

private theorem oracleTraceAtParam_subst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2)
    (t e x tr : V) :
    (oracleTraceAtParam O).Evalb ![⌜σ⌝, t, e, x, tr] ↔
      (oracleTraceAt (substFirst σ O)).Evalb ![t, e, x, tr] := by
  simp only [oracleTraceAtParam, oracleTraceAt, Evalb, eval_ex, eval_ballLT, map_and, eval_substs,
    and_eq, comp₁, comp₂, comp₃, comp₄, comp₅, val_bvar, val_operator,
    cons_val_zero, cons_val_one, cons_val_succ, oZ, oO, oAdd, Nat.cast_zero, Nat.cast_one]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl ?_
  refine forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun _ =>
    exists_congr fun _ => ?_
  exact and_congr Iff.rfl <| and_congr Iff.rfl (stepRelParam_subst σ O _ _ _)

private theorem oracleRunTraceParam_eval (O : ArithmeticSemisentence 2) (s z e x t : V) :
    (oracleRunTraceParam O).Evalb ![s, z, e, x, t] ↔
      z < 3 ∧ ∃ tr, (oracleTraceAtParam O).Evalb ![s, t, e, x, tr] ∧
        z = observeOracle e (znth tr t) := by
  simp [oracleRunTraceParam, Evalb, Semiformula.eval_substs,
    fun_eq_vec_two, fun_eq_vec_three, fun_eq_vec_four, fun_eq_vec_five]

private theorem oracleRunTraceParam_subst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2)
    (z e x t : V) :
    (oracleRunTraceParam O).Evalb ![⌜σ⌝, z, e, x, t] ↔
      (oracleRunTrace (substFirst σ O)).Evalb ![z, e, x, t] := by
  rw [oracleRunTraceParam_eval, oracleRunTrace_eval]
  refine and_congr Iff.rfl <| exists_congr fun tr =>
    and_congr ?_ Iff.rfl
  exact (oracleTraceAtParam_subst σ O t e x tr).trans
    (oracleTraceAt_eval (substFirst σ O) t e x tr)

private theorem oracleClockedRelParam_eval (O : ArithmeticSemisentence 2) (s w x b : V) :
    (oracleClockedRelParam O).Evalb ![s, w, x, b] ↔
      b < 2 ∧ (oracleRunTraceParam O).Evalb ![s, b + 1, program w, x, clock w x] := by
  simp [oracleClockedRelParam, Evalb, Semiformula.eval_substs,
    fun_eq_vec_two, fun_eq_vec_three, fun_eq_vec_four, fun_eq_vec_five, eq_comm]

private theorem oracleClockedRel_eval (O : ArithmeticSemisentence 1) (w x b : V) :
    (oracleClockedRel O).Evalb ![w, x, b] ↔
      b < 2 ∧ (oracleRunTrace O).Evalb ![b + 1, program w, x, clock w x] := by
  simp [oracleClockedRel, Evalb, Semiformula.eval_substs,
    fun_eq_vec_two, fun_eq_vec_three, fun_eq_vec_four, eq_comm]

private theorem oracleClockedRelParam_subst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2)
    (w x b : V) :
    (oracleClockedRelParam O).Evalb ![⌜σ⌝, w, x, b] ↔
      (oracleClockedRel (substFirst σ O)).Evalb ![w, x, b] := by
  rw [oracleClockedRelParam_eval, oracleClockedRel_eval]
  exact and_congr Iff.rfl (oracleRunTraceParam_subst σ O (b + 1) (program w) x (clock w x))

/-- Specialization equivalence: `oracleSpecCertParam O` at `(⌜σ⌝, w)` coincides in every `𝗜𝚺₁`
model with `oracleSpecCertOf (substFirst σ O)` at `w`. -/
theorem oracleSpecCertParam_subst (σ : ArithmeticSentence) (O : ArithmeticSemisentence 2) (w : V) :
    (oracleSpecCertParam O).Evalb ![⌜σ⌝, w] ↔
      (oracleSpecCertOf (substFirst σ O)).Evalb ![w] := by
  have hl : (oracleSpecCertParam O).Evalb ![⌜σ⌝, w] ↔
      ∀ x : V,
        ((satFormulaParam O).Evalb ![⌜σ⌝, x] →
          (oracleClockedRelParam O).Evalb ![⌜σ⌝, w, x, 1]) ∧
        (¬(satFormulaParam O).Evalb ![⌜σ⌝, x] →
          (oracleClockedRelParam O).Evalb ![⌜σ⌝, w, x, 0]) := by
    simp [oracleSpecCertParam, Evalb, Semiformula.eval_substs, fun_eq_vec_two, fun_eq_vec_four]
  have hr : (oracleSpecCertOf (substFirst σ O)).Evalb ![w] ↔
      ∀ x : V,
        ((satFormula (substFirst σ O)).Evalb ![x] →
          (oracleClockedRel (substFirst σ O)).Evalb ![w, x, 1]) ∧
        (¬(satFormula (substFirst σ O)).Evalb ![x] →
          (oracleClockedRel (substFirst σ O)).Evalb ![w, x, 0]) := by
    simp [oracleSpecCertOf, PNP.LanguageTransport.certificate, Evalb, Semiformula.eval_substs,
      fun_eq_vec_one, fun_eq_vec_three]
  rw [hl, hr]
  refine forall_congr' fun x => and_congr
    (imp_congr (satFormulaParam_subst σ O x) (oracleClockedRelParam_subst σ O w x 1))
    (imp_congr (not_congr (satFormulaParam_subst σ O x))
      (oracleClockedRelParam_subst σ O w x 0))

end ParamSubstProofs
end ParameterizedCert

/-! ## Section 2: Internalized Separating Oracle Family (`bgsSepDef`, `bgsSepNat`) -/

section InternalizedBGS

section CutoffDefs

/-- `𝚺ᴬ₁` graph formula for `cutoffBstarVal p q = if WordNormalization.length q < p then bstarVal1 q else 0`. -/
def cutoffBstarValDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b p q. ∃ lq, !WordNormalization.lengthDef lq q ∧ ((lq < p ∧ !bstarVal1Def b q) ∨ (p ≤ lq ∧ b = 0))”

/-- `𝚺ᴬ₁` graph formula for `finiteCutoffBstarVal Sp q`. -/
def finiteCutoffBstarValDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b Sp q. ∃ S p, !pi₁Def S Sp ∧ !pi₂Def p Sp ∧
    ((!tableMemDef S q ∧ b = 1) ∨ (¬!tableMemDef S q ∧ !cutoffBstarValDef b p q))”

/-- `𝚺ᴬ₁` graph formula for prepending `q` to the table slot of `Sp = ⟪S, p⟫`. -/
def cutoffConsTableDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “Sp' q Sp. ∃ S p S', !pi₁Def S Sp ∧ !pi₂Def p Sp ∧ !consTableDef S' q S ∧ !pairDef Sp' S' p”

/-- `PR.Blueprint 1` for the cutoff-BGS diagonalization schedule parameterized by `p`. -/
def sepBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “st p. ∃ sp0, !pairDef sp0 0 p ∧ !pairDef st sp0 p”
  succ := (scheduleBlueprintAux freshLengthValDef testCircuitHFSDef clockDef
    (evalOracleDef finiteCutoffBstarValDef) (transcriptOracleDef finiteCutoffBstarValDef)
    chooseValDef cutoffConsTableDef protectionValDef).succ

/-- `𝚺ᴬ₁` graph formula for `sepState`. -/
def sepStateDef : 𝚺ᴬ₁.Semisentence 3 := sepBlueprint.resultDef

/-- Argument-reordered `𝚺ᴬ₁` graph formula for `sepState`. -/
def sepStateOrderedDef : 𝚺ᴬ₁.Semisentence 3 :=
  sepStateDef.rew (Rew.subst ![#0, #2, #1])

/-- `𝚺ᴬ₁` `0/1`-valued graph formula for `bgsSepVal p q`. -/
def bgsSepValDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b p q. ∃ lq st Sp, !WordNormalization.lengthDef lq q ∧
    !sepStateOrderedDef st p (lq + 1) ∧ !pi₁Def Sp st ∧ !finiteCutoffBstarValDef b Sp q”

/-- Binary arithmetic relation `bgsSepDef(p, q)` asserting `bgsSepVal p q = 1`. -/
def bgsSepDef : ArithmeticSemisentence 2 :=
  “p q. !bgsSepValDef.val 1 p q”

/-- Fixed-cutoff unary separating oracle predicate `bgsSepAt p q := bgsSepDef(p, q)`. -/
def bgsSepAt (p : Nat) : ArithmeticSemisentence 1 :=
  “q. !bgsSepDef ↑p q”

end CutoffDefs

section CutoffModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open scoped Classical in
/-- Prefix-truncated baseline oracle `if |q| < p then bstarVal1 q else 0` in `V`. -/
noncomputable def cutoffBstarVal (p q : V) : V :=
  if WordNormalization.length q < p then bstarVal1 q else 0

/-- Semantic evaluation correctness of `cutoffBstarValDef`. -/
@[simp] theorem cutoffBstarValDef_eval (b p q : V) :
    cutoffBstarValDef.val.Evalb ![b, p, q] ↔ b = cutoffBstarVal p q := by
  classical
  have h : cutoffBstarValDef.val.Evalb ![b, p, q] ↔
      ((WordNormalization.length q < p ∧ b = bstarVal1 q) ∨
       (p ≤ WordNormalization.length q ∧ b = 0)) := by
    simp [cutoffBstarValDef, Evalb, eval_ex, eval_substs]
  rw [h]; unfold cutoffBstarVal
  by_cases hlt : WordNormalization.length q < p
  · simp [hlt, not_le_of_gt hlt]
  · simp [hlt, le_of_not_gt hlt]

instance cutoffBstarVal_defined : 𝚺ᴬ₁-Function₂[V] cutoffBstarVal via cutoffBstarValDef :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact cutoffBstarValDef_eval _ _ _

instance cutoffBstarVal_definable : 𝚺ᴬ₁-Function₂[V] cutoffBstarVal :=
  cutoffBstarVal_defined.to_definable

/-- `cutoffBstarVal p q` is Boolean (`< 2`). -/
theorem cutoffBstarVal_lt_two (p q : V) : cutoffBstarVal p q < 2 := by
  classical
  unfold cutoffBstarVal; split_ifs
  · exact bstarVal1_lt_two q
  · exact Arithmetic.two_pos

open scoped Classical in
/-- Finite override extension over `cutoffBstarVal (π₂ Sp)` in `V`. -/
noncomputable def finiteCutoffBstarVal (Sp q : V) : V :=
  if TableMem (π₁ Sp) q then 1 else cutoffBstarVal (π₂ Sp) q

/-- Semantic evaluation correctness of `finiteCutoffBstarValDef`. -/
@[simp] theorem finiteCutoffBstarValDef_eval (b Sp q : V) :
    finiteCutoffBstarValDef.val.Evalb ![b, Sp, q] ↔ b = finiteCutoffBstarVal Sp q := by
  classical
  have h : finiteCutoffBstarValDef.val.Evalb ![b, Sp, q] ↔
      ((TableMem (π₁ Sp) q ∧ b = 1) ∨
       (¬TableMem (π₁ Sp) q ∧ b = cutoffBstarVal (π₂ Sp) q)) := by
    simp [finiteCutoffBstarValDef, Evalb, eval_ex, eval_substs]
  rw [h]; unfold finiteCutoffBstarVal
  by_cases hm : TableMem (π₁ Sp) q <;> simp [hm]

instance finiteCutoffBstarVal_defined :
    𝚺ᴬ₁-Function₂[V] finiteCutoffBstarVal via finiteCutoffBstarValDef :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact finiteCutoffBstarValDef_eval _ _ _

instance finiteCutoffBstarVal_definable : 𝚺ᴬ₁-Function₂[V] finiteCutoffBstarVal :=
  finiteCutoffBstarVal_defined.to_definable

/-- `finiteCutoffBstarVal Sp q` is Boolean (`< 2`). -/
theorem finiteCutoffBstarVal_lt_two (Sp q : V) : finiteCutoffBstarVal Sp q < 2 := by
  classical
  unfold finiteCutoffBstarVal; split_ifs
  · exact one_lt_two
  · exact cutoffBstarVal_lt_two _ _

/-- Prepend `q` to the table slot while preserving the cutoff parameter `π₂ Sp`. -/
noncomputable def cutoffConsTable (q Sp : V) : V :=
  ⟪consTable q (π₁ Sp), π₂ Sp⟫

/-- Semantic evaluation correctness of `cutoffConsTableDef`. -/
@[simp] theorem cutoffConsTableDef_eval (Sp' q Sp : V) :
    cutoffConsTableDef.val.Evalb ![Sp', q, Sp] ↔ Sp' = cutoffConsTable q Sp := by
  simp [cutoffConsTableDef, cutoffConsTable, Evalb, eval_ex, eval_substs]

instance cutoffConsTable_defined :
    𝚺ᴬ₁-Function₂[V] cutoffConsTable via cutoffConsTableDef :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact cutoffConsTableDef_eval _ _ _

private noncomputable abbrev sepAuxConstruction :=
  scheduleConstructionAux (V := V) freshLengthVal freshLengthValDef freshLengthValDef_eval
    testCircuitHFS testCircuitHFSDef testCircuitHFS_defined clock clockDef clock_defined
    (evalOracle finiteCutoffBstarVal finiteCutoffBstarVal_defined)
    (evalOracleDef finiteCutoffBstarValDef)
    (evalOracleDef_eval finiteCutoffBstarVal finiteCutoffBstarVal_defined)
    (transcriptOracle finiteCutoffBstarVal finiteCutoffBstarVal_defined)
    (transcriptOracleDef finiteCutoffBstarValDef)
    (transcriptOracleDef_eval finiteCutoffBstarVal finiteCutoffBstarVal_defined)
    chooseVal chooseValDef chooseVal_defined
    cutoffConsTable cutoffConsTableDef cutoffConsTable_defined
    protectionVal protectionValDef protectionVal_defined

/-- `PR.Construction` realizing `sepBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def sepConstruction : PR.Construction V sepBlueprint where
  zero := fun v => ⟪⟪0, v 0⟫, v 0⟫
  succ := sepAuxConstruction.succ
  zero_defined := .mk fun _ => by simp [sepBlueprint]
  succ_defined := sepAuxConstruction.succ_defined

private noncomputable abbrev evSep := evalOracle (V := V) finiteCutoffBstarVal finiteCutoffBstarVal_defined
private noncomputable abbrev trSep :=
  transcriptOracle (V := V) finiteCutoffBstarVal finiteCutoffBstarVal_defined
private noncomputable abbrev sbSep := satBoolVal (V := V) finiteCutoffBstarVal finiteCutoffBstarVal_defined

open scoped Classical in
/-- Single stage update for `sepState`. -/
noncomputable def sepStepVal (p j st : V) : V :=
  let Sp := π₁ st; let L := π₂ st; let n := stageLengthVal p j st
  let x := testCircuitHFS n; let t := clock j x
  let res := evSep Sp (program j) x t; let tr := trSep Sp (program j) x t
  let sel := chooseVal n t tr
  ⟪if res = 1 ∧ sel ≠ 0 then cutoffConsTable (sel - 1) Sp else Sp, protectionVal L n tr⟫

/-- Stage-`j` state `⟪⟪S_j, p⟫, L_j⟫` for cutoff parameter `p` in `V`. -/
noncomputable def sepState (p j : V) : V :=
  (sepConstruction (V := V)).result ![p] j

instance sepState_defined : 𝚺ᴬ₁-Function₂[V] (fun j p => sepState p j) via sepStateDef :=
  .mk fun _ => by simp [sepStateDef, sepState, (sepConstruction (V := V)).result_defined_iff]; rfl

instance sepStateOrdered_defined : 𝚺ᴬ₁-Function₂[V] sepState via sepStateOrderedDef :=
  .mk fun _ => by simp [sepStateOrderedDef]

instance sepState_definable : 𝚺ᴬ₁-Function₂[V] sepState := sepStateOrdered_defined.to_definable

/-- Base case `sepState p 0 = ⟪⟪0, p⟫, p⟫`. -/
@[simp] theorem sepState_zero (p : V) : sepState p 0 = ⟪⟪0, p⟫, p⟫ :=
  (sepConstruction (V := V)).result_zero ![p]

/-- Recurrence `sepState p (j + 1) = sepStepVal p j (sepState p j)`. -/
theorem sepState_succ (p j : V) : sepState p (j + 1) = sepStepVal p j (sepState p j) := by
  have hfun : (scheduleConstructionAux freshLengthVal freshLengthValDef freshLengthValDef_eval
      testCircuitHFS testCircuitHFSDef testCircuitHFS_defined clock clockDef clock_defined
      (evalOracle finiteCutoffBstarVal finiteCutoffBstarVal_defined)
      (evalOracleDef finiteCutoffBstarValDef)
      (evalOracleDef_eval finiteCutoffBstarVal finiteCutoffBstarVal_defined)
      (transcriptOracle finiteCutoffBstarVal finiteCutoffBstarVal_defined)
      (transcriptOracleDef finiteCutoffBstarValDef)
      (transcriptOracleDef_eval finiteCutoffBstarVal finiteCutoffBstarVal_defined)
      chooseVal chooseValDef chooseVal_defined
      cutoffConsTable cutoffConsTableDef cutoffConsTable_defined
      protectionVal protectionValDef protectionVal_defined).succ ![p] j (sepState p j) =
      sepStepVal p j (sepState p j) := rfl
  unfold sepState
  rw [(sepConstruction (V := V)).result_succ]
  exact hfun

/-- Stage-`(|q| + 1)` diagonalized BGS separating oracle value `bgsSepVal p q` in `V`. -/
noncomputable def bgsSepVal (p q : V) : V :=
  finiteCutoffBstarVal (π₁ (sepState p (WordNormalization.length q + 1))) q

/-- Semantic evaluation correctness of `bgsSepValDef`. -/
@[simp] theorem bgsSepValDef_eval (b p q : V) :
    bgsSepValDef.val.Evalb ![b, p, q] ↔ b = bgsSepVal p q := by
  simp [bgsSepValDef, bgsSepVal, Evalb, eval_ex, eval_substs]

instance bgsSepVal_defined : 𝚺ᴬ₁-Function₂[V] bgsSepVal via bgsSepValDef :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact bgsSepValDef_eval _ _ _

instance bgsSepVal_definable : 𝚺ᴬ₁-Function₂[V] bgsSepVal := bgsSepVal_defined.to_definable

/-- `bgsSepVal p q` is Boolean (`< 2`). -/
theorem bgsSepVal_lt_two (p q : V) : bgsSepVal p q < 2 :=
  finiteCutoffBstarVal_lt_two _ _

/-- Semantic characterization of `bgsSepDef` as `bgsSepVal p q = 1`. -/
@[simp] theorem bgsSepDef_eval (p q : V) :
    bgsSepDef.Evalb ![p, q] ↔ bgsSepVal p q = 1 := by
  simp [bgsSepDef, Evalb, eval_substs, eq_comm]

/-- Semantic characterization of `bgsSepAt p` as `bgsSepVal (p : V) q = 1`. -/
@[simp] theorem bgsSepAt_eval (p : Nat) (q : V) :
    (bgsSepAt p).Evalb ![q] ↔ bgsSepVal (p : V) q = 1 := by
  simp [bgsSepAt, Evalb, eval_substs, numeral_eq_natCast]

/-- Structural invariant for `sepState p j`: `π₂ (π₁ st) = p`, `ReservedTable (π₁ (π₁ st))`,
`lh ≤ j`, every table entry has length in `(p, π₂ st]`, `p ≤ π₂ st`, and `j ≤ π₂ st`. -/
def SepStructural (p j st : V) : Prop :=
  π₂ (π₁ st) = p ∧ ReservedTable (π₁ (π₁ st)) ∧ lh (π₁ (π₁ st)) ≤ j ∧
    (∀ u < lh (π₁ (π₁ st)), p < lh (znth (π₁ (π₁ st)) u) ∧ lh (znth (π₁ (π₁ st)) u) ≤ π₂ st) ∧
    p ≤ π₂ st ∧ j ≤ π₂ st

private theorem finiteCutoffBstarVal_cons {S p w q : V} (hS : Seq S) (hne : w ≠ norm q) :
    finiteCutoffBstarVal (cutoffConsTable w ⟪S, p⟫) q = finiteCutoffBstarVal ⟪S, p⟫ q := by
  unfold finiteCutoffBstarVal cutoffConsTable
  rw [pi₁_pair, pi₂_pair, pi₁_pair, pi₂_pair]
  rw [propext ((tableMem_consTable hS w q).trans ⟨fun h => h.resolve_left hne, Or.inr⟩)]

private theorem sepStepVal_eq_pos {p j st q : V} :
    let Sp := π₁ st; let n := stageLengthVal p j st; let x := testCircuitHFS n; let t := clock j x
    let tr := trSep Sp (program j) x t
    evSep Sp (program j) x t = 1 → chooseVal n t tr = q + 1 →
    sepStepVal p j st = ⟪cutoffConsTable q Sp, protectionVal (π₂ st) n tr⟫ :=
  fun hres hsel => by
    unfold sepStepVal; dsimp only
    rw [hres, hsel, ite_eq_left_iff.mpr fun h => absurd ⟨rfl, (zero_ne_add_one q).symm⟩ h,
      add_sub_self]

private theorem sepStepVal_eq_neg {p j st : V} :
    let Sp := π₁ st; let n := stageLengthVal p j st; let x := testCircuitHFS n; let t := clock j x
    let tr := trSep Sp (program j) x t
    ¬(evSep Sp (program j) x t = 1 ∧ chooseVal n t tr ≠ 0) →
    sepStepVal p j st = ⟪Sp, protectionVal (π₂ st) n tr⟫ :=
  fun h => by
    unfold sepStepVal; dsimp only
    rw [ite_eq_right_iff.mpr fun hc => absurd hc h]

/-- Single-step preservation of `SepStructural` under `sepStepVal`. -/
theorem sepStep_structural {p j st : V} (h : SepStructural p j st) :
    SepStructural p (j + 1) (sepStepVal p j st) := by
  obtain ⟨hp_eq, hres, hlen, hwords, hbound, hjL⟩ := h
  set Sp := π₁ st; set S := π₁ Sp; set L := π₂ st; set n := stageLengthVal p j st
  set x := testCircuitHFS n; set t := clock j x
  set res := evSep Sp (program j) x t; set tr := trSep Sp (program j) x t; set sel := chooseVal n t tr
  have hmono := protectionVal_old L n tr
  have hspec := freshLengthVal_spec j p L
  have hj_succ : j + 1 ≤ protectionVal L n tr :=
    (lt_iff_succ_le.mp (lt_of_le_of_lt hjL hspec.2.1)).trans
      ((le_self_add : n ≤ n + 1).trans (protectionVal_block L n tr))
  by_cases hins : res = 1 ∧ sel ≠ 0
  · obtain ⟨q, hq_sel⟩ := succ_ne0 hins.2
    rw [sepStepVal_eq_pos hins.1 hq_sel, SepStructural, pi₁_pair, pi₂_pair, cutoffConsTable,
      pi₁_pair, pi₂_pair]
    obtain ⟨_, _, _, hqw, hlhq, hqz0, _⟩ := chooseVal_sound hq_sel
    refine ⟨hp_eq, ⟨consTable_seq q S, fun u hu => ?_⟩,
      by rw [consTable_lh]; exact add_le_add_left hlen 1, fun u hu => ?_,
      hbound.trans hmono, hj_succ⟩
    · rw [consTable_lh] at hu; rcases zero_or_succ u with rfl | ⟨u', rfl⟩
      · rw [consTable_znth_zero]; exact ⟨hqw, hlhq ▸ lt_of_le_of_lt (Arithmetic.zero_le n) (lt_add_one n), hqz0⟩
      · have hu' := add_lt_add_iff_right 1 |>.mp hu; rw [consTable_znth_succ q S hu']; exact hres.2 u' hu'
    · rw [consTable_lh] at hu; rcases zero_or_succ u with rfl | ⟨u', rfl⟩
      · rw [consTable_znth_zero]
        exact ⟨hlhq ▸ lt_of_le_of_lt hspec.1 (lt_add_one n), hlhq ▸ protectionVal_block L n tr⟩
      · have hu' := add_lt_add_iff_right 1 |>.mp hu; rw [consTable_znth_succ q S hu']
        exact ⟨(hwords u' hu').1, (hwords u' hu').2.trans hmono⟩
  · rw [sepStepVal_eq_neg hins, SepStructural, pi₁_pair, pi₂_pair]
    exact ⟨hp_eq, hres, hlen.trans (le_of_lt (lt_add_one j)),
      fun u hu => ⟨(hwords u hu).1, (hwords u hu).2.trans hmono⟩, hbound.trans hmono, hj_succ⟩

/-- `SepStructural p j (sepState p j)` holds for all `p, j : V` by `Σ₁`-induction. -/
theorem sepState_structural (p j : V) : SepStructural p j (sepState p j) := by
  induction j using ISigma1.sigma1_succ_induction
  · unfold SepStructural
    have hSp : S1Fun (fun w : Fin 1 → V => π₁ (sepState p (w 0))) := f1 (f2 (fc p) (fv 0))
    have hS : S1Fun (fun w : Fin 1 → V => π₁ (π₁ (sepState p (w 0)))) := f1 hSp
    have hP : S1Fun (fun w : Fin 1 → V => π₂ (π₁ (sepState p (w 0)))) := f1 hSp
    have hL : S1Fun (fun w : Fin 1 → V => π₂ (sepState p (w 0))) := f1 (f2 (fc p) (fv 0))
    have hS2 : S1Fun (fun w : Fin 2 → V => π₁ (π₁ (sepState p (w 1)))) :=
      f1 (f1 (f2 (fc p) (fv 1)))
    have hL2 : S1Fun (fun w : Fin 2 → V => π₂ (sepState p (w 1))) :=
      f1 (f2 (fc p) (fv 1))
    exact pA (pE hP (fc p)) (pA (pS1 hS)
      (pA (pLe (f1 hS) (fv 0))
        (pA (pBall (f1 hS) (pA (pL (fc p) (f1 (f2 hS2 (fv 0))))
          (pLe (f1 (f2 hS2 (fv 0))) hL2)))
          (pA (pLe (fc p) hL) (pLe (fv 0) hL)))))
  case zero =>
    rw [SepStructural, sepState_zero, pi₁_pair, pi₂_pair, pi₁_pair, pi₂_pair]
    have hz := lh_z (V := V)
    exact ⟨rfl, ⟨sequence_zero, fun _ hi => not_lt0 (hz ▸ hi)⟩, by simp [hz],
      fun _ hu => not_lt0 (hz ▸ hu), le_refl p, Arithmetic.zero_le p⟩
  case succ k ih => rw [sepState_succ]; exact sepStep_structural ih

/-- Prefix agreement: on every `q : V` with `WordNormalization.length q < p`,
`bgsSepVal p q = bstarVal1 q`. -/
theorem bgsSepVal_prefix {p q : V} (hq : WordNormalization.length q < p) :
    bgsSepVal p q = bstarVal1 q := by
  have hst := sepState_structural p (WordNormalization.length q + 1)
  have hnm : ¬TableMem (π₁ (π₁ (sepState p (WordNormalization.length q + 1)))) q := fun hx =>
    hx.2.elim fun u hu => by
      have hgt := (hst.2.2.2.1 u hu.1).1; rw [hu.2] at hgt; exact not_lt_of_ge (le_of_lt hq) hgt
  unfold bgsSepVal finiteCutoffBstarVal cutoffBstarVal
  simp only [hnm, ↓reduceIte, hst.1, hq]

/-- Single-stage forward agreement for `sepStepVal` on words of length `≤ π₂ st`. -/
theorem sepStep_prefix_agree {p j st q : V} (hst : SepStructural p j st)
    (hq : Word q) (hlen : lh q ≤ π₂ st) :
    finiteCutoffBstarVal (π₁ (sepStepVal p j st)) q = finiteCutoffBstarVal (π₁ st) q ∧
      π₂ st ≤ π₂ (sepStepVal p j st) := by
  set Sp := π₁ st; set S := π₁ Sp; set L := π₂ st; set n := stageLengthVal p j st
  set x := testCircuitHFS n; set t := clock j x
  set res := evSep Sp (program j) x t; set tr := trSep Sp (program j) x t; set sel := chooseVal n t tr
  have hmono := protectionVal_old L n tr; have hspec := freshLengthVal_spec j p L
  by_cases hins : res = 1 ∧ sel ≠ 0
  · obtain ⟨w, hw_sel⟩ := succ_ne0 hins.2
    rw [sepStepVal_eq_pos hins.1 hw_sel, pi₁_pair, pi₂_pair]
    obtain ⟨_, _, _, _, hlhw, _, _⟩ := chooseVal_sound hw_sel
    have hsp_eq : Sp = ⟪S, p⟫ := by rw [← hst.1, pair_unpair]
    have hlt : ¬(w = norm q) := fun heq => not_lt_of_ge hlen (lt_trans hspec.2.1 (by
      rw [← norm_of_word hq, ← heq, hlhw]; exact lt_add_one n))
    refine ⟨?_, hmono⟩
    have heq_sp : finiteCutoffBstarVal (cutoffConsTable w Sp) q = finiteCutoffBstarVal Sp q := by
      rw [hsp_eq]; exact finiteCutoffBstarVal_cons hst.2.1.1 hlt
    exact heq_sp
  · rw [sepStepVal_eq_neg hins, pi₁_pair, pi₂_pair]; exact ⟨rfl, hmono⟩

/-- Multi-stage forward agreement: advancing `d` stages preserves answers on words of length `≤ π₂ (sepState p a)`. -/
theorem sepState_forward_agree (p a d : V) {q : V} (hq : Word q) (hlen : lh q ≤ π₂ (sepState p a)) :
    finiteCutoffBstarVal (π₁ (sepState p (a + d))) q = finiteCutoffBstarVal (π₁ (sepState p a)) q ∧
      π₂ (sepState p a) ≤ π₂ (sepState p (a + d)) := by
  induction d using ISigma1.sigma1_succ_induction
  · exact pA (pE (f2 (f1 (f2 (fc p) (f2 (fc a) (fv 0)))) (fc q)) (fc _))
      (pLe (fc _) (f1 (f2 (fc p) (f2 (fc a) (fv 0)))))
  case zero => simp
  case succ k ih =>
    rw [← add_assoc, sepState_succ]
    obtain ⟨hstep_eq, hstep_le⟩ :=
      sepStep_prefix_agree (sepState_structural p (a + k)) hq (hlen.trans ih.2)
    exact ⟨hstep_eq.trans ih.1, ih.2.trans hstep_le⟩

/-- Alignment between the global diagonal oracle `bgsSepVal p q` and any stage `j + 1` whose
protection bound covers `lh q`. -/
theorem bgsSepVal_agrees_stage {p j q : V} (hq : Word q) (hlen : lh q ≤ π₂ (sepState p (j + 1))) :
    bgsSepVal p q = finiteCutoffBstarVal (π₁ (sepState p (j + 1))) q := by
  unfold bgsSepVal
  set a := WordNormalization.length q + 1
  rcases le_or_gt a (j + 1) with hle | hlt
  · obtain ⟨d, hd⟩ := le_iff_exists_add.mp hle
    have hlq_le : lh q ≤ π₂ (sepState p a) := by
      rw [← length_of_word hq]
      exact (le_of_lt (lt_add_one (WordNormalization.length q))).trans (sepState_structural p a).2.2.2.2.2
    have hf := (sepState_forward_agree p a d hq hlq_le).1
    rw [← hd] at hf; exact hf.symm
  · obtain ⟨d, hd⟩ := le_iff_exists_add.mp (le_of_lt hlt)
    have hf := (sepState_forward_agree p (j + 1) d hq hlen).1
    rw [← hd] at hf; exact hf

/-- Single-stage diagonal defeat in `Peano`: after stage `j` from `st`, any oracle `T` agreeing with
`π₁ (sepStepVal p j st)` on all words of length `≤ π₂ (sepStepVal p j st)` defeats candidate `j`. -/
theorem sepStep_robust [V↓[ℒₒᵣ] ⊧* Peano] {p j st T : V} (hst : SepStructural p j st)
    (hag : ∀ q : V, Word q → lh q ≤ π₂ (sepStepVal p j st) →
      finiteCutoffBstarVal T q = finiteCutoffBstarVal (π₁ (sepStepVal p j st)) q) :
    let n := stageLengthVal p j st
    let x := testCircuitHFS n
    let t := clock j x
    let ev := evalOracle finiteCutoffBstarVal finiteCutoffBstarVal_defined T (program j) x t
    let sb := satBoolVal finiteCutoffBstarVal finiteCutoffBstarVal_defined T x
    ¬((sb = 1 ∧ ev = 2) ∨ (sb = 0 ∧ ev = 1)) := by
  set Sp := π₁ st; set S := π₁ Sp; set L := π₂ st; set n := stageLengthVal p j st
  set x := testCircuitHFS n; set t := clock j x
  set res := evSep Sp (program j) x t; set tr := trSep Sp (program j) x t; set sel := chooseVal n t tr
  have hpi2 : π₂ (sepStepVal p j st) = protectionVal L n tr := pi₂_pair _ _
  have hspec := freshLengthVal_spec j p L
  have hsp_eq : Sp = ⟪S, p⟫ := by rw [← hst.1, pair_unpair]
  have htr_agree : ∀ q : V, Word q → TableMem tr q →
      (finiteCutoffBstarVal T q = 1 ↔ finiteCutoffBstarVal Sp q = 1) := by
    intro q hq htm; rw [hag q hq (hpi2 ▸ protectionVal_trace hq htm)]
    by_cases hins : res = 1 ∧ sel ≠ 0
    · obtain ⟨w, hw_sel⟩ := succ_ne0 hins.2; rw [sepStepVal_eq_pos hins.1 hw_sel, pi₁_pair]
      obtain ⟨_, _, _, _, _, _, hnot_tr⟩ := chooseVal_sound hw_sel
      have hne : w ≠ norm q := fun heq => by
        rw [norm_of_word hq] at heq; exact absurd (by rwa [heq]) hnot_tr
      have heq_sp : finiteCutoffBstarVal (cutoffConsTable w Sp) q = finiteCutoffBstarVal Sp q := by
        rw [hsp_eq]; exact finiteCutoffBstarVal_cons hst.2.1.1 hne
      rw [heq_sp]
    · rw [sepStepVal_eq_neg hins, pi₁_pair]
  have hev_eq := evalOracle_congr_transcript finiteCutoffBstarVal finiteCutoffBstarVal
    finiteCutoffBstarVal_defined finiteCutoffBstarVal_defined htr_agree
  dsimp only; rw [hev_eq]
  rintro (⟨hsb1, hres2⟩ | ⟨hsb0, hres1⟩)
  · have hins_f : ¬(res = 1 ∧ sel ≠ 0) := fun hr =>
      zero_ne_one (add_left_cancel ((add_zero (1 : V)).trans
        (hr.1.symm.trans (hres2.trans one_add_one_eq_two.symm))))
    obtain ⟨z, hz, hlz, hTz⟩ :=
      (satBoolVal_testCircuitHFS finiteCutoffBstarVal finiteCutoffBstarVal_defined T n).mp hsb1
    have hwz := prependBit_word 1 z
    have hlw : lh (prependBit 1 z) = n + 1 := by
      rw [prependBit_lh one_lt_two, length_of_word hz, hlz, add_comm]
    have hnm : ¬TableMem S (prependBit 1 z) := fun hx => hx.2.elim fun u hu => by
      have hle := (hst.2.2.2.1 u hu.1).2; rw [hu.2, norm_of_word hwz, hlw] at hle
      exact not_lt_of_ge hle (lt_trans hspec.2.1 (lt_add_one n))
    have hnot_lt_p : ¬WordNormalization.length (prependBit 1 z) < p := by
      rw [length_of_word hwz, hlw]
      exact not_lt_of_ge (hspec.1.trans le_self_add)
    rw [hag _ hwz (hpi2 ▸ hlw ▸ protectionVal_block L n tr), sepStepVal_eq_neg hins_f, pi₁_pair] at hTz
    unfold finiteCutoffBstarVal cutoffBstarVal at hTz
    simp [S, Sp, hnm, hst.1, hnot_lt_p] at hTz
  · obtain ⟨htr_seq, htr_lh⟩ :=
      transcriptOracle_seq_lh finiteCutoffBstarVal finiteCutoffBstarVal_defined Sp (program j) x t
    obtain ⟨w, hw_sel⟩ := succ_ne0 (chooseVal_ne_zero htr_seq htr_lh hspec.2.2)
    obtain ⟨m, _, rfl, hwm, hlhw, _, _⟩ := chooseVal_sound hw_sel
    have hmem_S' : TableMem (π₁ (π₁ (sepStepVal p j st))) (candWord n m) := by
      rw [sepStepVal_eq_pos hres1 hw_sel, pi₁_pair, cutoffConsTable, pi₁_pair,
        tableMem_consTable hst.2.1.1]
      exact Or.inl (norm_of_word hwm).symm
    have hS'1 : finiteCutoffBstarVal (π₁ (sepStepVal p j st)) (candWord n m) = 1 := by
      unfold finiteCutoffBstarVal; simp [hmem_S']
    exact zero_ne_one (hsb0.symm.trans
      ((satBoolVal_testCircuitHFS finiteCutoffBstarVal finiteCutoffBstarVal_defined T n).mpr
        ⟨bitsHFS n m, bitsHFS_word n m, bitsHFS_lh n m,
          (hag _ hwm (hpi2 ▸ hlhw ▸ protectionVal_block L n tr)).trans hS'1⟩))

/-- Uniform word-restricted defeat in every model of `Peano`: any oracle `O` agreeing with
`bgsSepVal p` on words defeats every candidate `w : V` even when the correctness hypothesis
is only assumed on valid binary `Word` inputs. -/
theorem bgsSep_defeats_word [V↓[ℒₒᵣ] ⊧* Peano] (O : ArithmeticSemisentence 1) (p w : V)
    (hag : ∀ q : V, Word q → (O.Evalb ![q] ↔ bgsSepVal p q = 1))
    (hcert : ∀ x : V, Word x →
      ((satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![2, program w, x, clock w x]) ∧
      (¬(satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![1, program w, x, clock w x])) :
    False := by
  let st := sepState p w
  let st' := sepState p (w + 1)
  set n := stageLengthVal p w st; set x := testCircuitHFS n; set t := clock w x
  have hst' : st' = sepStepVal p w st := sepState_succ p w
  have hstr := sepState_structural p w
  have hdef := sepStep_robust hstr (T := π₁ st') fun q hq hlen => by rw [hst']
  dsimp only at hdef
  have hsat_iff : (satFormula O).Evalb ![x] ↔ sbSep (π₁ st') x = 1 := by
    rw [satFormula_testCircuitHFS O n, satBoolVal_testCircuitHFS finiteCutoffBstarVal
      finiteCutoffBstarVal_defined (π₁ st') n]
    refine exists_congr fun z => and_congr_right fun hz => and_congr_right fun hlz => ?_
    have hwz : Word (prependBit 1 z) := prependBit_word 1 z
    have hlw : lh (prependBit 1 z) = n + 1 := by
      rw [prependBit_lh one_lt_two, WordNormalization.length_of_word hz, hlz, add_comm]
    have hle_prot : lh (prependBit 1 z) ≤ π₂ st' := by
      rw [hst', sepStepVal, pi₂_pair, hlw]
      exact protectionVal_block (π₂ st) n _
    exact (hag _ hwz).trans (by rw [bgsSepVal_agrees_stage hwz hle_prot])
  obtain ⟨tr, htr⟩ := isOracleTrace_exists O (program w) x t
  have hfin_bgs : observeOracle (program w) (znth tr t) =
      evalOracle bgsSepVal bgsSepVal_defined p (program w) x t :=
    congrArg (observeOracle (program w))
      (isOracleTrace_eq_execOracle bgsSepVal bgsSepVal_defined hag htr t (le_refl _))
  have htr_bgs_st : evalOracle bgsSepVal bgsSepVal_defined p (program w) x t =
      evSep (π₁ st) (program w) x t := by
    apply evalOracle_congr_transcript finiteCutoffBstarVal bgsSepVal
      finiteCutoffBstarVal_defined bgsSepVal_defined
    intro q hq htm
    have hle_prot : lh q ≤ π₂ st' := by
      rw [hst', sepStepVal, pi₂_pair]
      exact protectionVal_trace hq htm
    rw [bgsSepVal_agrees_stage hq hle_prot]
    change finiteCutoffBstarVal (π₁ st') q = 1 ↔ finiteCutoffBstarVal (π₁ st) q = 1
    rw [hst']
    set Sp := π₁ st; set S := π₁ Sp; set L := π₂ st
    set tr0 := trSep Sp (program w) x t; set res := evSep Sp (program w) x t
    set sel := chooseVal n t tr0
    have hsp_eq : Sp = ⟪S, p⟫ := by rw [← hstr.1, pair_unpair]
    by_cases hins : res = 1 ∧ sel ≠ 0
    · obtain ⟨u, hu⟩ := succ_ne0 hins.2
      rw [sepStepVal_eq_pos hins.1 hu, pi₁_pair]
      obtain ⟨_, _, _, _, _, _, hnot_tr⟩ := chooseVal_sound hu
      have hne : u ≠ norm q := fun heq => by
        rw [norm_of_word hq] at heq; exact absurd (by rwa [heq]) hnot_tr
      have heq_sp : finiteCutoffBstarVal (cutoffConsTable u Sp) q = finiteCutoffBstarVal Sp q := by
        rw [hsp_eq]; exact finiteCutoffBstarVal_cons hstr.2.1.1 hne
      change finiteCutoffBstarVal (cutoffConsTable u Sp) q = 1 ↔ finiteCutoffBstarVal Sp q = 1
      rw [heq_sp]
    · rw [sepStepVal_eq_neg hins, pi₁_pair]
  have htr_st'_st : evSep (π₁ st') (program w) x t = evSep (π₁ st) (program w) x t := by
    apply evalOracle_congr_transcript finiteCutoffBstarVal finiteCutoffBstarVal
      finiteCutoffBstarVal_defined finiteCutoffBstarVal_defined
    intro q hq htm
    set Sp := π₁ st; set S := π₁ Sp; set tr0 := trSep Sp (program w) x t
    set res := evSep Sp (program w) x t; set sel := chooseVal n t tr0
    have hsp_eq : Sp = ⟪S, p⟫ := by rw [← hstr.1, pair_unpair]
    change finiteCutoffBstarVal (π₁ st') q = 1 ↔ finiteCutoffBstarVal Sp q = 1
    rw [hst']
    by_cases hins : res = 1 ∧ sel ≠ 0
    · obtain ⟨u, hu⟩ := succ_ne0 hins.2
      rw [sepStepVal_eq_pos hins.1 hu, pi₁_pair]
      obtain ⟨_, _, _, _, _, _, hnot_tr⟩ := chooseVal_sound hu
      have hne : u ≠ norm q := fun heq => by
        rw [norm_of_word hq] at heq; exact absurd (by rwa [heq]) hnot_tr
      have heq_sp : finiteCutoffBstarVal (cutoffConsTable u Sp) q = finiteCutoffBstarVal Sp q := by
        rw [hsp_eq]; exact finiteCutoffBstarVal_cons hstr.2.1.1 hne
      change finiteCutoffBstarVal (cutoffConsTable u Sp) q = 1 ↔ finiteCutoffBstarVal Sp q = 1
      rw [heq_sp]
    · rw [sepStepVal_eq_neg hins, pi₁_pair]
  have hfin : observeOracle (program w) (znth tr t) = evSep (π₁ st') (program w) x t := by
    rw [hfin_bgs, htr_bgs_st, ← htr_st'_st]
  have hextr {b : V} (hr : (oracleRunTrace O).Evalb ![b, program w, x, t]) :
      evSep (π₁ st') (program w) x t = b :=
    ((oracleRunTrace_eval O b (program w) x t).mp hr).2.elim fun _ htr' => by
      rw [← hfin, ← isOracleTrace_unique htr'.1 htr t (le_refl _)]; exact htr'.2.symm
  have hcx := hcert x (PNP.ArithmeticCircuitClosure.testCircuitHFS_word n)
  rcases b01_cases (satBoolVal_lt_two finiteCutoffBstarVal finiteCutoffBstarVal_defined (π₁ st') x)
    with hsb0 | hsb1
  · exact hdef (Or.inr ⟨hsb0, hextr (hcx.2 fun hs => zero_ne_one (hsb0.symm.trans (hsat_iff.mp hs)))⟩)
  · exact hdef (Or.inl ⟨hsb1, hextr (hcx.1 (hsat_iff.mpr hsb1))⟩)

private theorem oracleSpecCertOf_eval' (O : ArithmeticSemisentence 1) (w : V) :
    (oracleSpecCertOf O).Evalb ![w] ↔
      ∀ x : V, ((satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![2, program w, x, clock w x]) ∧
        (¬(satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![1, program w, x, clock w x]) := by
  refine Iff.trans (b := ∀ x : V,
      ((satFormula O).Evalb ![x] → (1 : V) < 2 ∧ ∃ e t,
        e = program w ∧ t = clock w x ∧ (oracleRunTrace O).Evalb ![1 + 1, e, x, t]) ∧
      (¬(satFormula O).Evalb ![x] → (0 : V) < 2 ∧ ∃ e t,
        e = program w ∧ t = clock w x ∧ (oracleRunTrace O).Evalb ![0 + 1, e, x, t]))
    (by simp only [oracleSpecCertOf, oracleClockedRel, PNP.LanguageTransport.certificate, Evalb,
      eval_all, eval_ex, map_and, map_imply, HomClass.map_neg, eval_substs, eval_operator, oLt,
      comp₁, comp₂, comp₃, comp₄, val_bvar, val_operator, cons_val_zero, cons_val_one,
      oZ, oO, oN, oAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, and_eq, arrow_eq, neg_eq,
      program_defined.iff, clock_defined.iff]; rfl) ?_
  refine forall_congr' fun x => and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · exact ⟨fun h => h.2.elim fun _ he => he.elim fun _ ht =>
        ht.1 ▸ ht.2.1 ▸ (one_add_one_eq_two (R := V)) ▸ ht.2.2,
      fun h => ⟨one_lt_two, _, _, rfl, rfl, (one_add_one_eq_two (R := V)).symm ▸ h⟩⟩
  · exact ⟨fun h => h.2.elim fun _ he => he.elim fun _ ht =>
        ht.1 ▸ ht.2.1 ▸ zero_add (1 : V) ▸ ht.2.2,
      fun h => ⟨Arithmetic.two_pos, _, _, rfl, rfl, (zero_add (1 : V)).symm ▸ h⟩⟩

/-- Uniform defeat in every model of `Peano`: any oracle `O` agreeing with `bgsSepVal p` on words
defeats EVERY candidate `w : V` (including `w ≥ p`). -/
theorem bgsSep_defeats_all [V↓[ℒₒᵣ] ⊧* Peano] (O : ArithmeticSemisentence 1) (p w : V)
    (hag : ∀ q : V, Word q → (O.Evalb ![q] ↔ bgsSepVal p q = 1)) :
    ¬(oracleSpecCertOf O).Evalb ![w] := fun hcert => by
  rw [oracleSpecCertOf_eval'] at hcert
  exact bgsSep_defeats_word O p w hag fun x _ => hcert x

end CutoffModel

/-- `Peano` uniformly proves `∼relPeqNP (bgsSepAt p)` for every parameter `p : Nat`. -/
theorem pa_bgsSep_not_relPeqNP_uniform (p : Nat) :
    Peano ⊢ ∼relPeqNP (bgsSepAt p) :=
  complete.{0} Peano _ fun M _ _ => by
    rw [models_iff, HomClass.map_neg, neg_eq, ← models_iff]
    rintro hrel
    have hex : ∃ w : M, (oracleSpecCertOf (bgsSepAt p)).Evalb ![w] := by
      simpa [relPeqNP, models_iff] using hrel
    obtain ⟨w, hw⟩ := hex
    exact bgsSep_defeats_all (bgsSepAt p) (p : M) w (fun q _ => bgsSepAt_eval p q) hw

/-- Under `[Entailment.Consistent Peano]`, `Peano` cannot prove `relPeqNP (bgsSepAt p)`. -/
theorem pa_bgsSep_not_relPeqNP [Entailment.Consistent Peano] (p : Nat) :
    Peano ⊬ relPeqNP (bgsSepAt p) := fun hp =>
  Entailment.Consistent.not_inc inferInstance
    (Entailment.inconsistent_of_provable_of_unprovable hp (pa_bgsSep_not_relPeqNP_uniform p))

/-! ### Standard-`Nat` Realization `bgsSepNat`, Joint `Primrec₂`, and Algebrization Contrast -/

section NatRealization
open PNP.OracleTapeMachine
open PNP.OracleCircuit hiding evaluate
open PNP.OracleFiniteSchedule (stageLength)

/-- Cutoff baseline oracle on `Nat`: equals `bstar q` for `q.length < p` and `false` otherwise. -/
noncomputable def cutoffBstar (p : Nat) (q : List Bool) : Bool :=
  if q.length < p then bstar q else false

/-- `cutoffBstar` is jointly `Primrec₂` in `(p, q)`. -/
theorem cutoffBstar_primrec : Primrec₂ cutoffBstar := by
  have h1 : Primrec₂ (fun (p : Nat) (q : List Bool) => if q.length < p then bstar q else false) :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
      (bstar_primrec.comp Primrec.snd) (Primrec.const false)
  exact h1

/-- Standard-`Nat` stage step for `sepState`, using `cutoffBstar p` as the cutoff baseline. -/
noncomputable def sepStepNat (p j : Nat) (s : PNP.OracleFiniteSchedule.State) :
    PNP.OracleFiniteSchedule.State :=
  PNP.OracleFiniteSchedule.step (cutoffBstar p) p j s

/-- Standard-`Nat` stage state `(S_j, L_j)` for `sepState` at parameter `p`. -/
noncomputable def sepStateNat (p : Nat) : Nat → PNP.OracleFiniteSchedule.State
  | 0 => ([], p)
  | j + 1 => sepStepNat p j (sepStateNat p j)

/-- Standard-`Nat` realization of the BGS separating family `bgsSepVal (V := Nat) p`. -/
noncomputable def bgsSepNat (p : Nat) (q : List Bool) : Bool :=
  finiteOracle (cutoffBstar p) (sepStateNat p (q.length + 1)).1 q

/-- `tickData` over `finiteOracle (cutoffBstar p) S` is jointly primitive recursive in
`((p, S, prog), (cfg, tr))`. -/
private theorem finiteCutoff_primrec :
    Primrec (fun a : (Nat × List (List Bool)) × List Bool =>
      finiteOracle (cutoffBstar a.1.1) a.1.2 a.2) := by
  have hm : PrimrecRel (fun (s : List (List Bool)) q => q ∈ s) :=
    (Primrec.eq.exists_mem_list).of_eq fun _ _ => by simp
  have hmem : Primrec (fun a : (Nat × List (List Bool)) × List Bool => a.1.2.contains a.2) :=
    (hm.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).of_eq fun _ => by
      simp [List.contains_iff_mem]
  have hb : Primrec (fun a : (Nat × List (List Bool)) × List Bool => cutoffBstar a.1.1 a.2) :=
    cutoffBstar_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact (Primrec.or.comp hb hmem).of_eq fun a => by simp [finiteOracle]

private theorem tickCutoffQueryWord_primrec :
    Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => queryWord a.1.2.1.2.2) := by
  have htapes : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.1.2.1.2) := by primrec
  have hqw : Primrec (fun t : Tapes => queryWord t.2) :=
    queryWord_primrec.comp Primrec.snd
  exact hqw.comp htapes

private theorem tickCutoffAnswer_primrec :
    Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => finiteOracle (cutoffBstar a.1.1.1) a.1.1.2.1 (queryWord a.1.2.1.2.2)) := by
  have hp : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hS : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  exact finiteCutoff_primrec.comp ((hp.pair hS).pair tickCutoffQueryWord_primrec)

private theorem tickCutoffTrace_primrec :
    Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.1.2.2 ++ [queryWord a.1.2.1.2.2]) :=
  Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.list_cons.comp tickCutoffQueryWord_primrec (Primrec.const []))

private theorem tickCutoffQuery_primrec :
    Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction =>
      ((if finiteOracle (cutoffBstar a.1.1.1) a.1.1.2.1 (queryWord a.1.2.1.2.2) then
          a.2.2.1 else a.2.1, a.1.2.1.2),
        a.1.2.2 ++ [queryWord a.1.2.1.2.2])) := by
  have htapes : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.1.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hlabel : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction =>
      if finiteOracle (cutoffBstar a.1.1.1) a.1.1.2.1 (queryWord a.1.2.1.2.2) then
        a.2.2.1 else a.2.1) :=
    (Primrec.cond tickCutoffAnswer_primrec (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)).of_eq fun a => by simp [Bool.cond_eq_ite]
  exact (hlabel.pair htapes).pair tickCutoffTrace_primrec

private theorem tickCutoffNormal_primrec :
    Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction =>
      ((ordinary a.2.2.2 a.1.2.1.2).map (fun t => ((a.2.1, t), a.1.2.2))).getD a.1.2) := by
  have htapes : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.1.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have ho : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => ordinary a.2.2.2 a.1.2.1.2) :=
    ordinary_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) htapes
  have hm : Primrec (fun b : (((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction) × Tapes => ((b.1.2.1, b.2), b.1.1.2.2)) :=
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.option_getD.comp (Primrec.option_map ho hm.to₂) (Primrec.snd.comp Primrec.fst)

private theorem tickCutoff_primrec :
    Primrec₂ (fun spp : Nat × List (List Bool) × Program =>
      tickData spp.2.2 (finiteOracle (cutoffBstar spp.1) spp.2.1)) := by
  have hzero : PrimrecPred (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.2.2.2 = 0) :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)
  have hcall : PrimrecPred (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.2.2.2 = 11) :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 11)
  have hlen : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.1.1.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have htarget : PrimrecPred (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.2.1 < a.1.1.2.2.length) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) hlen
  have htrue : PrimrecPred (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.2.2.1 < a.1.1.2.2.length) :=
    Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hlen
  have hvalid : PrimrecPred (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.2.1 < a.1.1.2.2.length ∧ a.2.2.1 < a.1.1.2.2.length) := htarget.and htrue
  have hdefault : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction => a.1.2) := Primrec.snd.comp Primrec.fst
  have hbody : Primrec (fun a : ((Nat × List (List Bool) × Program) × (Config × List (List Bool))) ×
      Instruction =>
      if a.2.2.2 = 0 then a.1.2
      else if a.2.2.2 = 11 then
        if a.2.1 < a.1.1.2.2.length ∧ a.2.2.1 < a.1.1.2.2.length then
          ((if finiteOracle (cutoffBstar a.1.1.1) a.1.1.2.1 (queryWord a.1.2.1.2.2) then
              a.2.2.1 else a.2.1, a.1.2.1.2),
            a.1.2.2 ++ [queryWord a.1.2.1.2.2])
        else a.1.2
      else if a.2.1 < a.1.1.2.2.length then
        ((ordinary a.2.2.2 a.1.2.1.2).map (fun t => ((a.2.1, t), a.1.2.2))).getD a.1.2
      else a.1.2) :=
    Primrec.ite hzero hdefault
      (Primrec.ite hcall (Primrec.ite hvalid tickCutoffQuery_primrec hdefault)
        (Primrec.ite htarget tickCutoffNormal_primrec hdefault))
  have hlookup : Primrec (fun a : (Nat × List (List Bool) × Program) × (Config × List (List Bool)) =>
      lookup a.1.2.2 a.2.1) :=
    lookup_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  apply (Primrec.option_getD.comp (Primrec.option_map hlookup hbody.to₂) Primrec.snd).of_eq
  intro a
  dsimp only [Function.uncurry]
  cases hl : lookup a.1.2.2 a.2.1 with
  | none => simp [tickData, hl]
  | some ins =>
      simp only [tickData, hl, Option.map_some, Option.getD_some]
      by_cases hz : ins.2.2 = 0
      · simp [hz]
      · by_cases hq : ins.2.2 = 11
        · simp [hq]
        · simp only [hz, hq, ite_false]
          split
          · cases ordinary ins.2.2 a.2.1.2 <;> rfl
          · rfl

private theorem execCutoff_primrec :
    Primrec (fun a : (Nat × List Word × Program) × Nat × Config =>
      execData a.1.2.2 (finiteOracle (cutoffBstar a.1.1) a.1.2.1) a.2.1 a.2.2) := by
  have ht : Primrec (fun a : ((Nat × List Word × Program) × Nat × Config) × (Config × List Word) =>
      tickData a.1.1.2.2 (finiteOracle (cutoffBstar a.1.1.1) a.1.1.2.1) a.2) :=
    tickCutoff_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.nat_iterate (Primrec.fst.comp Primrec.snd)
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.const [])) ht.to₂

/-- `evalCode` against `finiteOracle (cutoffBstar p) S` is jointly primitive recursive. -/
theorem evalCutoff_primrec :
    Primrec (fun a : Nat × List Word × Nat × Word × Nat =>
      evalCode a.2.2.1 (finiteOracle (cutoffBstar a.1) a.2.1) a.2.2.2.1 a.2.2.2.2) := by
  have hp : Primrec (fun a : Nat × List Word × Nat × Word × Nat => decodeProgram a.2.2.1) :=
    decodeProgram_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hs : Primrec (fun a : Nat × List Word × Nat × Word × Nat => initial a.2.2.2.1) :=
    initial_primrec.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have ht : Primrec (fun a : Nat × List Word × Nat × Word × Nat => a.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.id)))
  have hS : Primrec (fun a : Nat × List Word × Nat × Word × Nat => a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hr := execCutoff_primrec.comp ((Primrec.fst.pair (hS.pair hp)).pair (ht.pair hs))
  exact (observeData_primrec.comp hp (Primrec.fst.comp hr)).of_eq fun a => by
    simp [execData_spec, observeData_spec, evalCode, evaluate]

/-- `transcriptCode` against `finiteOracle (cutoffBstar p) S` is jointly primitive recursive. -/
theorem transcriptCutoff_primrec :
    Primrec (fun a : Nat × List Word × Nat × Word × Nat =>
      transcriptCode a.2.2.1 (finiteOracle (cutoffBstar a.1) a.2.1) a.2.2.2.1 a.2.2.2.2) := by
  have hp : Primrec (fun a : Nat × List Word × Nat × Word × Nat => decodeProgram a.2.2.1) :=
    decodeProgram_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hs : Primrec (fun a : Nat × List Word × Nat × Word × Nat => initial a.2.2.2.1) :=
    initial_primrec.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have ht : Primrec (fun a : Nat × List Word × Nat × Word × Nat => a.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.id)))
  have hS : Primrec (fun a : Nat × List Word × Nat × Word × Nat => a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hr := execCutoff_primrec.comp ((Primrec.fst.pair (hS.pair hp)).pair (ht.pair hs))
  exact (Primrec.snd.comp hr).of_eq fun a => by
    simp [execData_spec, transcriptCode]

/-- `sepStateNat` is jointly `Primrec₂` in `(p, j)`. -/
theorem sepStateNat_primrec : Primrec₂ sepStateNat := by
  have hstLen : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      stageLength a.1 a.2.1 a.2.2) :=
    PNP.OracleFiniteSchedule.stageLength_primrec
  have hcand : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      PNP.OracleFiniteSchedule.candidate a.2.1) :=
    PNP.CodedClockedFamily.enumerate_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hck : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      PNP.OracleFiniteSchedule.clock a.2.1 (stageLength a.1 a.2.1 a.2.2)) :=
    PNP.OracleFiniteSchedule.clock_primrec.comp (Primrec.fst.comp Primrec.snd) hstLen
  have hinp : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      PNP.OracleCircuitFresh.input (stageLength a.1 a.2.1 a.2.2)) :=
    PNP.OracleCircuitFresh.input_primrec.comp hstLen
  have hS : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hL : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hres : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      PNP.OracleFiniteSchedule.result (cutoffBstar a.1) a.1 a.2.1 a.2.2) :=
    (evalCutoff_primrec.comp (Primrec.fst.pair (hS.pair
      ((Primrec.fst.comp hcand).pair (hinp.pair hck))))).of_eq fun _ => rfl
  have hask : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      PNP.OracleFiniteSchedule.asked (cutoffBstar a.1) a.1 a.2.1 a.2.2) :=
    (transcriptCutoff_primrec.comp (Primrec.fst.pair (hS.pair
      ((Primrec.fst.comp hcand).pair (hinp.pair hck))))).of_eq fun _ => rfl
  have hsel : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      PNP.OracleFiniteSchedule.selected (cutoffBstar a.1) a.1 a.2.1 a.2.2) :=
    (Primrec.ite (Primrec.eq.comp hres (Primrec.const (some false)))
      (PNP.FreshBlock.choose_primrec.comp (hstLen.pair (hck.pair hask)))
      (Primrec.const none)).of_eq fun _ => rfl
  have hlist : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      ((PNP.OracleFiniteSchedule.selected (cutoffBstar a.1) a.1 a.2.1 a.2.2).map
        (· :: a.2.2.1)).getD a.2.2.1) :=
    Primrec.option_getD.comp
      (Primrec.option_map hsel (Primrec.list_cons.comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂) hS
  have hprot : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      PNP.FreshBlock.protection a.2.2.2 (stageLength a.1 a.2.1 a.2.2)
        (PNP.OracleFiniteSchedule.asked (cutoffBstar a.1) a.1 a.2.1 a.2.2)) :=
    PNP.FreshBlock.protection_primrec.comp (hL.pair (hstLen.pair hask))
  have hstep : Primrec (fun a : Nat × Nat × PNP.OracleFiniteSchedule.State =>
      sepStepNat a.1 a.2.1 a.2.2) :=
    (hlist.pair hprot).of_eq fun _ => rfl
  refine (Primrec.nat_rec (Primrec.pair (Primrec.const []) Primrec.id)
    (hstep.comp (Primrec.fst.pair Primrec.snd)).to₂).of_eq fun p j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Nat.rec_add_one, ih, sepStateNat]

/-- `bgsSepNat` is jointly `Primrec₂` in `(p, q)`. -/
theorem bgsSepNat_primrec : Primrec₂ bgsSepNat := by
  have hm : PrimrecRel (fun (s : List (List Bool)) q => q ∈ s) :=
    (Primrec.eq.exists_mem_list).of_eq fun _ _ => by simp
  have hmem : Primrec (fun a : Nat × List Bool =>
      (sepStateNat a.1 (a.2.length + 1)).1.contains a.2) :=
    (hm.decide.comp (Primrec.fst.comp (sepStateNat_primrec.comp Primrec.fst
      (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))) Primrec.snd).of_eq
      fun _ => by simp [List.contains_iff_mem]
  have hb : Primrec (fun a : Nat × List Bool => cutoffBstar a.1 a.2) :=
    cutoffBstar_primrec.comp Primrec.fst Primrec.snd
  exact (Primrec.or.comp hb hmem).of_eq fun _ => by simp [bgsSepNat, finiteOracle]

/-- `Nat` correspondence for `cutoffBstarVal` and `cutoffBstar`. -/
theorem cutoffBstarVal_nat (p : Nat) (q : List Bool) :
    cutoffBstarVal (V := Nat) p (encodeWordNat q) = if cutoffBstar p q then 1 else 0 := by
  have hlen : (WordNormalization.length (V := Nat) (encodeWordNat q) : Nat) = q.length := by
    simp [encodeWordNat_eq, WordNormalization.length_encodeWord]
  unfold cutoffBstarVal cutoffBstar
  simp only [hlen, bstarVal1_nat]
  by_cases h : q.length < p <;> simp [h]

/-- `Nat` correspondence for `finiteCutoffBstarVal`. -/
theorem finiteCutoffBstarVal_nat (S : List (List Bool)) (p : Nat) (q : List Bool) :
    finiteCutoffBstarVal (V := Nat) ⟪encodeTableNat S, p⟫ (encodeWordNat q) =
      if finiteOracle (cutoffBstar p) S q then 1 else 0 := by
  have hmem : TableMem (V := Nat) (encodeTableNat S) (encodeWordNat q) ↔ q ∈ S := by
    rw [← tableMemNat_iff, tableMemNat_encodeTableNat]
    simp
  unfold finiteCutoffBstarVal finiteOracle
  simp only [pi₁_pair, pi₂_pair, hmem, cutoffBstarVal_nat, List.contains_iff_mem]
  by_cases hq : q ∈ S <;> cases cutoffBstar p q <;> simp [hq]

/-- `Nat` correspondence: `sepState (V := Nat) p j` matches `sepStateNat p j`. -/
theorem sepState_nat (p j : Nat) :
    sepState (V := Nat) p j =
      (⟪⟪encodeTableNat (sepStateNat p j).1, p⟫, (sepStateNat p j).2⟫ : Nat) := by
  have hstep_nat : ∀ j' (s : PNP.OracleFiniteSchedule.State),
      sepStepVal (V := Nat) p j' ⟪⟪encodeTableNat s.1, p⟫, s.2⟫ =
        (⟪⟪encodeTableNat (sepStepNat p j' s).1, p⟫, (sepStepNat p j' s).2⟫ : Nat) := by
    intro j' s
    have hcand := PNP.ArithmeticCoding.projections_nat j'
    have he : PNP.ArithmeticCoding.program (V := Nat) j' =
        (PNP.OracleFiniteSchedule.candidate j').1 :=
      congrArg (fun t : Nat × Nat × Nat => t.1) hcand
    have hc : PNP.ArithmeticCoding.coefficient (V := Nat) j' =
        (PNP.OracleFiniteSchedule.candidate j').2.1 :=
      congrArg (fun t : Nat × Nat × Nat => t.2.1) hcand
    have hk : PNP.ArithmeticCoding.exponent (V := Nat) j' =
        (PNP.OracleFiniteSchedule.candidate j').2.2 :=
      congrArg (fun t : Nat × Nat × Nat => t.2.2) hcand
    have hn : stageLengthVal (V := Nat) p j' ⟪⟪encodeTableNat s.1, p⟫, s.2⟫ =
        stageLength p j' s := by
      simp [stageLengthVal, hc, hk, PNP.ArithmeticOracleSchedule.freshLengthVal_nat, stageLength]
    set n := stageLength p j' s
    set t := PNP.OracleFiniteSchedule.clock j' n
    have ht : clock (V := Nat) j' (encodeWordNat (PNP.OracleCircuitFresh.input n)) = t := by
      simp [clock, hc, hk, encodeWordNat_eq, PNP.OracleFiniteSchedule.clock,
        PNP.OracleCircuitFresh.fuel, t]
    have hev : evSep (V := Nat) ⟪encodeTableNat s.1, p⟫
        (PNP.ArithmeticCoding.program j')
        (encodeWordNat (PNP.OracleCircuitFresh.input n)) t =
        match PNP.OracleFiniteSchedule.result (cutoffBstar p) p j' s with
        | none => 0 | some false => 1 | some true => 2 :=
      he ▸ evalOracle_nat finiteCutoffBstarVal finiteCutoffBstarVal_defined
        ⟪encodeTableNat s.1, p⟫ (PNP.OracleFiniteSchedule.candidate j').1
        (finiteOracle (cutoffBstar p) s.1) (finiteCutoffBstarVal_nat s.1 p)
        (PNP.OracleCircuitFresh.input n) t
    have htr : trSep (V := Nat) ⟪encodeTableNat s.1, p⟫
        (PNP.ArithmeticCoding.program j')
        (encodeWordNat (PNP.OracleCircuitFresh.input n)) t =
        encodeTableNat (PNP.OracleFiniteSchedule.asked (cutoffBstar p) p j' s) :=
      he ▸ transcriptOracle_nat finiteCutoffBstarVal finiteCutoffBstarVal_defined
        ⟪encodeTableNat s.1, p⟫ (PNP.OracleFiniteSchedule.candidate j').1
        (finiteOracle (cutoffBstar p) s.1) (finiteCutoffBstarVal_nat s.1 p)
        (PNP.OracleCircuitFresh.input n) t
    unfold sepStepVal; dsimp only
    rw [pi₁_pair, pi₂_pair, hn, PNP.ArithmeticCircuitClosure.testCircuitHFS_nat, ht, hev, htr,
      PNP.ArithmeticOracleSchedule.chooseVal_nat, PNP.ArithmeticOracleSchedule.protectionVal_nat]
    unfold sepStepNat PNP.OracleFiniteSchedule.step PNP.OracleFiniteSchedule.selected
    cases hres : PNP.OracleFiniteSchedule.result (cutoffBstar p) p j' s with
    | none => simp [n]
    | some b => cases b with
      | true => simp [n]
      | false =>
        cases hch : PNP.FreshBlock.choose n t
            (PNP.OracleFiniteSchedule.asked (cutoffBstar p) p j' s) with
        | none => simp [n]
        | some q =>
          simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            Option.map_some, Option.getD_some, cutoffConsTable, pi₁_pair, pi₂_pair]
          rw [Arithmetic.add_sub_self (a := encodeWordNat q) (b := 1), consTable_nat]
  induction j with
  | zero => simp [sepStateNat]
  | succ j ih => rw [sepState_succ, ih, hstep_nat]; rfl

/-- Exact `Nat` correspondence: `bgsSepNat p q = true` iff `bgsSepAt p` holds at `encodeWordNat q`. -/
theorem bgsSepNat_correspondence (p : Nat) (q : List Bool) :
    bgsSepNat p q = true ↔ (bgsSepAt p).Evalb (M := Nat) ![encodeWordNat q] := by
  have hlen : (WordNormalization.length (V := Nat) (encodeWordNat q) : Nat) = q.length := by
    simp [encodeWordNat_eq, WordNormalization.length_encodeWord]
  rw [bgsSepAt_eval, natCast_nat]
  unfold bgsSepVal
  rw [hlen, sepState_nat, pi₁_pair, finiteCutoffBstarVal_nat]
  unfold bgsSepNat
  cases finiteOracle (cutoffBstar p) (sepStateNat p (q.length + 1)).1 q <;> simp

/-- Standard-`Nat` separation via the internalized BGS oracle family: for every `p : Nat`,
`satBool (bgsSepNat p)` is in `NP^{bgsSepNat p}` yet NOT in `P^{bgsSepNat p}`. -/
theorem bgsSepNat_inNPA_not_inPA (p : Nat) :
    InNPA (bgsSepNat p) (satBool (bgsSepNat p)) ∧
      ¬InPA (bgsSepNat p) (satBool (bgsSepNat p)) := by
  refine ⟨PNP.OracleCircuitVerifier.inNPA_satBool (bgsSepNat p), fun hPA => ?_⟩
  rcases (inPA_iff_evalCode_eq _ _).mp hPA with ⟨e, c, k, hrun⟩
  let w : Nat := PNP.ArithmeticCoding.pack e c k
  have hbg_w : ∀ q : Nat, Word (V := Nat) q →
      ((bgsSepAt p).Evalb ![q] ↔ bgsSepVal (V := Nat) p q = 1) := fun q _ => by
    simp [natCast_nat]
  refine bgsSep_defeats_word (V := Nat) (bgsSepAt p) p w hbg_w ?_
  intro x hwx
  let xs : List Bool := PNP.HFSWordTable.wordUnrank (wordRankHFS (V := Nat) x)
  have hx_eq : x = encodeWordNat xs := by
    have hu := PNP.HFSWordTable.wordUnrankHFS_nat (wordRankHFS (V := Nat) x)
    rw [PNP.HFSWordTable.wordUnrankHFS_wordRankHFS,
      PNP.WordNormalization.norm_of_word hwx] at hu
    exact hu
  rw [hx_eq]
  have hag_nat : ∀ q : List Bool,
      bgsSepVal (V := Nat) p (encodeWordNat q) = if bgsSepNat p q then 1 else 0 := fun q => by
    have hcb := bgsSepNat_correspondence p q
    rw [bgsSepAt_eval, natCast_nat] at hcb
    rcases b01_cases (bgsSepVal_lt_two (V := Nat) p (encodeWordNat q)) with h0 | h1
    · have hf : bgsSepNat p q = false := by
        cases h : bgsSepNat p q
        · rfl
        · exact absurd (hcb.mp h) (by rw [h0]; exact zero_ne_one)
      simp [h0, hf]
    · simp [h1, hcb.mpr h1]
  have hsat : (satFormula (bgsSepAt p)).Evalb (M := Nat) ![encodeWordNat xs] ↔
      satBool (bgsSepNat p) xs = true := by
    rw [satFormula_iff_satBoolVal bgsSepVal bgsSepVal_defined (fun q hq _ => hbg_w q hq)]
    have hsb := PNP.ArithmeticCircuitClosure.satBoolVal_nat bgsSepVal bgsSepVal_defined
      p (bgsSepNat p) hag_nat xs
    rw [hsb]
    cases satBool (bgsSepNat p) xs <;> simp
  have hck : clock (V := Nat) w (encodeWordNat xs) = c * (xs.length + 1) ^ k := by
    simp [w, clock, program_pack, PNP.ArithmeticCoding.coefficient_pack,
      PNP.ArithmeticCoding.exponent_pack, encodeWordNat_eq,
      WordNormalization.length_encodeWord, PNP.ArithmeticEvaluator.power_nat]
  have hpe : PNP.ArithmeticCoding.program (V := Nat) w = e := program_pack e c k
  have hev_nat : evalOracle (V := Nat) bgsSepVal bgsSepVal_defined p e (encodeWordNat xs)
      (clock (V := Nat) w (encodeWordNat xs)) =
      if satBool (bgsSepNat p) xs then 2 else 1 := by
    rw [hck, evalOracle_nat bgsSepVal bgsSepVal_defined p e (bgsSepNat p) hag_nat xs
      (c * (xs.length + 1) ^ k), hrun xs]
    cases satBool (bgsSepNat p) xs <;> rfl
  have htrace : ∀ b : Nat,
      evalOracle (V := Nat) bgsSepVal bgsSepVal_defined p e (encodeWordNat xs)
        (clock (V := Nat) w (encodeWordNat xs)) = b →
      (oracleRunTrace (bgsSepAt p)).Evalb (M := Nat)
        ![b, e, encodeWordNat xs, clock (V := Nat) w (encodeWordNat xs)] := fun b hb => by
    obtain ⟨tr, htr⟩ := isOracleTrace_exists (V := Nat) (bgsSepAt p) e (encodeWordNat xs)
      (clock (V := Nat) w (encodeWordNat xs))
    have hfin := congrArg (observeOracle (V := Nat) e)
      (isOracleTrace_eq_execOracle bgsSepVal bgsSepVal_defined hbg_w htr
        (clock (V := Nat) w (encodeWordNat xs)) (Arithmetic.le_def.mpr (Or.inl rfl)))
    rw [oracleRunTrace_eval]
    unfold evalOracle at hb
    refine ⟨by rw [← hb, ← hfin]; exact PNP.ArithmeticOracleCore.observeOracle_lt_three e _,
      tr, htr, ?_⟩
    rw [hfin, hb]
  rw [hpe]
  constructor
  · intro hs
    exact htrace 2 (by rw [hev_nat, hsat.mp hs]; rfl)
  · intro hns
    have hf : satBool (bgsSepNat p) xs = false := by
      cases h : satBool (bgsSepNat p) xs <;> [rfl; exact absurd (hsat.mpr h) hns]
    exact htrace 1 (by rw [hev_nat, hf]; rfl)

/-- Explicit contrast pairing the `Peano`-internalized BGS separation family `bgsSepNat` /
`bgsSepAt` with `PNP.AlgebrizationBarrier.sepOracle` (the `Nat`-level algebrizing separation
`NP^B ⊈ P^{\tilde{B}}`, `NP^{\tilde{B}} ⊈ P^B`, `NP^B ⊈ P^B`). -/
theorem bgsSep_vs_algebrizing_sepOracle (p : Nat) :
    (Primrec₂ bgsSepNat ∧
      (Peano ⊢ ∼relPeqNP (bgsSepAt p)) ∧
      (InNPA (bgsSepNat p) (satBool (bgsSepNat p)) ∧
        ¬InPA (bgsSepNat p) (satBool (bgsSepNat p)))) ∧
    ((InNPA PNP.AlgebrizationBarrier.sepOracle
        (satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬InPA (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
     ¬InPA PNP.AlgebrizationBarrier.sepOracle
        (satBool PNP.AlgebrizationBarrier.sepOracle)) :=
  ⟨⟨bgsSepNat_primrec, pa_bgsSep_not_relPeqNP_uniform p, bgsSepNat_inNPA_not_inPA p⟩,
   ⟨PNP.AlgebrizationBarrier.algebrizing_separation_np_not_in_p_tilde.1,
    PNP.AlgebrizationBarrier.algebrizing_separation_np_not_in_p_tilde.2.2⟩⟩

end NatRealization
end InternalizedBGS

/-! ## Section 3: Hartmanis–Hopcroft Two-Sided Relativized Oracle Independence -/

section TwoSidedIndependence

/-- `𝚺ᴬ₁` positive witness comparison predicate `posFirstDef s r`: holds iff `r` encodes a `Peano`
proof of `s` and no `r' ≤ r` encodes a `Peano` proof of `neg ℒₒᵣ s`. -/
noncomputable def posFirstDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s r. !(proof Peano).sigma r s ∧ ∃ ns, !(negGraph ℒₒᵣ) ns s ∧ ∀ r' <⁺ r, ¬!(proof Peano).pi r' ns”

/-- Least witness `leastPosFirstDef s r`: holds iff `r` is the minimal witness satisfying
`posFirstDef s r`. -/
noncomputable def leastPosFirstDef : ArithmeticSemisentence 2 :=
  “s r. !posFirstDef.val s r ∧ ∀ t < r, ¬!posFirstDef.val s t”

/-- Parameterized self-referential HH '76 oracle `hhOracleParam(s, q)`: switches on `r ≤ |q|`
satisfying `leastPosFirstDef s r` to `bgsSepDef (r + 1) q`, and otherwise defaults to `bstarDef q`. -/
noncomputable def hhOracleParam : ArithmeticSemisentence 2 :=
  “s q. ∃ l, !WordNormalization.lengthDef.val l q ∧
    ((∃ r <⁺ l, !leastPosFirstDef s r ∧ !bgsSepDef (r + 1) q) ∨
     ((∀ r <⁺ l, ¬!leastPosFirstDef s r) ∧ !bstarDef q))”

/-- Self-referential HH '76 collapse sentence `hhRelSentence` obtained via `fixedpoint`,
provably equivalent in `Peano` to `relPeqNP hh76OracleDef`. -/
noncomputable def hhRelSentence : ArithmeticSentence :=
  FFL.FirstOrder.Arithmetic.fixedpoint (hhFixedTheta hhOracleParam)

/-- Concrete arithmetic oracle formula `hh76OracleDef` obtained by substituting `⌜hhRelSentence⌝`
into `hhOracleParam`. -/
noncomputable def hh76OracleDef : ArithmeticSemisentence 1 :=
  substFirst hhRelSentence hhOracleParam

section HHModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Model-level semantic characterization of `posFirstDef`. -/
@[simp] theorem posFirstDef_eval (s r : V) :
    posFirstDef.val.Evalb ![s, r] ↔
      Proof Peano r s ∧ ∀ r' ≤ r, ¬Proof Peano r' (neg ℒₒᵣ s) := by
  simp [posFirstDef]

/-- Model-level semantic characterization of `leastPosFirstDef`. -/
@[simp] theorem leastPosFirstDef_eval (s r : V) :
    leastPosFirstDef.Evalb ![s, r] ↔
      posFirstDef.val.Evalb ![s, r] ∧ ∀ t < r, ¬posFirstDef.val.Evalb ![s, t] := by
  simp [leastPosFirstDef, Evalb, eval_ballLT, eval_substs]

/-- Uniqueness of `leastPosFirstDef` witnesses for a fixed quoted formula `s`. -/
theorem leastPosFirst_unique {s r₁ r₂ : V}
    (h₁ : leastPosFirstDef.Evalb ![s, r₁]) (h₂ : leastPosFirstDef.Evalb ![s, r₂]) :
    r₁ = r₂ := by
  rw [leastPosFirstDef_eval] at h₁ h₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (h₂.2 r₁ hlt h₁.1).elim
  · rfl
  · exact (h₁.2 r₂ hgt h₂.1).elim

private theorem posFirst_definable (s : V) :
    𝚺ᴬ₁-Predicate[V] (fun r => posFirstDef.val.Evalb ![s, r]) := by
  have heq : (fun r => posFirstDef.val.Evalb ![s, r]) =
      fun r => Proof Peano r s ∧ ∀ r' ≤ r, ¬Proof Peano r' (neg ℒₒᵣ s) :=
    funext fun r => propext (posFirstDef_eval s r)
  rw [heq]
  definability

/-- In any model of `Peano` (`𝗜𝚺₁`), existence of any `posFirstDef s r` witness yields a unique
least witness `r₀` satisfying `leastPosFirstDef s r₀`. -/
theorem exists_leastPosFirst {s : V} (hex : ∃ r : V, posFirstDef.val.Evalb ![s, r]) :
    ∃ r₀ : V, leastPosFirstDef.Evalb ![s, r₀] := by
  obtain ⟨r, hr⟩ := hex
  obtain ⟨r₀, hpos, hmin⟩ :=
    InductionOnHierarchy.least_number_sigma 𝚺 1 (P := fun t => posFirstDef.val.Evalb ![s, t])
      (posFirst_definable s) hr
  exact ⟨r₀, (leastPosFirstDef_eval s r₀).mpr ⟨hpos, hmin⟩⟩

/-- Semantic characterization of `hhOracleParam`. -/
@[simp] theorem hhOracleParam_eval (s q : V) :
    hhOracleParam.Evalb ![s, q] ↔
      (∃ r ≤ WordNormalization.length q, leastPosFirstDef.Evalb ![s, r] ∧
        bgsSepVal (r + 1) q = 1) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastPosFirstDef.Evalb ![s, r]) ∧ bstarVal1 q = 1) := by
  refine Iff.trans (b := ∃ l, l = WordNormalization.length q ∧
      ((∃ r ≤ l, leastPosFirstDef.Evalb ![s, r] ∧ bgsSepVal (r + 1) q = 1) ∨
       ((∀ r ≤ l, ¬leastPosFirstDef.Evalb ![s, r]) ∧ bstarVal1 q = 1)))
    (by
      simp only [hhOracleParam, Evalb, eval_ex, eval_bexsLTSucc, eval_ballLTSucc, map_and, map_or,
        HomClass.map_neg, eval_substs, and_eq, or_eq, neg_eq, WordNormalization.length_defined.iff,
        bgsSepDef_eval, bstarDef_eval, comp₁, comp₂, val_operator, val_bvar,
        cons_val_zero, cons_val_one, cons_val_succ, oO, oAdd, Nat.cast_one, lt_succ_iff_le]
      rfl) ?_
  constructor
  · rintro ⟨_, rfl, h⟩; exact h
  · intro h; exact ⟨_, rfl, h⟩

/-- Semantic characterization of `hh76OracleDef`. -/
@[simp] theorem hh76OracleDef_eval (q : V) :
    hh76OracleDef.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q,
        leastPosFirstDef.Evalb ![⌜hhRelSentence⌝, r] ∧ bgsSepVal (r + 1) q = 1) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastPosFirstDef.Evalb ![⌜hhRelSentence⌝, r]) ∧
        bstarVal1 q = 1) :=
  (substFirst_eval hhRelSentence hhOracleParam q).trans (hhOracleParam_eval ⌜hhRelSentence⌝ q)

/-- Alignment when `leastPosFirstDef ⌜hhRelSentence⌝ r₀` holds: `hh76OracleDef` agrees globally
on all `q : V` with `bgsSepVal (r₀ + 1)`. -/
theorem hh76Oracle_at_leastPosFirst {r₀ : V}
    (hr₀ : leastPosFirstDef.Evalb ![⌜hhRelSentence⌝, r₀]) (q : V) :
    hh76OracleDef.Evalb ![q] ↔ bgsSepVal (r₀ + 1) q = 1 := by
  rw [hh76OracleDef_eval]
  rcases le_or_gt r₀ (WordNormalization.length q) with hle | hlt
  · refine ⟨fun h => h.elim (fun hx => hx.elim fun _ hr =>
        leastPosFirst_unique hr.2.1 hr₀ ▸ hr.2.2)
      fun hx => (hx.1 r₀ hle hr₀).elim, fun hb => Or.inl ⟨r₀, hle, hr₀, hb⟩⟩
  · have hall : ∀ r ≤ WordNormalization.length q, ¬leastPosFirstDef.Evalb ![⌜hhRelSentence⌝, r] :=
      fun r hr_le hr => not_lt_of_ge hr_le (leastPosFirst_unique hr hr₀ ▸ hlt)
    have hpref := bgsSepVal_prefix (p := r₀ + 1) (q := q) (lt_trans hlt (lt_add_one r₀))
    exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => (hall r hr.1 hr.2.1).elim)
      fun hx => hpref.trans hx.2, fun hb => Or.inr ⟨hall, hpref.symm.trans hb⟩⟩

/-- Global alignment when no `r` satisfies `posFirstDef ⌜hhRelSentence⌝ r`: `hh76OracleDef` agrees
everywhere with `bstarVal1` (`= finiteCutoffBstarVal ⟪0, 0⟫`? Wait: `finiteBstarVal 0`). -/
theorem hh76Oracle_without_posFirst
    (hno : ∀ r : V, ¬posFirstDef.val.Evalb ![⌜hhRelSentence⌝, r]) (q : V) :
    hh76OracleDef.Evalb ![q] ↔ bstarVal1 q = 1 := by
  rw [hh76OracleDef_eval]
  have hall (r : V) (hr : leastPosFirstDef.Evalb ![⌜hhRelSentence⌝, r]) : False :=
    hno r ((leastPosFirstDef_eval _ _).mp hr).1
  exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => (hall r hr.2.1).elim) And.right,
    fun hb => Or.inr ⟨fun r _ => hall r, hb⟩⟩

end HHModel

private theorem models_subst_quote {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (φ : ArithmeticSemisentence 1) (σ : ArithmeticSentence) :
    (M↓[ℒₒᵣ] ⊧ φ/[⌜σ⌝]) ↔ M ⊧/![(⌜σ⌝ : M)] φ := by
  simp [models_iff, Matrix.constant_eq_singleton]

private theorem hhFixedTheta_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (O : ArithmeticSemisentence 2) (s : M) :
    M ⊧/![s] (hhFixedTheta O) ↔ ∃ w : M, (oracleSpecCertParam O).Evalb ![s, w] := by
  simp only [hhFixedTheta, Evalb, eval_ex, eval_substs, comp₂, val_bvar,
    cons_val_zero, cons_val_one]

/-- Fixed-point equivalence in `Peano`: `hhRelSentence` is provably equivalent to
`relPeqNP hh76OracleDef`. -/
theorem hhRelSentence_iff : Peano ⊢ hhRelSentence 🡘 relPeqNP hh76OracleDef := by
  have hdiag : Peano ⊢ hhRelSentence 🡘 (hhFixedTheta hhOracleParam)/[⌜hhRelSentence⌝] :=
    FFL.FirstOrder.Arithmetic.diagonal (T := Peano) (hhFixedTheta hhOracleParam)
  have hsub : Peano ⊢ (hhFixedTheta hhOracleParam)/[⌜hhRelSentence⌝] 🡘 relPeqNP hh76OracleDef := by
    refine complete.{0} Peano _ fun M _ _ => ?_
    rw [models_iff, map_iff, iff_eq, ← models_iff, ← models_iff]
    have hs : (M↓[ℒₒᵣ] ⊧ (hhFixedTheta hhOracleParam)/[⌜hhRelSentence⌝]) ↔
        ∃ w : M, (oracleSpecCertParam hhOracleParam).Evalb ![⌜hhRelSentence⌝, w] :=
      (models_subst_quote (hhFixedTheta hhOracleParam) hhRelSentence).trans
        (hhFixedTheta_eval hhOracleParam ⌜hhRelSentence⌝)
    have hr : (M↓[ℒₒᵣ] ⊧ relPeqNP hh76OracleDef) ↔
        ∃ w : M, (oracleSpecCertOf hh76OracleDef).Evalb ![w] := by
      simp [relPeqNP, models_iff, Evalb]
    rw [hs, hr]
    exact exists_congr fun w => oracleSpecCertParam_subst hhRelSentence hhOracleParam w
  exact Entailment.E_trans hdiag hsub

/-- Computable trigger predicate on `Nat`: `r` encodes a `Peano` proof of `hhRelSentence` and no
`r' ≤ r` encodes a `Peano` proof of `∼hhRelSentence`. -/
noncomputable def hhPosWitnessAt (r : Nat) : Bool :=
  checkProofPeanoNat r ⌜hhRelSentence⌝ &&
    !(List.range (r + 1)).any fun r' => checkProofPeanoNat r' ⌜∼hhRelSentence⌝

/-- `hhPosWitnessAt` is primitive recursive (`Primrec hhPosWitnessAt`). -/
theorem hhPosWitnessAt_primrec : Primrec hhPosWitnessAt := by
  have h1 : Primrec (fun r : Nat => checkProofPeanoNat r ⌜hhRelSentence⌝) :=
    checkProofPeanoNat_primrec.comp Primrec.id (Primrec.const ⌜hhRelSentence⌝)
  have h2 : Primrec (fun r : Nat =>
      (List.range (r + 1)).any fun r' => checkProofPeanoNat r' ⌜∼hhRelSentence⌝) := by
    have hchk : Primrec (fun r' : Nat => checkProofPeanoNat r' ⌜∼hhRelSentence⌝) :=
      checkProofPeanoNat_primrec.comp Primrec.id (Primrec.const ⌜∼hhRelSentence⌝)
    have hrec : Primrec (Nat.rec (checkProofPeanoNat 0 ⌜∼hhRelSentence⌝)
        (fun k ih => ih || checkProofPeanoNat (k + 1) ⌜∼hhRelSentence⌝)) :=
      (Primrec.nat_rec (Primrec.const (checkProofPeanoNat 0 ⌜∼hhRelSentence⌝))
        ((Primrec.or.comp Primrec.snd (hchk.comp (Primrec.succ.comp Primrec.fst))).comp
          Primrec.snd).to₂).comp (Primrec.const ()) Primrec.id |>.of_eq fun _ => rfl
    refine hrec.of_eq fun r => ?_
    induction r with
    | zero => simp [List.range_succ]
    | succ k ih =>
      rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      exact congrArg (· || _) ih
  exact (Primrec.and.comp h1 (Primrec.not.comp h2)).of_eq fun _ => rfl

/-- Exact specification of `hhPosWitnessAt r` in terms of `posFirstDef.Evalb (M := Nat)`. -/
theorem hhPosWitnessAt_iff (r : Nat) :
    hhPosWitnessAt r = true ↔ posFirstDef.val.Evalb (M := Nat) ![⌜hhRelSentence⌝, r] := by
  rw [posFirstDef_eval]
  simp only [hhPosWitnessAt, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.mem_range, Nat.lt_succ_iff, checkProofPeanoNat_iff]
  have hneg : (neg ℒₒᵣ (⌜hhRelSentence⌝ : Nat) : Nat) = ⌜∼hhRelSentence⌝ := by
    simp [Semiformula.quote_def, Sentence.quote_def]
  rw [hneg]
  refine and_congr Iff.rfl ⟨fun h r' hr' => ?_, fun h r' hr' => ?_⟩
  · have h' : @LE.le Nat instLENat r' r := by
      rcases Arithmetic.le_def.mp hr' with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_of_lt hlt
    exact h r' h'
  · by_cases hp : checkProofPeanoNat r' ⌜∼hhRelSentence⌝ = true
    · have h' : @LE.le Nat instLE_foundation r' r := by
        rcases Nat.eq_or_lt_of_le hr' with rfl | hlt
        · exact Arithmetic.le_def.mpr (Or.inl rfl)
        · exact Arithmetic.le_def.mpr (Or.inr hlt)
      exact absurd ((checkProofPeanoNat_iff r' ⌜∼hhRelSentence⌝).mp hp) (h r' h')
    · exact fun hpf => absurd ((checkProofPeanoNat_iff r' ⌜∼hhRelSentence⌝).mpr hpf) hp

/-- The Hartmanis–Hopcroft two-sided independent oracle `hh76Oracle : List Bool → Bool`. -/
noncomputable def hh76Oracle : List Bool → Bool :=
  triggeredOracle List.length bstar (fun r => bgsSepNat (r + 1)) hhPosWitnessAt

/-- `hh76Oracle` is primitive recursive (`Primrec hh76Oracle`). -/
theorem hh76Oracle_primrec : Primrec hh76Oracle :=
  (Primrec.option_getD.comp
    (Primrec.option_map ((PNP.ArithmeticOracleSchedule.firstTrigger_primrec hhPosWitnessAt_primrec).comp
      Primrec.list_length)
      ((bgsSepNat_primrec.comp (Primrec.succ.comp Primrec.snd) Primrec.fst).to₂))
    bstar_primrec).of_eq fun q => by
      unfold hh76Oracle triggeredOracle
      cases firstTrigger hhPosWitnessAt q.length <;> rfl

/-- Exact standard-model correspondence between `hh76Oracle` and `hh76OracleDef`. -/
theorem hh76Oracle_correspondence (q : List Bool) :
    hh76Oracle q = true ↔ hh76OracleDef.Evalb (M := Nat) ![encodeWordNat q] := by
  set L := WordNormalization.length (V := Nat) (encodeWordNat q)
  have hlen : L = q.length := by
    simp [L, encodeWordNat_eq, WordNormalization.length_encodeWord]
  unfold hh76Oracle triggeredOracle
  cases hs : firstTrigger hhPosWitnessAt q.length with
  | none =>
    simp only [hs]
    have hnone := (firstTrigger_none_iff hhPosWitnessAt q.length).mp hs
    have hall : ∀ r : Nat, @LE.le Nat instLE_foundation r L →
        ¬leastPosFirstDef.Evalb (M := Nat) ![⌜hhRelSentence⌝, r] := fun r hr_le hr => by
      rw [hlen, Arithmetic.le_def] at hr_le
      have hpos := ((leastPosFirstDef_eval (V := Nat) ⌜hhRelSentence⌝ r).mp hr).1
      exact Bool.noConfusion ((hnone r (hr_le.elim (fun h => h ▸ Nat.le_refl _) Nat.le_of_lt)).symm.trans
        ((hhPosWitnessAt_iff r).mpr hpos))
    rw [hh76OracleDef_eval]
    refine ⟨fun hb => Or.inr ⟨hall, by rw [bstarVal1_nat, hb]; rfl⟩, ?_⟩
    rintro (⟨r, hr_le, hr, _⟩ | ⟨_, hb⟩)
    · exact absurd hr (hall r hr_le)
    · rw [bstarVal1_nat] at hb
      cases hb' : bstar q <;> simp_all
  | some r₀ =>
    simp only [hs]
    obtain ⟨_, hhit, hmin⟩ := firstTrigger_some_spec hhPosWitnessAt q.length r₀ hs
    have hleast : leastPosFirstDef.Evalb (M := Nat) ![⌜hhRelSentence⌝, r₀] :=
      (leastPosFirstDef_eval (V := Nat) ⌜hhRelSentence⌝ r₀).mpr
        ⟨(hhPosWitnessAt_iff r₀).mp hhit, fun t ht hpos =>
          Bool.noConfusion ((hmin t ht).symm.trans ((hhPosWitnessAt_iff t).mpr hpos))⟩
    rw [hh76Oracle_at_leastPosFirst hleast, bgsSepNat_correspondence (r₀ + 1) q, bgsSepAt_eval]
    simp [natCast_nat]

private theorem neg_quote_eq (φ : ArithmeticSentence) :
    (neg ℒₒᵣ (⌜φ⌝ : Nat) : Nat) = ⌜∼φ⌝ := by
  simp [Semiformula.quote_def, Sentence.quote_def]

private theorem std_proof_quote {φ : ArithmeticSentence} (d : Theory.Proof Peano φ) :
    Proof (V := Nat) Peano (⌜d⌝ : Nat) (⌜φ⌝ : Nat) := by
  simp [coe_quote_proof_eq]

private theorem std_proof_provable (φ : ArithmeticSentence) {r : Nat}
    (h : Proof (V := Nat) Peano r (⌜φ⌝ : Nat)) : Peano ⊢ φ :=
  Bootstrapping.provable_of_standard_proof (V := Nat) (n := r) (φ := φ)
    (by simpa [natCast_nat] using h)

/-- Under `[Entailment.Consistent Peano]`, `Peano` cannot prove `relPeqNP hh76OracleDef`. -/
theorem hh76_unprovable_pos [Entailment.Consistent Peano] :
    Peano ⊬ relPeqNP hh76OracleDef := fun hp => by
  have hh : Peano ⊢ hhRelSentence := Entailment.mdp (Entailment.C_of_E_mpr hhRelSentence_iff) hp
  obtain ⟨d⟩ := id hh
  let n : Nat := ⌜d⌝
  have hn : Proof (V := Nat) Peano n ⌜hhRelSentence⌝ := std_proof_quote d
  have hpos : posFirstDef.val.Evalb (M := Nat) ![⌜hhRelSentence⌝, n] := by
    rw [posFirstDef_eval, neg_quote_eq hhRelSentence]
    refine ⟨hn, fun r' _ hnr' => ?_⟩
    have hns : Peano ⊢ ∼hhRelSentence := std_proof_provable (∼hhRelSentence) hnr'
    exact Entailment.Consistent.not_inc inferInstance
      (Entailment.inconsistent_of_provable_of_unprovable hh hns)
  obtain ⟨r₀, hr₀⟩ := exists_leastPosFirst (V := Nat) ⟨n, hpos⟩
  have hsound := Theory.Proof.sound hp (inferInstance : ℕ↓[ℒₒᵣ] ⊧* Peano)
  have hex : ∃ w : Nat, (oracleSpecCertOf hh76OracleDef).Evalb (M := Nat) ![w] := by
    simpa [relPeqNP, models_iff] using hsound
  obtain ⟨w, hw⟩ := hex
  exact bgsSep_defeats_all (V := Nat) hh76OracleDef (r₀ + 1) w
    (fun q _ => hh76Oracle_at_leastPosFirst hr₀ q) hw

/-- Under `[Entailment.Consistent Peano]`, `Peano` cannot prove `∼relPeqNP hh76OracleDef`. -/
theorem hh76_unprovable_neg [Entailment.Consistent Peano] :
    Peano ⊬ ∼relPeqNP hh76OracleDef := fun hnp => by
  have hns : Peano ⊢ ∼hhRelSentence :=
    Entailment.mdp (Entailment.contra (Entailment.C_of_E_mp hhRelSentence_iff)) hnp
  have hno : ∀ r : Nat, ¬posFirstDef.val.Evalb (M := Nat) ![⌜hhRelSentence⌝, r] := fun r hr => by
    have hp : Proof (V := Nat) Peano r ⌜hhRelSentence⌝ :=
      ((posFirstDef_eval (V := Nat) ⌜hhRelSentence⌝ r).mp hr).1
    have hh : Peano ⊢ hhRelSentence := std_proof_provable hhRelSentence hp
    exact Entailment.Consistent.not_inc inferInstance
      (Entailment.inconsistent_of_provable_of_unprovable hh hns)
  have hcert := oracleSpecCert_of_reserved_table (V := Nat) hh76OracleDef reservedTable_zero
    fun q _ => by
      rw [hh76Oracle_without_posFirst hno q,
        PNP.ArithmeticOracleSchedule.finiteBstarVal_zero_eq_bstarVal1]
  have hrel : ℕ↓[ℒₒᵣ] ⊧ relPeqNP hh76OracleDef := by
    simpa [relPeqNP, models_iff] using ⟨_, hcert⟩
  have hnrel : ¬ℕ↓[ℒₒᵣ] ⊧ relPeqNP hh76OracleDef := by
    simpa [models_iff] using Theory.Proof.sound hnp (inferInstance : ℕ↓[ℒₒᵣ] ⊧* Peano)
  exact hnrel hrel

/-- Under `[Entailment.Consistent Peano]`, no trigger ever fires on `Nat`, so `hh76Oracle` is
extensionally equal to `CircuitClosureOracle.bstar`. -/
theorem hh76Oracle_eq_bstar [Entailment.Consistent Peano] (q : List Bool) :
    hh76Oracle q = bstar q := by
  refine congrFun (no_trigger_eq_baseline List.length bstar (fun r => bgsSepNat (r + 1))
    hhPosWitnessAt fun r => ?_) q
  cases h : hhPosWitnessAt r with
  | false => rfl
  | true =>
    have hp : Proof (V := Nat) Peano r ⌜hhRelSentence⌝ :=
      ((posFirstDef_eval (V := Nat) ⌜hhRelSentence⌝ r).mp ((hhPosWitnessAt_iff r).mp h)).1
    have hh : Peano ⊢ hhRelSentence := std_proof_provable hhRelSentence hp
    exact (hh76_unprovable_pos (Entailment.mdp (Entailment.C_of_E_mp hhRelSentence_iff) hh)).elim

/-- Under `[Entailment.Consistent Peano]`, `hh76Oracle` collapses `NP^{hh76Oracle}` into
`P^{hh76Oracle}` on `Nat` (in fact identically matching `bstar`). -/
theorem hh76Oracle_collapsing [Entailment.Consistent Peano] :
    InPA hh76Oracle (satBool hh76Oracle) ∧
      ∀ L : List Bool → Bool, InNPA hh76Oracle L → InPA hh76Oracle L := by
  have hfun : hh76Oracle = bstar := funext hh76Oracle_eq_bstar
  rw [hfun]
  exact ⟨(PNP.OracleCircuitVerifier.inPA_satBool_iff_collapsingOracle bstar).mpr
      PNP.CircuitClosureCollapse.bstar_collapsing,
    (PNP.OraclePhysicalTransducer.collapsingOracle_iff bstar).mp
      PNP.CircuitClosureCollapse.bstar_collapsing⟩

/-- **Hartmanis–Hopcroft (1976) Two-Sided Relativized Independence:**
Assuming `[Entailment.Consistent Peano]`, there is a primitive-recursive oracle `hh76Oracle`
(arithmetic formula `hh76OracleDef`) such that:
1. Extensionally on `Nat`, `hh76Oracle = CircuitClosureOracle.bstar`, so `P^{hh76Oracle} =
   NP^{hh76Oracle}` holds cleanly (`InPA hh76Oracle (satBool hh76Oracle)` and full collapse).
2. `Peano ⊬ relPeqNP hh76OracleDef`.
3. `Peano ⊬ ∼relPeqNP hh76OracleDef`.

**Scope boundary:** This is strictly a relativized independence theorem for an oracle depending on
bounded `Peano` proofs of a fixed-point collapse sentence; it implies nothing about unrelativized
`P vs NP` in `Peano`. -/
theorem hh76_two_sided_oracle_independence [Entailment.Consistent Peano] :
    Primrec hh76Oracle ∧
      (∀ q : List Bool, hh76Oracle q = bstar q) ∧
      (InPA hh76Oracle (satBool hh76Oracle) ∧
        ∀ L : List Bool → Bool, InNPA hh76Oracle L → InPA hh76Oracle L) ∧
      (Peano ⊬ relPeqNP hh76OracleDef) ∧
      (Peano ⊬ ∼relPeqNP hh76OracleDef) :=
  ⟨hh76Oracle_primrec, hh76Oracle_eq_bstar, hh76Oracle_collapsing,
    hh76_unprovable_pos, hh76_unprovable_neg⟩

end TwoSidedIndependence
end PNP.HH76TwoSidedOracleIndependence

import PNP.AbstractBehavioralSwitch
import PNP.SATCertificate
import PNP.SATQuestions
import PNP.KreiselNCI
import PNP.ArithmeticCircuitClosure
import PNP.ArithmeticPowerLaws
import PNP.BoundedTranslation
import PNP.ExistentialClockErasure

/-!
# Arithmetic `coNP` Certificates and Bounded-Round `KPT` Extraction vs. Unbounded `KreiselNCI` (`PNP.CoNPQuestionsAndKPT`)

This module develops a choice-free `PrenexBounded` Π₁ arithmetic formalization
of `NP = coNP` (`UNSAT ∈ NP`) alongside Krajíček–Pudlák–Takeuti (1991)
bounded-round Student–Teacher extraction and its contrast with unbounded search:

1. **`PrenexBounded` Π₁ `coNP` Certificate & Neutral Questions (`OrdinaryCoNP_Q1`–`Q4`)**:
   - Formalizes `coSatCert` for polynomially-bounded `BinaryMachine` `UNSAT`
     proof-system verifiers `w = (e, cw, kw, ct, kt)`: using
     `ArithmeticCircuitClosure.bitsHFS`, `concatWord`, and
     `Exp.exp (cw * (length x + 1)^kw)`, bounded witness search `hasWit` is
     `𝚺ᴬ₁`-functional in `𝗜𝚺₁`, so both Soundness and Polynomial Completeness
     normalize choice-freely via `ConstructivePrenex.collectPi1` into a literal
     `PrenexBounded` (Π₁⁰) certificate `coSatCert` (`coSatExists := ∃¹ coSatCert`).
   - Proves standard-model adequacy
     `coSatExists_nat_iff : coSatExists.Evalb (M := Nat) ![] ↔ SATCertificate.InNP (fun x => !SATCertificate.satWord x)`.
     `NP = coNP` remains an open mathematical problem and is neither assumed nor
     claimed unconditionally here.
   - Instantiates `AbstractBehavioralSwitch.SpecQ1`–`SpecQ4` (`OrdinaryCoNP_Q1`–`Q4`),
     deriving stability/provability bridges across `Peano`, `OpenHeyting`,
     `Heyting`, negative translation, and Kleene-slash realizability, plus
     `inP_satWord_implies_coSatExists` via the 1-state output-flipping wrapper
     `flipProgram`.
2. **Krajíček–Pudlák–Takeuti (`KPT`, 1991) Bounded Extraction vs. Unbounded `KreiselNCI`**:
   - Formalizes the adaptive `K`-round Student–Teacher game (`kptStudent`,
     axiom-free on algorithm and soundness) extracting a winning witness
     `(i*, tr)` with `tr.length < K` from `∃ i : Fin K, ∀ y : β, R x i y = true`
     against any adaptive Teacher `T`, together with the `≤ K`-element Herbrand
     cover `kpt_finite_cover_of_bounded_choice` and a choice-free `PrimrecAST`
     `OracleController` (`boundedKPTController` -> `FiniteCover.rectangle`).
   - Proves `kpt_unbounded_defeats_any_fixed_round_bound`: for every fixed
     round budget `B` and every deterministic adaptive `B`-round Student `S`,
     an explicit decidable relation satisfying `∃ w < B + 1, ∀ y, R w y = true`
     defeats `S` across all `B` rounds, isolating why `KPT` requires an
     *a-priori* `w < K` bound whereas unbounded `Peano ⊢ ∃ w ∀ y` triggers the
     `KreiselNCI` unbounded-horizon obstruction.
-/

namespace PNP.CoNPQuestionsAndKPT

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.StandardRoot PNP.LJPropositional PNP.BoundedTranslation
open PNP.ExistentialClockErasure PNP.AbstractBehavioralSwitch
open PNP.HeytingKleeneSlash PNP.ConstructivePrenex
open PNP.ArithmeticCoding PNP.WordNormalization PNP.HFSWordTable
open PNP.ArithmeticEvaluator PNP.ArithmeticCircuitClosure
open PNP.ReifiedPartrec PNP.ComputablePeanoProof

/-! ## Section 1: Arithmetic Bounded Witness Search & Choice-Free `PrenexBounded` `coSatCert` -/

section CandidatePacking

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Pack 5-tuple `(e, cw, kw, ct, kt)` for a candidate `coNP` proof-system verifier. -/
noncomputable def coPack (e cw kw ct kt : V) : V :=
  ⟪e, ⟪cw, ⟪kw, ⟪ct, kt⟫⟫⟫⟫

/-- Packs the 4 polynomial-bound parameters `(cw, kw, ct, kt)` into a single Cantor tuple. -/
noncomputable def coPackParams (cw kw ct kt : V) : V :=
  ⟪cw, ⟪kw, ⟪ct, kt⟫⟫⟫

/-- Extracts the verifier program code `e` from packed `coNP` certificate `w`. -/
noncomputable def coProg (w : V) : V := π₁ w
/-- Extracts the witness-length coefficient `cw` from packed `coNP` certificate `w`. -/
noncomputable def coWitCoeff (w : V) : V := π₁ (π₂ w)
/-- Extracts the witness-length exponent `kw` from packed `coNP` certificate `w`. -/
noncomputable def coWitExp (w : V) : V := π₁ (π₂ (π₂ w))
/-- Extracts the verifier-time coefficient `ct` from packed `coNP` certificate `w`. -/
noncomputable def coTimeCoeff (w : V) : V := π₁ (π₂ (π₂ (π₂ w)))
/-- Extracts the verifier-time exponent `kt` from packed `coNP` certificate `w`. -/
noncomputable def coTimeExp (w : V) : V := π₂ (π₂ (π₂ (π₂ w)))

/-- Projection law `coProg (coPack e cw kw ct kt) = e`. -/
@[simp] theorem coProg_coPack (e cw kw ct kt : V) : coProg (coPack e cw kw ct kt) = e := by
  simp [coProg, coPack]
/-- Projection law `coWitCoeff (coPack e cw kw ct kt) = cw`. -/
@[simp] theorem coWitCoeff_coPack (e cw kw ct kt : V) :
    coWitCoeff (coPack e cw kw ct kt) = cw := by simp [coWitCoeff, coPack]
/-- Projection law `coWitExp (coPack e cw kw ct kt) = kw`. -/
@[simp] theorem coWitExp_coPack (e cw kw ct kt : V) :
    coWitExp (coPack e cw kw ct kt) = kw := by simp [coWitExp, coPack]
/-- Projection law `coTimeCoeff (coPack e cw kw ct kt) = ct`. -/
@[simp] theorem coTimeCoeff_coPack (e cw kw ct kt : V) :
    coTimeCoeff (coPack e cw kw ct kt) = ct := by simp [coTimeCoeff, coPack]
/-- Projection law `coTimeExp (coPack e cw kw ct kt) = kt`. -/
@[simp] theorem coTimeExp_coPack (e cw kw ct kt : V) :
    coTimeExp (coPack e cw kw ct kt) = kt := by simp [coTimeExp, coPack]

/-- Eta law reconstructing `w` from its five projections via `coPack`. -/
@[simp] theorem coPack_projections (w : V) :
    coPack (coProg w) (coWitCoeff w) (coWitExp w) (coTimeCoeff w) (coTimeExp w) = w := by
  simp [coPack, coProg, coWitCoeff, coWitExp, coTimeCoeff, coTimeExp]

/-- `𝚺ᴬ₀` graph formula for `coProg`. -/
def coProgDef : 𝚺ᴬ₀.Semisentence 2 := pi₁Def
/-- `𝚺ᴬ₀` graph formula for `coWitCoeff`. -/
def coWitCoeffDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “c w. ∃ q <⁺ w, !pi₂Def q w ∧ !pi₁Def c q”
/-- `𝚺ᴬ₀` graph formula for `coWitExp`. -/
def coWitExpDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “k w. ∃ q₁ <⁺ w, ∃ q₂ <⁺ q₁, !pi₂Def q₁ w ∧ !pi₂Def q₂ q₁ ∧ !pi₁Def k q₂”
/-- `𝚺ᴬ₀` graph formula for `coTimeCoeff`. -/
def coTimeCoeffDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “c w. ∃ q₁ <⁺ w, ∃ q₂ <⁺ q₁, ∃ q₃ <⁺ q₂,
    !pi₂Def q₁ w ∧ !pi₂Def q₂ q₁ ∧ !pi₂Def q₃ q₂ ∧ !pi₁Def c q₃”
/-- `𝚺ᴬ₀` graph formula for `coTimeExp`. -/
def coTimeExpDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “k w. ∃ q₁ <⁺ w, ∃ q₂ <⁺ q₁, ∃ q₃ <⁺ q₂,
    !pi₂Def q₁ w ∧ !pi₂Def q₂ q₁ ∧ !pi₂Def q₃ q₂ ∧ !pi₂Def k q₃”
/-- `𝚺ᴬ₀` 6-ary graph formula for `coPack`. -/
def coPackDef : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “w e cw kw ct kt. ∃ q₁ <⁺ w, ∃ q₂ <⁺ q₁, ∃ q₃ <⁺ q₂,
    !pairDef q₃ ct kt ∧ !pairDef q₂ kw q₃ ∧ !pairDef q₁ cw q₂ ∧ !pairDef w e q₁”

/-- Semantic characterization of `coProgDef`. -/
@[simp] theorem coProgDef_eval (e w : V) : coProgDef.val.Evalb ![e, w] ↔ e = coProg w := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, coProgDef, Bounding.HierarchySymbol.Defined.iff,
    Fin.isValue, Matrix.cons_val_zero, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, coProg]

/-- Semantic characterization of `coWitCoeffDef`. -/
@[simp] theorem coWitCoeffDef_eval (c w : V) :
    coWitCoeffDef.val.Evalb ![c, w] ↔ c = coWitCoeff w := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, coWitCoeffDef, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, eval_bexsLTSucc', Semiterm.val_bvar,
    Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one, LogicalConnective.HomClass.map_and,
    Semiformula.eval_substs, Matrix.comp₂, Matrix.cons_val_zero, Matrix.cons_app_two,
    Bounding.HierarchySymbol.Defined.iff, Fin.succ_zero_eq_one, LogicalConnective.Prop.and_eq,
    ↓existsAndEq, pi₂_le_self, true_and, coWitCoeff]

/-- Semantic characterization of `coWitExpDef`. -/
@[simp] theorem coWitExpDef_eval (k w : V) :
    coWitExpDef.val.Evalb ![k, w] ↔ k = coWitExp w := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, coWitExpDef, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, eval_bexsLTSucc', Semiterm.val_bvar,
    Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs, Matrix.comp₂, Matrix.cons_app_three,
    Matrix.cons_app_two, Bounding.HierarchySymbol.Defined.iff, Fin.succ_zero_eq_one,
    LogicalConnective.Prop.and_eq, ↓existsAndEq, pi₂_le_self, true_and, coWitExp]

/-- Semantic characterization of `coTimeCoeffDef`. -/
@[simp] theorem coTimeCoeffDef_eval (c w : V) :
    coTimeCoeffDef.val.Evalb ![c, w] ↔ c = coTimeCoeff w := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, coTimeCoeffDef, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, eval_bexsLTSucc', Semiterm.val_bvar,
    Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs, Matrix.comp₂, Matrix.cons_app_two,
    Matrix.cons_app_four, Matrix.cons_app_three, Bounding.HierarchySymbol.Defined.iff,
    Fin.succ_zero_eq_one, LogicalConnective.Prop.and_eq, ↓existsAndEq, pi₂_le_self, true_and,
    coTimeCoeff]

/-- Semantic characterization of `coTimeExpDef`. -/
@[simp] theorem coTimeExpDef_eval (k w : V) :
    coTimeExpDef.val.Evalb ![k, w] ↔ k = coTimeExp w := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, coTimeExpDef, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, eval_bexsLTSucc', Semiterm.val_bvar,
    Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs, Matrix.comp₂, Matrix.cons_app_two,
    Matrix.cons_app_four, Matrix.cons_app_three, Bounding.HierarchySymbol.Defined.iff,
    Fin.succ_zero_eq_one, LogicalConnective.Prop.and_eq, ↓existsAndEq, pi₂_le_self, true_and,
    coTimeExp]

/-- Semantic characterization of `coPackDef`. -/
@[simp] theorem coPackDef_eval (w e cw kw ct kt : V) :
    coPackDef.val.Evalb ![w, e, cw, kw, ct, kt] ↔ w = coPack e cw kw ct kt := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, coPackDef, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, eval_bexsLTSucc', Semiterm.val_bvar,
    Matrix.cons_val_zero, LogicalConnective.HomClass.map_and, Semiformula.eval_substs, Matrix.comp₃,
    Matrix.cons_app_seven, Matrix.cons_app_six, Matrix.cons_app_five, Matrix.cons_app_four,
    Matrix.cons_app_three, Matrix.cons_app_two, Matrix.cons_val_one, Matrix.cons_app_eight,
    Fin.Fin1.eq_one, Matrix.cons_val_fin_one, Bounding.HierarchySymbol.Defined.iff,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, LogicalConnective.Prop.and_eq, ↓existsAndEq,
    true_and, le_pair_right, coPack, and_iff_right_iff_imp]
  rintro rfl
  simp only [le_pair_right]

instance coProg_defined : 𝚺ᴬ₀-Function₁[V] coProg via coProgDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact coProgDef_eval _ _
instance coWitCoeff_defined : 𝚺ᴬ₀-Function₁[V] coWitCoeff via coWitCoeffDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact coWitCoeffDef_eval _ _
instance coWitExp_defined : 𝚺ᴬ₀-Function₁[V] coWitExp via coWitExpDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact coWitExpDef_eval _ _
instance coTimeCoeff_defined : 𝚺ᴬ₀-Function₁[V] coTimeCoeff via coTimeCoeffDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact coTimeCoeffDef_eval _ _
instance coTimeExp_defined : 𝚺ᴬ₀-Function₁[V] coTimeExp via coTimeExpDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact coTimeExpDef_eval _ _

instance coProg_definable : 𝚺ᴬ₀-Function₁[V] coProg := coProg_defined.to_definable
instance coWitCoeff_definable : 𝚺ᴬ₀-Function₁[V] coWitCoeff := coWitCoeff_defined.to_definable
instance coWitExp_definable : 𝚺ᴬ₀-Function₁[V] coWitExp := coWitExp_defined.to_definable
instance coTimeCoeff_definable : 𝚺ᴬ₀-Function₁[V] coTimeCoeff := coTimeCoeff_defined.to_definable
instance coTimeExp_definable : 𝚺ᴬ₀-Function₁[V] coTimeExp := coTimeExp_defined.to_definable

/-- Polynomial witness-length bound `cw * (length x + 1) ^ kw` decoded from `w`. -/
noncomputable def coWitLen (w x : V) : V :=
  coWitCoeff w * power (WordNormalization.length x + 1) (coWitExp w)

/-- Polynomial verifier-runtime bound `ct * (length x + 1) ^ kt` decoded from `w`. -/
noncomputable def coTimeBudget (w x : V) : V :=
  coTimeCoeff w * power (WordNormalization.length x + 1) (coTimeExp w)

/-- `𝚺ᴬ₁` graph formula for `coWitLen`. -/
def coWitLenDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “bw w x. ∃ c k l p, !coWitCoeffDef.val c w ∧ !coWitExpDef.val k w ∧
    !WordNormalization.lengthDef.val l x ∧ !powerDef.val p k (l + 1) ∧ bw = c * p”

/-- `𝚺ᴬ₁` graph formula for `coTimeBudget`. -/
def coTimeBudgetDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “bt w x. ∃ c k l p, !coTimeCoeffDef.val c w ∧ !coTimeExpDef.val k w ∧
    !WordNormalization.lengthDef.val l x ∧ !powerDef.val p k (l + 1) ∧ bt = c * p”

/-- Semantic characterization of `coWitLenDef`. -/
@[simp] theorem coWitLenDef_eval (bw w x : V) :
    coWitLenDef.val.Evalb ![bw, w, x] ↔ bw = coWitLen w x := by
  simp [coWitLenDef, coWitLen]

/-- Semantic characterization of `coTimeBudgetDef`. -/
@[simp] theorem coTimeBudgetDef_eval (bt w x : V) :
    coTimeBudgetDef.val.Evalb ![bt, w, x] ↔ bt = coTimeBudget w x := by
  simp [coTimeBudgetDef, coTimeBudget]

instance coWitLen_defined : 𝚺ᴬ₁-Function₂[V] coWitLen via coWitLenDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact coWitLenDef_eval _ _ _
instance coTimeBudget_defined : 𝚺ᴬ₁-Function₂[V] coTimeBudget via coTimeBudgetDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact coTimeBudgetDef_eval _ _ _

instance coWitLen_definable : 𝚺ᴬ₁-Function₂[V] coWitLen := coWitLen_defined.to_definable
instance coTimeBudget_definable : 𝚺ᴬ₁-Function₂[V] coTimeBudget := coTimeBudget_defined.to_definable

/-- `coWitLen w` is invariant under word normalization `norm x`. -/
@[simp] theorem coWitLen_norm (w x : V) : coWitLen w (norm x) = coWitLen w x := by
  simp [coWitLen, WordNormalization.length]

/-- `coTimeBudget w` is invariant under word normalization `norm x`. -/
@[simp] theorem coTimeBudget_norm (w x : V) :
    coTimeBudget w (norm x) = coTimeBudget w x := by
  simp [coTimeBudget, WordNormalization.length]

/-- Bounded primitive-recursive witness search up to `m` over `j ↦ bitsHFS (coWitLen w x) j`:
returns `1` iff some `j < m` satisfies
`evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j)) (coTimeBudget w x) = 2`,
and `0` otherwise. -/
def witSearchBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z w x. z = 0”
  succ := .mkSigma “u z j w x.
    (z = 1 ∧ u = 1) ∨
    (z ≠ 1 ∧ ∃ e bw bt y c ev, !coProgDef.val e w ∧ !coWitLenDef.val bw w x ∧
      !coTimeBudgetDef.val bt w x ∧ !bitsHFSDef.val y bw j ∧ !concatWordDef.val c x y ∧
      !evaluateDef.val ev e c bt ∧ ((ev = 2 ∧ u = 1) ∨ (ev ≠ 2 ∧ u = 0)))”

open scoped Classical in
/-- Single primitive-recursion step for `witSearch`: latches at `1` once witness index `j` is accepted by `coProg w`. -/
noncomputable def witStep (w x j z : V) : V :=
  if z = 1 then 1
  else if evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j)) (coTimeBudget w x) = 2
    then 1 else 0

/-- `PR.Construction` realizing `witSearchBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def witSearchConstruction : PR.Construction V witSearchBlueprint where
  zero := fun _ => 0
  succ := fun p j z => witStep (p 0) (p 1) j z
  zero_defined := .mk fun _ => by simp [witSearchBlueprint]
  succ_defined := .mk fun v => by
    classical
    have hmain : witSearchBlueprint.succ.val.Evalb v ↔
        (v 1 = 1 ∧ v 0 = 1) ∨
        (v 1 ≠ 1 ∧ ((evaluate (coProg (v 3))
          (concatWord (v 4) (bitsHFS (coWitLen (v 3) (v 4)) (v 2)))
          (coTimeBudget (v 3) (v 4)) = 2 ∧ v 0 = 1) ∨
          (evaluate (coProg (v 3))
          (concatWord (v 4) (bitsHFS (coWitLen (v 3) (v 4)) (v 2)))
          (coTimeBudget (v 3) (v 4)) ≠ 2 ∧ v 0 = 0))) := by
      simp [witSearchBlueprint]
    rw [hmain]; unfold witStep
    by_cases hz : v 1 = 1
    · simp [hz]
    · by_cases hev : evaluate (coProg (v 3))
          (concatWord (v 4) (bitsHFS (coWitLen (v 3) (v 4)) (v 2)))
          (coTimeBudget (v 3) (v 4)) = 2 <;>
        simp [hz, hev]

/-- Bounded witness-search indicator over `j < m` returning `1` iff some `j < m` is accepted. -/
noncomputable def witSearch (w x m : V) : V :=
  witSearchConstruction.result ![w, x] m

/-- `𝚺ᴬ₁` graph formula for `fun m w x => witSearch w x m`. -/
def witSearchDef : 𝚺ᴬ₁.Semisentence 4 := witSearchBlueprint.resultDef

instance witSearch_defined :
    𝚺ᴬ₁-Function₃[V] (fun m w x => witSearch w x m) via witSearchDef :=
  .mk fun _ => by simp [witSearchDef, witSearchConstruction.result_defined_iff]; rfl

/-- Argument-reordered `𝚺ᴬ₁` graph formula for `witSearch` (`(out, w, x, m)`). -/
def witSearchOrderedDef : 𝚺ᴬ₁.Semisentence 4 :=
  witSearchDef.rew (Rew.subst ![#0, #3, #1, #2])

instance witSearch_ordered_defined :
    𝚺ᴬ₁-Function₃[V] witSearch via witSearchOrderedDef :=
  .mk fun _ => by simp [witSearchOrderedDef]

instance witSearch_ordered_definable :
    𝚺ᴬ₁-Function₃[V] witSearch := witSearch_ordered_defined.to_definable

/-- Base case `witSearch w x 0 = 0`. -/
@[simp] theorem witSearch_zero (w x : V) : witSearch w x 0 = 0 := by
  simp [witSearch, witSearchConstruction]

/-- Step law `witSearch w x (m + 1) = witStep w x m (witSearch w x m)`. -/
@[simp] theorem witSearch_succ (w x m : V) :
    witSearch w x (m + 1) = witStep w x m (witSearch w x m) := by
  simp [witSearch, witSearchConstruction]

private theorem witSearch_spec (w x m : V) :
    (witSearch w x m = 0 ∧
      ∀ j < m, evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j)) (coTimeBudget w x) ≠ 2) ∨
    (witSearch w x m = 1 ∧
      ∃ j < m, evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j)) (coTimeBudget w x) = 2) := by
  induction m using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    exact Or.inl ⟨witSearch_zero w x, fun j hj =>
      False.elim ((not_lt_of_ge (Arithmetic.zero_le j)) hj)⟩
  case succ m ih =>
    rw [witSearch_succ, witStep]
    rcases ih with ⟨hm0, hall⟩ | ⟨hm1, j, hj, hev⟩
    · rw [hm0]
      by_cases hev : evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) m))
          (coTimeBudget w x) = 2
      · exact Or.inr ⟨by simp only [zero_ne_one, ↓reduceIte, hev], m, lt_add_one m, hev⟩
      · refine Or.inl ⟨by simp only [zero_ne_one, ↓reduceIte, hev], fun j hj => ?_⟩
        rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hj) with hlt | rfl
        · exact hall j hlt
        · exact hev
    · exact Or.inr ⟨by simp only [hm1, ↓reduceIte], j, lt_trans hj (lt_add_one m), hev⟩

/-- `witSearch w x m` takes only Boolean values `0` or `1`. -/
theorem witSearch_binary (w x m : V) :
    witSearch w x m = 0 ∨ witSearch w x m = 1 :=
  (witSearch_spec w x m).imp And.left And.left

end CandidatePacking

section HasWitAndCert

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `witSearch w x m = 1` iff some `j < m` produces an accepting witness for `coProg w` on `x`. -/
theorem witSearch_eq_one_iff (w x m : V) :
    witSearch w x m = 1 ↔
      ∃ j < m,
        evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j)) (coTimeBudget w x) = 2 := by
  rcases witSearch_spec w x m with ⟨h0, hall⟩ | ⟨h1, hex⟩
  · exact ⟨fun h1 => False.elim (zero_ne_one (h0.symm.trans h1)),
      fun ⟨j, hj, hev⟩ => False.elim (hall j hj hev)⟩
  · exact ⟨fun _ => hex, fun _ => h1⟩

/-- `witSearch w x m = 0` iff no `j < m` produces an accepting witness for `coProg w` on `x`. -/
theorem witSearch_eq_zero_iff (w x m : V) :
    witSearch w x m = 0 ↔
      ∀ j < m,
        evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j)) (coTimeBudget w x) ≠ 2 := by
  rcases witSearch_spec w x m with ⟨h0, hall⟩ | ⟨h1, ⟨j, hj, hev⟩⟩
  · exact ⟨fun _ => hall, fun _ => h0⟩
  · exact ⟨fun h0 => False.elim (zero_ne_one (h0.symm.trans h1)),
      fun hall => False.elim (hall j hj hev)⟩

/-- Decidable bounded search `hasWit w x ∈ {0, 1}` for whether candidate verifier `w` accepts
some witness `bitsHFS (coWitLen w x) j` (`j < Exp.exp (coWitLen w x)`) within `coTimeBudget w x`. -/
noncomputable def hasWit (w x : V) : V :=
  witSearch w x (Exp.exp (coWitLen w x))

/-- `𝚺ᴬ₁` graph formula for `hasWit`. -/
def hasWitDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z w x. ∃ bw bx, !coWitLenDef.val bw w x ∧ !expDef bx bw ∧ !witSearchOrderedDef.val z w x bx”

/-- Semantic characterization of `hasWitDef` as `z = hasWit w x`. -/
@[simp] theorem hasWitDef_eval (z w x : V) :
    hasWitDef.val.Evalb ![z, w, x] ↔ z = hasWit w x := by
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, hasWitDef, Fin.isValue,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs, Matrix.comp₃, Semiterm.val_bvar,
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_app_three, Matrix.cons_app_two,
    Matrix.cons_app_four, Fin.Fin1.eq_one, Matrix.cons_val_fin_one,
    Bounding.HierarchySymbol.Defined.iff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.comp₂,
    Matrix.comp₄, Fin.succ_two_eq_three, LogicalConnective.Prop.and_eq, exists_and_left,
    ↓existsAndEq, true_and, exists_eq_left, hasWit]

instance hasWit_defined : 𝚺ᴬ₁-Function₂[V] hasWit via hasWitDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact hasWitDef_eval _ _ _
instance hasWit_definable : 𝚺ᴬ₁-Function₂[V] hasWit := hasWit_defined.to_definable

/-- `hasWit w x` takes only values `0` or `1`. -/
theorem hasWit_binary (w x : V) : hasWit w x = 0 ∨ hasWit w x = 1 :=
  witSearch_binary _ _ _

/-- `hasWit w x = 1` iff some `j < Exp.exp (coWitLen w x)` is accepted by `coProg w` within `coTimeBudget w x`. -/
theorem hasWit_eq_one_iff (w x : V) :
    hasWit w x = 1 ↔
      ∃ j < Exp.exp (coWitLen w x),
        evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j)) (coTimeBudget w x) = 2 :=
  witSearch_eq_one_iff _ _ _

/-- `hasWit w x = 0` iff no `j < Exp.exp (coWitLen w x)` is accepted by `coProg w` within `coTimeBudget w x`. -/
theorem hasWit_eq_zero_iff (w x : V) :
    hasWit w x = 0 ↔
      ∀ j < Exp.exp (coWitLen w x),
        evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j)) (coTimeBudget w x) ≠ 2 :=
  witSearch_eq_zero_iff _ _ _

/-- `concatWord` ignores non-word noise on its left operand (`concatWord (norm u) v = concatWord u v`). -/
theorem concatWord_norm_left (u v : V) : concatWord (norm u) v = concatWord u v := by
  simp [concatWord]

/-- `hasWit w` is invariant under word normalization `norm x`. -/
theorem hasWit_norm (w x : V) : hasWit w (norm x) = hasWit w x := by
  rcases hasWit_binary w x with h0 | h1
  · rw [h0]
    refine (hasWit_eq_zero_iff w (norm x)).mpr fun j hj => ?_
    rw [coWitLen_norm, coTimeBudget_norm, concatWord_norm_left]
    exact (hasWit_eq_zero_iff w x).mp h0 j (coWitLen_norm w x ▸ hj)
  · rw [h1]
    refine (hasWit_eq_one_iff w (norm x)).mpr ?_
    obtain ⟨j, hj, hev⟩ := (hasWit_eq_one_iff w x).mp h1
    exact ⟨j, (coWitLen_norm w x).symm ▸ hj, by
      rw [coWitLen_norm, coTimeBudget_norm, concatWord_norm_left]; exact hev⟩

end HasWitAndCert

/-- Choice-free `𝚷ᴬ₁` specification that `w` encodes a sound and complete polynomial-bounded
`BinaryMachine` `UNSAT` (`coSat`) proof-system verifier. -/
def coSatPi : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x z, ¬!hasWitDef.val z w x ∨
    ((z = 1 ∧ ¬!SATCertificate.satWordPos.val x) ∨
     (z = 0 ∧ ¬!SATCertificate.satWordNeg.val x))”

/-- Choice-free `Bounded` inner matrix obtained via `ConstructivePrenex.collectPi1`. -/
def coSatBoundedMatrix : ArithmeticSemisentence 2 :=
  collectPi1 coSatPi.val

/-- Choice-free `PrenexBounded` (Π₁⁰) arithmetic certificate for `NP = coNP` (`UNSAT ∈ NP`). -/
def coSatCert : ArithmeticSemisentence 1 :=
  ∀¹ coSatBoundedMatrix

/-- Choice-free existential arithmetic statement `∃¹ coSatCert` ("`UNSAT ∈ NP` / `coNP` has a
polynomially-bounded Cook–Reckhow proof system"). -/
def coSatExists : ArithmeticSentence :=
  ∃¹ coSatCert

/-- `coSatBoundedMatrix` is syntactically `Bounded`. -/
theorem coSatBoundedMatrix_supported : Bounded coSatBoundedMatrix :=
  collectPi1_bounded coSatPi.pi_prop

/-- `coSatCert` is syntactically `PrenexBounded` (`Π₁⁰`) in `𝗜𝚺₁`,
constructed choice-freely via `ConstructivePrenex.collectPi1`. -/
theorem coSatCert_supported : PrenexBounded coSatCert :=
  collectPi1_prenexBounded coSatPi.pi_prop

/-- `coSatCert` lies in `Foundation`'s `𝚷ᴬ₁` hierarchy. -/
theorem coSatCert_pi1 : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 coSatCert :=
  prenexBounded_is_pi1 coSatCert_supported

/-- `𝗜𝚺₁` proves `∀ w, coSatPi w ↔ coSatCert w`. -/
theorem isigma1_coSatCert_equiv : 𝗜𝚺₁ ⊢ ∀¹ (coSatPi.val 🡘 coSatCert) :=
  collectPi1_provable_iSigma1 coSatPi.pi_prop

/-- `Peano` proves `∀ w, coSatPi w ↔ coSatCert w`. -/
theorem pa_coSatCert_equiv : Peano ⊢ ∀¹ (coSatPi.val 🡘 coSatCert) :=
  Entailment.WeakerThan.pbl isigma1_coSatCert_equiv

/-- `Peano` proves `(∃¹ coSatPi) ↔ coSatExists`. -/
theorem pa_coSatExists_equiv : Peano ⊢ (∃¹ coSatPi.val) 🡘 coSatExists := by
  apply complete.{0} Peano _; intro M _ _
  have he := Theory.Proof.sound pa_coSatCert_equiv (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, coSatExists] at he ⊢
  exact exists_congr he

/-- Semantic characterization of `coSatPi` in any `𝗜𝚺₁` model `M`. -/
theorem coSatPi_eval_iff {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (w : M) :
    coSatPi.val.Evalb ![w] ↔
      ∀ x : M, (¬SATCertificate.satWordDef.Evalb ![x] ↔
        ∃ j < Exp.exp (coWitLen w x),
          evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j))
            (coTimeBudget w x) = 2) := by
  have hpi : coSatPi.val.Evalb ![w] ↔
      ∀ x : M, (hasWit w x = 1 ∧ ¬SATCertificate.satWordDef.Evalb ![x]) ∨
        (hasWit w x = 0 ∧ SATCertificate.satWordDef.Evalb ![x]) := by
    simp [coSatPi, Semiformula.eval_substs, Matrix.fun_eq_vec_three, or_iff_not_imp_left,
      SATCertificate.satWordDef, SATCertificate.satWordNeg_eval, Semiformula.Evalb]
  rw [hpi]
  refine forall_congr' fun x => ?_
  rw [← hasWit_eq_one_iff w x]
  constructor
  · intro h
    rcases h with ⟨h1, hns⟩ | ⟨h0, hs⟩
    · exact ⟨fun _ => h1, fun _ => hns⟩
    · exact ⟨fun hns => False.elim (hns hs), fun h1 => False.elim (zero_ne_one (h0.symm.trans h1))⟩
  · intro hiff
    rcases hasWit_binary w x with h0 | h1
    · refine Or.inr ⟨h0, ?_⟩
      by_contra hns
      exact zero_ne_one (h0.symm.trans (hiff.mp hns))
    · exact Or.inl ⟨h1, hiff.mpr h1⟩

/-- Semantic characterization of `coSatCert` in any `𝗜𝚺₁` model `M`. -/
theorem coSatCert_eval_iff {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (w : M) :
    coSatCert.Evalb ![w] ↔
      ∀ x : M, (¬SATCertificate.satWordDef.Evalb ![x] ↔
        ∃ j < Exp.exp (coWitLen w x),
          evaluate (coProg w) (concatWord x (bitsHFS (coWitLen w x) j))
            (coTimeBudget w x) = 2) := by
  have he := Theory.Proof.sound isigma1_coSatCert_equiv (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  simp [models_iff] at he
  exact (he w).symm.trans (coSatPi_eval_iff w)

/-- Standard-model (`Nat`) program-index form for `coSatCert`. -/
def coIndex (e cw kw ct kt : Nat) : Nat :=
  Nat.pair e (Nat.pair cw (Nat.pair kw (Nat.pair ct kt)))

/-- On `Nat`, `coPack` agrees identically with `coIndex`. -/
theorem coPack_nat (e cw kw ct kt : Nat) : coPack e cw kw ct kt = coIndex e cw kw ct kt := by
  simp only [coPack, coIndex, nat_pair_eq]

private theorem evaluate_encodeWord_eq_two_iff (p : BinaryMachine.Program)
    (xs : BinaryMachine.Word) (t : Nat) :
    evaluate (V := Nat) (Encodable.encode p) (encodeWord (V := Nat) xs : Nat) t = 2 ↔
      BinaryMachine.evaluate p xs t = some true := by
  rw [ArithmeticCorrespondence.evaluate_encodeWord p xs t]
  have h2 : (2 : Nat) = Encodable.encode (some true : Option Bool) :=
    outputTag_eq_encode (some true)
  rw [h2]
  exact Encodable.encode_injective.eq_iff

private theorem encode_coProg_decode (e : Nat) :
    Encodable.encode (BinaryMachine.decodeProgram e) = e :=
  ArithmeticCorrespondence.encode_decodeProgram e

private theorem word_of_bitsHFS_nat (n j : Nat) :
    ∃ ws : BinaryMachine.Word,
      ws.length = n ∧ encodeWord (V := Nat) ws = bitsHFS (V := Nat) n j := by
  let u : Nat := bitsHFS (V := Nat) n j
  have hu : WordNormalization.Word u := bitsHFS_word (V := Nat) n j
  let ws : BinaryMachine.Word := wordUnrank (wordRankHFS (V := Nat) u)
  have henc : encodeWord (V := Nat) ws = u := by
    have h1 := wordUnrankHFS_nat (wordRankHFS (V := Nat) u)
    rw [encodeWordNat_eq] at h1
    have h2 : wordUnrankHFS (wordRankHFS (V := Nat) u) = norm (V := Nat) u :=
      wordUnrankHFS_wordRankHFS (V := Nat) u
    rw [norm_of_word hu] at h2
    exact h1.symm.trans h2
  refine ⟨ws, ?_, henc⟩
  have hl := encodeWord_length (V := Nat) ws
  rw [henc, bitsHFS_lh] at hl
  exact (by simpa using hl.symm)

private theorem concatWord_encodeWord_nat (xs ws : BinaryMachine.Word) :
    concatWord (V := Nat) (encodeWord (V := Nat) xs) (encodeWord (V := Nat) ws) =
      encodeWord (V := Nat) (xs ++ ws) := by
  simpa [encodeWordNat_eq] using concatWord_encodeWordNat xs ws

private theorem nat_witSearch_eval_iff (e n t : Nat) (xs : BinaryMachine.Word) :
    (∃ j < (Exp.exp n : Nat),
      evaluate (V := Nat) e
        (concatWord (V := Nat) (encodeWord (V := Nat) xs) (bitsHFS (V := Nat) n j)) t = 2) ↔
    (∃ ws : BinaryMachine.Word,
      ws.length = n ∧ BinaryMachine.evaluate (BinaryMachine.decodeProgram e) (xs ++ ws) t = some true) := by
  constructor
  · rintro ⟨j, _, hev⟩
    obtain ⟨ws, hws_len, hws_enc⟩ := word_of_bitsHFS_nat n j
    refine ⟨ws, hws_len, ?_⟩
    rw [← hws_enc, concatWord_encodeWord_nat, ← encode_coProg_decode e] at hev
    exact (evaluate_encodeWord_eq_two_iff _ (xs ++ ws) _).mp hev
  · rintro ⟨ws, hws_len, hev⟩
    have hwu : WordNormalization.Word (encodeWord (V := Nat) ws) := encodeWord_word ws
    let j : Nat := ofBitsHFS (V := Nat) (encodeWord (V := Nat) ws)
    have hl : lh (V := Nat) (encodeWord (V := Nat) ws) = n := by
      simpa [hws_len] using encodeWord_length (V := Nat) ws
    have hj_lt : j < (Exp.exp n : Nat) := by
      simpa only [j, hl] using ofBitsHFS_lt_exp (V := Nat) (encodeWord (V := Nat) ws)
    have hbits : bitsHFS (V := Nat) n j = encodeWord (V := Nat) ws := by
      simpa only [j, hl] using bitsHFS_ofBitsHFS hwu
    refine ⟨j, hj_lt, ?_⟩
    rw [hbits, concatWord_encodeWord_nat, ← encode_coProg_decode e]
    exact (evaluate_encodeWord_eq_two_iff _ (xs ++ ws) _).mpr hev

/-- Standard-model (`Nat`) characterization of `coSatCert` as an exact `BinaryMachine` `UNSAT` verifier with polynomial witness length and runtime. -/
theorem coSatCert_nat_iff (w : Nat) :
    coSatCert.Evalb (M := Nat) ![w] ↔
      ∀ xs : BinaryMachine.Word,
        (!SATCertificate.satWord xs) = true ↔
          ∃ ws : BinaryMachine.Word,
            ws.length = coWitCoeff w * (xs.length + 1) ^ coWitExp w ∧
            BinaryMachine.evaluate (BinaryMachine.decodeProgram (coProg w)) (xs ++ ws)
              (coTimeCoeff w * (xs.length + 1) ^ coTimeExp w) = some true := by
  rw [coSatCert_eval_iff (M := Nat) w]
  constructor
  · intro h xs
    have hx := h (encodeWord (V := Nat) xs)
    have hsat : (!SATCertificate.satWord xs) = true ↔
        ¬SATCertificate.satWordDef.Evalb (M := Nat) ![encodeWord (V := Nat) xs] := by
      rw [SATCertificate.satWordDef_encodeWord]
      cases SATCertificate.satWord xs <;> simp
    have hlen_x : WordNormalization.length (V := Nat) (encodeWord (V := Nat) xs) = xs.length := by
      simp
    have hbw : coWitLen (V := Nat) w (encodeWord (V := Nat) xs) =
        coWitCoeff w * (xs.length + 1) ^ coWitExp w := by
      simp [coWitLen, hlen_x, power_nat]
    have hbt : coTimeBudget (V := Nat) w (encodeWord (V := Nat) xs) =
        coTimeCoeff w * (xs.length + 1) ^ coTimeExp w := by
      simp [coTimeBudget, hlen_x, power_nat]
    rw [hsat, hx, hbw, hbt]
    exact nat_witSearch_eval_iff (coProg w) _ _ xs
  · intro h m
    set xs := wordUnrank (wordRankHFS (V := Nat) m)
    have hm : norm (V := Nat) m = encodeWord (V := Nat) xs :=
      SATCertificate.norm_nat_eq_encodeWord m
    have hsat : ¬SATCertificate.satWordDef.Evalb (M := Nat) ![m] ↔
        (!SATCertificate.satWord xs) = true := by
      rw [SATCertificate.satWordDef_nat m]
      cases SATCertificate.satWord xs <;> simp
    have hbw : coWitLen (V := Nat) w m = coWitCoeff w * (xs.length + 1) ^ coWitExp w := by
      rw [← coWitLen_norm w m, hm]; simp [coWitLen, power_nat]
    have hbt : coTimeBudget (V := Nat) w m = coTimeCoeff w * (xs.length + 1) ^ coTimeExp w := by
      rw [← coTimeBudget_norm w m, hm]; simp [coTimeBudget, power_nat]
    have hcat_norm : ∀ y : Nat, concatWord (V := Nat) m y =
        concatWord (V := Nat) (encodeWord (V := Nat) xs) y := fun y => by
      rw [← concatWord_norm_left m y, hm]
    rw [hsat, hbw, hbt, h xs]
    simp_rw [hcat_norm]
    exact (nat_witSearch_eval_iff (coProg w) _ _ xs).symm

/-- **Standard-Model Correspondence for `coSatExists`:** `coSatExists` holds
in `Nat` iff `!satWord ∈ NP` (`NP = coNP`, kept open and unassumed). -/
theorem coSatExists_nat_iff :
    coSatExists.Evalb (M := Nat) ![] ↔
      SATCertificate.InNP (fun x => !SATCertificate.satWord x) := by
  simp only [coSatExists, Semiformula.Evalb, Semiformula.eval_ex]
  have hconv (w : Nat) : coSatCert.Eval ![w] Empty.elim ↔ coSatCert.Evalb (M := Nat) ![w] := Iff.rfl
  simp only [hconv, coSatCert_nat_iff, SATCertificate.InNP]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨BinaryMachine.decodeProgram (coProg w), coWitCoeff w, coWitExp w,
      coTimeCoeff w, coTimeExp w, hw⟩
  · rintro ⟨p, cw, kw, ct, kt, hp⟩
    refine ⟨coIndex (Encodable.encode p) cw kw ct kt, fun xs => ?_⟩
    have hw := coPack_nat (Encodable.encode p) cw kw ct kt
    simp only [← hw, coProg_coPack, coWitCoeff_coPack, coWitExp_coPack,
      coTimeCoeff_coPack, coTimeExp_coPack, BinaryMachine.decodeProgram_encode]
    exact hp xs

/-! ## Section 2: Neutral `OrdinaryCoNP_Q1`–`Q4`, Stability Bridges, Kleene Slash & `InP → coNP` -/

/-- Unbounded Cook–Reckhow `UNSAT` verifier correctness (soundness & completeness at some
witness length and some budget, independent of polynomial bounds). -/
def coSatCorrect : ArithmeticSemisentence 1 :=
  “e. ∀ x, ¬!SATCertificate.satWordPos.val x ↔
    ∃ y t, !WordNormalization.wordDef.val y ∧
      ∃ c, !concatWordDef.val c x y ∧ !evaluateDef.val 2 e c t”

/-- Polynomial witness-length and verifier-runtime completeness relative to `e`. -/
def coSatPoly : ArithmeticSemisentence 1 :=
  “e. ∃ cw kw ct kt, ∀ x,
    (∃ y t, !WordNormalization.wordDef.val y ∧
      ∃ c, !concatWordDef.val c x y ∧ !evaluateDef.val 2 e c t) →
    ∃ w, !coPackDef.val w e cw kw ct kt ∧ !hasWitDef.val 1 w x”

attribute [irreducible] coSatPi coSatBoundedMatrix coSatCert

/-- Existential-bounds wrapper asserting there exist `(cw, kw, ct, kt)` making `coPack e cw kw ct kt` satisfy `coSatCert`. -/
def coSatPackWitness : ArithmeticSemisentence 1 :=
  “e. ∃ cw kw ct kt w, !coPackDef.val w e cw kw ct kt ∧ !coSatCert w”

@[simp] private theorem coSatPackWitness_eval {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e : M) :
    coSatPackWitness.Evalb ![e] ↔
      ∃ cw kw ct kt : M, coSatCert.Evalb ![coPack e cw kw ct kt] := by
  simp only [coSatPackWitness, Semiformula.Evalb, Semiformula.eval_ex,
    Semiformula.eval_substs, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
  have h1 (w kt ct kw cw : M) :
      (Semiterm.val ![w, kt, ct, kw, cw, e] Empty.elim ∘
        ![(#0 : Semiterm ℒₒᵣ Empty 6)]) = ![w] := by
    funext j; match j with | ⟨0, _⟩ => rfl
  have h6 (w kt ct kw cw : M) :
      (Semiterm.val ![w, kt, ct, kw, cw, e] Empty.elim ∘
        ![(#0 : Semiterm ℒₒᵣ Empty 6), #5, #4, #3, #2, #1]) = ![w, e, cw, kw, ct, kt] := by
    funext j
    match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  simp_rw [h6, h1, coPackDef_eval]
  exact ⟨fun ⟨cw, kw, ct, kt, _, rfl, hc⟩ => ⟨cw, kw, ct, kt, hc⟩,
    fun ⟨cw, kw, ct, kt, hc⟩ => ⟨cw, kw, ct, kt, _, rfl, hc⟩⟩

/-- Parametric 2-parameter matrix (`pt = ⟪ct, kt⟫`, `pw = ⟪cw, kw⟫`) for `coSatPsi`. -/
def coSatPsiPi : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “pt pw e. ∀ cw kw ct kt p₁ p₂ p₃ w,
    ¬!pi₁Def.val cw pw ∨ ¬!pi₂Def.val kw pw ∨
    ¬!pi₁Def.val ct pt ∨ ¬!pi₂Def.val kt pt ∨
    ¬!pairDef.val p₁ ct kt ∨ ¬!pairDef.val p₂ kw p₁ ∨
    ¬!pairDef.val p₃ cw p₂ ∨ ¬!pairDef.val w e p₃ ∨
    !coSatPi.val w”

/-- `PrenexBounded` 3-ary matrix `∀¹ (collectPi1 coSatPsiPi)` for `coSatPsi`. -/
def coSatPsiMatrix : ArithmeticSemisentence 3 :=
  ∀¹ (collectPi1 coSatPsiPi.val)

/-- Existential-clock `rawCert coSatPsiMatrix` asserting program `e` admits polynomial witness and runtime bounds for `UNSAT`. -/
def coSatPsi : ArithmeticSemisentence 1 :=
  rawCert coSatPsiMatrix

/-- `coSatPsiMatrix` satisfies `PrenexBounded`. -/
theorem coSatPsiMatrix_supported : PrenexBounded coSatPsiMatrix :=
  collectPi1_prenexBounded coSatPsiPi.pi_prop

/-- `𝗜𝚺₁` proves `∀ e, coSatPackWitness e ↔ coSatPsi e`. -/
theorem isigma1_coSatPsi_equiv :
    𝗜𝚺₁ ⊢ ∀¹ (coSatPackWitness 🡘 coSatPsi) := by
  have hp : 𝗜𝚺₁ ⊢ ∀¹* (coSatPsiPi.val 🡘 coSatPsiMatrix) :=
    collectPi1_provable_iSigma1 coSatPsiPi.pi_prop
  have hc := isigma1_coSatCert_equiv
  apply complete.{0} 𝗜𝚺₁ _; intro M _ _
  have hs := Theory.Proof.sound hp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  have hce := Theory.Proof.sound hc (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq, Nat.reduceAdd, Semiformula.eval_all, Nat.succ_eq_add_one,
    coSatPsi, rawCert, coSatPackWitness_eval, Semiformula.eval_ex] at hs hce ⊢
  intro e
  have hs' (pt pw : M) : coSatPsiPi.val.Evalb ![pt, pw, e] ↔ coSatPsiMatrix.Evalb ![pt, pw, e] :=
    hs ![pt, pw, e]
  have hpi_iff (pt pw : M) : coSatPsiPi.val.Evalb ![pt, pw, e] ↔
      coSatCert.Evalb ![coPack e (π₁ pw) (π₂ pw) (π₁ pt) (π₂ pt)] := by
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, coSatPsiPi, Fin.isValue,
      Bounding.HierarchySymbol.Semiformula.val_mkPi, Semiformula.eval_all,
      LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
      Semiformula.eval_substs, Matrix.comp₂, Semiterm.val_bvar, Matrix.cons_app_seven,
      Matrix.cons_app_six, Matrix.cons_app_five, Matrix.cons_app_four, Matrix.cons_app_three,
      Matrix.cons_app_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Bootstrapping.Language.TermRec.Construction.cons_app_9, Matrix.cons_app_eight,
      Bounding.HierarchySymbol.Defined.iff, Fin.Fin1.eq_one, Fin.succ_zero_eq_one,
      Matrix.cons_val_fin_one, LogicalConnective.Prop.neg_eq, Matrix.comp₃, Fin.succ_one_eq_two,
      Bootstrapping.Language.TermRec.Construction.cons_app_10, Matrix.comp₁, hce,
      LogicalConnective.Prop.or_eq, or_iff_not_imp_left, Decidable.not_not]
    constructor
    · intro h
      exact h (π₁ pw) (π₂ pw) (π₁ pt) (π₂ pt) ⟪π₁ pt, π₂ pt⟫ ⟪π₂ pw, ⟪π₁ pt, π₂ pt⟫⟫
        ⟪π₁ pw, ⟪π₂ pw, ⟪π₁ pt, π₂ pt⟫⟫⟫ ⟪e, ⟪π₁ pw, ⟪π₂ pw, ⟪π₁ pt, π₂ pt⟫⟫⟫⟫
        rfl rfl rfl rfl rfl rfl rfl rfl
    · intro h cw kw ct kt p1 p2 p3 w h1 h2 h3 h4 h5 h6 h7 h8
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8
      exact h
  constructor
  · rintro ⟨cw, kw, ct, kt, hw⟩
    refine ⟨⟪cw, kw⟫, ⟪ct, kt⟫, (hs' ⟪ct, kt⟫ ⟪cw, kw⟫).mp ?_⟩
    rw [hpi_iff]
    simpa only [pi₁_pair, pi₂_pair] using hw
  · rintro ⟨pw, pt, h⟩
    have hcert := (hpi_iff pt pw).mp ((hs' pt pw).mpr h)
    exact ⟨π₁ pw, π₂ pw, π₁ pt, π₂ pt, hcert⟩

attribute [irreducible] coSatPsiMatrix

/-- `Peano` proves `∀ e, coSatPackWitness e ↔ coSatPsi e`. -/
theorem pa_coSatPsi_equiv :
    Peano ⊢ ∀¹ (coSatPackWitness 🡘 coSatPsi) :=
  Entailment.WeakerThan.pbl isigma1_coSatPsi_equiv

/-- `Peano` proves `coSatExists ↔ ∃¹ coSatPsi`. -/
theorem pa_coSatExists_iff_exists_coSatPsi :
    Peano ⊢ coSatExists 🡘 (∃¹ coSatPsi) := by
  apply complete.{0} Peano _; intro M _ _
  have hp := Theory.Proof.sound pa_coSatPsi_equiv (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp only [Nat.reduceAdd, models_iff, Semiformula.eval_all, Nat.succ_eq_add_one,
    LogicalConnective.HomClass.map_iff, coSatPackWitness_eval, LogicalConnective.Prop.iff_eq,
    coSatExists, Semantics.models_iff, Semiformula.eval_ex] at hp ⊢
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨coProg w, (hp (coProg w)).mp ?_⟩
    exact ⟨coWitCoeff w, coWitExp w, coTimeCoeff w, coTimeExp w,
      by rw [coPack_projections]; exact hw⟩
  · rintro ⟨e, he⟩
    obtain ⟨cw, kw, ct, kt, hw⟩ := (hp e).mpr he
    exact ⟨coPack e cw kw ct kt, hw⟩

/-- `Peano` proves `∀ e, (coSatCorrect e ∧ coSatPoly e) → coSatPsi e`. -/
theorem pa_correct_and_poly_imp_coSatPsi :
    Peano ⊢ ∀¹ ((coSatCorrect ⋏ coSatPoly) 🡒 coSatPsi) := by
  apply complete.{0} Peano _; intro M _ _
  have hp := Theory.Proof.sound pa_coSatPsi_equiv (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp only [Nat.reduceAdd, models_iff, Semiformula.eval_all, Nat.succ_eq_add_one,
    LogicalConnective.HomClass.map_iff, coSatPackWitness_eval, LogicalConnective.Prop.iff_eq,
    LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.arrow_eq, and_imp] at hp ⊢
  intro e hcorr hpoly
  rw [← hp e]
  simp [coSatCorrect, coSatPoly] at hcorr hpoly
  obtain ⟨cw, kw, ct, kt, hwit⟩ := hpoly
  refine ⟨cw, kw, ct, kt, ?_⟩
  rw [coSatCert_eval_iff]
  intro x
  have hc := hcorr x
  change (¬SATCertificate.satWordDef.Evalb ![x] ↔
    ∃ y : M, WordNormalization.Word y ∧ ∃ t : M, 2 = evaluate e (concatWord x y) t) at hc
  constructor
  · intro hns
    have hex : ∃ y : M, WordNormalization.Word y ∧
        ∃ t : M, 2 = evaluate e (concatWord x y) t := hc.mp hns
    obtain ⟨y, hy, t, ht⟩ := hex
    obtain ⟨w, hw, h1⟩ := hwit x y hy t ht
    have hw_vec : (Semiterm.val ![w, x, kt, ct, kw, cw, e] Empty.elim ∘
        ![(#0 : Semiterm ℒₒᵣ Empty 7), #6, #5, #4, #3, #2]) = ![w, e, cw, kw, ct, kt] := by
      funext j
      match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
    rw [hw_vec] at hw
    have hw_eq : w = coPack e cw kw ct kt := (coPackDef_eval w e cw kw ct kt).mp hw
    subst hw_eq
    exact (hasWit_eq_one_iff (coPack e cw kw ct kt) x).mp h1.symm
  · rintro ⟨j, _, hev⟩
    apply hc.mpr
    refine ⟨bitsHFS (coWitLen (coPack e cw kw ct kt) x) j, bitsHFS_word _ _,
      coTimeBudget (coPack e cw kw ct kt) x, ?_⟩
    rw [coProg_coPack] at hev; exact hev.symm

/-- Question Q1 for `coNP`: `Peano ⊢ coSatExists` implies `Heyting ⊢ ∃¹ intuitionisticReading coSatCert`. -/
def OrdinaryCoNP_Q1 : Prop := SpecQ1 coSatCert
/-- Negative-translation variant of `OrdinaryCoNP_Q1`. -/
def OrdinaryCoNP_Q1Neg : Prop := (Peano ⊢ coSatExists) → (Heyting ⊢ ∃¹ coSatCertᴺ)
/-- Question Q2 for `coNP`: double-negation stability of `∃¹ intuitionisticReading coSatCert` in `Heyting`. -/
def OrdinaryCoNP_Q2 : Prop := SpecQ2 coSatCert
/-- Negative-translation variant of `OrdinaryCoNP_Q2`. -/
def OrdinaryCoNP_Q2Neg : Prop := Heyting ⊢ (∼∼(∃¹ coSatCertᴺ) 🡒 ∃¹ coSatCertᴺ)
/-- Question Q3 for `coNP`: standard-model truth of `coSatExists` implies a standard `Peano`-provable certificate `w`. -/
def OrdinaryCoNP_Q3 : Prop := SpecQ3 coSatCert
/-- Question Q4 for `coNP`: existence of a single standard verifier `U` with `Peano ⊢ coSatCorrect/[↑U]` and `Peano ⊢ coSatExists → coSatPsi/[↑U]`. -/
def OrdinaryCoNP_Q4 : Prop := SpecQ4 coSatCert coSatCorrect coSatPsi

/-- Equivalence of `OrdinaryCoNP_Q1` formulated over `Heyting` vs. `OpenHeyting`. -/
theorem ordinaryCoNP_Q1_iff_openHeyting :
    OrdinaryCoNP_Q1 ↔
      ((Peano ⊢ coSatExists) → (OpenHeyting ⊢ ∃¹ intuitionisticReading coSatCert)) :=
  specQ1_iff_openHeyting coSatCert

/-- `OrdinaryCoNP_Q1` is equivalent to its negative-translation form `OrdinaryCoNP_Q1Neg`. -/
theorem ordinaryCoNP_Q1_iff_neg : OrdinaryCoNP_Q1 ↔ OrdinaryCoNP_Q1Neg :=
  imp_congr_right fun _ => (existential_provability_erasure coSatCert coSatCert_supported).symm

/-- `OrdinaryCoNP_Q1` holds iff `Peano ⊢ coSatExists` implies extraction of a standard PA-provable `coSatCert` code. -/
theorem ordinaryCoNP_Q1_iff_pa_cert :
    OrdinaryCoNP_Q1 ↔ ((Peano ⊢ coSatExists) → ∃ w : Nat, Peano ⊢ coSatCert/[↑w]) :=
  specQ1_iff_pa_cert coSatCert coSatCert_supported

/-- `OrdinaryCoNP_Q2` is equivalent to its negative-translation form `OrdinaryCoNP_Q2Neg`. -/
theorem ordinaryCoNP_Q2_iff_neg : OrdinaryCoNP_Q2 ↔ OrdinaryCoNP_Q2Neg :=
  (stability_provability_erasure coSatCert coSatCert_supported).symm

/-- Stability characterization for `coSatCert`: double-negation stability in `Heyting` iff a single conditional `Peano` certificate. -/
theorem ordinaryCoNP_Q2_iff_conditional_pa_cert :
    OrdinaryCoNP_Q2 ↔ ∃ w : Nat, Peano ⊢ (coSatExists 🡒 coSatCert/[↑w]) :=
  specQ2_iff_conditional_pa_cert coSatCert coSatCert_supported

/-- Under standard-model falsity (`NP ≠ coNP`), `OrdinaryCoNP_Q2` is
equivalent to `Peano ⊢ ∼coSatExists`. -/
theorem ordinaryCoNP_Q2_of_false_iff_pa_refutes
    (hfalse : ¬coSatExists.Evalb (M := Nat) ![]) :
    OrdinaryCoNP_Q2 ↔ (Peano ⊢ ∼coSatExists) :=
  specQ2_of_false_iff_pa_refutes coSatCert coSatCert_supported hfalse

/-- Under `¬InNP (!satWord)`, `OrdinaryCoNP_Q2` is equivalent to `Peano ⊢ ∼coSatExists`. -/
theorem ordinaryCoNP_Q2_of_not_inNP_coSat_iff_pa_refutes
    (hfalse : ¬SATCertificate.InNP (fun x => !SATCertificate.satWord x)) :
    OrdinaryCoNP_Q2 ↔ (Peano ⊢ ∼coSatExists) :=
  ordinaryCoNP_Q2_of_false_iff_pa_refutes fun h => hfalse (coSatExists_nat_iff.mp h)

/-- Under `Peano ⊢ coSatExists`, `OrdinaryCoNP_Q2` is equivalent to a
standard `Peano`-provable proof-system certificate `Peano ⊢ coSatCert/[↑w]`. -/
theorem ordinaryCoNP_Q2_of_pa_exists_iff_pa_cert (hpa : Peano ⊢ coSatExists) :
    OrdinaryCoNP_Q2 ↔ ∃ w : Nat, Peano ⊢ coSatCert/[↑w] :=
  specQ2_of_pa_exists_iff_pa_cert coSatCert coSatCert_supported hpa

/-- `OrdinaryCoNP_Q2` implies `OrdinaryCoNP_Q1`. -/
theorem ordinaryCoNP_Q2_imp_Q1 : OrdinaryCoNP_Q2 → OrdinaryCoNP_Q1 :=
  specQ2_imp_specQ1 coSatCert coSatCert_supported

/-- `OrdinaryCoNP_Q3` unconditionally implies `OrdinaryCoNP_Q1`. -/
theorem ordinaryCoNP_Q3_imp_Q1 : OrdinaryCoNP_Q3 → OrdinaryCoNP_Q1 :=
  specQ3_imp_specQ1 coSatCert coSatCert_supported

/-- When `coSatExists` is true in `Nat`, `OrdinaryCoNP_Q3` implies `OrdinaryCoNP_Q2`. -/
theorem ordinaryCoNP_Q3_of_true_imp_Q2 (htrue : coSatExists.Evalb (M := Nat) ![])
    (h3 : OrdinaryCoNP_Q3) : OrdinaryCoNP_Q2 :=
  specQ3_of_true_imp_specQ2 coSatCert coSatCert_supported htrue h3

/-- Restates `OrdinaryCoNP_Q3` in terms of `SATCertificate.InNP (!satWord)`. -/
theorem ordinaryCoNP_Q3_iff_inNP_pa_cert :
    OrdinaryCoNP_Q3 ↔
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) →
        ∃ w : Nat, Peano ⊢ coSatCert/[↑w]) :=
  imp_congr_left coSatExists_nat_iff

/-- Kleene-slash witness realizability for `coSatCert`: `Heyting` existence of an intuitionistic
`coSatCert` verifier holds iff a concrete standard `w : Nat` is `Peano`-certified, and any
`Heyting` derivation produces a Kleene-slashed numeric witness `w : Nat`. -/
theorem heyting_coSatCert_existential_iff_pa_cert :
    (Heyting ⊢ ∃¹ intuitionisticReading coSatCert) ↔ ∃ w : Nat, Peano ⊢ coSatCert/[↑w] :=
  existential_iff_pa_certificate coSatCert coSatCert_supported

/-- Kleene-slash witness extraction: `Heyting ⊢ ∃¹ intuitionisticReading coSatCert` yields `Slash` and a standard numeral `w` satisfying `Glue`. -/
theorem heyting_coSatCert_kleene_slash
    (h : Heyting ⊢ ∃¹ intuitionisticReading coSatCert) :
    Slash (∃¹ intuitionisticReading coSatCert) ∧
      ∃ w : Nat, Glue ((intuitionisticReading coSatCert)/[(↑w : ClosedTerm ℒₒᵣ)]) := by
  have hsl := heyting_slash_sound h
  refine ⟨hsl, ?_⟩
  simpa [slash_exs] using hsl

/-- For every standard verifier code `U`, `Peano ⊢ coSatPsi/[↑U]` iff `Heyting ⊢ ∼∼(intuitionisticReading (coSatPsi/[↑U]))`. -/
theorem pa_coSatPsi_instance_iff_heyting_doubleNeg (U : Nat) :
    (Peano ⊢ coSatPsi/[(↑U : ClosedTerm ℒₒᵣ)]) ↔
      (Heyting ⊢ ∼∼(intuitionisticReading (coSatPsi/[(↑U : ClosedTerm ℒₒᵣ)]))) := by
  have herase : PNP.OpenInduction.H ⊢
      (((coSatPsi/[(↑U : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∼∼(intuitionisticReading (coSatPsi/[(↑U : ClosedTerm ℒₒᵣ)])) : Sentenceᵢ ℒₒᵣ) :
        Propositionᵢ ℒₒᵣ) := by
    simpa only [coSatPsi, LogicalConnective.HomClass.map_iff] using
      OpenTheory.ofTheory (T := PNP.OpenInduction.H)
        (heyting_rawCert_instance_doubleNeg_erasure coSatPsiMatrix coSatPsiMatrix_supported U)
  have hiff := Entailment.iff_of_E herase
  constructor
  · intro hpa
    have hn : PNP.OpenInduction.H ⊢
        (((coSatPsi/[(↑U : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
      simpa only [Semiformula.rew_doubleNegation] using
        OpenTheory.ofTheory (T := PNP.OpenInduction.H) (PNP.HANegativeTranslation.pa_to_heyting hpa)
    exact OpenTheory.toTheory (T := PNP.OpenInduction.H) (hiff.mp hn)
  · intro hha
    have hn : Heyting ⊢ (coSatPsi/[(↑U : ClosedTerm ℒₒᵣ)])ᴺ :=
      OpenTheory.toTheory (T := PNP.OpenInduction.H)
        (hiff.mpr (OpenTheory.ofTheory (T := PNP.OpenInduction.H) hha))
    exact (PNP.NegativeCertificates.pa_negative_provable_iff _).mp
      (PNP.HAClassicalEmbedding.heyting_to_pa hn)

/-- `Peano ⊢ coSatExists` iff `Heyting ⊢ ∼∼(∃¹ intuitionisticReading coSatCert)`. -/
theorem pa_iff_heyting_doubleNeg_coSatExists :
    (Peano ⊢ coSatExists) ↔ (Heyting ⊢ ∼∼(∃¹ intuitionisticReading coSatCert)) := by
  have h1 := PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation coSatCert
  have he : PNP.OpenInduction.H ⊢
      ((∃¹ coSatCertᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ intuitionisticReading coSatCert : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using
      OpenTheory.ofTheory (T := PNP.OpenInduction.H)
        (heyting_existential_erasure coSatCert coSatCert_supported)
  have step : ∀ A B : Sentenceᵢ ℒₒᵣ,
      (PNP.OpenInduction.H ⊢ (A : Propositionᵢ ℒₒᵣ) 🡒 (B : Propositionᵢ ℒₒᵣ)) →
      (Heyting ⊢ ∼∼A) → (Heyting ⊢ ∼∼B) := fun A B himp ha => by
    have hn : PNP.OpenInduction.H ⊢ ∼∼(A : Propositionᵢ ℒₒᵣ) := by
      simpa only [LogicalConnective.HomClass.map_neg] using OpenTheory.ofTheory (T := PNP.OpenInduction.H) ha
    apply OpenTheory.toTheory (T := PNP.OpenInduction.H)
    simpa only [LogicalConnective.HomClass.map_neg] using Entailment.mdp (Entailment.CNNNN_of_C himp) hn
  exact h1.trans ⟨step _ _ (Entailment.C_of_E_mp he), step _ _ (Entailment.C_of_E_mpr he)⟩

/-! Clean output-flipping `BinaryMachine` bridge for `InP satWord → coSatExists`. -/

/-- Map any `op = 0` halt instruction on a Boolean symbol to a 1-step write of `!b` into a fresh
final halt state `p.length`; preserve all non-halting transitions in `{0, ..., p.length - 1}`. -/
def flipInstruction (len symIdx : Nat) (ins : BinaryMachine.Instruction) :
    BinaryMachine.Instruction :=
  if ins.2 = 0 then
    if symIdx = 1 then (len, 5)
    else if symIdx = 2 then (len, 4)
    else (len + 1, 9)
  else if ins.1 < len then ins else (len + 1, 9)

/-- Output-inverting `BinaryMachine.Program` wrapper that flips halting Boolean outputs (`false ↔ true`) in at most one extra step. -/
def flipProgram (p : BinaryMachine.Program) : BinaryMachine.Program :=
  if p = [] then []
  else p.map (fun row => row.mapIdx (flipInstruction p.length)) ++ [[(0, 0), (0, 0), (0, 0)]]

private theorem flipProgram_length {p : BinaryMachine.Program} (hp : p ≠ []) :
    (flipProgram p).length = p.length + 1 := by
  simp [flipProgram, hp]

private theorem lookup_flipProgram_lt {p : BinaryMachine.Program} (hp : p ≠ []) {q : Nat}
    (hq : q < p.length) (a : BinaryMachine.Symbol) :
    BinaryMachine.lookup (flipProgram p) q a =
      (BinaryMachine.lookup p q a).map (flipInstruction p.length (Encodable.encode a)) := by
  unfold BinaryMachine.lookup flipProgram
  simp only [hp, ↓reduceIte]
  rw [List.getElem?_append_left (by simp [hq]), List.getElem?_map]
  cases hpq : p[q]? with
  | none => simp
  | some row =>
      simp [List.getElem?_mapIdx]

private theorem step_eq_flip_of_halt_none {p : BinaryMachine.Program} (hp : p ≠ [])
    {c c' : BinaryMachine.Config} (hlt : c.1 < p.length)
    (hs : BinaryMachine.step p c = some c') :
    BinaryMachine.step (flipProgram p) c = some c' ∧ c'.1 < p.length := by
  unfold BinaryMachine.step at hs ⊢
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at hs
  | some ins =>
      rw [hl] at hs
      simp only [Option.bind_some] at hs
      split at hs
      next hnext =>
        have hne0 : ins.2 ≠ 0 := by
          intro hz
          simp [BinaryMachine.action, hz] at hs
        have hfl : BinaryMachine.lookup (flipProgram p) c.1 c.2.2.1 = some ins := by
          rw [lookup_flipProgram_lt hp hlt, hl]
          simp [flipInstruction, hne0, hnext]
        have hlen : (flipProgram p).length = p.length + 1 := flipProgram_length hp
        rw [hfl]
        simp only [Option.bind_some, hlen, show ins.1 < p.length + 1 by omega, ↓reduceIte]
        have hcc' : c'.1 = ins.1 := by
          obtain ⟨t', _, heq⟩ := Option.map_eq_some_iff.mp hs
          exact congrArg Prod.fst heq.symm
        exact ⟨hs, by omega⟩
      next => simp at hs

private theorem executes_flipProgram {p : BinaryMachine.Program} (hp : p ≠ []) :
    ∀ {t : Nat} {c c' : BinaryMachine.Config}, c.1 < p.length →
      PNP.ClockedSearch.Executes (BinaryMachine.step p) c t c' →
      PNP.ClockedSearch.Executes (BinaryMachine.step (flipProgram p)) c t c' ∧ c'.1 < p.length := by
  intro t c c' hlt hex
  induction hex with
  | refl c => exact ⟨PNP.ClockedSearch.Executes.refl c, hlt⟩
  | next hs _ ih =>
      obtain ⟨hs', hlt'⟩ := step_eq_flip_of_halt_none hp hlt hs
      obtain ⟨hex', hfin⟩ := ih hlt'
      exact ⟨PNP.ClockedSearch.Executes.next hs' hex', hfin⟩

private theorem step_halt_flip {p : BinaryMachine.Program} (hp : p ≠ [])
    {c : BinaryMachine.Config} (hlt : c.1 < p.length) {b : Bool}
    (hout : BinaryMachine.haltOutput p c = some b) :
    ∃ c', BinaryMachine.step (flipProgram p) c = some c' ∧
      BinaryMachine.haltOutput (flipProgram p) c' = some (!b) := by
  unfold BinaryMachine.haltOutput at hout
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => rw [hl] at hout; cases hout
  | some ins =>
      rw [hl] at hout
      simp only [Option.bind_some] at hout
      split at hout
      next hz =>
        have hhead : c.2.2.1 = some b := hout
        have hfl : BinaryMachine.lookup (flipProgram p) c.1 c.2.2.1 =
            some (flipInstruction p.length (Encodable.encode (some b)) ins) := by
          rw [lookup_flipProgram_lt hp hlt, hl, hhead]; rfl
        have hlen : (flipProgram p).length = p.length + 1 := flipProgram_length hp
        have hact : BinaryMachine.step (flipProgram p) c =
            some (p.length, BinaryMachine.write (some (!b)) c.2) := by
          cases b <;> simp [BinaryMachine.step, hfl, flipInstruction, hz, hlen, BinaryMachine.action]
        have hlook : BinaryMachine.lookup (flipProgram p) p.length (some (!b)) = some (0, 0) := by
          unfold BinaryMachine.lookup flipProgram
          simp only [hp, ↓reduceIte]
          rw [List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
          cases b <;> rfl
        exact ⟨_, hact, by simp only [BinaryMachine.haltOutput, BinaryMachine.write, hlook, Option.bind_some, ↓reduceIte]⟩
      next => cases hout

private theorem executes_trans {C : Type} {step : C → Option C} {c₁ c₂ c₃ : C} {t₁ t₂ : Nat}
    (h1 : PNP.ClockedSearch.Executes step c₁ t₁ c₂)
    (h2 : PNP.ClockedSearch.Executes step c₂ t₂ c₃) :
    PNP.ClockedSearch.Executes step c₁ (t₁ + t₂) c₃ := by
  induction h1 with
  | refl _ => simpa using h2
  | next hs _ ih =>
      rw [Nat.add_right_comm]
      exact PNP.ClockedSearch.Executes.next hs (ih h2)

private theorem evaluate_flipProgram_of_evaluate {p : BinaryMachine.Program}
    (xs : BinaryMachine.Word) (fuel : Nat) (b : Bool)
    (heval : BinaryMachine.evaluate p xs fuel = some b) :
    BinaryMachine.evaluate (flipProgram p) xs (fuel + 1) = some (!b) := by
  have hp : p ≠ [] := by
    intro rfl
    obtain ⟨t, _, fin, hex, hout⟩ := (BinaryMachine.evaluate_spec [] xs fuel b).mp heval
    cases hex with
    | refl => simp [BinaryMachine.haltOutput, BinaryMachine.lookup] at hout
    | next hs _ => simp [BinaryMachine.step, BinaryMachine.lookup] at hs
  have hlt0 : (BinaryMachine.initial xs).1 < p.length := Nat.pos_of_ne_zero (by
    simpa [List.length_eq_zero_iff] using hp)
  obtain ⟨t, htf, fin, hex, hout⟩ := (BinaryMachine.evaluate_spec p xs fuel b).mp heval
  obtain ⟨hex', hfin⟩ := executes_flipProgram hp hlt0 hex
  obtain ⟨fin', hs', hout'⟩ := step_halt_flip hp hfin hout
  have hex_full : PNP.ClockedSearch.Executes (BinaryMachine.step (flipProgram p))
      (BinaryMachine.initial xs) (t + 1) fin' :=
    executes_trans hex' (PNP.ClockedSearch.Executes.next hs' (PNP.ClockedSearch.Executes.refl _))
  exact (BinaryMachine.evaluate_spec (flipProgram p) xs (fuel + 1) (!b)).mpr
    ⟨t + 1, by omega, fin', hex_full, hout'⟩

/-- `InP satWord` implies `InNP (!satWord)` via `flipProgram` (with 0-bit witnesses). -/
theorem inP_satWord_implies_inNP_coSatWord (hP : SATCertificate.InP SATCertificate.satWord) :
    SATCertificate.InNP (fun x => !SATCertificate.satWord x) := by
  rcases hP with ⟨p, c, k, hp⟩
  refine ⟨flipProgram p, 0, 0, c + 1, k, fun x => ?_⟩
  have hbudget : c * (x.length + 1) ^ k + 1 ≤ (c + 1) * (x.length + 1) ^ k := by
    have hpow_pos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
    rw [Nat.add_mul, Nat.one_mul]; omega
  constructor
  · intro hx
    have hsf : SATCertificate.satWord x = false := by
      dsimp only at hx
      cases hs : SATCertificate.satWord x with | false => rfl | true => rw [hs] at hx; cases hx
    have hev := hp x
    rw [hsf] at hev
    have hflip := evaluate_flipProgram_of_evaluate x (c * (x.length + 1) ^ k) false hev
    obtain ⟨t, ht, fin, hex, hout⟩ :=
      (BinaryMachine.evaluate_spec (flipProgram p) x _ true).mp hflip
    refine ⟨[], rfl, (BinaryMachine.evaluate_spec (flipProgram p) (x ++ []) _ true).mpr ?_⟩
    exact ⟨t, le_trans ht hbudget, fin, by rw [List.append_nil]; exact hex, hout⟩
  · rintro ⟨w, hw_len, htrue⟩
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hw_len
    subst hw_len
    simp only [List.append_nil] at htrue
    have hev := hp x
    cases hs : SATCertificate.satWord x with
    | false => dsimp only; rw [hs]; rfl
    | true =>
        rw [hs] at hev
        have hflip := evaluate_flipProgram_of_evaluate x (c * (x.length + 1) ^ k) true hev
        obtain ⟨t1, ht1, fin1, hex1, hout1⟩ :=
          (BinaryMachine.evaluate_spec (flipProgram p) x _ false).mp hflip
        let B := (c + 1) * (x.length + 1) ^ k
        have hfalseB : BinaryMachine.evaluate (flipProgram p) x B = some false :=
          (BinaryMachine.evaluate_spec (flipProgram p) x B false).mpr
            ⟨t1, le_trans ht1 hbudget, fin1, hex1, hout1⟩
        rw [htrue] at hfalseB
        cases hfalseB

/-- **`InP satWord → coSatExists`:** any deterministic polynomial-time solver
for `satWord` yields a `0`-bit-witness `coSatCert` verifier in `Nat`. -/
theorem inP_satWord_implies_coSatExists (hP : SATCertificate.InP SATCertificate.satWord) :
    coSatExists.Evalb (M := Nat) ![] :=
  coSatExists_nat_iff.mpr (inP_satWord_implies_inNP_coSatWord hP)

/-- `Peano ⊢ satExists` implies standard-model truth of `coSatExists`. -/
theorem pa_satExists_implies_coSatExists_nat (hpa : Peano ⊢ SATCertificate.satExists) :
    coSatExists.Evalb (M := Nat) ![] :=
  inP_satWord_implies_coSatExists (SATQuestions.pa_satExists_imp_inP_satWord hpa)

/-- Combining `OrdinaryCoNP_Q3` with `InP satWord` yields a standard `Peano`-provable `coSatCert` witness. -/
theorem ordinaryCoNP_Q3_of_inP_satWord_imp_pa_coCert
    (hq3 : OrdinaryCoNP_Q3) (hP : SATCertificate.InP SATCertificate.satWord) :
    ∃ w : Nat, Peano ⊢ coSatCert/[↑w] :=
  hq3 (inP_satWord_implies_coSatExists hP)

/-- Combining `OrdinaryCoNP_Q4` with `Peano ⊢ coSatExists` yields a named standard verifier `U` with `Peano ⊢ coSatCorrect/[↑U]` and `Peano ⊢ coSatPsi/[↑U]`. -/
theorem ordinaryQ4_like_coNP_bridge
    (hq4 : OrdinaryCoNP_Q4) (hpa : Peano ⊢ coSatExists) :
    ∃ U : Nat, (Peano ⊢ coSatCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (Peano ⊢ coSatPsi/[(↑U : ClosedTerm ℒₒᵣ)]) :=
  specQ4_and_pa_exists_imp_psi coSatCert coSatCorrect coSatPsi hq4 hpa

/-- Direct `SATQuestions.OrdinaryQ1`–`Q3` → `OrdinaryCoNP` connection: any affirmative
`Peano ⊢ satExists` (or `InP satWord`) supplies `coSatExists` in `Nat`, so `OrdinaryCoNP_Q3`
yields a standard `Peano`-certified `coSatCert` verifier, `Heyting` existence, Kleene-slash
realizability, and `OrdinaryCoNP_Q2` (`Q1`–`Q3` for `coNP`). -/
theorem ordinaryQ_sat_to_ordinaryCoNP
    (hq3co : OrdinaryCoNP_Q3)
    (hsat : SATCertificate.InP SATCertificate.satWord ∨ (Peano ⊢ SATCertificate.satExists)) :
    (∃ w : Nat, Peano ⊢ coSatCert/[(↑w : ClosedTerm ℒₒᵣ)]) ∧
      (Heyting ⊢ ∃¹ intuitionisticReading coSatCert) ∧
      OrdinaryCoNP_Q1 ∧ OrdinaryCoNP_Q2 := by
  have hnat : coSatExists.Evalb (M := Nat) ![] := by
    rcases hsat with hP | hpa
    · exact inP_satWord_implies_coSatExists hP
    · exact pa_satExists_implies_coSatExists_nat hpa
  obtain ⟨w, hw⟩ := hq3co hnat
  have hha : Heyting ⊢ ∃¹ intuitionisticReading coSatCert :=
    heyting_coSatCert_existential_iff_pa_cert.mpr ⟨w, hw⟩
  have hq2 : OrdinaryCoNP_Q2 := ordinaryCoNP_Q3_of_true_imp_Q2 hnat hq3co
  exact ⟨⟨w, hw⟩, hha, ordinaryCoNP_Q2_imp_Q1 hq2, hq2⟩

/-! ## Section 3: Krajíček–Pudlák–Takeuti (`KPT`, 1991) Bounded-Round Extraction vs. Unbounded `KreiselNCI` -/

section KPTBoundedExtraction

/-- Transcript of prior candidate queries and Teacher counterexamples `(i, y)`. -/
abbrev KPTTranscript (K : Nat) (β : Type*) := List (Fin K × β)

/-- Adaptive Teacher strategy returning a purported counterexample `y : β` given the transcript
and current candidate `i : Fin K`. -/
abbrev KPTTeacher (K : Nat) (β : Type*) := KPTTranscript K β → Fin K → β

/-- Structural recursion for the greedy `K`-round Student strategy: inspects candidates
`0, 1, ..., K - 1` sequentially, returning `(i*, tr)` (`tr.length < K`) as soon as
`R x i* (T tr i*) = true`. Zero `Classical.choice` (`#[]` axioms). -/
def kptStudentRec {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) :
    (rem : Nat) → rem ≤ K → KPTTranscript K β → Option (Fin K × KPTTranscript K β)
  | 0, _, _ => none
  | rem + 1, hrem, tr =>
      let i : Fin K := ⟨K - (rem + 1), by omega⟩
      let y := T tr i
      if R x i y then some (i, tr)
      else kptStudentRec R x T rem (by omega) (tr ++ [(i, y)])

/-- Explicit `K`-round greedy `KPT` Student algorithm (`#[]` axioms). -/
def kptStudent {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) : Option (Fin K × KPTTranscript K β) :=
  kptStudentRec R x T K (Nat.le_refl K) []

/-- Non-adaptive oracle specialization of `kptStudent`. -/
def kptStudentOracle {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (g : Fin K → β) : Option (Fin K × KPTTranscript K β) :=
  kptStudent R x (fun _ => g)

/-- Transcript collector tracing every candidate `i : Fin K` visited along a `KPT` interaction
(at most `K` candidates, `#[]` axioms). -/
def kptVisitedRec {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) :
    (rem : Nat) → rem ≤ K → KPTTranscript K β → List (Fin K)
  | 0, _, _ => []
  | rem + 1, hrem, tr =>
      let i : Fin K := ⟨K - (rem + 1), by omega⟩
      let y := T tr i
      if R x i y then [i]
      else i :: kptVisitedRec R x T rem (by omega) (tr ++ [(i, y)])

/-- List of candidates `i : Fin K` queried during the greedy `KPT` run against adaptive Teacher `T`. -/
def kptRunCandidates {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) : List (Fin K) :=
  kptVisitedRec R x T K (Nat.le_refl K) []

/-- Length invariant: `kptVisitedRec` with budget `rem` visits at most `rem` candidates. -/
theorem kptVisitedRec_length_le {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) :
    ∀ (rem : Nat) (hrem : rem ≤ K) (tr : KPTTranscript K β),
      (kptVisitedRec R x T rem hrem tr).length ≤ rem
  | 0, _, _ => Nat.le_refl 0
  | rem + 1, hrem, tr => by
      dsimp only [kptVisitedRec]
      split
      · exact Nat.succ_le_succ (Nat.zero_le rem)
      · exact Nat.succ_le_succ (kptVisitedRec_length_le R x T rem _ _)

/-- `kptRunCandidates` visits at most `K` candidates. -/
theorem kptRunCandidates_length_le {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) : (kptRunCandidates R x T).length ≤ K :=
  kptVisitedRec_length_le R x T K (Nat.le_refl K) []

private theorem kptStudentRec_sound {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) :
    ∀ (rem : Nat) (hrem : rem ≤ K) (tr : KPTTranscript K β)
      (_htr : tr.length = K - rem) {i : Fin K} {trOut : KPTTranscript K β},
      kptStudentRec R x T rem hrem tr = some (i, trOut) →
        trOut.length < K ∧ R x i (T trOut i) = true
  | 0, _, _, _, _, _, h => by simp [kptStudentRec] at h
  | rem + 1, hrem, tr, htr, i, trOut, h => by
      dsimp only [kptStudentRec] at h
      split at h
      next htrue =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨by omega, htrue⟩
      next =>
        exact kptStudentRec_sound R x T rem (by omega) (tr ++ _)
          (by rw [List.length_append, List.length_singleton, htr]; omega) h

private theorem kptStudentRec_complete {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) (i₀ : Fin K) (hi₀ : ∀ y : β, R x i₀ y = true) :
    ∀ (rem : Nat) (hrem : rem ≤ K) (_hle : K - rem ≤ i₀.val) (tr : KPTTranscript K β)
      (_htr : tr.length = K - rem),
      ∃ (i : Fin K) (trOut : KPTTranscript K β),
        kptStudentRec R x T rem hrem tr = some (i, trOut) ∧
        i ∈ kptVisitedRec R x T rem hrem tr ∧
        trOut.length < K ∧
        R x i (T trOut i) = true
  | 0, _, hle, _, _ => by exfalso; exact Nat.not_le_of_lt i₀.isLt (by omega)
  | rem + 1, hrem, hle, tr, htr => by
      dsimp only [kptStudentRec, kptVisitedRec]
      split
      next htrue =>
        exact ⟨⟨K - (rem + 1), by omega⟩, tr, rfl, List.mem_cons_self, by omega, htrue⟩
      next hfalse =>
        have hne : i₀.val ≠ K - (rem + 1) := by
          intro heq
          have hi_eq : i₀ = ⟨K - (rem + 1), by omega⟩ := Fin.ext heq
          have h1 : R x ⟨K - (rem + 1), by omega⟩ (T tr ⟨K - (rem + 1), by omega⟩) = true := by
            rw [← hi_eq]; exact hi₀ _
          exact hfalse h1
        have hle' : K - rem ≤ i₀.val := by omega
        obtain ⟨i, trOut, hres, hmem, hlen, hok⟩ :=
          kptStudentRec_complete R x T i₀ hi₀ rem (by omega) hle'
            (tr ++ [(⟨K - (rem + 1), by omega⟩, T tr ⟨K - (rem + 1), by omega⟩)])
            (by rw [List.length_append, List.length_singleton, htr]; omega)
        exact ⟨i, trOut, hres, List.mem_cons_of_mem _ hmem, hlen, hok⟩

/-- **Constructive `KPT` Bounded-Round Extraction (`kpt_bounded_student_teacher_extraction`):**
Whenever `∃ i : Fin K, ∀ y : β, R x i y = true` holds, the greedy `K`-round
Student `kptStudent` succeeds against every adaptive Teacher `T : KPTTeacher K β`
within `< K` queries, with axiom-free soundness. -/
theorem kpt_bounded_student_teacher_extraction {α β : Type*} {K : Nat}
    (R : α → Fin K → β → Bool) (x : α)
    (hex : ∃ i : Fin K, ∀ y : β, R x i y = true) (T : KPTTeacher K β) :
    ∃ (i : Fin K) (tr : KPTTranscript K β),
      kptStudent R x T = some (i, tr) ∧
      i ∈ kptRunCandidates R x T ∧
      tr.length < K ∧
      R x i (T tr i) = true := by
  obtain ⟨i₀, hi₀⟩ := hex
  exact kptStudentRec_complete R x T i₀ hi₀ K (Nat.le_refl K) ((Nat.sub_self K).symm ▸ Nat.zero_le _) [] (Nat.sub_self K).symm

/-- Axiom-free soundness of `kptStudent`: any returned `(i, tr)` has `tr.length < K` and satisfies `R x i (T tr i) = true`. -/
theorem kptStudent_sound {α β : Type*} {K : Nat} (R : α → Fin K → β → Bool) (x : α)
    (T : KPTTeacher K β) {i : Fin K} {tr : KPTTranscript K β}
    (h : kptStudent R x T = some (i, tr)) :
    tr.length < K ∧ R x i (T tr i) = true :=
  kptStudentRec_sound R x T K (Nat.le_refl K) [] (Nat.sub_self K).symm h

/-- **`KPT` Finite Candidate Cover / Bounded-Round Disjunction (`kpt_finite_cover_of_bounded_choice`):**
Both the `≤ K`-element visited candidate list `kptRunCandidates R x T` and the fixed `K`-element
Herbrand list `List.finRange K` contain a witness defeating any adaptive or non-adaptive Teacher
within `≤ K` rounds. -/
theorem kpt_finite_cover_of_bounded_choice {α β : Type*} {K : Nat}
    (R : α → Fin K → β → Bool) (x : α)
    (hex : ∃ i : Fin K, ∀ y : β, R x i y = true) :
    (∀ T : KPTTeacher K β,
      (kptRunCandidates R x T).length ≤ K ∧
      ∃ i ∈ kptRunCandidates R x T, ∃ tr : KPTTranscript K β,
        tr.length < K ∧ R x i (T tr i) = true) ∧
    (∀ g : Fin K → β, ∃ i ∈ List.finRange K, R x i (g i) = true) := by
  refine ⟨fun T => ?_, fun g => ?_⟩
  · obtain ⟨i, tr, _, hmem, hlen, hok⟩ := kpt_bounded_student_teacher_extraction R x hex T
    exact ⟨kptRunCandidates_length_le R x T, i, hmem, tr, hlen, hok⟩
  · obtain ⟨i, hi⟩ := hex
    exact ⟨i, List.mem_finRange i, hi (g i)⟩

/-! ### Constructive `KreiselNCI.OracleController` for Bounded `K`-Round Search (`PrimrecAST`) -/

/-- Check transcript `[(q, ans), ...]` for the earliest `(q, ans)` where `rChkAST (q, ans) ≠ 0`,
returning `q + 1` (or `0` if none yet); otherwise query `tr.length` if `< K`, or halt at `0`. -/
def mkKPTStepAST (K : Nat) (rChkAST : PrimrecAST) : PrimrecAST :=
  let findWinner :=
    listFoldlAST
      (iteAST (.comp .left .right)
        (.comp .left .right)
        (iteAST (.comp rChkAST (.comp .right .right))
          (.comp .succ (.comp .left (.comp .right .right)))
          .zero))
  let winVal := .comp findWinner (.pair .zero (.pair idAST .zero))
  iteAST winVal
    (.pair (constAST 1) (.pair (.comp predAST winVal) .zero))
    (iteAST (.comp ltAST (.pair listLenAST (constAST K)))
      (.pair .zero listLenAST)
      (constAST (Nat.pair 1 (Nat.pair 0 0))))

/-- Explicit `KreiselNCI.OracleController` compiled from `mkKPTStepAST K rChkAST`. -/
def boundedKPTController (K : Nat) (rChkAST : PrimrecAST) : KreiselNCI.OracleController :=
  ⟨compileAST (mkKPTStepAST K rChkAST)⟩

/-- Evaluation law for `boundedKPTController`: total on all transcript codes via `compileAST_sound`. -/
theorem boundedKPTController_eval (K : Nat) (rChkAST : PrimrecAST) (trCode : Nat) :
    (boundedKPTController K rChkAST).stepCode.eval trCode =
      Part.some (evalAST (mkKPTStepAST K rChkAST) trCode) :=
  compileAST_sound (mkKPTStepAST K rChkAST) trCode

private def findKPTWinner (rChkAST : PrimrecAST) (tr : KreiselNCI.Transcript) : Nat :=
  (tr.map fun p => Nat.pair p.1 p.2).foldl
    (fun acc x =>
      if acc = 0 then if evalAST rChkAST x = 0 then 0 else x.unpair.1 + 1 else acc)
    0

private def kptPrefix (g : Nat → Nat) (m : Nat) : KreiselNCI.Transcript :=
  (List.range m).map fun q => (q, g q)

private theorem kptPrefix_succ (g : Nat → Nat) (m : Nat) :
    kptPrefix g (m + 1) = kptPrefix g m ++ [(m, g m)] := by
  simp [kptPrefix, List.range_succ]

private theorem kptPrefix_length (g : Nat → Nat) (m : Nat) :
    (kptPrefix g m).length = m := by
  simp [kptPrefix]

private theorem findKPTWinner_prefix_zero (rChkAST : PrimrecAST) (g : Nat → Nat) :
    ∀ m : Nat, (∀ q < m, evalAST rChkAST (Nat.pair q (g q)) = 0) →
      findKPTWinner rChkAST (kptPrefix g m) = 0
  | 0, _ => rfl
  | m + 1, hno => by
      have hm := findKPTWinner_prefix_zero rChkAST g m fun q hq => hno q (by omega)
      have hz : evalAST rChkAST (Nat.pair m (g m)) = 0 := hno m (Nat.lt_succ_self m)
      simpa [findKPTWinner, kptPrefix_succ, List.foldl_append, hm, hz]

private theorem findKPTWinner_prefix_hit (rChkAST : PrimrecAST) (g : Nat → Nat) (m : Nat)
    (hno : ∀ q < m, evalAST rChkAST (Nat.pair q (g q)) = 0)
    (hhit : evalAST rChkAST (Nat.pair m (g m)) ≠ 0) :
    findKPTWinner rChkAST (kptPrefix g (m + 1)) = m + 1 := by
  have hm := findKPTWinner_prefix_zero rChkAST g m hno
  unfold findKPTWinner at hm ⊢
  rw [kptPrefix_succ, List.map_append, List.foldl_append]
  simp [hm, hhit]

private theorem evalAST_mkKPTStepAST (K : Nat) (rChkAST : PrimrecAST)
    (tr : KreiselNCI.Transcript) :
    evalAST (mkKPTStepAST K rChkAST) (KreiselNCI.encodeTranscript tr) =
      if findKPTWinner rChkAST tr = 0 then
        if tr.length < K then Nat.pair 0 tr.length else Nat.pair 1 (Nat.pair 0 0)
      else Nat.pair 1 (Nat.pair (findKPTWinner rChkAST tr - 1) 0) := by
  unfold mkKPTStepAST
  simp only [evalAST_iteAST, evalAST_comp, evalAST_pair, evalAST_zero, evalAST_idAST,
    evalAST_listFoldlAST, evalAST_listLenAST, evalAST_constAST, evalAST_predAST, evalAST_ltAST,
    evalAST_succ, evalAST_left, evalAST_right, Nat.unpair_pair,
    KreiselNCI.natToList_encodeTranscript, List.length_map]
  change (if
      findKPTWinner rChkAST tr = 0 then
        (if (decide (tr.length < K)).toNat = 0 then Nat.pair 1 (Nat.pair 0 0) else Nat.pair 0 tr.length)
      else Nat.pair 1 (Nat.pair (findKPTWinner rChkAST tr - 1) 0)) = _
  by_cases hw : findKPTWinner rChkAST tr = 0
  · simp only [hw, ↓reduceIte]
    by_cases hlt : tr.length < K <;> simp [hlt]
  · simp [hw]

private theorem boundedKPTController_run_from (K : Nat) (rChkAST : PrimrecAST)
    (hK : 0 < K) (g : Nat → Nat) :
    ∀ (rem m : Nat), m + rem = K →
      (∀ q < m, evalAST rChkAST (Nat.pair q (g q)) = 0) →
      ∃ w, w < K ∧
        (w, 0) ∈ (boundedKPTController K rChkAST).runFrom g (rem + 1) (kptPrefix g m) ∧
        ((∃ q, m ≤ q ∧ q < K ∧ evalAST rChkAST (Nat.pair q (g q)) ≠ 0) →
          evalAST rChkAST (Nat.pair w (g w)) ≠ 0)
  | 0, m, hmK, hno => by
      have hm : m = K := by omega
      rw [hm] at hno ⊢
      have hwin := findKPTWinner_prefix_zero rChkAST g K hno
      have hstep : (boundedKPTController K rChkAST).stepCode.eval
          (KreiselNCI.encodeTranscript (kptPrefix g K)) =
          Part.some (Nat.pair 1 (Nat.pair 0 0)) := by
        rw [boundedKPTController_eval, evalAST_mkKPTStepAST, hwin, kptPrefix_length]
        simp
      refine ⟨0, hK, ?_, ?_⟩
      · rw [KreiselNCI.OracleController.runFrom, hstep, Part.bind_some]
        simp
      · rintro ⟨q, h1, h2, _⟩; omega
  | rem + 1, m, hmK, hno => by
      have hwin0 := findKPTWinner_prefix_zero rChkAST g m hno
      have hm_lt : m < K := by omega
      have hstep0 : (boundedKPTController K rChkAST).stepCode.eval
          (KreiselNCI.encodeTranscript (kptPrefix g m)) =
          Part.some (Nat.pair 0 m) := by
        rw [boundedKPTController_eval, evalAST_mkKPTStepAST, hwin0, kptPrefix_length]
        simp [hm_lt]
      by_cases hhit : evalAST rChkAST (Nat.pair m (g m)) = 0
      · have hno' : ∀ q < m + 1, evalAST rChkAST (Nat.pair q (g q)) = 0 := fun q hq => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
          · exact hno q hlt
          · exact hhit
        obtain ⟨w, hw_lt, hw_run, hw_hit⟩ :=
          boundedKPTController_run_from K rChkAST hK g rem (m + 1) (by omega) hno'
        refine ⟨w, hw_lt, ?_, ?_⟩
        · rw [KreiselNCI.OracleController.runFrom, hstep0, Part.bind_some]
          simp only [Nat.unpair_pair, ↓reduceIte]
          rw [← kptPrefix_succ]
          exact hw_run
        · rintro ⟨q, hq1, hq2, hq_ne⟩
          have hqm : q ≠ m := fun heq => hq_ne (heq ▸ hhit)
          exact hw_hit ⟨q, by omega, hq2, hq_ne⟩
      · have hwin1 := findKPTWinner_prefix_hit rChkAST g m hno hhit
        have hstep1 : (boundedKPTController K rChkAST).stepCode.eval
            (KreiselNCI.encodeTranscript (kptPrefix g (m + 1))) =
            Part.some (Nat.pair 1 (Nat.pair m 0)) := by
          rw [boundedKPTController_eval, evalAST_mkKPTStepAST, hwin1]
          simp
        refine ⟨m, hm_lt, ?_, fun _ => hhit⟩
        rw [KreiselNCI.OracleController.runFrom, hstep0, Part.bind_some]
        simp only [Nat.unpair_pair, ↓reduceIte]
        rw [← kptPrefix_succ]
        rw [KreiselNCI.OracleController.runFrom, hstep1, Part.bind_some]
        simp

/-- **Verified `KreiselNCI.OracleController` Realization of `KPT`:** `boundedKPTController K rChkAST`
halts within `K + 1` steps for every total challenger `g` with `w < K`, and finds a winning `w < K`
whenever `∃ w₀ < K, ∀ y, evalAST rChkAST (Nat.pair w₀ y) ≠ 0`. -/
theorem boundedKPTController_run (K : Nat) (rChkAST : PrimrecAST) (hK : 0 < K)
    (g : Nat → Nat) :
    ∃ w : Nat, w < K ∧
      (w, 0) ∈ (boundedKPTController K rChkAST).runFuel g (K + 1) ∧
      (w, 0) ∈ (boundedKPTController K rChkAST).run g ∧
      ((∃ w₀ < K, ∀ y : Nat, evalAST rChkAST (Nat.pair w₀ y) ≠ 0) →
        evalAST rChkAST (Nat.pair w (g w)) ≠ 0) := by
  obtain ⟨w, hw_lt, hrun, hhit⟩ :=
    boundedKPTController_run_from K rChkAST hK g K 0 (Nat.zero_add K) (fun _ hq => by cases hq)
  have hfuel : (w, 0) ∈ (boundedKPTController K rChkAST).runFuel g (K + 1) := by
    simpa [KreiselNCI.OracleController.runFuel, kptPrefix] using hrun
  exact ⟨w, hw_lt, hfuel,
    (KreiselNCI.OracleController.mem_run_iff _ _ _).mpr ⟨K + 1, hfuel⟩,
    fun ⟨w₀, hw₀, h0⟩ => hhit ⟨w₀, Nat.zero_le _, hw₀, h0 (g w₀)⟩⟩

/-- Every bounded `KPT` controller induces a fixed-width `Fin K` `FiniteCover` rectangle. -/
theorem boundedKPTController_rectangle (K : Nat) (rChkAST : PrimrecAST) (hK : 0 < K)
    (hex : ∃ w₀ < K, ∀ y : Nat, evalAST rChkAST (Nat.pair w₀ y) ≠ 0) :
    ∀ x : Fin K → Nat, ∃ i : Fin K, evalAST rChkAST (Nat.pair i.val (x i)) ≠ 0 := by
  classical
  have hF : ∀ g : Nat → Nat, ∃ w : Nat, w < K ∧ evalAST rChkAST (Nat.pair w (g w)) ≠ 0 :=
    fun g => by
      obtain ⟨w, hw, _, _, hwin⟩ := boundedKPTController_run K rChkAST hK g
      exact ⟨w, hw, hwin hex⟩
  choose F hF_lt hF_ok using hF
  refine FiniteCover.rectangle_of_finite_controller (fun i : Fin K => i.val)
    (fun _ _ h => Fin.ext h) F (fun w y => evalAST rChkAST (Nat.pair w y) ≠ 0)
    (fun g => ⟨⟨F g, hF_lt g⟩, rfl⟩) hF_ok

/-! ### Sharp Contrast with Unbounded `KreiselNCI` (`kpt_finite_bound_essential`) -/

/-- General deterministic adaptive Student strategy allowed up to `B` rounds against an arbitrary
Boolean acceptance oracle `R : Nat → Nat → Bool` and counterexample Teacher `T`. -/
structure InteractiveStudent where
  propose : KreiselNCI.Transcript → Nat

/-- Run `InteractiveStudent` for `B` rounds against `(R, T)`. -/
def runInteractiveStudent (S : InteractiveStudent) (R : Nat → Nat → Bool)
    (T : KreiselNCI.Transcript → Nat → Nat) :
    Nat → KreiselNCI.Transcript → Option (Nat × KreiselNCI.Transcript)
  | 0, _ => none
  | rem + 1, tr =>
      let w := S.propose tr
      let y := T tr w
      if R w y then some (w, tr)
      else runInteractiveStudent S R T rem (tr ++ [(w, y)])

/-- Record the exact `≤ B` candidate `w` values probed by `S` under an oblivious all-false oracle. -/
def collectBlindProbes (S : InteractiveStudent) (T : KreiselNCI.Transcript → Nat → Nat) :
    Nat → KreiselNCI.Transcript → List Nat
  | 0, _ => []
  | rem + 1, tr =>
      let w := S.propose tr
      let y := T tr w
      w :: collectBlindProbes S T rem (tr ++ [(w, y)])

/-- `collectBlindProbes` with budget `rem` probes at most `rem` candidate indices. -/
theorem collectBlindProbes_length_le (S : InteractiveStudent)
    (T : KreiselNCI.Transcript → Nat → Nat) :
    ∀ rem _tr, (collectBlindProbes S T rem _tr).length ≤ rem
  | 0, _ => Nat.le_refl 0
  | rem + 1, _ => Nat.succ_le_succ (collectBlindProbes_length_le S T rem _)

private theorem exists_fresh_lt_succ {B : Nat} {L : List Nat} (hL : L.length ≤ B) :
    ∃ w₀ : Nat, w₀ < B + 1 ∧ w₀ ∉ L := by
  by_contra hall
  push Not at hall
  have hsub : List.range (B + 1) ⊆ L := by
    intro x hx
    exact hall x (List.mem_range.mp hx)
  have hnd : (List.range (B + 1)).Nodup := List.nodup_range
  have hlen_le : ∀ l₁ l₂ : List Nat, l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length := by
    intro l₁ l₂ hl1 hs
    induction l₁ generalizing l₂ with
    | nil => exact Nat.zero_le _
    | cons a tl ih =>
        obtain ⟨ha_notin, htl_nd⟩ := List.nodup_cons.mp hl1
        have ha_in : a ∈ l₂ := hs List.mem_cons_self
        have ih' := ih (l₂.erase a) htl_nd fun x hx =>
          (List.mem_erase_of_ne fun heq => ha_notin (by subst heq; exact hx)).mpr (hs (List.mem_cons_of_mem a hx))
        have her := List.length_erase_of_mem ha_in
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in
        rw [List.length_cons]; omega
  have hle := hlen_le (List.range (B + 1)) L hnd hsub
  rw [List.length_range] at hle
  exact Nat.not_succ_le_self B (Nat.le_trans hle hL)

private theorem runInteractiveStudent_none_of_not_mem (S : InteractiveStudent)
    (T : KreiselNCI.Transcript → Nat → Nat) (w₀ : Nat) :
    ∀ rem tr, w₀ ∉ collectBlindProbes S T rem tr →
      runInteractiveStudent S (fun w _ => decide (w = w₀)) T rem tr = none
  | 0, _, _ => rfl
  | rem + 1, tr, hnotin => by
      rw [collectBlindProbes, List.mem_cons, not_or] at hnotin
      have hf : decide (S.propose tr = w₀) = false :=
        decide_eq_false (Ne.symm hnotin.1)
      simp only [runInteractiveStudent, hf, Bool.false_eq_true, ↓reduceIte]
      exact runInteractiveStudent_none_of_not_mem S T w₀ rem _ hnotin.2

/-- **Bound-Essentiality Theorem (`kpt_unbounded_defeats_any_fixed_round_bound`):**
Without an *a-priori* bound `K` fixed before choosing `(R, T)`, every fixed round
budget `B` and every adaptive `B`-round Student `S` is defeated by an explicit
decidable relation `R` satisfying `∃ w < B + 1, ∀ y, R w y = true` (hence
`∃ w : Nat, ∀ y : Nat, R w y = true`), explaining why `KPT`'s fixed-arity finite
cover requires `w < K` up front. -/
theorem kpt_unbounded_defeats_any_fixed_round_bound (S : InteractiveStudent) (B : Nat) :
    ∃ (R : Nat → Nat → Bool) (T : KreiselNCI.Transcript → Nat → Nat),
      (∃ w < B + 1, ∀ y : Nat, R w y = true) ∧
      (∃ w : Nat, ∀ y : Nat, R w y = true) ∧
      runInteractiveStudent S R T B [] = none := by
  let T0 : KreiselNCI.Transcript → Nat → Nat := fun _ _ => 0
  obtain ⟨w₀, hw₀_lt, hw₀_notin⟩ :=
    exists_fresh_lt_succ (collectBlindProbes_length_le S T0 B [])
  refine ⟨fun w _ => decide (w = w₀), T0, ?_, ?_,
    runInteractiveStudent_none_of_not_mem S T0 w₀ B [] hw₀_notin⟩
  · exact ⟨w₀, hw₀_lt, fun _ => decide_eq_true rfl⟩
  · exact ⟨w₀, fun _ => decide_eq_true rfl⟩

/-- **`KPT` Bounded-vs-Unbounded Contrast & `KreiselNCI` Bridge:**
Combines (1) constructive `≤ K`-round `KPT` witnessing whenever `w < K` is fixed
ahead of time, (2) `kpt_unbounded_defeats_any_fixed_round_bound` for arbitrary `B`,
(3) `KreiselNCI`'s computable global refuter for `satCert` under `¬InP satWord`,
and (4) `KreiselNCI`'s `Peano`-uncertifiable semantic controller range bound. -/
theorem kpt_finite_bound_essential [Entailment.Consistent Peano] (K : Nat) :
    -- (1) A priori bound `K` gives uniform `≤ K`-round extraction over ALL `(R, x, T)`:
    (∀ (R : Unit → Fin K → Nat → Bool),
      (∃ i : Fin K, ∀ y : Nat, R () i y = true) →
      ∀ T : KPTTeacher K Nat, ∃ i tr, kptStudent R () T = some (i, tr) ∧
        tr.length < K ∧ R () i (T tr i) = true) ∧
    -- (2) Any fixed round budget `B` fails for unbounded `∃ w : Nat, ∀ y, R w y = true`:
    (∀ (S : InteractiveStudent) (B : Nat),
      ∃ (R : Nat → Nat → Bool) (T : KreiselNCI.Transcript → Nat → Nat),
        (∃ w : Nat, ∀ y : Nat, R w y = true) ∧
        runInteractiveStudent S R T B [] = none) ∧
    -- (3) Unbounded `satCert` (`N02`): if `¬InP satWord`, a computable refuter beats every `w`:
    ((¬SATCertificate.InP SATCertificate.satWord) →
      ∃ g : Nat → Nat, Computable g ∧ ∀ w : Nat, KreiselNCI.satRunBoolCheck w (g w) = false) ∧
    -- (4) `N03`: `Peano` cannot prove `rangeBound K` even for a controller with `∀ g, w ≤ K`:
    ((∀ g : Nat → Nat, ∃ w d, (w, d) ∈ KreiselNCI.obstructionOracleController.run g ∧
        PNP.FiniteObstruction.challengeMatrix w (g w) ∧ w ≤ K) ∧
      Peano ⊬ PNP.FiniteObstruction.rangeBound K) := by
  refine ⟨fun R hex T =>
      let ⟨i, tr, hres, _, hlen, hok⟩ := kpt_bounded_student_teacher_extraction R () hex T
      ⟨i, tr, hres, hlen, hok⟩,
    fun S B =>
      let ⟨R, T, _, hex, hnone⟩ := kpt_unbounded_defeats_any_fixed_round_bound S B
      ⟨R, T, hex, hnone⟩,
    KreiselNCI.sat_total_computable_refuter_of_not_inP,
    KreiselNCI.obstructionOracleController_range_true_but_pa_uncertifiable K⟩

/-- `KPT` finite-candidate cover specialization to `coSatCert`: if a finite candidate list
`candidates : Fin K → Nat` covers every challenge tuple `xs : Fin K → Word`, then at least one
candidate `candidates i` is a genuine polynomial-bounded `coSat` proof system (`!satWord ∈ NP`). -/
theorem coSat_finite_cover_implies_inNP_coSatWord {K : Nat} (candidates : Fin K → Nat)
    (hcover : ∀ xs : Fin K → BinaryMachine.Word, ∃ i : Fin K,
      ((!SATCertificate.satWord (xs i)) = true ↔
        ∃ ws : BinaryMachine.Word,
          ws.length = coWitCoeff (candidates i) * ((xs i).length + 1) ^ coWitExp (candidates i) ∧
          BinaryMachine.evaluate (BinaryMachine.decodeProgram (coProg (candidates i)))
            (xs i ++ ws)
            (coTimeCoeff (candidates i) * ((xs i).length + 1) ^ coTimeExp (candidates i)) =
            some true)) :
    SATCertificate.InNP (fun x => !SATCertificate.satWord x) := by
  let R (i : Fin K) (x : BinaryMachine.Word) : Prop :=
    ((!SATCertificate.satWord x) = true ↔
      ∃ ws : BinaryMachine.Word,
        ws.length = coWitCoeff (candidates i) * (x.length + 1) ^ coWitExp (candidates i) ∧
        BinaryMachine.evaluate (BinaryMachine.decodeProgram (coProg (candidates i))) (x ++ ws)
          (coTimeCoeff (candidates i) * (x.length + 1) ^ coTimeExp (candidates i)) = some true)
  obtain ⟨i, hi⟩ := (FiniteCover.rectangle_iff R).mp hcover
  exact coSatExists_nat_iff.mp ⟨candidates i, (coSatCert_nat_iff (candidates i)).mpr hi⟩

/-- Counterexample converse for `coSatCert`: if `¬InNP (!satWord)` (`NP ≠ coNP`),
every candidate proof-system index `w : Nat` has a concrete counterexample word `xs : Word`. -/
theorem coSat_counterexample_refuter_of_not_coNP
    (hnot : ¬SATCertificate.InNP (fun x => !SATCertificate.satWord x)) :
    ∀ w : Nat, ∃ xs : BinaryMachine.Word,
      ¬((!SATCertificate.satWord xs) = true ↔
        ∃ ws : BinaryMachine.Word,
          ws.length = coWitCoeff w * (xs.length + 1) ^ coWitExp w ∧
          BinaryMachine.evaluate (BinaryMachine.decodeProgram (coProg w)) (xs ++ ws)
            (coTimeCoeff w * (xs.length + 1) ^ coTimeExp w) = some true) := by
  intro w
  by_contra hall
  push Not at hall
  exact hnot (coSatExists_nat_iff.mp ⟨w, (coSatCert_nat_iff w).mpr hall⟩)

end KPTBoundedExtraction

end PNP.CoNPQuestionsAndKPT

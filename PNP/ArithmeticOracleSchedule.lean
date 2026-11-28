import PNP.ArithmeticCircuitClosure
import PNP.CircuitClosureCollapse
import PNP.ConstructivePrenex
import PNP.WitnessBoundedSwitch
import PNP.OracleTrigger
import PNP.ArithmeticPowerLaws

/-!
# Uniform `𝗜𝚺₁`/`Peano` Internalization of `OracleFiniteSchedule` & Specified-Clock Oracle Switch (`PNP.ArithmeticOracleSchedule`)

This module internalizes `PNP.OracleFiniteSchedule` over `CircuitClosureOracle.bstar`
uniformly inside `𝗜𝚺₁` and `Peano`, and instantiates the specified-clock
witness-bounded oracle consistency switch:

1. **Schedule Resource Operations in `𝗜𝚺₁`/`Peano`**: Internalizes HFS table
   prepending (`consTable`), max-length tracking (`maxLenHFS`), protection
   thresholds (`protectionVal`), fresh-block lengths (`freshLengthVal`),
   candidate fresh words (`candWord`), first-unqueried-word selection
   (`chooseVal`), internal pigeonhole (`chooseVal_ne_zero`), and proves exact
   agreement with the standard `Nat` definitions.
2. **Abstract-Parameterized `PR.Blueprint` for `OracleFiniteSchedule`**:
   Internalizes the finite diagonalization schedule (`scheduleBlueprint`,
   `scheduleState`, `scheduleFamilyVal`, `scheduleFamilyDef`), establishes
   uniform structural, prefix-agreement, and forward-robustness invariants in
   `𝗜𝚺₁`, proves single-stage and uniform indexed-candidate defeat in `Peano`
   (including for nonstandard parameters), and verifies `Nat` correspondence.
3. **Specified-Clock Witness-Bounded Oracle Consistency Switch & `PrenexBounded` Normal Form**:
   Defines the primitive-recursive oracle `specifiedSwitchedOracle` (equal to
   `bstar` on `Nat` under `Consistent Peano`) and its `Δ₁` arithmetic formula
   `specifiedSwitchedOracleDef`. Proves `Peano ⊢ ∃¹ certSpec` while no standard
   `(e, c, k)` witness is `Peano`-provable under `Consistent Peano`, normalizes
   `certSpec` choice-freely into `PrenexBounded` form `certSpecPrenex`, and
   derives the faithful and negative-translation `StandardRoot.Heyting`
   unprovability and non-stability consequences.
-/
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

namespace PNP.ArithmeticOracleSchedule

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws
open PNP.WordNormalization PNP.HFSWordTable PNP.ArithmeticOracleCore PNP.ArithmeticCircuitClosure
open PNP.CircuitClosureOracle (bstar bstar_primrec)
open LogicalConnective.Prop Bounding.HierarchySymbol
open LogicalConnective (HomClass)
open LogicalConnective.HomClass (map_and map_or map_imply map_iff)
open FirstOrder.Semiformula (Evalb eval_all eval_ex eval_substs eval_operator eval_bexsLT eval_ballLT eval_bexsLTSucc eval_ballLTSucc)
open Matrix (comp₁ comp₂ comp₃ comp₄ cons_val_zero cons_val_one cons_val_succ fun_eq_vec_one fun_eq_vec_two fun_eq_vec_three fun_eq_vec_four constant_eq_singleton)
open Semiterm (val_operator val_bvar)

local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩
private theorem fun_eq_vec_five {α : Type*} (v : Fin 5 → α) : v = ![v 0, v 1, v 2, v 3, v 4] :=
  funext fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
private theorem comp5 {α β : Type*} (f : α → β) (a b c d e : α) : f ∘ ![a, b, c, d, e] = ![f a, f b, f c, f d, f e] := by
  rw [fun_eq_vec_five (f ∘ _)]; rfl

section FastH
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {Γ : SigmaPiDelta} {k : Nat} {a b : (Fin k → V) → V}
private abbrev HPred (Γ : SigmaPiDelta) {k : Nat} (P : (Fin k → V) → Prop) := (mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P
private abbrev S1Fun {k : Nat} (f : (Fin k → V) → V) := 𝚺ᴬ₁.DefinableFunction f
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
private abbrev pS1 {P : V → Prop} [𝚺ᴬ₁-Predicate[V] P] : S1Fun a → HPred 𝚺 (fun v => P (a v)) := DefinablePred.comp inferInstance
private theorem pE : S1Fun a → S1Fun b → HPred Γ (fun v => a v = b v) := DefinableRel.comp DefinableRel.eq
private theorem pL : S1Fun a → S1Fun b → HPred Γ (fun v => a v < b v) := DefinableRel.comp DefinableRel.lt
private theorem pLe (ha : S1Fun a) (hb : S1Fun b) : HPred Γ (fun v => a v ≤ b v) :=
  (show (fun v => ¬b v < a v) = _ from funext fun _ => propext not_lt) ▸ pNot (pL hb ha)
private theorem pD2 {P : V → V → Prop} [h : 𝚫ᴬ₁-Relation[V] P] : S1Fun a → S1Fun b → HPred Γ (fun v => P (a v) (b v)) := DefinableRel.comp h.of_deltaOne
local instance : 𝚺ᴬ₁-Function₁[V] (π₁ ·) := (inferInstance : 𝚺ᴬ₀-Function₁[V] (π₁ ·) via pi₁Def).to_definable.of_zero
local instance : 𝚺ᴬ₁-Function₁[V] (π₂ ·) := (inferInstance : 𝚺ᴬ₀-Function₁[V] (π₂ ·) via pi₂Def).to_definable.of_zero
private theorem def5 {F : 𝚺ᴬ₁.Semisentence 5} {fn : V → V → V → V → V}
    (h : ∀ a b c d e : V, F.val.Evalb ![a, b, c, d, e] ↔ a = fn b c d e) (w : Fin 5 → V) :
    F.val.Evalb w ↔ w 0 = fn (w 1) (w 2) (w 3) (w 4) := by rw [fun_eq_vec_five w]; exact h _ _ _ _ _
private theorem oEq (w : Fin 2 → V) : (FirstOrder.Semiformula.Operator.Eq.eq (L := ℒₒᵣ)).val w ↔ w 0 = w 1 := by rw [fun_eq_vec_two w]; simp
private theorem oLt (w : Fin 2 → V) : (FirstOrder.Semiformula.Operator.LT.lt (L := ℒₒᵣ)).val w ↔ w 0 < w 1 := by rw [fun_eq_vec_two w]; simp
private theorem oLe (w : Fin 2 → V) : (FirstOrder.Semiformula.Operator.LE.le (L := ℒₒᵣ)).val w ↔ w 0 ≤ w 1 := by rw [fun_eq_vec_two w]; simp
private theorem oAdd (w : Fin 2 → V) : (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val w = w 0 + w 1 := by rw [fun_eq_vec_two w]; simp
private theorem oMul (w : Fin 2 → V) : (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val w = w 0 * w 1 := by rw [fun_eq_vec_two w]; simp
private theorem oZ (w : Fin 0 → V) : (Semiterm.Operator.Zero.zero (L := ℒₒᵣ)).val w = 0 := by rw [Matrix.empty_eq w]; simp
private theorem oO (w : Fin 0 → V) : (Semiterm.Operator.One.one (L := ℒₒᵣ)).val w = 1 := by rw [Matrix.empty_eq w]; simp
private theorem oN (n : Nat) (w : Fin 0 → V) : (Semiterm.Operator.numeral ℒₒᵣ n).val w = (n : V) := by rw [Matrix.empty_eq w]; simp [numeral_eq_natCast]
private theorem lh_z : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
private theorem not_lt0 {x : V} {P : Prop} (h : x < 0) : P := (not_lt_of_ge (Arithmetic.zero_le x) h).elim
private theorem lt_sc {i m : V} (h : i < m + 1) : i < m ∨ i = m := le_iff_lt_or_eq.mp (lt_succ_iff_le.mp h)
private theorem succ_ne0 {x : V} (h : x ≠ 0) : ∃ y, x = y + 1 := (zero_or_succ x).resolve_left h
private theorem b01_cases {x : V} (h : x < 2) : x = 0 ∨ x = 1 := le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp h)
end FastH

/-! ## Section 1: Schedule Resource Operations in `𝗜𝚺₁` and `Peano` -/

section ScheduleResources

section ModelISigma1
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `power 2 n` agrees with `Exp.exp n` in every `𝗜𝚺₁` model `V`. -/
theorem power_two_eq_exp (n : V) : power 2 n = Exp.exp n := by
  induction n using ISigma1.sigma1_succ_induction
  · exact pE (f2 (fc 2) (fv 0)) (f1 (fv 0))
  case zero => simp
  case succ n ih => rw [power_succ, ih, exp_succ, mul_comm]

/-- Prepend a single HFS element `q` to the front of HFS sequence `S`. -/
noncomputable def consTable (q S : V) : V :=
  concatSeqIter ((0 : V) ⁀' q) S (lh S)

/-- `𝚺ᴬ₁` graph formula for `consTable`. -/
def consTableDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “res q S. ∃ u l, !seqConsDef u 0 q ∧ !lhDef l S ∧ !concatSeqIterDef res l u S”

/-- Semantic characterization of `consTableDef` as `res = consTable q S`. -/
@[simp] theorem consTableDef_eval (res q S : V) :
    consTableDef.val.Evalb ![res, q, S] ↔ res = consTable q S := by
  simp [consTableDef, consTable]

instance consTable_defined : 𝚺ᴬ₁-Function₂[V] consTable via consTableDef :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact consTableDef_eval _ _ _
instance consTable_definable : 𝚺ᴬ₁-Function₂[V] consTable := consTable_defined.to_definable

private theorem lh_singleton_zero (q : V) : lh ((0 : V) ⁀' q) = 1 := by simpa [lh_z] using sequence_zero.lh_seqCons q

/-- `consTable q S` is always a valid HFS sequence. -/
theorem consTable_seq (q S : V) : Seq (consTable q S) := concatSeqIter_seq (sequence_zero.seqCons q) S (lh S)

/-- Prepending `q` to `S` increases sequence length by `1`. -/
@[simp] theorem consTable_lh (q S : V) : lh (consTable q S) = lh S + 1 := by
  rw [consTable, concatSeqIter_lh (sequence_zero.seqCons q), lh_singleton_zero, add_comm]

/-- Index `0` of `consTable q S` is `q`. -/
@[simp] theorem consTable_znth_zero (q S : V) : znth (consTable q S) 0 = q := by
  rw [consTable, concatSeqIter_znth_left (sequence_zero.seqCons q) S (lh S) 0 (by rw [lh_singleton_zero]; exact Arithmetic.zero_lt_one)]
  simpa [lh_z] using znth_append_last sequence_zero q

/-- Index `i + 1` of `consTable q S` is `znth S i` for `i < lh S`. -/
@[simp] theorem consTable_znth_succ (q S : V) {i : V} (hi : i < lh S) : znth (consTable q S) (i + 1) = znth S i := by
  rw [consTable, show i + 1 = lh ((0 : V) ⁀' q) + i by rw [lh_singleton_zero, add_comm]]
  exact concatSeqIter_znth_right (sequence_zero.seqCons q) S (lh S) i hi

/-- Table membership in `consTable q S` holds iff `q = norm y` or `TableMem S y`. -/
theorem tableMem_consTable {S : V} (hS : Seq S) (q y : V) : TableMem (consTable q S) y ↔ q = norm y ∨ TableMem S y := by
  simp only [TableMem, consTable_seq q S, consTable_lh q S, hS, true_and]
  exact ⟨fun hx => hx.elim fun i hi => (zero_or_succ i).elim
      (fun h => Or.inl ((consTable_znth_zero q S).symm.trans (h ▸ hi.2)))
      fun hj => hj.elim fun j hje => let hj' := add_lt_add_iff_right 1 |>.mp (hje ▸ hi.1)
        Or.inr ⟨j, hj', (consTable_znth_succ q S hj').symm.trans (hje ▸ hi.2)⟩,
    fun h => h.elim (fun hq => ⟨0, lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _), (consTable_znth_zero q S).trans hq⟩)
      fun hx => hx.elim fun j hj => ⟨j + 1, add_lt_add_left hj.1 1, (consTable_znth_succ q S hj.1).trans hj.2⟩⟩

/-- Maximum of two arithmetic elements via its `𝚺ᴬ₀` graph. -/
noncomputable def maxVal (a b : V) : V := max a b

/-- `maxVal a b` is definitionally `max a b`. -/
@[simp] theorem maxVal_eq (a b : V) : maxVal a b = max a b := rfl

/-- `𝚺ᴬ₀` graph formula for `maxVal`. -/
def maxValDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “m a b. (a ≤ b ∧ m = b) ∨ (b < a ∧ m = a)”

/-- Semantic characterization of `maxValDef` as `m = max a b`. -/
@[simp] theorem maxValDef_eval (m a b : V) :
    maxValDef.val.Evalb ![m, a, b] ↔ m = max a b := by
  rcases le_or_gt a b with hle | hgt
  · simp [maxValDef, hle, not_lt_of_ge hle, max_eq_right hle]
  · simp [maxValDef, hgt, not_le_of_gt hgt, max_eq_left (le_of_lt hgt)]

instance maxVal_defined : 𝚺ᴬ₀-Function₂[V] maxVal via maxValDef :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact maxValDef_eval _ _ _
instance maxVal_definable : 𝚺ᴬ₀-Function₂[V] maxVal := maxVal_defined.to_definable

/-- Maximum HFS entry length across a query-transcript sequence. -/
def maxLenBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “m tr. m = 0”
  succ := .mkSigma “u m i tr. ∃ q lq, !znthDef q tr i ∧ !lhDef lq q ∧ !maxValDef u m lq”

/-- `PR.Construction` realizing `maxLenBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def maxLenConstruction : PR.Construction V maxLenBlueprint where
  zero := fun _ => 0
  succ := fun p i m => max m (lh (znth (p 0) i))
  zero_defined := .mk fun _ => by simp [maxLenBlueprint]
  succ_defined := .mk fun _ => by simp [maxLenBlueprint]

/-- Maximum HFS sequence length among the first `k` entries of `tr`. -/
noncomputable def maxLenIter (tr k : V) : V := maxLenConstruction.result ![tr] k
/-- `𝚺ᴬ₁` graph formula for `fun k tr => maxLenIter tr k`. -/
def maxLenIterDef : 𝚺ᴬ₁.Semisentence 3 := maxLenBlueprint.resultDef

instance maxLenIter_defined : 𝚺ᴬ₁-Function₂[V] (fun k tr => maxLenIter tr k) via maxLenIterDef :=
  .mk fun _ => by simp [maxLenIterDef, maxLenConstruction.result_defined_iff]; rfl
/-- Argument-reordered `𝚺ᴬ₁` graph formula for `maxLenIter`. -/
def maxLenIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := maxLenIterDef.rew (Rew.subst ![#0, #2, #1])
instance maxLenIter_ordered_defined : 𝚺ᴬ₁-Function₂[V] maxLenIter via maxLenIterOrderedDef :=
  .mk fun _ => by simp [maxLenIterOrderedDef]
instance maxLenIter_definable : 𝚺ᴬ₁-Function₂[V] maxLenIter := maxLenIter_ordered_defined.to_definable

/-- Base case `maxLenIter tr 0 = 0`. -/
@[simp] theorem maxLenIter_zero (tr : V) : maxLenIter tr 0 = 0 := by
  simp [maxLenIter, maxLenConstruction]
/-- Step law `maxLenIter tr (k + 1) = max (maxLenIter tr k) (lh (znth tr k))`. -/
@[simp] theorem maxLenIter_succ (tr k : V) :
    maxLenIter tr (k + 1) = max (maxLenIter tr k) (lh (znth tr k)) := by
  simp [maxLenIter, maxLenConstruction]

/-- Maximum entry length across all `lh tr` entries of HFS sequence `tr`. -/
noncomputable def maxLenHFS (tr : V) : V := maxLenIter tr (lh tr)

/-- `𝚺ᴬ₁` graph formula for `maxLenHFS`. -/
def maxLenHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “m tr. ∃ l, !lhDef l tr ∧ !maxLenIterDef m l tr”

/-- Semantic characterization of `maxLenHFSDef` as `m = maxLenHFS tr`. -/
@[simp] theorem maxLenHFSDef_eval (m tr : V) :
    maxLenHFSDef.val.Evalb ![m, tr] ↔ m = maxLenHFS tr := by
  simp [maxLenHFSDef, maxLenHFS]

instance maxLenHFS_defined : 𝚺ᴬ₁-Function₁[V] maxLenHFS via maxLenHFSDef :=
  .mk fun v => by rw [fun_eq_vec_two v]; exact maxLenHFSDef_eval _ _
instance maxLenHFS_definable : 𝚺ᴬ₁-Function₁[V] maxLenHFS := maxLenHFS_defined.to_definable

/-- For every `i < k`, `lh (znth tr i) ≤ maxLenIter tr k`. -/
theorem lh_znth_le_maxLenIter (tr : V) : ∀ k i, i < k → lh (znth tr i) ≤ maxLenIter tr k := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · exact pAll (pI (pL (fv 0) (fv 1)) (pLe (f1 (f2 (fc tr) (fv 0))) (f2 (fc tr) (fv 1))))
  case zero => intro _ hi; exact not_lt0 hi
  case succ k ih =>
    intro i hi; rw [maxLenIter_succ]
    exact (lt_sc hi).elim (fun hlt => (ih i hlt).trans (le_max_left _ _)) (fun h => h ▸ le_max_right _ _)

/-- Internalized `FreshBlock.protection L n asked = max L (max (n + 1) (maxLength asked))`. -/
noncomputable def protectionVal (L n tr : V) : V :=
  max L (max (n + 1) (maxLenHFS tr))

/-- `𝚺ᴬ₁` graph formula for `protectionVal`. -/
def protectionValDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “res L n tr. ∃ ml m1, !maxLenHFSDef ml tr ∧ !maxValDef m1 (n + 1) ml ∧ !maxValDef res L m1”

/-- Semantic characterization of `protectionValDef` as `res = protectionVal L n tr`. -/
@[simp] theorem protectionValDef_eval (res L n tr : V) :
    protectionValDef.val.Evalb ![res, L, n, tr] ↔ res = protectionVal L n tr := by
  simp [protectionValDef, protectionVal]

instance protectionVal_defined : 𝚺ᴬ₁-Function₃[V] protectionVal via protectionValDef :=
  .mk fun v => by rw [fun_eq_vec_four v]; exact protectionValDef_eval _ _ _ _
instance protectionVal_definable : 𝚺ᴬ₁-Function₃[V] protectionVal := protectionVal_defined.to_definable

/-- `protectionVal L n tr` is at least the previous threshold `L`. -/
theorem protectionVal_old (L n tr : V) : L ≤ protectionVal L n tr := le_max_left _ _

/-- `protectionVal L n tr` is at least `n + 1` (covering fresh block words of length `n + 1`). -/
theorem protectionVal_block (L n tr : V) : n + 1 ≤ protectionVal L n tr :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- `protectionVal L n tr` upper-bounds `lh q` for every word `q` appearing in trace `tr`. -/
theorem protectionVal_trace {L n tr q : V} (hq : Word q) (hm : TableMem tr q) :
    lh q ≤ protectionVal L n tr := by
  obtain ⟨_, i, hi, hzi⟩ := hm
  have h1 : lh q = lh (znth tr i) := by rw [hzi, norm_of_word hq]
  exact (h1 ▸ lh_znth_le_maxLenIter tr (lh tr) i hi).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- Internalized `OracleCircuitFresh.freshLength c k p L = FreshBlock.freshLength 16 2 c k p L`. -/
noncomputable def freshLengthVal (c k p L : V) : V :=
  power 2 (2 * (c * power 17 k + 2 * k + max p (L + 1) + 2))

/-- `𝚺ᴬ₁` graph formula for `freshLengthVal`. -/
def freshLengthValDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “n c k p L. ∃ p17 mx, !powerDef p17 k 17 ∧ !maxValDef mx p (L + 1) ∧
    !powerDef n (2 * (c * p17 + 2 * k + mx + 2)) 2”

/-- Semantic characterization of `freshLengthValDef`. -/
@[simp] theorem freshLengthValDef_eval (n c k p L : V) :
    freshLengthValDef.val.Evalb ![n, c, k, p, L] ↔ n = freshLengthVal c k p L := by
  simp [freshLengthValDef, freshLengthVal, numeral_eq_natCast]

/-- `𝚺ᴬ₁`-definability witness for `freshLengthVal` via `freshLengthValDef`. -/
theorem freshLengthVal_defined :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => freshLengthVal (v 0) (v 1) (v 2) (v 3))
      freshLengthValDef :=
  .mk fun v => by rw [fun_eq_vec_five v]; exact freshLengthValDef_eval _ _ _ _ _

/-- Core resource guarantees of `freshLengthVal`: `p ≤ n`, `L < n`, and `clock j (testCircuitHFS n) < Exp.exp n`. -/
theorem freshLengthVal_spec (j p L : V) :
    let n := freshLengthVal (coefficient j) (exponent j) p L
    p ≤ n ∧ L < n ∧ clock j (testCircuitHFS n) < Exp.exp n := by
  set c := coefficient j; set k := exponent j; set n := freshLengthVal c k p L
  have hdom : max p (L + 1) ≤ n ∧ c * power 17 k * power (n + 1) (2 * k) < power 2 n :=
    explicit_domination (c * power 17 k) (2 * k) (max p (L + 1))
  refine ⟨(le_max_left p (L + 1)).trans hdom.1, lt_of_lt_of_le (lt_add_one L) ((le_max_right p (L + 1)).trans hdom.1), ?_⟩
  rw [← power_two_eq_exp]
  have hlen : WordNormalization.length (testCircuitHFS n) + 1 ≤ 17 * power (n + 1) 2 := by
    rw [length_of_word (testCircuitHFS_word n),
      show power (n + 1) 2 = (n + 1) * (n + 1) by rw [show (2 : V) = (0 + 1) + 1 by norm_num, power_succ, power_succ, power_zero, one_mul],
      show 17 * ((n + 1) * (n + 1)) = (16 * (n + 1) * (n + 1) + 1) + (n * n + 2 * n) by ring]
    exact (add_le_add_left (testCircuitHFS_length_bound n) 1).trans le_self_add
  exact lt_of_le_of_lt ((Arithmetic.mul_le_mul_left (power_base_mono hlen k)).trans_eq
    (by rw [mul_power, ← power_mul, mul_assoc])) hdom.2

/-- Guard lower bound `p ≤ length (testCircuitHFS (freshLengthVal ...))`. -/
theorem freshLengthVal_input_guard (j p L : V) :
    p ≤ WordNormalization.length (testCircuitHFS (freshLengthVal (coefficient j) (exponent j) p L)) := by
  set n := freshLengthVal (coefficient j) (exponent j) p L
  rw [length_of_word (testCircuitHFS_word n), testCircuitHFS_lh,
    show n * n + 9 * n + 15 = n + (n * n + 8 * n + 15) by ring]
  exact (freshLengthVal_spec j p L).1.trans le_self_add

/-- Candidate fresh block word `true :: bits n m` (`1` prepended to `bitsHFS n m`). -/
noncomputable def candWord (n m : V) : V := prependBit 1 (bitsHFS n m)

/-- `𝚺ᴬ₁` graph formula for `candWord`. -/
def candWordDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “q n m. ∃ z, !bitsHFSDef z n m ∧ !prependBitDef q 1 z”

/-- Semantic characterization of `candWordDef` as `q = candWord n m`. -/
@[simp] theorem candWordDef_eval (q n m : V) :
    candWordDef.val.Evalb ![q, n, m] ↔ q = candWord n m := by
  simp [candWordDef, candWord]

instance candWord_defined : 𝚺ᴬ₁-Function₂[V] candWord via candWordDef :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact candWordDef_eval _ _ _
instance candWord_definable : 𝚺ᴬ₁-Function₂[V] candWord := candWord_defined.to_definable

/-- Every `candWord n m` is a valid binary HFS `Word`. -/
theorem candWord_word (n m : V) : Word (candWord n m) := prependBit_word 1 (bitsHFS n m)

/-- Every `candWord n m` has exact HFS length `n + 1`. -/
@[simp] theorem candWord_lh (n m : V) : lh (candWord n m) = n + 1 := by
  rw [candWord, prependBit_lh one_lt_two, length_of_word (bitsHFS_word n m), bitsHFS_lh, add_comm]

/-- Every `candWord n m` starts with leading bit `1` (`true`, in the reserved table prefix). -/
theorem candWord_znth_zero (n m : V) : znth (candWord n m) 0 = 1 :=
  prependBit_znth_zero one_lt_two (bitsHFS n m)

/-- `candWord n` is injective on indices `m < Exp.exp n`. -/
theorem candWord_inj {n m₁ m₂ : V} (h₁ : m₁ < Exp.exp n) (h₂ : m₂ < Exp.exp n)
    (heq : candWord n m₁ = candWord n m₂) : m₁ = m₂ := by
  refine mem_ext fun i => ?_
  by_cases hi : i < n
  · have hl {m : V} : i < WordNormalization.length (bitsHFS n m) := by simpa [length_of_word (bitsHFS_word n m)] using hi
    have hz : znth (bitsHFS n m₁) i = znth (bitsHFS n m₂) i := by
      simpa [candWord, prependBit_znth_succ one_lt_two _ (hl (m := m₁)), prependBit_znth_succ one_lt_two _ (hl (m := m₂)),
        norm_of_word (bitsHFS_word n m₁), norm_of_word (bitsHFS_word n m₂)] using congrArg (fun w => znth w (1 + i)) heq
    rw [bitsHFS_znth m₁ n i hi, bitsHFS_znth m₂ n i hi] at hz
    by_cases hm₁ : i ∈ m₁ <;> by_cases hm₂ : i ∈ m₂ <;> simp_all
  · exact iff_of_false (fun hm => hi (lt_exp_iff.mp h₁ i hm)) (fun hm => hi (lt_exp_iff.mp h₂ i hm))

/-- Bounded first-match search over `m < fuel + 1` for an unqueried `candWord n m`
(`0` represents `none`, `q + 1` represents `some q`), parameterized over abstract `CW`. -/
def chooseBlueprintOf (CW : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 2 where
  zero := .mkSigma “res n tr. res = 0”
  succ := .mkSigma “u z m n tr. (z ≠ 0 ∧ u = z) ∨
    (z = 0 ∧ ∃ q, !CW q n m ∧
      ((!tableMemDef tr q ∧ u = 0) ∨ (¬!tableMemDef tr q ∧ u = q + 1)))”

open scoped Classical in
/-- `PR.Construction` realizing `chooseBlueprintOf CW` for any `𝚺ᴬ₁`-definable candidate generator `CWVal`. -/
noncomputable def chooseConstructionOf (CWVal : V → V → V) (CW : 𝚺ᴬ₁.Semisentence 3)
    (hCW : 𝚺ᴬ₁-Function₂[V] CWVal via CW) : PR.Construction V (chooseBlueprintOf CW) where
  zero := fun _ => 0
  succ := fun p m z => if z = 0 then if TableMem (p 1) (CWVal (p 0) m) then 0 else CWVal (p 0) m + 1 else z
  zero_defined := .mk fun _ => by simp [chooseBlueprintOf]
  succ_defined := .mk fun v => by
    refine Iff.trans (b := (v 1 ≠ 0 ∧ v 0 = v 1) ∨
        (v 1 = 0 ∧ ∃ q, q = CWVal (v 3) (v 2) ∧ ((TableMem (v 4) q ∧ v 0 = 0) ∨ (¬TableMem (v 4) q ∧ v 0 = q + 1))))
      (by simp only [chooseBlueprintOf, Evalb, Semiformula.val_mkSigma, eval_ex, map_or, map_and, HomClass.map_neg,
        eval_substs, eval_operator, oEq, or_eq, and_eq, neg_eq, tableMem_defined.iff, hCW.iff]; exact Iff.rfl) ?_
    by_cases hz : v 1 = 0
    · by_cases hm : TableMem (v 4) (CWVal (v 3) (v 2)) <;> simp [hz, hm]
    · simp [hz]

/-- `𝚺ᴬ₁` graph formula for `fun k n tr => chooseIter n tr k`. -/
def chooseIterDef : 𝚺ᴬ₁.Semisentence 4 := (chooseBlueprintOf candWordDef).resultDef
private noncomputable abbrev chCW := chooseConstructionOf (V := V) candWord candWordDef candWord_defined
/-- Bounded scan over `m < k` returning `0` if all `candWord n m` are in `tr`, or `q + 1` for the first unqueried `q = candWord n m`. -/
noncomputable def chooseIter (n tr k : V) : V := chCW.result ![n, tr] k
instance chooseIter_defined : 𝚺ᴬ₁-Function₃[V] (fun k n tr => chooseIter n tr k) via chooseIterDef :=
  .mk fun _ => by simp [chooseIterDef, chooseIter, chCW.result_defined_iff]; rfl
/-- Argument-reordered `𝚺ᴬ₁` graph formula for `chooseIter`. -/
def chooseIterOrderedDef : 𝚺ᴬ₁.Semisentence 4 := chooseIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance chooseIter_ordered_defined : 𝚺ᴬ₁-Function₃[V] chooseIter via chooseIterOrderedDef := .mk fun _ => by simp [chooseIterOrderedDef]
instance chooseIter_definable : 𝚺ᴬ₁-Function₃[V] chooseIter := chooseIter_ordered_defined.to_definable
/-- Base case `chooseIter n tr 0 = 0`. -/
@[simp] theorem chooseIter_zero (n tr : V) : chooseIter n tr 0 = 0 := chCW.result_zero ![n, tr]
open scoped Classical in
/-- Step law for `chooseIter n tr (m + 1)`. -/
theorem chooseIter_succ (n tr m : V) :
    chooseIter n tr (m + 1) = if chooseIter n tr m = 0 then if TableMem tr (candWord n m) then 0 else candWord n m + 1 else chooseIter n tr m := by
  unfold chooseIter; rw [chCW.result_succ]; rfl

/-- First-unqueried candidate word search over `m ≤ fuel` (`chooseIter n tr (fuel + 1)`). -/
noncomputable def chooseVal (n fuel tr : V) : V := chooseIter n tr (fuel + 1)

/-- Abstract `𝚺ᴬ₁` graph wrapper shifting `fuel` to `fuel + 1`. -/
def chooseValDefOf (CI : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “res n fuel tr. !CI res (fuel + 1) n tr”

/-- Concrete `𝚺ᴬ₁` graph formula for `chooseVal`. -/
def chooseValDef : 𝚺ᴬ₁.Semisentence 4 := chooseValDefOf chooseIterDef

private theorem chooseValDefOf_eval (CI : 𝚺ᴬ₁.Semisentence 4) (res n fuel tr : V) :
    (chooseValDefOf CI).val.Evalb ![res, n, fuel, tr] ↔ CI.val.Evalb ![res, fuel + 1, n, tr] := by
  simp [chooseValDefOf, eval_substs, fun_eq_vec_four]

/-- Semantic characterization of `chooseValDef` as `res = chooseVal n fuel tr`. -/
@[simp] theorem chooseValDef_eval (res n fuel tr : V) :
    chooseValDef.val.Evalb ![res, n, fuel, tr] ↔ res = chooseVal n fuel tr :=
  (chooseValDefOf_eval chooseIterDef res n fuel tr).trans (chooseIter_defined.iff)

instance chooseVal_defined : 𝚺ᴬ₁-Function₃[V] chooseVal via chooseValDef :=
  .mk fun v => by rw [fun_eq_vec_four v]; exact chooseValDef_eval _ _ _ _
instance chooseVal_definable : 𝚺ᴬ₁-Function₃[V] chooseVal := chooseVal_defined.to_definable

/-- Full specification of `chooseIter n tr k` (exhaustive on `0`, minimal unqueried `candWord` on `q + 1`). -/
theorem chooseIter_spec (n tr : V) :
    ∀ k, (chooseIter n tr k = 0 → ∀ m < k, TableMem tr (candWord n m)) ∧
      (∀ q, chooseIter n tr k = q + 1 →
        ∃ m < k, q = candWord n m ∧ ¬TableMem tr q ∧ ∀ m' < m, TableMem tr (candWord n m')) := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · exact pA (pI (pE (f3 (fc n) (fc tr) (fv 0)) (fc 0)) (pBall (fv 0) (pD2 (fc tr) (f2 (fc n) (fv 0)))))
      (pAll (pI (pE (f3 (fc n) (fc tr) (fv 1)) (f2 (fv 0) (fc 1)))
        (pBexs (fv 1) (pA (pE (fv 1) (f2 (fc n) (fv 0)))
          (pA (pNot (pD2 (fc tr) (fv 1))) (pBall (fv 0) (pD2 (fc tr) (f2 (fc n) (fv 0)))))))))
  case zero => exact ⟨fun _ _ hm => not_lt0 hm, fun _ hq => (zero_ne_add_one _ (chooseIter_zero n tr ▸ hq)).elim⟩
  case succ k ih =>
    rw [chooseIter_succ]
    by_cases hz : chooseIter n tr k = 0
    · simp only [hz, ↓reduceIte]
      by_cases hm : TableMem tr (candWord n k)
      · simp only [hm, ↓reduceIte]
        exact ⟨fun _ m hlt => (lt_sc hlt).elim (ih.1 hz m) (fun h => h ▸ hm), fun _ hq => (zero_ne_add_one _ hq).elim⟩
      · simp only [hm, ↓reduceIte]
        exact ⟨fun h0 => (zero_ne_add_one _ h0.symm).elim, fun q hq =>
          let hqk := add_right_cancel hq; ⟨k, lt_add_one k, hqk.symm, hqk ▸ hm, ih.1 hz⟩⟩
    · simp only [hz, ↓reduceIte]
      exact ⟨False.elim, fun q hq => (ih.2 q hq).elim fun m hm => ⟨m, lt_trans hm.1 (lt_add_one k), hm.2⟩⟩

/-- Soundness of `chooseVal n fuel tr = q + 1`: `q` is an unqueried reserved-prefix word of length `n + 1`. -/
theorem chooseVal_sound {n fuel tr q : V} (h : chooseVal n fuel tr = q + 1) :
    ∃ m < fuel + 1, q = candWord n m ∧ Word q ∧ lh q = n + 1 ∧ znth q 0 = 1 ∧ ¬TableMem tr q := by
  obtain ⟨m, hm, rfl, hnm, _⟩ := (chooseIter_spec n tr (fuel + 1)).2 q h
  exact ⟨m, hm, rfl, candWord_word n m, candWord_lh n m, candWord_znth_zero n m, hnm⟩

/-- Sequence with index `u₀` omitted, used for `Peano` pigeonhole on fresh blocks. -/
def skipIdxBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “res s u0. res = 0”
  succ := .mkSigma “w res i s u0. ∃ idx a,
    ((i < u0 ∧ idx = i) ∨ (¬i < u0 ∧ idx = i + 1)) ∧ !znthDef a s idx ∧ !seqConsDef w res a”

open scoped Classical in
/-- `PR.Construction` realizing `skipIdxBlueprint` (omitting index `u0` from an HFS sequence). -/
noncomputable def skipIdxConstruction : PR.Construction V skipIdxBlueprint where
  zero := fun _ => 0
  succ := fun p i res => res ⁀' znth (p 0) (if i < p 1 then i else i + 1)
  zero_defined := .mk fun _ => by simp [skipIdxBlueprint]
  succ_defined := .mk fun v => by
    refine Iff.trans (b := ∃ idx a, ((v 2 < v 4 ∧ idx = v 2) ∨ (¬v 2 < v 4 ∧ idx = v 2 + 1)) ∧ a = znth (v 3) idx ∧ v 0 = v 1 ⁀' a)
      (by simp only [skipIdxBlueprint, Evalb, Semiformula.val_mkSigma, eval_ex, map_and, map_or, HomClass.map_neg,
        eval_substs, eval_operator, oLt, oEq, and_eq, or_eq, neg_eq, Defined.iff]; exact Iff.rfl) ?_
    by_cases hc : v 2 < v 4 <;> simp [hc]

/-- First `k` entries of `s` with index `u0` skipped. -/
noncomputable def skipIdxIter (s u0 k : V) : V := skipIdxConstruction.result ![s, u0] k
/-- `𝚺ᴬ₁` graph formula for `fun k s u0 => skipIdxIter s u0 k`. -/
def skipIdxIterDef : 𝚺ᴬ₁.Semisentence 4 := skipIdxBlueprint.resultDef
instance skipIdxIter_defined : 𝚺ᴬ₁-Function₃[V] (fun k s u0 => skipIdxIter s u0 k) via skipIdxIterDef :=
  .mk fun _ => by simp [skipIdxIterDef, skipIdxIter, skipIdxConstruction.result_defined_iff]; rfl
/-- Argument-reordered `𝚺ᴬ₁` graph formula for `skipIdxIter`. -/
def skipIdxIterOrderedDef : 𝚺ᴬ₁.Semisentence 4 := skipIdxIterDef.rew (Rew.subst ![#0, #3, #1, #2])
instance skipIdxIter_ordered_defined : 𝚺ᴬ₁-Function₃[V] skipIdxIter via skipIdxIterOrderedDef :=
  .mk fun _ => by simp [skipIdxIterOrderedDef]
instance skipIdxIter_definable : 𝚺ᴬ₁-Function₃[V] skipIdxIter := skipIdxIter_ordered_defined.to_definable

@[simp] private theorem skipIdxIter_zero (s u0 : V) : skipIdxIter s u0 0 = 0 :=
  skipIdxConstruction.result_zero ![s, u0]

open scoped Classical in
private theorem skipIdxIter_succ (s u0 k : V) :
    skipIdxIter s u0 (k + 1) = skipIdxIter s u0 k ⁀' znth s (if k < u0 then k else k + 1) := by
  unfold skipIdxIter
  rw [skipIdxConstruction.result_succ]
  rfl

private theorem skipIdxIter_seq (s u0 k : V) : Seq (skipIdxIter s u0 k) := by
  induction k using ISigma1.sigma1_succ_induction
  · exact pS1 (f3 (fc s) (fc u0) (fv 0))
  case zero => simp [sequence_zero]
  case succ k ih => rw [skipIdxIter_succ]; exact ih.seqCons _

private theorem skipIdxIter_lh (s u0 k : V) : lh (skipIdxIter s u0 k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · exact pE (f1 (f3 (fc s) (fc u0) (fv 0))) (fv 0)
  case zero => rw [skipIdxIter_zero]; exact lh_z
  case succ k ih => rw [skipIdxIter_succ]; simpa [ih] using (skipIdxIter_seq s u0 k).lh_seqCons _

private theorem skipIdxIter_znth (s u0 : V) :
    ∀ k i, i < k → (i < u0 → znth (skipIdxIter s u0 k) i = znth s i) ∧ (¬i < u0 → znth (skipIdxIter s u0 k) i = znth s (i + 1)) := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · exact pAll (pI (pL (fv 0) (fv 1)) (pA
      (pI (pL (fv 0) (fc u0)) (pE (f2 (f3 (fc s) (fc u0) (fv 1)) (fv 0)) (f2 (fc s) (fv 0))))
      (pI (pNot (pL (fv 0) (fc u0))) (pE (f2 (f3 (fc s) (fc u0) (fv 1)) (fv 0)) (f2 (fc s) (f2 (fv 0) (fc 1)))))))
  case zero => intro _ hi; exact not_lt0 hi
  case succ k ih =>
    intro i hi; classical
    have hs := skipIdxIter_seq s u0 k; have hl := skipIdxIter_lh s u0 k; rw [skipIdxIter_succ]
    rcases lt_sc hi with hlt | rfl
    · rw [znth_append_old hs (hl.symm ▸ hlt)]; exact ih i hlt
    · rw [show znth (skipIdxIter s u0 i ⁀' znth s (if i < u0 then i else i + 1)) i =
          znth s (if i < u0 then i else i + 1) by simpa [hl] using znth_append_last hs _]
      exact ⟨fun h => by simp [h], fun h => by simp [h]⟩

/-- Internal pigeonhole in `Peano`: if `lh tr ≤ fuel` and `fuel < Exp.exp n`, at least one
candidate in `0 .. fuel` is absent from `tr`, so `chooseVal n fuel tr ≠ 0`. -/
theorem chooseVal_ne_zero [V↓[ℒₒᵣ] ⊧* Peano] {n fuel tr : V}
    (hseq : Seq tr) (hlen : lh tr ≤ fuel) (hfuel : fuel < Exp.exp n) :
    chooseVal n fuel tr ≠ 0 := fun h0 => by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let F : ArithmeticSemisentence 2 :=
    “k n. ∀ E, !expDef.val E n → k < E → ∀ s ls, !seqDef.val s → !lhDef.val ls s → ls ≤ k →
      ∃ m < k + 1, ∃ q, !candWordDef.val q n m ∧ ¬!tableMemDef.val s q”
  have hF (k : V) : F.Evalb ![k, n] ↔ (k < Exp.exp n → ∀ s : V, Seq s → lh s ≤ k → ∃ m < k + 1, ¬TableMem s (candWord n m)) :=
    Iff.trans (b := ∀ E : V, E = Exp.exp n → k < E → ∀ s ls : V, Seq s → ls = lh s → ls ≤ k →
        ∃ m < k + 1, ∃ q, q = candWord n m ∧ ¬TableMem s q)
      (by simp only [F, Evalb, eval_all, eval_ex, eval_bexsLT, map_imply, map_and, HomClass.map_neg, eval_substs,
        eval_operator, oLt, oLe, arrow_eq, and_eq, neg_eq,
        (inferInstance : 𝚺ᴬ₀-Function₁[V] Exp.exp via expDef).iff, seq_defined.iff, lh_defined.iff, tableMem_defined.iff, candWord_defined.iff]; exact Iff.rfl)
      ⟨fun H hk s hs hls => (H _ rfl hk s _ hs rfl hls).elim fun m hm => hm.2.elim fun _ hq => ⟨m, hm.1, hq.1 ▸ hq.2⟩,
       fun H _ hE hk s _ hs hls hle => (H (hE ▸ hk) s hs (hls ▸ hle)).elim fun m hm => ⟨m, hm.1, _, rfl, hm.2⟩⟩
  have hind : ∀ k : V, F.Evalb ![k, n] := fun k => by
    let φ : ArithmeticSemiformula Nat 1 := Rew.bind ![#0, &0] Empty.elim ▹ F
    refine InductionScheme.succ_induction (C := Set.univ) (P := fun k : V => F.Evalb ![k, n])
      ⟨fun _ => n, φ, trivial, fun x => by simp [φ, FirstOrder.Semiformula.eval_rew, fun_eq_vec_two, Empty.eq_elim]⟩
      ((hF 0).mpr fun _ s _ hls => ⟨0, lt_add_one 0, fun hx => hx.2.elim fun _ hi => not_lt0 (lt_of_lt_of_le hi.1 hls)⟩)
      (fun k ih => (hF (k + 1)).mpr fun hk1 s hs hls => by
        classical
        by_cases hlast : TableMem s (candWord n (k + 1))
        · obtain ⟨_, u0, hu0, hzu0⟩ := hlast
          rw [norm_of_word (candWord_word n (k + 1))] at hzu0
          obtain ⟨l', hl'⟩ := succ_ne0 (x := lh s) fun hz => not_lt0 (hz ▸ hu0)
          let s' := skipIdxIter s u0 l'; have hs' := skipIdxIter_seq s u0 l'
          obtain ⟨m, hm, hnm'⟩ := (hF k).mp ih (lt_trans (lt_add_one k) hk1) s' hs'
            ((skipIdxIter_lh s u0 l').trans_le (le_of_add_le_add_right (hl' ▸ hls)))
          refine ⟨m, lt_trans hm (lt_add_one (k + 1)), fun hx => hx.2.elim fun i hix => ?_⟩
          have hzi := hix.2; rw [norm_of_word (candWord_word n m)] at hzi
          rcases lt_trichotomy i u0 with hlt | rfl | hgt
          · have hi'' : i < l' := add_lt_add_iff_right 1 |>.mp (hl' ▸ lt_of_le_of_lt (lt_iff_succ_le.mp hlt) hu0)
            exact hnm' ⟨hs', i, (skipIdxIter_lh s u0 l').symm ▸ hi'',
              by rw [(skipIdxIter_znth s u0 l' i hi'').1 hlt, norm_of_word (candWord_word n m), hzi]⟩
          · exact _root_.ne_of_lt hm (candWord_inj (lt_trans hm hk1) hk1 (hzi.symm.trans hzu0))
          · obtain ⟨j, rfl⟩ := succ_ne0 (x := i) fun hz => not_lt0 (hz ▸ hgt)
            have hj_lt : j < l' := add_lt_add_iff_right 1 |>.mp (hl' ▸ hix.1)
            exact hnm' ⟨hs', j, (skipIdxIter_lh s u0 l').symm ▸ hj_lt,
              by rw [(skipIdxIter_znth s u0 l' j hj_lt).2 (not_lt_of_ge (le_of_add_le_add_right (lt_iff_succ_le.mp hgt))),
                norm_of_word (candWord_word n m), hzi]⟩
        · exact ⟨k + 1, lt_add_one (k + 1), hlast⟩) k
  exact ((hF fuel).mp (hind fuel) hfuel tr hseq hlen).elim fun m hm => hm.2 ((chooseIter_spec n tr (fuel + 1)).1 h0 m hm.1)

end ModelISigma1

/-! ### `Nat` Correspondence for Section 1 Resource Operations -/

section NatSec1
open PNP.FreshBlock (maxLength protection word bits choose)

private theorem oring_max_nat (a b : Nat) :
    @Max.max Nat (@SemilatticeSup.toMax Nat (@Lattice.toSemilatticeSup Nat
      (@DistribLattice.toLattice Nat (@instDistribLatticeOfLinearOrder Nat instLinearOrder_foundation))))
      a b = @Max.max Nat Nat.instMax a b := by
  by_cases h : Nat.le a b
  · rw [@max_eq_right Nat instLinearOrder_foundation a b (Nat.eq_or_lt_of_le h), Nat.max_eq_right h]
  · have hlt := Nat.lt_of_not_ge h
    rw [@max_eq_left Nat instLinearOrder_foundation a b (Or.inr hlt), Nat.max_eq_left (Nat.le_of_lt hlt)]

/-- `Nat` correspondence: `consTable` matches `q :: xs` under `encodeTableNat`. -/
theorem consTable_nat (q : List Bool) (xs : List (List Bool)) :
    consTable (V := Nat) (encodeWordNat q) (encodeTableNat xs) = encodeTableNat (q :: xs) := by
  have h1 := consTable_seq (V := Nat) (encodeWordNat q) (encodeTableNat xs); have h2 := encodeTableNat_seq (q :: xs)
  refine h1.lh_ext h2 (by simp) fun i _ _ ha hb => ?_
  have hi : i < xs.length + 1 := by simpa using h2.lt_lh_of_mem hb
  rw [← h1.znth_eq_of_mem ha, ← h2.znth_eq_of_mem hb, znth_encodeTableNat (q :: xs) hi]
  cases i with
  | zero => simp
  | succ j =>
    have hj := Nat.lt_of_succ_lt_succ hi
    exact (consTable_znth_succ (V := Nat) (encodeWordNat q) (encodeTableNat xs) (by simpa using hj)).trans (znth_encodeTableNat xs hj)

private theorem maxLength_snoc (qs : List (List Bool)) (q : List Bool) :
    maxLength (qs ++ [q]) = max (maxLength qs) q.length := by
  induction qs with | nil => simp [maxLength] | cons _ _ ih => simp [maxLength, ih, Nat.max_assoc]

/-- `Nat` correspondence: `maxLenHFS` matches `FreshBlock.maxLength`. -/
theorem maxLenHFS_nat (asked : List (List Bool)) :
    maxLenHFS (V := Nat) (encodeTableNat asked) = maxLength asked := by
  induction asked using List.reverseRecOn with
  | nil => simp [maxLenHFS, maxLength]
  | append_singleton qs q ih =>
    have hpref : ∀ k ≤ qs.length, maxLenIter (V := Nat) (encodeTableNat (qs ++ [q])) k = maxLenIter (V := Nat) (encodeTableNat qs) k := by
      intro k hk; induction k with
      | zero => simp
      | succ k ihk =>
        have hlt := Nat.lt_of_succ_le hk
        rw [maxLenIter_succ, maxLenIter_succ, ihk (Nat.le_of_lt hlt),
          znth_encodeTableNat (qs ++ [q]) (by simp; omega), znth_encodeTableNat qs hlt, List.getElem_append_left hlt]
    rw [maxLenHFS, lh_encodeTableNat, List.length_append, List.length_singleton, maxLenIter_succ, hpref qs.length (Nat.le_refl _),
      znth_encodeTableNat (qs ++ [q]) (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, maxLength_snoc,
      show (lh (encodeWordNat q : Nat) : Nat) = q.length by simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) q,
      show maxLenIter (V := Nat) (encodeTableNat qs) qs.length = maxLength qs by simpa [maxLenHFS] using ih]
    exact oring_max_nat _ _

/-- `Nat` correspondence: `protectionVal` matches `FreshBlock.protection`. -/
theorem protectionVal_nat (L n : Nat) (asked : List (List Bool)) :
    protectionVal (V := Nat) L n (encodeTableNat asked) = protection L n asked := by
  unfold protectionVal protection; rw [maxLenHFS_nat, oring_max_nat, oring_max_nat]

/-- `Nat` correspondence: `freshLengthVal` matches `OracleCircuitFresh.freshLength`. -/
theorem freshLengthVal_nat (c k p L : Nat) :
    freshLengthVal (V := Nat) c k p L = PNP.OracleCircuitFresh.freshLength c k p L := by
  unfold freshLengthVal PNP.OracleCircuitFresh.freshLength PNP.FreshBlock.freshLength
    PNP.FreshBlock.coefficient PNP.FreshBlock.degree PNP.ExponentialDomination.witness PNP.ExponentialDomination.exponent
  rw [power_nat, power_nat, oring_max_nat]; rfl

/-- `Nat` correspondence: `candWord` matches `FreshBlock.word`. -/
theorem candWord_nat (n m : Nat) : candWord (V := Nat) n m = encodeWordNat (word n m) := by
  rw [candWord, bitsHFS_nat, word]; simpa using prependBit_encodeWordNat true (bits n m)

/-- `Nat` correspondence: `chooseVal` matches `FreshBlock.choose` (`none ↦ 0`, `some q ↦ encodeWordNat q + 1`). -/
theorem chooseVal_nat (n fuel : Nat) (asked : List (List Bool)) :
    chooseVal (V := Nat) n fuel (encodeTableNat asked) =
      match choose n fuel asked with | none => 0 | some q => encodeWordNat q + 1 := by
  let pred : List Bool → Bool := fun x => !@List.contains (List Bool) instBEqOfDecidableEq asked x
  have hmem (m : Nat) : TableMem (V := Nat) (encodeTableNat asked) (candWord (V := Nat) n m) ↔ pred (word n m) = false := by
    rw [candWord_nat, ← tableMemNat_iff, tableMemNat_encodeTableNat]; simp [pred, List.contains_iff_mem]
  have hiter (k : Nat) : chooseIter (V := Nat) n (encodeTableNat asked) k =
      match ((List.range k).map (word n)).find? pred with | none => 0 | some q => encodeWordNat q + 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [chooseIter_succ, ih, List.range_succ, List.map_append, List.find?_append]
      cases List.find? pred (List.map (word n) (List.range k)) with
      | some _ => simp
      | none =>
        simp only [Option.none_or, List.map_cons, List.map_nil, List.find?_cons, List.find?_nil]
        rw [propext (hmem k), candWord_nat]; cases pred (word n k) <;> simp
  exact hiter (fuel + 1)
end NatSec1

end ScheduleResources

/-! ## Section 2: Internalizing `OracleFiniteSchedule` in `𝗜𝚺₁` and `Peano` -/

section ScheduleInternalization

section TranscriptLaws
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private instance transcriptOracle_step_definable (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x : V) :
    𝚺ᴬ₁-Function₁[V] (transcriptOracle OVal hO param e x) := by
  unfold transcriptOracle; exact f1 (f1 (fv 0))

private theorem execOracle_zero (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x : V) :
    execOracle OVal hO param e x 0 = ⟪initOracle x, 0⟫ :=
  (execOracleConstruction OVal OValDef hO).result_zero ![e, x, param]

private theorem execOracle_succ (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x k : V) :
    execOracle OVal hO param e x (k + 1) =
      stepOracleVal OVal param e (execOracle OVal hO param e x k) :=
  (execOracleConstruction OVal OValDef hO).result_succ ![e, x, param] k

/-- Every `transcriptOracle` output is a valid HFS sequence of length at most the step budget `t`. -/
theorem transcriptOracle_seq_lh (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x t : V) :
    Seq (transcriptOracle OVal hO param e x t) ∧ lh (transcriptOracle OVal hO param e x t) ≤ t := by
  induction t using ISigma1.sigma1_succ_induction
  · exact pA (pS1 (f1 (fv 0))) (pLe (f1 (f1 (fv 0))) (fv 0))
  case zero => simp [transcriptOracle, execOracle_zero, sequence_zero, lh_z]
  case succ t ih =>
    dsimp only [transcriptOracle] at ih ⊢; rw [execOracle_succ]; dsimp only [stepOracleVal]
    by_cases hm : oracleBranchMode e (π₁ (execOracle OVal hO param e x t)) = 2
    · simp only [hm, ↓reduceIte, pi₂_pair]; exact ⟨ih.1.seqCons _, by rw [ih.1.lh_seqCons]; exact add_le_add_left ih.2 1⟩
    · simp only [hm, ↓reduceIte, pi₂_pair]; exact ⟨ih.1, ih.2.trans (le_of_lt (lt_add_one t))⟩

private theorem transcriptOracle_grow (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x : V)
    {a i : V} (hi : i < lh (transcriptOracle OVal hO param e x a)) (d : V) :
    i < lh (transcriptOracle OVal hO param e x (a + d)) ∧
      znth (transcriptOracle OVal hO param e x (a + d)) i = znth (transcriptOracle OVal hO param e x a) i := by
  set T : V → V := transcriptOracle OVal hO param e x
  induction d using ISigma1.sigma1_succ_induction
  · exact pA (pL (fc i) (f1 (f1 (f2 (fc a) (fv 0))))) (pE (f2 (f1 (f2 (fc a) (fv 0))) (fc i)) (fc (znth (T a) i)))
  case zero => simp [T, hi]
  case succ d ih =>
    rw [← add_assoc]; dsimp only [T, transcriptOracle] at ih ⊢; rw [execOracle_succ]; dsimp only [stepOracleVal]
    by_cases hm : oracleBranchMode e (π₁ (execOracle OVal hO param e x (a + d))) = 2
    · have hs : Seq (π₂ (execOracle OVal hO param e x (a + d))) := (transcriptOracle_seq_lh OVal hO param e x (a + d)).1
      simp only [hm, ↓reduceIte, pi₂_pair]
      exact ⟨by rw [hs.lh_seqCons]; exact lt_trans ih.1 (lt_add_one _), by rw [znth_append_old hs ih.1]; exact ih.2⟩
    · simp only [hm, ↓reduceIte, pi₂_pair]; exact ih

/-- Oracle execution congruence: two oracles agreeing on every word queried in the `t`-step transcript produce identical final configurations and transcripts. -/
theorem execOracle_congr_transcript (OVal₁ OVal₂ : V → V → V)
    {OValDef₁ OValDef₂ : 𝚺ᴬ₁.Semisentence 3}
    (hO₁ : 𝚺ᴬ₁-Function₂[V] OVal₁ via OValDef₁) (hO₂ : 𝚺ᴬ₁-Function₂[V] OVal₂ via OValDef₂)
    {p₁ p₂ e x t : V}
    (hag : ∀ q : V, Word q → TableMem (transcriptOracle OVal₁ hO₁ p₁ e x t) q → (OVal₂ p₂ q = 1 ↔ OVal₁ p₁ q = 1)) :
    execOracle OVal₂ hO₂ p₂ e x t = execOracle OVal₁ hO₁ p₁ e x t := by
  suffices ∀ s, s ≤ t → execOracle OVal₂ hO₂ p₂ e x s = execOracle OVal₁ hO₁ p₁ e x s from this t (le_refl t)
  intro s; induction s using ISigma1.pi1_succ_induction
  · exact pI (pLe (fv 0) (fc t)) (pE (f1 (fv 0)) (f1 (fv 0)))
  case zero => intro _; rw [execOracle_zero, execOracle_zero]
  case succ s ih =>
    intro hs; rw [execOracle_succ, execOracle_succ, ih (le_of_lt (lt_of_lt_of_le (lt_add_one s) hs))]
    set z := execOracle OVal₁ hO₁ p₁ e x s; set cfg := π₁ z; set q := cfgQueryWord cfg
    by_cases hm : oracleBranchMode e cfg = 2
    · have htr_grow : transcriptOracle OVal₁ hO₁ p₁ e x (s + 1) = transcriptOracle OVal₁ hO₁ p₁ e x s ⁀' q := by
        dsimp only [transcriptOracle]; rw [execOracle_succ]; simp [stepOracleVal, z, cfg, q, hm]
      obtain ⟨d, hd⟩ := le_iff_exists_add.mp hs; have hs_seq := (transcriptOracle_seq_lh OVal₁ hO₁ p₁ e x s).1
      obtain ⟨hidx_t, hz_t⟩ := transcriptOracle_grow OVal₁ hO₁ p₁ e x (a := s + 1)
        (by rw [htr_grow, hs_seq.lh_seqCons]; exact lt_add_one _) d
      rw [← hd] at hidx_t hz_t
      have htm : TableMem (transcriptOracle OVal₁ hO₁ p₁ e x t) q :=
        ⟨(transcriptOracle_seq_lh OVal₁ hO₁ p₁ e x t).1, _, hidx_t,
          (hz_t.trans (htr_grow ▸ znth_append_last hs_seq q)).trans (norm_of_word (cfgQueryWord_word cfg)).symm⟩
      have hcfg : stepCfgByAnswer e cfg (OVal₂ p₂ q) = stepCfgByAnswer e cfg (OVal₁ p₁ q) :=
        stepCfgByAnswer_bool (hag q (cfgQueryWord_word cfg) htm)
      dsimp only [stepOracleVal]; simp only [cfg, q, hm, ↓reduceIte, hcfg]
    · have hcfg : stepCfgByAnswer e cfg (OVal₂ p₂ q) = stepCfgByAnswer e cfg (OVal₁ p₁ q) := stepCfgByAnswer_nonquery hm
      dsimp only [stepOracleVal]; simp only [cfg, q, hm, ↓reduceIte, hcfg]

/-- Evaluator congruence corollary: two oracles agreeing on the `t`-step query transcript produce identical `evalOracle` outputs. -/
theorem evalOracle_congr_transcript (OVal₁ OVal₂ : V → V → V)
    {OValDef₁ OValDef₂ : 𝚺ᴬ₁.Semisentence 3}
    (hO₁ : 𝚺ᴬ₁-Function₂[V] OVal₁ via OValDef₁)
    (hO₂ : 𝚺ᴬ₁-Function₂[V] OVal₂ via OValDef₂)
    {p₁ p₂ e x t : V}
    (hag : ∀ q : V, Word q → TableMem (transcriptOracle OVal₁ hO₁ p₁ e x t) q →
      (OVal₂ p₂ q = 1 ↔ OVal₁ p₁ q = 1)) :
    evalOracle OVal₂ hO₂ p₂ e x t = evalOracle OVal₁ hO₁ p₁ e x t := by
  unfold evalOracle
  rw [execOracle_congr_transcript OVal₁ OVal₂ hO₁ hO₂ hag]

end TranscriptLaws

/-! ### Abstract-Parameterized `PR.Blueprint` for `OracleFiniteSchedule` -/

/-- Parameterized `PR.Blueprint 1` for `OracleFiniteSchedule` taking abstract `𝚺ᴬ₁` component graphs to keep formula depth shallow. -/
def scheduleBlueprintAux
    (FLDef : 𝚺ᴬ₁.Semisentence 5) (TCDef : 𝚺ᴬ₁.Semisentence 2) (CKDef : 𝚺ᴬ₁.Semisentence 3)
    (EvDef TrDef : 𝚺ᴬ₁.Semisentence 5) (ChDef : 𝚺ᴬ₁.Semisentence 4)
    (CTDef : 𝚺ᴬ₁.Semisentence 3) (PrDef : 𝚺ᴬ₁.Semisentence 4) : PR.Blueprint 1 where
  zero := .mkSigma “st p. !pairDef st 0 p”
  succ := .mkSigma “st' st j p. ∃ S L c k n e x t res tr sel S' L',
    !pi₁Def S st ∧ !pi₂Def L st ∧
    !coefficientDef c j ∧ !exponentDef k j ∧ !FLDef n c k p L ∧
    !programDef e j ∧ !TCDef x n ∧ !CKDef t j x ∧
    !EvDef res S e x t ∧ !TrDef tr S e x t ∧ !ChDef sel n t tr ∧
    (((res = 1 ∧ sel ≠ 0) ∧ ∃ q, !subDef q sel 1 ∧ !CTDef S' q S) ∨
     ((res ≠ 1 ∨ sel = 0) ∧ S' = S)) ∧
    !PrDef L' L n tr ∧ !pairDef st' S' L'”

/-- Instantiated `PR.Blueprint 1` for `OracleFiniteSchedule` over an oracle table graph `FBValDef`. -/
def scheduleBlueprint (FBValDef : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 1 :=
  scheduleBlueprintAux freshLengthValDef testCircuitHFSDef clockDef
    (evalOracleDef FBValDef) (transcriptOracleDef FBValDef)
    chooseValDef consTableDef protectionValDef

/-- Abstract `𝚺ᴬ₁` graph formula evaluating the stage-`p` scheduled oracle table on query `q`. -/
def scheduleFamilyValDefAux (StDef FBValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b p q. ∃ st S, !StDef st p p ∧ !pi₁Def S st ∧ !FBValDef b S q”

/-- Concrete `𝚺ᴬ₁` graph formula for `scheduleState` over `finiteBstarValDef`. -/
def scheduleStateDef : 𝚺ᴬ₁.Semisentence 3 :=
  (scheduleBlueprint finiteBstarValDef).resultDef

/-- Argument-reordered `𝚺ᴬ₁` graph formula for `scheduleState`. -/
def scheduleStateOrderedDef : 𝚺ᴬ₁.Semisentence 3 :=
  scheduleStateDef.rew (Rew.subst ![#0, #2, #1])

/-- Concrete `𝚺ᴬ₁` `0/1`-valued graph formula for `scheduleFamilyVal`. -/
def scheduleFamilyValDef : 𝚺ᴬ₁.Semisentence 3 :=
  scheduleFamilyValDefAux scheduleStateDef finiteBstarValDef

/-- First-order relation formula `scheduleFamilyDef(p, q)` asserting `scheduleFamilyVal p q = 1`. -/
def scheduleFamilyDef : ArithmeticSemisentence 2 :=
  “p q. !scheduleFamilyValDef.val 1 p q”

section ScheduleModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Stage-`j` fresh-block length `freshLengthVal (coefficient j) (exponent j) p (π₂ st)`. -/
noncomputable def stageLengthVal (p j st : V) : V :=
  freshLengthVal (coefficient j) (exponent j) p (π₂ st)

open scoped Classical in
/-- Abstract one-stage transition function for `scheduleConstructionAux`. -/
noncomputable def scheduleStepAux
    (FL : V → V → V → V → V) (TC : V → V) (CK : V → V → V)
    (Ev Tr : V → V → V → V → V) (Ch : V → V → V → V)
    (CT : V → V → V) (Pr : V → V → V → V) (p j st : V) : V :=
  let S := π₁ st
  let L := π₂ st
  let n := FL (coefficient j) (exponent j) p L
  let x := TC n
  let t := CK j x
  let res := Ev S (program j) x t
  let tr := Tr S (program j) x t
  let sel := Ch n t tr
  let S' := if res = 1 ∧ sel ≠ 0 then CT (sel - 1) S else S
  let L' := Pr L n tr
  ⟪S', L'⟫

open scoped Classical in
/-- Abstract `PR.Construction` matching `scheduleBlueprintAux`. -/
noncomputable def scheduleConstructionAux
    (FL : V → V → V → V → V) (FLDef : 𝚺ᴬ₁.Semisentence 5)
    (hFL : ∀ n c k p L : V, FLDef.val.Evalb ![n, c, k, p, L] ↔ n = FL c k p L)
    (TC : V → V) (TCDef : 𝚺ᴬ₁.Semisentence 2) (hTC : 𝚺ᴬ₁-Function₁[V] TC via TCDef)
    (CK : V → V → V) (CKDef : 𝚺ᴬ₁.Semisentence 3) (hCK : 𝚺ᴬ₁-Function₂[V] CK via CKDef)
    (Ev : V → V → V → V → V) (EvDef : 𝚺ᴬ₁.Semisentence 5)
    (hEv : ∀ r S e x t : V, EvDef.val.Evalb ![r, S, e, x, t] ↔ r = Ev S e x t)
    (Tr : V → V → V → V → V) (TrDef : 𝚺ᴬ₁.Semisentence 5)
    (hTr : ∀ tr S e x t : V, TrDef.val.Evalb ![tr, S, e, x, t] ↔ tr = Tr S e x t)
    (Ch : V → V → V → V) (ChDef : 𝚺ᴬ₁.Semisentence 4) (hCh : 𝚺ᴬ₁-Function₃[V] Ch via ChDef)
    (CT : V → V → V) (CTDef : 𝚺ᴬ₁.Semisentence 3) (hCT : 𝚺ᴬ₁-Function₂[V] CT via CTDef)
    (Pr : V → V → V → V) (PrDef : 𝚺ᴬ₁.Semisentence 4) (hPr : 𝚺ᴬ₁-Function₃[V] Pr via PrDef) :
    PR.Construction V (scheduleBlueprintAux FLDef TCDef CKDef EvDef TrDef ChDef CTDef PrDef) where
  zero := fun v => ⟪0, v 0⟫
  succ := fun v j st => scheduleStepAux FL TC CK Ev Tr Ch CT Pr (v 0) j st
  zero_defined := .mk fun _ => by simp [scheduleBlueprintAux]
  succ_defined := .mk fun v => by
    change _ ↔ v 0 = scheduleStepAux FL TC CK Ev Tr Ch CT Pr (v 3) (v 2) (v 1)
    refine Iff.trans (b := ∃ S L c k n e x t res tr sel S' L',
        S = π₁ (v 1) ∧ L = π₂ (v 1) ∧ c = coefficient (v 2) ∧ k = exponent (v 2) ∧ n = FL c k (v 3) L ∧
        e = program (v 2) ∧ x = TC n ∧ t = CK (v 2) x ∧ res = Ev S e x t ∧ tr = Tr S e x t ∧ sel = Ch n t tr ∧
        (((res = 1 ∧ sel ≠ 0) ∧ ∃ q, q = sel - 1 ∧ S' = CT q S) ∨ ((res ≠ 1 ∨ sel = 0) ∧ S' = S)) ∧
        L' = Pr L n tr ∧ v 0 = ⟪S', L'⟫)
      (by simp only [scheduleBlueprintAux, Evalb, Semiformula.val_mkSigma, eval_ex, map_and, map_or, HomClass.map_neg,
        eval_substs, eval_operator, oEq, and_eq, or_eq, neg_eq, Defined.iff, def5 hFL, hTC.iff, hCK.iff, def5 hEv, def5 hTr,
        hCh.iff, hCT.iff, hPr.iff]; exact Iff.rfl) ?_
    dsimp only [scheduleStepAux]
    set S := π₁ (v 1); set L := π₂ (v 1); set n := FL (coefficient (v 2)) (exponent (v 2)) (v 3) L
    set x := TC n; set t := CK (v 2) x; set res := Ev S (program (v 2)) x t; set tr := Tr S (program (v 2)) x t; set sel := Ch n t tr
    constructor
    · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbr, rfl, hv0⟩
      rw [hv0]; congr 1; by_cases hc : res = 1 ∧ sel ≠ 0
      · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
        exact hbr.elim (fun h => h.2.elim fun _ hq => hq.1 ▸ hq.2) fun h => (h.1.elim (fun hr => hr hc.1) hc.2).elim
      · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
        exact hbr.elim (fun h => (hc h.1).elim) And.right
    · intro hv0
      refine ⟨S, L, _, _, n, _, x, t, res, tr, sel, _, Pr L n tr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, hv0⟩
      by_cases hc : res = 1 ∧ sel ≠ 0
      · rw [ite_eq_left_iff.mpr fun h => absurd hc h]; exact Or.inl ⟨hc, sel - 1, rfl, rfl⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hc]; exact Or.inr ⟨(not_and_or.mp hc).imp id not_not.mp, rfl⟩

/-- Instantiated `PR.Construction` for `scheduleBlueprint FBValDef`. -/
noncomputable def scheduleConstructionOf (FBVal : V → V → V) (FBValDef : 𝚺ᴬ₁.Semisentence 3)
    (hFB : 𝚺ᴬ₁-Function₂[V] FBVal via FBValDef) : PR.Construction V (scheduleBlueprint FBValDef) :=
  scheduleConstructionAux freshLengthVal freshLengthValDef freshLengthValDef_eval
    testCircuitHFS testCircuitHFSDef testCircuitHFS_defined clock clockDef clock_defined
    (evalOracle FBVal hFB) (evalOracleDef FBValDef) (evalOracleDef_eval FBVal hFB)
    (transcriptOracle FBVal hFB) (transcriptOracleDef FBValDef) (transcriptOracleDef_eval FBVal hFB)
    chooseVal chooseValDef chooseVal_defined consTable consTableDef consTable_defined
    protectionVal protectionValDef protectionVal_defined

private noncomputable abbrev evFB := evalOracle (V := V) finiteBstarVal finiteBstarVal_defined
private noncomputable abbrev trFB := transcriptOracle (V := V) finiteBstarVal finiteBstarVal_defined
private noncomputable abbrev sbFB := satBoolVal (V := V) finiteBstarVal finiteBstarVal_defined
private noncomputable abbrev scFB := scheduleConstructionOf (V := V) finiteBstarVal finiteBstarValDef finiteBstarVal_defined

open scoped Classical in
/-- Concrete one-stage diagonalization step updating `(S, L)` for candidate `j` against `finiteBstarVal`. -/
noncomputable def scheduleStepVal (p j st : V) : V :=
  let S := π₁ st; let L := π₂ st; let n := stageLengthVal p j st; let x := testCircuitHFS n; let t := clock j x
  let res := evFB S (program j) x t; let tr := trFB S (program j) x t; let sel := chooseVal n t tr
  ⟪if res = 1 ∧ sel ≠ 0 then consTable (sel - 1) S else S, protectionVal L n tr⟫

/-- Stage-`j` schedule state `⟪S_j, L_j⟫` for parameter `p` in `V`. -/
noncomputable def scheduleState (p j : V) : V := scFB.result ![p] j
instance scheduleState_defined : 𝚺ᴬ₁-Function₂[V] (fun j p => scheduleState p j) via scheduleStateDef :=
  .mk fun _ => by simp [scheduleStateDef, scheduleState, scFB.result_defined_iff]; rfl
instance scheduleState_ordered_defined : 𝚺ᴬ₁-Function₂[V] scheduleState via scheduleStateOrderedDef := .mk fun _ => by simp [scheduleStateOrderedDef]
instance scheduleState_definable : 𝚺ᴬ₁-Function₂[V] scheduleState := scheduleState_ordered_defined.to_definable
/-- Initial schedule state `scheduleState p 0 = ⟪0, p⟫`. -/
@[simp] theorem scheduleState_zero (p : V) : scheduleState p 0 = ⟪0, p⟫ := scFB.result_zero ![p]
/-- Recursive step equation `scheduleState p (j + 1) = scheduleStepVal p j (scheduleState p j)`. -/
theorem scheduleState_succ (p j : V) : scheduleState p (j + 1) = scheduleStepVal p j (scheduleState p j) := by
  unfold scheduleState; rw [scFB.result_succ]; rfl

/-- Stage-`p` diagonalized oracle value `finiteBstarVal (π₁ (scheduleState p p)) q` in `V`. -/
noncomputable def scheduleFamilyVal (p q : V) : V :=
  finiteBstarVal (π₁ (scheduleState p p)) q

private theorem scheduleFamilyValDefAux_eval
    (StDef FBValDef : 𝚺ᴬ₁.Semisentence 3)
    (StFn : V → V → V) (hSt : 𝚺ᴬ₁-Function₂[V] (fun j p => StFn p j) via StDef)
    (FBFn : V → V → V) (hFB : 𝚺ᴬ₁-Function₂[V] FBFn via FBValDef)
    (b p q : V) :
    (scheduleFamilyValDefAux StDef FBValDef).val.Evalb ![b, p, q] ↔ b = FBFn (π₁ (StFn p p)) q := by
  simp [scheduleFamilyValDefAux, hSt.iff, hFB.iff]

/-- Semantic characterization of `scheduleFamilyValDef`. -/
@[simp] theorem scheduleFamilyValDef_eval (b p q : V) :
    scheduleFamilyValDef.val.Evalb ![b, p, q] ↔ b = scheduleFamilyVal p q :=
  scheduleFamilyValDefAux_eval scheduleStateDef finiteBstarValDef
    scheduleState scheduleState_defined finiteBstarVal finiteBstarVal_defined b p q

instance scheduleFamilyVal_defined : 𝚺ᴬ₁-Function₂[V] scheduleFamilyVal via scheduleFamilyValDef :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact scheduleFamilyValDef_eval _ _ _
instance scheduleFamilyVal_definable : 𝚺ᴬ₁-Function₂[V] scheduleFamilyVal :=
  scheduleFamilyVal_defined.to_definable

/-- `scheduleFamilyVal p q` is Boolean (`< 2`). -/
theorem scheduleFamilyVal_lt_two (p q : V) : scheduleFamilyVal p q < 2 :=
  finiteBstarVal_lt_two _ _

private theorem eval_one_two_aux (F : 𝚺ᴬ₁.Semisentence 3) (p q : V) :
    (“p q. !F.val 1 p q” : ArithmeticSemisentence 2).Evalb ![p, q] ↔ F.val.Evalb ![1, p, q] := by
  simp [eval_substs, fun_eq_vec_two, fun_eq_vec_three]

/-- Semantic characterization of `scheduleFamilyDef` as `scheduleFamilyVal p q = 1`. -/
@[simp] theorem scheduleFamilyDef_eval (p q : V) :
    scheduleFamilyDef.Evalb ![p, q] ↔ scheduleFamilyVal p q = 1 :=
  (eval_one_two_aux scheduleFamilyValDef p q).trans
    ((scheduleFamilyValDef_eval 1 p q).trans eq_comm)

/-! ### Uniform Structural, Prefix, and Robustness Invariants -/

/-- Structural invariant maintained across schedule stages: `π₁ st` is a `ReservedTable` of length `≤ j` whose entries all have length in `(p, π₂ st]` with `p ≤ π₂ st`. -/
def ScheduleStructural (p j st : V) : Prop :=
  ReservedTable (π₁ st) ∧ lh (π₁ st) ≤ j ∧
    (∀ u < lh (π₁ st), p < lh (znth (π₁ st) u) ∧ lh (znth (π₁ st) u) ≤ π₂ st) ∧
    p ≤ π₂ st

private theorem finiteBstarVal_consTable_of_ne {S w q : V} (hS : Seq S) (hne : w ≠ norm q) :
    finiteBstarVal (consTable w S) q = finiteBstarVal S q := by
  unfold finiteBstarVal; rw [propext ((tableMem_consTable hS w q).trans ⟨fun h => h.resolve_left hne, Or.inr⟩)]

private theorem scheduleStepVal_eq_pos {p j st q : V} :
    let n := stageLengthVal p j st; let x := testCircuitHFS n; let t := clock j x; let tr := trFB (π₁ st) (program j) x t
    evFB (π₁ st) (program j) x t = 1 → chooseVal n t tr = q + 1 → scheduleStepVal p j st = ⟪consTable q (π₁ st), protectionVal (π₂ st) n tr⟫ :=
  fun hres hsel => by unfold scheduleStepVal; dsimp only; rw [hres, hsel, ite_eq_left_iff.mpr fun h => absurd ⟨rfl, (zero_ne_add_one q).symm⟩ h, add_sub_self]

private theorem scheduleStepVal_eq_neg {p j st : V} :
    let n := stageLengthVal p j st; let x := testCircuitHFS n; let t := clock j x; let tr := trFB (π₁ st) (program j) x t
    ¬(evFB (π₁ st) (program j) x t = 1 ∧ chooseVal n t tr ≠ 0) → scheduleStepVal p j st = ⟪π₁ st, protectionVal (π₂ st) n tr⟫ :=
  fun h => by unfold scheduleStepVal; dsimp only; rw [ite_eq_right_iff.mpr fun hc => absurd hc h]

/-- Single-stage preservation of `ScheduleStructural` under `scheduleStepVal`. -/
theorem scheduleStep_structural {p j st : V} (h : ScheduleStructural p j st) :
    ScheduleStructural p (j + 1) (scheduleStepVal p j st) := by
  obtain ⟨hres, hlen, hwords, hbound⟩ := h
  set S := π₁ st; set L := π₂ st; set n := stageLengthVal p j st; set x := testCircuitHFS n; set t := clock j x
  set res := evFB S (program j) x t; set tr := trFB S (program j) x t; set sel := chooseVal n t tr
  have hmono := protectionVal_old L n tr; have hspec := freshLengthVal_spec j p L
  by_cases hins : res = 1 ∧ sel ≠ 0
  · obtain ⟨q, hq_sel⟩ := succ_ne0 hins.2
    rw [scheduleStepVal_eq_pos hins.1 hq_sel, ScheduleStructural, pi₁_pair, pi₂_pair]
    obtain ⟨_, _, _, hqw, hlhq, hqz0, _⟩ := chooseVal_sound hq_sel
    refine ⟨⟨consTable_seq q S, fun u hu => ?_⟩, by rw [consTable_lh]; exact add_le_add_left hlen 1, fun u hu => ?_, hbound.trans hmono⟩
    · rw [consTable_lh] at hu; rcases zero_or_succ u with rfl | ⟨u', rfl⟩
      · rw [consTable_znth_zero]; exact ⟨hqw, hlhq ▸ lt_of_le_of_lt (Arithmetic.zero_le n) (lt_add_one n), hqz0⟩
      · have hu' := add_lt_add_iff_right 1 |>.mp hu; rw [consTable_znth_succ q S hu']; exact hres.2 u' hu'
    · rw [consTable_lh] at hu; rcases zero_or_succ u with rfl | ⟨u', rfl⟩
      · rw [consTable_znth_zero]; exact ⟨hlhq ▸ lt_of_le_of_lt hspec.1 (lt_add_one n), hlhq ▸ protectionVal_block L n tr⟩
      · have hu' := add_lt_add_iff_right 1 |>.mp hu; rw [consTable_znth_succ q S hu']
        exact ⟨(hwords u' hu').1, (hwords u' hu').2.trans hmono⟩
  · rw [scheduleStepVal_eq_neg hins, ScheduleStructural, pi₁_pair, pi₂_pair]
    exact ⟨hres, hlen.trans (le_of_lt (lt_add_one j)), fun u hu => ⟨(hwords u hu).1, (hwords u hu).2.trans hmono⟩, hbound.trans hmono⟩

/-- `ScheduleStructural p j (scheduleState p j)` holds for all `p, j : V` by `Σ₁`-induction. -/
theorem scheduleState_structural (p j : V) : ScheduleStructural p j (scheduleState p j) := by
  induction j using ISigma1.sigma1_succ_induction
  · unfold ScheduleStructural
    have hS : S1Fun (fun w : Fin 1 → V => π₁ (scheduleState p (w 0))) := f1 (f2 (fc p) (fv 0))
    have hL : S1Fun (fun w : Fin 1 → V => π₂ (scheduleState p (w 0))) := f1 (f2 (fc p) (fv 0))
    exact pA (pS1 hS) (pA (pLe (f1 hS) (fv 0)) (pA
      (pBall (f1 hS) (pA (pL (fc p) (f1 (f2 (f1 (f2 (fc p) (fv 1))) (fv 0))))
        (pLe (f1 (f2 (f1 (f2 (fc p) (fv 1))) (fv 0))) (f1 (f2 (fc p) (fv 1))))))
      (pLe (fc p) hL)))
  case zero =>
    rw [ScheduleStructural, scheduleState_zero, pi₁_pair, pi₂_pair]; have hz := lh_z (V := V)
    exact ⟨⟨sequence_zero, fun _ hi => not_lt0 (hz ▸ hi)⟩, by simp [hz], fun _ hu => not_lt0 (hz ▸ hu), le_refl p⟩
  case succ k ih => rw [scheduleState_succ]; exact scheduleStep_structural ih

/-- The final stage-`p` override table `π₁ (scheduleState p p)` is a `ReservedTable`. -/
theorem scheduleFamily_reserved (p : V) : ReservedTable (π₁ (scheduleState p p)) :=
  (scheduleState_structural p p).1

/-- Support bound: the final stage-`p` override table has length at most `p`. -/
theorem scheduleFamily_support_bound (p : V) : lh (π₁ (scheduleState p p)) ≤ p :=
  (scheduleState_structural p p).2.1

/-- Prefix preservation: on every query `q` of length `≤ p`, `scheduleFamilyVal p q` agrees with `bstarVal1 q`. -/
theorem scheduleFamilyVal_prefix (p q : V) (hq : WordNormalization.length q ≤ p) : scheduleFamilyVal p q = bstarVal1 q := by
  have hnm : ¬TableMem (π₁ (scheduleState p p)) q := fun hx => hx.2.elim fun u hu => by
    have hgt := ((scheduleState_structural p p).2.2.1 u hu.1).1; rw [hu.2] at hgt; exact not_lt_of_ge hq hgt
  unfold scheduleFamilyVal finiteBstarVal; rcases b01_cases (bstarVal1_lt_two q) with h | h <;> simp [h, hnm]

/-- Single-stage forward robustness: `scheduleStepVal` preserves oracle answers on all words of length `≤ π₂ st` and never decreases `π₂ st`. -/
theorem scheduleStep_prefix_agree {p j st q : V} (hst : Seq (π₁ st))
    (hq : Word q) (hlen : lh q ≤ π₂ st) :
    finiteBstarVal (π₁ (scheduleStepVal p j st)) q = finiteBstarVal (π₁ st) q ∧
      π₂ st ≤ π₂ (scheduleStepVal p j st) := by
  set S := π₁ st; set L := π₂ st; set n := stageLengthVal p j st; set x := testCircuitHFS n; set t := clock j x
  set res := evFB S (program j) x t; set tr := trFB S (program j) x t; set sel := chooseVal n t tr
  have hmono := protectionVal_old L n tr; have hspec := freshLengthVal_spec j p L
  by_cases hins : res = 1 ∧ sel ≠ 0
  · obtain ⟨w, hw_sel⟩ := succ_ne0 hins.2
    rw [scheduleStepVal_eq_pos hins.1 hw_sel, pi₁_pair, pi₂_pair]
    obtain ⟨_, _, _, _, hlhw, _, _⟩ := chooseVal_sound hw_sel
    refine ⟨finiteBstarVal_consTable_of_ne hst fun heq => not_lt_of_ge hlen (lt_trans hspec.2.1 ?_), hmono⟩
    rw [← norm_of_word hq, ← heq, hlhw]; exact lt_add_one n
  · rw [scheduleStepVal_eq_neg hins, pi₁_pair, pi₂_pair]; exact ⟨rfl, hmono⟩

/-- Multi-stage forward robustness: advancing `d` stages from `a` preserves all oracle answers on words of length `≤ π₂ (scheduleState p a)`. -/
theorem scheduleState_forward_agree (p a d : V) {q : V}
    (hq : Word q) (hlen : lh q ≤ π₂ (scheduleState p a)) :
    finiteBstarVal (π₁ (scheduleState p (a + d))) q = finiteBstarVal (π₁ (scheduleState p a)) q ∧
      π₂ (scheduleState p a) ≤ π₂ (scheduleState p (a + d)) := by
  induction d using ISigma1.sigma1_succ_induction
  · exact pA (pE (f2 (f1 (f2 (fc p) (f2 (fc a) (fv 0)))) (fc q)) (fc _)) (pLe (fc _) (f1 (f2 (fc p) (f2 (fc a) (fv 0)))))
  case zero => simp
  case succ k ih =>
    rw [← add_assoc, scheduleState_succ]
    obtain ⟨hstep_eq, hstep_le⟩ := scheduleStep_prefix_agree (scheduleState_structural p (a + k)).1.1 hq (hlen.trans ih.2)
    exact ⟨hstep_eq.trans ih.1, ih.2.trans hstep_le⟩

/-- Single-stage diagonal defeat in `Peano`: after executing stage `j` on `st`,
every table `T` agreeing with `π₁ st'` through `π₂ st'` defeats candidate `j`
on `testCircuitHFS (stageLengthVal p j st)`. -/
theorem scheduleStep_robust [V↓[ℒₒᵣ] ⊧* Peano] {p j st T : V}
    (hst : ScheduleStructural p j st)
    (hag : ∀ q : V, Word q → lh q ≤ π₂ (scheduleStepVal p j st) →
      finiteBstarVal T q = finiteBstarVal (π₁ (scheduleStepVal p j st)) q) :
    let n := stageLengthVal p j st
    let x := testCircuitHFS n
    let t := clock j x
    let ev := evalOracle finiteBstarVal finiteBstarVal_defined T (program j) x t
    let sb := satBoolVal finiteBstarVal finiteBstarVal_defined T x
    ¬((sb = 1 ∧ ev = 2) ∨ (sb = 0 ∧ ev = 1)) := by
  set S := π₁ st; set L := π₂ st; set n := stageLengthVal p j st; set x := testCircuitHFS n; set t := clock j x
  set res := evFB S (program j) x t; set tr := trFB S (program j) x t; set sel := chooseVal n t tr
  have hpi2 : π₂ (scheduleStepVal p j st) = protectionVal L n tr := pi₂_pair _ _
  have hspec := freshLengthVal_spec j p L
  have htr_agree : ∀ q : V, Word q → TableMem tr q → (finiteBstarVal T q = 1 ↔ finiteBstarVal S q = 1) := by
    intro q hq htm; rw [hag q hq (hpi2 ▸ protectionVal_trace hq htm)]
    by_cases hins : res = 1 ∧ sel ≠ 0
    · obtain ⟨w, hw_sel⟩ := succ_ne0 hins.2; rw [scheduleStepVal_eq_pos hins.1 hw_sel, pi₁_pair]
      obtain ⟨_, _, _, _, _, _, hnot_tr⟩ := chooseVal_sound hw_sel
      rw [finiteBstarVal_consTable_of_ne hst.1.1 fun heq => by rw [norm_of_word hq] at heq; exact hnot_tr (heq ▸ htm)]
    · rw [scheduleStepVal_eq_neg hins, pi₁_pair]
  have hev_eq := evalOracle_congr_transcript finiteBstarVal finiteBstarVal finiteBstarVal_defined finiteBstarVal_defined htr_agree
  dsimp only; rw [hev_eq]
  rintro (⟨hsb1, hres2⟩ | ⟨hsb0, hres1⟩)
  · have hins_f : ¬(res = 1 ∧ sel ≠ 0) := fun hr =>
      zero_ne_one (add_left_cancel ((add_zero (1 : V)).trans (hr.1.symm.trans (hres2.trans one_add_one_eq_two.symm))))
    obtain ⟨z, hz, hlz, hTz⟩ := (satBoolVal_testCircuitHFS finiteBstarVal finiteBstarVal_defined T n).mp hsb1
    have hwz := prependBit_word 1 z
    have hlw : lh (prependBit 1 z) = n + 1 := by rw [prependBit_lh one_lt_two, length_of_word hz, hlz, add_comm]
    have hnm : ¬TableMem (π₁ st) (prependBit 1 z) := fun hx => hx.2.elim fun u hu => by
      have hle := (hst.2.2.1 u hu.1).2; rw [hu.2, norm_of_word hwz, hlw] at hle
      exact not_lt_of_ge hle (lt_trans hspec.2.1 (lt_add_one n))
    rw [hag _ hwz (hpi2 ▸ hlw ▸ protectionVal_block L n tr), scheduleStepVal_eq_neg hins_f, pi₁_pair] at hTz
    unfold finiteBstarVal at hTz; simp [hnm, bstarVal1_prependBit_one] at hTz
  · obtain ⟨htr_seq, htr_lh⟩ := transcriptOracle_seq_lh finiteBstarVal finiteBstarVal_defined S (program j) x t
    obtain ⟨w, hw_sel⟩ := succ_ne0 (chooseVal_ne_zero htr_seq htr_lh hspec.2.2)
    obtain ⟨m, _, rfl, hwm, hlhw, _, _⟩ := chooseVal_sound hw_sel
    have hmem_S' : TableMem (π₁ (scheduleStepVal p j st)) (candWord n m) := by
      rw [scheduleStepVal_eq_pos hres1 hw_sel, pi₁_pair, tableMem_consTable hst.1.1]; exact Or.inl (norm_of_word hwm).symm
    have hS'1 : finiteBstarVal (π₁ (scheduleStepVal p j st)) (candWord n m) = 1 := by unfold finiteBstarVal; simp [hmem_S']
    exact zero_ne_one (hsb0.symm.trans ((satBoolVal_testCircuitHFS finiteBstarVal finiteBstarVal_defined T n).mpr
      ⟨bitsHFS n m, bitsHFS_word n m, bitsHFS_lh n m, (hag _ hwm (hpi2 ▸ hlhw ▸ protectionVal_block L n tr)).trans hS'1⟩))

/-- Uniform family defeat in `Peano`: for every `i < p` (including nonstandard parameters),
`scheduleFamily p` defeats candidate `i` at `x = testCircuitHFS (stageLengthVal p i (scheduleState p i))`
(whose normalized length is `≥ p`). -/
theorem scheduleFamily_defeats_stage [V↓[ℒₒᵣ] ⊧* Peano] {p i : V} (hi : i < p) :
    let n := stageLengthVal p i (scheduleState p i)
    let x := testCircuitHFS n
    let t := clock i x
    let S_p := π₁ (scheduleState p p)
    p ≤ WordNormalization.length x ∧
      ¬((satBoolVal finiteBstarVal finiteBstarVal_defined S_p x = 1 ∧
          evalOracle finiteBstarVal finiteBstarVal_defined S_p (program i) x t = 2) ∨
        (satBoolVal finiteBstarVal finiteBstarVal_defined S_p x = 0 ∧
          evalOracle finiteBstarVal finiteBstarVal_defined S_p (program i) x t = 1)) := by
  refine ⟨freshLengthVal_input_guard i p (π₂ (scheduleState p i)), ?_⟩
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp hi)
  apply scheduleStep_robust (T := π₁ (scheduleState p p)) (scheduleState_structural p i)
  intro q hq hlen
  rw [← scheduleState_succ] at hlen ⊢
  have hfw := (scheduleState_forward_agree p (i + 1) d hq hlen).1
  rwa [← hd] at hfw

end ScheduleModel

/-! ### `Nat` Correspondence for `scheduleState` and `scheduleFamily` -/

private theorem sub_nat_one (a : Nat) :
    @HSub.hSub Nat Nat Nat (@instHSub Nat instSub_foundation) (a + 1) 1 = a :=
  add_sub_self (a := a) (b := (1 : Nat))

section NatSec2
open PNP.OracleFiniteSchedule (State step candidate stageLength result asked selected state family)

/-- `Nat` correspondence: `scheduleStepVal` matches `OracleFiniteSchedule.step bstar`. -/
theorem scheduleStepVal_nat (p j : Nat) (s : State) :
    scheduleStepVal (V := Nat) p j ⟪encodeTableNat s.1, s.2⟫ =
      (⟪encodeTableNat (step bstar p j s).1, (step bstar p j s).2⟫ : Nat) := by
  have hcand := projections_nat j
  have he : program (V := Nat) j = (candidate j).1 := congrArg (fun t : Nat × Nat × Nat => t.1) hcand
  have hc : coefficient (V := Nat) j = (candidate j).2.1 := congrArg (fun t : Nat × Nat × Nat => t.2.1) hcand
  have hk : exponent (V := Nat) j = (candidate j).2.2 := congrArg (fun t : Nat × Nat × Nat => t.2.2) hcand
  have hn : stageLengthVal (V := Nat) p j ⟪encodeTableNat s.1, s.2⟫ = stageLength p j s := by
    simp [stageLengthVal, hc, hk, freshLengthVal_nat, stageLength]
  set n := stageLength p j s; set t := PNP.OracleFiniteSchedule.clock j n
  have ht : clock (V := Nat) j (encodeWordNat (PNP.OracleCircuitFresh.input n)) = t := by
    simp [clock, hc, hk, encodeWordNat_eq, PNP.OracleFiniteSchedule.clock, PNP.OracleCircuitFresh.fuel, t]
  have hev : evFB (V := Nat) (encodeTableNat s.1) (program j) (encodeWordNat (PNP.OracleCircuitFresh.input n)) t =
      match result bstar p j s with | none => 0 | some false => 1 | some true => 2 :=
    he ▸ evalOracle_nat finiteBstarVal finiteBstarVal_defined (encodeTableNat s.1) (candidate j).1
      (PNP.OracleTapeMachine.finiteOracle bstar s.1) (finiteBstarVal_nat s.1) (PNP.OracleCircuitFresh.input n) t
  have htr : trFB (V := Nat) (encodeTableNat s.1) (program j) (encodeWordNat (PNP.OracleCircuitFresh.input n)) t =
      encodeTableNat (asked bstar p j s) :=
    he ▸ transcriptOracle_nat finiteBstarVal finiteBstarVal_defined (encodeTableNat s.1) (candidate j).1
      (PNP.OracleTapeMachine.finiteOracle bstar s.1) (finiteBstarVal_nat s.1) (PNP.OracleCircuitFresh.input n) t
  unfold scheduleStepVal; dsimp only
  rw [pi₁_pair, pi₂_pair, hn, testCircuitHFS_nat, ht, hev, htr, chooseVal_nat, protectionVal_nat]
  unfold step selected
  change ⟪_, _⟫ = ⟪encodeTableNat (((if result bstar p j s = some false then PNP.FreshBlock.choose n t (asked bstar p j s) else none).map (· :: s.1)).getD s.1), _⟫
  cases result bstar p j s with
  | none => simp [n]
  | some b => cases b with
    | true => simp [n]
    | false => cases PNP.FreshBlock.choose n t (asked bstar p j s) with
      | none => simp [n]
      | some q =>
        simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Option.map_some, Option.getD_some]
        rw [sub_nat_one, consTable_nat]

/-- `Nat` correspondence: `scheduleState` matches `OracleFiniteSchedule.state bstar`. -/
theorem scheduleState_nat (p j : Nat) :
    scheduleState (V := Nat) p j = (⟪encodeTableNat (state bstar p j).1, (state bstar p j).2⟫ : Nat) := by
  induction j with | zero => simp [state] | succ j ih => rw [scheduleState_succ, ih, scheduleStepVal_nat]; rfl

/-- `Nat` correspondence: `scheduleFamilyVal` matches `OracleFiniteSchedule.family bstar`. -/
theorem scheduleFamilyVal_nat (p : Nat) (q : List Bool) :
    scheduleFamilyVal (V := Nat) p (encodeWordNat q) = if family bstar p q then 1 else 0 := by
  rw [scheduleFamilyVal, scheduleState_nat, pi₁_pair, finiteBstarVal_nat]; rfl

/-- `Nat` correspondence: `scheduleFamilyDef` matches `OracleFiniteSchedule.family bstar p q = true`. -/
theorem scheduleFamilyDef_nat (p : Nat) (q : List Bool) :
    scheduleFamilyDef.Evalb (M := Nat) ![p, encodeWordNat q] ↔ family bstar p q = true := by
  rw [scheduleFamilyDef_eval, scheduleFamilyVal_nat]; cases family bstar p q <;> simp
end NatSec2

/-! ### Uniform `Peano` Theorems for `scheduleState` and `scheduleFamily` -/

/-- Clocked Boolean evaluation relation `R_O(w, x, b)` for packed oracle-machine candidate
`w = ⟪e, ⟪c, k⟫⟫` under polynomial clock `c * (length x + 1)^k`. -/
def oracleClockedRel (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 3 :=
  “w x b. b < 2 ∧ ∃ e t, !programDef.val e w ∧ !clockDef.val t w x ∧
    !(oracleRunTrace O) (b + 1) e x t”

/-- Specified `(e, c, k)` candidate certificate formula for `satFormula O`. -/
def oracleSpecCertOf (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  PNP.LanguageTransport.certificate (oracleClockedRel O) (satFormula O)

private theorem oracleSpecCertOf_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (O : ArithmeticSemisentence 1) (w : V) :
    (oracleSpecCertOf O).Evalb ![w] ↔
      ∀ x : V, ((satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![2, program w, x, clock w x]) ∧
        (¬(satFormula O).Evalb ![x] → (oracleRunTrace O).Evalb ![1, program w, x, clock w x]) := by
  refine Iff.trans (b := ∀ x : V,
      ((satFormula O).Evalb ![x] → (1 : V) < 2 ∧ ∃ e t, e = program w ∧ t = clock w x ∧ (oracleRunTrace O).Evalb ![1 + 1, e, x, t]) ∧
      (¬(satFormula O).Evalb ![x] → (0 : V) < 2 ∧ ∃ e t, e = program w ∧ t = clock w x ∧ (oracleRunTrace O).Evalb ![0 + 1, e, x, t]))
    (by simp only [oracleSpecCertOf, oracleClockedRel, PNP.LanguageTransport.certificate, Evalb, eval_all, eval_ex,
      map_and, map_imply, HomClass.map_neg, eval_substs, eval_operator, oLt, comp₁, comp₂, comp₃, comp₄, val_bvar,
      val_operator, cons_val_zero, cons_val_one, cons_val_succ, oZ, oO, oN, oAdd, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, and_eq, arrow_eq, neg_eq, program_defined.iff, clock_defined.iff]; exact Iff.rfl) ?_
  refine forall_congr' fun x => and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · exact ⟨fun h => h.2.elim fun _ he => he.elim fun _ ht => ht.1 ▸ ht.2.1 ▸ (one_add_one_eq_two (R := V)) ▸ ht.2.2,
      fun h => ⟨one_lt_two, _, _, rfl, rfl, (one_add_one_eq_two (R := V)).symm ▸ h⟩⟩
  · exact ⟨fun h => h.2.elim fun _ he => he.elim fun _ ht => ht.1 ▸ ht.2.1 ▸ zero_add (1 : V) ▸ ht.2.2,
      fun h => ⟨Arithmetic.two_pos, _, _, rfl, rfl, (zero_add (1 : V)).symm ▸ h⟩⟩

/-- Any oracle `O` agreeing on binary words with `finiteBstarVal e` (for a `ReservedTable e`) admits a 1-query linear-clock solver satisfying `oracleSpecCertOf O`. -/
theorem oracleSpecCert_of_reserved_table {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) {e : V} (he : ReservedTable e)
    (hag : ∀ q : V, Word q → (O.Evalb ![q] ↔ finiteBstarVal e q = 1)) :
    (oracleSpecCertOf O).Evalb ![pack (compileOneQuery e) (3 * e + 31) 1] := by
  have h0 := models_iff.mp (Theory.Proof.sound (pa_reserved_table_solves_oracle O) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano))
  change FirstOrder.Semiformula.Eval ![] Empty.elim _ at h0
  simp only [eval_all, eval_ex, map_imply, map_iff, map_and, HomClass.map_neg, eval_substs, arrow_eq, iff_eq, and_eq, neg_eq,
    reservedTable_defined.iff, word_defined.iff, compileOneQuery_defined.iff, WordNormalization.length_defined.iff,
    comp₁, comp₂, comp₄, val_operator, val_bvar, cons_val_zero, cons_val_one, cons_val_succ,
    oO, oN, oAdd, oMul, Nat.cast_ofNat, Nat.cast_one] at h0
  rw [oracleSpecCertOf_eval]
  exact (h0 e he fun q hq => (hag q hq).trans (finiteBstarDef_eval e q).symm).elim fun _ hc =>
    hc.1 ▸ fun x => by rw [program_pack, clock_pack, power_one]; exact hc.2 x _ rfl

/-- Any oracle `O` agreeing on binary words with `scheduleFamilyVal p` defeats every indexed candidate `i < p` under `oracleSpecCertOf O`. -/
theorem oracleSpecCert_defeated_by_schedule {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) {p i : V} (hi : i < p)
    (hag : ∀ q : V, Word q → (O.Evalb ![q] ↔ scheduleFamilyVal p q = 1)) :
    ¬(oracleSpecCertOf O).Evalb ![i] := fun hcert => by
  rw [oracleSpecCertOf_eval] at hcert
  set n := stageLengthVal p i (scheduleState p i); set x := testCircuitHFS n; set t := clock i x; set S_p := π₁ (scheduleState p p)
  have hsat_iff : (satFormula O).Evalb ![x] ↔ sbFB S_p x = 1 :=
    satFormula_iff_satBoolVal finiteBstarVal finiteBstarVal_defined fun q hq _ => hag q hq
  obtain ⟨tr, htr⟩ := isOracleTrace_exists O (program i) x t
  have hfin : observeOracle (program i) (znth tr t) = evFB S_p (program i) x t :=
    congrArg (observeOracle (program i)) (isOracleTrace_eq_execOracle finiteBstarVal finiteBstarVal_defined hag htr t (le_refl _))
  have hextr {b : V} (hr : (oracleRunTrace O).Evalb ![b, program i, x, t]) : evFB S_p (program i) x t = b :=
    ((oracleRunTrace_eval O b (program i) x t).mp hr).2.elim fun _ htr' => by
      rw [← hfin, ← isOracleTrace_unique htr'.1 htr t (le_refl _)]; exact htr'.2.symm
  have hdef := (scheduleFamily_defeats_stage hi).2
  rcases b01_cases (satBoolVal_lt_two finiteBstarVal finiteBstarVal_defined S_p x) with hsb0 | hsb1
  · exact hdef (Or.inr ⟨hsb0, hextr ((hcert x).2 fun hs => zero_ne_one (hsb0.symm.trans (hsat_iff.mp hs)))⟩)
  · exact hdef (Or.inl ⟨hsb1, hextr ((hcert x).1 (hsat_iff.mpr hsb1))⟩)

/-- Uniform `Peano` structural, reserved-table, support-bound (`lh S_p ≤ p`), and
prefix-agreement (`length q ≤ p → family p q ↔ bstar q`) invariants for `scheduleFamilyDef`. -/
theorem pa_schedule_invariants :
    Peano ⊢ (“∀ p, ∃ st S lS, !scheduleStateOrderedDef.val st p p ∧ !pi₁Def.val S st ∧
      !reservedTableDef.val S ∧ !lhDef.val lS S ∧ lS ≤ p ∧
      (∀ q, (!scheduleFamilyDef p q ↔ !finiteBstarDef S q)) ∧
      (∀ q lq, !PNP.WordNormalization.lengthDef.val lq q → lq ≤ p →
        (!scheduleFamilyDef p q ↔ !bstarDef q))” : ArithmeticSentence) :=
  complete.{0} Peano _ fun M _ _ => by
    rw [models_iff]; change FirstOrder.Semiformula.Eval ![] Empty.elim _
    refine (show _ ↔ ∀ p : M, ∃ st S lS, st = scheduleState p p ∧ S = π₁ st ∧ ReservedTable S ∧ lS = lh S ∧ lS ≤ p ∧
        (∀ q, scheduleFamilyVal p q = 1 ↔ finiteBstarVal S q = 1) ∧
        (∀ q lq, lq = WordNormalization.length q → lq ≤ p → (scheduleFamilyVal p q = 1 ↔ bstarVal1 q = 1)) by
      simp only [eval_all, eval_ex, map_and, map_imply, map_iff, eval_substs, eval_operator, oLe,
        and_eq, arrow_eq, iff_eq, scheduleState_ordered_defined.iff, pi₁_defined.iff, reservedTable_defined.iff, lh_defined.iff,
        WordNormalization.length_defined.iff, comp₁, comp₂, val_bvar, cons_val_zero, cons_val_one, cons_val_succ,
        scheduleFamilyDef_eval, finiteBstarDef_eval, bstarDef_eval]; exact Iff.rfl).mpr fun p =>
      ⟨_, _, _, rfl, rfl, scheduleFamily_reserved p, rfl, scheduleFamily_support_bound p,
        fun _ => Iff.rfl, fun q _ hl hq => by rw [scheduleFamilyVal_prefix p q (hl ▸ hq)]⟩

/-- Uniform `Peano` solver & indexed candidate defeat for any oracle `O` agreeing on binary words
with `scheduleFamilyDef p` (handling arbitrary nonstandard `p, e, c, k`). -/
theorem pa_schedule_solves_and_defeats (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ p, (∀ q, !PNP.WordNormalization.wordDef.val q → (!O q ↔ !scheduleFamilyDef p q)) →
      (∃ w, !(oracleSpecCertOf O) w) ∧
      (∀ i < p, ¬!(oracleSpecCertOf O) i) ∧
      (∀ e c k w, !packDef.val w e c k → w < p → ¬!(oracleSpecCertOf O) w)” : ArithmeticSentence) :=
  complete.{0} Peano _ fun M _ _ => by
    rw [models_iff]; change FirstOrder.Semiformula.Eval ![] Empty.elim _
    refine (show _ ↔ ∀ p : M, (∀ q : M, Word q → (O.Evalb ![q] ↔ scheduleFamilyVal p q = 1)) →
        (∃ w : M, (oracleSpecCertOf O).Evalb ![w]) ∧ (∀ i : M, i < p → ¬(oracleSpecCertOf O).Evalb ![i]) ∧
        (∀ e c k w : M, w = pack e c k → w < p → ¬(oracleSpecCertOf O).Evalb ![w]) by
      simp only [eval_all, eval_ex, eval_ballLT, map_imply, map_iff, map_and, HomClass.map_neg, eval_substs,
        eval_operator, oLt, arrow_eq, iff_eq, and_eq, neg_eq, word_defined.iff, pack_defined.iff, comp₁, comp₂, val_bvar,
        cons_val_zero, cons_val_one, cons_val_succ, scheduleFamilyDef_eval]; exact Iff.rfl).mpr fun p hag =>
      ⟨⟨_, oracleSpecCert_of_reserved_table O (scheduleFamily_reserved p) hag⟩,
        fun _ hi => oracleSpecCert_defeated_by_schedule O hi hag, fun _ _ _ _ _ hlt => oracleSpecCert_defeated_by_schedule O hlt hag⟩

end ScheduleInternalization

/-! ## Section 3: Specified-Clock Witness-Bounded Oracle Consistency Switch -/

section SpecifiedClockSwitch
open PNP.OracleTrigger (triggeredOracle firstTrigger firstTrigger_none_iff firstTrigger_some_spec no_trigger_eq_baseline)
open PNP.WitnessBoundedTrigger (hit hitDef hit_iff hit_primrec exists_hit_iff_proof hit_implies_proof)
open PNP.WitnessBoundedSwitch (leastHit leastHitDef leastHitDef_eval leastHit_unique exists_leastHit leastHit_iff)
open PNP.OracleFiniteSchedule (family family_primrec)
open PNP.StandardRoot (Heyting intuitionisticReading)
open PNP.BoundedTranslation (Bounded PrenexBounded heyting_existential_erasure existential_iff_pa_certificate stability_iff_conditional_pa_certificate)
open PNP.FiniteObstruction (someProof someProof_eval boundedProofLE boundedProofLE_eval finite_obstruction_inclusive)
open PNP.CodedClockedFamily (index)

/-- Witness-bounded triggered oracle over `CircuitClosureOracle.bstar` switching to
`OracleFiniteSchedule.family bstar (r + 1)` at the least witness-bounded hit stage `r ≤ |q|`. -/
noncomputable def specifiedSwitchedOracle : List Bool → Bool :=
  triggeredOracle List.length bstar (fun r => family bstar (r + 1)) hit

/-- `OracleFiniteSchedule.firstTrigger test` is primitive recursive whenever `test` is primitive recursive. -/
theorem firstTrigger_primrec {test : Nat → Bool} (ht : Primrec test) : Primrec (firstTrigger test) := by
  have hn1 : Primrec (fun p : Unit × Nat × Option Nat => p.2.1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have hacc : Primrec (fun p : Unit × Nat × Option Nat => p.2.2) := Primrec.snd.comp Primrec.snd
  have hstep := Primrec.ite (Primrec.eq.comp hacc (Primrec.const (none : Option Nat)))
    (Primrec.ite (Primrec.eq.comp (ht.comp hn1) (Primrec.const true)) (Primrec.option_some.comp hn1) (Primrec.const none)) hacc
  have hrec : Primrec₂ (fun (_ : Unit) (n : Nat) => firstTrigger test n) :=
    (Primrec.nat_rec (Primrec.const (if test 0 then some 0 else none)) hstep.to₂).of_eq fun () n => by
      induction n with | zero => rfl | succ n ih => simp only [Nat.rec_add_one, ih, firstTrigger]; cases firstTrigger test n <;> cases test (n + 1) <;> rfl
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- `specifiedSwitchedOracle` is primitive recursive as a binary oracle `List Bool → Bool`. -/
theorem specifiedSwitchedOracle_primrec : Primrec specifiedSwitchedOracle :=
  (Primrec.option_getD.comp (Primrec.option_map ((firstTrigger_primrec hit_primrec).comp Primrec.list_length)
    (((family_primrec bstar bstar_primrec).comp (Primrec.succ.comp Primrec.snd) Primrec.fst).to₂)) bstar_primrec).of_eq fun q => by
    simp only [specifiedSwitchedOracle, triggeredOracle]; cases firstTrigger hit q.length <;> rfl

/-- Abstract positive `𝚺ᴬ₁` defining formula for the witness-bounded switched oracle. -/
noncomputable def switchedOraclePosOf (FamVal : 𝚺ᴬ₁.Semisentence 3) (BVal : 𝚺ᴬ₁.Semisentence 2) :
    𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “q. ∃ l, !WordNormalization.lengthDef l q ∧
    ((∃ r <⁺ l, !leastHitDef.val r ∧ !FamVal 1 (r + 1) q) ∨ ((∀ r <⁺ l, ¬!leastHitDef.val r) ∧ !BVal 1 q))”

/-- Abstract negative `𝚺ᴬ₁` defining formula for the witness-bounded switched oracle. -/
noncomputable def switchedOracleNegOf (FamVal : 𝚺ᴬ₁.Semisentence 3) (BVal : 𝚺ᴬ₁.Semisentence 2) :
    𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “q. ∃ l, !WordNormalization.lengthDef l q ∧
    ((∃ r <⁺ l, !leastHitDef.val r ∧ !FamVal 0 (r + 1) q) ∨ ((∀ r <⁺ l, ¬!leastHitDef.val r) ∧ !BVal 0 q))”

/-- Concrete `𝚺ᴬ₁` positive defining formula for `specifiedSwitchedOracle`. -/
noncomputable def specifiedSwitchedOraclePos : 𝚺ᴬ₁.Semisentence 1 :=
  switchedOraclePosOf scheduleFamilyValDef bstarVal1Def

/-- Concrete `𝚺ᴬ₁` negative defining formula for `specifiedSwitchedOracle`. -/
noncomputable def specifiedSwitchedOracleNeg : 𝚺ᴬ₁.Semisentence 1 :=
  switchedOracleNegOf scheduleFamilyValDef bstarVal1Def

/-- Arithmetic semisentence defining `specifiedSwitchedOracle` (`specifiedSwitchedOraclePos.val`). -/
noncomputable def specifiedSwitchedOracleDef : ArithmeticSemisentence 1 :=
  specifiedSwitchedOraclePos.val

section SwitchedOracleModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem sw_eq {L : V} {P : V → Prop} {f : V → V} {b c : V} :
    (∃ l, l = L ∧ ((∃ r ≤ l, P r ∧ c = f r) ∨ ((∀ r ≤ l, ¬P r) ∧ c = b))) ↔
      (∃ r ≤ L, P r ∧ f r = c) ∨ ((∀ r ≤ L, ¬P r) ∧ b = c) :=
  ⟨fun hx => hx.elim fun _ hl => hl.1 ▸ hl.2.imp (fun he => he.elim fun r hr => ⟨r, hr.1, hr.2.1, hr.2.2.symm⟩) fun ha => ⟨ha.1, ha.2.symm⟩,
   fun hr => ⟨_, rfl, hr.imp (fun he => he.elim fun r hr => ⟨r, hr.1, hr.2.1, hr.2.2.symm⟩) fun ha => ⟨ha.1, ha.2.symm⟩⟩⟩

private theorem switchedOraclePosOf_eval (FamVal : 𝚺ᴬ₁.Semisentence 3) (BVal : 𝚺ᴬ₁.Semisentence 2)
    (famFn : V → V → V) (hFam : 𝚺ᴬ₁-Function₂[V] famFn via FamVal) (bFn : V → V) (hB : 𝚺ᴬ₁-Function₁[V] bFn via BVal) (q : V) :
    (switchedOraclePosOf FamVal BVal).val.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ famFn (r + 1) q = 1) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r]) ∧ bFn q = 1) :=
  Iff.trans (b := ∃ l, l = WordNormalization.length q ∧
      ((∃ r ≤ l, leastHitDef.val.Evalb ![r] ∧ (1 : V) = famFn (r + 1) q) ∨ ((∀ r ≤ l, ¬leastHitDef.val.Evalb ![r]) ∧ (1 : V) = bFn q)))
    (by simp only [switchedOraclePosOf, Semiformula.val_mkSigma, Evalb, eval_ex, eval_bexsLTSucc, eval_ballLTSucc,
      map_and, map_or, HomClass.map_neg, eval_substs, and_eq, or_eq, neg_eq, WordNormalization.length_defined.iff,
      hFam.iff, hB.iff, comp₁, comp₂, comp₃, val_operator, val_bvar, cons_val_zero, cons_val_one, cons_val_succ,
      oO, oN, oAdd, Nat.cast_one, lt_succ_iff_le]; exact Iff.rfl) sw_eq

private theorem switchedOracleNegOf_eval (FamVal : 𝚺ᴬ₁.Semisentence 3) (BVal : 𝚺ᴬ₁.Semisentence 2)
    (famFn : V → V → V) (hFam : 𝚺ᴬ₁-Function₂[V] famFn via FamVal) (bFn : V → V) (hB : 𝚺ᴬ₁-Function₁[V] bFn via BVal) (q : V) :
    (switchedOracleNegOf FamVal BVal).val.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ famFn (r + 1) q = 0) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r]) ∧ bFn q = 0) :=
  Iff.trans (b := ∃ l, l = WordNormalization.length q ∧
      ((∃ r ≤ l, leastHitDef.val.Evalb ![r] ∧ (0 : V) = famFn (r + 1) q) ∨ ((∀ r ≤ l, ¬leastHitDef.val.Evalb ![r]) ∧ (0 : V) = bFn q)))
    (by simp only [switchedOracleNegOf, Semiformula.val_mkSigma, Evalb, eval_ex, eval_bexsLTSucc, eval_ballLTSucc,
      map_and, map_or, HomClass.map_neg, eval_substs, and_eq, or_eq, neg_eq, WordNormalization.length_defined.iff,
      hFam.iff, hB.iff, comp₁, comp₂, comp₃, val_operator, val_bvar, cons_val_zero, cons_val_one, cons_val_succ,
      oZ, oO, oN, oAdd, Nat.cast_zero, Nat.cast_one, lt_succ_iff_le]; exact Iff.rfl) sw_eq

/-- Semantic characterization of `specifiedSwitchedOracleDef` in any `𝗜𝚺₁` model `V`. -/
@[simp] theorem specifiedSwitchedOracleDef_eval (q : V) :
    specifiedSwitchedOracleDef.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ scheduleFamilyVal (r + 1) q = 1) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r]) ∧ bstarVal1 q = 1) :=
  switchedOraclePosOf_eval scheduleFamilyValDef bstarVal1Def scheduleFamilyVal scheduleFamilyVal_defined bstarVal1 bstarVal1_defined q

/-- Complementarity: `specifiedSwitchedOracleNeg` holds iff `¬specifiedSwitchedOracleDef` in `V`. -/
theorem specifiedSwitchedOracleNeg_eval (q : V) :
    specifiedSwitchedOracleNeg.val.Evalb ![q] ↔ ¬specifiedSwitchedOracleDef.Evalb ![q] := by
  rw [specifiedSwitchedOracleNeg,
    switchedOracleNegOf_eval scheduleFamilyValDef bstarVal1Def scheduleFamilyVal scheduleFamilyVal_defined bstarVal1 bstarVal1_defined q,
    specifiedSwitchedOracleDef_eval]
  by_cases hex : ∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r]
  · obtain ⟨r₀, hr₀_le, hr₀⟩ := hex
    have hnotall : ¬∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r] := fun hall => hall r₀ hr₀_le hr₀
    have hex_eq (b : V) : (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ scheduleFamilyVal (r + 1) q = b) ↔
        scheduleFamilyVal (r₀ + 1) q = b :=
      ⟨fun hx => hx.elim fun _ hr => leastHit_unique hr.2.1 hr₀ ▸ hr.2.2, fun hb => ⟨r₀, hr₀_le, hr₀, hb⟩⟩
    rw [hex_eq 0, hex_eq 1]
    rcases b01_cases (scheduleFamilyVal_lt_two (r₀ + 1) q) with h | h <;> simp [-leastHitDef_eval, h, hnotall]
  · have hall : ∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r] := fun r hle hr => hex ⟨r, hle, hr⟩
    have hnoex (b : V) : ¬∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ scheduleFamilyVal (r + 1) q = b :=
      fun hx => hx.elim fun r hr => hex ⟨r, hr.1, hr.2.1⟩
    rcases b01_cases (bstarVal1_lt_two q) with h0 | h1
    · exact ⟨fun _ hb => zero_ne_one (h0.symm.trans (hb.elim (fun hx => (hnoex 1 hx).elim) And.right)), fun _ => Or.inr ⟨hall, h0⟩⟩
    · exact ⟨fun hn => (hn.elim (hnoex 0) fun hx => zero_ne_one (hx.2.symm.trans h1)).elim, fun hnp => (hnp (Or.inr ⟨hall, h1⟩)).elim⟩

/-- Global alignment at the least witness-bounded hit stage `r₀`: for EVERY element `q : V`
(both `r₀ ≤ length q` and short queries `length q < r₀` via `scheduleFamilyVal_prefix`),
`specifiedSwitchedOracleDef` agrees with `scheduleFamilyVal (r₀ + 1)`. -/
theorem specifiedSwitchedOracle_at_leastHit {r₀ : V} (hr₀ : leastHitDef.val.Evalb ![r₀]) (q : V) :
    specifiedSwitchedOracleDef.Evalb ![q] ↔ scheduleFamilyVal (r₀ + 1) q = 1 := by
  rw [specifiedSwitchedOracleDef_eval]
  rcases le_or_gt r₀ (WordNormalization.length q) with hle | hlt
  · exact ⟨fun h => h.elim (fun hx => hx.elim fun _ hr => leastHit_unique hr.2.1 hr₀ ▸ hr.2.2) fun hx => (hx.1 r₀ hle hr₀).elim,
      fun hf => Or.inl ⟨r₀, hle, hr₀, hf⟩⟩
  · have hall : ∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r] :=
      fun r hr_le hr => not_lt_of_ge hr_le (leastHit_unique hr hr₀ ▸ hlt)
    have hpref := scheduleFamilyVal_prefix (r₀ + 1) q (le_of_lt (lt_trans hlt (lt_add_one r₀)))
    exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => (hall r hr.1 hr.2.1).elim) fun hx => hpref.trans hx.2,
      fun hf => Or.inr ⟨hall, hpref.symm.trans hf⟩⟩

/-- Global alignment when `Peano` has no contradiction proof in `V`:
`specifiedSwitchedOracleDef` agrees everywhere with `bstarVal1` (`= finiteBstarVal 0`). -/
theorem specifiedSwitchedOracle_without_hit (hno : ¬∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) (q : V) :
    specifiedSwitchedOracleDef.Evalb ![q] ↔ bstarVal1 q = 1 := by
  rw [specifiedSwitchedOracleDef_eval]
  have hall (r : V) (hr : leastHitDef.val.Evalb ![r]) : False :=
    hno ((exists_hit_iff_proof (V := V)).mp ⟨r, ((leastHitDef_eval r).mp hr).1⟩)
  exact ⟨fun h => h.elim (fun hx => hx.elim fun r hr => (hall r hr.2.1).elim) And.right, fun hb => Or.inr ⟨fun r _ => hall r, hb⟩⟩

/-- With the empty override table `0`, `finiteBstarVal 0` coincides with `bstarVal1`. -/
theorem finiteBstarVal_zero_eq_bstarVal1 (q : V) : finiteBstarVal (0 : V) q = bstarVal1 q := by
  have hnm : ¬TableMem (0 : V) q := fun hx => hx.2.elim fun _ hi => not_lt0 (lh_z (V := V) ▸ hi.1)
  unfold finiteBstarVal; rcases b01_cases (bstarVal1_lt_two q) with h | h <;> simp [hnm, h]

/-- The empty sequence `0` is trivially a `ReservedTable`. -/
theorem reservedTable_zero : ReservedTable (0 : V) := ⟨sequence_zero, fun _ hi => not_lt0 (lh_z (V := V) ▸ hi)⟩

end SwitchedOracleModel

/-- Exact standard-model correspondence between `specifiedSwitchedOracle` on `List Bool`
and `specifiedSwitchedOracleDef` on `encodeWordNat`. -/
theorem specifiedSwitchedOracle_correspondence (q : List Bool) :
    specifiedSwitchedOracle q = true ↔ specifiedSwitchedOracleDef.Evalb (M := Nat) ![encodeWordNat q] := by
  set L := WordNormalization.length (V := Nat) (encodeWordNat q)
  have hlen : L = q.length := by simpa [L, encodeWordNat_eq] using WordNormalization.length_encodeWord (V := Nat) q
  unfold specifiedSwitchedOracle triggeredOracle
  cases hs : firstTrigger hit q.length with
  | none =>
    simp only [hs]
    have hnone := (firstTrigger_none_iff hit q.length).mp hs
    have hall : ∀ r : Nat, @LE.le Nat instLE_foundation r L → ¬leastHitDef.val.Evalb (M := Nat) ![r] := fun r hr_le hr => by
      rw [hlen, Arithmetic.le_def] at hr_le
      exact Bool.noConfusion ((hnone r (hr_le.elim (fun h => h ▸ Nat.le_refl _) Nat.le_of_lt)).symm.trans
        ((Bool.and_eq_true _ _).mp ((leastHit_iff r).mpr hr)).1)
    rw [specifiedSwitchedOracleDef_eval, show (_ ↔ bstarVal1 (V := Nat) (encodeWordNat q) = 1) from
      ⟨fun h => h.elim (fun hx => hx.elim fun r hr => (hall r hr.1 hr.2.1).elim) And.right, fun hb => Or.inr ⟨hall, hb⟩⟩, bstarVal1_nat]
    cases bstar q <;> simp
  | some r₀ =>
    simp only [hs]
    obtain ⟨_, hhit, hmin⟩ := firstTrigger_some_spec hit q.length r₀ hs
    have hleast : leastHitDef.val.Evalb (M := Nat) ![r₀] := (leastHit_iff r₀).mp (by
      unfold leastHit; refine (Bool.and_eq_true _ _).mpr ⟨hhit, ?_⟩
      rw [List.any_eq_false.mpr fun s hs' => by rw [hmin s (List.mem_range.mp hs')]; decide]; rfl)
    rw [specifiedSwitchedOracle_at_leastHit hleast, scheduleFamilyVal_nat]; cases family bstar (r₀ + 1) q <;> simp

/-- Under `[Entailment.Consistent Peano]`, no witness-bounded hit stage fires in `Nat`,
so `specifiedSwitchedOracle` is extensionally equal to `CircuitClosureOracle.bstar`. -/
theorem specifiedSwitchedOracle_eq_bstar_fun [Entailment.Consistent Peano] : specifiedSwitchedOracle = bstar :=
  no_trigger_eq_baseline _ _ _ _ fun r => by
    cases hh : hit r with
    | false => rfl
    | true => exact (((standard_consistent Peano).mpr inferInstance) ((exists_hit_iff_proof (V := Nat)).mp ⟨r, (hit_iff r).mp hh⟩)).elim

/-- Pointwise extensional equality `specifiedSwitchedOracle q = bstar q` under `Consistent Peano`. -/
theorem specifiedSwitchedOracle_eq_bstar [Entailment.Consistent Peano] (q : List Bool) : specifiedSwitchedOracle q = bstar q :=
  congrFun specifiedSwitchedOracle_eq_bstar_fun q

/-- Specified `(e, c, k)` candidate certificate formula for `satFormula specifiedSwitchedOracleDef`. -/
noncomputable def certSpec : ArithmeticSemisentence 1 := oracleSpecCertOf specifiedSwitchedOracleDef

/-- `Peano` proves `∃ w, certSpec w` by internal case split on `∃ p, Proof Peano p ⌜⊥⌝`:
under `leastHitDef r₀`, stage `r₀ + 1` supplies a reserved finite-table 1-query solver;
without any hit, the empty reserved table `0` supplies a 1-query solver for `bstar`. -/
theorem pa_certSpec_exists : Peano ⊢ ∃¹ certSpec :=
  complete.{0} Peano _ fun M _ _ => by
    rw [models_iff]; change ∃ w : M, certSpec.Evalb ![w]
    by_cases h : ∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)
    · obtain ⟨r₀, hr₀⟩ := exists_leastHit h
      exact ⟨_, oracleSpecCert_of_reserved_table specifiedSwitchedOracleDef (scheduleFamily_reserved (r₀ + 1)) fun q _ => specifiedSwitchedOracle_at_leastHit hr₀ q⟩
    · exact ⟨_, oracleSpecCert_of_reserved_table specifiedSwitchedOracleDef reservedTable_zero fun q _ => by
        rw [specifiedSwitchedOracle_without_hit h, finiteBstarVal_zero_eq_bstarVal1]⟩

/-- Any named candidate numeral `w : Nat` certifying `certSpec/[↑w]` forces every contradiction
proof code in `Peano` to lie at or below `w`. -/
theorem named_certSpec_forces_cutoff (w : Nat) :
    Peano ⊢ certSpec/[(↑w : ClosedTerm ℒₒᵣ)] 🡒 (someProof 🡒 boundedProofLE w) := by
  have aux (Cert : ArithmeticSemisentence 1)
      (hcut : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], Cert.Evalb (M := M) ![(ORingStructure.numeral w : M)] →
        (∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)) → ∃ p : M, p ≤ (ORingStructure.numeral w : M) ∧ Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)) :
      Peano ⊢ Cert/[(↑w : ClosedTerm ℒₒᵣ)] 🡒 (someProof 🡒 boundedProofLE w) :=
    complete.{0} Peano _ fun M _ _ => by
      simpa [models_iff, someProof_eval, boundedProofLE_eval, eval_substs, constant_eq_singleton] using fun hw (p : M) hp => hcut (M := M) hw ⟨p, hp⟩
  refine aux certSpec fun {M} _ _ hw hex => ?_
  obtain ⟨r₀, hr₀⟩ := exists_leastHit hex
  have hbound : r₀ ≤ ORingStructure.numeral w := le_trans (le_of_lt (lt_add_one r₀)) (not_lt.mp fun hlt =>
    oracleSpecCert_defeated_by_schedule specifiedSwitchedOracleDef hlt (fun q _ => specifiedSwitchedOracle_at_leastHit hr₀ q) hw)
  obtain ⟨p₀, hp₀_le, hp₀⟩ := hit_implies_proof r₀ ((leastHitDef_eval r₀).mp hr₀).1
  exact ⟨p₀, hp₀_le.trans hbound, hp₀⟩

/-- Under `Consistent Peano`, no standard code `w : Nat` satisfies `Peano ⊢ certSpec/[↑w]`. -/
theorem no_named_certSpec [Entailment.Consistent Peano] (w : Nat) : Peano ⊬ certSpec/[(↑w : ClosedTerm ℒₒᵣ)] :=
  finite_obstruction_inclusive _ w (named_certSpec_forces_cutoff w)

/-- Unpacked `(e, c, k)` form of `no_named_certSpec`. -/
theorem no_named_certSpec_index [Entailment.Consistent Peano] (e c k : Nat) : Peano ⊬ certSpec/[(↑(index e c k) : ClosedTerm ℒₒᵣ)] :=
  no_named_certSpec (index e c k)

/-- Classical specified-clock oracle consistency switch: under `Consistent Peano`, `Peano ⊢ ∃¹ certSpec` while `Peano ⊬ certSpec/[↑w]` for every `w : Nat`. -/
theorem specified_oracle_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ certSpec) ∧
      ∀ w : Nat, Peano ⊬ certSpec/[(↑w : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_certSpec_exists, no_named_certSpec⟩

/-! ### Constructive `PrenexBounded` Normal Form and `Heyting` Consequences -/

private def negPiOf (Neg : 𝚺ᴬ₁.Semisentence 1) : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “q. ¬!Neg.val q”

/-- `𝚷ᴬ₁` presentation of `specifiedSwitchedOracleDef` as the negation of `specifiedSwitchedOracleNeg`. -/
noncomputable def specifiedSwitchedOraclePi : 𝚷ᴬ₁.Semisentence 1 :=
  negPiOf specifiedSwitchedOracleNeg

/-- `Peano` proves that `specifiedSwitchedOracleDef` is `Δ₁` (equivalent to both its `𝚺ᴬ₁` and `𝚷ᴬ₁` forms). -/
theorem pa_specifiedSwitchedOracle_delta1 :
    Peano ⊢ ∀¹ ((specifiedSwitchedOracleDef 🡘 specifiedSwitchedOraclePos.val) ⋏
      (specifiedSwitchedOracleDef 🡘 specifiedSwitchedOraclePi.val)) :=
  complete.{0} Peano _ fun M _ _ => by
    rw [models_iff]; change FirstOrder.Semiformula.Eval ![] Empty.elim _
    simp only [eval_all, map_and, map_iff, specifiedSwitchedOraclePi, negPiOf, Semiformula.val_mkPi,
      HomClass.map_neg, eval_substs, comp₁, val_bvar, cons_val_zero, and_eq, iff_eq, neg_eq]
    exact fun q => ⟨Iff.rfl, ((not_congr (specifiedSwitchedOracleNeg_eval q)).trans not_not).symm⟩

/-- `𝚺ᴬ₁` Boolean-value graph `[0/1]` for any `𝚫ᴬ₁` oracle given by complementary `(Opos, Oneg)`. -/
def delta1ValDef (Opos Oneg : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “b p q. p = p ∧ ((!Opos.val q ∧ b = 1) ∨ (!Oneg.val q ∧ b = 0))”

open scoped Classical in
/-- `0/1` characteristic function of an arithmetic oracle formula `O` (ignoring parameter `_p`). -/
noncomputable def delta1Val {V : Type*} [ORingStructure V]
    (O : ArithmeticSemisentence 1) (_p q : V) : V :=
  if O.Evalb ![q] then 1 else 0

private theorem delta1ValDef_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (hcomp : ∀ q : V, Oneg.val.Evalb ![q] ↔ ¬Opos.val.Evalb ![q])
    (b p q : V) :
    (delta1ValDef Opos Oneg).val.Evalb ![b, p, q] ↔ b = delta1Val (V := V) Opos.val p q := by
  classical
  have h : (delta1ValDef Opos Oneg).val.Evalb ![b, p, q] ↔
      ((Opos.val.Evalb ![q] ∧ b = 1) ∨ (Oneg.val.Evalb ![q] ∧ b = 0)) := by
    simp [delta1ValDef, eval_substs, constant_eq_singleton]
  rw [h, hcomp q]
  by_cases hq : Opos.val.Evalb ![q] <;> simp [delta1Val, hq, eq_comm]

/-- `𝚺ᴬ₁`-definability of `delta1Val Opos.val` via `delta1ValDef Opos Oneg` for any complementary `(Opos, Oneg)`. -/
theorem delta1Val_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (Opos Oneg : 𝚺ᴬ₁.Semisentence 1)
    (hcomp : ∀ q : V, Oneg.val.Evalb ![q] ↔ ¬Opos.val.Evalb ![q]) :
    𝚺ᴬ₁-Function₂[V] (delta1Val (V := V) Opos.val) via (delta1ValDef Opos Oneg) :=
  .mk fun v => by rw [fun_eq_vec_three v]; exact delta1ValDef_eval Opos Oneg hcomp _ _ _

/-- Abstract `𝚷ᴬ₁` presentation of `oracleSpecCertOf` parameterized over clock, evaluator,
and Boolean circuit-SAT graphs so `.mkPi` never unfolds nested `PR.Blueprint` DAGs. -/
def certSpecPiAux (CK : 𝚺ᴬ₁.Semisentence 3) (Ev : 𝚺ᴬ₁.Semisentence 5) (SB : 𝚺ᴬ₁.Semisentence 3) :
    𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x e t z, ¬!programDef.val e w ∨ ¬!CK.val t w x ∨ ¬!Ev.val z 0 e x t ∨
    ((z = 2 ∧ ¬!SB.val 0 0 x) ∨ (z = 1 ∧ ¬!SB.val 1 0 x))”

private theorem certSpecPiAux_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (CK : 𝚺ᴬ₁.Semisentence 3) (Ev : 𝚺ᴬ₁.Semisentence 5) (SB : 𝚺ᴬ₁.Semisentence 3)
    (hCK : 𝚺ᴬ₁-Function₂[V] clock via CK) (evFn : V → V → V → V → V)
    (hEv : 𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => evFn (v 0) (v 1) (v 2) (v 3)) Ev)
    (sbFn : V → V → V) (hSB : 𝚺ᴬ₁-Function₂[V] sbFn via SB) (hsb2 : ∀ x : V, sbFn 0 x < 2) (w : V) :
    (certSpecPiAux CK Ev SB).val.Evalb ![w] ↔
      ∀ x : V, (sbFn 0 x = 1 → evFn 0 (program w) x (clock w x) = 2) ∧ (sbFn 0 x = 0 → evFn 0 (program w) x (clock w x) = 1) := by
  refine Iff.trans (b := ∀ x e t z : V, e ≠ program w ∨ t ≠ clock w x ∨ z ≠ evFn 0 e x t ∨
      ((z = 2 ∧ (0 : V) ≠ sbFn 0 x) ∨ (z = 1 ∧ (1 : V) ≠ sbFn 0 x)))
    (by simp only [certSpecPiAux, Semiformula.val_mkPi, Evalb, eval_all, map_or, map_and, HomClass.map_neg, eval_substs,
      eval_operator, oEq, or_eq, and_eq, neg_eq, program_defined.iff, hCK.iff, hEv.iff, hSB.iff, comp₂, comp₃, comp5,
      val_operator, val_bvar, cons_val_zero, cons_val_one, cons_val_succ, oZ, oO, oN, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]; exact Iff.rfl) ?_
  refine forall_congr' fun x => ?_
  rw [show (∀ e t z : V, e ≠ program w ∨ t ≠ clock w x ∨ z ≠ evFn 0 e x t ∨
        ((z = 2 ∧ (0 : V) ≠ sbFn 0 x) ∨ (z = 1 ∧ (1 : V) ≠ sbFn 0 x))) ↔
        ((evFn 0 (program w) x (clock w x) = 2 ∧ (0 : V) ≠ sbFn 0 x) ∨ (evFn 0 (program w) x (clock w x) = 1 ∧ (1 : V) ≠ sbFn 0 x)) from
      ⟨fun hall => ((hall _ _ _).resolve_left (not_not.mpr rfl) |>.resolve_left (not_not.mpr rfl)).resolve_left (not_not.mpr rfl),
       fun h e t z =>
        if he : e = program w then if ht : t = clock w x then if hz : z = evFn 0 e x t then
          Or.inr (Or.inr (Or.inr (by rwa [hz, he, ht]))) else Or.inr (Or.inr (Or.inl hz))
        else Or.inr (Or.inl ht) else Or.inl he⟩]
  rcases b01_cases (hsb2 x) with h | h <;> simp [h, zero_ne_one, zero_ne_one.symm]

/-- Concrete `𝚺ᴬ₁` `0/1`-valued graph for `specifiedSwitchedOracleDef`. -/
noncomputable def switchedDelta1ValDef : 𝚺ᴬ₁.Semisentence 3 :=
  delta1ValDef specifiedSwitchedOraclePos specifiedSwitchedOracleNeg

/-- Pure `𝚷ᴬ₁` presentation of `certSpec`. -/
noncomputable def certSpecPi : 𝚷ᴬ₁.Semisentence 1 :=
  certSpecPiAux clockDef (evalOracleDef switchedDelta1ValDef) (satBoolValDef switchedDelta1ValDef)

/-- Constructive `Bounded` witness-collection matrix via `PNP.ConstructivePrenex.collectPi1`. -/
noncomputable def certSpecBoundedMatrix : ArithmeticSemisentence 2 :=
  PNP.ConstructivePrenex.collectPi1 certSpecPi.val

/-- Literal `PrenexBounded` (`∀¹` over `Bounded`) normal form of `certSpec`. -/
noncomputable def certSpecPrenex : ArithmeticSemisentence 1 :=
  ∀¹ certSpecBoundedMatrix

/-- `certSpecBoundedMatrix` is syntactically `Bounded`. -/
theorem certSpecBoundedMatrix_bounded : Bounded certSpecBoundedMatrix := PNP.ConstructivePrenex.collectPi1_bounded certSpecPi.pi_prop
/-- `certSpecPrenex` satisfies `PrenexBounded`. -/
theorem certSpecPrenex_supported : PrenexBounded certSpecPrenex := PNP.ConstructivePrenex.collectPi1_prenexBounded certSpecPi.pi_prop

private theorem pa_equiv_one_of_evalb (A B : ArithmeticSemisentence 1)
    (h : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (w : M), A.Evalb ![w] ↔ B.Evalb ![w]) : Peano ⊢ ∀¹ (A 🡘 B) :=
  complete.{0} Peano _ fun M _ _ => by simpa [models_iff, Evalb, constant_eq_singleton] using fun w : M => h w

private theorem pa_equiv_trans_one {A B C : ArithmeticSemisentence 1} (h₁ : Peano ⊢ ∀¹ (A 🡘 B)) (h₂ : Peano ⊢ ∀¹ (B 🡘 C)) :
    Peano ⊢ ∀¹ (A 🡘 C) := complete.{0} Peano _ fun M _ hM => by
  have s₁ := Theory.Proof.sound h₁ hM; have s₂ := Theory.Proof.sound h₂ hM
  simp [models_iff] at s₁ s₂ ⊢; exact fun w => (s₁ w).trans (s₂ w)

private theorem pa_existential_congr_one {A B : ArithmeticSemisentence 1} (h : Peano ⊢ ∀¹ (A 🡘 B)) : Peano ⊢ (∃¹ A) 🡘 ∃¹ B :=
  complete.{0} Peano _ fun M _ hM => by
    have s := Theory.Proof.sound h hM; simp [models_iff] at s ⊢; exact exists_congr s

private theorem pa_instance_congr_one {A B : ArithmeticSemisentence 1} (h : Peano ⊢ ∀¹ (A 🡘 B)) (w : Nat) :
    Peano ⊢ A/[(↑w : ClosedTerm ℒₒᵣ)] 🡘 B/[(↑w : ClosedTerm ℒₒᵣ)] := complete.{0} Peano _ fun M _ hM => by
  have s := Theory.Proof.sound h hM; simp [models_iff] at s
  simpa [models_iff, eval_substs, constant_eq_singleton] using s (ORingStructure.numeral w)

/-- `Peano` proves `∀ w, certSpec w ↔ certSpecPi w`. -/
theorem pa_certSpec_iff_certSpecPi : Peano ⊢ ∀¹ (certSpec 🡘 certSpecPi.val) := by
  refine pa_equiv_one_of_evalb certSpec certSpecPi.val fun {M} _ _ w => ?_
  let f : M → M → M := delta1Val specifiedSwitchedOracleDef
  let hO := delta1Val_defined (V := M) specifiedSwitchedOraclePos specifiedSwitchedOracleNeg fun q => specifiedSwitchedOracleNeg_eval q
  rw [certSpec, oracleSpecCertOf_eval, certSpecPi,
    certSpecPiAux_eval clockDef (evalOracleDef switchedDelta1ValDef) (satBoolValDef switchedDelta1ValDef)
      clock_defined (evalOracle f hO) (evalOracle_defined f hO) (satBoolVal f hO) (satBoolVal_defined f hO)
      (fun x => satBoolVal_lt_two f hO 0 x) w]
  refine forall_congr' fun x => ?_
  have hag : ∀ q : M, Word q → (specifiedSwitchedOracleDef.Evalb ![q] ↔ f 0 q = 1) := by
    intro q _; classical
    by_cases hq : specifiedSwitchedOracleDef.Evalb ![q] <;> simp [f, delta1Val, hq]
  have hsat : (satFormula specifiedSwitchedOracleDef).Evalb ![x] ↔ satBoolVal f hO 0 x = 1 :=
    satFormula_iff_satBoolVal f hO fun q hq _ => hag q hq
  have hnsat : ¬(satFormula specifiedSwitchedOracleDef).Evalb ![x] ↔ satBoolVal f hO 0 x = 0 := by
    rw [hsat]; rcases b01_cases (satBoolVal_lt_two f hO 0 x) with h | h <;> simp [h]
  obtain ⟨tr, htr⟩ := isOracleTrace_exists specifiedSwitchedOracleDef (program w) x (clock w x)
  have hfin : observeOracle (program w) (znth tr (clock w x)) = evalOracle f hO 0 (program w) x (clock w x) :=
    congrArg (observeOracle (program w)) (isOracleTrace_eq_execOracle f hO hag htr (clock w x) (le_refl _))
  have hrt (b : M) : (oracleRunTrace specifiedSwitchedOracleDef).Evalb ![b, program w, x, clock w x] ↔
      evalOracle f hO 0 (program w) x (clock w x) = b := by
    rw [oracleRunTrace_eval]
    exact ⟨fun hx => hx.2.elim fun _ htr' => (hfin.symm.trans (congrArg (observeOracle (program w))
        (isOracleTrace_unique htr htr'.1 (clock w x) (le_refl _)))).trans htr'.2.symm,
      fun hb => ⟨hb ▸ hfin ▸ observeOracle_lt_three _ _, tr, htr, hb.symm.trans hfin.symm⟩⟩
  rw [hnsat, hsat, hrt 2, hrt 1]

/-- `Peano` proves `∀ w, certSpecPi w ↔ certSpecPrenex w`. -/
theorem pa_certSpecPi_iff_prenex : Peano ⊢ ∀¹ (certSpecPi.val 🡘 certSpecPrenex) :=
  PNP.ConstructivePrenex.collectPi1_provable_one certSpecPi.pi_prop
/-- `Peano` proves `∀ w, certSpec w ↔ certSpecPrenex w`. -/
theorem pa_certSpec_iff_prenex : Peano ⊢ ∀¹ (certSpec 🡘 certSpecPrenex) :=
  pa_equiv_trans_one pa_certSpec_iff_certSpecPi pa_certSpecPi_iff_prenex
/-- `Peano` proves `∃¹ certSpecPrenex`. -/
theorem pa_certSpecPrenex_exists : Peano ⊢ ∃¹ certSpecPrenex :=
  (Entailment.iff_of_E (pa_existential_congr_one pa_certSpec_iff_prenex)).mp pa_certSpec_exists
/-- Under `Consistent Peano`, no standard `w : Nat` satisfies `Peano ⊢ certSpecPrenex/[↑w]`. -/
theorem no_named_certSpecPrenex [Entailment.Consistent Peano] (w : Nat) : Peano ⊬ certSpecPrenex/[(↑w : ClosedTerm ℒₒᵣ)] :=
  fun h => no_named_certSpec w ((Entailment.iff_of_E (pa_instance_congr_one pa_certSpec_iff_prenex w)).mpr h)
/-- Unpacked `(e, c, k)` form of `no_named_certSpecPrenex`. -/
theorem no_named_certSpecPrenex_index [Entailment.Consistent Peano] (e c k : Nat) :
    Peano ⊬ certSpecPrenex/[(↑(index e c k) : ClosedTerm ℒₒᵣ)] := no_named_certSpecPrenex (index e c k)
/-- Classical switch transferred to the `PrenexBounded` normal form `certSpecPrenex`. -/
theorem specified_oracle_prenex_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ certSpecPrenex) ∧ ∀ w : Nat, Peano ⊬ certSpecPrenex/[(↑w : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_certSpecPrenex_exists, no_named_certSpecPrenex⟩

private theorem negative_consequences_of_switch (A : ArithmeticSemisentence 1)
    (hex : Peano ⊢ ∃¹ A) (hno : ∀ w : Nat, Peano ⊬ A/[(↑w : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ Aᴺ)) ∧ (Heyting ⊬ ∃¹ Aᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) := by
  have hnn := (PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation A).mp hex
  have hnot : Heyting ⊬ ∃¹ Aᴺ := fun h => ((PNP.NegativeCertificates.negative_existential_iff_pa_certificate A).mp h).elim hno
  exact ⟨hnn, hnot, PNP.ObjectLogic.not_stable hnn hnot⟩

private theorem faithful_consequences_of_prenex_switch (A : ArithmeticSemisentence 1)
    (hsupp : PrenexBounded A) (hex : Peano ⊢ ∃¹ A) (hno : ∀ w : Nat, Peano ⊬ A/[(↑w : ClosedTerm ℒₒᵣ)]) :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading A))) ∧ (Heyting ⊬ ∃¹ (intuitionisticReading A)) ∧
    (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading A)) 🡒 ∃¹ (intuitionisticReading A))) := by
  open PNP.LJPropositional PNP.TranslationErasure in
  have he : H ⊢ ((∃¹ Aᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘 ((∃¹ (intuitionisticReading A) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [map_iff] using OpenTheory.ofTheory (T := H) (heyting_existential_erasure A hsupp)
  have hn' : H ⊢ ∼∼((∃¹ Aᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [HomClass.map_neg] using OpenTheory.ofTheory (T := H) ((PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation A).mp hex)
  have hnn : Heyting ⊢ ∼∼(∃¹ (intuitionisticReading A)) := OpenTheory.toTheory (T := H) (by
    simpa only [HomClass.map_neg] using Entailment.mdp (Entailment.CNNNN_of_C (Entailment.C_of_E_mp he)) hn')
  have hnot : Heyting ⊬ ∃¹ (intuitionisticReading A) := fun h => ((existential_iff_pa_certificate A hsupp).mp h).elim hno
  exact ⟨hnn, hnot, PNP.ObjectLogic.not_stable hnn hnot⟩

/-- Negative-translated `StandardRoot.Heyting` consequences for `certSpec`. -/
theorem certSpec_negative_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ certSpecᴺ)) ∧ (Heyting ⊬ ∃¹ certSpecᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ certSpecᴺ) 🡒 ∃¹ certSpecᴺ)) :=
  negative_consequences_of_switch certSpec pa_certSpec_exists no_named_certSpec

/-- Negative-translated `StandardRoot.Heyting` consequences for `certSpecPrenex`. -/
theorem certSpecPrenex_negative_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ certSpecPrenexᴺ)) ∧ (Heyting ⊬ ∃¹ certSpecPrenexᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ certSpecPrenexᴺ) 🡒 ∃¹ certSpecPrenexᴺ)) :=
  negative_consequences_of_switch certSpecPrenex pa_certSpecPrenex_exists no_named_certSpecPrenex

/-- Double-negation erasure in `Heyting`: `(∃¹ certSpecPrenexᴺ) ↔ ∃¹ (intuitionisticReading certSpecPrenex)`. -/
theorem certSpecPrenex_heyting_erasure : Heyting ⊢ (∃¹ certSpecPrenexᴺ) 🡘 ∃¹ (intuitionisticReading certSpecPrenex) :=
  heyting_existential_erasure certSpecPrenex certSpecPrenex_supported

/-- Stability characterization: `Heyting`-provable double-negation stability of `∃¹ intuitionisticReading certSpecPrenex` iff a single conditional `Peano` certificate `w : Nat`. -/
theorem certSpecPrenex_stability_iff_conditional_certificate :
    (Heyting ⊢ (∼∼(∃¹ (intuitionisticReading certSpecPrenex)) 🡒 ∃¹ (intuitionisticReading certSpecPrenex))) ↔
      ∃ w : Nat, Peano ⊢ ((∃¹ certSpecPrenex) 🡒 certSpecPrenex/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  stability_iff_conditional_pa_certificate certSpecPrenex certSpecPrenex_supported

/-- Faithful `PrenexBounded` `StandardRoot.Heyting` consequences for `certSpecPrenex`. -/
theorem certSpecPrenex_faithful_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading certSpecPrenex))) ∧ (Heyting ⊬ ∃¹ (intuitionisticReading certSpecPrenex)) ∧
    (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading certSpecPrenex)) 🡒 ∃¹ (intuitionisticReading certSpecPrenex))) :=
  faithful_consequences_of_prenex_switch certSpecPrenex certSpecPrenex_supported pa_certSpecPrenex_exists no_named_certSpecPrenex

end SpecifiedClockSwitch

end PNP.ArithmeticOracleSchedule

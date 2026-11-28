import PNP.OracleRawProgramLimit
import PNP.OracleCircuitVerifier
import PNP.ExistentialClockErasure
import PNP.WitnessBoundedSwitch

/-!
# Same-Oracle Relativized Counterexample to Constructive Witness Extraction

This module builds a single primitive-recursive oracle `counterexampleOracle`
(defined as `OracleRawProgramLimit.allClockSwitchedOracle`) on which relativized
circuit-SAT collapses to polynomial time in both `Nat` and Peano Arithmetic
(`Peano`), yet no standard program code or clocked solver certificate can be
verified in `Peano` or extracted in Heyting Arithmetic (`Heyting`).

## Main results

1. **Computable `𝚫ᴬ₁` presentation (§1):** Exhibits `𝚺ᴬ₁` positive and negative
   definitions (`counterexampleOraclePos`, `counterexampleOracleNeg`) proved
   equivalent to `counterexampleOracleDef` and its negation in `Peano`.
2. **Uniform `Peano` parser/evaluator bridge (§2):** Proves in `Peano` that the
   verifier's circuit-SAT formula `oracleCircuitSat O` is equivalent to the
   arithmetic closure formula `satFormula O`, linking `oracleRawCert` to
   `oracleRawPsi` and `oraclePsi`.
3. **Classical collapse without named certification (§3,
   `o05_same_oracle_counterexample`):** `Peano` proves an existential solver
   exists (`counterexampleExists`, `∃¹ counterexamplePsi`), and `satBool`
   belongs to `InPA counterexampleOracle`, yet for every standard `e : Nat` (and
   every specified candidate `w : Nat`), `Peano` cannot prove that `e` (or `w`)
   solves `counterexampleOracle`.
4. **Intuitionistic non-extractability (§4, `o06_heyting_consequences`):** In
   `StandardRoot.Heyting`, double-negated existence holds while bare existence
   and double-negation elimination fail, for both the faithful
   `intuitionisticReading` and the negative translation `(·)ᴺ`, on both
   `counterexampleCert` and `counterexamplePsi`.
5. **Simultaneous failure of relativized `Q1`–`Q4` (§5,
   `o07_simultaneous_q1_q4_failure`, `o07_class_collapse_counterexample`):**
   Refutes relativized classical-to-intuitionistic transfer (`RelativizedQ1`),
   Heyting double-negation stability (`RelativizedQ2`), truth-to-named-PA-proof
   (`RelativizedQ3`), and same-program conditional polynomial-time optimality
   (`RelativizedQ4`). Assuming `HasOracleTableauTransducer`, this combines with
   full relativized class collapse `InNPA counterexampleOracle ⊆ InPA counterexampleOracle`.
6. **Extensional vs. internal equality separation (§6,
   `o08_extensional_equality_separation`):** Assuming `Consistent Peano`,
   `counterexampleOracle` agrees pointwise with `bstar` on `Nat` (so the
   baseline linear-time solver `baselineSolverCode` works extensionally), and
   `Peano` certifies `baselineSolverCode` on `bstarDef`, yet `Peano` cannot
   prove wordwise equality between `counterexampleOracleDef` and `bstarDef`.

**Scope boundary.** Every theorem here concerns relativized oracle circuit-SAT
(`satBool counterexampleOracle`) and relativized classes (`InPA`, `InNPA`) over
a consistency-switched primitive-recursive oracle. Unrelativized `P vs NP` and
its unrelativized proof-theoretic counterparts remain open and are not claimed.
-/

namespace PNP.OracleCounterexample

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleCircuit PNP.OracleTapeMachine PNP.OracleComplexityClasses
open PNP.CircuitClosureOracle PNP.CircuitClosureCollapse PNP.WordNormalization PNP.HFSWordTable
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.ArithmeticOracleCore
open PNP.WordCertificates PNP.WitnessBoundedTrigger PNP.WitnessBoundedSwitch PNP.OracleTrigger
open PNP.ExistentialClockErasure PNP.StandardRoot PNP.NegativeTranslation
open PNP.ReadingTranslation PNP.TranslationErasure PNP.BoundedTranslation
open PNP.OracleCircuitVerifier
open PNP.ArithmeticCircuitClosure (bstarDef bstarDef_eval bstarVal1 bstarVal1Def bstarVal1_defined
  bstarVal1_lt_two bstarVal1_nat finiteBstarDef finiteBstarDef_eval finiteBstarVal ReservedTable
  reservedTable_defined compileOneQuery_defined compileOneQuery_natCast
  pa_reserved_table_solves_oracle satFormula satFormula_eval parseUnaryAt
  parseUnaryAt_eq_some_iff parseUnaryRel parseFieldsAt parseFieldsAt_zero parseFieldsAt_succ
  parseFieldsAt_spec gateTagAt parseGateAt parseGatesAt parseGatesAt_zero parseGatesAt_succ
  parseGatesAt_spec GateValidHFS WellFormedHFS packGate gIdx2 gSources lookupBitHFS
  mapLookupHFS mapLookupIter mapLookupConstruction evalGateProp evalGateVal
  isGateTrace_exists isGateTrace_unique)
open PNP.OracleRawProgramLimit (allClockFamilyVal allClockFamilyValDef allClockFamilyVal_defined
  allClockFamilyVal_lt_two allClockSwitchedOracle allClockSwitchedOracle_primrec
  allClockSwitchedOracle_eq_bstar allClockSwitchedOracleDef allClockSwitchedOracleDef_eval
  allClockSwitchedOracleDef_nat oracleRawCert oracleRawCert_eval
  pa_allClockSwitched_solver_exists pa_allClockSwitched_named_forces_cutoff)

open LogicalConnective.Prop Bounding.HierarchySymbol
open LogicalConnective (HomClass)
open LogicalConnective.HomClass (map_and map_imply map_iff)
open FirstOrder.Semiformula (Eval Evalb eval_all eval_ex eval_substs)
open Matrix (comp₁ comp₂ comp₄ cons_val_zero cons_val_one cons_val_succ fun_eq_vec_two fun_eq_vec_four)
open Semiterm (val_operator val_bvar)
open Entailment (mdp C_of_E_mp C_of_E_mpr C_trans)
open PNP.ArithmeticTapeWords (hfs_length_zero)

local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩
private theorem oAdd {V : Type*} [ORingStructure V] (w : Fin 2 → V) : (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val w = w 0 + w 1 := by rw [fun_eq_vec_two w]; simp
private theorem oMul {V : Type*} [ORingStructure V] (w : Fin 2 → V) : (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val w = w 0 * w 1 := by rw [fun_eq_vec_two w]; simp
private theorem oN {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : Nat) (w : Fin 0 → V) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val w = (n : V) := by rw [Matrix.empty_eq w]; simp [numeral_eq_natCast]
private theorem v2 {α} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private theorem v3 {α} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

private theorem pa_all_iff {A B : ArithmeticSemisentence 1}
    (h : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (x : M), A.Evalb ![x] ↔ B.Evalb ![x]) : Peano ⊢ ∀¹ (A 🡘 B) :=
  complete.{0} Peano _ fun M _ _ => by
    rw [models_iff]; change Eval ![] Empty.elim _; simp only [eval_all, map_iff, iff_eq]; exact h

private theorem sound_all_iff {M : Type} [ORingStructure M] [hM : M↓[ℒₒᵣ] ⊧* Peano] {A B : ArithmeticSemisentence 1}
    (h : Peano ⊢ ∀¹ (A 🡘 B)) (x : M) : A.Evalb ![x] ↔ B.Evalb ![x] := by
  have s := models_iff.mp (Theory.Proof.sound h hM)
  change Eval ![] Empty.elim _ at s; simp only [eval_all, map_iff, iff_eq] at s; exact s x

/-! ### 1. Concrete Counterexample Oracle & Computable `𝚫ᴬ₁` Presentation -/

/-- The consistency-switched primitive-recursive counterexample oracle
(`OracleRawProgramLimit.allClockSwitchedOracle`), which behaves like `bstar`
until a `Peano` proof of `⊥` appears at some rank `r ≤ |q|`, at which point it
switches to the finite-schedule diagonalizing oracle at index `r + 1`. -/
noncomputable abbrev counterexampleOracle : Word → Bool := allClockSwitchedOracle
/-- `counterexampleOracle` is primitive recursive. -/
theorem counterexampleOracle_primrec : Primrec counterexampleOracle := allClockSwitchedOracle_primrec

/-- Assuming `Peano` is consistent, the consistency switch never triggers on
standard natural numbers, so `counterexampleOracle` equals `bstar` pointwise. -/
theorem counterexampleOracle_eq_bstar [Entailment.Consistent Peano] : counterexampleOracle = bstar :=
  allClockSwitchedOracle_eq_bstar

/-- First-order arithmetic formula defining membership in `counterexampleOracle`
on encoded words. -/
noncomputable abbrev counterexampleOracleDef : ArithmeticSemisentence 1 := allClockSwitchedOracleDef

/-- Standard-model faithfulness of `counterexampleOracleDef` on encoded words. -/
theorem counterexampleOracleDef_nat (q : Word) :
    counterexampleOracleDef.Evalb (M := Nat) ![encodeWordNat q] ↔ counterexampleOracle q = true :=
  allClockSwitchedOracleDef_nat q

/-- Generic `𝚺ᴬ₁` positive definition schema for a consistency-switched oracle
built from a family graph `AF` and a baseline graph `B`: holds on `q` iff either
the least proof of `⊥` occurs at `r ≤ |q|` and `AF(1, r+1, q)` holds, or no such
proof occurs up to `|q|` and `B(1, q)` holds. -/
noncomputable def counterexamplePosOf
    (AF : 𝚺ᴬ₁.Semisentence 3) (B : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “q. ∃ l, !WordNormalization.lengthDef l q ∧
    ((∃ r <⁺ l, !leastHitDef.val r ∧ !AF 1 (r + 1) q) ∨ ((∀ r <⁺ l, ¬!leastHitDef.val r) ∧ !B 1 q))”

/-- Generic `𝚺ᴬ₁` negative (complementary) definition schema for a
consistency-switched oracle built from `AF` and `B`, matching value `0` in place
of `1`. -/
noncomputable def counterexampleNegOf
    (AF : 𝚺ᴬ₁.Semisentence 3) (B : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “q. ∃ l, !WordNormalization.lengthDef l q ∧
    ((∃ r <⁺ l, !leastHitDef.val r ∧ !AF 0 (r + 1) q) ∨ ((∀ r <⁺ l, ¬!leastHitDef.val r) ∧ !B 0 q))”

/-- `𝚺ᴬ₁` positive presentation of `counterexampleOracleDef`. -/
noncomputable def counterexampleOraclePos : 𝚺ᴬ₁.Semisentence 1 :=
  counterexamplePosOf allClockFamilyValDef bstarVal1Def

/-- `𝚺ᴬ₁` negative presentation of `¬counterexampleOracleDef`. -/
noncomputable def counterexampleOracleNeg : 𝚺ᴬ₁.Semisentence 1 :=
  counterexampleNegOf allClockFamilyValDef bstarVal1Def

section CounterexampleDelta1Model
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem counterexamplePosOf_eval {AF : 𝚺ᴬ₁.Semisentence 3} {B : 𝚺ᴬ₁.Semisentence 2}
    {famFn : V → V → V} (hFam : 𝚺ᴬ₁-Function₂[V] famFn via AF)
    {bFn : V → V} (hB : 𝚺ᴬ₁-Function₁[V] bFn via B) (q : V) :
    (counterexamplePosOf AF B).val.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ famFn (r + 1) q = 1) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r]) ∧ bFn q = 1) := by
  simp [counterexamplePosOf, hFam.iff, hB.iff, -leastHitDef_eval, eval_substs, eq_comm]

private theorem counterexampleNegOf_eval {AF : 𝚺ᴬ₁.Semisentence 3} {B : 𝚺ᴬ₁.Semisentence 2}
    {famFn : V → V → V} (hFam : 𝚺ᴬ₁-Function₂[V] famFn via AF)
    {bFn : V → V} (hB : 𝚺ᴬ₁-Function₁[V] bFn via B) (q : V) :
    (counterexampleNegOf AF B).val.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ famFn (r + 1) q = 0) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r]) ∧ bFn q = 0) := by
  simp [counterexampleNegOf, hFam.iff, hB.iff, -leastHitDef_eval, eval_substs, eq_comm]

/-- In every model of `𝗜𝚺₁`, `counterexampleOraclePos` and
`counterexampleOracleNeg` form a valid `𝚫ᴬ₁` presentation of
`counterexampleOracleDef` (total, mutually exclusive, and matching truth). -/
theorem counterexampleOracle_delta1_eval :
    (OracleDelta1Hypothesis counterexampleOracleDef
      counterexampleOraclePos counterexampleOracleNeg).Evalb (M := V) ![] := by
  rw [oracleDelta1Hypothesis_eval]; intro q _
  refine ⟨(allClockSwitchedOracleDef_eval q).trans (counterexamplePosOf_eval allClockFamilyVal_defined bstarVal1_defined q).symm, ?_⟩
  rw [counterexampleOracleNeg, counterexampleNegOf_eval allClockFamilyVal_defined bstarVal1_defined q, allClockSwitchedOracleDef_eval]
  by_cases hex : ∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r]
  · obtain ⟨r₀, hr₀_le, hr₀⟩ := hex
    have hno : ¬∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r] := fun h => h r₀ hr₀_le hr₀
    have heq (b : V) : (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ allClockFamilyVal (r + 1) q = b) ↔
        allClockFamilyVal (r₀ + 1) q = b :=
      ⟨fun hx => hx.elim fun _ hr => leastHit_unique hr.2.1 hr₀ ▸ hr.2.2, fun hb => ⟨r₀, hr₀_le, hr₀, hb⟩⟩
    rw [heq 0, heq 1]
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (allClockFamilyVal_lt_two (r₀ + 1) q)) with hv | hv <;> simp [-leastHitDef_eval, hv, hno]
  · have hall : ∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r] := fun r hr hlr => hex ⟨r, hr, hlr⟩
    have hnx (b : V) : ¬∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ allClockFamilyVal (r + 1) q = b :=
      fun hx => hx.elim fun r hr => hex ⟨r, hr.1, hr.2.1⟩
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (bstarVal1_lt_two q)) with hb | hb <;>
      simp [-leastHitDef_eval, hb, hnx 0, hnx 1] <;> exact hall

end CounterexampleDelta1Model

/-- `Peano` proves the `𝚫ᴬ₁` presentation hypothesis for `counterexampleOracleDef`. -/
theorem pa_counterexampleOracle_delta1 :
    Peano ⊢ OracleDelta1Hypothesis counterexampleOracleDef counterexampleOraclePos counterexampleOracleNeg :=
  complete.{0} Peano _ fun M _ _ => models_iff.mpr (counterexampleOracle_delta1_eval (V := M))

/-- Standard-model specialization of `counterexampleOracle_delta1_eval` at `Nat`. -/
theorem counterexampleOracle_delta1_nat :
    (OracleDelta1Hypothesis counterexampleOracleDef
      counterexampleOraclePos counterexampleOracleNeg).Evalb (M := Nat) ![] :=
  counterexampleOracle_delta1_eval (V := Nat)

/-! ### 2. Uniform `Peano` Bridge: `satFormula` ↔ `oracleCircuitSat` & `oracleRawCert` ↔ `oraclePsi` -/

section ParserAndCircuitBridge
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private def parseFieldsIterDef' : 𝚺ᴬ₁.Semisentence 4 :=
  parseFieldsHFSDef.rew (Rew.subst ![#0, #3, #1, #2])
private instance parseFields_ordered_defined :
    𝚺ᴬ₁-Function₃[V] parseFieldsHFS via parseFieldsIterDef' := .mk fun _ => by simp [parseFieldsIterDef']
private instance : 𝚺ᴬ₁-Function₃[V] parseFieldsHFS := parseFields_ordered_defined.to_definable

private abbrev fv := @DefinableFunction.var
private abbrev fc := @DefinableFunction.const
private abbrev f1 := @DefinableFunction₁.comp
private abbrev f2 := @DefinableFunction₂.comp
private abbrev f3 := @DefinableFunction₃.comp
private abbrev f4 := @DefinableFunction₄.comp
private abbrev pA := @Definable.and
private abbrev pO := @Definable.or
private abbrev pI := @Definable.imp
private abbrev pNot := @Definable.not
private abbrev pBall := @Definable.arithmetic_ball_lt
private abbrev HP (Γ : SigmaPiDelta) {k : Nat} (P : (Fin k → V) → Prop) := (mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable P
private abbrev S1F {k : Nat} (f : (Fin k → V) → V) := 𝚺ᴬ₁.DefinableFunction f
private theorem s_ne0 {x : V} : x + 1 ≠ 0 := (zero_ne_add_one x).symm
section
variable {Γ : SigmaPiDelta} {k : Nat} {a b c : (Fin k → V) → V}
private abbrev pE : S1F a → S1F b → HP Γ (fun v => a v = b v) := DefinableRel.comp DefinableRel.eq
private abbrev pZ1 {P : V → Prop} [h : 𝚺ᴬ₀-Predicate[V] P] : S1F a → HP Γ (fun v => P (a v)) := DefinablePred.comp h.of_zero
private abbrev pZ3 {P : V → V → V → Prop} [h : 𝚺ᴬ₀-Relation₃[V] P] : S1F a → S1F b → S1F c → HP Γ (fun v => P (a v) (b v) (c v)) := DefinableRel₃.comp h.of_zero
private theorem pLe (ha : S1F a) (hb : S1F b) : HP Γ (fun v => a v ≤ b v) :=
  (show (fun v => ¬b v < a v) = _ from funext fun _ => propext not_lt) ▸ pNot (DefinableRel.comp DefinableRel.lt hb ha)
end
local instance : 𝚺ᴬ₁-Function₁[V] (π₁ ·) := (inferInstance : 𝚺ᴬ₀-Function₁[V] (π₁ ·) via pi₁Def).to_definable.of_zero
local instance : 𝚺ᴬ₁-Function₁[V] (π₂ ·) := (inferInstance : 𝚺ᴬ₀-Function₁[V] (π₂ ·) via pi₂Def).to_definable.of_zero

private def parseGatesOrderedDef : 𝚺ᴬ₁.Semisentence 5 :=
  parseGatesHFSDef.rew (Rew.subst ![#0, #4, #1, #2, #3])
private instance parseGates_ordered_defined : 𝚺ᴬ₁-Function₄[V] parseGatesHFS via parseGatesOrderedDef :=
  .mk fun v => by
    rw [show v = ![v 0, v 1, v 2, v 3, v 4] from funext fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl]
    simp [parseGatesOrderedDef]
private instance : 𝚺ᴬ₁-Function₄[V] parseGatesHFS := parseGates_ordered_defined.to_definable

private theorem parseUnaryHFS_eq_parseUnaryAt {y p0 : V} (hy : Word y) : parseUnaryHFS y p0 = parseUnaryAt y p0 := by
  have hiff (v np : V) : parseUnaryHFS y p0 = ⟪v, np⟫ + 1 ↔ parseUnaryAt y p0 = ⟪v, np⟫ + 1 := by
    rw [parseUnaryHFS_eq_some_iff, parseUnaryAt_eq_some_iff]; unfold parseUnaryRel
    refine and_congr_right fun hlt => ?_
    rw [show (∀ i < v, znth y (p0 + i) ≠ 0) ↔ (∀ i < v, znth y (p0 + i) = 1) from
      forall_congr' fun i => imp_congr_right fun hi => by
        rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hy.2 _ (lt_trans (add_lt_add_right hi p0) hlt))) with hb | hb <;> simp [hb], and_left_comm]
  rcases zero_or_succ (parseUnaryHFS y p0) with hz | ⟨r, hr⟩
  · rw [hz]; rcases zero_or_succ (parseUnaryAt y p0) with hz' | ⟨r', hr'⟩
    · exact hz'.symm
    · exact (zero_ne_add_one _ (hz.symm.trans ((hiff (π₁ r') (π₂ r')).mpr (by simp [hr'])))).elim
  · exact (show parseUnaryHFS y p0 = ⟪π₁ r, π₂ r⟫ + 1 by simp [hr]).trans ((hiff (π₁ r) (π₂ r)).mp (by simp [hr])).symm

private theorem parseFieldsHFS_eq_parseFieldsAt {y p0 : V} (hy : Word y) :
    ∀ m : V, parseFieldsHFS y p0 m = parseFieldsAt y p0 m := by
  intro m; induction m using ISigma1.sigma1_succ_induction
  · exact pE (f3 (fc y) (fc p0) (fv 0)) (f3 (fc y) (fc p0) (fv 0))
  case zero => simp [parseFieldsHFS, parseFieldsConstruction, parseFieldsAt_zero]
  case succ m ih =>
    rw [show parseFieldsHFS y p0 (m + 1) = parseFieldsStep y (parseFieldsHFS y p0 m) by simp [parseFieldsHFS, parseFieldsConstruction], parseFieldsAt_succ, ih]
    unfold parseFieldsStep PNP.ArithmeticCircuitClosure.parseFieldsStep
    by_cases hz : parseFieldsAt y p0 m = 0; · simp [hz]
    rw [parseUnaryHFS_eq_parseUnaryAt hy]
    by_cases hu : parseUnaryAt y (π₂ (parseFieldsAt y p0 m - 1)) = 0 <;> simp [hz, hu]

private theorem gateTag_rel {y pos : V} (hy : Word y) :
    gateTagHFS y pos = gateTagAt y pos ∨ (gateTagAt y pos = 0 ∧ 6 < gateTagHFS y pos) := by
  unfold gateTagHFS gateTagAt
  by_cases hle : pos + 3 ≤ lh y
  · have hlt_s : pos + 3 < lh y + 1 := lt_succ_iff_le.mpr hle
    have bit {k : V} (hk : k < 3) := le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hy.2 _ (lt_of_lt_of_le (add_lt_add_right hk pos) hle)))
    rcases bit (by norm_num : (0 : V) < 3) with b0 | b0 <;> rw [add_zero] at b0 <;>
    rcases bit (by norm_num : (1 : V) < 3) with b1 | b1 <;>
    rcases bit (by norm_num : (2 : V) < 3) with b2 | b2 <;>
      simp only [hle, hlt_s, b0, b1, b2, ↓reduceIte, true_and, zero_ne_one, zero_ne_one.symm, and_false, and_true] <;>
      first | (left; norm_num; done) | (right; norm_num)
  · exact Or.inl (by simp [hle, show ¬(pos + 3 < lh y + 1) from fun h => hle (lt_succ_iff_le.mp h)])

private noncomputable def translateGate (g : V) : V :=
  if program g = 0 then ⟪0, 0⟫ else if program g = 1 then ⟪1, 0⟫
  else if program g = 2 then ⟪2, coefficient g⟫ else if program g = 3 then ⟪3, coefficient g⟫
  else if program g = 4 then ⟪4, ⟪coefficient g, π₁ (exponent g)⟫⟫ else ⟪5, π₂ (exponent g)⟫

private abbrev GateMatch (gV gA : V) : Prop :=
  (program gA = 0 ∧ gV = ⟪0, 0⟫) ∨ (program gA = 1 ∧ gV = ⟪1, 0⟫) ∨
  (program gA = 2 ∧ gV = ⟪2, coefficient gA⟫) ∨ (program gA = 3 ∧ gV = ⟪3, coefficient gA⟫) ∨
  (program gA = 4 ∧ gV = ⟪4, ⟪coefficient gA, π₁ (exponent gA)⟫⟫) ∨
  (program gA ≠ 0 ∧ program gA ≠ 1 ∧ program gA ≠ 2 ∧ program gA ≠ 3 ∧ program gA ≠ 4 ∧ gV = ⟪5, π₂ (exponent gA)⟫)

private theorem pGM {Γ : SigmaPiDelta} {k : Nat} {a b : (Fin k → V) → V} (ha : S1F a) (hb : S1F b) : HP Γ (fun v => GateMatch (a v) (b v)) :=
  let hp := f1 (F := program) hb; let hc := f1 (F := coefficient) hb; let he := f1 (F := exponent) hb
  let eq c {t} (ht : S1F t) := pA (pE hp (fc c)) (pE ha ht)
  pO (eq 0 (fc ⟪0, 0⟫)) (pO (eq 1 (fc ⟪1, 0⟫)) (pO (eq 2 (f2 (fc 2) hc)) (pO (eq 3 (f2 (fc 3) hc))
    (pO (eq 4 (f2 (fc 4) (f2 hc (f1 he)))) (pA (pNot (pE hp (fc 0))) (pA (pNot (pE hp (fc 1)))
      (pA (pNot (pE hp (fc 2))) (pA (pNot (pE hp (fc 3))) (pA (pNot (pE hp (fc 4))) (pE ha (f2 (fc 5) (f1 he))))))))))))

private theorem gateMatch_iff (gV gA : V) : GateMatch gV gA ↔ gV = translateGate gA := by
  unfold GateMatch translateGate
  by_cases c0 : program gA = 0; · simp [c0]
  by_cases c1 : program gA = 1; · simp [c1]
  by_cases c2 : program gA = 2; · simp [c2]
  by_cases c3 : program gA = 3; · simp [c3]
  by_cases c4 : program gA = 4; · simp [c4]
  simp [c0, c1, c2, c3, c4]

private theorem pg_ite {vc k v a p : V} {P : Prop} [Decidable P] (ht : v = translateGate a) (hv : GateValidHFS vc k a ↔ P) :
    ((if P then ⟪v, p⟫ + 1 else 0) ≠ (0 : V) ↔ GateValidHFS vc k a) ∧
    ((if P then ⟪v, p⟫ + 1 else 0) ≠ (0 : V) → (if P then ⟪v, p⟫ + 1 else 0) = ⟪translateGate a, p⟫ + 1) := by
  by_cases hP : P <;> simp [hP, ht, hv]

private theorem parseGateHFS_spec {y vc k pos : V} (hy : Word y) :
    (parseGateHFS y vc k pos ≠ 0 ↔
      parseGateAt y pos ≠ 0 ∧ GateValidHFS vc k (π₁ (parseGateAt y pos - 1))) ∧
    (parseGateHFS y vc k pos ≠ 0 →
      parseGateHFS y vc k pos = ⟪translateGate (π₁ (parseGateAt y pos - 1)), π₂ (parseGateAt y pos - 1)⟫ + 1) := by
  classical
  unfold parseGateHFS parseGateAt; dsimp only
  rcases gateTag_rel hy with htg | ⟨ha0, hgt6⟩
  · rw [htg, parseUnaryHFS_eq_parseUnaryAt hy]
    set tg := gateTagAt y pos; set u := parseUnaryAt y (pos + 3)
    by_cases h1 : tg = 1; · simp only [eq_true h1, ↓reduceIte]; exact ⟨by simp [GateValidHFS, packGate], fun _ => by simp [translateGate, packGate]⟩
    by_cases h2 : tg = 2; · simp only [h1, eq_true h2, ↓reduceIte]; exact ⟨by simp [GateValidHFS, packGate], fun _ => by simp [translateGate, packGate]⟩
    by_cases h3 : tg = 3
    · simp only [h1, h2, eq_true h3, ↓reduceIte, parseUnaryGateHFS]
      rcases zero_or_succ u with hu | ⟨u0, hu0⟩; · simp [hu]
      simp only [hu0, eq_true s_ne0, ↓reduceIte, true_and, add_sub_self, pi₁_pair, pi₂_pair]
      apply pg_ite <;> simp [translateGate, GateValidHFS, packGate]
    by_cases h4 : tg = 4
    · simp only [h1, h2, h3, eq_true h4, ↓reduceIte, parseUnaryGateHFS]
      rcases zero_or_succ u with hu | ⟨u0, hu0⟩; · simp [hu]
      simp only [hu0, eq_true s_ne0, ↓reduceIte, true_and, add_sub_self, pi₁_pair, pi₂_pair]
      apply pg_ite <;> simp [translateGate, GateValidHFS, packGate]
    by_cases h5 : tg = 5
    · simp only [h1, h2, h3, h4, eq_true h5, ↓reduceIte, parseConjGateHFS, parseUnaryHFS_eq_parseUnaryAt hy]
      set u2 := parseUnaryAt y (π₂ (u - 1))
      rcases zero_or_succ u with hu | ⟨u0, hu0⟩; · simp [hu]
      rcases zero_or_succ u2 with hu2 | ⟨u20, hu20⟩; · simp [hu0, hu2]
      simp only [hu0, hu20, eq_true s_ne0, ↓reduceIte, true_and, add_sub_self, pi₁_pair, pi₂_pair]
      apply pg_ite <;> simp [translateGate, GateValidHFS, gIdx2, packGate]
    by_cases h6 : tg = 6
    · simp only [h1, h2, h3, h4, h5, eq_true h6, ↓reduceIte, parseOracleGateHFS]
      rcases zero_or_succ u with hu | ⟨u0, hu0⟩; · simp [hu]
      have hu_le : π₂ u0 ≤ lh y := by
        have hr := (parseUnaryAt_eq_some_iff y (pos + 3) (π₁ u0) (π₂ u0)).mp (by simp [u, hu0])
        exact lt_succ_iff_le.mp (hr.2.2.2 ▸ add_lt_add_left hr.1 1)
      have hpf := parseFieldsHFS_eq_parseFieldsAt (y := y) (p0 := π₂ u0) hy (π₁ u0)
      rcases zero_or_succ (parseFieldsAt y (π₂ u0) (π₁ u0)) with huf | ⟨uf0, huf0⟩; · simp [hu0, hpf, huf]
      have hlen_us : lh (π₁ uf0) = π₁ u0 := (parseFieldsAt_spec hu_le (π₁ u0) uf0 huf0).2.1
      simp only [hu0, hpf, huf0, eq_true s_ne0, ↓reduceIte, true_and, add_sub_self, pi₁_pair, pi₂_pair]
      apply pg_ite <;> simp [translateGate, GateValidHFS, gSources, packGate, AllLt, hlen_us]
    · simp [h1, h2, h3, h4, h5, h6]
  · have hn : ∀ t ≤ (6 : V), gateTagHFS y pos ≠ t := fun t h e => not_lt_of_ge (e ▸ h) hgt6
    simp [ha0, hn 1 (by norm_num), hn 2 (by norm_num), hn 3 (by norm_num), hn 4 (by norm_num), hn 5 (by norm_num), hn 6 (le_refl _)]

private theorem pGH_0 (y vc p0 : V) : parseGatesHFS y vc p0 0 = ⟪0, p0⟫ + 1 := by simp [parseGatesHFS, parseGatesConstruction]
private theorem pGH_s (y vc p0 n : V) : parseGatesHFS y vc p0 (n + 1) = parseGatesStep y vc n (parseGatesHFS y vc p0 n) := by simp [parseGatesHFS, parseGatesConstruction]

private theorem parseGates_fwd {y vc p0 : V} (hy : Word y) (hp0 : p0 ≤ lh y) :
    ∀ G : V, parseGatesHFS y vc p0 G ≠ 0 →
      parseGatesAt y p0 G ≠ 0 ∧
      π₂ (parseGatesHFS y vc p0 G - 1) = π₂ (parseGatesAt y p0 G - 1) ∧
      Seq (π₁ (parseGatesHFS y vc p0 G - 1)) ∧ lh (π₁ (parseGatesHFS y vc p0 G - 1)) = G ∧
      ∀ i < G, GateValidHFS vc i (znth (π₁ (parseGatesAt y p0 G - 1)) i) ∧
        GateMatch (znth (π₁ (parseGatesHFS y vc p0 G - 1)) i) (znth (π₁ (parseGatesAt y p0 G - 1)) i) := by
  intro G; induction G using ISigma1.pi1_succ_induction
  · have hV : S1F (fun w : Fin 1 → V => parseGatesHFS y vc p0 (w 0)) := f4 (fc y) (fc vc) (fc p0) (fv 0)
    have hA : S1F (fun w : Fin 1 → V => parseGatesAt y p0 (w 0)) := f3 (fc y) (fc p0) (fv 0)
    have hV1 : S1F (fun w : Fin 1 → V => π₁ (parseGatesHFS y vc p0 (w 0) - 1)) := f1 (f2 hV (fc 1))
    have hV2 : S1F (fun w : Fin 2 → V => znth (π₁ (parseGatesHFS y vc p0 (w 1) - 1)) (w 0)) := f2 (f1 (f2 (f4 (fc y) (fc vc) (fc p0) (fv 1)) (fc 1))) (fv 0)
    have hA2 : S1F (fun w : Fin 2 → V => znth (π₁ (parseGatesAt y p0 (w 1) - 1)) (w 0)) := f2 (f1 (f2 (f3 (fc y) (fc p0) (fv 1)) (fc 1))) (fv 0)
    exact pI (pNot (pE hV (fc 0))) (pA (pNot (pE hA (fc 0))) (pA (pE (f1 (f2 hV (fc 1))) (f1 (f2 hA (fc 1))))
      (pA (pZ1 hV1) (pA (pE (f1 hV1) (fv 0)) (pBall (fv 0) (pA (pZ3 (fc vc) (fv 0) hA2) (pGM hV2 hA2)))))))
  case zero =>
    rw [pGH_0, parseGatesAt_zero]
    exact fun _ => ⟨by simp, by simp, by simp [sequence_zero], by simp [hfs_length_zero], fun i hi => (not_lt_of_ge (Arithmetic.zero_le i) hi).elim⟩
  case succ n ih =>
    rw [pGH_s, parseGatesAt_succ]
    set vG := parseGatesHFS y vc p0 n; set aG := parseGatesAt y p0 n
    intro hv1; unfold parseGatesStep at hv1 ⊢
    by_cases hv0 : vG = 0; · simp [hv0] at hv1
    obtain ⟨ha0, hp_eq, hseqV, hlhV, hall0⟩ := ih hv0
    obtain ⟨r0, hr0⟩ := (zero_or_succ aG).resolve_left ha0
    have hspA := parseGatesAt_spec hp0 n r0 hr0
    rw [hr0, add_sub_self] at hp_eq hall0
    have hvg_ne : parseGateHFS y vc n (π₂ (vG - 1)) ≠ 0 := fun h0 => by simp [hv0, h0] at hv1
    rw [hp_eq] at hvg_ne ⊢
    obtain ⟨hiff_g, heq_g⟩ := parseGateHFS_spec (vc := vc) (k := n) (pos := π₂ r0) hy
    obtain ⟨hag_ne, hval_g⟩ := hiff_g.mp hvg_ne
    obtain ⟨ug, hug⟩ := (zero_or_succ (parseGateAt y (π₂ r0))).resolve_left hag_ne
    have hvg_eq := heq_g hvg_ne; rw [hug, add_sub_self] at hval_g hvg_eq
    have ha1 : PNP.ArithmeticCircuitClosure.parseGatesStep y aG = ⟪π₁ r0 ⁀' π₁ ug, π₂ ug⟫ + 1 := by
      unfold PNP.ArithmeticCircuitClosure.parseGatesStep; simp [hr0, hug]
    simp only [hv0, hvg_eq, s_ne0, ha1, ↓reduceIte, add_sub_self, pi₁_pair, pi₂_pair, true_and]
    refine ⟨s_ne0, hseqV.seqCons _, by simp [hseqV, hlhV], fun i hi => ?_⟩
    rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hi) with hlt | rfl
    · rw [znth_append_old hspA.1 (hspA.2.1 ▸ hlt), znth_append_old hseqV (hlhV ▸ hlt)]; exact hall0 i hlt
    · rw [show znth (π₁ r0 ⁀' π₁ ug) i = π₁ ug from hspA.2.1 ▸ znth_append_last hspA.1 _,
        show znth (π₁ (vG - 1) ⁀' translateGate (π₁ ug)) i = translateGate (π₁ ug) from hlhV ▸ znth_append_last hseqV _]
      exact ⟨hval_g, (gateMatch_iff _ _).mpr rfl⟩

private theorem parseGates_rev {y vc p0 : V} (hy : Word y) (hp0 : p0 ≤ lh y) :
    ∀ G : V, parseGatesAt y p0 G ≠ 0 →
      (∀ i < G, GateValidHFS vc i (znth (π₁ (parseGatesAt y p0 G - 1)) i)) → parseGatesHFS y vc p0 G ≠ 0 := by
  intro G; induction G using ISigma1.sigma1_succ_induction
  · exact pI (pNot (pE (f3 (fc y) (fc p0) (fv 0)) (fc 0))) (pI
      (pBall (fv 0) (pZ3 (fc vc) (fv 0) (f2 (f1 (f2 (f3 (fc y) (fc p0) (fv 1)) (fc 1))) (fv 0))))
      (pNot (pE (f4 (fc y) (fc vc) (fc p0) (fv 0)) (fc 0))))
  case zero => rw [pGH_0]; exact fun _ _ => s_ne0
  case succ n ih =>
    rw [pGH_s, parseGatesAt_succ]
    set vG := parseGatesHFS y vc p0 n; set aG := parseGatesAt y p0 n
    intro ha1 hwf1; unfold PNP.ArithmeticCircuitClosure.parseGatesStep at ha1 hwf1; dsimp only at ha1 hwf1
    split_ifs at ha1 hwf1 with hc
    · obtain ⟨r0, hr0⟩ := (zero_or_succ aG).resolve_left hc.1
      obtain ⟨ug, hug⟩ := (zero_or_succ (parseGateAt y (π₂ (aG - 1)))).resolve_left hc.2
      have hspA := parseGatesAt_spec hp0 n r0 hr0
      simp only [hr0, add_sub_self] at hug hwf1; simp only [hug, add_sub_self, pi₁_pair] at hwf1
      have hwf0 : ∀ i < n, GateValidHFS vc i (znth (π₁ (aG - 1)) i) := by
        rw [hr0, add_sub_self]; intro i hi
        simpa [znth_append_old hspA.1 (hspA.2.1 ▸ hi)] using hwf1 i (lt_trans hi (lt_add_one n))
      have hv0 : vG ≠ 0 := ih hc.1 hwf0
      have hp_eq : π₂ (vG - 1) = π₂ r0 := by simpa [vG, aG, hr0] using (parseGates_fwd hy hp0 n hv0).2.1
      have hval_g : GateValidHFS vc n (π₁ ug) := by
        simpa [show znth (π₁ r0 ⁀' π₁ ug) n = π₁ ug from hspA.2.1 ▸ znth_append_last hspA.1 _] using hwf1 n (lt_add_one n)
      have hvg_ne : parseGateHFS y vc n (π₂ r0) ≠ 0 :=
        (parseGateHFS_spec (vc := vc) (k := n) (pos := π₂ r0) hy).1.mpr ⟨by rw [hug]; exact s_ne0, by simp [hug, hval_g]⟩
      unfold parseGatesStep; simp [hv0, hp_eq, hvg_ne]
    · exact (ha1 rfl).elim

private theorem projectBitsHFS_eq_mapLookupHFS {vs us idx : V} (hall : ∀ m < lh us, znth us m < idx) :
    projectBitsHFS vs us idx = mapLookupHFS vs us := by
  suffices ∀ t, t ≤ lh us → projectBitsIter vs us idx t = mapLookupIter vs us t from this (lh us) (le_refl _)
  intro t; induction t using ISigma1.pi1_succ_induction
  · exact pI (pLe (fv 0) (fc (lh us))) (pE (f1 (fv 0)) (f3 (fc vs) (fc us) (fv 0)))
  case zero => intro _; simp [projectBitsIter, projectBitsConstruction, mapLookupIter, mapLookupConstruction]
  case succ t ih =>
    intro ht; have hlt : t < lh us := lt_of_lt_of_le (lt_add_one t) ht
    rw [show projectBitsIter vs us idx (t + 1) = projectBitsStep vs us idx t (projectBitsIter vs us idx t) by simp [projectBitsIter, projectBitsConstruction],
      show mapLookupIter vs us (t + 1) = mapLookupIter vs us t ⁀' lookupBitHFS vs (znth us t) by simp [mapLookupIter, mapLookupConstruction], ih (le_of_lt hlt)]
    unfold projectBitsStep lookupBitHFS
    by_cases hv : znth vs (znth us t) = 1 <;> simp [hall t hlt, hv]

private theorem evalGatePropV_eq_evalGateProp (O : ArithmeticSemisentence 1) {z vs idx g vc : V}
    (hg : GateValidHFS vc idx g) : evalGatePropV O z vs idx (translateGate g) = evalGateProp O z vs g := by
  classical
  unfold translateGate evalGatePropV evalGateProp evalGateVal
  rcases hg with ht | ht | ⟨ht, _⟩ | ⟨ht, hi⟩ | ⟨ht, hi, hj⟩ | ⟨ht, hall⟩
  · simp [ht]
  · simp [ht]
  · simp [lookupBitHFS, ht]
  · by_cases hb : znth vs (coefficient g) = 1 <;> simp [lookupBitHFS, ht, not_le_of_gt hi, hb]
  · unfold gIdx2 at hj
    by_cases hb1 : znth vs (coefficient g) = 1
    · by_cases hb2 : znth vs (π₁ (exponent g)) = 1 <;> simp [lookupBitHFS, gIdx2, ht, hi, hj, hb1, hb2]
    · simp [lookupBitHFS, gIdx2, ht, hi, hj, hb1]
  · have hproj := projectBitsHFS_eq_mapLookupHFS (vs := vs) hall; unfold gSources at hproj
    by_cases ho : O.Evalb ![mapLookupHFS vs (π₂ (exponent g))] <;> simp [gSources, ht, hproj, ho]

/-- Model-theoretic equivalence in every model `V` of `Peano` between the two
internal circuit-SAT encodings: `OracleCircuitVerifier.oracleCircuitSat O` (used
for `Heyting`/verifier translations) and `ArithmeticCircuitClosure.satFormula O`
(used to construct `B*` and prove solver existence in `Peano`). -/
theorem oracleCircuitSat_iff_satFormula [V↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) (x : V) :
    (oracleCircuitSat O).Evalb ![x] ↔ (satFormula O).Evalb ![x] := by
  rw [oracleCircuitSat_eval, satFormula_eval]
  have hy : Word (norm x) := word_norm x
  have hparse : (parseCircuitHFS x = 0 ∧ PNP.ArithmeticCircuitClosure.parseCircuitHFS x = 0) ∨
      ∃ vc G out gsV gsA, parseCircuitHFS x = pack vc out gsV + 1 ∧
        PNP.ArithmeticCircuitClosure.parseCircuitHFS x = pack vc gsA out + 1 ∧
        lh gsV = G ∧ lh gsA = G ∧ out < G ∧
        ∀ idx < G, GateValidHFS vc idx (znth gsA idx) ∧ znth gsV idx = translateGate (znth gsA idx) := by
    unfold parseCircuitHFS PNP.ArithmeticCircuitClosure.parseCircuitHFS; dsimp only
    simp only [parseUnaryHFS_eq_parseUnaryAt hy]
    set y := norm x; set u1 := parseUnaryAt y 0
    set u2 := parseUnaryAt y (π₂ (u1 - 1)); set u3 := parseUnaryAt y (π₂ (u2 - 1))
    by_cases h123 : u1 ≠ 0 ∧ u2 ≠ 0 ∧ u3 ≠ 0
    · obtain ⟨hu1, hu2, hu3⟩ := h123
      set vc := π₁ (u1 - 1); set G := π₁ (u2 - 1); set out := π₁ (u3 - 1); set p3 := π₂ (u3 - 1)
      have hp3 : p3 ≤ lh y := by
        obtain ⟨u30, hu30⟩ := (zero_or_succ u3).resolve_left hu3
        have hr := (parseUnaryAt_eq_some_iff y (π₂ (u2 - 1)) (π₁ u30) (π₂ u30)).mp (by simp [u3, hu30])
        simpa [p3, hu30] using lt_succ_iff_le.mp (hr.2.2.2 ▸ add_lt_add_left hr.1 1)
      set vG := parseGatesHFS y vc p3 G; set aG := parseGatesAt y p3 G
      have hlenA (h : aG ≠ 0) : lh (π₁ (aG - 1)) = G :=
        ((zero_or_succ aG).resolve_left h).elim fun rA hrA => by simpa [hrA] using (parseGatesAt_spec hp3 _ rA hrA).2.1
      by_cases hv : vG ≠ 0 ∧ π₂ (vG - 1) = lh y ∧ out < G
      · obtain ⟨hv0, hpend, hout⟩ := hv
        obtain ⟨ha0, hp_eq, _, hlhV, hall⟩ := parseGates_fwd (vc := vc) hy hp3 G hv0
        have hlhA := hlenA ha0
        have hwfA : WellFormedHFS (pack vc (π₁ (aG - 1)) out) := by
          simp only [WellFormedHFS, program_pack, coefficient_pack, exponent_pack, hlhA]; exact ⟨hout, fun k hk => (hall k hk).1⟩
        right; refine ⟨vc, G, out, π₁ (vG - 1), π₁ (aG - 1),
          by simp [vG, hu1, hu2, hu3, hv0, hpend, hout, hlhV], by simp [aG, hu1, hu2, hu3, ha0, hp_eq ▸ hpend, hwfA],
          hlhV, hlhA, hout, fun idx hidx => ⟨(hall idx hidx).1, (gateMatch_iff _ _).mp (hall idx hidx).2⟩⟩
      · left; classical
        refine ⟨ite_eq_right_iff.mpr fun hc => (hv ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩).elim,
          ite_eq_right_iff.mpr fun hc => ?_⟩
        have hwf := hc.2.2.2.2.2; simp only [WellFormedHFS, program_pack, coefficient_pack, exponent_pack, hlenA hc.2.2.2.1] at hwf
        have hv0 : vG ≠ 0 := parseGates_rev (vc := vc) hy hp3 G hc.2.2.2.1 hwf.2
        exact (hv ⟨hv0, (parseGates_fwd (vc := vc) hy hp3 G hv0).2.1.trans hc.2.2.2.2.1, hwf.1⟩).elim
    · left; classical
      exact ⟨ite_eq_right_iff.mpr fun hc => (h123 ⟨hc.1, hc.2.1, hc.2.2.1⟩).elim,
        ite_eq_right_iff.mpr fun hc => (h123 ⟨hc.1, hc.2.1, hc.2.2.1⟩).elim⟩
  rcases hparse with ⟨h0V, h0A⟩ | ⟨vc, G, out, gsV, gsA, hV, hA, hlV, hlA, hout, hall⟩
  · simp [h0V, h0A]
  · simp only [hV, hA, add_left_inj, eq_comm (a := pack vc out gsV), eq_comm (a := pack vc gsA out),
      exists_eq_left, program_pack, coefficient_pack, exponent_pack, hlV, hlA]
    refine exists_congr fun z => and_congr_right fun hz => and_congr_right fun _ => ?_
    obtain ⟨vs₀, hgvc₀⟩ := gateValsConsistent_exists O gsV z G
    obtain ⟨tr₀, htr₀⟩ := isGateTrace_exists O z gsA G
    have hag : ∀ u, u ≤ G → Word (znth tr₀ u) ∧ lh (znth tr₀ u) = u ∧ ∀ i < u, znth (znth tr₀ u) i = znth vs₀ i := by
      intro u; induction u using ISigma1.pi1_succ_induction
      · have htr : S1F (fun w : Fin 1 → V => znth tr₀ (w 0)) := f2 (fc tr₀) (fv 0)
        exact pI (pLe (fv 0) (fc G)) (pA (pZ1 htr) (pA (pE (f1 htr) (fv 0))
          (pBall (fv 0) (pE (f2 (f2 (fc tr₀) (fv 1)) (fv 0)) (f2 (fc vs₀) (fv 0))))))
      case zero => intro _; rw [htr₀.2.2.1]; exact ⟨word_zero, hfs_length_zero, fun _ hi => (not_lt_of_ge (Arithmetic.zero_le _) hi).elim⟩
      case succ n ih =>
        intro hu; have hlt : n < G := lt_of_lt_of_le (lt_add_one n) hu
        obtain ⟨hwu, hlu, hequ⟩ := ih (le_of_lt hlt)
        rw [htr₀.2.2.2 n hlt, ← evalGatePropV_eq_evalGateProp O (hall n hlt).1, ← (hall n hlt).2,
          evalGatePropV_congr_lt hequ, ← hgvc₀.2.2 n hlt]
        refine ⟨hwu.append (hgvc₀.1.2 n (hgvc₀.2.1 ▸ hlt)), by simp [hwu.1, hlu], fun i hi => ?_⟩
        rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hi) with hlt_i | rfl
        · rw [znth_append_old hwu.1 (hlu.symm ▸ hlt_i)]; exact hequ i hlt_i
        · have hl := znth_append_last hwu.1 (znth vs₀ i); rwa [hlu] at hl
    have hout_eq : lookupBitHFS (znth tr₀ G) out = 1 ↔ znth vs₀ out = 1 := by
      unfold lookupBitHFS; rw [(hag G (le_refl G)).2.2 out hout]
      by_cases h1 : znth vs₀ out = 1 <;> simp [h1]
    exact ⟨fun hx => hx.elim fun _ h => ⟨tr₀, htr₀, hout_eq.mpr (gateValsConsistent_unique hgvc₀ h.1 ▸ h.2)⟩,
      fun hx => hx.elim fun _ h => ⟨vs₀, hgvc₀, hout_eq.mp (isGateTrace_unique htr₀ h.1 G (le_refl G) ▸ h.2)⟩⟩

end ParserAndCircuitBridge

private theorem oracleSpecCert_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (O : ArithmeticSemisentence 1) (w : V) :
    (oracleSpecCert O).Evalb ![w] ↔
      ∀ x : V, ((oracleCircuitSat O).Evalb ![x] → (oracleRunTrace O).Evalb ![2, program w, x, clock w x]) ∧
        (¬(oracleCircuitSat O).Evalb ![x] → (oracleRunTrace O).Evalb ![1, program w, x, clock w x]) := by
  rw [oracleSpecCert, certificate_eval]
  refine forall_congr' fun x => and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · rw [oracleRelation_eval, one_add_one_eq_two]; exact and_iff_right one_lt_two
  · rw [oracleRelation_eval, zero_add]; exact and_iff_right Arithmetic.two_pos

private theorem oracleRawPsi_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (O : ArithmeticSemisentence 1) (e : V) :
    (oracleRawPsi O).Evalb ![e] ↔ ∃ c k : V, (oracleSpecCert O).Evalb ![pack e c k] := by
  simp [oracleRawPsi, eval_substs, fun_eq_vec_four]

/-- `Peano` proves pointwise equivalence between `satFormula O` and
`oracleCircuitSat O` for any oracle formula `O`. -/
theorem pa_satFormula_iff_oracleCircuitSat (O : ArithmeticSemisentence 1) :
    Peano ⊢ ∀¹ (satFormula O 🡘 oracleCircuitSat O) := pa_all_iff fun x => (oracleCircuitSat_iff_satFormula O x).symm

/-- `Peano` proves pointwise equivalence between `oracleRawCert O` (based on
`satFormula O`) and `oracleRawPsi O` (based on `oracleCircuitSat O`). -/
theorem pa_oracleRawCert_iff_oracleRawPsi (O : ArithmeticSemisentence 1) :
    Peano ⊢ ∀¹ (oracleRawCert O 🡘 oracleRawPsi O) :=
  pa_all_iff fun e => by
    rw [oracleRawCert_eval, oracleRawPsi_eval]
    exact exists_congr fun c => exists_congr fun k => by
      rw [oracleSpecCert_eval, program_pack]; exact forall_congr' fun x => by rw [oracleCircuitSat_iff_satFormula O x]

/-- Specialization of `pa_oracleRawCert_iff_oracleRawPsi` to `counterexampleOracleDef`. -/
theorem pa_counterexample_rawCert_iff_rawPsi :
    Peano ⊢ ∀¹ (oracleRawCert counterexampleOracleDef 🡘 oracleRawPsi counterexampleOracleDef) :=
  pa_oracleRawCert_iff_oracleRawPsi counterexampleOracleDef

/-- `Peano` proves pointwise equivalence between `oracleRawCert counterexampleOracleDef`
and the `𝚫ᴬ₁`-presented solver predicate `oraclePsi counterexampleOraclePos counterexampleOracleNeg`. -/
theorem pa_counterexample_rawCert_iff_psi :
    Peano ⊢ ∀¹ (oracleRawCert counterexampleOracleDef 🡘 oraclePsi counterexampleOraclePos counterexampleOracleNeg) :=
  pa_all_iff fun e => (sound_all_iff pa_counterexample_rawCert_iff_rawPsi e).trans
    (sound_all_iff (pa_oraclePsi_equiv pa_counterexampleOracle_delta1) e)

/-! ### 3. Classical `Peano` & Standard `Nat` Collapse Without Named Certification -/

/-- Prenex certificate formula `oracleCertPrenex` for a packed solver triple
`w = pack e c k` relative to `counterexampleOracle`. -/
noncomputable abbrev counterexampleCert : ArithmeticSemisentence 1 :=
  oracleCertPrenex counterexampleOraclePos counterexampleOracleNeg
/-- Closed prenex sentence asserting existence of a polynomial-time solver
certificate `w` for `satBool counterexampleOracle`. -/
noncomputable abbrev counterexampleExists : ArithmeticSentence :=
  oracleExistsPrenex counterexampleOraclePos counterexampleOracleNeg
/-- Raw-program solver predicate `oraclePsi` asserting that program `e` solves
`satBool counterexampleOracle` for some polynomial clock `(c, k)`. -/
noncomputable abbrev counterexamplePsi : ArithmeticSemisentence 1 :=
  oraclePsi counterexampleOraclePos counterexampleOracleNeg

/-- `Peano` proves that some program satisfies `oracleRawPsi counterexampleOracleDef`. -/
theorem pa_counterexample_exists_rawPsi : Peano ⊢ ∃¹ (oracleRawPsi counterexampleOracleDef) :=
  complete.{0} Peano _ fun M _ hM => by
    have hs := models_iff.mp (Theory.Proof.sound pa_allClockSwitched_solver_exists hM)
    rw [models_iff]; change Eval ![] Empty.elim _ at hs ⊢
    simp only [eval_ex] at hs ⊢
    exact hs.elim fun e he => ⟨e, (sound_all_iff pa_counterexample_rawCert_iff_rawPsi e).mp he⟩

/-- `Peano` proves `∃¹ counterexamplePsi` (existence of a polynomial-time solver
program under the `𝚫ᴬ₁` presentation). -/
theorem pa_counterexample_exists_psi : Peano ⊢ ∃¹ counterexamplePsi :=
  mdp (C_of_E_mp (pa_oraclePsi_exists_equiv pa_counterexampleOracle_delta1)) pa_counterexample_exists_rawPsi

/-- `Peano` proves the prenex collapse sentence `counterexampleExists`. -/
theorem pa_counterexample_exists_cert : Peano ⊢ counterexampleExists :=
  mdp (C_of_E_mpr (pa_oracleExistsPrenex_iff_exists_psi pa_counterexampleOracle_delta1)) pa_counterexample_exists_psi

/-- `Peano` proves existence of a packed specification certificate
`oracleSpecCert counterexampleOracleDef`. -/
theorem pa_counterexample_exists_specCert : Peano ⊢ ∃¹ (oracleSpecCert counterexampleOracleDef) :=
  mdp (C_of_E_mpr (pa_oracleExistsPrenex_equiv pa_counterexampleOracle_delta1)) pa_counterexample_exists_cert

/-- `counterexampleExists` is true in the standard model `Nat` (by soundness of `Peano`). -/
theorem counterexampleExists_nat : counterexampleExists.Evalb (M := Nat) ![] :=
  models_iff.mp (Theory.Proof.sound pa_counterexample_exists_cert (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano))

/-- `∃¹ counterexamplePsi` is true in the standard model `Nat`. -/
theorem counterexamplePsi_exists_nat : (∃¹ counterexamplePsi).Evalb (M := Nat) ![] :=
  models_iff.mp (Theory.Proof.sound pa_counterexample_exists_psi (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano))

/-- Relativized polynomial-time membership: `satBool counterexampleOracle` lies
in `InPA counterexampleOracle`. -/
theorem inPA_satBool_counterexampleOracle : InPA counterexampleOracle (satBool counterexampleOracle) :=
  (oracleExistsPrenex_nat_iff_inPA counterexampleOracleDef_nat counterexampleOracle_delta1_nat).mp
    counterexampleExists_nat

/-- Cutoff forcing: for every standard program code `e : Nat`, `Peano` proves
that if `e` satisfies `counterexamplePsi`, then any proof of `⊥` must have code
at most `e` (because a proof at code `> e` would switch the oracle to a family
member that diagonalizes against `e`). -/
theorem pa_counterexample_psi_forces_cutoff (e : Nat) :
    Peano ⊢ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)] 🡒
      (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE e) :=
  C_trans (C_of_E_mpr (complete.{0} Peano _ fun M _ _ => by
    rw [models_iff]; change Eval ![] Empty.elim _
    simp only [map_iff, eval_substs, iff_eq, comp₁, val_operator, oN]
    exact sound_all_iff pa_counterexample_rawCert_iff_psi (e : M))) (pa_allClockSwitched_named_forces_cutoff e)

section
variable [Entailment.Consistent Peano]

/-- Assuming `Peano` is consistent, no standard numeral `e : Nat` is provably
certified by `Peano` to satisfy `counterexamplePsi` (via `FiniteObstruction`). -/
theorem pa_counterexample_no_named_psi (e : Nat) : Peano ⊬ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)] :=
  PNP.FiniteObstruction.finite_obstruction_inclusive _ e (pa_counterexample_psi_forces_cutoff e)

/-- Assuming `Peano` is consistent, no standard numeral `e : Nat` is provably
certified by `Peano` to satisfy `oracleRawPsi counterexampleOracleDef`. -/
theorem pa_counterexample_no_named_rawPsi (e : Nat) :
    Peano ⊬ (oracleRawPsi counterexampleOracleDef)/[(↑e : ClosedTerm ℒₒᵣ)] := fun h =>
  pa_counterexample_no_named_psi e (mdp (C_of_E_mp (pa_oraclePsi_instance_equiv pa_counterexampleOracle_delta1 e)) h)

/-- Assuming `Peano` is consistent, no standard packed certificate `w : Nat` is
provably certified by `Peano` to satisfy `counterexampleCert`. -/
theorem pa_counterexample_no_named_cert (w : Nat) : Peano ⊬ counterexampleCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  no_named_oracleCertPrenex_of_no_named_psi pa_counterexampleOracle_delta1 pa_counterexample_no_named_psi w

/-- Assuming `Peano` is consistent, no standard packed certificate `w : Nat` is
provably certified by `Peano` to satisfy `oracleSpecCert counterexampleOracleDef`. -/
theorem pa_counterexample_no_named_specCert (w : Nat) :
    Peano ⊬ (oracleSpecCert counterexampleOracleDef)/[(↑w : ClosedTerm ℒₒᵣ)] := fun h =>
  pa_counterexample_no_named_cert w (mdp (C_of_E_mp (pa_oracleCertPrenex_instance_equiv pa_counterexampleOracle_delta1 w)) h)

/-- Bundled same-oracle classical collapse without named certification:
`satBool counterexampleOracle` is in `InPA counterexampleOracle` and both
existential collapse formulas hold in `Nat` and are provable in `Peano`, yet
`Peano` certifies no standard raw program `e : Nat` or packed candidate `w : Nat`
under any of the four equivalent solver predicates. -/
theorem o05_same_oracle_counterexample :
    InPA counterexampleOracle (satBool counterexampleOracle) ∧
    counterexampleExists.Evalb (M := Nat) ![] ∧ (∃¹ counterexamplePsi).Evalb (M := Nat) ![] ∧
    (Peano ⊢ counterexampleExists) ∧ (Peano ⊢ ∃¹ counterexamplePsi) ∧
    (∀ e : Nat, Peano ⊬ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)]) ∧
    (∀ e : Nat, Peano ⊬ (oracleRawPsi counterexampleOracleDef)/[(↑e : ClosedTerm ℒₒᵣ)]) ∧
    (∀ w : Nat, Peano ⊬ counterexampleCert/[(↑w : ClosedTerm ℒₒᵣ)]) ∧
    (∀ w : Nat, Peano ⊬ (oracleSpecCert counterexampleOracleDef)/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  ⟨inPA_satBool_counterexampleOracle, counterexampleExists_nat, counterexamplePsi_exists_nat,
    pa_counterexample_exists_cert, pa_counterexample_exists_psi,
    pa_counterexample_no_named_psi, pa_counterexample_no_named_rawPsi,
    pa_counterexample_no_named_cert, pa_counterexample_no_named_specCert⟩

/-! ### 4. `StandardRoot.Heyting` Faithful & Negative-Translation Consequences -/

/-- For the faithful intuitionistic reading of `counterexampleCert`: `Heyting`
proves double-negated existence, does not prove bare existence, and does not
prove double-negation elimination for the existential. -/
theorem o06_cert_faithful :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading counterexampleCert)) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading counterexampleCert) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading counterexampleCert) 🡒 ∃¹ intuitionisticReading counterexampleCert)) :=
  oracleCertPrenex_faithful_consequences counterexampleOraclePos counterexampleOracleNeg
    pa_counterexample_exists_cert pa_counterexample_no_named_cert

/-- Negative-translation counterpart of `o06_cert_faithful` for `counterexampleCertᴺ`. -/
theorem o06_cert_negative :
    (Heyting ⊢ ∼∼(∃¹ counterexampleCertᴺ)) ∧ (Heyting ⊬ ∃¹ counterexampleCertᴺ) ∧
    (Heyting ⊬ (∼∼(∃¹ counterexampleCertᴺ) 🡒 ∃¹ counterexampleCertᴺ)) :=
  oracleCertPrenex_negative_consequences counterexampleOraclePos counterexampleOracleNeg
    pa_counterexample_exists_cert pa_counterexample_no_named_cert

/-- Faithful intuitionistic-reading counterpart of `o06_cert_faithful` for the
raw-program predicate `counterexamplePsi`. -/
theorem o06_psi_faithful :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading counterexamplePsi)) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading counterexamplePsi) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading counterexamplePsi) 🡒 ∃¹ intuitionisticReading counterexamplePsi)) :=
  oraclePsi_faithful_consequences counterexampleOraclePos counterexampleOracleNeg
    pa_counterexample_exists_psi pa_counterexample_no_named_psi

/-- Negative-translation counterpart of `o06_psi_faithful` for `counterexamplePsiᴺ`. -/
theorem o06_psi_negative :
    (Heyting ⊢ ∼∼(∃¹ counterexamplePsiᴺ)) ∧ (Heyting ⊬ ∃¹ counterexamplePsiᴺ) ∧
    (Heyting ⊬ (∼∼(∃¹ counterexamplePsiᴺ) 🡒 ∃¹ counterexamplePsiᴺ)) :=
  oraclePsi_negative_consequences counterexampleOraclePos counterexampleOracleNeg
    pa_counterexample_exists_psi pa_counterexample_no_named_psi

/-- Complete `StandardRoot.Heyting` separation: double-negation provability,
existential unprovability, and failure of double-negation elimination across
both `intuitionisticReading` and negative translation `(·)ᴺ`, for both
`counterexampleCert` and `counterexamplePsi`, derived directly from the
witness-bounded cutoff obstruction without using `counterexampleOracle = bstar`. -/
theorem o06_heyting_consequences :
    ((Heyting ⊢ ∼∼(∃¹ intuitionisticReading counterexampleCert)) ∧
     (Heyting ⊬ ∃¹ intuitionisticReading counterexampleCert) ∧
     (Heyting ⊬ (∼∼(∃¹ intuitionisticReading counterexampleCert) 🡒 ∃¹ intuitionisticReading counterexampleCert))) ∧
    ((Heyting ⊢ ∼∼(∃¹ counterexampleCertᴺ)) ∧ (Heyting ⊬ ∃¹ counterexampleCertᴺ) ∧
     (Heyting ⊬ (∼∼(∃¹ counterexampleCertᴺ) 🡒 ∃¹ counterexampleCertᴺ))) ∧
    ((Heyting ⊢ ∼∼(∃¹ intuitionisticReading counterexamplePsi)) ∧
     (Heyting ⊬ ∃¹ intuitionisticReading counterexamplePsi) ∧
     (Heyting ⊬ (∼∼(∃¹ intuitionisticReading counterexamplePsi) 🡒 ∃¹ intuitionisticReading counterexamplePsi))) ∧
    ((Heyting ⊢ ∼∼(∃¹ counterexamplePsiᴺ)) ∧ (Heyting ⊬ ∃¹ counterexamplePsiᴺ) ∧
     (Heyting ⊬ (∼∼(∃¹ counterexamplePsiᴺ) 🡒 ∃¹ counterexamplePsiᴺ))) :=
  ⟨o06_cert_faithful, o06_cert_negative, o06_psi_faithful, o06_psi_negative⟩
end

/-! ### 5. Simultaneous Failure of Relativized `Q1`, `Q2`, `Q3`, and Same-`U` `Q4` -/

/-- Relativized `Q1` (faithful reading): classical `Peano` provability of
`counterexampleExists` transfers to `Heyting` provability of existential
`intuitionisticReading counterexampleCert`. -/
def RelativizedQ1 : Prop :=
  (Peano ⊢ counterexampleExists) → (Heyting ⊢ ∃¹ intuitionisticReading counterexampleCert)
/-- Relativized `Q1` (negative translation): classical `Peano` provability of
`counterexampleExists` transfers to `Heyting` provability of `∃¹ counterexampleCertᴺ`. -/
def RelativizedQ1Neg : Prop :=
  (Peano ⊢ counterexampleExists) → (Heyting ⊢ ∃¹ counterexampleCertᴺ)
/-- Relativized `Q1` (named-program form): classical `Peano` provability of
`counterexampleExists` yields a standard program `e : Nat` certified in `Peano`. -/
def RelativizedQ1Psi : Prop :=
  (Peano ⊢ counterexampleExists) → ∃ e : Nat, Peano ⊢ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)]

/-- Relativized `Q2` (faithful certificate reading): `Heyting` proves
double-negation stability for `∃¹ intuitionisticReading counterexampleCert`. -/
def RelativizedQ2 : Prop :=
  Heyting ⊢ (∼∼(∃¹ intuitionisticReading counterexampleCert) 🡒 ∃¹ intuitionisticReading counterexampleCert)
/-- Relativized `Q2` (negative-translated certificate): `Heyting` proves
double-negation stability for `∃¹ counterexampleCertᴺ`. -/
def RelativizedQ2Neg : Prop :=
  Heyting ⊢ (∼∼(∃¹ counterexampleCertᴺ) 🡒 ∃¹ counterexampleCertᴺ)
/-- Relativized `Q2` (faithful raw-program reading): `Heyting` proves
double-negation stability for `∃¹ intuitionisticReading counterexamplePsi`. -/
def RelativizedQ2Psi : Prop :=
  Heyting ⊢ (∼∼(∃¹ intuitionisticReading counterexamplePsi) 🡒 ∃¹ intuitionisticReading counterexamplePsi)
/-- Relativized `Q2` (negative-translated raw-program reading): `Heyting` proves
double-negation stability for `∃¹ counterexamplePsiᴺ`. -/
def RelativizedQ2PsiNeg : Prop :=
  Heyting ⊢ (∼∼(∃¹ counterexamplePsiᴺ) 🡒 ∃¹ counterexamplePsiᴺ)

/-- Relativized `Q3` (certificate form): truth of `counterexampleExists` in
`Nat` yields a standard certificate `w : Nat` provably valid in `Peano`. -/
def RelativizedQ3 : Prop :=
  counterexampleExists.Evalb (M := Nat) ![] → ∃ w : Nat, Peano ⊢ counterexampleCert/[(↑w : ClosedTerm ℒₒᵣ)]
/-- Relativized `Q3` (complexity-class form): membership
`InPA counterexampleOracle (satBool counterexampleOracle)` yields a standard
program `e : Nat` provably valid in `Peano`. -/
def RelativizedQ3Psi : Prop :=
  InPA counterexampleOracle (satBool counterexampleOracle) →
    ∃ e : Nat, Peano ⊢ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)]

/-- Relativized `Q4` with the **exact same** standard program `U : Nat` in both unconditional
correctness and conditional polynomial-time halting (`∃ c k` retained inside `oraclePolytime`). -/
def RelativizedQ4 : Prop :=
  ∃ U : Nat, (Peano ⊢ (oracleCorrect counterexampleOracleDef)/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (counterexampleExists 🡒 (oraclePolytime counterexampleOracleDef)/[(↑U : ClosedTerm ℒₒᵣ)]))

section
variable [Entailment.Consistent Peano]

/-- Refutation of `RelativizedQ1` under `Consistent Peano`. -/
theorem not_relativizedQ1 : ¬RelativizedQ1 := fun h => o06_cert_faithful.2.1 (h pa_counterexample_exists_cert)
/-- Refutation of `RelativizedQ1Neg` under `Consistent Peano`. -/
theorem not_relativizedQ1Neg : ¬RelativizedQ1Neg := fun h => o06_cert_negative.2.1 (h pa_counterexample_exists_cert)
/-- Refutation of `RelativizedQ1Psi` under `Consistent Peano`. -/
theorem not_relativizedQ1Psi : ¬RelativizedQ1Psi := fun h => (h pa_counterexample_exists_cert).elim pa_counterexample_no_named_psi

/-- Refutation of `RelativizedQ2` under `Consistent Peano`. -/
theorem not_relativizedQ2 : ¬RelativizedQ2 := o06_cert_faithful.2.2
/-- Refutation of `RelativizedQ2Neg` under `Consistent Peano`. -/
theorem not_relativizedQ2Neg : ¬RelativizedQ2Neg := o06_cert_negative.2.2
/-- Refutation of `RelativizedQ2Psi` under `Consistent Peano`. -/
theorem not_relativizedQ2Psi : ¬RelativizedQ2Psi := o06_psi_faithful.2.2
/-- Refutation of `RelativizedQ2PsiNeg` under `Consistent Peano`. -/
theorem not_relativizedQ2PsiNeg : ¬RelativizedQ2PsiNeg := o06_psi_negative.2.2

/-- No single standard certificate `w : Nat` can even be proved in `Peano`
conditionally on `counterexampleExists` (since `Peano ⊢ counterexampleExists`). -/
theorem not_conditional_pa_cert :
    ¬∃ w : Nat, Peano ⊢ (counterexampleExists 🡒 counterexampleCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  fun hx => hx.elim fun w hw => pa_counterexample_no_named_cert w (mdp hw pa_counterexample_exists_cert)

/-- No single standard program `e : Nat` can be proved in `Peano` to satisfy
`counterexamplePsi` conditionally on `∃¹ counterexamplePsi`. -/
theorem not_conditional_pa_psi :
    ¬∃ e : Nat, Peano ⊢ ((∃¹ counterexamplePsi) 🡒 counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)]) :=
  fun hx => hx.elim fun e he => pa_counterexample_no_named_psi e (mdp he pa_counterexample_exists_psi)

/-- Refutation of `RelativizedQ3` under `Consistent Peano`. -/
theorem not_relativizedQ3 : ¬RelativizedQ3 := fun h => (h counterexampleExists_nat).elim pa_counterexample_no_named_cert
/-- Refutation of `RelativizedQ3Psi` under `Consistent Peano`. -/
theorem not_relativizedQ3Psi : ¬RelativizedQ3Psi := fun h => (h inPA_satBool_counterexampleOracle).elim pa_counterexample_no_named_psi

/-- Refutation of same-program `RelativizedQ4` under `Consistent Peano`. -/
theorem not_relativizedQ4 : ¬RelativizedQ4 :=
  not_same_program_q4_of_no_named_psi pa_counterexampleOracle_delta1 pa_counterexample_exists_cert pa_counterexample_no_named_psi

/-- Simultaneous failure of all four relativized questions `Q1`, `Q2`, `Q3`,
and same-`U` `Q4` (plus negative-translation and `oraclePsi` variants) on
`counterexampleOracle`. -/
theorem o07_simultaneous_q1_q4_failure :
    ¬RelativizedQ1 ∧ ¬RelativizedQ1Neg ∧ ¬RelativizedQ1Psi ∧
    ¬RelativizedQ2 ∧ ¬RelativizedQ2Neg ∧ ¬RelativizedQ2Psi ∧ ¬RelativizedQ2PsiNeg ∧
    ¬RelativizedQ3 ∧ ¬RelativizedQ3Psi ∧ ¬RelativizedQ4 :=
  ⟨not_relativizedQ1, not_relativizedQ1Neg, not_relativizedQ1Psi,
   not_relativizedQ2, not_relativizedQ2Neg, not_relativizedQ2Psi, not_relativizedQ2PsiNeg,
   not_relativizedQ3, not_relativizedQ3Psi, not_relativizedQ4⟩
end

/-- Conditional on an oracle tableau transducer (`HasOracleTableauTransducer`),
every language in `InNPA counterexampleOracle` collapses into
`InPA counterexampleOracle`. -/
theorem counterexample_class_collapse (htrans : HasOracleTableauTransducer) :
    ∀ L : Word → Bool, InNPA counterexampleOracle L → InPA counterexampleOracle L :=
  (inPA_satBool_iff_collapse htrans counterexampleOracle).mp inPA_satBool_counterexampleOracle

/-- Combined class-collapse and `Q1`–`Q4` counterexample under
`HasOracleTableauTransducer` and `Consistent Peano`. -/
theorem o07_class_collapse_counterexample [Entailment.Consistent Peano]
    (htrans : HasOracleTableauTransducer) :
    (∀ L : Word → Bool, InNPA counterexampleOracle L → InPA counterexampleOracle L) ∧
    ¬RelativizedQ1 ∧ ¬RelativizedQ2 ∧ ¬RelativizedQ3 ∧ ¬RelativizedQ4 :=
  ⟨counterexample_class_collapse htrans,
   not_relativizedQ1, not_relativizedQ2, not_relativizedQ3, not_relativizedQ4⟩

/-! ### 6. Extensional Baseline Equality vs `Peano` Unprovability of Wordwise Equality -/

/-- Program code of the baseline one-query solver for `bstar` (empty finite
table `e = 0`). -/
noncomputable def baselineSolverCode : Nat := PNP.OracleOneQueryReduction.code 0 0 0
/-- Packed clocked-solver index `(baselineSolverCode, 31, 1)` certifying
linear-time (`31 * (|x| + 1)`) execution on `bstar`. -/
noncomputable def baselineCertIndex : Nat := PNP.CodedClockedFamily.index baselineSolverCode 31 1

/-- Arithmetic sentence asserting that `counterexampleOracleDef` and `bstarDef`
agree on every encoded binary word. -/
noncomputable def counterexampleWordwiseEqBstar : ArithmeticSentence :=
  “∀ q, !WordNormalization.wordDef.val q → (!counterexampleOracleDef q ↔ !bstarDef q)”

/-- Standard-model faithfulness of `bstarDef` on encoded words. -/
theorem bstarDef_nat (q : Word) :
    bstarDef.Evalb (M := Nat) ![encodeWordNat q] ↔ bstar q = true := by
  rw [bstarDef_eval, bstarVal1_nat]; cases bstar q <;> simp

private def packSigma1Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma “w e c k. !packDef.val w e c k”
private instance pack_sigma1_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₃[V] pack via packSigma1Def := .mk fun v => by rw [Matrix.fun_eq_vec_four v]; simp [packSigma1Def]

private theorem baseline_pack {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    (baselineCertIndex : V) = pack (baselineSolverCode : V) 31 1 := by
  have h (e c k : Nat) : ((PNP.CodedClockedFamily.index e c k : Nat) : V) = pack (e : V) (c : V) (k : V) := by
    rw [← pack_nat]; exact DefinedFunction.shigmaOne_absolute_func V pack_sigma1_defined pack_sigma1_defined ![e, c, k]
  delta baselineCertIndex; simpa only [Nat.cast_ofNat, Nat.cast_one] using h baselineSolverCode 31 1

/-- `Peano` provably certifies the baseline packed certificate
`baselineCertIndex` for the unswitched oracle formula `bstarDef`. -/
theorem pa_bstar_specCert_baseline :
    Peano ⊢ (oracleSpecCert bstarDef)/[(↑baselineCertIndex : ClosedTerm ℒₒᵣ)] :=
  complete.{0} Peano _ fun M _ hM => by
    have hrm := models_iff.mp (Theory.Proof.sound (pa_reserved_table_solves_oracle bstarDef) hM)
    rw [models_iff]; change Eval ![] Empty.elim _ at hrm ⊢
    simp only [eval_all, eval_ex, HomClass.map_neg, map_imply, map_iff, map_and, eval_substs, arrow_eq, iff_eq, and_eq, neg_eq,
      reservedTable_defined.iff, word_defined.iff, compileOneQuery_defined.iff, WordNormalization.length_defined.iff,
      comp₁, comp₂, comp₄, val_operator, val_bvar, cons_val_zero, cons_val_one, cons_val_succ, v2, v3,
      oN, oAdd, oMul, Nat.cast_ofNat, Nat.cast_one] at hrm
    simp only [eval_substs, comp₁, val_operator, oN]
    have hz0 : lh (0 : M) = 0 := hfs_length_zero
    have hres0 : ReservedTable (0 : M) := ⟨sequence_zero, fun i hi => (not_lt_of_ge (Arithmetic.zero_le i) (hz0 ▸ hi)).elim⟩
    have hag0 : ∀ q : M, Word q → (bstarDef.Evalb ![q] ↔ finiteBstarDef.Evalb ![0, q]) := fun q _ => by
      have hnm : ¬TableMem (0 : M) q := fun hx => hx.2.elim fun _ hi => not_lt_of_ge (Arithmetic.zero_le _) (hz0 ▸ hi.1)
      rw [bstarDef_eval, finiteBstarDef_eval]; unfold finiteBstarVal; by_cases hb1 : bstarVal1 q = 1 <;> simp [hb1, hnm]
    change (oracleSpecCert bstarDef).Evalb ![(baselineCertIndex : M)]
    rw [baseline_pack, oracleSpecCert_eval]
    have hc0 : PNP.ArithmeticCircuitClosure.compileOneQuery (0 : M) = (baselineSolverCode : M) := by
      delta baselineSolverCode; simpa using compileOneQuery_natCast (V := M) 0
    exact (hrm 0 hres0 hag0).elim fun _ hc => fun x => by
      have hx := hc.1 ▸ hc.2 x _ rfl
      rw [program_pack, clock_pack, power_one]
      rwa [hc0, mul_zero, zero_add, ← oracleCircuitSat_iff_satFormula bstarDef x] at hx

/-- `Peano` provably certifies `baselineSolverCode` under `oracleRawPsi bstarDef`. -/
theorem pa_bstar_rawPsi_baseline :
    Peano ⊢ (oracleRawPsi bstarDef)/[(↑baselineSolverCode : ClosedTerm ℒₒᵣ)] :=
  complete.{0} Peano _ fun M _ hM => by
    have hcM := models_iff.mp (Theory.Proof.sound pa_bstar_specCert_baseline hM)
    rw [models_iff]; change Eval ![] Empty.elim _ at hcM ⊢
    simp only [eval_substs, comp₁, val_operator, oN] at hcM ⊢
    change (oracleRawPsi bstarDef).Evalb ![(baselineSolverCode : M)]
    rw [oracleRawPsi_eval]; exact ⟨31, 1, baseline_pack (V := M) ▸ hcM⟩

/-- On `Nat`, `baselineSolverCode` decides `satBool bstar` in linear time
`31 * (|xs| + 1)`. -/
theorem baselineSolverCode_decides_bstar (xs : Word) :
    OracleTapeMachine.evalCode baselineSolverCode bstar xs (31 * (xs.length + 1)) = some (satBool bstar xs) := by
  have hfb : finiteOracle bstar [] = bstar := by funext q; simp [finiteOracle]
  simpa [solverCode, solverCoeff, hfb, show encodeTableNat [] = 0 from rfl, baselineSolverCode] using solver_eval [] (by simp) xs

/-- Assuming `Peano` is consistent, `baselineSolverCode` also decides
`satBool counterexampleOracle` in linear time `31 * (|xs| + 1)` on `Nat`,
because `counterexampleOracle = bstar` extensionally. -/
theorem baselineSolverCode_decides_counterexample [Entailment.Consistent Peano] (xs : Word) :
    OracleTapeMachine.evalCode baselineSolverCode counterexampleOracle xs (31 * (xs.length + 1)) =
      some (satBool counterexampleOracle xs) := by
  rw [counterexampleOracle_eq_bstar]; exact baselineSolverCode_decides_bstar xs

private theorem pa_transport_instance (F : ArithmeticSemisentence 1 → ArithmeticSemisentence 1)
    (n : Nat) (O B : ArithmeticSemisentence 1)
    (ht : Peano ⊢ (“(∀ q, !WordNormalization.wordDef.val q → (!O q ↔ !B q)) →
      ∀ u, (!(F O) u ↔ !(F B) u)” : ArithmeticSentence))
    (hb : Peano ⊢ (F B)/[(↑n : ClosedTerm ℒₒᵣ)]) :
    Peano ⊢ (“∀ q, !WordNormalization.wordDef.val q → (!O q ↔ !B q)” : ArithmeticSentence) 🡒
      (F O)/[(↑n : ClosedTerm ℒₒᵣ)] :=
  complete.{0} Peano _ fun M _ hM => by
    have htm := models_iff.mp (Theory.Proof.sound ht hM)
    have hbm := models_iff.mp (Theory.Proof.sound hb hM)
    rw [models_iff]; change Eval ![] Empty.elim _ at htm hbm ⊢
    simp only [eval_all, map_imply, map_iff, eval_substs, arrow_eq, iff_eq, word_defined.iff,
      comp₁, val_operator, val_bvar, cons_val_zero, oN] at htm hbm ⊢
    exact fun hag => (htm hag _).mpr hbm

/-- `Peano` proves that internal wordwise equality `counterexampleWordwiseEqBstar`
would transfer `baselineCertIndex` to `oracleSpecCert counterexampleOracleDef`. -/
theorem pa_wordwise_eq_transfers_baseline_cert :
    Peano ⊢ counterexampleWordwiseEqBstar 🡒
      (oracleSpecCert counterexampleOracleDef)/[(↑baselineCertIndex : ClosedTerm ℒₒᵣ)] :=
  pa_transport_instance oracleSpecCert baselineCertIndex counterexampleOracleDef bstarDef
    (pa_oracleSpecCert_transport counterexampleOracleDef bstarDef) pa_bstar_specCert_baseline

/-- `Peano` proves that internal wordwise equality `counterexampleWordwiseEqBstar`
would transfer `baselineSolverCode` to `oracleRawPsi counterexampleOracleDef`. -/
theorem pa_wordwise_eq_transfers_baseline_solver :
    Peano ⊢ counterexampleWordwiseEqBstar 🡒
      (oracleRawPsi counterexampleOracleDef)/[(↑baselineSolverCode : ClosedTerm ℒₒᵣ)] :=
  pa_transport_instance oracleRawPsi baselineSolverCode counterexampleOracleDef bstarDef
    (pa_oracleRawPsi_transport counterexampleOracleDef bstarDef) pa_bstar_rawPsi_baseline

section
variable [Entailment.Consistent Peano]

/-- Assuming `Consistent Peano`, `Peano` cannot prove wordwise equality between
`counterexampleOracleDef` and `bstarDef` (otherwise it would certify
`baselineSolverCode` on `counterexampleOracleDef`). -/
theorem pa_not_wordwise_eq_bstar : Peano ⊬ counterexampleWordwiseEqBstar := fun heq =>
  pa_counterexample_no_named_rawPsi baselineSolverCode (mdp pa_wordwise_eq_transfers_baseline_solver heq)

/-- Assuming `Consistent Peano`, `Peano` cannot prove unrestricted universal
biconditional equivalence `∀¹ (counterexampleOracleDef 🡘 bstarDef)`. -/
theorem pa_not_forall_iff_bstar : Peano ⊬ ∀¹ (counterexampleOracleDef 🡘 bstarDef) := fun hall =>
  pa_not_wordwise_eq_bstar (complete.{0} Peano _ fun M _ _ => by
    rw [models_iff]; change Eval ![] Empty.elim _
    simp only [counterexampleWordwiseEqBstar, eval_all, map_imply, map_iff, eval_substs, arrow_eq, iff_eq, word_defined.iff,
      comp₁, val_bvar, cons_val_zero]
    exact fun q _ => sound_all_iff hall q)

/-- Extensional vs. internal equality separation: under `Consistent Peano`,
`counterexampleOracle` agrees pointwise with `bstar` in `Nat` (so
`baselineSolverCode` solves `satBool counterexampleOracle` in linear time
`31 * (|x| + 1)` on `Nat`), `Peano` certifies `baselineSolverCode` on `bstarDef`,
and `Peano` proves internal wordwise equality would transfer that certificate —
hence `Peano` cannot prove wordwise (or unrestricted universal) equality between
`counterexampleOracleDef` and `bstarDef`. -/
theorem o08_extensional_equality_separation :
    (∀ q : Word, counterexampleOracle q = bstar q) ∧
    (∀ xs : Word,
      OracleTapeMachine.evalCode baselineSolverCode counterexampleOracle xs (31 * (xs.length + 1)) =
        some (satBool counterexampleOracle xs)) ∧
    (Peano ⊢ (oracleSpecCert bstarDef)/[(↑baselineCertIndex : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (oracleRawPsi bstarDef)/[(↑baselineSolverCode : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ counterexampleWordwiseEqBstar 🡒
      (oracleSpecCert counterexampleOracleDef)/[(↑baselineCertIndex : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ counterexampleWordwiseEqBstar 🡒
      (oracleRawPsi counterexampleOracleDef)/[(↑baselineSolverCode : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊬ counterexampleWordwiseEqBstar) ∧
    (Peano ⊬ ∀¹ (counterexampleOracleDef 🡘 bstarDef)) :=
  ⟨fun q => congrFun counterexampleOracle_eq_bstar q,
   baselineSolverCode_decides_counterexample,
   pa_bstar_specCert_baseline,
   pa_bstar_rawPsi_baseline,
   pa_wordwise_eq_transfers_baseline_cert,
   pa_wordwise_eq_transfers_baseline_solver,
   pa_not_wordwise_eq_bstar,
   pa_not_forall_iff_bstar⟩
end

end PNP.OracleCounterexample

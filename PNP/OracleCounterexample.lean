import PNP.OracleRawProgramLimit
import PNP.OracleCircuitVerifier
import PNP.ExistentialClockErasure
import PNP.WitnessBoundedSwitch

/-! Same-oracle relativized `Q1–Q4` counterexample and extensional-vs-internal
equality separation (`#73`: `O05`, `O06`, `O07`, `O08`).

Scope note (`AGENTS.md`): All theorems in this module concern relativized
oracle circuit-SAT (`satBool counterexampleOracle`) and relativized complexity
(`InPA` / `InNPA`) over the explicit consistency-switched primitive recursive
oracle `counterexampleOracle`. Ordinary unrelativized `P vs NP` and
`OrdinaryQ1–OrdinaryQ4` remain open problems and are not claimed here. -/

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
  reservedTableDef compileOneQuery compileOneQueryDef compileOneQuery_natCast
  pa_reserved_table_solves_oracle satFormula satFormula_eval parseUnaryAt parseUnaryAt_eq_some_iff
  parseUnaryRel parseFieldsAt parseFieldsAt_zero parseFieldsAt_succ parseFieldsAt_spec
  gateTagAt parseGateAt parseGatesAt parseGatesAt_zero parseGatesAt_succ parseGatesAt_spec
  GateValidHFS gateValidHFSDef WellFormedHFS packGate gIdx2 gSources lookupBitHFS
  mapLookupHFS mapLookupIter mapLookupConstruction evalGateProp evalGateVal
  IsGateTrace isGateTrace_exists isGateTrace_unique)
open PNP.OracleRawProgramLimit (allClockFamilyVal allClockFamilyValDef allClockFamilyVal_defined
  allClockFamilyVal_lt_two allClockSwitchedOracle allClockSwitchedOracle_primrec
  allClockSwitchedOracle_eq_bstar allClockSwitchedOracleDef allClockSwitchedOracleDef_eval
  allClockSwitchedOracleDef_nat oracleRawCert oracleRawCert_eval
  pa_allClockSwitched_solver_exists pa_allClockSwitched_named_forces_cutoff)

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-! ### 1. Concrete Counterexample Oracle & Computable `𝚫ᴬ₁` Presentation -/

noncomputable abbrev counterexampleOracle : Word → Bool := allClockSwitchedOracle
theorem counterexampleOracle_primrec : Primrec counterexampleOracle := allClockSwitchedOracle_primrec

theorem counterexampleOracle_eq_bstar [Entailment.Consistent Peano] : counterexampleOracle = bstar :=
  allClockSwitchedOracle_eq_bstar

noncomputable abbrev counterexampleOracleDef : ArithmeticSemisentence 1 := allClockSwitchedOracleDef

theorem counterexampleOracleDef_nat (q : Word) :
    counterexampleOracleDef.Evalb (M := Nat) ![encodeWordNat q] ↔ counterexampleOracle q = true :=
  allClockSwitchedOracleDef_nat q

noncomputable def counterexamplePosOf
    (AF : 𝚺ᴬ₁.Semisentence 3) (B : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “q. ∃ l, !WordNormalization.lengthDef l q ∧
    ((∃ r <⁺ l, !leastHitDef.val r ∧ !AF 1 (r + 1) q) ∨ ((∀ r <⁺ l, ¬!leastHitDef.val r) ∧ !B 1 q))”

noncomputable def counterexampleNegOf
    (AF : 𝚺ᴬ₁.Semisentence 3) (B : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “q. ∃ l, !WordNormalization.lengthDef l q ∧
    ((∃ r <⁺ l, !leastHitDef.val r ∧ !AF 0 (r + 1) q) ∨ ((∀ r <⁺ l, ¬!leastHitDef.val r) ∧ !B 0 q))”

noncomputable def counterexampleOraclePos : 𝚺ᴬ₁.Semisentence 1 :=
  counterexamplePosOf allClockFamilyValDef bstarVal1Def

noncomputable def counterexampleOracleNeg : 𝚺ᴬ₁.Semisentence 1 :=
  counterexampleNegOf allClockFamilyValDef bstarVal1Def

section CounterexampleDelta1Model
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem counterexamplePosOf_eval (AF : 𝚺ᴬ₁.Semisentence 3) (B : 𝚺ᴬ₁.Semisentence 2)
    (famFn : V → V → V) (hFam : 𝚺ᴬ₁-Function₂[V] famFn via AF)
    (bFn : V → V) (hB : 𝚺ᴬ₁-Function₁[V] bFn via B) (q : V) :
    (counterexamplePosOf AF B).val.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ famFn (r + 1) q = 1) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r]) ∧ bFn q = 1) := by
  simp [counterexamplePosOf, hFam.iff, hB.iff, -leastHitDef_eval,
    Semiformula.eval_substs, Matrix.constant_eq_singleton, eq_comm]

private theorem counterexampleNegOf_eval (AF : 𝚺ᴬ₁.Semisentence 3) (B : 𝚺ᴬ₁.Semisentence 2)
    (famFn : V → V → V) (hFam : 𝚺ᴬ₁-Function₂[V] famFn via AF)
    (bFn : V → V) (hB : 𝚺ᴬ₁-Function₁[V] bFn via B) (q : V) :
    (counterexampleNegOf AF B).val.Evalb ![q] ↔
      (∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r] ∧ famFn (r + 1) q = 0) ∨
      ((∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r]) ∧ bFn q = 0) := by
  simp [counterexampleNegOf, hFam.iff, hB.iff, -leastHitDef_eval,
    Semiformula.eval_substs, Matrix.constant_eq_singleton, eq_comm]

theorem counterexampleOracle_delta1_eval :
    (OracleDelta1Hypothesis counterexampleOracleDef
      counterexampleOraclePos counterexampleOracleNeg).Evalb (M := V) ![] := by
  rw [oracleDelta1Hypothesis_eval]; intro q _
  have hpos := (counterexamplePosOf_eval allClockFamilyValDef bstarVal1Def
    allClockFamilyVal allClockFamilyVal_defined bstarVal1 bstarVal1_defined q).trans
    (allClockSwitchedOracleDef_eval q).symm
  refine ⟨hpos.symm, ?_⟩
  rw [counterexampleOracleNeg, counterexampleNegOf_eval allClockFamilyValDef bstarVal1Def
    allClockFamilyVal allClockFamilyVal_defined bstarVal1 bstarVal1_defined q,
    allClockSwitchedOracleDef_eval]
  by_cases hex : ∃ r ≤ WordNormalization.length q, leastHitDef.val.Evalb ![r]
  · obtain ⟨r₀, hr₀_le, hr₀⟩ := hex
    have hno : ¬∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r] := fun h => h r₀ hr₀_le hr₀
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (allClockFamilyVal_lt_two (r₀ + 1) q)) with hv | hv
    · exact ⟨fun _ => Or.inl ⟨r₀, hr₀_le, hr₀, hv⟩, fun _ h => h.elim
        (fun hx => hx.elim fun _ hr => zero_ne_one (hv.symm.trans (leastHit_unique hr.2.1 hr₀ ▸ hr.2.2))) (fun hx => hno hx.1)⟩
    · exact ⟨fun hn => False.elim (hn (Or.inl ⟨r₀, hr₀_le, hr₀, hv⟩)), fun h _ => h.elim
        (fun hx => hx.elim fun _ hr => zero_ne_one ((leastHit_unique hr.2.1 hr₀ ▸ hr.2.2).symm.trans hv)) (fun hx => hno hx.1)⟩
  · have hall : ∀ r ≤ WordNormalization.length q, ¬leastHitDef.val.Evalb ![r] := fun r hr hlr => hex ⟨r, hr, hlr⟩
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (bstarVal1_lt_two q)) with hb | hb
    · exact ⟨fun _ => Or.inr ⟨hall, hb⟩,
        fun _ h => h.elim (fun hx => hx.elim fun r hr => hall r hr.1 hr.2.1) (fun hx => zero_ne_one (hb.symm.trans hx.2))⟩
    · exact ⟨fun hn => False.elim (hn (Or.inr ⟨hall, hb⟩)),
        fun h _ => h.elim (fun hx => hx.elim fun r hr => hall r hr.1 hr.2.1) (fun hx => zero_ne_one (hx.2.symm.trans hb))⟩

end CounterexampleDelta1Model

theorem pa_counterexampleOracle_delta1 :
    Peano ⊢ OracleDelta1Hypothesis counterexampleOracleDef
      counterexampleOraclePos counterexampleOracleNeg := by
  have aux : ∀ (O : ArithmeticSemisentence 1) (Opos Oneg : 𝚺ᴬ₁.Semisentence 1),
      (∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
        (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := M) ![]) →
      Peano ⊢ OracleDelta1Hypothesis O Opos Oneg := by
    intro O Opos Oneg h; apply complete.{0} Peano _; intro M _ _
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    simpa [models_iff, Semiformula.Evalb] using h (M := M)
  exact aux counterexampleOracleDef counterexampleOraclePos counterexampleOracleNeg
    counterexampleOracle_delta1_eval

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

private def parseGatesOrderedDef : 𝚺ᴬ₁.Semisentence 5 :=
  parseGatesHFSDef.rew (Rew.subst ![#0, #4, #1, #2, #3])
private instance parseGates_ordered_defined :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => parseGatesHFS (v 0) (v 1) (v 2) (v 3)) parseGatesOrderedDef :=
  .mk fun v => by
    have hv : v = ![v 0, v 1, v 2, v 3, v 4] := funext fun ⟨i, _⟩ => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hv]; simp [parseGatesOrderedDef]
private instance : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 4 → V => parseGatesHFS (v 0) (v 1) (v 2) (v 3)) :=
  parseGates_ordered_defined.to_definable

private theorem parseUnaryHFS_eq_parseUnaryAt {y p0 : V} (hy : Word y) :
    parseUnaryHFS y p0 = parseUnaryAt y p0 := by
  have hiff : ∀ v np : V, parseUnaryHFS y p0 = ⟪v, np⟫ + 1 ↔ parseUnaryAt y p0 = ⟪v, np⟫ + 1 := fun v np => by
    rw [parseUnaryHFS_eq_some_iff, parseUnaryAt_eq_some_iff]; unfold parseUnaryRel
    refine and_congr_right fun hlt => ?_
    have hone : (∀ i < v, znth y (p0 + i) ≠ 0) ↔ (∀ i < v, znth y (p0 + i) = 1) :=
      forall_congr' fun i => imp_congr_right fun hi => by
        rcases le_one_iff_eq_zero_or_one.mp
          (lt_two_iff_le_one.mp (hy.2 _ (lt_trans (add_lt_add_right hi p0) hlt))) with hb | hb <;> simp [hb]
    rw [hone]; tauto
  rcases zero_or_succ (parseUnaryHFS y p0) with hz | ⟨r, hr⟩
  · rw [hz]; rcases zero_or_succ (parseUnaryAt y p0) with hz' | ⟨r', hr'⟩
    · exact hz'.symm
    · exact False.elim (zero_ne_add_one _ (hz.symm.trans ((hiff (π₁ r') (π₂ r')).mpr (by simp [hr']))))
  · exact (show parseUnaryHFS y p0 = ⟪π₁ r, π₂ r⟫ + 1 by simp [hr]).trans
      ((hiff (π₁ r) (π₂ r)).mp (by simp [hr])).symm

private theorem parseFieldsHFS_eq_parseFieldsAt {y p0 : V} (hy : Word y) :
    ∀ m : V, parseFieldsHFS y p0 m = parseFieldsAt y p0 m := by
  intro m; induction m using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [parseFieldsHFS, parseFieldsConstruction, parseFieldsAt_zero]
  case succ m ih =>
    rw [show parseFieldsHFS y p0 (m + 1) = parseFieldsStep y (parseFieldsHFS y p0 m) by
        simp [parseFieldsHFS, parseFieldsConstruction], parseFieldsAt_succ, ih]
    unfold parseFieldsStep PNP.ArithmeticCircuitClosure.parseFieldsStep
    by_cases hz : parseFieldsAt y p0 m = 0
    · simp [hz]
    · rw [parseUnaryHFS_eq_parseUnaryAt hy]
      by_cases hu : parseUnaryAt y (π₂ (parseFieldsAt y p0 m - 1)) = 0 <;> simp [hz, hu]

private theorem gateTagHFS_valid_iff (y pos : V) (hy : Word y) (t : V)
    (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by simp) :
    gateTagHFS y pos = t ↔ gateTagAt y pos = t := by
  unfold gateTagHFS gateTagAt
  by_cases hle : pos + 3 ≤ lh y
  · have hlt_s : pos + 3 < lh y + 1 := lt_succ_iff_le.mpr hle
    have bit {k : V} (hk : k < 3) := le_one_iff_eq_zero_or_one.mp
      (lt_two_iff_le_one.mp (hy.2 _ (lt_of_lt_of_le (add_lt_add_right hk pos) hle)))
    rcases bit (by norm_num : (0 : V) < 3) with b0 | b0 <;> rw [add_zero] at b0 <;>
    rcases bit (by norm_num : (1 : V) < 3) with b1 | b1 <;>
    rcases bit (by norm_num : (2 : V) < 3) with b2 | b2 <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hle, hlt_s, b0, b1, b2, ↓reduceIte, true_and] <;> norm_num
  · have hnlt : ¬(pos + 3 < lh y + 1) := fun h => hle (lt_succ_iff_le.mp h)
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hle, hnlt]

private noncomputable def translateGate (g : V) : V :=
  if program g = 0 then ⟪0, 0⟫ else if program g = 1 then ⟪1, 0⟫
  else if program g = 2 then ⟪2, coefficient g⟫ else if program g = 3 then ⟪3, coefficient g⟫
  else if program g = 4 then ⟪4, ⟪coefficient g, π₁ (exponent g)⟫⟫ else ⟪5, π₂ (exponent g)⟫

private abbrev GateMatch (gV gA : V) : Prop :=
  (program gA = 0 ∧ gV = ⟪0, 0⟫) ∨ (program gA = 1 ∧ gV = ⟪1, 0⟫) ∨
  (program gA = 2 ∧ gV = ⟪2, coefficient gA⟫) ∨ (program gA = 3 ∧ gV = ⟪3, coefficient gA⟫) ∨
  (program gA = 4 ∧ gV = ⟪4, ⟪coefficient gA, π₁ (exponent gA)⟫⟫) ∨
  (program gA ≠ 0 ∧ program gA ≠ 1 ∧ program gA ≠ 2 ∧ program gA ≠ 3 ∧ program gA ≠ 4 ∧
    gV = ⟪5, π₂ (exponent gA)⟫)

private theorem gateMatch_iff (gV gA : V) : GateMatch gV gA ↔ gV = translateGate gA := by
  by_cases c0 : program gA = 0; · simp [GateMatch, translateGate, c0]
  by_cases c1 : program gA = 1; · simp [GateMatch, translateGate, c0, c1]
  by_cases c2 : program gA = 2; · simp [GateMatch, translateGate, c0, c1, c2]
  by_cases c3 : program gA = 3; · simp [GateMatch, translateGate, c0, c1, c2, c3]
  by_cases c4 : program gA = 4 <;> simp [GateMatch, translateGate, c0, c1, c2, c3, c4]

private theorem parseGateHFS_spec {y vc k pos : V} (hy : Word y) :
    (parseGateHFS y vc k pos ≠ 0 ↔
      parseGateAt y pos ≠ 0 ∧ GateValidHFS vc k (π₁ (parseGateAt y pos - 1))) ∧
    (parseGateHFS y vc k pos ≠ 0 →
      parseGateHFS y vc k pos = ⟪translateGate (π₁ (parseGateAt y pos - 1)), π₂ (parseGateAt y pos - 1)⟫ + 1) := by
  unfold parseGateHFS parseGateAt
  simp only [gateTagHFS_valid_iff y pos hy 1, gateTagHFS_valid_iff y pos hy 2,
    gateTagHFS_valid_iff y pos hy 3, gateTagHFS_valid_iff y pos hy 4,
    gateTagHFS_valid_iff y pos hy 5, gateTagHFS_valid_iff y pos hy 6, parseUnaryHFS_eq_parseUnaryAt hy]
  set tg := gateTagAt y pos; set u := parseUnaryAt y (pos + 3)
  by_cases h1 : tg = 1; · simp [h1, translateGate, GateValidHFS]
  by_cases h2 : tg = 2; · simp [h1, h2, translateGate, GateValidHFS]
  by_cases h3 : tg = 3
  · simp only [h1, h2, h3, ↓reduceIte, parseUnaryGateHFS]
    by_cases hu : u = 0; · simp [hu]
    obtain ⟨u0, hu0⟩ := (zero_or_succ u).resolve_left hu
    by_cases hv : π₁ u0 < vc <;> simp [hu0, hv, translateGate, GateValidHFS]
  by_cases h4 : tg = 4
  · simp only [h1, h2, h3, h4, ↓reduceIte, parseUnaryGateHFS]
    by_cases hu : u = 0; · simp [hu]
    obtain ⟨u0, hu0⟩ := (zero_or_succ u).resolve_left hu
    by_cases hv : π₁ u0 < k <;> simp [hu0, hv, translateGate, GateValidHFS]
  by_cases h5 : tg = 5
  · simp only [h1, h2, h3, h4, h5, ↓reduceIte, parseConjGateHFS, parseUnaryHFS_eq_parseUnaryAt hy]
    set u2 := parseUnaryAt y (π₂ (u - 1))
    by_cases hu : u = 0; · simp [hu]
    by_cases hu2 : u2 = 0; · simp [hu, hu2]
    obtain ⟨u0, hu0⟩ := (zero_or_succ u).resolve_left hu
    obtain ⟨u20, hu20⟩ := (zero_or_succ u2).resolve_left hu2
    by_cases hij : π₁ u0 < k ∧ π₁ u20 < k
    · simp [hu, hu2, hu0, hu20, hij.1, hij.2, translateGate, GateValidHFS, gIdx2, packGate]
    · simp [hu, hu2, hu0, hu20, hij, translateGate, GateValidHFS, gIdx2, packGate, ← not_lt]
  by_cases h6 : tg = 6
  · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, parseOracleGateHFS]
    by_cases hu : u = 0; · simp [hu]
    obtain ⟨u0, hu0⟩ := (zero_or_succ u).resolve_left hu
    have hu_le : π₂ u0 ≤ lh y := by
      have hr := (parseUnaryAt_eq_some_iff y (pos + 3) (π₁ u0) (π₂ u0)).mp (by simp [u, hu0])
      exact lt_succ_iff_le.mp (hr.2.2.2 ▸ add_lt_add_left hr.1 1)
    have hpf := parseFieldsHFS_eq_parseFieldsAt (y := y) (p0 := π₂ u0) hy (π₁ u0)
    by_cases huf : parseFieldsAt y (π₂ u0) (π₁ u0) = 0; · simp [hu, hu0, hpf, huf]
    obtain ⟨uf0, huf0⟩ := (zero_or_succ (parseFieldsAt y (π₂ u0) (π₁ u0))).resolve_left huf
    have hlen_us : lh (π₁ uf0) = π₁ u0 := (parseFieldsAt_spec hu_le (π₁ u0) uf0 huf0).2.1
    have hall_iff : AllLt (π₁ uf0) (π₁ u0) k ↔ ∀ m < lh (π₁ uf0), znth (π₁ uf0) m < k := by rw [hlen_us]; rfl
    by_cases hall : AllLt (π₁ uf0) (π₁ u0) k
    · simp [hu, hu0, hpf, huf, huf0, hall, translateGate, GateValidHFS, gSources, packGate]
      exact hall_iff.mp hall
    · have hnall : ¬∀ m < lh (π₁ uf0), znth (π₁ uf0) m < k := fun h => hall (hall_iff.mpr h)
      simp [hu, hu0, hpf, huf, huf0, hall, hnall, translateGate, GateValidHFS, gSources, packGate]
  · simp [h1, h2, h3, h4, h5, h6]

private theorem parseGates_fwd {y vc p0 : V} (hy : Word y) (hp0 : p0 ≤ lh y) :
    ∀ G : V, parseGatesHFS y vc p0 G ≠ 0 →
      parseGatesAt y p0 G ≠ 0 ∧
      π₂ (parseGatesHFS y vc p0 G - 1) = π₂ (parseGatesAt y p0 G - 1) ∧
      Seq (π₁ (parseGatesHFS y vc p0 G - 1)) ∧ lh (π₁ (parseGatesHFS y vc p0 G - 1)) = G ∧
      ∀ i < G, GateValidHFS vc i (znth (π₁ (parseGatesAt y p0 G - 1)) i) ∧
        GateMatch (znth (π₁ (parseGatesHFS y vc p0 G - 1)) i) (znth (π₁ (parseGatesAt y p0 G - 1)) i) := by
  intro G; induction G using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    have hz : lh (0 : V) = 0 := PNP.ArithmeticTapeWords.hfs_length_zero
    rw [show parseGatesHFS y vc p0 0 = ⟪0, p0⟫ + 1 by simp [parseGatesHFS, parseGatesConstruction], parseGatesAt_zero]
    exact fun _ => ⟨by simp, by simp, by simp [sequence_zero], by simp [hz],
      fun i hi => False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)⟩
  case succ n ih =>
    rw [show parseGatesHFS y vc p0 (n + 1) = parseGatesStep y vc n (parseGatesHFS y vc p0 n) by
        simp [parseGatesHFS, parseGatesConstruction], parseGatesAt_succ]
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
    have hvg_eq := heq_g hvg_ne
    rw [hug, add_sub_self] at hval_g hvg_eq
    have ha1 : PNP.ArithmeticCircuitClosure.parseGatesStep y aG = ⟪π₁ r0 ⁀' π₁ ug, π₂ ug⟫ + 1 := by
      unfold PNP.ArithmeticCircuitClosure.parseGatesStep; simp [hr0, hug]
    have hvg_nz : ⟪translateGate (π₁ ug), π₂ ug⟫ + 1 ≠ (0 : V) := by simp
    simp only [hv0, hvg_eq, hvg_nz, ha1, not_false_eq_true, ↓reduceIte, add_sub_self, pi₁_pair, pi₂_pair, true_and]
    refine ⟨by simp, hseqV.seqCons _, by simp [hseqV, hlhV], fun i hi => ?_⟩
    rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hi) with hlt | rfl
    · rw [znth_append_old hspA.1 (hspA.2.1 ▸ hlt), znth_append_old hseqV (hlhV ▸ hlt)]; exact hall0 i hlt
    · rw [show znth (π₁ r0 ⁀' π₁ ug) i = π₁ ug from hspA.2.1 ▸ znth_append_last hspA.1 _,
        show znth (π₁ (vG - 1) ⁀' translateGate (π₁ ug)) i = translateGate (π₁ ug) from
          hlhV ▸ znth_append_last hseqV _]
      exact ⟨hval_g, (gateMatch_iff _ _).mpr rfl⟩

private theorem parseGates_rev {y vc p0 : V} (hy : Word y) (hp0 : p0 ≤ lh y) :
    ∀ G : V, parseGatesAt y p0 G ≠ 0 →
      (∀ i < G, GateValidHFS vc i (znth (π₁ (parseGatesAt y p0 G - 1)) i)) → parseGatesHFS y vc p0 G ≠ 0 := by
  intro G; induction G using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rw [show parseGatesHFS y vc p0 0 = ⟪0, p0⟫ + 1 by simp [parseGatesHFS, parseGatesConstruction]]
    exact fun _ _ => by simp
  case succ n ih =>
    rw [show parseGatesHFS y vc p0 (n + 1) = parseGatesStep y vc n (parseGatesHFS y vc p0 n) by
        simp [parseGatesHFS, parseGatesConstruction], parseGatesAt_succ]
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
        simpa [show znth (π₁ r0 ⁀' π₁ ug) n = π₁ ug from hspA.2.1 ▸ znth_append_last hspA.1 _]
          using hwf1 n (lt_add_one n)
      have hvg_ne : parseGateHFS y vc n (π₂ r0) ≠ 0 :=
        (parseGateHFS_spec (vc := vc) (k := n) (pos := π₂ r0) hy).1.mpr ⟨by rw [hug]; simp, by simp [hug, hval_g]⟩
      unfold parseGatesStep; simp [hv0, hp_eq, hvg_ne]
    · exact False.elim (ha1 rfl)

private theorem projectBitsHFS_eq_mapLookupHFS {vs us idx : V} (hall : ∀ m < lh us, znth us m < idx) :
    projectBitsHFS vs us idx = mapLookupHFS vs us := by
  suffices ∀ t, t ≤ lh us → projectBitsIter vs us idx t = mapLookupIter vs us t from this (lh us) (le_refl _)
  intro t; induction t using ISigma1.pi1_succ_induction
  · definability
  case zero => intro _; simp [projectBitsIter, projectBitsConstruction, mapLookupIter, mapLookupConstruction]
  case succ t ih =>
    intro ht; have hlt : t < lh us := lt_of_lt_of_le (lt_add_one t) ht
    rw [show projectBitsIter vs us idx (t + 1) = projectBitsStep vs us idx t (projectBitsIter vs us idx t) by
        simp [projectBitsIter, projectBitsConstruction],
      show mapLookupIter vs us (t + 1) = mapLookupIter vs us t ⁀' lookupBitHFS vs (znth us t) by
        simp [mapLookupIter, mapLookupConstruction], ih (le_of_lt hlt)]
    unfold projectBitsStep lookupBitHFS
    by_cases hv : znth vs (znth us t) = 1 <;> simp [hall t hlt, hv]

private theorem evalGatePropV_eq_evalGateProp (O : ArithmeticSemisentence 1) {z vs idx g vc : V}
    (hg : GateValidHFS vc idx g) : evalGatePropV O z vs idx (translateGate g) = evalGateProp O z vs g := by
  classical
  rcases hg with ht | ht | ⟨ht, _⟩ | ⟨ht, hi⟩ | ⟨ht, hi, hj⟩ | ⟨ht, hall⟩
  · simp [translateGate, evalGatePropV, evalGateProp, evalGateVal, ht]
  · simp [translateGate, evalGatePropV, evalGateProp, evalGateVal, ht]
  · simp [translateGate, evalGatePropV, evalGateProp, evalGateVal, lookupBitHFS, ht]
  · have hnle : ¬(idx ≤ coefficient g) := not_le_of_gt hi
    by_cases hb : znth vs (coefficient g) = 1 <;>
      simp [translateGate, evalGatePropV, evalGateProp, evalGateVal, lookupBitHFS, ht, hi, hnle, hb]
  · unfold gIdx2 at hj
    by_cases hb1 : znth vs (coefficient g) = 1
    · by_cases hb2 : znth vs (π₁ (exponent g)) = 1 <;>
        simp [translateGate, evalGatePropV, evalGateProp, evalGateVal, lookupBitHFS, gIdx2, ht, hi, hj, hb1, hb2]
    · simp [translateGate, evalGatePropV, evalGateProp, evalGateVal, lookupBitHFS, gIdx2, ht, hi, hj, hb1]
  · have hproj := projectBitsHFS_eq_mapLookupHFS (vs := vs) hall; unfold gSources at hproj
    by_cases ho : O.Evalb ![mapLookupHFS vs (π₂ (exponent g))] <;>
      simp [translateGate, evalGatePropV, evalGateProp, evalGateVal, gSources, ht, hproj, ho]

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
      have hp3 : π₂ (u3 - 1) ≤ lh y := by
        obtain ⟨u30, hu30⟩ := (zero_or_succ u3).resolve_left hu3
        have hr := (parseUnaryAt_eq_some_iff y (π₂ (u2 - 1)) (π₁ u30) (π₂ u30)).mp (by simp [u3, hu30])
        simpa [hu30] using lt_succ_iff_le.mp (hr.2.2.2 ▸ add_lt_add_left hr.1 1)
      set vG := parseGatesHFS y (π₁ (u1 - 1)) (π₂ (u3 - 1)) (π₁ (u2 - 1))
      set aG := parseGatesAt y (π₂ (u3 - 1)) (π₁ (u2 - 1))
      by_cases hv : vG ≠ 0 ∧ π₂ (vG - 1) = lh y ∧ π₁ (u3 - 1) < π₁ (u2 - 1)
      · obtain ⟨hv0, hpend, hout⟩ := hv
        have hfwd := parseGates_fwd (vc := π₁ (u1 - 1)) hy hp3 (π₁ (u2 - 1)) hv0
        change aG ≠ 0 ∧ π₂ (vG - 1) = π₂ (aG - 1) ∧ Seq (π₁ (vG - 1)) ∧ lh (π₁ (vG - 1)) = π₁ (u2 - 1) ∧ _ at hfwd
        obtain ⟨ha0, hp_eq, _, hlhV, hall⟩ := hfwd
        obtain ⟨rA, hrA⟩ := (zero_or_succ aG).resolve_left ha0
        have hlhA : lh (π₁ (aG - 1)) = π₁ (u2 - 1) := by simpa [hrA] using (parseGatesAt_spec hp3 _ rA hrA).2.1
        have hwfA : WellFormedHFS (pack (π₁ (u1 - 1)) (π₁ (aG - 1)) (π₁ (u3 - 1))) := by
          unfold WellFormedHFS; simp only [program_pack, coefficient_pack, exponent_pack, hlhA]
          exact ⟨hout, fun k hk => (hall k hk).1⟩
        right; refine ⟨π₁ (u1 - 1), π₁ (u2 - 1), π₁ (u3 - 1), π₁ (vG - 1), π₁ (aG - 1),
          by simp [hu1, hu2, hu3, hv0, hpend, hout, hlhV], by simp [hu1, hu2, hu3, ha0, hp_eq ▸ hpend, hwfA],
          hlhV, hlhA, hout, fun idx hidx => ⟨(hall idx hidx).1, (gateMatch_iff _ _).mp (hall idx hidx).2⟩⟩
      · left; refine ⟨?_, ?_⟩
        · split_ifs with hc; exact False.elim (hv ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩); rfl
        · split_ifs with hc
          · obtain ⟨rA, hrA⟩ := (zero_or_succ aG).resolve_left hc.2.2.2.1
            have hlhA : lh (π₁ (aG - 1)) = π₁ (u2 - 1) := by simpa [hrA] using (parseGatesAt_spec hp3 _ rA hrA).2.1
            have hwf := hc.2.2.2.2.2; unfold WellFormedHFS at hwf
            simp only [program_pack, coefficient_pack, exponent_pack, hlhA] at hwf
            have hv0 : vG ≠ 0 := parseGates_rev (vc := π₁ (u1 - 1)) hy hp3 (π₁ (u2 - 1)) hc.2.2.2.1 hwf.2
            exact False.elim (hv ⟨hv0,
              (parseGates_fwd (vc := π₁ (u1 - 1)) hy hp3 (π₁ (u2 - 1)) hv0).2.1.trans hc.2.2.2.2.1, hwf.1⟩)
          · rfl
    · left; refine ⟨?_, ?_⟩ <;> (split_ifs with hc; exact False.elim (h123 ⟨hc.1, hc.2.1, hc.2.2.1⟩); rfl)
  rcases hparse with ⟨h0V, h0A⟩ | ⟨vc, G, out, gsV, gsA, hV, hA, hlV, hlA, hout, hall⟩
  · simp [h0V, h0A]
  · have hcan (a b : V) : a + 1 = b + 1 ↔ a = b := ⟨add_right_cancel, fun h => h ▸ rfl⟩
    simp only [hV, hA, hcan, eq_comm (a := pack vc out gsV), eq_comm (a := pack vc gsA out),
      exists_eq_left, program_pack, coefficient_pack, exponent_pack, hlV, hlA]
    refine exists_congr fun z => and_congr_right fun hz => and_congr_right fun _ => ?_
    obtain ⟨vs₀, hgvc₀⟩ := gateValsConsistent_exists O gsV z G
    obtain ⟨tr₀, htr₀⟩ := isGateTrace_exists O z gsA G
    have hag : ∀ u, u ≤ G → Word (znth tr₀ u) ∧ lh (znth tr₀ u) = u ∧ ∀ i < u, znth (znth tr₀ u) i = znth vs₀ i := by
      intro u; induction u using ISigma1.pi1_succ_induction
      · definability
      case zero =>
        intro _; rw [htr₀.2.2.1]
        exact ⟨word_zero, PNP.ArithmeticTapeWords.hfs_length_zero,
          fun i hi => False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)⟩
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

theorem pa_satFormula_iff_oracleCircuitSat (O : ArithmeticSemisentence 1) :
    Peano ⊢ ∀¹ (satFormula O 🡘 oracleCircuitSat O) := by
  apply complete.{0} Peano _; intro M _ _
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  suffices ∀ x : M, (satFormula O).Evalb ![x] ↔ (oracleCircuitSat O).Evalb ![x] by
    simpa [models_iff, Semiformula.Evalb] using this
  exact fun x => (oracleCircuitSat_iff_satFormula O x).symm

theorem pa_oracleRawCert_iff_oracleRawPsi (O : ArithmeticSemisentence 1) :
    Peano ⊢ ∀¹ (oracleRawCert O 🡘 oracleRawPsi O) := by
  apply complete.{0} Peano _; intro M _ _
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  suffices ∀ e : M, (oracleRawCert O).Evalb ![e] ↔ (oracleRawPsi O).Evalb ![e] by
    simpa [models_iff, Semiformula.Evalb, -oracleRawCert_eval] using this
  intro e
  have h0lt2 : (0 : M) < 2 := by norm_num
  have h1lt2 : (1 : M) < 2 := by norm_num
  have hraw_iff : (oracleRawPsi O).Evalb ![e] ↔
      ∃ c k : M, ∀ x : M,
        ((oracleCircuitSat O).Evalb ![x] → (oracleRunTrace O).Evalb ![2, e, x, clock (pack e c k) x]) ∧
        (¬(oracleCircuitSat O).Evalb ![x] → (oracleRunTrace O).Evalb ![1, e, x, clock (pack e c k) x]) := by
    simp [oracleRawPsi, oracleSpecCert, certificate_eval, Semiformula.eval_substs, Semiformula.Evalb,
      Matrix.fun_eq_vec_four, oracleRelation_eval, h0lt2, h1lt2, one_add_one_eq_two,
      -oracleCircuitSat_eval, -oracleRunTrace_eval]
  rw [oracleRawCert_eval, hraw_iff]
  exact exists_congr fun c => exists_congr fun k => forall_congr' fun x => by
    rw [oracleCircuitSat_iff_satFormula O x]

theorem pa_counterexample_rawCert_iff_rawPsi :
    Peano ⊢ ∀¹ (oracleRawCert counterexampleOracleDef 🡘 oracleRawPsi counterexampleOracleDef) :=
  pa_oracleRawCert_iff_oracleRawPsi counterexampleOracleDef

theorem pa_counterexample_rawCert_iff_psi :
    Peano ⊢ ∀¹ (oracleRawCert counterexampleOracleDef 🡘
      oraclePsi counterexampleOraclePos counterexampleOracleNeg) := by
  apply complete.{0} Peano _; intro M _ _
  have h1 := Theory.Proof.sound pa_counterexample_rawCert_iff_rawPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have h2 := Theory.Proof.sound (pa_oraclePsi_equiv pa_counterexampleOracle_delta1)
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, -oracleRawCert_eval] at h1 h2 ⊢
  exact fun e => (h1 e).trans (h2 e)

/-! ### 3. `O05`: Classical `Peano` & Standard `Nat` Collapse Without Named Certification -/

noncomputable abbrev counterexampleCert : ArithmeticSemisentence 1 :=
  oracleCertPrenex counterexampleOraclePos counterexampleOracleNeg
noncomputable abbrev counterexampleExists : ArithmeticSentence :=
  oracleExistsPrenex counterexampleOraclePos counterexampleOracleNeg
noncomputable abbrev counterexamplePsi : ArithmeticSemisentence 1 :=
  oraclePsi counterexampleOraclePos counterexampleOracleNeg

theorem pa_counterexample_exists_rawPsi : Peano ⊢ ∃¹ (oracleRawPsi counterexampleOracleDef) := by
  apply complete.{0} Peano _; intro M _ _
  have hs := Theory.Proof.sound pa_allClockSwitched_solver_exists (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have heq := Theory.Proof.sound pa_counterexample_rawCert_iff_rawPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, -oracleRawCert_eval] at hs heq ⊢
  obtain ⟨e, he⟩ := hs; exact ⟨e, (heq e).mp he⟩

theorem pa_counterexample_exists_psi : Peano ⊢ ∃¹ counterexamplePsi :=
  Entailment.mdp (Entailment.C_of_E_mp (pa_oraclePsi_exists_equiv pa_counterexampleOracle_delta1))
    pa_counterexample_exists_rawPsi

theorem pa_counterexample_exists_cert : Peano ⊢ counterexampleExists :=
  Entailment.mdp (Entailment.C_of_E_mpr (pa_oracleExistsPrenex_iff_exists_psi pa_counterexampleOracle_delta1))
    pa_counterexample_exists_psi

theorem pa_counterexample_exists_specCert : Peano ⊢ ∃¹ (oracleSpecCert counterexampleOracleDef) :=
  Entailment.mdp (Entailment.C_of_E_mpr (pa_oracleExistsPrenex_equiv pa_counterexampleOracle_delta1))
    pa_counterexample_exists_cert

theorem counterexampleExists_nat : counterexampleExists.Evalb (M := Nat) ![] := by
  simpa [models_iff, Semiformula.Evalb] using
    Theory.Proof.sound pa_counterexample_exists_cert (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)

theorem counterexamplePsi_exists_nat : (∃¹ counterexamplePsi).Evalb (M := Nat) ![] := by
  simpa [models_iff, Semiformula.Evalb] using
    Theory.Proof.sound pa_counterexample_exists_psi (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)

theorem inPA_satBool_counterexampleOracle : InPA counterexampleOracle (satBool counterexampleOracle) :=
  (oracleExistsPrenex_nat_iff_inPA counterexampleOracleDef_nat counterexampleOracle_delta1_nat).mp
    counterexampleExists_nat

theorem pa_counterexample_psi_forces_cutoff (e : Nat) :
    Peano ⊢ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)] 🡒
      (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE e) := by
  have hf := pa_allClockSwitched_named_forces_cutoff e
  have heq : Peano ⊢ (oracleRawCert counterexampleOracleDef)/[(↑e : ClosedTerm ℒₒᵣ)] 🡘
      counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)] := by
    apply complete.{0} Peano _; intro M _ _
    have h := Theory.Proof.sound pa_counterexample_rawCert_iff_psi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    simp [models_iff, -oracleRawCert_eval] at h
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
      -oracleRawCert_eval] using h (ORingStructure.numeral e)
  exact Entailment.C_trans (Entailment.C_of_E_mpr heq) hf

theorem pa_counterexample_no_named_psi [Entailment.Consistent Peano] (e : Nat) :
    Peano ⊬ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)] :=
  PNP.FiniteObstruction.finite_obstruction_inclusive _ e (pa_counterexample_psi_forces_cutoff e)

theorem pa_counterexample_no_named_rawPsi [Entailment.Consistent Peano] (e : Nat) :
    Peano ⊬ (oracleRawPsi counterexampleOracleDef)/[(↑e : ClosedTerm ℒₒᵣ)] := fun h =>
  pa_counterexample_no_named_psi e
    (Entailment.mdp (Entailment.C_of_E_mp (pa_oraclePsi_instance_equiv pa_counterexampleOracle_delta1 e)) h)

theorem pa_counterexample_no_named_cert [Entailment.Consistent Peano] (w : Nat) :
    Peano ⊬ counterexampleCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  no_named_oracleCertPrenex_of_no_named_psi pa_counterexampleOracle_delta1
    pa_counterexample_no_named_psi w

theorem pa_counterexample_no_named_specCert [Entailment.Consistent Peano] (w : Nat) :
    Peano ⊬ (oracleSpecCert counterexampleOracleDef)/[(↑w : ClosedTerm ℒₒᵣ)] := fun h =>
  pa_counterexample_no_named_cert w
    (Entailment.mdp (Entailment.C_of_E_mp (pa_oracleCertPrenex_instance_equiv pa_counterexampleOracle_delta1 w)) h)

/-- `O05` (`#73`): Same-oracle collapse in `Nat` and `Peano` without `Peano` certification
for any standard raw program `e : Nat` or specified candidate `w : Nat`. -/
theorem o05_same_oracle_counterexample [Entailment.Consistent Peano] :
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

/-! ### 4. `O06`: `StandardRoot.Heyting` Faithful & Negative-Translation Consequences -/

theorem o06_cert_faithful [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading counterexampleCert)) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading counterexampleCert) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading counterexampleCert) 🡒 ∃¹ intuitionisticReading counterexampleCert)) :=
  oracleCertPrenex_faithful_consequences counterexampleOraclePos counterexampleOracleNeg
    pa_counterexample_exists_cert pa_counterexample_no_named_cert

theorem o06_cert_negative [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ counterexampleCertᴺ)) ∧ (Heyting ⊬ ∃¹ counterexampleCertᴺ) ∧
    (Heyting ⊬ (∼∼(∃¹ counterexampleCertᴺ) 🡒 ∃¹ counterexampleCertᴺ)) :=
  oracleCertPrenex_negative_consequences counterexampleOraclePos counterexampleOracleNeg
    pa_counterexample_exists_cert pa_counterexample_no_named_cert

theorem o06_psi_faithful [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading counterexamplePsi)) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading counterexamplePsi) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading counterexamplePsi) 🡒 ∃¹ intuitionisticReading counterexamplePsi)) :=
  oraclePsi_faithful_consequences counterexampleOraclePos counterexampleOracleNeg
    pa_counterexample_exists_psi pa_counterexample_no_named_psi

theorem o06_psi_negative [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ counterexamplePsiᴺ)) ∧ (Heyting ⊬ ∃¹ counterexamplePsiᴺ) ∧
    (Heyting ⊬ (∼∼(∃¹ counterexamplePsiᴺ) 🡒 ∃¹ counterexamplePsiᴺ)) :=
  oraclePsi_negative_consequences counterexampleOraclePos counterexampleOracleNeg
    pa_counterexample_exists_psi pa_counterexample_no_named_psi

/-- `O06` (`#73`): Complete `StandardRoot.Heyting` double-negation provability, existential
unprovability, and non-stability across both faithful `intuitionisticReading` and negative
translation `(·)ᴺ`, for both `counterexampleCert` and `counterexamplePsi`, derived directly
from the witness-bounded cutoff obstruction without using `counterexampleOracle = bstar`. -/
theorem o06_heyting_consequences [Entailment.Consistent Peano] :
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

/-! ### 5. `O07`: Simultaneous Failure of Relativized `Q1`, `Q2`, `Q3`, and Same-`U` `Q4` -/

def RelativizedQ1 : Prop :=
  (Peano ⊢ counterexampleExists) → (Heyting ⊢ ∃¹ intuitionisticReading counterexampleCert)
def RelativizedQ1Neg : Prop :=
  (Peano ⊢ counterexampleExists) → (Heyting ⊢ ∃¹ counterexampleCertᴺ)
def RelativizedQ1Psi : Prop :=
  (Peano ⊢ counterexampleExists) → ∃ e : Nat, Peano ⊢ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)]

def RelativizedQ2 : Prop :=
  Heyting ⊢ (∼∼(∃¹ intuitionisticReading counterexampleCert) 🡒 ∃¹ intuitionisticReading counterexampleCert)
def RelativizedQ2Neg : Prop :=
  Heyting ⊢ (∼∼(∃¹ counterexampleCertᴺ) 🡒 ∃¹ counterexampleCertᴺ)
def RelativizedQ2Psi : Prop :=
  Heyting ⊢ (∼∼(∃¹ intuitionisticReading counterexamplePsi) 🡒 ∃¹ intuitionisticReading counterexamplePsi)
def RelativizedQ2PsiNeg : Prop :=
  Heyting ⊢ (∼∼(∃¹ counterexamplePsiᴺ) 🡒 ∃¹ counterexamplePsiᴺ)

def RelativizedQ3 : Prop :=
  counterexampleExists.Evalb (M := Nat) ![] → ∃ w : Nat, Peano ⊢ counterexampleCert/[(↑w : ClosedTerm ℒₒᵣ)]
def RelativizedQ3Psi : Prop :=
  InPA counterexampleOracle (satBool counterexampleOracle) →
    ∃ e : Nat, Peano ⊢ counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)]

/-- Relativized `Q4` with the **exact same** standard program `U : Nat` in both unconditional
correctness and conditional polynomial-time halting (`∃ c k` retained inside `oraclePolytime`). -/
def RelativizedQ4 : Prop :=
  ∃ U : Nat, (Peano ⊢ (oracleCorrect counterexampleOracleDef)/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (counterexampleExists 🡒 (oraclePolytime counterexampleOracleDef)/[(↑U : ClosedTerm ℒₒᵣ)]))

theorem not_relativizedQ1 [Entailment.Consistent Peano] : ¬RelativizedQ1 :=
  fun h => o06_cert_faithful.2.1 (h pa_counterexample_exists_cert)
theorem not_relativizedQ1Neg [Entailment.Consistent Peano] : ¬RelativizedQ1Neg :=
  fun h => o06_cert_negative.2.1 (h pa_counterexample_exists_cert)
theorem not_relativizedQ1Psi [Entailment.Consistent Peano] : ¬RelativizedQ1Psi :=
  fun h => let ⟨e, he⟩ := h pa_counterexample_exists_cert; pa_counterexample_no_named_psi e he

theorem not_relativizedQ2 [Entailment.Consistent Peano] : ¬RelativizedQ2 := o06_cert_faithful.2.2
theorem not_relativizedQ2Neg [Entailment.Consistent Peano] : ¬RelativizedQ2Neg := o06_cert_negative.2.2
theorem not_relativizedQ2Psi [Entailment.Consistent Peano] : ¬RelativizedQ2Psi := o06_psi_faithful.2.2
theorem not_relativizedQ2PsiNeg [Entailment.Consistent Peano] : ¬RelativizedQ2PsiNeg := o06_psi_negative.2.2

theorem not_conditional_pa_cert [Entailment.Consistent Peano] :
    ¬∃ w : Nat, Peano ⊢ (counterexampleExists 🡒 counterexampleCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  fun ⟨w, hw⟩ => pa_counterexample_no_named_cert w (Entailment.mdp hw pa_counterexample_exists_cert)

theorem not_conditional_pa_psi [Entailment.Consistent Peano] :
    ¬∃ e : Nat, Peano ⊢ ((∃¹ counterexamplePsi) 🡒 counterexamplePsi/[(↑e : ClosedTerm ℒₒᵣ)]) :=
  fun ⟨e, he⟩ => pa_counterexample_no_named_psi e (Entailment.mdp he pa_counterexample_exists_psi)

theorem not_relativizedQ3 [Entailment.Consistent Peano] : ¬RelativizedQ3 :=
  fun h => let ⟨w, hw⟩ := h counterexampleExists_nat; pa_counterexample_no_named_cert w hw
theorem not_relativizedQ3Psi [Entailment.Consistent Peano] : ¬RelativizedQ3Psi :=
  fun h => let ⟨e, he⟩ := h inPA_satBool_counterexampleOracle; pa_counterexample_no_named_psi e he

theorem not_relativizedQ4 [Entailment.Consistent Peano] : ¬RelativizedQ4 :=
  not_same_program_q4_of_no_named_psi pa_counterexampleOracle_delta1
    pa_counterexample_exists_cert pa_counterexample_no_named_psi

/-- `O07` (`#73`): Simultaneous failure of all four relativized questions `Q1`, `Q2`, `Q3`,
and same-`U` `Q4` (plus negative-translation and `oraclePsi` variants) on `counterexampleOracle`. -/
theorem o07_simultaneous_q1_q4_failure [Entailment.Consistent Peano] :
    ¬RelativizedQ1 ∧ ¬RelativizedQ1Neg ∧ ¬RelativizedQ1Psi ∧
    ¬RelativizedQ2 ∧ ¬RelativizedQ2Neg ∧ ¬RelativizedQ2Psi ∧ ¬RelativizedQ2PsiNeg ∧
    ¬RelativizedQ3 ∧ ¬RelativizedQ3Psi ∧ ¬RelativizedQ4 :=
  ⟨not_relativizedQ1, not_relativizedQ1Neg, not_relativizedQ1Psi,
   not_relativizedQ2, not_relativizedQ2Neg, not_relativizedQ2Psi, not_relativizedQ2PsiNeg,
   not_relativizedQ3, not_relativizedQ3Psi, not_relativizedQ4⟩

theorem counterexample_class_collapse (htrans : HasOracleTableauTransducer) :
    ∀ L : Word → Bool, InNPA counterexampleOracle L → InPA counterexampleOracle L :=
  (inPA_satBool_iff_collapse htrans counterexampleOracle).mp inPA_satBool_counterexampleOracle

theorem o07_class_collapse_counterexample [Entailment.Consistent Peano]
    (htrans : HasOracleTableauTransducer) :
    (∀ L : Word → Bool, InNPA counterexampleOracle L → InPA counterexampleOracle L) ∧
    ¬RelativizedQ1 ∧ ¬RelativizedQ2 ∧ ¬RelativizedQ3 ∧ ¬RelativizedQ4 :=
  ⟨counterexample_class_collapse htrans,
   not_relativizedQ1, not_relativizedQ2, not_relativizedQ3, not_relativizedQ4⟩

/-! ### 6. `O08`: Extensional Baseline Equality vs `Peano` Unprovability of Wordwise Equality -/

noncomputable def baselineSolverCode : Nat := PNP.OracleOneQueryReduction.code 0 0 0
noncomputable def baselineCertIndex : Nat := PNP.CodedClockedFamily.index baselineSolverCode 31 1

noncomputable def counterexampleWordwiseEqBstar : ArithmeticSentence :=
  “∀ q, !WordNormalization.wordDef.val q → (!counterexampleOracleDef q ↔ !bstarDef q)”

theorem bstarDef_nat (q : Word) :
    bstarDef.Evalb (M := Nat) ![encodeWordNat q] ↔ bstar q = true := by
  rw [bstarDef_eval, bstarVal1_nat]; cases bstar q <;> simp

private def packSigma1Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma “w e c k. !packDef.val w e c k”
private instance pack_sigma1_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₃[V] pack via packSigma1Def := .mk fun v => by rw [Matrix.fun_eq_vec_four v]; simp [packSigma1Def]

private theorem index_natCast_eq_pack {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e c k : Nat) : ((PNP.CodedClockedFamily.index e c k : Nat) : V) = pack (e : V) (c : V) (k : V) := by
  rw [← pack_nat e c k]
  exact DefinedFunction.shigmaOne_absolute_func V pack_sigma1_defined pack_sigma1_defined ![e, c, k]

theorem pa_bstar_specCert_baseline :
    Peano ⊢ (oracleSpecCert bstarDef)/[(↑baselineCertIndex : ClosedTerm ℒₒᵣ)] := by
  have aux : ∀ (e_base w_base : Nat) (_hw : w_base = PNP.CodedClockedFamily.index e_base 31 1)
      (_he : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], compileOneQuery (0 : V) = (e_base : V))
      (B : ArithmeticSemisentence 1) (FB : ArithmeticSemisentence 2)
      (_hB : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (q : V), B.Evalb ![q] ↔ bstarVal1 q = 1)
      (_hFB : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e q : V), FB.Evalb ![e, q] ↔ finiteBstarVal e q = 1)
      (hr : Peano ⊢ (“∀ e, !reservedTableDef.val e →
        (∀ q, !WordNormalization.wordDef.val q → (!B q ↔ !FB e q)) →
        ∃ c, !compileOneQueryDef.val c e ∧ ∀ x l, !WordNormalization.lengthDef.val l x →
          ((!(satFormula B) x → !(oracleRunTrace B) 2 c x ((3 * e + 31) * (l + 1))) ∧
           (¬!(satFormula B) x → !(oracleRunTrace B) 1 c x ((3 * e + 31) * (l + 1))))” : ArithmeticSentence)),
      Peano ⊢ (oracleSpecCert B)/[(↑w_base : ClosedTerm ℒₒᵣ)] := by
    intro e_base w_base hw he B FB hB hFB hr; apply complete.{0} Peano _; intro M _ _
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    have hrm := Theory.Proof.sound hr (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    have hr' : ∀ (e : M), ReservedTable e → (∀ q : M, Word q → (B.Evalb ![q] ↔ FB.Evalb ![e, q])) →
        ∃ c : M, c = compileOneQuery e ∧ ∀ x : M,
          ((satFormula B).Evalb ![x] → (oracleRunTrace B).Evalb ![2, c, x, (3 * e + 31) * (WordNormalization.length x + 1)]) ∧
          (¬(satFormula B).Evalb ![x] → (oracleRunTrace B).Evalb ![1, c, x, (3 * e + 31) * (WordNormalization.length x + 1)]) := by
      simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton,
        Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_four, numeral_eq_natCast,
        -satFormula_eval, -oracleRunTrace_eval] using hrm
    have hz0 : lh (0 : M) = 0 := PNP.ArithmeticTapeWords.hfs_length_zero
    have hres0 : ReservedTable (0 : M) :=
      ⟨sequence_zero, fun i hi => False.elim (not_lt_of_ge (Arithmetic.zero_le i) (hz0 ▸ hi))⟩
    have hag0 : ∀ q : M, Word q → (B.Evalb ![q] ↔ FB.Evalb ![0, q]) := fun q _ => by
      have hnm : ¬TableMem (0 : M) q := fun hx => hx.2.elim fun _ hi => not_lt_of_ge (Arithmetic.zero_le _) (hz0 ▸ hi.1)
      rw [hB, hFB]; unfold finiteBstarVal; by_cases hb1 : bstarVal1 q = 1 <;> simp [hb1, hnm]
    obtain ⟨c, rfl, hrun⟩ := hr' 0 hres0 hag0
    have hpck : (w_base : M) = pack (e_base : M) (31 : M) (1 : M) := by
      rw [hw]; simpa using index_natCast_eq_pack (V := M) e_base 31 1
    suffices (oracleSpecCert B).Evalb ![(w_base : M)] by
      simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb,
        Matrix.constant_eq_singleton, numeral_eq_natCast] using this
    have h0lt2 : (0 : M) < 2 := by norm_num
    have h1lt2 : (1 : M) < 2 := by norm_num
    have hspec : (oracleSpecCert B).Evalb ![pack (e_base : M) (31 : M) (1 : M)] ↔
        ∀ x : M,
          ((oracleCircuitSat B).Evalb ![x] →
            (oracleRunTrace B).Evalb ![2, (e_base : M), x, (31 : M) * (WordNormalization.length x + 1)]) ∧
          (¬(oracleCircuitSat B).Evalb ![x] →
            (oracleRunTrace B).Evalb ![1, (e_base : M), x, (31 : M) * (WordNormalization.length x + 1)]) := by
      simp [oracleSpecCert, certificate_eval, oracleRelation_eval,
        h0lt2, h1lt2, one_add_one_eq_two, clock, -oracleCircuitSat_eval, -oracleRunTrace_eval]
    rw [hpck, hspec]; intro x
    have hx := hrun x; rw [he, mul_zero, zero_add, ← oracleCircuitSat_iff_satFormula B x] at hx; exact hx
  exact aux baselineSolverCode baselineCertIndex rfl
    (fun {V} _ _ => compileOneQuery_natCast (V := V) 0) bstarDef finiteBstarDef
    (fun q => bstarDef_eval q) (fun e q => finiteBstarDef_eval e q)
    (pa_reserved_table_solves_oracle bstarDef)

theorem pa_bstar_rawPsi_baseline :
    Peano ⊢ (oracleRawPsi bstarDef)/[(↑baselineSolverCode : ClosedTerm ℒₒᵣ)] := by
  have aux : ∀ (e_base w_base : Nat) (_hw : w_base = PNP.CodedClockedFamily.index e_base 31 1)
      (B : ArithmeticSemisentence 1) (hc : Peano ⊢ (oracleSpecCert B)/[(↑w_base : ClosedTerm ℒₒᵣ)]),
      Peano ⊢ (oracleRawPsi B)/[(↑e_base : ClosedTerm ℒₒᵣ)] := by
    intro e_base w_base hw B hc; apply complete.{0} Peano _; intro M _ _
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    have hcM := Theory.Proof.sound hc (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    have hpck : (w_base : M) = pack (e_base : M) (31 : M) (1 : M) := by
      rw [hw]; simpa using index_natCast_eq_pack (V := M) e_base 31 1
    have hc_eval : (oracleSpecCert B).Evalb (M := M) ![pack (e_base : M) (31 : M) (1 : M)] := by
      rw [← hpck]
      simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb,
        Matrix.constant_eq_singleton, numeral_eq_natCast] using hcM
    suffices (oracleRawPsi B).Evalb (M := M) ![(e_base : M)] by
      simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb,
        Matrix.constant_eq_singleton, numeral_eq_natCast] using this
    simp [oracleRawPsi, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
    exact ⟨(31 : M), (1 : M), hc_eval⟩
  exact aux baselineSolverCode baselineCertIndex rfl bstarDef pa_bstar_specCert_baseline

theorem baselineSolverCode_decides_bstar (xs : Word) :
    OracleTapeMachine.evalCode baselineSolverCode bstar xs (31 * (xs.length + 1)) = some (satBool bstar xs) := by
  have hfb : finiteOracle bstar [] = bstar := by funext q; simp [finiteOracle]
  simpa [solverCode, solverCoeff, hfb, show encodeTableNat [] = 0 from rfl, baselineSolverCode] using solver_eval [] (by simp) xs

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
      (F O)/[(↑n : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  have htm := Theory.Proof.sound ht (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have hbm := Theory.Proof.sound hb (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have htm' : (∀ q : M, Word q → (O.Evalb ![q] ↔ B.Evalb ![q])) → ∀ u : M, (F O).Evalb ![u] ↔ (F B).Evalb ![u] := by
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using htm
  have hbm' : (F B).Evalb ![(ORingStructure.numeral n : M)] := by
    simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb, Matrix.constant_eq_singleton] using hbm
  suffices (∀ q : M, Word q → (O.Evalb ![q] ↔ B.Evalb ![q])) → (F O).Evalb ![(ORingStructure.numeral n : M)] by
    simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb, Matrix.constant_eq_singleton] using this
  exact fun hag => (htm' hag _).mpr hbm'

theorem pa_wordwise_eq_transfers_baseline_cert :
    Peano ⊢ counterexampleWordwiseEqBstar 🡒
      (oracleSpecCert counterexampleOracleDef)/[(↑baselineCertIndex : ClosedTerm ℒₒᵣ)] :=
  pa_transport_instance oracleSpecCert baselineCertIndex counterexampleOracleDef bstarDef
    (pa_oracleSpecCert_transport counterexampleOracleDef bstarDef) pa_bstar_specCert_baseline

theorem pa_wordwise_eq_transfers_baseline_solver :
    Peano ⊢ counterexampleWordwiseEqBstar 🡒
      (oracleRawPsi counterexampleOracleDef)/[(↑baselineSolverCode : ClosedTerm ℒₒᵣ)] :=
  pa_transport_instance oracleRawPsi baselineSolverCode counterexampleOracleDef bstarDef
    (pa_oracleRawPsi_transport counterexampleOracleDef bstarDef) pa_bstar_rawPsi_baseline

theorem pa_not_wordwise_eq_bstar [Entailment.Consistent Peano] :
    Peano ⊬ counterexampleWordwiseEqBstar := fun heq =>
  pa_counterexample_no_named_rawPsi baselineSolverCode
    (Entailment.mdp pa_wordwise_eq_transfers_baseline_solver heq)

theorem pa_not_forall_iff_bstar [Entailment.Consistent Peano] :
    Peano ⊬ ∀¹ (counterexampleOracleDef 🡘 bstarDef) := by
  intro hall; apply pa_not_wordwise_eq_bstar
  have aux : ∀ (O B : ArithmeticSemisentence 1) (h : Peano ⊢ ∀¹ (O 🡘 B)),
      Peano ⊢ (“∀ q, !WordNormalization.wordDef.val q → (!O q ↔ !B q)” : ArithmeticSentence) := by
    intro O B h; apply complete.{0} Peano _; intro M _ _
    have hm := Theory.Proof.sound h (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    simp [models_iff] at hm
    suffices ∀ q : M, Word q → (O.Evalb ![q] ↔ B.Evalb ![q]) by
      simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using this
    exact fun q _ => hm q
  exact aux counterexampleOracleDef bstarDef hall

/-- `O08` (`#73`): Under `Peano` consistency, `counterexampleOracle` is extensionally equal to
`bstar` in `Nat` (so `baselineSolverCode` solves `satBool counterexampleOracle` in linear time
`31 * (|x| + 1)` on `Nat`), `Peano` certifies `baselineSolverCode` on `bstarDef`, and `Peano`
proves internal wordwise equality would transfer that certificate — hence `Peano` cannot prove
wordwise (or full universal) equality between `counterexampleOracleDef` and `bstarDef`. -/
theorem o08_extensional_equality_separation [Entailment.Consistent Peano] :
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

end PNP.OracleCounterexample

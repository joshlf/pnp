import PNP.HFSWordTable
import PNP.ArithmeticEvaluator
import PNP.FiniteComprehension
import PNP.OracleTapeMachine

/-!
# Arithmetized Two-Tape `OracleTapeMachine` Execution

This module internalizes two-tape oracle machine execution (`OracleTapeMachine`)
inside first-order arithmetic (`𝗜𝚺₁` and `Peano`) in two complementary tiers:

1. **Single-step encoding (`ModelRepresentation`):** Encodes configurations as
   `pack q w qt` (control state `q`, work tape `w`, query tape `qt`) and gives
   `𝚺ᴬ₁`-definable functions for initial state (`initOracle`), instruction lookup
   (`lookupOracle`), non-query tape transitions (`ordinaryOracle`), query-word
   extraction (`queryWordHFS`, `cfgQueryWord`), halting observation
   (`observeOracle`, valued in `{0, 1, 2}` for `none`/`some false`/`some true`),
   branch classification (`oracleBranchMode`: `2` = oracle query, `1` = ordinary
   step, `0` = halt/invalid), and single-step transition (`stepCfgByAnswer`).
2. **Tier A — `𝗜𝚺₁` primitive recursion (`TierA`, `NatCorrespondence`):**
   Iterates `stepOracleVal` via `PR.Blueprint` for any `𝚺ᴬ₁`-definable parametric
   Boolean oracle `OVal`, simultaneously recording the configuration and HFS
   query transcript (`execOracle`, `evalOracle`, `transcriptOracle`). Proves
   exact correspondence with `OracleTapeMachine` on `Nat` (`execOracle_nat`,
   `evalOracle_nat`, `transcriptOracle_nat`) and `𝚺ᴬ₁` absoluteness
   (`evalOracle_natCast`).
3. **Tier B — Bounded HFS traces in `Peano` (`TierB`):** Defines execution
   traces `oracleTraceAt O` and output relation `oracleRunTrace O` for an
   *arbitrary* first-order oracle formula `O : ArithmeticSemisentence 1` (not
   necessarily `𝚺ᴬ₁`). Proves in `Peano` that traces are total and unique
   (`pa_oracle_trace_total_unique`), transport across wordwise-equivalent oracle
   formulas (`pa_oracle_trace_transport`), and agree with Tier A whenever `O`
   matches a `𝚺ᴬ₁` oracle function (`pa_oracle_trace_agrees_eval`,
   `pa_oracle_trace_agrees_defined`).

**Scope boundary.** This module arithmetizes the concrete two-tape machine
semantics of `OracleTapeMachine` in `𝗜𝚺₁` / `Peano`; polynomial-time circuit
closure and diagonalization are built on top of it in downstream modules.
-/
set_option maxHeartbeats 400000
namespace PNP.ArithmeticOracleCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.WordNormalization PNP.HFSWordTable

local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩
private theorem ite_iff {α : Type*} {r a b : α} {P NP : Prop} [Decidable P] (h : NP ↔ ¬P) :
    ((P ∧ r = a) ∨ (NP ∧ r = b)) ↔ r = if P then a else b := by rw [h]; by_cases hp : P <;> simp [hp]
private theorem ite2_iff {α : Type*} {r a b c : α} {P Q NP NQ : Prop} [Decidable P] [Decidable Q]
    (hp : NP ↔ ¬P) (hq : NQ ↔ ¬Q) :
    ((P ∧ r = a) ∨ (NP ∧ Q ∧ r = b) ∨ (NP ∧ NQ ∧ r = c)) ↔ r = if P then a else if Q then b else c := by
  rw [hp, hq]; by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]
private theorem ite2_disj {α : Type*} {r a b c : α} {P Q N : Prop} [Decidable P] [Decidable Q]
    (hd : P → ¬Q) (hn : N ↔ ¬P ∧ ¬Q) :
    ((P ∧ r = a) ∨ (Q ∧ r = b) ∨ (N ∧ r = c)) ↔ r = if P then a else if Q then b else c := by
  rw [hn]; by_cases hp : P; · simp [hp, hd hp]
  · by_cases hq : Q <;> simp [hp, hq]
private theorem ite_nest {α β : Type*} (f : α → β) {r c d : β} {a b : α} {P Q R : Prop}
    [Decidable P] [Decidable Q] [Decidable R] :
    ((P ∧ ((Q ∧ r = f a) ∨ (¬Q ∧ r = f b))) ∨ (¬P ∧ R ∧ r = c) ∨ (¬P ∧ ¬R ∧ r = d)) ↔
      r = if P then f (if Q then a else b) else if R then c else d := by
  by_cases hp : P
  · by_cases hq : Q <;> simp [hp, hq]
  · by_cases hr : R <;> simp [hp, hr]
private theorem comp5 {α β : Type*} (g : α → β) (a b c d e : α) :
    g ∘ ![a, b, c, d, e] = ![g a, g b, g c, g d, g e] :=
  funext fun ⟨i, hi⟩ => match i with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 _))

/-! ## Single-Step Configuration Encoding in `𝗜𝚺₁` -/

section ModelRepresentation
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Arithmetized initial two-tape configuration on encoded input word `x`:
state `0`, work tape initialized from `x`, and blank query tape `pack 0 0 0`. -/
noncomputable def initOracle (x : V) : V :=
  pack 0 (π₂ (PNP.ArithmeticEvaluator.init x)) (pack 0 0 0)

/-- `𝚺ᴬ₁` graph formula defining `initOracle`. -/
def initOracleDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “c x. ∃ s w b, !PNP.ArithmeticEvaluator.initDef s x ∧ !pi₂Def w s ∧ !packDef b 0 0 0 ∧ !packDef c 0 w b”

/-- Evaluation correctness of `initOracleDef`. -/
@[simp] theorem initOracleDef_eval (c x : V) :
    initOracleDef.val.Evalb ![c, x] ↔ c = initOracle x := by simp [initOracleDef, initOracle]
instance initOracle_defined : 𝚺ᴬ₁-Function₁[V] initOracle via initOracleDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact initOracleDef_eval _ _
instance initOracle_definable : 𝚺ᴬ₁-Function₁[V] initOracle := initOracle_defined.to_definable

/-- Arithmetized transition-table lookup for encoded program `e`, control state
`q`, work-head symbol `wH`, and query-head symbol `qH`: returns `ins + 1` when
in bounds and `0` (`none`) otherwise. -/
noncomputable def lookupOracle (e q wH qH : V) : V :=
  if q < len e ∧ wH < 3 ∧ qH < 3 ∧ 3 * wH + qH < len (nth e q) then
    nth (nth e q) (3 * wH + qH) + 1
  else 0

/-- `𝚺ᴬ₁` graph formula defining `lookupOracle`. -/
def lookupOracleDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “z e q wH qH. ∃ l r m j, !lenDef l e ∧ !nthDef r e q ∧ !lenDef m r ∧ !nthDef j r (3 * wH + qH) ∧
    ((q < l ∧ wH < 3 ∧ qH < 3 ∧ 3 * wH + qH < m ∧ z = j + 1) ∨
     (¬(q < l ∧ wH < 3 ∧ qH < 3 ∧ 3 * wH + qH < m) ∧ z = 0))”

private theorem fun_eq_vec_five {α : Type*} (v : Fin 5 → α) : v = ![v 0, v 1, v 2, v 3, v 4] :=
  funext fun ⟨i, hi⟩ => match i with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 _))

/-- Evaluation correctness of `lookupOracleDef`. -/
@[simp] theorem lookupOracleDef_eval (z e q wH qH : V) :
    lookupOracleDef.val.Evalb ![z, e, q, wH, qH] ↔ z = lookupOracle e q wH qH := by
  simp [lookupOracleDef, lookupOracle, ← and_assoc]; exact ite_iff (by simp only [not_and_or, not_lt, or_assoc])
instance lookupOracle_defined :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => lookupOracle (v 0) (v 1) (v 2) (v 3)) lookupOracleDef :=
  .mk fun v => by rw [fun_eq_vec_five v]; exact lookupOracleDef_eval _ _ _ _ _
instance lookupOracle_definable :
    𝚺ᴬ₁.DefinableFunction (fun v : Fin 4 → V => lookupOracle (v 0) (v 1) (v 2) (v 3)) :=
  lookupOracle_defined.to_definable

/-- Arithmetized non-query tape transition: opcodes `1..5` act on the work tape,
opcodes `6..10` act on the query tape (shifted by `- 5`), and all other opcodes
leave `cfg` unchanged. -/
noncomputable def ordinaryOracle (qF op cfg : V) : V :=
  if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 then
    pack qF (π₂ (PNP.ArithmeticExecution.action 0 op ⟪0, coefficient cfg⟫)) (exponent cfg)
  else if op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 then
    pack qF (coefficient cfg) (π₂ (PNP.ArithmeticExecution.action 0 (op - 5) ⟪0, exponent cfg⟫))
  else cfg

/-- `𝚺ᴬ₁` graph formula defining `ordinaryOracle`. -/
def ordinaryOracleDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “u qF op cfg. ∃ w qt sw sq op5 aw aq w' qt',
    !coefficientDef w cfg ∧ !exponentDef qt cfg ∧ !pairDef sw 0 w ∧ !pairDef sq 0 qt ∧ !subDef op5 op 5 ∧
    !PNP.ArithmeticExecution.actionDef aw 0 op sw ∧ !pi₂Def w' aw ∧
    !PNP.ArithmeticExecution.actionDef aq 0 op5 sq ∧ !pi₂Def qt' aq ∧
    (((op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5) ∧ !packDef u qF w' qt) ∨
     ((op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10) ∧ !packDef u qF w qt') ∨
     (¬(op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10) ∧ u = cfg))”

/-- Evaluation correctness of `ordinaryOracleDef`. -/
@[simp] theorem ordinaryOracleDef_eval (u qF op cfg : V) :
    ordinaryOracleDef.val.Evalb ![u, qF, op, cfg] ↔ u = ordinaryOracle qF op cfg := by
  simp [ordinaryOracleDef, ordinaryOracle, numeral_eq_natCast]
  exact ite2_disj (by rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num) (by simp only [not_or, and_assoc])
instance ordinaryOracle_defined : 𝚺ᴬ₁-Function₃[V] ordinaryOracle via ordinaryOracleDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact ordinaryOracleDef_eval _ _ _ _
instance ordinaryOracle_definable : 𝚺ᴬ₁-Function₃[V] ordinaryOracle := ordinaryOracle_defined.to_definable

/-- `PR.Blueprint` for scanning non-blank symbols (`1` → `0`, `2` → `1`) from
the encoded query-tape suffix until the first blank symbol (`0`). -/
def queryScanBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z v. !pairDef z 0 v”
  succ := .mkSigma “u z i v. ∃ s r a a1 s' r', !pi₁Def s z ∧ !pi₂Def r z ∧
    !fstIdxDef a r ∧ !subDef a1 a 1 ∧ !seqConsDef s' s a1 ∧ !sndIdxDef r' r ∧
    ((r ≠ 0 ∧ (a = 1 ∨ a = 2) ∧ !pairDef u s' r') ∨ (¬(r ≠ 0 ∧ (a = 1 ∨ a = 2)) ∧ !pairDef u s 0))”

/-- Single iteration step of the query-word scanner on pair `⟪acc, rem⟫`:
appends `head - 1` when `rem` begins with a non-blank bit (`1` or `2`), and
freezes `rem := 0` once a blank or end-of-list is reached. -/
noncomputable def queryScanStep (z : V) : V :=
  if π₂ z ≠ 0 ∧ (fstIdx (π₂ z) = 1 ∨ fstIdx (π₂ z) = 2) then
    ⟪π₁ z ⁀' (fstIdx (π₂ z) - 1), sndIdx (π₂ z)⟫
  else ⟪π₁ z, 0⟫

/-- `PR.Construction` realizing `queryScanBlueprint` in any model `V` of `𝗜𝚺₁`. -/
noncomputable def queryScanConstruction : PR.Construction V queryScanBlueprint where
  zero := fun v => ⟪0, v 0⟫
  succ := fun _ _ z => queryScanStep z
  zero_defined := .mk fun _ => by simp [queryScanBlueprint]
  succ_defined := .mk fun _ => by simp [queryScanBlueprint, queryScanStep, ← and_assoc]; exact ite_iff (by simp only [not_and_or, not_or, not_not])

/-- `t`-step iteration of `queryScanStep` starting from `⟪0, v⟫`. -/
noncomputable def queryScanIter (v t : V) : V := queryScanConstruction.result ![v] t
/-- `𝚺ᴬ₁` graph formula for `fun t v => queryScanIter v t`. -/
def queryScanIterDef : 𝚺ᴬ₁.Semisentence 3 := queryScanBlueprint.resultDef
instance queryScanIter_defined : 𝚺ᴬ₁-Function₂[V] (fun t v => queryScanIter v t) via queryScanIterDef :=
  .mk fun _ => by simp [queryScanIterDef, queryScanConstruction.result_defined_iff]; rfl
/-- Argument-swapped `𝚺ᴬ₁` graph formula for `queryScanIter v t`. -/
def queryScanIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := queryScanIterDef.rew (Rew.subst ![#0, #2, #1])
instance queryScanIter_ordered_defined : 𝚺ᴬ₁-Function₂[V] queryScanIter via queryScanIterOrderedDef :=
  .mk fun _ => by simp [queryScanIterOrderedDef]
instance queryScanIter_definable : 𝚺ᴬ₁-Function₂[V] queryScanIter := queryScanIter_ordered_defined.to_definable

/-- Extract the HFS binary query word from query-tape head symbol `qH` and right
tape `qR` by running `queryScanIter` for `qH ∷ qR` steps (an upper bound on the
list length). -/
noncomputable def queryWordHFS (qH qR : V) : V := π₁ (queryScanIter (qH ∷ qR) (qH ∷ qR))
/-- `𝚺ᴬ₁` graph formula defining `queryWordHFS`. -/
def queryWordHFSDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w qH qR. ∃ v z, !adjoinDef v qH qR ∧ !queryScanIterDef z v v ∧ !pi₁Def w z”
/-- Evaluation correctness of `queryWordHFSDef`. -/
@[simp] theorem queryWordHFSDef_eval (w qH qR : V) :
    queryWordHFSDef.val.Evalb ![w, qH, qR] ↔ w = queryWordHFS qH qR := by simp [queryWordHFSDef, queryWordHFS]
instance queryWordHFS_defined : 𝚺ᴬ₁-Function₂[V] queryWordHFS via queryWordHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact queryWordHFSDef_eval _ _ _
instance queryWordHFS_definable : 𝚺ᴬ₁-Function₂[V] queryWordHFS := queryWordHFS_defined.to_definable

/-- `queryWordHFS qH qR` is always a valid HFS binary `Word` (every entry `< 2`). -/
theorem queryWordHFS_word (qH qR : V) : Word (queryWordHFS qH qR) := by
  suffices ∀ t, Word (π₁ (queryScanIter (qH ∷ qR) t)) from this (qH ∷ qR)
  intro t; induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [queryScanIter, queryScanConstruction, word_zero]
  case succ t ih =>
    rw [show queryScanIter (qH ∷ qR) (t + 1) = queryScanStep (queryScanIter (qH ∷ qR) t) by
      simp [queryScanIter, queryScanConstruction], queryScanStep]
    split_ifs with h
    · rw [pi₁_pair]
      rcases h.2 with h1 | h2
      · rw [h1, Arithmetic.sub_self]; exact ih.append Arithmetic.two_pos
      · rw [h2, show (2 : V) - 1 = 1 by rw [← one_add_one_eq_two, add_sub_self]]; exact ih.append one_lt_two
    · simpa using ih

/-- Query word currently written on the query tape of encoded configuration `cfg`. -/
noncomputable def cfgQueryWord (cfg : V) : V :=
  queryWordHFS (coefficient (exponent cfg)) (exponent (exponent cfg))
/-- `𝚺ᴬ₁` graph formula defining `cfgQueryWord`. -/
def cfgQueryWordDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w cfg. ∃ qt qH qR, !exponentDef qt cfg ∧ !coefficientDef qH qt ∧ !exponentDef qR qt ∧ !queryWordHFSDef w qH qR”
/-- Evaluation correctness of `cfgQueryWordDef`. -/
@[simp] theorem cfgQueryWordDef_eval (w cfg : V) :
    cfgQueryWordDef.val.Evalb ![w, cfg] ↔ w = cfgQueryWord cfg := by simp [cfgQueryWordDef, cfgQueryWord]
instance cfgQueryWord_defined : 𝚺ᴬ₁-Function₁[V] cfgQueryWord via cfgQueryWordDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact cfgQueryWordDef_eval _ _
instance cfgQueryWord_definable : 𝚺ᴬ₁-Function₁[V] cfgQueryWord := cfgQueryWord_defined.to_definable
/-- `cfgQueryWord cfg` is always a valid HFS binary `Word`. -/
theorem cfgQueryWord_word (cfg : V) : Word (cfgQueryWord cfg) := queryWordHFS_word _ _

/-- Output observation of configuration `cfg` under program `e`: returns `1`
(`some false`) or `2` (`some true`) if `cfg` executes halt opcode `0` with a
non-blank work-head symbol `wH ∈ {1, 2}`, and `0` (`none`) otherwise. -/
noncomputable def observeOracle (e cfg : V) : V :=
  let wH := coefficient (coefficient cfg)
  let ins := lookupOracle e (program cfg) wH (coefficient (exponent cfg))
  if ins ≠ 0 ∧ exponent (ins - 1) = 0 ∧ (wH = 1 ∨ wH = 2) then wH else 0

/-- `𝚺ᴬ₁` graph formula defining `observeOracle`. -/
def observeOracleDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z e cfg. ∃ w qt wH qH qSt ins ins1 op,
    !coefficientDef w cfg ∧ !exponentDef qt cfg ∧ !coefficientDef wH w ∧ !coefficientDef qH qt ∧ !programDef qSt cfg ∧
    !lookupOracleDef ins e qSt wH qH ∧ !subDef ins1 ins 1 ∧ !exponentDef op ins1 ∧
    ((ins ≠ 0 ∧ op = 0 ∧ (wH = 1 ∨ wH = 2) ∧ z = wH) ∨ (¬(ins ≠ 0 ∧ op = 0 ∧ (wH = 1 ∨ wH = 2)) ∧ z = 0))”

/-- Evaluation correctness of `observeOracleDef`. -/
@[simp] theorem observeOracleDef_eval (z e cfg : V) :
    observeOracleDef.val.Evalb ![z, e, cfg] ↔ z = observeOracle e cfg := by
  simp [observeOracleDef, observeOracle, ← and_assoc]; exact ite_iff (by simp only [not_and_or, not_or, not_not, or_assoc])
instance observeOracle_defined : 𝚺ᴬ₁-Function₂[V] observeOracle via observeOracleDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact observeOracleDef_eval _ _ _
instance observeOracle_definable : 𝚺ᴬ₁-Function₂[V] observeOracle := observeOracle_defined.to_definable

/-- `observeOracle e cfg` always lies in `{0, 1, 2}`. -/
theorem observeOracle_range (e cfg : V) :
    observeOracle e cfg = 0 ∨ observeOracle e cfg = 1 ∨ observeOracle e cfg = 2 := by
  unfold observeOracle; dsimp only; split_ifs with h; exact Or.inr h.2.2; exact Or.inl rfl

/-- Strict upper bound `observeOracle e cfg < 3`. -/
theorem observeOracle_lt_three (e cfg : V) : observeOracle e cfg < 3 := by
  rcases observeOracle_range e cfg with h | h | h <;> rw [h] <;> norm_num

/-- Classify the next transition of program `e` at configuration `cfg`:
`2` for a valid oracle query (`op = 11` with both branch targets in bounds),
`1` for a valid non-query step (`op ∉ {0, 11}` with target in bounds), and `0`
for halting or out-of-bounds transitions. -/
noncomputable def oracleBranchMode (e cfg : V) : V :=
  let ins := lookupOracle e (program cfg) (coefficient (coefficient cfg)) (coefficient (exponent cfg))
  let qF := program (ins - 1); let qT := coefficient (ins - 1); let op := exponent (ins - 1)
  if ins ≠ 0 ∧ op = 11 ∧ qF < len e ∧ qT < len e then 2
  else if ins ≠ 0 ∧ op ≠ 0 ∧ op ≠ 11 ∧ qF < len e then 1 else 0

/-- `𝚺ᴬ₁` graph formula defining `oracleBranchMode`. -/
def oracleBranchModeDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “m e cfg. ∃ w qt wH qH qSt ins l ins1 qF qT op,
    !coefficientDef w cfg ∧ !exponentDef qt cfg ∧ !coefficientDef wH w ∧ !coefficientDef qH qt ∧ !programDef qSt cfg ∧
    !lookupOracleDef ins e qSt wH qH ∧ !lenDef l e ∧ !subDef ins1 ins 1 ∧
    !programDef qF ins1 ∧ !coefficientDef qT ins1 ∧ !exponentDef op ins1 ∧
    ((ins ≠ 0 ∧ op = 11 ∧ qF < l ∧ qT < l ∧ m = 2) ∨
     (¬(ins ≠ 0 ∧ op = 11 ∧ qF < l ∧ qT < l) ∧ ins ≠ 0 ∧ op ≠ 0 ∧ op ≠ 11 ∧ qF < l ∧ m = 1) ∨
     (¬(ins ≠ 0 ∧ op = 11 ∧ qF < l ∧ qT < l) ∧ ¬(ins ≠ 0 ∧ op ≠ 0 ∧ op ≠ 11 ∧ qF < l) ∧ m = 0))”

/-- Evaluation correctness of `oracleBranchModeDef`. -/
@[simp] theorem oracleBranchModeDef_eval (m e cfg : V) :
    oracleBranchModeDef.val.Evalb ![m, e, cfg] ↔ m = oracleBranchMode e cfg := by
  simp [oracleBranchModeDef, oracleBranchMode, numeral_eq_natCast]
  have h1 {A B C D E : Prop} : (A ∧ B ∧ C ∧ D ∧ E) = ((A ∧ B ∧ C ∧ D) ∧ E) := propext (by simp only [and_assoc])
  simp only [h1]
  exact ite2_iff (by simp only [not_and_or, not_lt, not_not]) (by simp only [not_and_or, not_lt, not_not])
instance oracleBranchMode_defined : 𝚺ᴬ₁-Function₂[V] oracleBranchMode via oracleBranchModeDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact oracleBranchModeDef_eval _ _ _
instance oracleBranchMode_definable : 𝚺ᴬ₁-Function₂[V] oracleBranchMode := oracleBranchMode_defined.to_definable

/-- Single-step configuration transition given oracle answer bit `ans` (`1` =
`true`, anything else = `false`): branches on `ans` when `oracleBranchMode = 2`,
runs `ordinaryOracle` when `oracleBranchMode = 1`, and stays fixed when `0`. -/
noncomputable def stepCfgByAnswer (e cfg ans : V) : V :=
  let w := coefficient cfg; let qt := exponent cfg
  let ins := lookupOracle e (program cfg) (coefficient w) (coefficient qt)
  let m := oracleBranchMode e cfg
  if m = 2 then pack (if ans = 1 then coefficient (ins - 1) else program (ins - 1)) w qt
  else if m = 1 then ordinaryOracle (program (ins - 1)) (exponent (ins - 1)) cfg else cfg

/-- `𝚺ᴬ₁` graph formula defining `stepCfgByAnswer`. -/
def stepCfgByAnswerDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “cfg' e cfg ans. ∃ w qt wH qH qSt ins ins1 qF qT op m ord cT cF,
    !coefficientDef w cfg ∧ !exponentDef qt cfg ∧ !coefficientDef wH w ∧ !coefficientDef qH qt ∧ !programDef qSt cfg ∧
    !lookupOracleDef ins e qSt wH qH ∧ !subDef ins1 ins 1 ∧
    !programDef qF ins1 ∧ !coefficientDef qT ins1 ∧ !exponentDef op ins1 ∧
    !oracleBranchModeDef m e cfg ∧ !ordinaryOracleDef ord qF op cfg ∧ !packDef cT qT w qt ∧ !packDef cF qF w qt ∧
    ((m = 2 ∧ ((ans = 1 ∧ cfg' = cT) ∨ (ans ≠ 1 ∧ cfg' = cF))) ∨
     (m ≠ 2 ∧ m = 1 ∧ cfg' = ord) ∨ (m ≠ 2 ∧ m ≠ 1 ∧ cfg' = cfg))”

/-- Evaluation correctness of `stepCfgByAnswerDef`. -/
@[simp] theorem stepCfgByAnswerDef_eval (cfg' e cfg ans : V) :
    stepCfgByAnswerDef.val.Evalb ![cfg', e, cfg, ans] ↔ cfg' = stepCfgByAnswer e cfg ans := by
  simp [stepCfgByAnswerDef, stepCfgByAnswer]
  exact ite_nest (fun q => pack q (coefficient cfg) (exponent cfg))
instance stepCfgByAnswer_defined : 𝚺ᴬ₁-Function₃[V] stepCfgByAnswer via stepCfgByAnswerDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact stepCfgByAnswerDef_eval _ _ _ _
instance stepCfgByAnswer_definable : 𝚺ᴬ₁-Function₃[V] stepCfgByAnswer := stepCfgByAnswer_defined.to_definable

/-- Non-query steps ignore the oracle answer argument `ans`. -/
theorem stepCfgByAnswer_nonquery {e cfg a b : V} (hm : oracleBranchMode e cfg ≠ 2) :
    stepCfgByAnswer e cfg a = stepCfgByAnswer e cfg b := by simp [stepCfgByAnswer, hm]

/-- `stepCfgByAnswer` depends on `ans` only through whether `ans = 1`. -/
theorem stepCfgByAnswer_bool {e cfg a b : V} (h : a = 1 ↔ b = 1) :
    stepCfgByAnswer e cfg a = stepCfgByAnswer e cfg b := by simp only [stepCfgByAnswer, propext h]

end ModelRepresentation

/-! ## Tier A: `𝗜𝚺₁` Primitive-Recursive Execution for `𝚺ᴬ₁` Functional Oracles -/

section TierA
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `PR.Blueprint` iterating `(cfg, transcript)` for a `𝚺ᴬ₁`-defined parametric
oracle `OValDef`: appends the current query word to the HFS transcript whenever
`oracleBranchMode = 2`. -/
def execOracleBlueprint (OValDef : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 3 where
  zero := .mkSigma “z e x param. ∃ c, !initOracleDef c x ∧ !pairDef z c 0”
  succ := .mkSigma “u z i e x param. ∃ cfg tr m q b cfg' tr',
    !pi₁Def cfg z ∧ !pi₂Def tr z ∧ !oracleBranchModeDef m e cfg ∧ !cfgQueryWordDef q cfg ∧
    !OValDef b param q ∧ !stepCfgByAnswerDef cfg' e cfg b ∧ !seqConsDef tr' tr q ∧
    ((m = 2 ∧ !pairDef u cfg' tr') ∨ (m ≠ 2 ∧ !pairDef u cfg' tr))”

/-- Single combined configuration-and-transcript step for oracle function
`OVal param`. -/
noncomputable def stepOracleVal (OVal : V → V → V) (param e z : V) : V :=
  let cfg := π₁ z; let tr := π₂ z; let q := cfgQueryWord cfg
  let cfg' := stepCfgByAnswer e cfg (OVal param q)
  if oracleBranchMode e cfg = 2 then ⟪cfg', tr ⁀' q⟫ else ⟪cfg', tr⟫

/-- `PR.Construction` realizing `execOracleBlueprint OValDef` in `V`. -/
noncomputable def execOracleConstruction (OVal : V → V → V) (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) : PR.Construction V (execOracleBlueprint OValDef) where
  zero := fun v => ⟪initOracle (v 1), 0⟫
  succ := fun v _ z => stepOracleVal OVal (v 2) (v 0) z
  zero_defined := .mk fun _ => by simp [execOracleBlueprint]
  succ_defined := .mk fun _ => by simp [execOracleBlueprint, stepOracleVal, hO.iff]; exact ite_iff Iff.rfl

/-- Paired `(finalConfig, queryTranscript)` after running program `e` on input
`x` for `t` steps relative to `OVal param`. -/
noncomputable def execOracle (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x t : V) : V :=
  (execOracleConstruction OVal OValDef hO).result ![e, x, param] t

/-- Observed output tag (`0`/`1`/`2`) after `t` steps of `execOracle`. -/
noncomputable def evalOracle (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x t : V) : V :=
  observeOracle e (π₁ (execOracle OVal hO param e x t))

/-- Recorded HFS query transcript after `t` steps of `execOracle`. -/
noncomputable def transcriptOracle (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x t : V) : V :=
  π₂ (execOracle OVal hO param e x t)

/-- `𝚺ᴬ₁` graph formula defining `evalOracle`. -/
def evalOracleDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “z param e x t. ∃ r c, !(execOracleBlueprint OValDef).resultDef r t e x param ∧ !pi₁Def c r ∧ !observeOracleDef z e c”

/-- `𝚺ᴬ₁` graph formula defining `transcriptOracle`. -/
def transcriptOracleDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “tr param e x t. ∃ r, !(execOracleBlueprint OValDef).resultDef r t e x param ∧ !pi₂Def tr r”

/-- Evaluation correctness of `evalOracleDef`. -/
@[simp] theorem evalOracleDef_eval (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (z param e x t : V) :
    (evalOracleDef OValDef).val.Evalb ![z, param, e, x, t] ↔ z = evalOracle OVal hO param e x t := by
  simp [evalOracleDef, evalOracle, execOracle,
    (execOracleConstruction OVal OValDef hO).result_defined_iff, Matrix.fun_eq_vec_three]

/-- Evaluation correctness of `transcriptOracleDef`. -/
@[simp] theorem transcriptOracleDef_eval (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (tr param e x t : V) :
    (transcriptOracleDef OValDef).val.Evalb ![tr, param, e, x, t] ↔ tr = transcriptOracle OVal hO param e x t := by
  simp [transcriptOracleDef, transcriptOracle, execOracle,
    (execOracleConstruction OVal OValDef hO).result_defined_iff, Matrix.fun_eq_vec_three]

/-- `DefinedFunction` witness bundling `evalOracle` with `evalOracleDef`. -/
theorem evalOracle_defined (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => evalOracle OVal hO (v 0) (v 1) (v 2) (v 3)) (evalOracleDef OValDef) :=
  .mk fun v => by rw [fun_eq_vec_five v]; exact evalOracleDef_eval OVal hO _ _ _ _ _

instance execOracle_step_definable (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e x : V) :
    𝚺ᴬ₁-Function₁[V] (execOracle OVal hO param e x) :=
  ((execOracleConstruction OVal OValDef hO).result_defined.to_definable.retractiont
    ![#0, #1, &e, &x, &param]).of_iff fun _ => by simp [execOracle, Matrix.fun_eq_vec_three]

end TierA

/-! ## Standard-Model Correspondence (`Nat`) -/

section NatCorrespondence
open PNP.OracleTapeMachine

@[simp] private theorem sub_nat_eq (a b : Nat) :
    @HSub.hSub Nat Nat Nat (@instHSub Nat instSub_foundation) a b =
      @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) a b :=
  ((Arithmetic.sub_eq_iff (V := Nat)).mpr
    ⟨fun h => (Nat.add_sub_of_le (by rcases h with rfl | hgt <;> omega)).symm,
     fun h => Nat.sub_eq_zero_of_le (Nat.le_of_lt h)⟩).symm

private theorem enc_some_ins (qF qT op : Nat) :
    encode (some (qF, qT, op) : Option Instruction) = (pack qF qT op : Nat) + 1 := by
  simp [pack, nat_pair_eq, Encodable.encode_prod_val]

/-- Round-trip encoding law for `OracleTapeMachine.decodeProgram`. -/
theorem encode_decodeProgram_oracle (e : Nat) : encode (OracleTapeMachine.decodeProgram e) = e := by
  simp [OracleTapeMachine.decodeProgram, Denumerable.decode_eq_ofNat]

private theorem fstIdx_encode_symbols (xs : List Symbol) : fstIdx (encode xs : Nat) = encode (xs.head?.getD none) := by
  cases xs <;> simp [fstIdx, pi_one_nat]

private theorem sndIdx_encode_symbols (xs : List Symbol) : sndIdx (encode xs : Nat) = encode xs.tail := by
  cases xs <;> simp [sndIdx, pi_two_nat]

/-- `pack` on the three encoded components of a `Tape` reproduces `encode t`. -/
@[simp] theorem pack_encode_tape (t : Tape) :
    (pack (encode t.1) (encode t.2.1) (encode t.2.2) : Nat) = encode t := by
  rcases t with ⟨l, h, r⟩; simp [pack, nat_pair_eq, Encodable.encode_prod_val]

/-- `pack` on `(q, encode w, encode qt)` reproduces `encode (q, (w, qt))`. -/
@[simp] theorem pack_encode_config (q : Nat) (w qt : Tape) :
    (pack q (encode w) (encode qt) : Nat) = encode ((q, (w, qt)) : Config) := by
  simp [pack, nat_pair_eq, Encodable.encode_prod_val]

/-- Extracting the `program` slot from an encoded `Config` yields its state `s.1`. -/
@[simp] theorem program_encode_config (s : Config) : (program (encode s) : Nat) = s.1 := by
  rcases s with ⟨q, w, qt⟩; rw [← pack_encode_config]; exact program_pack _ _ _
/-- Extracting the `coefficient` slot from an encoded `Config` yields the encoded work tape. -/
@[simp] theorem coefficient_encode_config (s : Config) : (coefficient (encode s) : Nat) = encode s.2.1 := by
  rcases s with ⟨q, w, qt⟩; rw [← pack_encode_config]; exact coefficient_pack _ _ _
/-- Extracting the `exponent` slot from an encoded `Config` yields the encoded query tape. -/
@[simp] theorem exponent_encode_config (s : Config) : (exponent (encode s) : Nat) = encode s.2.2 := by
  rcases s with ⟨q, w, qt⟩; rw [← pack_encode_config]; exact exponent_pack _ _ _
/-- Extracting the `coefficient` slot from an encoded `Tape` yields the encoded head symbol. -/
@[simp] theorem coefficient_encode_tape (t : Tape) : (coefficient (encode t) : Nat) = encode t.2.1 := by
  rcases t with ⟨l, h, r⟩; rw [← pack_encode_tape]; exact coefficient_pack _ _ _
/-- Extracting the `exponent` slot from an encoded `Tape` yields the encoded right tape. -/
@[simp] theorem exponent_encode_tape (t : Tape) : (exponent (encode t) : Nat) = encode t.2.2 := by
  rcases t with ⟨l, h, r⟩; rw [← pack_encode_tape]; exact exponent_pack _ _ _

/-- `initOracle` on `encodeWordNat xs` equals the encoding of `OracleTapeMachine.initial xs`. -/
theorem initOracle_encodeWordNat (xs : List Bool) :
    (initOracle (encodeWordNat xs : Nat) : Nat) = encode (OracleTapeMachine.initial xs) := by
  have hblank : (pack 0 0 0 : Nat) = encode OracleTapeMachine.blank := pack_encode_tape OracleTapeMachine.blank
  have hwork : (π₂ (PNP.ArithmeticEvaluator.init (encodeWordNat xs : Nat)) : Nat) =
      encode (PNP.BinaryMachine.initial xs).2 := by
    simp only [encodeWordNat_eq, PNP.ArithmeticEvaluator.init, PNP.ArithmeticExecution.state,
      pi₂_pair, PNP.ArithmeticInput.input_encodeWord, fstIdx_encode_symbols, sndIdx_encode_symbols,
      PNP.BinaryMachine.initial]
    simpa [pack] using pack_encode_tape ([], (xs.map some).head?.getD none, (xs.map some).tail)
  rw [initOracle, hblank, hwork, pack_encode_config]; rfl

/-- `lookupOracle` on an encoded program `p` matches `encode (OracleTapeMachine.lookup p s)`. -/
theorem lookupOracle_encode (p : Program) (s : Config) :
    (lookupOracle (encode p) s.1 (encode s.2.1.2.1) (encode s.2.2.2.1) : Nat) =
      encode (OracleTapeMachine.lookup p s) := by
  have hw : encode s.2.1.2.1 < 3 := by cases s.2.1.2.1 with | none => decide | some b => cases b <;> decide
  have hq : encode s.2.2.2.1 < 3 := by cases s.2.2.2.1 with | none => decide | some b => cases b <;> decide
  simp only [lookupOracle, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
  by_cases hs : s.1 < p.length
  · have hr := nth_encode_list p s.1 hs
    by_cases hi : 3 * encode s.2.1.2.1 + encode s.2.2.2.1 < (p[s.1]).length
    · have hn := nth_encode_list (p[s.1]) (3 * encode s.2.1.2.1 + encode s.2.2.2.1) hi
      simp [len_encode_list, hs, hw, hq, hr, hi, hn, OracleTapeMachine.lookup]
    · simp [len_encode_list, hs, hw, hq, hr, hi, OracleTapeMachine.lookup]
  · simp [len_encode_list, hs, OracleTapeMachine.lookup]

/-- Specialization of `lookupOracle_encode` to `OracleTapeMachine.decodeProgram e`. -/
theorem lookupOracle_decodeProgram (e : Nat) (s : Config) :
    (lookupOracle e s.1 (encode s.2.1.2.1) (encode s.2.2.2.1) : Nat) =
      encode (OracleTapeMachine.lookup (OracleTapeMachine.decodeProgram e) s) := by
  simpa only [encode_decodeProgram_oracle] using lookupOracle_encode (OracleTapeMachine.decodeProgram e) s

private theorem tapeAction_encode (op : Nat) (t : Tape) :
    (π₂ (PNP.ArithmeticExecution.action 0 op ⟪0, encode t⟫) : Nat) =
      encode ((PNP.BinaryMachine.action op t).getD t) := by
  rcases t with ⟨l, h, r⟩
  have hst : (⟪0, encode (l, h, r)⟫ : Nat) = PNP.ArithmeticExecution.state 0 (encode l) (encode h) (encode r) := by
    simp [PNP.ArithmeticExecution.state, nat_pair_eq, Encodable.encode_prod_val]
  rw [hst]
  simp only [PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state_left,
    PNP.ArithmeticExecution.state_head, PNP.ArithmeticExecution.state_right,
    fstIdx_encode_symbols, sndIdx_encode_symbols, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
  match op with
  | 1 | 2 => simp [PNP.BinaryMachine.action, PNP.BinaryMachine.left, PNP.BinaryMachine.right, PNP.ArithmeticExecution.state, ← ArithmeticMachine.encode_list_cons, nat_pair_eq, pi_two_nat, Encodable.encode_prod_val]
  | 0 | 3 | 4 | 5 | _ + 6 => simp [PNP.BinaryMachine.action, PNP.BinaryMachine.write, PNP.ArithmeticExecution.state, nat_pair_eq, pi_two_nat, Encodable.encode_prod_val]

/-- `ordinaryOracle` on `encode s` matches `OracleTapeMachine.ordinary op s.2`
(falling back to `s` on invalid opcodes). -/
theorem ordinaryOracle_encode (qF op : Nat) (s : Config) :
    (ordinaryOracle qF op (encode s) : Nat) =
      encode (((OracleTapeMachine.ordinary op s.2).map (qF, ·)).getD s) := by
  simp only [ordinaryOracle, coefficient_encode_config, exponent_encode_config,
    OfNat.ofNat, Zero.zero, One.one, natCast_nat, sub_nat_eq]
  match op with
  | 1 | 2 | 3 | 4 | 5 =>
      simp [ordinary, PNP.BinaryMachine.action, tapeAction_encode]
  | 6 | 7 | 8 | 9 | 10 =>
      simp [ordinary, PNP.BinaryMachine.action, tapeAction_encode]
  | 0 => simp [ordinary, PNP.BinaryMachine.action]
  | k + 11 =>
      simp only [show ¬(k + 11 = 1 ∨ k + 11 = 2 ∨ k + 11 = 3 ∨ k + 11 = 4 ∨ k + 11 = 5) by omega,
        show ¬(k + 11 = 6 ∨ k + 11 = 7 ∨ k + 11 = 8 ∨ k + 11 = 9 ∨ k + 11 = 10) by omega, ↓reduceIte]
      simp [ordinary, show ¬(k + 11 ≤ 5) by omega, show k + 11 - 5 = k + 6 by omega, PNP.BinaryMachine.action]

private theorem encode_symbols_length_le (xs : List Symbol) : xs.length ≤ encode xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [ArithmeticMachine.encode_list_cons, adjoin_def, nat_pair_eq]
      have := Nat.right_le_pair (encode a) (encode xs); simp only [List.length_cons]; omega

/-- `queryWordHFS` on an encoded `Tape` reproduces `encodeWordNat (OracleTapeMachine.queryWord t)`. -/
theorem queryWordHFS_encode (t : Tape) :
    (queryWordHFS (encode t.2.1) (encode t.2.2) : Nat) = encodeWordNat (OracleTapeMachine.queryWord t) := by
  have hiter : ∀ (v k : Nat), queryScanIter (V := Nat) v k = (queryScanStep (V := Nat))^[k] ⟪0, v⟫ := by
    intro v k; induction k with
    | zero => simp [queryScanIter, queryScanConstruction]
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        simpa [queryScanIter, queryScanConstruction] using congrArg (queryScanStep (V := Nat)) ih
  have hzero : ∀ (k s : Nat), (queryScanStep (V := Nat))^[k] ⟪s, 0⟫ = ⟪s, 0⟫ := by
    intro k s; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, queryScanStep]; simpa using ih
  have hread : ∀ (xs : List Symbol) (s k : Nat), xs.length ≤ k →
      (π₁ ((queryScanStep (V := Nat))^[k] ⟪s, encode xs⟫) : Nat) = encodeFrom (V := Nat) s (OracleTapeMachine.readQuery xs) := by
    intro xs; induction xs with
    | nil => intro s k _; simp [hzero, OracleTapeMachine.readQuery]
    | cons a xs ih =>
        intro s k hk; cases k with
        | zero => simp at hk
        | succ k =>
            rw [Function.iterate_succ_apply, ArithmeticMachine.encode_list_cons]
            cases a with
            | none =>
                rw [show queryScanStep (V := Nat) ⟪s, encode (none : Symbol) ∷ encode xs⟫ = ⟪s, 0⟫ by simp [queryScanStep], hzero]
                simp [OracleTapeMachine.readQuery]
            | some b =>
                rw [show queryScanStep (V := Nat) ⟪s, encode (some b : Symbol) ∷ encode xs⟫ =
                  ⟪s ⁀' (if b then 1 else 0), encode xs⟫ by cases b <;> simp [queryScanStep]]
                exact ih (s ⁀' if b then 1 else 0) k (by simpa using hk)
  rw [queryWordHFS, (ArithmeticMachine.encode_list_cons t.2.1 t.2.2).symm, hiter,
    hread (t.2.1 :: t.2.2) 0 _ (encode_symbols_length_le _), encodeWordNat_eq, encodeWord, OracleTapeMachine.queryWord]

/-- `cfgQueryWord (encode s)` equals `encodeWordNat (OracleTapeMachine.queryWord s.2.2)`. -/
theorem cfgQueryWord_encode (s : Config) :
    (cfgQueryWord (encode s) : Nat) = encodeWordNat (OracleTapeMachine.queryWord s.2.2) := by
  simp [cfgQueryWord, queryWordHFS_encode]

/-- `observeOracle e (encode s)` matches `outputTag` of `OracleTapeMachine`'s
halting output on `decodeProgram e` and `s`. -/
theorem observeOracle_decodeProgram (e : Nat) (s : Config) :
    (observeOracle e (encode s) : Nat) =
      outputTag (OracleFuel.output (OracleTapeMachine.machine (OracleTapeMachine.decodeProgram e)) s) := by
  simp only [observeOracle, program_encode_config, coefficient_encode_config, exponent_encode_config,
    coefficient_encode_tape, lookupOracle_decodeProgram]
  unfold OracleFuel.output OracleTapeMachine.machine
  cases hl : OracleTapeMachine.lookup (OracleTapeMachine.decodeProgram e) s with
  | none => simp [outputTag]
  | some ins =>
      rcases ins with ⟨qF, qT, op⟩
      rw [enc_some_ins, sub_nat_eq]
      simp only [OfNat.ofNat, Zero.zero, One.one, natCast_nat, Nat.add_one_ne_zero, Nat.add_sub_cancel, exponent_pack, ne_eq, not_false_eq_true, true_and]
      by_cases hop : op = 0
      · subst hop; cases s.2.1.2.1 with | none => simp [outputTag] | some b => cases b <;> simp [outputTag]
      · simp only [hop, false_and, ↓reduceIte]; split_ifs <;> try simp [outputTag]
        cases ordinary op s.2 <;> simp

private theorem stepOracleVal_encode (OVal : Nat → Nat → Nat) (param e : Nat) (A : List Bool → Bool)
    (hA : ∀ q : List Bool, OVal param (encodeWordNat q) = if A q then 1 else 0)
    (s : Config) (qs : List (List Bool)) :
    stepOracleVal OVal param e (⟪encode s, encodeTableNat qs⟫ : Nat) =
      match OracleTapeMachine.machine (OracleTapeMachine.decodeProgram e) s with
      | .halt _ => ⟪encode s, encodeTableNat qs⟫
      | .step d => ⟪encode d, encodeTableNat qs⟫
      | .query q next => ⟪encode (next (A q)), encodeTableNat (qs ++ [q])⟫ := by
  set p := OracleTapeMachine.decodeProgram e
  have hlen : (len (e : Nat) : Nat) = p.length := by
    simpa [p, encode_decodeProgram_oracle] using ArithmeticMachine.len_encode_list p
  simp only [stepOracleVal, stepCfgByAnswer, oracleBranchMode, pi₁_pair, pi₂_pair,
    program_encode_config, coefficient_encode_config, exponent_encode_config,
    coefficient_encode_tape, lookupOracle_decodeProgram, hlen]
  unfold OracleTapeMachine.machine
  cases hl : OracleTapeMachine.lookup p s with
  | none => simp
  | some ins =>
      rcases ins with ⟨qF, qT, op⟩
      rw [enc_some_ins]
      simp only [sub_nat_eq, OfNat.ofNat, Zero.zero, One.one, natCast_nat]
      simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, program_pack, coefficient_pack,
        exponent_pack, ne_eq, not_false_eq_true, true_and]
      by_cases hop0 : op = 0
      · subst hop0; simp
      · simp only [hop0, not_false_eq_true, true_and, ↓reduceIte]
        by_cases hop11 : op = 11
        · subst hop11
          by_cases hv : qF < p.length ∧ qT < p.length
          · simp only [hv, and_self, ↓reduceIte, cfgQueryWord_encode, hA, encodeTableNat_snoc]
            rcases s with ⟨_, w, qt⟩; cases A (OracleTapeMachine.queryWord qt) <;> simp [pack_encode_config]
          · simp [hv]
        · simp only [hop11, false_and, not_false_eq_true, true_and, ↓reduceIte]
          by_cases hv : qF < p.length
          · simp only [hv, ↓reduceIte, ordinaryOracle_encode]; cases OracleTapeMachine.ordinary op s.2 <;> simp
          · simp [hv]

/-- Standard-model simulation theorem for `execOracle`: when `OVal param` agrees
with oracle `A` on encoded words, `t` iterations of `execOracle` match
`OracleTapeMachine.run` paired with `encodeTableNat (transcriptCode e A xs t)`. -/
theorem execOracle_nat (OVal : Nat → Nat → Nat) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂ OVal via OValDef) (param e : Nat) (A : List Bool → Bool)
    (hA : ∀ q : List Bool, OVal param (encodeWordNat q) = if A q then 1 else 0)
    (xs : List Bool) (t : Nat) :
    execOracle OVal hO param e (encodeWordNat xs) t =
      (⟪encode (OracleTapeMachine.run (OracleTapeMachine.decodeProgram e) A t (OracleTapeMachine.initial xs)),
        encodeTableNat (OracleTapeMachine.transcriptCode e A xs t)⟫ : Nat) := by
  have hiter : ∀ k, execOracle OVal hO param e (encodeWordNat xs) k =
      (stepOracleVal OVal param e)^[k] ⟪initOracle (encodeWordNat xs), 0⟫ := by
    intro k; induction k with
    | zero => simp [execOracle, execOracleConstruction]
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        simpa [execOracle, execOracleConstruction] using congrArg (stepOracleVal OVal param e) ih
  set p := decodeProgram e
  suffices ∀ k (s : Config) (qs : List (List Bool)),
      (stepOracleVal OVal param e)^[k] ⟪encode s, encodeTableNat qs⟫ =
        ⟪encode (run p A k s), encodeTableNat (qs ++ transcript p A k s)⟫ by
    rw [hiter, initOracle_encodeWordNat]; simpa [transcriptCode] using this t (initial xs) []
  intro k; induction k with
  | zero => intro s qs; simp [run, transcript]
  | succ k ih =>
      intro s qs; rw [Function.iterate_succ_apply, stepOracleVal_encode OVal param e A hA s qs]
      cases hm : machine p s with
      | halt b =>
          have h1 : run p A k s = s := by cases k <;> simp [run, hm]
          have h2 : transcript p A k s = [] := by cases k <;> simp [transcript, hm]
          simpa [run, transcript, hm, h1, h2] using ih s qs
      | step d => simpa [run, transcript, hm] using ih d qs
      | query q next => simpa [run, transcript, hm, List.append_assoc] using ih (next (A q)) (qs ++ [q])

/-- Standard-model output correspondence: `evalOracle` returns `0`/`1`/`2`
matching `OracleTapeMachine.evalCode e A xs t` (`none`/`some false`/`some true`). -/
theorem evalOracle_nat (OVal : Nat → Nat → Nat) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂ OVal via OValDef) (param e : Nat) (A : List Bool → Bool)
    (hA : ∀ q : List Bool, OVal param (encodeWordNat q) = if A q then 1 else 0)
    (xs : List Bool) (t : Nat) :
    evalOracle OVal hO param e (encodeWordNat xs) t =
      match OracleTapeMachine.evalCode e A xs t with
      | none => 0 | some false => 1 | some true => 2 := by
  rw [evalOracle, execOracle_nat OVal hO param e A hA xs t, pi₁_pair, observeOracle_decodeProgram]
  simp only [OracleTapeMachine.evalCode, OracleTapeMachine.evaluate]
  cases OracleFuel.output (OracleTapeMachine.machine (OracleTapeMachine.decodeProgram e))
    (OracleTapeMachine.run (OracleTapeMachine.decodeProgram e) A t (OracleTapeMachine.initial xs)) with
  | none => rfl | some b => cases b <;> rfl

/-- Standard-model transcript correspondence: `transcriptOracle` equals
`encodeTableNat (OracleTapeMachine.transcriptCode e A xs t)`. -/
theorem transcriptOracle_nat (OVal : Nat → Nat → Nat) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂ OVal via OValDef) (param e : Nat) (A : List Bool → Bool)
    (hA : ∀ q : List Bool, OVal param (encodeWordNat q) = if A q then 1 else 0)
    (xs : List Bool) (t : Nat) :
    transcriptOracle OVal hO param e (encodeWordNat xs) t =
      encodeTableNat (OracleTapeMachine.transcriptCode e A xs t) := by
  rw [transcriptOracle, execOracle_nat OVal hO param e A hA xs t, pi₂_pair]

/-- `𝚺ᴬ₁` absoluteness of `evalOracle` on standard numeral arguments `(param, e, x, t)`
between `Nat` and any model `V` of `𝗜𝚺₁`. -/
theorem evalOracle_natCast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (OValNat : Nat → Nat → Nat) (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hONat : 𝚺ᴬ₁-Function₂ OValNat via OValDef) (hOV : 𝚺ᴬ₁-Function₂ OVal via OValDef) (param e x t : Nat) :
    evalOracle OVal hOV (param : V) (e : V) (x : V) (t : V) = ((evalOracle OValNat hONat param e x t : Nat) : V) := by
  simpa using (DefinedFunction.shigmaOne_absolute_func V
    (evalOracle_defined OValNat hONat) (evalOracle_defined OVal hOV) ![param, e, x, t]).symm

end NatCorrespondence

/-! ## Tier B: Bounded HFS Execution Traces for Arbitrary Oracle Formulas in `Peano` -/

section TierB

/-- First-order single-step transition relation `stepRelDef O e cfg cfg'`
parameterized by an arbitrary oracle formula `O : ArithmeticSemisentence 1`. -/
def stepRelDef (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 3 :=
  “e cfg cfg'. ∃ m q, !oracleBranchModeDef.val m e cfg ∧ !cfgQueryWordDef.val q cfg ∧
    ((m = 2 ∧ ((!O q ∧ !stepCfgByAnswerDef.val cfg' e cfg 1) ∨ (¬!O q ∧ !stepCfgByAnswerDef.val cfg' e cfg 0))) ∨
     (m ≠ 2 ∧ !stepCfgByAnswerDef.val cfg' e cfg 0))”

/-- First-order predicate asserting that `tr` is a valid `(t + 1)`-element HFS
sequence of configurations starting at `initOracle x` and advancing by
`stepRelDef O e` at every step `s < t`. -/
def oracleTraceAt (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  “t e x tr. :Seq tr ∧ !lhDef.val (t + 1) tr ∧ (∃ c₀, !znthDef.val c₀ tr 0 ∧ !initOracleDef.val c₀ x) ∧
    ∀ s < t, ∃ c₁ c₂, !znthDef.val c₁ tr s ∧ !znthDef.val c₂ tr (s + 1) ∧ !(stepRelDef O) e c₁ c₂”

/-- First-order output relation `oracleRunTrace O z e x t`: asserts `z < 3` and
that some valid `t`-step trace relative to `O` ends with observed output `z`. -/
def oracleRunTrace (O : ArithmeticSemisentence 1) : ArithmeticSemisentence 4 :=
  “z e x t. z < 3 ∧ ∃ tr, !(oracleTraceAt O) t e x tr ∧ ∃ cf, !znthDef.val cf tr t ∧ !observeOracleDef.val z e cf”

section TierBModel
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open scoped Classical in
/-- Semantic single-step function in model `V` corresponding to `stepRelDef O`. -/
noncomputable def stepCfgProp (O : ArithmeticSemisentence 1) (e cfg : V) : V :=
  stepCfgByAnswer e cfg (if O.Evalb ![cfgQueryWord cfg] then 1 else 0)

/-- Evaluation correctness of `stepRelDef O` in any model of `𝗜𝚺₁`. -/
@[simp] theorem stepRelDef_eval (O : ArithmeticSemisentence 1) (e cfg cfg' : V) :
    (stepRelDef O).Evalb ![e, cfg, cfg'] ↔ cfg' = stepCfgProp O e cfg := by
  classical
  simp [stepRelDef, stepCfgProp, Semiformula.eval_substs, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four]
  by_cases hm : oracleBranchMode e cfg = 2
  · by_cases ho : O.Evalb ![cfgQueryWord cfg] <;> simp [hm, ho]
  · simp [hm, stepCfgByAnswer_nonquery hm (b := 0)]

/-- Model-level trace predicate corresponding to `oracleTraceAt O`. -/
def IsOracleTrace (O : ArithmeticSemisentence 1) (e x t tr : V) : Prop :=
  Seq tr ∧ lh tr = t + 1 ∧ znth tr 0 = initOracle x ∧ ∀ s < t, znth tr (s + 1) = stepCfgProp O e (znth tr s)

/-- Evaluation correctness of `oracleTraceAt O`. -/
@[simp] theorem oracleTraceAt_eval (O : ArithmeticSemisentence 1) (t e x tr : V) :
    (oracleTraceAt O).Evalb ![t, e, x, tr] ↔ IsOracleTrace O e x t tr := by
  simp [oracleTraceAt, IsOracleTrace, Semiformula.eval_substs, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, eq_comm]

/-- Evaluation correctness of `oracleRunTrace O`. -/
@[simp] theorem oracleRunTrace_eval (O : ArithmeticSemisentence 1) (z e x t : V) :
    (oracleRunTrace O).Evalb ![z, e, x, t] ↔ z < 3 ∧ ∃ tr, IsOracleTrace O e x t tr ∧ z = observeOracle e (znth tr t) := by
  simp [oracleRunTrace, Semiformula.eval_substs, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four]

private theorem pi1_le_eq (t : V) {f g : V → V} [𝚺ᴬ₁-Function₁[V] f] [𝚺ᴬ₁-Function₁[V] g] :
    𝚷ᴬ₁-Predicate[V] fun s => s ≤ t → f s = g s := by definability

/-- Uniqueness of traces in `𝗜𝚺₁`: any two valid `t`-step traces for the same
`(O, e, x)` agree at every step `s ≤ t` (proved by `𝚷ᴬ₁` induction). -/
theorem isOracleTrace_unique {O : ArithmeticSemisentence 1} {e x t tr₁ tr₂ : V}
    (h₁ : IsOracleTrace O e x t tr₁) (h₂ : IsOracleTrace O e x t tr₂) :
    ∀ s, s ≤ t → znth tr₁ s = znth tr₂ s := by
  intro s; induction s using ISigma1.pi1_succ_induction
  · have : 𝚺ᴬ₁-Function₁[V] (znth tr₁) := by definability
    have : 𝚺ᴬ₁-Function₁[V] (znth tr₂) := by definability
    exact pi1_le_eq t
  case zero => intro _; exact h₁.2.2.1.trans h₂.2.2.1.symm
  case succ s ih =>
    intro hs; have hlt := lt_of_lt_of_le (lt_add_one s) hs
    rw [h₁.2.2.2 s hlt, h₂.2.2.2 s hlt, ih (le_of_lt hlt)]

/-- Existence of traces in every model `V` of `Peano` (using full first-order
induction on `t`, since `O` may have arbitrary quantifier complexity). -/
theorem isOracleTrace_exists [V↓[ℒₒᵣ] ⊧* Peano]
    (O : ArithmeticSemisentence 1) (e x t : V) : ∃ tr, IsOracleTrace O e x t tr := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let F : ArithmeticSemisentence 3 := “t e x. ∃ tr, !(oracleTraceAt O) t e x tr”
  have hF : ∀ n : V, F.Evalb ![n, e, x] ↔ ∃ tr, IsOracleTrace O e x n tr := fun n => by
    simp [F, Semiformula.eval_substs, Matrix.fun_eq_vec_four]
  apply (hF t).mp
  let φ : ArithmeticSemiformula Nat 1 := Rew.bind ![#0, &0, &1] Empty.elim ▹ F
  apply InductionScheme.succ_induction (C := Set.univ) (P := fun n : V => F.Evalb ![n, e, x])
  · refine ⟨fun i => if i = 0 then e else x, φ, by trivial, ?_⟩
    intro n; simp [φ, Semiformula.eval_rew, Matrix.fun_eq_vec_three, Empty.eq_elim]
  · apply (hF 0).mpr
    have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
    exact ⟨(0 : V) ⁀' initOracle x, sequence_zero.seqCons _,
      by simpa [hz] using sequence_zero.lh_seqCons (initOracle x),
      by simpa [hz] using znth_append_last sequence_zero (initOracle x),
      fun s hs => False.elim ((not_lt_of_ge (Arithmetic.zero_le s)) hs)⟩
  · intro n hn
    obtain ⟨tr, hseq, hlh, hz0, hstep⟩ := (hF n).mp hn
    apply (hF (n + 1)).mpr
    let c' := stepCfgProp O e (znth tr n)
    refine ⟨tr ⁀' c', hseq.seqCons c', by simpa [hlh] using hseq.lh_seqCons c',
      by rw [znth_append_old hseq (by rw [hlh]; exact lt_of_le_of_lt (Arithmetic.zero_le n) (lt_add_one n)), hz0], ?_⟩
    intro s hs
    rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hs) with hlt | rfl
    · rw [znth_append_old hseq (hlh.symm ▸ add_lt_add_left hlt 1),
        znth_append_old hseq (hlh.symm ▸ lt_trans hlt (lt_add_one n))]; exact hstep s hlt
    · rw [show znth (tr ⁀' c') (s + 1) = c' from hlh ▸ znth_append_last hseq c',
        znth_append_old hseq (hlh.symm ▸ lt_add_one s)]

open scoped Classical in
/-- Agreement between Tier B (`IsOracleTrace O`) and Tier A (`execOracle OVal`)
at every step `s ≤ t` whenever `O` and `OVal param` agree on all HFS `Word`s. -/
theorem isOracleTrace_eq_execOracle {O : ArithmeticSemisentence 1}
    (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param e x t tr : V}
    (hag : ∀ q : V, Word q → (O.Evalb ![q] ↔ OVal param q = 1)) (htr : IsOracleTrace O e x t tr) :
    ∀ s, s ≤ t → znth tr s = π₁ (execOracle OVal hO param e x s) := by
  intro s; induction s using ISigma1.pi1_succ_induction
  · have : 𝚺ᴬ₁-Function₁[V] (znth tr) := by definability
    have : 𝚺ᴬ₁-Function₁[V] (fun s => π₁ (execOracle OVal hO param e x s)) := by definability
    exact pi1_le_eq t
  case zero => intro _; simp [execOracle, execOracleConstruction, htr.2.2.1]
  case succ s ih =>
    intro hs; have hlt := lt_of_lt_of_le (lt_add_one s) hs
    rw [htr.2.2.2 s hlt, show execOracle OVal hO param e x (s + 1) =
      stepOracleVal OVal param e (execOracle OVal hO param e x s) by simp [execOracle, execOracleConstruction],
      ih (le_of_lt hlt)]
    set c := π₁ (execOracle OVal hO param e x s)
    have hq : (if O.Evalb ![cfgQueryWord c] then (1 : V) else 0) = 1 ↔ OVal param (cfgQueryWord c) = 1 := by
      have hiff := hag (cfgQueryWord c) (cfgQueryWord_word c)
      by_cases ho : O.Evalb ![cfgQueryWord c]
      · exact iff_of_true (by simp [ho]) (hiff.mp ho)
      · exact iff_of_false (by simp [ho]) (fun h1 => ho (hiff.mpr h1))
    have hπ : π₁ (stepOracleVal OVal param e (execOracle OVal hO param e x s)) =
        stepCfgByAnswer e c (OVal param (cfgQueryWord c)) := by
      dsimp only [stepOracleVal]; split_ifs <;> simp [c]
    rw [hπ, stepCfgProp]; exact stepCfgByAnswer_bool hq

end TierBModel

/-- `Peano` proves that `oracleRunTrace O` defines a total, single-valued
function into `{0, 1, 2}` for every oracle formula `O`. -/
theorem pa_oracle_trace_total_unique (O : ArithmeticSemisentence 1) :
    Peano ⊢ (“∀ e x t, ∃ z, !(oracleRunTrace O) z e x t ∧ z < 3 ∧
      ∀ z', !(oracleRunTrace O) z' e x t → z' = z” : ArithmeticSentence) := by
  have hm {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (e x t : M) :
      ∃ z : M, (oracleRunTrace O).Evalb ![z, e, x, t] ∧ z < 3 ∧ ∀ z', (oracleRunTrace O).Evalb ![z', e, x, t] → z' = z := by
    simp only [oracleRunTrace_eval]; obtain ⟨tr, htr⟩ := isOracleTrace_exists O e x t
    exact ⟨observeOracle e (znth tr t), ⟨observeOracle_lt_three _ _, tr, htr, rfl⟩, observeOracle_lt_three _ _,
      fun _ ⟨_, tr', htr', hz⟩ => hz.trans (congrArg (observeOracle e) (isOracleTrace_unique htr' htr t (le_refl _)))⟩
  generalize oracleRunTrace O = RT at hm ⊢
  apply complete.{0} Peano _; intro M _ _
  simpa [models_iff, Semiformula.eval_substs, Matrix.comp₄, numeral_eq_natCast] using hm (M := M)

/-- `Peano` proves trace transport: if oracle formulas `O₁` and `O₂` agree on
all HFS `Word`s, then `oracleRunTrace O₁` and `oracleRunTrace O₂` agree on all
`(e, x, t, z)`. -/
theorem pa_oracle_trace_transport (O₁ O₂ : ArithmeticSemisentence 1) :
    Peano ⊢ (“(∀ q, !PNP.WordNormalization.wordDef.val q → (!O₁ q ↔ !O₂ q)) →
      ∀ e x t z, (!(oracleRunTrace O₁) z e x t ↔ !(oracleRunTrace O₂) z e x t)” : ArithmeticSentence) := by
  have hm {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
      (h : ∀ q : M, Word q → (O₁.Evalb ![q] ↔ O₂.Evalb ![q])) (e x t z : M) :
      (oracleRunTrace O₁).Evalb ![z, e, x, t] ↔ (oracleRunTrace O₂).Evalb ![z, e, x, t] := by
    have hstep (c : M) : stepCfgProp O₁ e c = stepCfgProp O₂ e c := by
      classical simp only [stepCfgProp, propext (h (cfgQueryWord c) (cfgQueryWord_word c))]
    simp only [oracleRunTrace_eval, IsOracleTrace, hstep]
  generalize oracleRunTrace O₁ = R₁ at hm ⊢; generalize oracleRunTrace O₂ = R₂ at hm ⊢
  apply complete.{0} Peano _; intro M _ _
  simpa [models_iff, Semiformula.eval_substs, Matrix.comp₁, Matrix.comp₄] using hm (M := M)

/-- `Peano` proves Tier-A/Tier-B agreement: assuming `OValDef` is total and
functional, whenever `O` agrees with `OValDef(1, param, ·)` on all HFS `Word`s,
`oracleRunTrace O` and `evalOracleDef OValDef` coincide. -/
theorem pa_oracle_trace_agrees_eval (O : ArithmeticSemisentence 1) (OValDef : 𝚺ᴬ₁.Semisentence 3) :
    Peano ⊢ (“(∀ p q, ∃ b, !OValDef.val b p q ∧ ∀ b', !OValDef.val b' p q → b' = b) →
      ∀ param, (∀ q, !PNP.WordNormalization.wordDef.val q → (!O q ↔ !OValDef.val 1 param q)) →
        ∀ e x t z, (!(oracleRunTrace O) z e x t ↔ !(evalOracleDef OValDef).val z param e x t)” : ArithmeticSentence) := by
  have hm {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
      (htot : ∀ p q : M, ∃ b : M, OValDef.val.Evalb ![b, p, q] ∧ ∀ b', OValDef.val.Evalb ![b', p, q] → b' = b)
      (param : M) (hag : ∀ q : M, Word q → (O.Evalb ![q] ↔ OValDef.val.Evalb ![1, param, q])) (e x t z : M) :
      (oracleRunTrace O).Evalb ![z, e, x, t] ↔ (evalOracleDef OValDef).val.Evalb ![z, param, e, x, t] := by
    classical
    let OValM : M → M → M := fun p q => Classical.choose (htot p q)
    have hOValM : Bounding.HierarchySymbol.DefinedFunction (fun v : Fin 2 → M => OValM (v 0) (v 1)) OValDef := .mk fun v => by
      obtain ⟨hb, huniq⟩ := Classical.choose_spec (htot (v 1) (v 2))
      rw [Matrix.fun_eq_vec_three v]; exact ⟨fun h => huniq (v 0) h, fun h => (show v 0 = OValM (v 1) (v 2) from h) ▸ hb⟩
    rw [evalOracleDef_eval OValM hOValM, oracleRunTrace_eval]
    obtain ⟨tr, htr⟩ := isOracleTrace_exists O e x t
    have hfin : observeOracle e (znth tr t) = evalOracle OValM hOValM param e x t :=
      congrArg (observeOracle e) (isOracleTrace_eq_execOracle OValM hOValM
        (fun q hq => (hag q hq).trans ((hOValM.iff (v := ![1, param, q])).trans eq_comm)) htr t (le_refl _))
    exact ⟨fun ⟨_, tr', htr', hz⟩ => hz.trans (congrArg (observeOracle e) (isOracleTrace_unique htr' htr t (le_refl _)) |>.trans hfin),
      fun hz => hz ▸ ⟨observeOracle_lt_three _ _, tr, htr, hfin.symm⟩⟩
  generalize oracleRunTrace O = RT at hm ⊢; generalize (evalOracleDef OValDef).val = EO at hm ⊢
  apply complete.{0} Peano _; intro M _ _
  simpa [models_iff, Semiformula.eval_substs, Matrix.comp₁, Matrix.comp₃, Matrix.comp₄, comp5] using hm (M := M)

/-- Discharged version of `pa_oracle_trace_agrees_eval` when `OValDef` is known
to define a total `𝚺ᴬ₁` function in every model of `𝗜𝚺₁`. -/
theorem pa_oracle_trace_agrees_defined (O : ArithmeticSemisentence 1) (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hdef : ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      ∃ OVal : V → V → V, 𝚺ᴬ₁-Function₂[V] OVal via OValDef) :
    Peano ⊢ (“∀ param, (∀ q, !PNP.WordNormalization.wordDef.val q → (!O q ↔ !OValDef.val 1 param q)) →
      ∀ e x t z, (!(oracleRunTrace O) z e x t ↔ !(evalOracleDef OValDef).val z param e x t)” : ArithmeticSentence) := by
  refine pa_oracle_trace_agrees_eval O OValDef ⨀ complete.{0} Peano _ fun M _ _ => ?_
  obtain ⟨OVal, hO⟩ := hdef (V := M)
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_three, hO.iff]

end TierB

end PNP.ArithmeticOracleCore

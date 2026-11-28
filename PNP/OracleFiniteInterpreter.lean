import PNP.OracleTapePrimitive

/-!
# Uniform Primitive-Recursive Interpreter for Finite Oracle Extensions (`PNP.OracleFiniteInterpreter`)

This module extends the single-oracle primitive-recursive interpreter of
`PNP.OracleTapePrimitive` to one that is *uniform* in a varying finite list of
inserted oracle strings `S : List Word` layered over a fixed primitive-recursive
baseline oracle `baseline : Word → Bool` (`finiteOracle baseline S`).

Main results:
- `tickFinite_primrec` and `execFinite_primrec`: primitive recursiveness of
  single-step transitions and iterated execution jointly in the insertion list,
  program, fuel, and configuration.
- `evalFinite_primrec` and `transcriptFinite_primrec`: joint primitive
  recursiveness of bounded evaluation (`evalCode`) and query-transcript
  collection (`transcriptCode`) in `(S, e, xs, fuel)`.

**Scope boundary:** Uniformity holds over finite insertion lists relative to a
fixed `Primrec` baseline; no claim is made about arbitrary computable or
non-primitive-recursive oracles.
-/
namespace PNP.OracleTapeMachine
open PNP.OracleCircuit
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- Local `primrec` composition helper for instruction lookup `lookup (p a) (s a)`. -/
@[local primrec] theorem finite_lookup_comp {α : Type*} [Primcodable α]
    {p : α → Program} {s : α → Config} (hp : Primrec p) (hs : Primrec s) :
    Primrec (fun a => lookup (p a) (s a)) := lookup_primrec.comp hp hs
/-- Local `primrec` composition helper for ordinary tape operations `ordinary (op a) (s a)`. -/
@[local primrec] theorem finite_ordinary_comp {α : Type*} [Primcodable α]
    {op : α → Nat} {s : α → Tapes} (hp : Primrec op) (hs : Primrec s) :
    Primrec (fun a => ordinary (op a) (s a)) := ordinary_primrec.comp hp hs
/-- Local `primrec` composition helper for reading the query word from the query tape. -/
@[local primrec] theorem finite_queryWord_comp {α : Type*} [Primcodable α]
    {s : α → Tape} (hs : Primrec s) : Primrec (fun a => queryWord (s a)) :=
  queryWord_primrec.comp hs

/-- Given a primitive-recursive `baseline`, one step of the tape-machine
transition-and-trace function `tickData` is jointly primitive recursive in the
pair `(insertionList, program)` and the `(config, trace)` state. -/
theorem tickFinite_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec₂ (fun sp : List Word × Program => tickData sp.2 (finiteOracle baseline sp.1)) := by
  let Env := (List Word × Program) × (Config × List Word)
  have hanswer : Primrec (fun a : Env × Instruction =>
      finiteOracle baseline a.1.1.1 (queryWord a.1.2.1.2.2)) :=
    (finiteOracle_primrec baseline hb).comp (by primrec)
      (queryWord_primrec.comp (by primrec))
  have hquery : Primrec (fun a : Env × Instruction =>
      ((if finiteOracle baseline a.1.1.1 (queryWord a.1.2.1.2.2) then a.2.2.1 else a.2.1, a.1.2.1.2),
        a.1.2.2 ++ [queryWord a.1.2.1.2.2])) := by
    have hlabel : Primrec (fun a : Env × Instruction =>
        if finiteOracle baseline a.1.1.1 (queryWord a.1.2.1.2.2) then a.2.2.1 else a.2.1) :=
      (Primrec.cond hanswer (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)).of_eq (by intro a; simp [Bool.cond_eq_ite])
    have htapes : Primrec (fun a : Env × Instruction => a.1.2.1.2) := by primrec
    have htrace : Primrec (fun a : Env × Instruction => a.1.2.2 ++ [queryWord a.1.2.1.2.2]) := by primrec
    exact (hlabel.pair htapes).pair htrace
  have hnormal : Primrec (fun a : Env × Instruction =>
      ((ordinary a.2.2.2 a.1.2.1.2).map (fun t => ((a.2.1,t),a.1.2.2))).getD a.1.2) := by
    have ho : Primrec (fun a : Env × Instruction => ordinary a.2.2.2 a.1.2.1.2) :=
      ordinary_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    have hm : Primrec (fun b : (Env × Instruction) × Tapes =>
        ((b.1.2.1,b.2),b.1.1.2.2)) :=
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    exact Primrec.option_getD.comp (Primrec.option_map ho hm.to₂)
      (Primrec.snd.comp Primrec.fst)
  have hzero : PrimrecPred (fun a : Env × Instruction => a.2.2.2 = 0) :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)
  have hcall : PrimrecPred (fun a : Env × Instruction => a.2.2.2 = 11) :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 11)
  have hlen : Primrec (fun a : Env × Instruction => a.1.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have htarget : PrimrecPred (fun a : Env × Instruction => a.2.1 < a.1.1.2.length) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) hlen
  have htrue : PrimrecPred (fun a : Env × Instruction => a.2.2.1 < a.1.1.2.length) :=
    Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hlen
  have hvalid : PrimrecPred (fun a : Env × Instruction =>
      a.2.1 < a.1.1.2.length ∧ a.2.2.1 < a.1.1.2.length) := htarget.and htrue
  have hdefault : Primrec (fun a : Env × Instruction => a.1.2) := Primrec.snd.comp Primrec.fst
  have hbody : Primrec (fun a : Env × Instruction =>
      if a.2.2.2 = 0 then a.1.2
      else if a.2.2.2 = 11 then
        if a.2.1 < a.1.1.2.length ∧ a.2.2.1 < a.1.1.2.length then
          ((if finiteOracle baseline a.1.1.1 (queryWord a.1.2.1.2.2) then a.2.2.1 else a.2.1, a.1.2.1.2),
            a.1.2.2 ++ [queryWord a.1.2.1.2.2])
        else a.1.2
      else if a.2.1 < a.1.1.2.length then
        ((ordinary a.2.2.2 a.1.2.1.2).map (fun t => ((a.2.1,t),a.1.2.2))).getD a.1.2
      else a.1.2) :=
    Primrec.ite hzero hdefault
      (Primrec.ite hcall (Primrec.ite hvalid hquery hdefault)
        (Primrec.ite htarget hnormal hdefault))
  have hlookup : Primrec (fun a : Env => lookup a.1.2 a.2.1) :=
    lookup_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  apply (Primrec.option_getD.comp
    (Primrec.option_map hlookup hbody.to₂) Primrec.snd).of_eq
  intro a
  dsimp only [Function.uncurry]
  cases hl : lookup a.1.2 a.2.1 with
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

/-- Iterated execution `execData` against `finiteOracle baseline S` is jointly
primitive recursive in the insertion list `S`, program, step count, and initial
configuration. -/
theorem execFinite_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec (fun a : (List Word × Program) × Nat × Config =>
      execData a.1.2 (finiteOracle baseline a.1.1) a.2.1 a.2.2) := by
  have ht : Primrec (fun a : ((List Word × Program) × Nat × Config) × (Config × List Word) =>
      tickData a.1.1.2 (finiteOracle baseline a.1.1.1) a.2) :=
    (tickFinite_primrec baseline hb).comp (by primrec) Primrec.snd
  exact Primrec.nat_iterate (Primrec.fst.comp Primrec.snd)
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.const [])) ht.to₂

/-- Bounded evaluation `evalCode` against `finiteOracle baseline S` is jointly
primitive recursive in the insertion list, program code, input word, and fuel,
for any fixed primitive-recursive `baseline`. -/
theorem evalFinite_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec (fun a : List Word × Nat × Word × Nat =>
      evalCode a.2.1 (finiteOracle baseline a.1) a.2.2.1 a.2.2.2) := by
  have hp : Primrec (fun a : List Word × Nat × Word × Nat => decodeProgram a.2.1) :=
    decodeProgram_primrec.comp (by primrec)
  have hs : Primrec (fun a : List Word × Nat × Word × Nat => initial a.2.2.1) :=
    initial_primrec.comp (by primrec)
  have ht : Primrec (fun a : List Word × Nat × Word × Nat => a.2.2.2) := by primrec
  have hr := (execFinite_primrec baseline hb).comp
    ((Primrec.fst.pair hp).pair (ht.pair hs))
  apply (observeData_primrec.comp hp (Primrec.fst.comp hr)).of_eq
  intro a
  simp [execData_spec, observeData_spec, evalCode, evaluate]

/-- The complete visited query transcript `transcriptCode` is jointly primitive
recursive in the varying finite insertion list, program code, input word, and
fuel, without assuming an arbitrary computable oracle. -/
theorem transcriptFinite_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec (fun a : List Word × Nat × Word × Nat =>
      transcriptCode a.2.1 (finiteOracle baseline a.1) a.2.2.1 a.2.2.2) := by
  have hp : Primrec (fun a : List Word × Nat × Word × Nat => decodeProgram a.2.1) :=
    decodeProgram_primrec.comp (by primrec)
  have hs : Primrec (fun a : List Word × Nat × Word × Nat => initial a.2.2.1) :=
    initial_primrec.comp (by primrec)
  have ht : Primrec (fun a : List Word × Nat × Word × Nat => a.2.2.2) := by primrec
  have hr := (execFinite_primrec baseline hb).comp
    ((Primrec.fst.pair hp).pair (ht.pair hs))
  apply (Primrec.snd.comp hr).of_eq
  intro a
  simp [execData_spec, transcriptCode]

end PNP.OracleTapeMachine

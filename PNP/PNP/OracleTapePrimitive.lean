import PNP.OracleTapeMachine
import Foundation.Vorspiel.Computability.Primrec

/-!
# Primitive-Recursive Bounded Interpreter for Fixed Oracles (`PNP.OracleTapePrimitive`)

This module proves that bounded execution, evaluation (`evalCode_primrec`), and
query-transcript collection (`transcriptCode_primrec`) of the concrete two-tape
oracle machine (`PNP.OracleTapeMachine`) are primitive recursive whenever the
oracle membership function `A : Word → Bool` is primitive recursive.

To construct the primitive-recursive interpreter without recursing over an
abstract `Instruction` sum type, the module introduces explicit data-level
step and observation functions (`tickData`, `observeData`, `execData`), proves
they coincide with `machine`, `run`, `transcript`, and `OracleFuel.output`
(`tickData_spec`, `observeData_spec`, `execData_spec`), and establishes their
primitive recursiveness via `Primrec.nat_iterate`.

The final section defines `finiteOracle baseline insertions` (the disjunction
of `baseline` with membership in a finite `List Word`), proves it is jointly
primitive recursive (`finiteOracle_primrec`), and proves the empty-fresh-block
lemma `finiteOracle_empty_block`.

**Scope boundary:** Bounded execution here is proved primitive recursive for a
*fixed* primitive-recursive oracle `A` (including any fixed `finiteOracle
baseline insertions`); the stronger interpreter that is uniform in a varying
insertion list is proved separately in `PNP.OracleFiniteInterpreter`. Arbitrary
oracles are not assumed computable.
-/
namespace PNP.OracleTapeMachine
open PNP.OracleCircuit
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- Expresses `readQuery` as a right fold stopping at the first blank (`none`)
cell, enabling a direct `Primrec.list_foldr` proof. -/
theorem readQuery_fold (xs : List Symbol) :
    readQuery xs = xs.foldr (fun a bs => (a.map (fun b => b :: bs)).getD []) [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [readQuery, ih]

/-- Extracting the contiguous bit prefix up to the first blank (`readQuery`) is
primitive recursive. -/
theorem readQuery_primrec : Primrec readQuery := by
  have h : Primrec₂ (fun (_ : List Symbol) (a : Symbol × Word) =>
      (a.1.map (fun b => b :: a.2)).getD []) := by primrec
  exact (Primrec.list_foldr Primrec.id (Primrec.const []) h).of_eq
    (fun xs => (readQuery_fold xs).symm)

/-- Reading the active query word starting at the query-tape head (`queryWord`)
is primitive recursive. -/
theorem queryWord_primrec : Primrec queryWord :=
  readQuery_primrec.comp
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- Table lookup `lookup p s` for a two-tape program and configuration is
binary primitive recursive. -/
theorem lookup_primrec : Primrec₂ lookup := by
  unfold lookup
  primrec

/-- Non-query tape transition `ordinary op tapes` (work-tape operations `≤ 5`
and query-tape operations `> 5`) is binary primitive recursive. -/
theorem ordinary_primrec : Primrec₂ ordinary := by
  have hw : Primrec (fun a : Nat × Tapes =>
      (BinaryMachine.action a.1 a.2.1).map (fun w => (w,a.2.2))) :=
    Primrec.option_map
      (BinaryMachine.action_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  have hq : Primrec (fun a : Nat × Tapes =>
      (BinaryMachine.action (a.1-5) a.2.2).map (fun q => (a.2.1,q))) :=
    Primrec.option_map
      (BinaryMachine.action_primrec.comp
        (Primrec.nat_sub.comp Primrec.fst (Primrec.const 5))
        (Primrec.snd.comp Primrec.snd))
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).to₂
  exact Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.const 5)) hw hq

/-- Local `primrec` composition helper for `lookup`. -/
@[local primrec] theorem lookup_comp {α : Type*} [Primcodable α]
    {p : α → Program} {s : α → Config} (hp : Primrec p) (hs : Primrec s) :
    Primrec (fun a => lookup (p a) (s a)) := lookup_primrec.comp hp hs

/-- Local `primrec` composition helper for `ordinary`. -/
@[local primrec] theorem ordinary_comp {α : Type*} [Primcodable α]
    {op : α → Nat} {s : α → Tapes} (hp : Primrec op) (hs : Primrec s) :
    Primrec (fun a => ordinary (op a) (s a)) := ordinary_primrec.comp hp hs

/-- Local `primrec` composition helper for `queryWord`. -/
@[local primrec] theorem queryWord_comp {α : Type*} [Primcodable α]
    {s : α → Tape} (hs : Primrec s) : Primrec (fun a => queryWord (s a)) :=
  queryWord_primrec.comp hs

/-- Data-level single step on `(Config × List Word)` tracking both the next
configuration and the appended oracle query transcript; stays fixed on halting
or invalid configurations. -/
def tickData (p : Program) (A : Word → Bool) (data : Config × List Word) : Config × List Word :=
  match lookup p data.1 with
  | none => data
  | some ins =>
      if ins.2.2 = 0 then data
      else if ins.2.2 = 11 then
        if ins.1 < p.length ∧ ins.2.1 < p.length then
          ((if A (queryWord data.1.2.2) then ins.2.1 else ins.1, data.1.2),
            data.2 ++ [queryWord data.1.2.2])
        else data
      else if ins.1 < p.length then
        match ordinary ins.2.2 data.1.2 with
        | none => data
        | some t => ((ins.1,t),data.2)
      else data

/-- Data-level halting observation: returns the symbol under the work head if
`lookup p s` is a halt instruction (`op = 0`), and `none` otherwise. -/
def observeData (p : Program) (s : Config) : Option Bool :=
  (lookup p s).bind fun ins => if ins.2.2 = 0 then s.2.1.2.1 else none

/-- For any fixed primitive-recursive oracle `A`, `tickData · A` is binary
primitive recursive in `(program, (config, trace))`. -/
theorem tickData_primrec (A : Word → Bool) (hA : Primrec A) :
    Primrec₂ (tickData · A) := by
  let Env := Program × (Config × List Word)
  have hanswer : Primrec (fun a : Env × Instruction => A (queryWord a.1.2.1.2.2)) :=
    hA.comp (queryWord_primrec.comp (by primrec))
  have hquery : Primrec (fun a : Env × Instruction =>
      ((if A (queryWord a.1.2.1.2.2) then a.2.2.1 else a.2.1, a.1.2.1.2),
        a.1.2.2 ++ [queryWord a.1.2.1.2.2])) := by
    have hlabel : Primrec (fun a : Env × Instruction =>
        if A (queryWord a.1.2.1.2.2) then a.2.2.1 else a.2.1) :=
      (Primrec.cond hanswer (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)).of_eq (by intro a; simp [Bool.cond_eq_ite])
    have htapes : Primrec (fun a : Env × Instruction => a.1.2.1.2) := by primrec
    have htrace : Primrec (fun a : Env × Instruction => a.1.2.2 ++ [queryWord a.1.2.1.2.2]) := by primrec
    exact (hlabel.pair htapes).pair htrace
  have hnormal : Primrec (fun a : Env × Instruction =>
      ((ordinary a.2.2.2 a.1.2.1.2).map (fun t => ((a.2.1,t),a.1.2.2))).getD a.1.2) := by
    primrec
  have hzero : PrimrecPred (fun a : Env × Instruction => a.2.2.2 = 0) := by primrec
  have hcall : PrimrecPred (fun a : Env × Instruction => a.2.2.2 = 11) := by primrec
  have hvalid : PrimrecPred (fun a : Env × Instruction =>
      a.2.1 < a.1.1.length ∧ a.2.2.1 < a.1.1.length) := by primrec
  have htarget : PrimrecPred (fun a : Env × Instruction => a.2.1 < a.1.1.length) := by primrec
  have hdefault : Primrec (fun a : Env × Instruction => a.1.2) := by primrec
  have hbody : Primrec (fun a : Env × Instruction =>
      if a.2.2.2 = 0 then a.1.2
      else if a.2.2.2 = 11 then
        if a.2.1 < a.1.1.length ∧ a.2.2.1 < a.1.1.length then
          ((if A (queryWord a.1.2.1.2.2) then a.2.2.1 else a.2.1, a.1.2.1.2),
            a.1.2.2 ++ [queryWord a.1.2.1.2.2])
        else a.1.2
      else if a.2.1 < a.1.1.length then
        ((ordinary a.2.2.2 a.1.2.1.2).map (fun t => ((a.2.1,t),a.1.2.2))).getD a.1.2
      else a.1.2) :=
    Primrec.ite hzero hdefault
      (Primrec.ite hcall (Primrec.ite hvalid hquery hdefault)
        (Primrec.ite htarget hnormal hdefault))
  have hlookup : Primrec (fun a : Env => lookup a.1 a.2.1) :=
    lookup_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  apply (Primrec.option_getD.comp
    (Primrec.option_map hlookup hbody.to₂) Primrec.snd).of_eq
  intro a
  dsimp only [Function.uncurry]
  cases hl : lookup a.1 a.2.1 with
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

/-- Halting observation `observeData` is binary primitive recursive in
`(program, config)`. -/
theorem observeData_primrec : Primrec₂ observeData := by
  unfold observeData
  primrec

/-- Iterates `tickData p A` for `t` steps from `(s, [])`, returning the final
configuration paired with all oracle queries issued along the way. -/
def execData (p : Program) (A : Word → Bool) (t : Nat) (s : Config) : Config × List Word :=
  (tickData p A)^[t] (s,[])

/-- Exact correspondence between one `tickData` step and `machine p s`. -/
theorem tickData_spec (p : Program) (A : Word → Bool) (s : Config) (qs : List Word) :
    tickData p A (s,qs) = match machine p s with
      | .halt _ => (s,qs)
      | .step d => (d,qs)
      | .query q next => (next (A q), qs ++ [q]) := by
  unfold tickData machine
  cases lookup p s with
  | none => rfl
  | some ins =>
      dsimp only
      by_cases hz : ins.2.2 = 0
      · simp [hz]
      · by_cases hq : ins.2.2 = 11
        · by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length <;> simp [hq, hv]
        · by_cases hv : ins.1 < p.length
          · simp only [hz, hq, hv, ite_false, ite_true]
            cases ordinary ins.2.2 s.2 <;> rfl
          · simp [hz, hq, hv]

/-- `observeData p s` agrees identically with `OracleFuel.output (machine p) s`. -/
theorem observeData_spec (p : Program) (s : Config) :
    observeData p s = OracleFuel.output (machine p) s := by
  unfold observeData OracleFuel.output machine
  cases lookup p s with
  | none => rfl
  | some ins =>
      dsimp only
      by_cases hz : ins.2.2 = 0
      · simp [hz]
      · by_cases hq : ins.2.2 = 11
        · by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length <;> simp [hq, hv]
        · by_cases hv : ins.1 < p.length
          · simp only [hz, hq, hv, ite_false, ite_true]
            cases ordinary ins.2.2 s.2 <;> simp [hz]
          · simp [hz, hq, hv]

/-- Once `machine p s` is halting, `run p A t s` stays at `s` for any `t`. -/
theorem run_halted (p : Program) (A : Word → Bool) (t : Nat) (s : Config) (b : Option Bool)
    (h : machine p s = .halt b) : run p A t s = s := by
  cases t <;> simp [run, h]

/-- Once `machine p s` is halting, `transcript p A t s` is empty for any `t`. -/
theorem transcript_halted (p : Program) (A : Word → Bool) (t : Nat) (s : Config) (b : Option Bool)
    (h : machine p s = .halt b) : transcript p A t s = [] := by
  cases t <;> simp [transcript, h]

/-- Iterating `tickData p A` `t` times from `(s, qs)` yields
`(run p A t s, qs ++ transcript p A t s)`. -/
theorem iterateData_spec (p : Program) (A : Word → Bool) (t : Nat) (s : Config) (qs : List Word) :
    (tickData p A)^[t] (s,qs) = (run p A t s, qs ++ transcript p A t s) := by
  induction t generalizing s qs with
  | zero => simp [run, transcript]
  | succ t ih =>
      rw [Function.iterate_succ_apply, tickData_spec]
      cases hm : machine p s with
      | halt b =>
          simpa [hm, run, transcript, run_halted p A t s b hm,
            transcript_halted p A t s b hm] using ih s qs
      | step d => simpa [hm, run, transcript] using ih d qs
      | query q next =>
          simpa [hm, run, transcript, List.append_assoc] using ih (next (A q)) (qs ++ [q])

/-- `execData p A t s` returns the exact pair `(run p A t s, transcript p A t s)`. -/
theorem execData_spec (p : Program) (A : Word → Bool) (t : Nat) (s : Config) :
    execData p A t s = (run p A t s, transcript p A t s) := by
  simpa [execData] using iterateData_spec p A t s []

/-- For a fixed primitive-recursive oracle `A`, `execData` is jointly primitive
recursive in `(program, steps, initialConfig)`. -/
theorem execData_primrec (A : Word → Bool) (hA : Primrec A) :
    Primrec (fun a : Program × Nat × Config => execData a.1 A a.2.1 a.2.2) := by
  have ht : Primrec (fun a : (Program × Nat × Config) × (Config × List Word) =>
      tickData a.1.1 A a.2) := (tickData_primrec A hA).comp (by primrec) Primrec.snd
  exact Primrec.nat_iterate (Primrec.fst.comp Primrec.snd)
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.const [])) ht.to₂

/-- Constructing the initial two-tape configuration `initial x` from an input
word `x` is primitive recursive. -/
theorem initial_primrec : Primrec initial :=
  (Primrec.const 0).pair ((Primrec.snd.comp BinaryMachine.initial_primrec).pair (Primrec.const blank))

/-- Decoding a natural-number program code into a `Program` (`decodeProgram`)
is primitive recursive. -/
theorem decodeProgram_primrec : Primrec decodeProgram := by
  unfold decodeProgram
  primrec

/-- The bounded numerical evaluator `evalCode` is jointly primitive recursive in
`(programCode, input, fuel)` for any fixed primitive-recursive oracle `A`,
including timeouts and invalid outputs. -/
theorem evalCode_primrec (A : Word → Bool) (hA : Primrec A) :
    Primrec (fun a : Nat × Word × Nat => evalCode a.1 A a.2.1 a.2.2) := by
  have hp : Primrec (fun a : Nat × Word × Nat => decodeProgram a.1) :=
    decodeProgram_primrec.comp Primrec.fst
  have hs : Primrec (fun a : Nat × Word × Nat => initial a.2.1) :=
    initial_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hr := (execData_primrec A hA).comp (hp.pair ((Primrec.snd.comp Primrec.snd).pair hs))
  apply (observeData_primrec.comp hp (Primrec.fst.comp hr)).of_eq
  intro a
  simp [execData_spec, observeData_spec, evalCode, evaluate]

/-- The bounded query-transcript extractor `transcriptCode` is jointly
primitive recursive in `(programCode, input, fuel)` for any fixed
primitive-recursive oracle `A`. -/
theorem transcriptCode_primrec (A : Word → Bool) (hA : Primrec A) :
    Primrec (fun a : Nat × Word × Nat => transcriptCode a.1 A a.2.1 a.2.2) := by
  have hp : Primrec (fun a : Nat × Word × Nat => decodeProgram a.1) :=
    decodeProgram_primrec.comp Primrec.fst
  have hs : Primrec (fun a : Nat × Word × Nat => initial a.2.1) :=
    initial_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hr := (execData_primrec A hA).comp (hp.pair ((Primrec.snd.comp Primrec.snd).pair hs))
  apply (Primrec.snd.comp hr).of_eq
  intro a
  simp [execData_spec, transcriptCode]

/-- Finite positive extension of `baseline`: answers `true` on `q` iff either
`baseline q` is `true` or `q` appears in `insertions`. -/
def finiteOracle (baseline : Word → Bool) (insertions : List Word) (q : Word) : Bool :=
  baseline q || insertions.contains q

/-- `finiteOracle baseline` is jointly primitive recursive in
`(insertions, query)` whenever `baseline` is primitive recursive. (A uniform-in-
insertions machine interpreter is proved separately in
`PNP.OracleFiniteInterpreter`.) -/
theorem finiteOracle_primrec (baseline : Word → Bool) (hb : Primrec baseline) :
    Primrec₂ (finiteOracle baseline) := by
  have hm : PrimrecRel (fun (s : List Word) q => q ∈ s) :=
    (Primrec.eq.exists_mem_list).of_eq (by intro s q; simp)
  exact (Primrec.or.comp (hb.comp Primrec.snd) hm.decide).of_eq (by intro a; simp [finiteOracle])

/-- For any fixed `insertions : List Word` over a primitive-recursive
`baseline`, `transcriptCode` relative to `finiteOracle baseline insertions` is
primitive recursive in `(programCode, input, fuel)`. -/
theorem finiteOracle_transcript_primrec (baseline : Word → Bool) (hb : Primrec baseline)
    (insertions : List Word) :
    Primrec (fun a : Nat × Word × Nat =>
      transcriptCode a.1 (finiteOracle baseline insertions) a.2.1 a.2.2) :=
  transcriptCode_primrec _ ((finiteOracle_primrec baseline hb).comp (Primrec.const insertions) Primrec.id)

/-- Empty-fresh-block lemma: if `baseline` is false on all `true`-prefixed
words and every word in `insertions` has length `≤ L < n`, then
`finiteOracle baseline insertions (true :: z) = false` for all `z` of length `n`. -/
theorem finiteOracle_empty_block (baseline : Word → Bool) (insertions : List Word)
    (L n : Nat) (hb : ∀ z : Word, baseline (true :: z) = false)
    (hS : ∀ q ∈ insertions, q.length ≤ L) (hn : L < n) :
    ∀ z : Word, z.length = n → finiteOracle baseline insertions (true :: z) = false := by
  intro z hz
  have hnot : true :: z ∉ insertions := by
    intro h
    have hlen := hS _ h
    simp only [List.length_cons, hz] at hlen
    omega
  simp [finiteOracle, hb, hnot]

end PNP.OracleTapeMachine

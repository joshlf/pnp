/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DelporteFRR22Alg3WeightedBG

/-!
# Consensus Separation from `k`-Immediate Snapshot (Delporte et al. 2022, Section 6)

Lemma 1 and Theorem 7 of
- Carole Delporte, Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *"$t$-Resilient $k$-Immediate Snapshot and its Relation with Agreement Problems"*
  (`arXiv:2010.00096v1`), published as *"Distributed computability: Relating $k$-immediate
  snapshot and $x$-set agreement"*, *Information and Computation* **285**, Art. 104815, 2022,
  `doi:10.1016/j.ic.2021.104815`.

## Main Contents

1. **Lemma 1 (`lemma1_inside_kIS`):** Whenever an invocation on a `k`-IS object `o` terminates in
   a valid `CARW` execution, there exists a step `τ` at which at least `n - k` processes are
   simultaneously inside `o` (have invoked `o` and have not yet returned).
2. **Oracle monotonicity (`implementsKIS_mono`, `kisResilientOracleSpec`,
   `solvesConsensus_resilient_to_strong`, `solvesConsensus_resilient_mono`):** Operational
   monotonicity `t ≤ k ⇒ t-IS → k-IS` and the relation between the `t`-resilient (`n - t` progress)
   and strong (`n - k` progress) `k`-IS oracle contracts.
3. **Repaired two-process simulation (`alg3`) and Theorem 7
   (`theorem7_consensus_impossible_from_kIS`, `theorem7_consensus_impossible_resilient`,
   `theorem7_zoneC_strict_separation`):**
   When `n / 2 ≤ t ≤ k < n` (i.e., `n ≤ 2 * t`, `t ≤ k`, `k < n`), partition `Fin n` into
   `A_0`, `A_1` of size `n - t` and initially crashed `D` of size `2 * t - n`. Two wait-free SWMR
   processes `Q_0, Q_1` simulate `A_0, A_1` in round-robin, resolving each simulated `k`-IS object
   `o` via a pure-SWMR weighted Borowsky–Gafni descent (an atomic initial batch of size `n - k`
   that unlocks `o`, followed by individual descents for any remaining processes, with explicit
   loop exit upon the first simulated decision). Every simulated `k`-IS view satisfies all six
   `IsValidKIS k` axioms directly—handling `t = k`, `t < k`, and `2 * t > n` uniformly without
   deadlock or Containment violations—and reduces any `t`-resilient `n`-process consensus algorithm
   over `kisOracleSpec n k` to 2-process wait-free SWMR consensus, contradicting
   `no_swmr_consensus_two`. Combining with Theorem 5 yields the strict separation of Consensus over
   `k`-IS throughout Zone C (`n / 2 ≤ t ≤ k < n - 1`).
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22ConsensusSeparationTheorem

open PNP.DelporteFRR22KISModelCore
open PNP.DelporteFRR22BorowskyGafniIS
open PNP.DelporteFRR22AgreementEquivTheorem
open PNP.DelporteFRR22ImpossibilityTheorem
open PNP.DelporteFRR22Alg3WeightedBG

/-! ## Section 1: Lemma 1 — Processes Inside a `k`-IS Object -/

section Lemma1

/-- Set of processes currently *inside* a one-shot oracle `os`: processes that have invoked the
object and have not yet received a response. -/
noncomputable def insideOracle {n : ℕ} {OIn OOut : Type} (os : OracleState n OIn OOut) :
    Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter fun p : Fin n => (os.invoked p).isSome ∧ os.resp p = none

/-- Membership characterization of `insideOracle`. -/
theorem mem_insideOracle {n : ℕ} {OIn OOut : Type} {os : OracleState n OIn OOut} {p : Fin n} :
    p ∈ insideOracle os ↔ (os.invoked p).isSome ∧ os.resp p = none := by
  classical
  simp [insideOracle]

private theorem stepConfig_oracle_resp_changed {n : ℕ} {RId RVal OId : Type}
    [DecidableEq RId] [DecidableEq OId] {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out)
    (e : StepEvent n OId OOut) (o : OId) (p : Fin n) (out : OOut o)
    (hNone : (C.oracle o).resp p = none)
    (hSome : ((stepConfig A C e).oracle o).resp p = some out) :
    e = .oracleStep o p out := by
  cases e with
  | procStep q =>
      exfalso
      dsimp only [stepConfig] at hSome
      cases hP : C.proc q with
      | running s =>
          rw [hP] at hSome
          dsimp only at hSome
          cases hA : A.step q s with
          | readSWMR r t k => rw [hA] at hSome; dsimp at hSome; rw [hNone] at hSome; cases hSome
          | writeSWMR r v nx => rw [hA] at hSome; dsimp at hSome; rw [hNone] at hSome; cases hSome
          | localStep nx => rw [hA] at hSome; dsimp at hSome; rw [hNone] at hSome; cases hSome
          | decide v nx => rw [hA] at hSome; dsimp at hSome; rw [hNone] at hSome; cases hSome
          | done => rw [hA] at hSome; dsimp at hSome; rw [hNone] at hSome; cases hSome
          | invokeOracle oid arg k =>
              rw [hA] at hSome
              dsimp only at hSome
              split_ifs at hSome with hInv
              · dsimp only at hSome
                by_cases ho : o = oid
                · subst ho; simp [OracleState.withInvoked, hNone] at hSome
                · simp [ho, hNone] at hSome
              · dsimp at hSome; rw [hNone] at hSome; cases hSome
      | waiting _ _ _ => rw [hP] at hSome; rw [hNone] at hSome; cases hSome
      | halted => rw [hP] at hSome; rw [hNone] at hSome; cases hSome
  | oracleStep oid q out' =>
      dsimp only [stepConfig] at hSome
      cases hP : C.proc q with
      | running _ => rw [hP] at hSome; rw [hNone] at hSome; cases hSome
      | halted => rw [hP] at hSome; rw [hNone] at hSome; cases hSome
      | waiting oid' arg k =>
          rw [hP] at hSome
          dsimp only at hSome
          split_ifs at hSome with hEq
          · dsimp only at hSome
            by_cases ho : o = oid
            · subst ho
              simp only [↓reduceDIte, OracleState.withResp] at hSome
              by_cases hqp : p = q
              · subst hqp
                simp only [↓reduceIte] at hSome
                cases Option.some.inj hSome
                rfl
              · simp only [hqp, ↓reduceIte] at hSome
                rw [hNone] at hSome
                cases hSome
            · simp only [ho, ↓reduceDIte] at hSome
              rw [hNone] at hSome
              cases hSome
          · rw [hNone] at hSome
            cases hSome

/-- **Lemma 1 (`Section 6`):** If an invocation of `write_snapshot_k` on a `k`-IS object `o`
terminates in a valid execution of `A`, then there exists a step `τ` at which at least `n - k`
processes are simultaneously inside `o`. -/
theorem lemma1_inside_kIS {n k : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {State In Out V : Type}
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State In Out)
    (inp : Fin n → In)
    (sched : ℕ → StepEvent n OId (fun _ => Finset (Fin n × V)))
    (hV : ValidInfRun A (kisOracleSpec n k OId V) (initCARWConfig A inp) sched)
    (o : OId)
    (hTerm : ∃ m p S, ((cfgAt A (initCARWConfig A inp) sched m).oracle o).resp p = some S) :
    ∃ τ : ℕ, n - k ≤ (insideOracle ((cfgAt A (initCARWConfig A inp) sched τ).oracle o)).card := by
  classical
  let C0 := initCARWConfig A inp
  have hEx : ∃ m, ∃ p S, ((cfgAt A C0 sched m).oracle o).resp p = some S := hTerm
  let m0 := Nat.find hEx
  have hm0 : ∃ p S, ((cfgAt A C0 sched m0).oracle o).resp p = some S := Nat.find_spec hEx
  have hm0_pos : 0 < m0 := by
    by_contra h0
    have hEq0 : m0 = 0 := by omega
    rw [hEq0] at hm0
    obtain ⟨p, S, hS⟩ := hm0
    simp [C0, cfgAt, initCARWConfig, OracleState.empty] at hS
  let τ := m0 - 1
  have hτ_succ : τ + 1 = m0 := by omega
  have hAllNone : ∀ q, ((cfgAt A C0 sched τ).oracle o).resp q = none := by
    intro q
    cases hq : ((cfgAt A C0 sched τ).oracle o).resp q with
    | none => rfl
    | some Sq =>
        exfalso
        exact Nat.find_min hEx (show τ < m0 by omega) ⟨q, Sq, hq⟩
  obtain ⟨p, S, hS⟩ := hm0
  rw [← hτ_succ] at hS
  have hEv : sched τ = .oracleStep o p S :=
    stepConfig_oracle_resp_changed A (cfgAt A C0 sched τ) (sched τ) o p S (hAllNone p) hS
  have hStepV := hV τ
  rw [hEv] at hStepV
  obtain ⟨_, _, _, _, _, hKIS⟩ := hStepV
  have hSize : n - k ≤ S.card := hKIS.2 p S (by simp [OracleState.toKISRun, OracleState.withResp])
  have hCardEq : (viewPids S).card = S.card :=
    viewPids_card_eq hKIS.1.2.2.1 (i := p) (by simp [OracleState.toKISRun, OracleState.withResp])
  have hSub : viewPids S ⊆ insideOracle ((cfgAt A C0 sched τ).oracle o) := by
    intro q hq
    rw [mem_insideOracle]
    rcases Finset.mem_image.mp hq with ⟨⟨r, vr⟩, hrv, hFst⟩
    dsimp at hFst
    subst hFst
    have hInv := hKIS.1.2.2.1 p S r vr (by simp [OracleState.toKISRun, OracleState.withResp]) hrv
    dsimp [OracleState.toKISRun, OracleState.withResp] at hInv
    exact ⟨by rw [hInv]; rfl, hAllNone r⟩
  have hCardLe := Finset.card_le_card hSub
  exact ⟨τ, by
    change n - k ≤ (insideOracle ((cfgAt A C0 sched τ).oracle o)).card
    omega⟩

end Lemma1

/-! ## Section 2: Monotonicity and Resilient vs. Strong `k`-IS Oracles -/

section Monotonicity

/-- Operational monotonicity for `k`-IS implementations: if `t' ≤ k`, every implementation of
`t'`-IS is directly an implementation of `k`-IS (with the same resilience `t`). -/
theorem implementsKIS_mono {n t t' k : ℕ} {RId RVal OId : Type}
    [DecidableEq RId] [DecidableEq OId] {OIn OOut : OId → Type} {State V : Type}
    (htk : t' ≤ k)
    (A : CARWAlgo n RId RVal OId OIn OOut State V (Finset (Fin n × V)))
    (O : OracleSpec n OId OIn OOut)
    (hImpl : ImplementsKIS A O t t') :
    ImplementsKIS A O t k := by
  intro inp correct sched hCard hV hF
  obtain ⟨hT, hS⟩ := hImpl inp correct sched hCard hV hF
  exact ⟨hT, fun m => monotonicity_tIS_to_kIS htk (hS m)⟩

/-- `t`-resilient `k`-IS oracle specification (`t ≤ k`): identical `IsValidKIS k` safety to
`kisOracleSpec n k`, with `t`-resilient liveness triggering once at least `n - t` processes have
invoked `oid`. When `k = t` this coincides definitionally with `kisOracleSpec n t`. -/
noncomputable def kisResilientOracleSpec (n t k : ℕ) (OId V : Type) (htk : t ≤ k) :
    OracleSpec n OId (fun _ => V) (fun _ => Finset (Fin n × V)) where
  Inv _ os := IsValidKIS k os.toKISRun
  init_inv := (kisOracleSpec n k OId V).init_inv
  invoke_inv := (kisOracleSpec n k OId V).invoke_inv
  Allowed := (kisOracleSpec n k OId V).Allowed
  allowed_inv := (kisOracleSpec n k OId V).allowed_inv
  ReadyToRespond _ os p := (os.invoked p).isSome ∧ os.resp p = none ∧
    n - t ≤ (Finset.univ.filter fun j => (os.invoked j).isSome).card
  exists_allowed o os p hInv hReady :=
    (kisOracleSpec n k OId V).exists_allowed o os p hInv
      ⟨hReady.1, hReady.2.1, le_trans (by omega) hReady.2.2⟩

/-- Because `kisOracleSpec n k` has stronger liveness (`n - k ≤ n - t`) and identical safety
compared to `kisResilientOracleSpec n t k`, any consensus algorithm working over the `t`-resilient
contract also works over `kisOracleSpec n k`. -/
theorem solvesConsensus_resilient_to_strong {n t k : ℕ} {RId RVal OId State V : Type}
    [DecidableEq RId] [DecidableEq OId] (htk : t ≤ k)
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hRes : SolvesConsensus A (kisResilientOracleSpec n t k OId V htk) t) :
    SolvesConsensus A (kisOracleSpec n k OId V) t := by
  intro inp correct sched hCard hV hF
  refine hRes inp correct sched hCard hV ⟨hF.1, ?_, hF.2.2⟩
  intro p hp m0
  obtain ⟨m, hm, hWait⟩ := hF.2.1 p hp m0
  refine ⟨m, hm, ?_⟩
  cases hP : (cfgAt A (initCARWConfig A inp) sched m).proc p with
  | running _ => trivial
  | halted => trivial
  | waiting oid arg cont =>
      rw [hP] at hWait
      intro hReady
      exact hWait ⟨hReady.1, hReady.2.1, le_trans (by omega) hReady.2.2⟩

/-- Direct monotonicity reduction for `t`-resilient `k`-IS oracles (`t ≤ k`): any algorithm solving
consensus over `kisResilientOracleSpec n t k` also solves consensus over `kisOracleSpec n t`. -/
theorem solvesConsensus_resilient_mono {n t k : ℕ} {RId RVal OId State V : Type}
    [DecidableEq RId] [DecidableEq OId] (htk : t ≤ k)
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hRes : SolvesConsensus A (kisResilientOracleSpec n t k OId V htk) t) :
    SolvesConsensus A (kisOracleSpec n t OId V) t := by
  intro inp correct sched hCard hV hF
  have hV' : ValidInfRun A (kisResilientOracleSpec n t k OId V htk) (initCARWConfig A inp) sched := by
    intro m
    have hm := hV m
    cases hEv : sched m with
    | procStep _ => trivial
    | oracleStep oid p out =>
        rw [hEv] at hm
        obtain ⟨arg, cont, hP, hInv, hResp, hKIS⟩ := hm
        exact ⟨arg, cont, hP, hInv, hResp, monotonicity_tIS_to_kIS htk hKIS⟩
  exact hRes inp correct sched hCard hV' hF

end Monotonicity

/-! ## Section 3: Trace Projection and Coupling for `alg3` -/

section Projection

variable {n t k : ℕ} {RId RVal OId State V : Type}

/-- Input vector of the `n` simulated processes given 2-process inputs `inp2`: processes in `A_i`
receive `inp2 i`, and initially crashed processes in `D` receive `inp2 0` so every simulated input
belongs to `{inp2 0, inp2 1}`. -/
def inpSim (n t : ℕ) (inp2 : Fin 2 → V) (p : Fin n) : V :=
  match simOwner n t p with
  | some i => inp2 i
  | none => inp2 0

/-- Every simulated input equals `inp2 i` for some `i : Fin 2`. -/
theorem inpSim_mem (inp2 : Fin 2 → V) (p : Fin n) : ∃ i : Fin 2, inpSim n t inp2 p = inp2 i := by
  dsimp [inpSim]
  cases simOwner n t p with
  | some i => exact ⟨i, rfl⟩
  | none => exact ⟨0, rfl⟩

/-- Whether `k`-IS object `o` is ever unlocked during trace `cfg`. -/
def ObjUnlocked (cfg : ℕ → SimCfg n RId RVal OId State V) (o : OId) : Prop :=
  ∃ m j, (readBG (cfg m) o j).unlocked = true

/-- Single-step event projection `simEvOf` taking configuration `C` and active simulator `iAct`. -/
noncomputable def simEvOf {n t : ℕ} {RId RVal OId State V : Type}
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htn : t < n)
    (keepInv : Fin 2 → OId → Prop) (padSide : Option (Fin 2))
    (C : SimCfg n RId RVal OId State V) (iAct : Fin 2) :
    Option (StepEvent n OId (fun _ => Finset (Fin n × V))) :=
  match C.proc iAct with
  | .running st =>
      match st.mode with
      | .idle =>
          let p := procOf n t hHalf htn iAct st.rrIdx
          match st.proc p with
          | .running s =>
              match A.step p s with
              | .invokeOracle o _ _ =>
                  if ((st.side o).val p).isSome then some (.procStep p)
                  else @ite _ (keepInv iAct o) (Classical.propDecidable _) (some (.procStep p)) none
              | _ => some (.procStep p)
          | .waiting _ _ _ => if padSide = some iAct then some (.procStep p) else none
          | .halted => if padSide = some iAct then some (.procStep p) else none
      | .bgDeliver o (p :: _) _ S => some (.oracleStep o p S)
      | _ => none
  | _ => none

/-- At-most-one simulated `StepEvent` emitted by step `m` of the 2-process run `sched` of `alg3`. -/
noncomputable def simEv [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htn : t < n) (k : ℕ) (dflt : V)
    (inp2 : Fin 2 → V) (sched : ℕ → StepEvent 2 Empty Empty.elim)
    (keepInv : Fin 2 → OId → Prop) (padSide : Option (Fin 2)) (m : ℕ) :
    Option (StepEvent n OId (fun _ => Finset (Fin n × V))) :=
  simEvOf A hHalf htn keepInv padSide
    (cfgAt (alg3 A hHalf htn k dflt) (initCARWConfig (alg3 A hHalf htn k dflt) inp2) sched m)
    (sched m).actor

/-- Simulated `CARWConfig` of `A` after folding the projected events from steps `0 .. m - 1`. -/
noncomputable def simCfgAt [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htn : t < n) (k : ℕ) (dflt : V)
    (inp2 : Fin 2 → V) (sched : ℕ → StepEvent 2 Empty Empty.elim)
    (keepInv : Fin 2 → OId → Prop) (padSide : Option (Fin 2)) :
    ℕ → CARWConfig n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V
  | 0 => initCARWConfig A (inpSim n t inp2)
  | m + 1 =>
      match simEv A hHalf htn k dflt inp2 sched keepInv padSide m with
      | none => simCfgAt A hHalf htn k dflt inp2 sched keepInv padSide m
      | some e => stepConfig A (simCfgAt A hHalf htn k dflt inp2 sched keepInv padSide m) e

/-- Finite list of simulated events emitted during steps `0 .. m - 1`. -/
noncomputable def simEvList [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htn : t < n) (k : ℕ) (dflt : V)
    (inp2 : Fin 2 → V) (sched : ℕ → StepEvent 2 Empty Empty.elim)
    (keepInv : Fin 2 → OId → Prop) (padSide : Option (Fin 2)) :
    ℕ → List (StepEvent n OId (fun _ => Finset (Fin n × V)))
  | 0 => []
  | m + 1 =>
      match simEv A hHalf htn k dflt inp2 sched keepInv padSide m with
      | none => simEvList A hHalf htn k dflt inp2 sched keepInv padSide m
      | some e => simEvList A hHalf htn k dflt inp2 sched keepInv padSide m ++ [e]

/-- Applying `simEvList ... m` reproduces `simCfgAt ... m`. -/
theorem applySched_simEvList [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htn : t < n) (k : ℕ) (dflt : V)
    (inp2 : Fin 2 → V) (sched : ℕ → StepEvent 2 Empty Empty.elim)
    (keepInv : Fin 2 → OId → Prop) (padSide : Option (Fin 2)) (m : ℕ) :
    applySched A (initCARWConfig A (inpSim n t inp2))
      (simEvList A hHalf htn k dflt inp2 sched keepInv padSide m) =
    simCfgAt A hHalf htn k dflt inp2 sched keepInv padSide m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [simEvList, simCfgAt]
      cases simEv A hHalf htn k dflt inp2 sched keepInv padSide m with
      | none => exact ih
      | some e => rw [applySched_append, ih]; rfl

/-- Coupling invariant relating the 2-process configuration `cfg m` to the projected `n`-process
configuration `Csim = simCfgAt ... m`. -/
structure SimCouple (t k : ℕ)
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (inp2 : Fin 2 → V) (keepInv : Fin 2 → OId → Prop)
    (cfg : ℕ → SimCfg n RId RVal OId State V) (m : ℕ)
    (Csim : CARWConfig n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V) : Prop where
  -- Simulated SWMR registers match `simMem` for `A_0 ∪ A_1` and `A.initMem` for `D`.
  hMem : ∀ r p, Csim.mem r p =
    match simOwner n t p with
    | some j => ((cfg m).mem (.simMem r p) j).getMem (A.initMem r p)
    | none => A.initMem r p
  -- Simulated process states match `st.proc p` (or paused right before an omitted `invokeOracle`)
  -- while the simulator has not finished.
  hProc : ∀ p, match simOwner n t p with
    | none => Csim.proc p = .running (A.init p (inpSim n t inp2 p))
    | some i => ∀ st, (cfg m).proc i = .running st → st.mode ≠ .finished →
        Csim.proc p = st.proc p ∨
        ∃ o v cont s, ¬ keepInv i o ∧ st.proc p = .waiting o v cont ∧
          Csim.proc p = .running s ∧ A.step p s = .invokeOracle o v cont
  -- Processes in `D` never invoke any oracle.
  hInvNoneD : ∀ o p, simOwner n t p = none → (Csim.oracle o).invoked p = none
  -- For unlocked objects, every `globVal` entry is already recorded as an invocation.
  hInvGlob : ∀ o, ObjUnlocked cfg o → ∀ p v, globVal n t (cfg m) o p = some v →
    (Csim.oracle o).invoked p = some v
  -- Exact invocation status for processes owned by a running simulator `i`.
  hInvRun : ∀ o p i st, simOwner n t p = some i → (cfg m).proc i = .running st →
    (keepInv i o →
      (∀ v, (st.side o).val p = some v → (Csim.oracle o).invoked p = some v) ∧
      (∀ v cont, st.proc p = .waiting o v cont → (Csim.oracle o).invoked p = some v) ∧
      ((st.side o).val p = none → (∀ v cont, st.proc p ≠ .waiting o v cont) →
        (Csim.oracle o).invoked p = none)) ∧
    (¬ keepInv i o → (Csim.oracle o).invoked p = none)
  -- Any process that already wrote `side.val` on `o` and is no longer waiting on `o` completed
  -- delivery on an unlocked object `o`.
  hValUnl : ∀ o p i st, simOwner n t p = some i → (cfg m).proc i = .running st →
    ((st.side o).val p).isSome → (∀ v cont, st.proc p ≠ .waiting o v cont) → ObjUnlocked cfg o
  -- Every recorded response is a canonical weighted-BG view (`RespTagged`).
  hRespTag : ∀ o, RespTagged n t k cfg o (Csim.oracle o)
  -- Any waiting process in a running simulator has not yet received an oracle response.
  hRespWait : ∀ o p i st v cont, simOwner n t p = some i → (cfg m).proc i = .running st →
    st.proc p = .waiting o v cont → (Csim.oracle o).resp p = none
  -- Decisions of `alg3` correspond to decisions of `A` on the same side.
  hDecSome : ∀ i v, (cfg m).decided i = some v →
    ∃ p, simOwner n t p = some i ∧ Csim.decided p = some v
  -- Before simulator `i` decides, no process in `A_i` has decided in `Csim`.
  hDecNone : ∀ i, (cfg m).decided i = none → ∀ p, simOwner n t p = some i → Csim.decided p = none

private theorem simCouple_noOp
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {inp2 : Fin 2 → V} {keepInv : Fin 2 → OId → Prop}
    {cfg : ℕ → SimCfg n RId RVal OId State V} {m : ℕ}
    {Csim : CARWConfig n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V}
    (hC : SimCouple t k A inp2 keepInv cfg m Csim)
    (iAct : Fin 2)
    (hSimMemEq : ∀ r p j, (cfg (m + 1)).mem (.simMem r p) j = (cfg m).mem (.simMem r p) j)
    (hDecEq : (cfg (m + 1)).decided = (cfg m).decided)
    (hOtherProc : ∀ j ≠ iAct, (cfg (m + 1)).proc j = (cfg m).proc j)
    (hActProc : ∀ p st', simOwner n t p = some iAct → (cfg (m + 1)).proc iAct = .running st' →
      st'.mode ≠ .finished →
      Csim.proc p = st'.proc p ∨
      ∃ o v cont s, ¬ keepInv iAct o ∧ st'.proc p = .waiting o v cont ∧
        Csim.proc p = .running s ∧ A.step p s = .invokeOracle o v cont)
    (hGlobNext : ∀ o, ObjUnlocked cfg o → ∀ p v, globVal n t (cfg (m + 1)) o p = some v →
      (Csim.oracle o).invoked p = some v)
    (hActInv : ∀ o p st', simOwner n t p = some iAct → (cfg (m + 1)).proc iAct = .running st' →
      (keepInv iAct o →
        (∀ v, (st'.side o).val p = some v → (Csim.oracle o).invoked p = some v) ∧
        (∀ v cont, st'.proc p = .waiting o v cont → (Csim.oracle o).invoked p = some v) ∧
        ((st'.side o).val p = none → (∀ v cont, st'.proc p ≠ .waiting o v cont) →
          (Csim.oracle o).invoked p = none)) ∧
      (¬ keepInv iAct o → (Csim.oracle o).invoked p = none))
    (hActValUnl : ∀ o p st', simOwner n t p = some iAct → (cfg (m + 1)).proc iAct = .running st' →
      ((st'.side o).val p).isSome → (∀ v cont, st'.proc p ≠ .waiting o v cont) →
      ObjUnlocked cfg o)
    (hActRespWait : ∀ o p st' v cont, simOwner n t p = some iAct →
      (cfg (m + 1)).proc iAct = .running st' → st'.proc p = .waiting o v cont →
      (Csim.oracle o).resp p = none) :
    SimCouple t k A inp2 keepInv cfg (m + 1) Csim := by
  refine ⟨?_, ?_, hC.hInvNoneD, hGlobNext, ?_, ?_, hC.hRespTag, ?_, ?_, ?_⟩
  · intro r p
    rw [hC.hMem r p]
    cases simOwner n t p with
    | none => rfl
    | some j => dsimp only; rw [hSimMemEq r p j]
  · intro p
    cases hOwn : simOwner n t p with
    | none => simpa [hOwn] using hC.hProc p
    | some i =>
        intro st' hi hNF
        by_cases hEq : i = iAct
        · subst hEq; exact hActProc p st' hOwn hi hNF
        · rw [hOtherProc i hEq] at hi
          have hp := hC.hProc p; rw [hOwn] at hp; exact hp st' hi hNF
  · intro o p i st' hOwn hi
    by_cases hEq : i = iAct
    · subst hEq; exact hActInv o p st' hOwn hi
    · rw [hOtherProc i hEq] at hi; exact hC.hInvRun o p i st' hOwn hi
  · intro o p i st' hOwn hi hSome hNW
    by_cases hEq : i = iAct
    · subst hEq; exact hActValUnl o p st' hOwn hi hSome hNW
    · rw [hOtherProc i hEq] at hi; exact hC.hValUnl o p i st' hOwn hi hSome hNW
  · intro o p i st' v cont hOwn hi hW
    by_cases hEq : i = iAct
    · subst hEq; exact hActRespWait o p st' v cont hOwn hi hW
    · rw [hOtherProc i hEq] at hi; exact hC.hRespWait o p i st' v cont hOwn hi hW
  · intro i v hdec; rw [hDecEq] at hdec; exact hC.hDecSome i v hdec
  · intro i hdec; rw [hDecEq] at hdec; exact hC.hDecNone i hdec

private theorem simCouple_noOp_sameProcSide
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {inp2 : Fin 2 → V} {keepInv : Fin 2 → OId → Prop}
    {cfg : ℕ → SimCfg n RId RVal OId State V} {m : ℕ}
    {Csim : CARWConfig n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V}
    (hC : SimCouple t k A inp2 keepInv cfg m Csim)
    {iAct : Fin 2} {st : SimState n OId State V} (hP : (cfg m).proc iAct = .running st)
    (hNF : st.mode ≠ .finished)
    (hSimMemEq : ∀ r p j, (cfg (m + 1)).mem (.simMem r p) j = (cfg m).mem (.simMem r p) j)
    (hDecEq : (cfg (m + 1)).decided = (cfg m).decided)
    (hOtherProc : ∀ j ≠ iAct, (cfg (m + 1)).proc j = (cfg m).proc j)
    (hValEq : ∀ o p, globVal n t (cfg (m + 1)) o p = globVal n t (cfg m) o p)
    (hActSame : ∀ st', (cfg (m + 1)).proc iAct = .running st' →
      st'.proc = st.proc ∧ ∀ o, (st'.side o).val = (st.side o).val) :
    SimCouple t k A inp2 keepInv cfg (m + 1) Csim := by
  refine simCouple_noOp hC iAct hSimMemEq hDecEq hOtherProc ?_ ?_ ?_ ?_ ?_
  · intro p st' hOwn hi _
    obtain ⟨hPr, _⟩ := hActSame st' hi
    rw [hPr]; have hp := hC.hProc p; rw [hOwn] at hp; exact hp st hP hNF
  · intro o hU p v hv; rw [hValEq] at hv; exact hC.hInvGlob o hU p v hv
  · intro o p st' hOwn hi
    obtain ⟨hPr, hSv⟩ := hActSame st' hi
    rw [hPr, hSv o]; exact hC.hInvRun o p iAct st hOwn hP
  · intro o p st' hOwn hi hSome hNW
    obtain ⟨hPr, hSv⟩ := hActSame st' hi
    rw [hPr] at hNW; rw [hSv o] at hSome
    exact hC.hValUnl o p iAct st hOwn hP hSome hNW
  · intro o p st' v cont hOwn hi hW
    obtain ⟨hPr, _⟩ := hActSame st' hi
    rw [hPr] at hW; exact hC.hRespWait o p iAct st v cont hOwn hP hW

private theorem bgDeliver_respTagged [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim}
    {keepInv : Fin 2 → OId → Prop}
    {m : ℕ} {iAct : Fin 2} {st : SimState n OId State V}
    {o : OId} {p : Fin n} {rest : List (Fin n)} {ℓ : ℕ} {S : Finset (Fin n × V)}
    {Csim : CARWConfig n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V}
    (hKeep : ∀ i o, ObjUnlocked (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o → keepInv i o)
    (hC : SimCouple t k A inp2 keepInv (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) m Csim)
    (hP : (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).proc iAct = .running st)
    (hM : st.mode = .bgDeliver o (p :: rest) ℓ S) :
    ∃ vp contp,
      simOwner n t p = some iAct ∧
      st.proc p = .waiting o vp contp ∧
      Csim.proc p = .waiting o vp contp ∧
      (Csim.oracle o).invoked p = some vp ∧
      (Csim.oracle o).resp p = none ∧
      ObjUnlocked (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o ∧
      RespTagged n t k (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o
        ((Csim.oracle o).withResp p S) := by
  let cfg := cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
    (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched
  change ∀ i o, ObjUnlocked cfg o → keepInv i o at hKeep
  change SimCouple t k A inp2 keepInv cfg m Csim at hC
  change (cfg m).proc iAct = .running st at hP
  have hIm : SimInv n t k dflt cfg m := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m
  have hModeM := hIm.hMode iAct st hP
  simp only [ModeInv, hM] at hModeM
  obtain ⟨_, hRem, h1, h2, h3, ⟨jU, hjU⟩, ⟨mr, hmr, hS_eq, hLmr⟩⟩ := hModeM
  have hpInfo := hRem p (by simp)
  obtain ⟨vp, contp, hWp, hValp⟩ := hpInfo.2.2.2
  have hUnl : ObjUnlocked cfg o := ⟨m, jU, hjU⟩
  have hKeepI : keepInv iAct o := hKeep iAct o hUnl
  have hProcEq : Csim.proc p = .waiting o vp contp := by
    have hp := hC.hProc p; rw [hpInfo.1] at hp
    rcases hp st hP (by rw [hM]; intro h; cases h) with hEq | ⟨o', _, _, _, hNK, hW', _, _⟩
    · rw [hEq, hWp]
    · rw [hWp] at hW'; cases hW'; exact absurd hKeepI hNK
  have hInvP : (Csim.oracle o).invoked p = some vp :=
    ((hC.hInvRun o p iAct st hpInfo.1 hP).1 hKeepI).1 vp hValp
  have hRespNone : (Csim.oracle o).resp p = none :=
    hC.hRespWait o p iAct st vp contp hpInfo.1 hP hWp
  have hReadSelf : readBG (cfg m) o iAct = st.side o := by
    simp [readBG, hIm.hSideSync iAct st o hP, SimRVal.getBG]
  have hFrozen : LevelFrozen n t cfg o p m := by
    simp only [LevelFrozen, hpInfo.1, hReadSelf, hValp, Option.isSome_some, true_and]
    intro st' hst'; rw [hP] at hst'; cases hst'; simp [ModeNotOn, hM]
  have hMinLvl : ∀ m', ℓ ≤ globLevel n t (cfg m') o p := by
    intro m'
    by_cases hle : m ≤ m'
    · have hFr := levelFrozen_ge (htk := htk) (hkn := hkn) hFrozen m' hle
      change globLevel n t (cfg m') o p = globLevel n t (cfg m) o p at hFr
      rw [hFr]
      simp [globLevel, hpInfo.1, hReadSelf, hpInfo.2.2.1]
    · have hMono := (hIm.hMono m' (by omega)).1 o p
      have hAtM : globLevel n t (cfg m) o p = ℓ := by
        simp [globLevel, hpInfo.1, hReadSelf, hpInfo.2.2.1]
      omega
  have hCan := wbg_snapshot_canonical (htk := htk) (hkn := hkn) h2 h3 hS_eq
  change ∀ q v, (q, v) ∈ S ↔ q ∈ reachedSet n t cfg o ℓ ∧ ∃ m', globVal n t (cfg m') o q = some v at hCan
  refine ⟨vp, contp, hpInfo.1, hWp, hProcEq, hInvP, hRespNone, hUnl, ?_⟩
  intro q Sq hSq
  by_cases hqp : q = p
  · subst hqp
    simp only [OracleState.withResp, ↓reduceIte, Option.some.injEq] at hSq
    subst hSq
    refine ⟨by simp [OracleState.withResp, hInvP], ?_, ?_, ℓ, h1, h2, h3, hMinLvl, hCan⟩
    · intro v hv
      simp only [OracleState.withResp] at hv
      rw [hInvP] at hv; cases Option.some.inj hv
      exact (hCan q vp).mpr ⟨mem_reachedSet.mpr ⟨mr, le_of_eq (hLmr q (by simp))⟩,
        m, by simp [globVal, hpInfo.1, hReadSelf, hValp]⟩
    · intro r vr hrv
      rw [hS_eq, mem_bgSnapshot_readBG] at hrv
      exact hC.hInvGlob o hUnl r vr ((hIm.hMono mr (by omega)).2.1 o r vr hrv.2)
  · simp only [OracleState.withResp, hqp, ↓reduceIte] at hSq
    exact hC.hRespTag o q Sq hSq

/-- **Master projection theorem:** At every step `m`, `SimCouple` holds for `simCfgAt ... m`, and
whenever `simEv ... m = some e`, `e` is a valid `kisOracleSpec n k` step from `simCfgAt ... m`. -/
theorem simCouple_and_valid [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htk : t ≤ k) (hkn : k < n) (dflt : V)
    (inp2 : Fin 2 → V) (sched : ℕ → StepEvent 2 Empty Empty.elim)
    (keepInv : Fin 2 → OId → Prop) (padSide : Option (Fin 2))
    (hKeep : ∀ i o, ObjUnlocked (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o → keepInv i o)
    (hPad : ∀ i o, padSide = some i → keepInv i o) :
    ∀ m, SimCouple t k A inp2 keepInv (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) m
      (simCfgAt A hHalf (lt_of_le_of_lt htk hkn) k dflt inp2 sched keepInv padSide m) ∧
      ∀ e, simEv A hHalf (lt_of_le_of_lt htk hkn) k dflt inp2 sched keepInv padSide m = some e →
        StepValid (kisOracleSpec n k OId V)
          (simCfgAt A hHalf (lt_of_le_of_lt htk hkn) k dflt inp2 sched keepInv padSide m) e := by
  classical
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let cfg := cfgAt algo (initCARWConfig algo inp2) sched
  let ev := simEv A hHalf htn k dflt inp2 sched keepInv padSide
  let scfg := simCfgAt A hHalf htn k dflt inp2 sched keepInv padSide
  have hEvDef : ∀ m, ev m = simEvOf A hHalf htn keepInv padSide (cfg m) (sched m).actor := fun _ => rfl
  have hValidOf : ∀ m, SimCouple t k A inp2 keepInv cfg m (scfg m) →
      ∀ e, ev m = some e → StepValid (kisOracleSpec n k OId V) (scfg m) e := by
    intro m hC e he
    let iAct := (sched m).actor
    rw [hEvDef m] at he
    change simEvOf A hHalf htn keepInv padSide (cfg m) iAct = some e at he
    dsimp only [simEvOf] at he
    cases hP : (cfg m).proc iAct with
    | waiting oid _ _ => exact Empty.elim oid
    | halted => rw [hP] at he; cases he
    | running st =>
        rw [hP] at he; dsimp only at he
        cases hM : st.mode with
        | finished => rw [hM] at he; cases he
        | checkObj _ _ => rw [hM] at he; cases he
        | bgWrite _ _ _ _ => rw [hM] at he; cases he
        | bgRead _ _ _ _ => rw [hM] at he; cases he
        | bgUnlock _ _ _ _ => rw [hM] at he; cases he
        | idle =>
            rw [hM] at he; dsimp only at he
            cases hPp : st.proc (procOf n t hHalf htn iAct st.rrIdx) with
            | waiting _ _ _ =>
                rw [hPp] at he; dsimp only at he; split_ifs at he; cases he; trivial
            | halted =>
                rw [hPp] at he; dsimp only at he; split_ifs at he; cases he; trivial
            | running s =>
                rw [hPp] at he; dsimp only at he
                cases hAct : A.step (procOf n t hHalf htn iAct st.rrIdx) s with
                | invokeOracle o _ _ =>
                    rw [hAct] at he; dsimp only at he
                    split_ifs at he <;> cases he <;> trivial
                | readSWMR _ _ _ => rw [hAct] at he; cases he; trivial
                | writeSWMR _ _ _ => rw [hAct] at he; cases he; trivial
                | localStep _ => rw [hAct] at he; cases he; trivial
                | decide _ _ => rw [hAct] at he; cases he; trivial
                | done => rw [hAct] at he; cases he; trivial
        | bgDeliver o rem ℓ S =>
            rw [hM] at he
            cases hRL : rem with
            | nil => rw [hRL] at he; cases he
            | cons p rest =>
                rw [hRL] at he; cases Option.some.inj he
                obtain ⟨vp, contp, _, _, hProcEq, hInvP, hRespN, _, hTagNew⟩ :=
                  bgDeliver_respTagged (htk := htk) (hkn := hkn) hKeep hC hP (hRL ▸ hM)
                exact ⟨vp, contp, hProcEq, by rw [hInvP]; rfl, hRespN,
                  isValidKIS_of_respTagged hTagNew⟩
  have hMain : ∀ m, SimCouple t k A inp2 keepInv cfg m (scfg m) := by
    intro m
    induction m with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r p; simp only [scfg, simCfgAt, initCARWConfig]; cases simOwner n t p <;> rfl
        · intro p
          cases hOwn : simOwner n t p with
          | none => rfl
          | some i =>
              intro st hi _
              have hEq : st = algo.init i (inp2 i) := by
                simp only [cfg, cfgAt, initCARWConfig, ProcStatus.running.injEq] at hi; exact hi.symm
              subst hEq; left; simp [scfg, simCfgAt, initCARWConfig, algo, alg3, inpSim, hOwn]
        · intro o p _; rfl
        · intro o _ p v hv
          exfalso
          dsimp [globVal, readBG, cfg, cfgAt, initCARWConfig, algo, alg3, SimRVal.getBG,
            BGSide.empty] at hv
          cases hOwn : simOwner n t p with
          | none => rw [hOwn] at hv; cases hv
          | some _ => rw [hOwn] at hv; cases hv
        · intro o p i st _ hi
          have hEq : st = algo.init i (inp2 i) := by
            simp only [cfg, cfgAt, initCARWConfig, ProcStatus.running.injEq] at hi; exact hi.symm
          subst hEq
          refine ⟨fun _ => ⟨fun _ hv => by simp [algo, alg3, BGSide.empty] at hv,
            fun _ _ hw => by simp [algo, alg3] at hw, fun _ _ => rfl⟩, fun _ => rfl⟩
        · intro o p i st _ hi hSome
          have hEq : st = algo.init i (inp2 i) := by
            simp only [cfg, cfgAt, initCARWConfig, ProcStatus.running.injEq] at hi; exact hi.symm
          subst hEq; simp [algo, alg3, BGSide.empty] at hSome
        · intro o p S hS; simp [scfg, simCfgAt, initCARWConfig, OracleState.empty] at hS
        · intro o p i st _ _ _ _ _; rfl
        · intro i v hdec; simp [cfg, cfgAt, initCARWConfig] at hdec
        · intro _ _ _ _; rfl
    | succ m ih =>
        have hIm : SimInv n t k dflt cfg m := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m
        let iAct := (sched m).actor
        have hEvAct : sched m = .procStep iAct := swmr_event_eq_procStep (sched m)
        have hStepCfg : cfg (m + 1) = stepConfig algo (cfg m) (.procStep iAct) := by
          show stepConfig algo (cfg m) (sched m) = _; rw [hEvAct]
        have hOtherProc : ∀ j ≠ iAct, (cfg (m + 1)).proc j = (cfg m).proc j := by
          intro j hj; rw [hStepCfg]
          exact stepConfig_proc_of_ne algo (cfg m) (.procStep iAct) (by simp [StepEvent.actor, Ne.symm hj])
        cases hP : (cfg m).proc iAct with
        | waiting oid _ _ => exact Empty.elim oid
        | halted =>
            have hEqC : cfg (m + 1) = cfg m := by rw [hStepCfg]; simp [stepConfig, hP]
            have hScfgEq : scfg (m + 1) = scfg m := by
              show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
              have : ev m = none := by simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP]
              rw [this]
            rw [hScfgEq]
            exact simCouple_noOp ih iAct (fun _ _ _ => by rw [hEqC]) (by rw [hEqC]) hOtherProc
              (fun _ _ _ h _ => by rw [hEqC, hP] at h; cases h)
              (fun o hU p v hv => by rw [hEqC] at hv; exact ih.hInvGlob o hU p v hv)
              (fun _ _ _ _ h => by rw [hEqC, hP] at h; cases h)
              (fun _ _ _ _ h => by rw [hEqC, hP] at h; cases h)
              (fun _ _ _ _ _ _ h => by rw [hEqC, hP] at h; cases h)
        | running st =>
            have hReadSelf : ∀ o, readBG (cfg m) o iAct = st.side o := fun o => by
              simp [readBG, hIm.hSideSync iAct st o hP, SimRVal.getBG]
            cases hM : st.mode with
            | finished =>
                have hStep : cfg (m + 1) = { cfg m with
                    proc := fun q => if q = iAct then .halted else (cfg m).proc q } := by
                  rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM]
                have hScfgEq : scfg (m + 1) = scfg m := by
                  show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                  have : ev m = none := by simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM]
                  rw [this]
                rw [hScfgEq]
                exact simCouple_noOp ih iAct (fun _ _ _ => by rw [hStep]) (by rw [hStep]) hOtherProc
                  (fun _ _ _ h _ => by rw [hStep] at h; simp at h)
                  (fun o hU p v hv => by
                    have hEqG : globVal n t (cfg (m + 1)) o p = globVal n t (cfg m) o p := by
                      simp [globVal, readBG, hStep]
                    rw [hEqG] at hv; exact ih.hInvGlob o hU p v hv)
                  (fun _ _ _ _ h => by rw [hStep] at h; simp at h)
                  (fun _ _ _ _ h => by rw [hStep] at h; simp at h)
                  (fun _ _ _ _ _ _ h => by rw [hStep] at h; simp at h)
            | checkObj o p =>
                let ot := readBG (cfg m) o (otherSide iAct)
                let nxt := if ot.unlocked || (st.side o).unlocked then
                    { st with prop := fnUpd st.prop o ((st.prop o).erase p),
                              mode := .bgWrite o {p} false n }
                  else if n - k ≤ (st.prop o).card then
                    { st with prop := fnUpd st.prop o ∅, mode := .bgWrite o (st.prop o) true n }
                  else { st with rrIdx := (st.rrIdx + 1) % (n - t), mode := .idle }
                have hStep : cfg (m + 1) = { cfg m with
                    proc := fun q => if q = iAct then .running nxt else (cfg m).proc q } := by
                  rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, nxt, ot, readBG]
                have hScfgEq : scfg (m + 1) = scfg m := by
                  show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                  have : ev m = none := by simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM]
                  rw [this]
                rw [hScfgEq]
                exact simCouple_noOp_sameProcSide ih hP (by rw [hM]; intro h; cases h)
                  (fun _ _ _ => by rw [hStep]) (by rw [hStep])
                  hOtherProc (fun _ _ => by simp [globVal, readBG, hStep]) (fun st' hi => by
                    rw [hStep] at hi; simp at hi; subst hi
                    exact ⟨by dsimp [nxt]; split_ifs <;> rfl, fun _ => by dsimp [nxt]; split_ifs <;> rfl⟩)
            | bgRead o E isInit ℓ =>
                let ot := readBG (cfg m) o (otherSide iAct)
                let S := bgSnapshot n t dflt iAct (st.side o) ot ℓ
                let nxt := if ℓ ≤ S.card then
                    if isInit then { st with mode := .bgUnlock o E ℓ S }
                    else { st with mode := .bgDeliver o E.toList ℓ S }
                  else { st with mode := .bgWrite o E isInit (ℓ - 1) }
                have hStep : cfg (m + 1) = { cfg m with
                    proc := fun q => if q = iAct then .running nxt else (cfg m).proc q } := by
                  rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, nxt, ot, S, readBG]
                have hScfgEq : scfg (m + 1) = scfg m := by
                  show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                  have : ev m = none := by simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM]
                  rw [this]
                rw [hScfgEq]
                exact simCouple_noOp_sameProcSide ih hP (by rw [hM]; intro h; cases h)
                  (fun _ _ _ => by rw [hStep]) (by rw [hStep])
                  hOtherProc (fun _ _ => by simp [globVal, readBG, hStep]) (fun st' hi => by
                    rw [hStep] at hi; simp at hi; subst hi
                    exact ⟨by dsimp [nxt]; split_ifs <;> rfl, fun _ => by dsimp [nxt]; split_ifs <;> rfl⟩)
            | bgUnlock o E ℓ S =>
                let newSide : BGSide n V := { st.side o with unlocked := true }
                have hStep : cfg (m + 1) = { cfg m with
                    mem := fun r' j => if r' = .bgReg o ∧ j = iAct then .bgVal newSide
                      else (cfg m).mem r' j
                    proc := fun q => if q = iAct then .running
                      { st with side := fnUpd st.side o newSide, mode := .bgDeliver o E.toList ℓ S }
                      else (cfg m).proc q } := by
                  rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, newSide]
                have hScfgEq : scfg (m + 1) = scfg m := by
                  show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                  have : ev m = none := by simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM]
                  rw [this]
                rw [hScfgEq]
                refine simCouple_noOp_sameProcSide ih hP (by rw [hM]; intro h; cases h) (fun _ _ _ => by simp [hStep])
                  (by rw [hStep]) hOtherProc ?_ ?_
                · intro o' q
                  dsimp [globVal]
                  cases hOwn : simOwner n t q with
                  | none => rfl
                  | some j =>
                      dsimp only
                      by_cases hc : o' = o ∧ j = iAct
                      · rcases hc with ⟨rfl, rfl⟩
                        rw [hReadSelf o']
                        simp [readBG, hStep, SimRVal.getBG, newSide]
                      · simp [readBG, hStep, hc]
                · intro st' hi
                  rw [hStep] at hi; simp at hi; subst hi
                  refine ⟨rfl, fun o' => ?_⟩
                  by_cases ho : o' = o
                  · subst ho; simp [fnUpd, newSide]
                  · simp [fnUpd, ho]
            | bgWrite o E isInit ℓ =>
                have hModeM := hIm.hMode iAct st hP
                simp only [ModeInv, hM] at hModeM
                obtain ⟨_, hE, _, _, _⟩ := hModeM
                let cur := st.side o
                let newSide : BGSide n V :=
                  { level := fun q => if q ∈ E then ℓ else cur.level q
                    val := fun q => if q ∈ E then argOfProc st.proc cur.val q else cur.val q
                    unlocked := cur.unlocked }
                have hStep : cfg (m + 1) = { cfg m with
                    mem := fun r' j => if r' = .bgReg o ∧ j = iAct then .bgVal newSide
                      else (cfg m).mem r' j
                    proc := fun q => if q = iAct then .running
                      { st with side := fnUpd st.side o newSide, mode := .bgRead o E isInit ℓ }
                      else (cfg m).proc q } := by
                  rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, cur, newSide]
                have hScfgEq : scfg (m + 1) = scfg m := by
                  show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                  have : ev m = none := by simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM]
                  rw [this]
                rw [hScfgEq]
                refine simCouple_noOp ih iAct (fun _ _ _ => by simp [hStep]) (by rw [hStep])
                  hOtherProc ?_ ?_ ?_ ?_ ?_
                · intro q st' hOwn hi _
                  rw [hStep] at hi; simp at hi; subst hi
                  have hq := ih.hProc q; rw [hOwn] at hq
                  exact hq st hP (by rw [hM]; intro h; cases h)
                · intro o' hU q v hv
                  by_cases hc : o' = o ∧ q ∈ E
                  · rcases hc with ⟨rfl, hqE⟩
                    have hOwn := (hE q hqE).1
                    obtain ⟨v0, c0, hW0, _⟩ := (hE q hqE).2.2.2
                    have hvEq : v0 = v := by
                      simp [globVal, hOwn, readBG, hStep, SimRVal.getBG, newSide, hqE, argOfProc, hW0] at hv
                      exact hv
                    subst hvEq
                    exact ((ih.hInvRun o' q iAct st hOwn hP).1 (hKeep iAct o' hU)).2.1 v0 c0 hW0
                  · have hEqG : globVal n t (cfg (m + 1)) o' q = globVal n t (cfg m) o' q := by
                      dsimp [globVal]
                      cases hOwn : simOwner n t q with
                      | none => rfl
                      | some j =>
                          dsimp only
                          by_cases hj : o' = o ∧ j = iAct
                          · rcases hj with ⟨rfl, rfl⟩
                            have hNotE : q ∉ E := fun hqE => hc ⟨rfl, hqE⟩
                            rw [hReadSelf o']
                            simp [readBG, hStep, SimRVal.getBG, newSide, hNotE, cur]
                          · simp [readBG, hStep, hj]
                    rw [hEqG] at hv; exact ih.hInvGlob o' hU q v hv
                · intro o' q st' hOwn hi
                  rw [hStep] at hi; simp at hi; subst hi
                  have hOld := ih.hInvRun o' q iAct st hOwn hP
                  by_cases ho : o' = o
                  · subst ho
                    refine ⟨fun hK => ⟨?_, (hOld.1 hK).2.1, ?_⟩, hOld.2⟩
                    · intro v hv
                      simp only [fnUpd, ↓reduceIte, newSide] at hv
                      by_cases hqE : q ∈ E
                      · simp only [hqE, ↓reduceIte] at hv
                        obtain ⟨v0, c0, hW0, _⟩ := (hE q hqE).2.2.2
                        simp only [argOfProc, hW0, Option.some.injEq] at hv
                        subst hv
                        exact (hOld.1 hK).2.1 v0 c0 hW0
                      · simp only [hqE, ↓reduceIte] at hv
                        exact (hOld.1 hK).1 v hv
                    · intro hValN hNW
                      simp only [fnUpd, ↓reduceIte, newSide] at hValN
                      by_cases hqE : q ∈ E
                      · obtain ⟨v0, c0, hW0, _⟩ := (hE q hqE).2.2.2
                        exact absurd hW0 (hNW v0 c0)
                      · simp only [hqE, ↓reduceIte] at hValN
                        exact (hOld.1 hK).2.2 hValN hNW
                  · simpa [fnUpd, ho] using hOld
                · intro o' q st' hOwn hi hSome hNW
                  rw [hStep] at hi; simp at hi; subst hi
                  by_cases ho : o' = o
                  · subst ho
                    simp only [fnUpd, ↓reduceIte, newSide] at hSome
                    by_cases hqE : q ∈ E
                    · obtain ⟨v0, c0, hW0, _⟩ := (hE q hqE).2.2.2
                      exact absurd hW0 (hNW v0 c0)
                    · simp only [hqE, ↓reduceIte] at hSome
                      exact ih.hValUnl o' q iAct st hOwn hP hSome hNW
                  · simp only [fnUpd, ho, ↓reduceIte] at hSome
                    exact ih.hValUnl o' q iAct st hOwn hP hSome hNW
                · intro o' q st' v cont hOwn hi hW
                  rw [hStep] at hi; simp at hi; subst hi
                  exact ih.hRespWait o' q iAct st v cont hOwn hP hW
            | bgDeliver o rem ℓ S =>
                cases hRL : rem with
                | nil =>
                    have hStep : cfg (m + 1) = { cfg m with
                        proc := fun q => if q = iAct then
                          .running { st with rrIdx := (st.rrIdx + 1) % (n - t), mode := .idle }
                          else (cfg m).proc q } := by
                      rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRL]
                    have hScfgEq : scfg (m + 1) = scfg m := by
                      show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                      have : ev m = none := by
                        simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, hRL]
                      rw [this]
                    rw [hScfgEq]
                    exact simCouple_noOp_sameProcSide ih hP (by rw [hM]; intro h; cases h) (fun _ _ _ => by rw [hStep])
                      (by rw [hStep]) hOtherProc (fun _ _ => by simp [globVal, readBG, hStep])
                      (fun st' hi => by rw [hStep] at hi; simp at hi; subst hi; exact ⟨rfl, fun _ => rfl⟩)
                | cons p rest =>
                    obtain ⟨vp, contp, hpOwn, hWp, hProcEq, _, _, hUnl, hTagNew⟩ :=
                      bgDeliver_respTagged (htk := htk) (hkn := hkn) hKeep ih hP (hRL ▸ hM)
                    have hStep : cfg (m + 1) = { cfg m with
                        proc := fun q => if q = iAct then .running { st with
                          proc := fnUpd st.proc p (.running (contp S))
                          mode := .bgDeliver o rest ℓ S }
                        else (cfg m).proc q } := by
                      rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRL, hWp]
                    have hEvSome : ev m = some (.oracleStep o p S) := by
                      simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, hRL]
                    have hScfgStep : scfg (m + 1) = { scfg m with
                        proc := fun q => if q = p then .running (contp S) else (scfg m).proc q
                        oracle := fun o' => if o' = o then
                          ((scfg m).oracle o).withResp p S else (scfg m).oracle o' } := by
                      show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                      rw [hEvSome]
                      simp [stepConfig, hProcEq]
                    have hInvEq : ∀ o' q, ((scfg (m + 1)).oracle o').invoked q =
                        ((scfg m).oracle o').invoked q := by
                      intro o' q; rw [hScfgStep]; dsimp only
                      split_ifs with hO
                      · subst hO; rfl
                      · rfl
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro r q; rw [hScfgStep]; dsimp only; rw [ih.hMem r q]
                      cases simOwner n t q <;> simp [hStep]
                    · intro q
                      cases hOwn : simOwner n t q with
                      | none =>
                          have hne : q ≠ p := fun h => by rw [h, hpOwn] at hOwn; cases hOwn
                          rw [hScfgStep]; dsimp only; simp [hne]
                          simpa [hOwn] using ih.hProc q
                      | some i =>
                          intro st' hi hNF
                          by_cases hEq : i = iAct
                          · subst hEq
                            rw [hStep] at hi; simp at hi; subst hi
                            by_cases hqp : q = p
                            · subst hqp; left; rw [hScfgStep]; simp [fnUpd]
                            · rw [hScfgStep]; simp only [hqp, ↓reduceIte, fnUpd]
                              have hq := ih.hProc q; rw [hOwn] at hq
                              exact hq st hP (by rw [hM]; intro h; cases h)
                          · rw [hOtherProc i hEq] at hi
                            have hne : q ≠ p := fun h => by rw [h, hpOwn] at hOwn; exact hEq (Option.some.inj hOwn).symm
                            rw [hScfgStep]; simp only [hne, ↓reduceIte]
                            have hq := ih.hProc q; rw [hOwn] at hq; exact hq st' hi hNF
                    · intro o' q hOwn; rw [hInvEq]; exact ih.hInvNoneD o' q hOwn
                    · intro o' hU q v hv
                      have hEqG : globVal n t (cfg (m + 1)) o' q = globVal n t (cfg m) o' q := by
                        simp [globVal, readBG, hStep]
                      rw [hEqG] at hv; rw [hInvEq]; exact ih.hInvGlob o' hU q v hv
                    · intro o' q i st' hOwn hi
                      rw [hInvEq]
                      by_cases hEq : i = iAct
                      · subst hEq
                        rw [hStep] at hi; simp at hi; subst hi
                        have hOld := ih.hInvRun o' q iAct st hOwn hP
                        by_cases hqp : q = p
                        · subst hqp
                          refine ⟨fun hK => ⟨(hOld.1 hK).1,
                            fun _ _ hw => by simp [fnUpd] at hw,
                            fun hValN _ => ?_⟩, hOld.2⟩
                          by_cases ho : o' = o
                          · subst ho
                            have hModeM := hIm.hMode iAct st hP
                            simp only [ModeInv, hM] at hModeM
                            obtain ⟨_, _, _, hValp⟩ := (hModeM.2.1 q (by simp [hRL])).2.2.2
                            rw [hValp] at hValN; cases hValN
                          · exact (hOld.1 hK).2.2 hValN (fun v' c' hw => by rw [hWp] at hw; cases hw; exact ho rfl)
                        · simpa [fnUpd, hqp] using hOld
                      · rw [hOtherProc i hEq] at hi; exact ih.hInvRun o' q i st' hOwn hi
                    · intro o' q i st' hOwn hi hSome hNW
                      by_cases hEq : i = iAct
                      · subst hEq
                        rw [hStep] at hi; simp at hi; subst hi
                        by_cases hqp : q = p
                        · subst hqp
                          by_cases ho : o' = o
                          · subst ho; exact hUnl
                          · exact ih.hValUnl o' q iAct st hOwn hP hSome
                              (fun v' c' hw => by rw [hWp] at hw; cases hw; exact ho rfl)
                        · simp only [fnUpd, hqp, ↓reduceIte] at hNW
                          exact ih.hValUnl o' q iAct st hOwn hP hSome hNW
                      · rw [hOtherProc i hEq] at hi; exact ih.hValUnl o' q i st' hOwn hi hSome hNW
                    · intro o'
                      rw [hScfgStep]; dsimp only
                      split_ifs with hO
                      · subst hO; exact hTagNew
                      · exact ih.hRespTag o'
                    · intro o' q i st' v cont hOwn hi hW
                      have hneP : q ≠ p ∨ o' ≠ o := by
                        by_cases hqp : q = p
                        · subst hqp
                          by_cases hEq : i = iAct
                          · subst hEq; rw [hStep] at hi; simp at hi; subst hi; simp [fnUpd] at hW
                          · rw [hpOwn] at hOwn; exact absurd (Option.some.inj hOwn).symm hEq
                        · exact Or.inl hqp
                      rw [hScfgStep]; dsimp only
                      split_ifs with hO
                      · subst hO
                        have hqp : q ≠ p := by rcases hneP with h | h; exact h; exact absurd rfl h
                        simp only [OracleState.withResp, hqp, ↓reduceIte]
                        by_cases hEq : i = iAct
                        · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                          simp only [fnUpd, hqp, ↓reduceIte] at hW
                          exact ih.hRespWait o' q iAct st v cont hOwn hP hW
                        · rw [hOtherProc i hEq] at hi; exact ih.hRespWait o' q i st' v cont hOwn hi hW
                      · by_cases hEq : i = iAct
                        · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                          by_cases hqp : q = p
                          · subst hqp; simp [fnUpd] at hW
                          · simp only [fnUpd, hqp, ↓reduceIte] at hW
                            exact ih.hRespWait o' q iAct st v cont hOwn hP hW
                        · rw [hOtherProc i hEq] at hi; exact ih.hRespWait o' q i st' v cont hOwn hi hW
                    · intro i v hdec; rw [hStep] at hdec; rw [hScfgStep]; exact ih.hDecSome i v hdec
                    · intro i hdec; rw [hStep] at hdec; rw [hScfgStep]; exact ih.hDecNone i hdec
            | idle =>
                let p := procOf n t hHalf htn iAct st.rrIdx
                have hpOwn : simOwner n t p = some iAct := simOwner_procOf n t hHalf htn iAct st.rrIdx
                cases hPp : st.proc p with
                | halted =>
                    have hStep : cfg (m + 1) = { cfg m with
                        proc := fun q => if q = iAct then
                          .running { st with rrIdx := (st.rrIdx + 1) % (n - t) }
                          else (cfg m).proc q } := by
                      rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp]
                    have hScfgEq : scfg (m + 1) = scfg m := by
                      show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                      by_cases hPadI : padSide = some iAct
                      · have hEvP : ev m = some (.procStep p) := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hPadI]
                        have hCsimH : (scfg m).proc p = .halted := by
                          have hp := ih.hProc p; rw [hpOwn] at hp
                          rcases hp st hP (by rw [hM]; intro h; cases h) with hEq | ⟨_, _, _, _, _, hW', _, _⟩
                          · rw [hEq, hPp]
                          · rw [hPp] at hW'; cases hW'
                        rw [hEvP]; simp [stepConfig, hCsimH]
                      · have hEvN : ev m = none := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hPadI]
                        rw [hEvN]
                    rw [hScfgEq]
                    exact simCouple_noOp_sameProcSide ih hP (by rw [hM]; intro h; cases h) (fun _ _ _ => by rw [hStep])
                      (by rw [hStep]) hOtherProc (fun _ _ => by simp [globVal, readBG, hStep])
                      (fun st' hi => by rw [hStep] at hi; simp at hi; subst hi; exact ⟨rfl, fun _ => rfl⟩)
                | waiting ow vw cw =>
                    have hStep : cfg (m + 1) = { cfg m with
                        proc := fun q => if q = iAct then .running { st with mode := .checkObj ow p }
                          else (cfg m).proc q } := by
                      rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp]
                    have hScfgEq : scfg (m + 1) = scfg m := by
                      show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                      by_cases hPadI : padSide = some iAct
                      · have hEvP : ev m = some (.procStep p) := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hPadI]
                        have hCsimW : (scfg m).proc p = .waiting ow vw cw := by
                          have hp := ih.hProc p; rw [hpOwn] at hp
                          rcases hp st hP (by rw [hM]; intro h; cases h) with hEq | ⟨o', _, _, _, hNK, hW', _, _⟩
                          · rw [hEq, hPp]
                          · rw [hPp] at hW'; cases hW'; exact absurd (hPad iAct ow hPadI) hNK
                        rw [hEvP]; simp [stepConfig, hCsimW]
                      · have hEvN : ev m = none := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hPadI]
                        rw [hEvN]
                    rw [hScfgEq]
                    exact simCouple_noOp_sameProcSide ih hP (by rw [hM]; intro h; cases h) (fun _ _ _ => by rw [hStep])
                      (by rw [hStep]) hOtherProc (fun _ _ => by simp [globVal, readBG, hStep])
                      (fun st' hi => by rw [hStep] at hi; simp at hi; subst hi; exact ⟨rfl, fun _ => rfl⟩)
                | running s =>
                    have hCsimRun : (scfg m).proc p = .running s := by
                      have hp := ih.hProc p; rw [hpOwn] at hp
                      rcases hp st hP (by rw [hM]; intro h; cases h) with hEq | ⟨_, _, _, _, _, hW', _, _⟩
                      · rw [hEq, hPp]
                      · rw [hPp] at hW'; cases hW'
                    -- Helper for idle actions of `p` that step `A` without touching oracles or decided
                    have hIdleProcStep : ∀ (nextP : ProcStatus OId (fun _ => V)
                          (fun _ => Finset (Fin n × V)) State),
                        (∀ o v cont, nextP ≠ .waiting o v cont) →
                        (∀ r q, (scfg (m + 1)).mem r q =
                          match simOwner n t q with
                          | some j => ((cfg (m + 1)).mem (.simMem r q) j).getMem (A.initMem r q)
                          | none => A.initMem r q) →
                        (scfg (m + 1)).proc = (fun q => if q = p then nextP else (scfg m).proc q) →
                        (scfg (m + 1)).oracle = (scfg m).oracle →
                        (scfg (m + 1)).decided = (scfg m).decided →
                        (cfg (m + 1)).decided = (cfg m).decided →
                        (∀ o j, (cfg (m + 1)).mem (.bgReg o) j = (cfg m).mem (.bgReg o) j) →
                        (cfg (m + 1)).proc iAct = .running
                          { st with rrIdx := (st.rrIdx + 1) % (n - t), proc := fnUpd st.proc p nextP } →
                        SimCouple t k A inp2 keepInv cfg (m + 1) (scfg (m + 1)) := by
                      intro nextP hNW hMemN hProcN hOrN hDecN hDecCfg hBGEq hProcCfg
                      refine ⟨hMemN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · intro q
                        cases hOwn : simOwner n t q with
                        | none =>
                            have hne : q ≠ p := fun h => by rw [h, hpOwn] at hOwn; cases hOwn
                            rw [hProcN]; simp only [hne, ↓reduceIte]
                            simpa [hOwn] using ih.hProc q
                        | some i =>
                            intro st' hi hNF
                            by_cases hEq : i = iAct
                            · subst hEq; rw [hProcCfg] at hi; cases hi
                              by_cases hqp : q = p
                              · subst hqp; left; rw [hProcN]; simp [fnUpd]
                              · rw [hProcN]; simp only [hqp, ↓reduceIte, fnUpd]
                                have hq := ih.hProc q; rw [hOwn] at hq
                                exact hq st hP (by rw [hM]; intro h; cases h)
                            · rw [hOtherProc i hEq] at hi
                              have hne : q ≠ p := fun h => by
                                rw [h, hpOwn] at hOwn; exact hEq (Option.some.inj hOwn).symm
                              rw [hProcN]; simp only [hne, ↓reduceIte]
                              have hq := ih.hProc q; rw [hOwn] at hq; exact hq st' hi hNF
                      · intro o q hOwn; rw [hOrN]; exact ih.hInvNoneD o q hOwn
                      · intro o hU q v hv
                        have hEqG : globVal n t (cfg (m + 1)) o q = globVal n t (cfg m) o q := by
                          dsimp [globVal]; cases simOwner n t q <;> simp [readBG, hBGEq]
                        rw [hEqG] at hv; rw [hOrN]; exact ih.hInvGlob o hU q v hv
                      · intro o q i st' hOwn hi
                        rw [hOrN]
                        by_cases hEq : i = iAct
                        · subst hEq; rw [hProcCfg] at hi; cases hi
                          have hOld := ih.hInvRun o q iAct st hOwn hP
                          by_cases hqp : q = p
                          · subst hqp
                            refine ⟨fun hK => ⟨(hOld.1 hK).1,
                              fun v' c' hw => by simp [fnUpd] at hw; exact absurd hw (hNW o v' c'),
                              fun hValN _ => (hOld.1 hK).2.2 hValN
                                (fun _ _ hw => by rw [hPp] at hw; cases hw)⟩, hOld.2⟩
                          · simpa [fnUpd, hqp] using hOld
                        · rw [hOtherProc i hEq] at hi; exact ih.hInvRun o q i st' hOwn hi
                      · intro o q i st' hOwn hi hSome hNW'
                        by_cases hEq : i = iAct
                        · subst hEq; rw [hProcCfg] at hi; cases hi
                          by_cases hqp : q = p
                          · subst hqp
                            exact ih.hValUnl o p iAct st hOwn hP hSome
                              (fun _ _ hw => by rw [hPp] at hw; cases hw)
                          · simp only [fnUpd, hqp, ↓reduceIte] at hNW'
                            exact ih.hValUnl o q iAct st hOwn hP hSome hNW'
                        · rw [hOtherProc i hEq] at hi; exact ih.hValUnl o q i st' hOwn hi hSome hNW'
                      · intro o; rw [hOrN]; exact ih.hRespTag o
                      · intro o q i st' v cont hOwn hi hW
                        rw [hOrN]
                        by_cases hEq : i = iAct
                        · subst hEq; rw [hProcCfg] at hi; cases hi
                          by_cases hqp : q = p
                          · subst hqp; simp [fnUpd] at hW; exact absurd hW (hNW o v cont)
                          · simp only [fnUpd, hqp, ↓reduceIte] at hW
                            exact ih.hRespWait o q iAct st v cont hOwn hP hW
                        · rw [hOtherProc i hEq] at hi; exact ih.hRespWait o q i st' v cont hOwn hi hW
                      · intro i v hdec; rw [hDecCfg] at hdec; rw [hDecN]; exact ih.hDecSome i v hdec
                      · intro i hdec; rw [hDecCfg] at hdec; rw [hDecN]; exact ih.hDecNone i hdec
                    cases hAct : A.step p s with
                    | readSWMR r target cont =>
                        have hEvP : ev m = some (.procStep p) := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hAct]
                        have hScfgS : scfg (m + 1) = { scfg m with
                            proc := fun q => if q = p then .running (cont ((scfg m).mem r target))
                              else (scfg m).proc q } := by
                          show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                          rw [hEvP]; simp [stepConfig, hCsimRun, hAct]
                        have hMemT := ih.hMem r target
                        cases hOwnT : simOwner n t target with
                        | none =>
                            rw [hOwnT] at hMemT
                            have hStep : cfg (m + 1) = { cfg m with
                                proc := fun q => if q = iAct then .running { st with
                                  rrIdx := (st.rrIdx + 1) % (n - t)
                                  proc := fnUpd st.proc p (.running (cont (A.initMem r target))) }
                                else (cfg m).proc q } := by
                              rw [hStepCfg]
                              simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                            exact hIdleProcStep (.running (cont (A.initMem r target)))
                              (fun _ _ _ h => by cases h)
                              (fun r' q => by
                                rw [hScfgS]; dsimp only; rw [ih.hMem r' q]
                                cases simOwner n t q <;> simp [hStep])
                              (by rw [hScfgS, hMemT]) (by rw [hScfgS]) (by rw [hScfgS])
                              (by rw [hStep]) (fun _ _ => by rw [hStep]) (by rw [hStep]; simp)
                        | some j =>
                            rw [hOwnT] at hMemT
                            have hStep : cfg (m + 1) = { cfg m with
                                proc := fun q => if q = iAct then .running { st with
                                  rrIdx := (st.rrIdx + 1) % (n - t)
                                  proc := fnUpd st.proc p (.running (cont (((cfg m).mem (.simMem r target) j).getMem
                                    (A.initMem r target)))) }
                                else (cfg m).proc q } := by
                              rw [hStepCfg]
                              simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                            exact hIdleProcStep (.running (cont (((cfg m).mem (.simMem r target) j).getMem
                                (A.initMem r target))))
                              (fun _ _ _ h => by cases h)
                              (fun r' q => by
                                rw [hScfgS]; dsimp only; rw [ih.hMem r' q]
                                cases simOwner n t q <;> simp [hStep])
                              (by rw [hScfgS, hMemT]) (by rw [hScfgS]) (by rw [hScfgS])
                              (by rw [hStep]) (fun _ _ => by rw [hStep]) (by rw [hStep]; simp)
                    | writeSWMR r val next =>
                        have hEvP : ev m = some (.procStep p) := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hAct]
                        have hScfgS : scfg (m + 1) = { scfg m with
                            mem := fun r' q => if r' = r ∧ q = p then val else (scfg m).mem r' q
                            proc := fun q => if q = p then .running next else (scfg m).proc q } := by
                          show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                          rw [hEvP]; simp [stepConfig, hCsimRun, hAct]
                        have hStep : cfg (m + 1) = { cfg m with
                            mem := fun r' j => if r' = .simMem r p ∧ j = iAct then .memVal val
                              else (cfg m).mem r' j
                            proc := fun q => if q = iAct then .running { st with
                              rrIdx := (st.rrIdx + 1) % (n - t)
                              proc := fnUpd st.proc p (.running next) }
                            else (cfg m).proc q } := by
                          rw [hStepCfg]
                          simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                        refine hIdleProcStep (.running next) (fun _ _ _ h => by cases h)
                          ?_ (by rw [hScfgS]) (by rw [hScfgS]) (by rw [hScfgS])
                          (by rw [hStep]) (fun _ _ => by simp [hStep]) (by rw [hStep]; simp)
                        intro r' q
                        rw [hScfgS]; dsimp only
                        by_cases hc : r' = r ∧ q = p
                        · rcases hc with ⟨rfl, rfl⟩
                          simp [hpOwn, hStep, SimRVal.getMem]
                        · simp only [hc, ↓reduceIte, ih.hMem r' q]
                          cases hOwn : simOwner n t q with
                          | none => rfl
                          | some j =>
                              simp [hStep, hc]
                    | localStep next =>
                        have hEvP : ev m = some (.procStep p) := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hAct]
                        have hScfgS : scfg (m + 1) = { scfg m with
                            proc := fun q => if q = p then .running next else (scfg m).proc q } := by
                          show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                          rw [hEvP]; simp [stepConfig, hCsimRun, hAct]
                        have hStep : cfg (m + 1) = { cfg m with
                            proc := fun q => if q = iAct then .running { st with
                              rrIdx := (st.rrIdx + 1) % (n - t)
                              proc := fnUpd st.proc p (.running next) }
                            else (cfg m).proc q } := by
                          rw [hStepCfg]
                          simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                        exact hIdleProcStep (.running next) (fun _ _ _ h => by cases h)
                          (fun r' q => by
                            rw [hScfgS]; dsimp only; rw [ih.hMem r' q]
                            cases simOwner n t q <;> simp [hStep])
                          (by rw [hScfgS]) (by rw [hScfgS]) (by rw [hScfgS])
                          (by rw [hStep]) (fun _ _ => by rw [hStep]) (by rw [hStep]; simp)
                    | done =>
                        have hEvP : ev m = some (.procStep p) := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hAct]
                        have hScfgS : scfg (m + 1) = { scfg m with
                            proc := fun q => if q = p then .halted else (scfg m).proc q } := by
                          show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                          rw [hEvP]; simp [stepConfig, hCsimRun, hAct]
                        have hStep : cfg (m + 1) = { cfg m with
                            proc := fun q => if q = iAct then .running { st with
                              rrIdx := (st.rrIdx + 1) % (n - t)
                              proc := fnUpd st.proc p .halted }
                            else (cfg m).proc q } := by
                          rw [hStepCfg]
                          simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                        exact hIdleProcStep .halted (fun _ _ _ h => by cases h)
                          (fun r' q => by
                            rw [hScfgS]; dsimp only; rw [ih.hMem r' q]
                            cases simOwner n t q <;> simp [hStep])
                          (by rw [hScfgS]) (by rw [hScfgS]) (by rw [hScfgS])
                          (by rw [hStep]) (fun _ _ => by rw [hStep]) (by rw [hStep]; simp)
                    | decide out next =>
                        have hEvP : ev m = some (.procStep p) := by
                          simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hAct]
                        have hScfgS : scfg (m + 1) = { scfg m with
                            decided := fun q => if q = p then writeOnce ((scfg m).decided p) out
                              else (scfg m).decided q
                            proc := fun q => if q = p then .running next else (scfg m).proc q } := by
                          show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                          rw [hEvP]; simp [stepConfig, hCsimRun, hAct]
                        have hStep : cfg (m + 1) = { cfg m with
                            decided := fun q => if q = iAct then writeOnce ((cfg m).decided iAct) out
                              else (cfg m).decided q
                            proc := fun q => if q = iAct then .running { st with mode := .finished }
                              else (cfg m).proc q } := by
                          rw [hStepCfg]
                          simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                        · intro r' q; rw [hScfgS]; dsimp only; rw [ih.hMem r' q]
                          cases simOwner n t q <;> simp [hStep]
                        · intro q
                          cases hOwn : simOwner n t q with
                          | none =>
                              have hne : q ≠ p := fun h => by rw [h, hpOwn] at hOwn; cases hOwn
                              rw [hScfgS]; simp only [hne, ↓reduceIte]; simpa [hOwn] using ih.hProc q
                          | some i =>
                              intro st' hi hNF
                              by_cases hEq : i = iAct
                              · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                                exact absurd rfl hNF
                              · rw [hOtherProc i hEq] at hi
                                have hne : q ≠ p := fun h => by
                                  rw [h, hpOwn] at hOwn; exact hEq (Option.some.inj hOwn).symm
                                rw [hScfgS]; simp only [hne, ↓reduceIte]
                                have hq := ih.hProc q; rw [hOwn] at hq; exact hq st' hi hNF
                        · intro o q hOwn; rw [hScfgS]; exact ih.hInvNoneD o q hOwn
                        · intro o hU q v hv
                          have hEqG : globVal n t (cfg (m + 1)) o q = globVal n t (cfg m) o q := by
                            simp [globVal, readBG, hStep]
                          rw [hEqG] at hv; rw [hScfgS]; exact ih.hInvGlob o hU q v hv
                        · intro o q i st' hOwn hi
                          rw [hScfgS]
                          by_cases hEq : i = iAct
                          · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                            exact ih.hInvRun o q iAct st hOwn hP
                          · rw [hOtherProc i hEq] at hi; exact ih.hInvRun o q i st' hOwn hi
                        · intro o q i st' hOwn hi hSome hNW
                          by_cases hEq : i = iAct
                          · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                            exact ih.hValUnl o q iAct st hOwn hP hSome hNW
                          · rw [hOtherProc i hEq] at hi; exact ih.hValUnl o q i st' hOwn hi hSome hNW
                        · intro o; rw [hScfgS]; exact ih.hRespTag o
                        · intro o q i st' v cont hOwn hi hW
                          rw [hScfgS]
                          by_cases hEq : i = iAct
                          · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                            exact ih.hRespWait o q iAct st v cont hOwn hP hW
                          · rw [hOtherProc i hEq] at hi; exact ih.hRespWait o q i st' v cont hOwn hi hW
                        · intro i v hdec
                          rw [hStep] at hdec; dsimp only at hdec
                          by_cases hEq : i = iAct
                          · subst hEq
                            simp only [↓reduceIte] at hdec
                            cases hOldD : (cfg m).decided iAct with
                            | some v0 =>
                                rw [hOldD, writeOnce_some] at hdec
                                obtain rfl : v0 = v := Option.some.inj hdec
                                obtain ⟨q0, hq0Own, hq0Dec⟩ := ih.hDecSome iAct v0 hOldD
                                refine ⟨q0, hq0Own, ?_⟩
                                rw [hScfgS]; dsimp only
                                split_ifs with hqp
                                · subst hqp; rw [hq0Dec]; rfl
                                · exact hq0Dec
                            | none =>
                                rw [hOldD, writeOnce_none] at hdec; cases Option.some.inj hdec
                                have hpDecNone := ih.hDecNone iAct hOldD p hpOwn
                                refine ⟨p, hpOwn, ?_⟩
                                rw [hScfgS]; simp [hpDecNone]
                          · simp only [hEq, ↓reduceIte] at hdec
                            obtain ⟨q0, hq0Own, hq0Dec⟩ := ih.hDecSome i v hdec
                            have hne : q0 ≠ p := fun h => by
                              rw [h, hpOwn] at hq0Own; exact hEq (Option.some.inj hq0Own).symm
                            exact ⟨q0, hq0Own, by rw [hScfgS]; simp [hne, hq0Dec]⟩
                        · intro i hdec q hqOwn
                          rw [hStep] at hdec; dsimp only at hdec
                          by_cases hEq : i = iAct
                          · subst hEq; simp only [↓reduceIte] at hdec
                            cases hOldD : (cfg m).decided iAct <;> simp [hOldD] at hdec
                          · simp only [hEq, ↓reduceIte] at hdec
                            have hne : q ≠ p := fun h => by
                              rw [h, hpOwn] at hqOwn; exact hEq (Option.some.inj hqOwn).symm
                            rw [hScfgS]; simp [hne, ih.hDecNone i hdec q hqOwn]
                    | invokeOracle o v cont =>
                        by_cases hDup : ((st.side o).val p).isSome
                        · have hUnl : ObjUnlocked cfg o :=
                            ih.hValUnl o p iAct st hpOwn hP hDup (fun _ _ hw => by rw [hPp] at hw; cases hw)
                          have hKeepI : keepInv iAct o := hKeep iAct o hUnl
                          obtain ⟨vOld, hvOld⟩ := Option.isSome_iff_exists.mp hDup
                          have hInvSome : ((scfg m).oracle o).invoked p = some vOld :=
                            ((ih.hInvRun o p iAct st hpOwn hP).1 hKeepI).1 vOld hvOld
                          have hEvP : ev m = some (.procStep p) := by
                            simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p, hPp, hAct, hDup]
                          have hScfgS : scfg (m + 1) = { scfg m with
                              proc := fun q => if q = p then .halted else (scfg m).proc q } := by
                            show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                            rw [hEvP]; simp [stepConfig, hCsimRun, hAct, hInvSome]
                          have hStep : cfg (m + 1) = { cfg m with
                              proc := fun q => if q = iAct then .running { st with
                                rrIdx := (st.rrIdx + 1) % (n - t)
                                proc := fnUpd st.proc p .halted }
                              else (cfg m).proc q } := by
                            rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                          exact hIdleProcStep .halted (fun _ _ _ h => by cases h)
                            (fun r' q => by
                              rw [hScfgS]; dsimp only; rw [ih.hMem r' q]
                              cases simOwner n t q <;> simp [hStep])
                            (by rw [hScfgS]) (by rw [hScfgS]) (by rw [hScfgS])
                            (by rw [hStep]) (fun _ _ => by rw [hStep]) (by rw [hStep]; simp)
                        · have hValNone : (st.side o).val p = none := by
                            cases hv : (st.side o).val p with
                            | none => rfl
                            | some _ => rw [hv] at hDup; simp at hDup
                          have hStep : cfg (m + 1) = { cfg m with
                              proc := fun q => if q = iAct then .running { st with
                                proc := fnUpd st.proc p (.waiting o v cont)
                                prop := fnUpd st.prop o (insert p (st.prop o))
                                mode := .checkObj o p }
                              else (cfg m).proc q } := by
                            rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                          by_cases hKeepI : keepInv iAct o
                          · have hInvNone : ((scfg m).oracle o).invoked p = none :=
                              ((ih.hInvRun o p iAct st hpOwn hP).1 hKeepI).2.2 hValNone
                                (fun _ _ hw => by rw [hPp] at hw; cases hw)
                            have hEvP : ev m = some (.procStep p) := by
                              simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p,
                                hPp, hAct, hDup, hKeepI]
                            have hScfgS : scfg (m + 1) = { scfg m with
                                proc := fun q => if q = p then .waiting o v cont else (scfg m).proc q
                                oracle := fun o' => if o' = o then
                                  ((scfg m).oracle o).withInvoked p v else (scfg m).oracle o' } := by
                              show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                              rw [hEvP]; simp [stepConfig, hCsimRun, hAct, hInvNone]
                            have hRespEq : ∀ o' q, ((scfg (m + 1)).oracle o').resp q =
                                ((scfg m).oracle o').resp q := by
                              intro o' q; rw [hScfgS]; dsimp only
                              split_ifs with hO
                              · subst hO; rfl
                              · rfl
                            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                            · intro r' q; rw [hScfgS]; dsimp only; rw [ih.hMem r' q]
                              cases simOwner n t q <;> simp [hStep]
                            · intro q
                              cases hOwn : simOwner n t q with
                              | none =>
                                  have hne : q ≠ p := fun h => by rw [h, hpOwn] at hOwn; cases hOwn
                                  rw [hScfgS]; simp only [hne, ↓reduceIte]; simpa [hOwn] using ih.hProc q
                              | some i =>
                                  intro st' hi hNF
                                  by_cases hEq : i = iAct
                                  · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                                    by_cases hqp : q = p
                                    · subst hqp; left; rw [hScfgS]; simp [fnUpd]
                                    · rw [hScfgS]; simp only [hqp, ↓reduceIte, fnUpd]
                                      have hq := ih.hProc q; rw [hOwn] at hq
                                      exact hq st hP (by rw [hM]; intro h; cases h)
                                  · rw [hOtherProc i hEq] at hi
                                    have hne : q ≠ p := fun h => by
                                      rw [h, hpOwn] at hOwn; exact hEq (Option.some.inj hOwn).symm
                                    rw [hScfgS]; simp only [hne, ↓reduceIte]
                                    have hq := ih.hProc q; rw [hOwn] at hq; exact hq st' hi hNF
                            · intro o' q hOwn
                              have hne : q ≠ p := fun h => by rw [h, hpOwn] at hOwn; cases hOwn
                              rw [hScfgS]; dsimp only
                              split_ifs with hO
                              · subst hO; simp [OracleState.withInvoked, hne, ih.hInvNoneD o' q hOwn]
                              · exact ih.hInvNoneD o' q hOwn
                            · intro o' hU q v' hv
                              have hEqG : globVal n t (cfg (m + 1)) o' q = globVal n t (cfg m) o' q := by
                                simp [globVal, readBG, hStep]
                              rw [hEqG] at hv
                              have hOld := ih.hInvGlob o' hU q v' hv
                              rw [hScfgS]; dsimp only
                              split_ifs with hO
                              · subst hO
                                have hne : q ≠ p := by
                                  intro hEq; subst hEq; rw [hInvNone] at hOld; cases hOld
                                simp [OracleState.withInvoked, hne, hOld]
                              · exact hOld
                            · intro o' q i st' hOwn hi
                              have hInvUpd : ∀ {x}, (x ≠ p ∨ o' ≠ o) →
                                  ((scfg (m + 1)).oracle o').invoked x = ((scfg m).oracle o').invoked x := by
                                intro x hx; rw [hScfgS]; dsimp only
                                split_ifs with hO
                                · subst hO
                                  have hx' : x ≠ p := by rcases hx with h | h; exact h; exact absurd rfl h
                                  simp [OracleState.withInvoked, hx']
                                · rfl
                              by_cases hEq : i = iAct
                              · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                                have hOld := ih.hInvRun o' q iAct st hOwn hP
                                by_cases hc : q = p ∧ o' = o
                                · rcases hc with ⟨rfl, rfl⟩
                                  have hInvNow : ((scfg (m + 1)).oracle o').invoked p = some v := by
                                    rw [hScfgS]; simp [OracleState.withInvoked]
                                  refine ⟨fun _ => ⟨fun _ hv => (by rw [hValNone] at hv; cases hv),
                                    fun v' c' hw => (by
                                      simp only [fnUpd, ↓reduceIte, ProcStatus.waiting.injEq] at hw
                                      obtain ⟨_, rfl, _⟩ := hw; exact hInvNow),
                                    fun _ hNW => absurd (by simp [fnUpd]) (hNW v cont)⟩,
                                    fun hNK => absurd hKeepI hNK⟩
                                · have hne : q ≠ p ∨ o' ≠ o := by
                                    by_cases hqp : q = p
                                    · right; exact fun ho => hc ⟨hqp, ho⟩
                                    · left; exact hqp
                                  rw [hInvUpd hne]
                                  by_cases hqp : q = p
                                  · subst hqp
                                    have ho : o' ≠ o := fun h => hc ⟨rfl, h⟩
                                    refine ⟨fun hK => ⟨(hOld.1 hK).1,
                                      fun v' c' hw => (by simp [fnUpd] at hw; exact absurd hw.1 ho.symm),
                                      fun hVN _ => (hOld.1 hK).2.2 hVN
                                        (fun _ _ hw => by rw [hPp] at hw; cases hw)⟩, hOld.2⟩
                                  · simpa [fnUpd, hqp] using hOld
                              · rw [hOtherProc i hEq] at hi
                                have hne : q ≠ p := fun h => by
                                  rw [h, hpOwn] at hOwn; exact hEq (Option.some.inj hOwn).symm
                                rw [hInvUpd (Or.inl hne)]
                                exact ih.hInvRun o' q i st' hOwn hi
                            · intro o' q i st' hOwn hi hSome hNW
                              by_cases hEq : i = iAct
                              · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                                by_cases hqp : q = p
                                · subst hqp
                                  exact ih.hValUnl o' p iAct st hOwn hP hSome
                                    (fun _ _ hw => by rw [hPp] at hw; cases hw)
                                · simp only [fnUpd, hqp, ↓reduceIte] at hNW
                                  exact ih.hValUnl o' q iAct st hOwn hP hSome hNW
                              · rw [hOtherProc i hEq] at hi; exact ih.hValUnl o' q i st' hOwn hi hSome hNW
                            · intro o' q Sq hSq
                              rw [hRespEq] at hSq
                              obtain ⟨hI1, hI2, hI3, ℓ', h1', h2', h3', h4', h5'⟩ := ih.hRespTag o' q Sq hSq
                              have hInvMono : ∀ r vr, ((scfg m).oracle o').invoked r = some vr →
                                  ((scfg (m + 1)).oracle o').invoked r = some vr := by
                                intro r vr hvr
                                rw [hScfgS]; dsimp only
                                split_ifs with hO
                                · subst hO
                                  have hne : r ≠ p := by
                                    intro hEq; subst hEq; rw [hInvNone] at hvr; cases hvr
                                  simp [OracleState.withInvoked, hne, hvr]
                                · exact hvr
                              obtain ⟨vq, hvq⟩ := Option.isSome_iff_exists.mp hI1
                              refine ⟨by rw [hInvMono q vq hvq]; rfl, ?_, ?_, ℓ', h1', h2', h3', h4', h5'⟩
                              · intro v' hv'
                                have hvq' := hInvMono q vq hvq
                                rw [hvq'] at hv'; cases Option.some.inj hv'
                                exact hI2 vq hvq
                              · intro r vr hrv
                                exact hInvMono r vr (hI3 r vr hrv)
                            · intro o' q i st' v' c' hOwn hi hW
                              rw [hRespEq]
                              by_cases hEq : i = iAct
                              · subst hEq; rw [hStep] at hi; simp at hi; subst hi
                                by_cases hqp : q = p
                                · subst hqp
                                  simp only [fnUpd, ↓reduceIte, ProcStatus.waiting.injEq] at hW
                                  obtain ⟨rfl, _, _⟩ := hW
                                  cases hr : ((scfg m).oracle o).resp p with
                                  | none => rfl
                                  | some Sq =>
                                      exfalso
                                      have hIS := (ih.hRespTag o p Sq hr).1
                                      rw [hInvNone] at hIS; cases hIS
                                · simp only [fnUpd, hqp, ↓reduceIte] at hW
                                  exact ih.hRespWait o' q iAct st v' c' hOwn hP hW
                              · rw [hOtherProc i hEq] at hi; exact ih.hRespWait o' q i st' v' c' hOwn hi hW
                            · intro i v' hdec; rw [hStep] at hdec; rw [hScfgS]; exact ih.hDecSome i v' hdec
                            · intro i hdec; rw [hStep] at hdec; rw [hScfgS]; exact ih.hDecNone i hdec
                          · have hEvN : ev m = none := by
                              simp [hEvDef, simEvOf, ← show iAct = (sched m).actor from rfl, hP, hM, p,
                                hPp, hAct, hDup, hKeepI]
                            have hScfgEq : scfg (m + 1) = scfg m := by
                              show (match ev m with | none => scfg m | some e => stepConfig A (scfg m) e) = _
                              rw [hEvN]
                            rw [hScfgEq]
                            refine simCouple_noOp ih iAct (fun _ _ _ => by rw [hStep]) (by rw [hStep])
                              hOtherProc ?_ ?_ ?_ ?_ ?_
                            · intro q st' hOwn hi _
                              rw [hStep] at hi; simp at hi; subst hi
                              by_cases hqp : q = p
                              · subst hqp; right
                                exact ⟨o, v, cont, s, hKeepI, by simp [fnUpd], hCsimRun, hAct⟩
                              · simp only [fnUpd, hqp, ↓reduceIte]
                                have hq := ih.hProc q; rw [hOwn] at hq
                                exact hq st hP (by rw [hM]; intro h; cases h)
                            · intro o' hU q v' hv
                              have hEqG : globVal n t (cfg (m + 1)) o' q = globVal n t (cfg m) o' q := by
                                simp [globVal, readBG, hStep]
                              rw [hEqG] at hv; exact ih.hInvGlob o' hU q v' hv
                            · intro o' q st' hOwn hi
                              rw [hStep] at hi; simp at hi; subst hi
                              have hOld := ih.hInvRun o' q iAct st hOwn hP
                              by_cases hqp : q = p
                              · subst hqp
                                by_cases ho : o' = o
                                · subst ho
                                  exact ⟨fun hK => absurd hK hKeepI, hOld.2⟩
                                · refine ⟨fun hK => ⟨(hOld.1 hK).1,
                                    fun _ _ hw => (by simp [fnUpd] at hw; exact absurd hw.1 (Ne.symm ho)),
                                    fun hVN _ => (hOld.1 hK).2.2 hVN
                                      (fun _ _ hw => by rw [hPp] at hw; cases hw)⟩, hOld.2⟩
                              · simpa [fnUpd, hqp] using hOld
                            · intro o' q st' hOwn hi hSome hNW
                              rw [hStep] at hi; simp at hi; subst hi
                              by_cases hqp : q = p
                              · subst hqp
                                exact ih.hValUnl o' p iAct st hOwn hP hSome
                                  (fun _ _ hw => by rw [hPp] at hw; cases hw)
                              · simp only [fnUpd, hqp, ↓reduceIte] at hNW
                                exact ih.hValUnl o' q iAct st hOwn hP hSome hNW
                            · intro o' q st' v' c' hOwn hi hW
                              rw [hStep] at hi; simp at hi; subst hi
                              by_cases hqp : q = p
                              · subst hqp
                                simp only [fnUpd, ↓reduceIte, ProcStatus.waiting.injEq] at hW
                                obtain ⟨rfl, _, _⟩ := hW
                                cases hr : ((scfg m).oracle o).resp p with
                                | none => rfl
                                | some Sq =>
                                    exfalso
                                    have hIS := (ih.hRespTag o p Sq hr).1
                                    have hOldInv : ((scfg m).oracle o).invoked p = none :=
                                      (ih.hInvRun o p iAct st hpOwn hP).2 hKeepI
                                    rw [hOldInv] at hIS
                                    cases hIS
                              · simp only [fnUpd, hqp, ↓reduceIte] at hW
                                exact ih.hRespWait o' q iAct st v' c' hOwn hP hW
  exact fun m => ⟨hMain m, hValidOf m (hMain m)⟩

end Projection

/-! ## Section 4: Safety, Termination, and Theorem 7 -/

section Theorem7

variable {n t k : ℕ} {RId RVal OId State V : Type}

/-- Safety of `alg3`: whenever `A` solves `t`-resilient consensus over `kisOracleSpec n k`,
every configuration reached by `alg3` satisfies 2-process consensus `Validity` and `Agreement 1`. -/
theorem alg3_safety [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    (hA : SolvesConsensus A (kisOracleSpec n k OId V) t)
    (inp2 : Fin 2 → V) (sched : ℕ → StepEvent 2 Empty Empty.elim) (M : ℕ) :
    let C := cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched M
    XSARun.Validity { invoked := fun i => some (inp2 i), decided := C.decided } ∧
    XSARun.Agreement 1 { invoked := fun i => some (inp2 i), decided := C.decided } := by
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let cfg := cfgAt algo (initCARWConfig algo inp2) sched
  let keepAll : Fin 2 → OId → Prop := fun _ _ => True
  let ev := simEv A hHalf htn k dflt inp2 sched keepAll none
  let scfg := simCfgAt A hHalf htn k dflt inp2 sched keepAll none
  let evList := simEvList A hHalf htn k dflt inp2 sched keepAll none
  let C0s := initCARWConfig A (inpSim n t inp2)
  let O := kisOracleSpec n k OId V
  have hCV := simCouple_and_valid A hHalf htk hkn dflt inp2 sched keepAll none
    (fun _ _ _ => trivial) (fun _ _ h => by cases h)
  have hPrefixValid : ∀ m, ConfigInv O (scfg m) ∧
      ∀ (j : ℕ) (hj : j < (evList m).length),
        StepValid O (applySched A C0s ((evList m).take j)) ((evList m)[j]'hj) := by
    intro m
    induction m with
    | zero =>
        exact ⟨init_configInv A O (inpSim n t inp2), fun j hj => by simp [evList, simEvList] at hj⟩
    | succ m ih =>
        have hScfg : scfg (m + 1) = match ev m with | none => scfg m | some e => stepConfig A (scfg m) e := rfl
        have hLst : evList (m + 1) = match ev m with | none => evList m | some e => evList m ++ [e] := rfl
        cases hEm : ev m with
        | none =>
            rw [hScfg, hLst, hEm]
            exact ih
        | some e =>
            have hValE : StepValid O (scfg m) e := (hCV m).2 e hEm
            refine ⟨by rw [hScfg, hEm]; exact stepConfig_preserves_inv A O ih.1 hValE, ?_⟩
            intro j hj
            generalize hL : evList (m + 1) = L at hj ⊢
            have hEqL : L = evList m ++ [e] := hL.symm.trans (by rw [hLst, hEm])
            subst hEqL
            have hLen : (evList m ++ [e]).length = (evList m).length + 1 := by simp
            by_cases hlt : j < (evList m).length
            · have hTake : (evList m ++ [e]).take j = (evList m).take j :=
                List.take_append_of_le_length (Nat.le_of_lt hlt)
              have hGet : (evList m ++ [e])[j]'hj = (evList m)[j]'hlt :=
                List.getElem_append_left hlt
              rw [hTake, hGet]
              exact ih.2 j hlt
            · have hEqJ : j = (evList m).length := by omega
              subst hEqJ
              have hTake : (evList m ++ [e]).take (evList m).length = evList m := by
                rw [List.take_append_of_le_length le_rfl, List.take_length]
              have hGet : (evList m ++ [e])[(evList m).length]'hj = e := by
                simp
              rw [hTake, hGet, applySched_simEvList]
              exact hValE
  have hUnivNE : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨tail, hTailV, hTailF, _⟩ := exists_fair_run_from A O (hPrefixValid M).1 hUnivNE
  let schedExt := splice (evList M) tail
  have hExtValid : ValidInfRun A O C0s schedExt := by
    intro j
    by_cases hlt : j < (evList M).length
    · have hCfgEq : ∀ r ≤ (evList M).length,
          cfgAt A C0s schedExt r = applySched A C0s ((evList M).take r) := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r ihr =>
            intro hr
            have hTakeS : (evList M).take (r + 1) = (evList M).take r ++ [(evList M)[r]'(by omega)] :=
              List.take_succ_eq_append_getElem (by omega)
            have hSpR : schedExt r = (evList M)[r]'(by omega) := by
              simp [schedExt, splice, show r < (evList M).length by omega]
            rw [hTakeS, applySched_append]
            change stepConfig A (cfgAt A C0s schedExt r) (schedExt r) = _
            rw [ihr (by omega), hSpR]; rfl
      rw [hCfgEq j (by omega)]
      simpa [schedExt, splice, hlt] using (hPrefixValid M).2 j hlt
    · have hGe : (evList M).length ≤ j := by omega
      have hEqJ : j = (evList M).length + (j - (evList M).length) := by omega
      rw [hEqJ, cfgAt_splice_add, applySched_simEvList]
      have hSp : schedExt ((evList M).length + (j - (evList M).length)) =
          tail (j - (evList M).length) := by
        simp only [schedExt, splice]
        have hNot : ¬ ((evList M).length + (j - (evList M).length) < (evList M).length) := by omega
        simp [hNot]
      rw [hSp]
      exact hTailV (j - (evList M).length)
  have hExtFair : FairOn A O C0s Finset.univ schedExt := by
    refine ⟨?_, ?_, fun q hq => absurd (Finset.mem_univ q) hq⟩
    · intro p hp k0
      obtain ⟨j, hj, hEvJ⟩ := hTailF.1 p hp k0
      refine ⟨(evList M).length + j, by omega, ?_⟩
      simp only [schedExt, splice]
      have hNot : ¬ ((evList M).length + j < (evList M).length) := by omega
      simp [hNot, hEvJ]
    · intro p hp k0
      obtain ⟨j, hj, hCond⟩ := hTailF.2.1 p hp k0
      refine ⟨(evList M).length + j, by omega, ?_⟩
      rw [cfgAt_splice_add, applySched_simEvList]
      exact hCond
  have hUnivCard : n - t ≤ (Finset.univ : Finset (Fin n)).card := by simp
  obtain ⟨_, hSafeAll⟩ := hA (inpSim n t inp2) Finset.univ schedExt hUnivCard hExtValid hExtFair
  have hSafeM := hSafeAll (evList M).length
  rw [cfgAt_splice_len, applySched_simEvList] at hSafeM
  have hCoupleM := (hCV M).1
  refine ⟨?_, ?_⟩
  · intro i v hv
    obtain ⟨p, _, hpDec⟩ := hCoupleM.hDecSome i v hv
    obtain ⟨q, hqInp⟩ := hSafeM.1 p v hpDec
    dsimp only at hqInp
    obtain ⟨j, hjEq⟩ := inpSim_mem (n := n) (t := t) inp2 q
    exact ⟨j, by dsimp only; rw [← hjEq]; exact hqInp⟩
  · obtain ⟨S, hScard, hSmem⟩ := hSafeM.2
    refine ⟨S, hScard, fun i v hv => ?_⟩
    obtain ⟨p, _, hpDec⟩ := hCoupleM.hDecSome i v hv
    exact hSmem p v hpDec

/-- Whether a simulator mode is `.idle`. -/
def modeIsIdle : SimMode n OId V → Bool
  | .idle => true
  | _ => false

/-- Remaining-work measure for a simulator mode (`0` when `.idle` or `.finished`), strictly
decreasing at every non-idle step of `iKeep`. -/
def modeMeasure (n : ℕ) : SimMode n OId V → ℕ
  | .idle => 0
  | .finished => 0
  | .bgDeliver _ rem _ _ => rem.length + 1
  | .bgUnlock _ E _ _ => E.card + 2
  | .bgRead _ _ _ ℓ => 2 * ℓ + n + 3
  | .bgWrite _ _ _ ℓ => 2 * ℓ + n + 4
  | .checkObj _ _ => 3 * n + 5

private theorem alg3_not_finished [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim} {iKeep : Fin 2}
    (hNoDec : ∀ m v, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).decided iKeep ≠
      some v) :
    ∀ m, ∃ st, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).proc iKeep =
      .running st ∧ st.mode ≠ .finished := by
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let cfg := cfgAt algo (initCARWConfig algo inp2) sched
  change ∀ m, ∃ st, (cfg m).proc iKeep = .running st ∧ st.mode ≠ .finished
  intro m
  induction m with
  | zero => exact ⟨algo.init iKeep (inp2 iKeep), rfl, by simp [algo, alg3]⟩
  | succ m ih =>
      obtain ⟨st, hP, hNF⟩ := ih
      let iAct := (sched m).actor
      have hEvAct : sched m = .procStep iAct := swmr_event_eq_procStep (sched m)
      have hStepCfg : cfg (m + 1) = stepConfig algo (cfg m) (.procStep iAct) := by
        show stepConfig algo (cfg m) (sched m) = _; rw [hEvAct]
      by_cases hEq : iAct = iKeep
      · subst hEq
        cases hM : st.mode with
        | finished => exact absurd hM hNF
        | checkObj o p =>
            rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ↓reduceIte]
            exact ⟨_, rfl, by split_ifs <;> intro h <;> cases h⟩
        | bgWrite o E isInit ℓ =>
            rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ↓reduceIte]
            exact ⟨_, rfl, by intro h; cases h⟩
        | bgRead o E isInit ℓ =>
            rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ↓reduceIte]
            exact ⟨_, rfl, by split_ifs <;> intro h <;> cases h⟩
        | bgUnlock o E ℓ S =>
            rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ↓reduceIte]
            exact ⟨_, rfl, by intro h; cases h⟩
        | bgDeliver o rem ℓ S =>
            cases hRL : rem with
            | nil =>
                rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRL, ↓reduceIte]
                exact ⟨_, rfl, by intro h; cases h⟩
            | cons p rest =>
                rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRL, ↓reduceIte]
                exact ⟨_, rfl, by intro h; cases h⟩
        | idle =>
            let p := procOf n t hHalf htn iAct st.rrIdx
            cases hPp : st.proc p with
            | halted =>
                rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp]
            | waiting ow vw cw =>
                rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp]
            | running s =>
                cases hAct : A.step p s with
                | readSWMR r target cont =>
                    cases hOwnT : simOwner n t target with
                    | none =>
                        rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                    | some j =>
                        rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                | writeSWMR r val next =>
                    rw [hStepCfg]
                    simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                | localStep next =>
                    rw [hStepCfg]
                    simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                | done =>
                    rw [hStepCfg]
                    simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                | invokeOracle o v cont =>
                    by_cases hDup : ((st.side o).val p).isSome
                    · rw [hStepCfg]
                      simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                    · rw [hStepCfg]
                      simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                | decide out next =>
                    exfalso
                    have hDecM1 : (cfg (m + 1)).decided iAct = writeOnce ((cfg m).decided iAct) out := by
                      rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                    cases hOld : (cfg m).decided iAct with
                    | none =>
                        rw [hOld, writeOnce_none] at hDecM1
                        exact hNoDec (m + 1) out hDecM1
                    | some v0 => exact hNoDec m v0 hOld
      · refine ⟨st, ?_, hNF⟩
        rw [hStepCfg]
        rw [stepConfig_proc_of_ne algo (cfg m) (.procStep iAct) (by simp [StepEvent.actor, hEq])]
        exact hP

private theorem modeMeasure_step_lt [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim}
    {m : ℕ} {iKeep : Fin 2} {st : SimState n OId State V}
    (hAct : sched m = .procStep iKeep)
    (hP : (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).proc iKeep =
      .running st)
    (hNotIdle : st.mode ≠ .idle) (hNotFin : st.mode ≠ .finished) :
    ∃ st', (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched (m + 1)).proc iKeep =
      .running st' ∧
      modeMeasure n st'.mode < modeMeasure n st.mode ∧
      st'.rrIdx = (if modeIsIdle st'.mode then (st.rrIdx + 1) % (n - t) else st.rrIdx) := by
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let cfg := cfgAt algo (initCARWConfig algo inp2) sched
  have hIm : SimInv n t k dflt cfg m := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m
  have hStepCfg : cfg (m + 1) = stepConfig algo (cfg m) (.procStep iKeep) := by
    show stepConfig algo (cfg m) (sched m) = _; rw [hAct]
  change (cfg m).proc iKeep = .running st at hP
  change ∃ st', (cfg (m + 1)).proc iKeep = .running st' ∧
    modeMeasure n st'.mode < modeMeasure n st.mode ∧
    st'.rrIdx = (if modeIsIdle st'.mode then (st.rrIdx + 1) % (n - t) else st.rrIdx)
  cases hM : st.mode with
  | idle => exact absurd hM hNotIdle
  | finished => exact absurd hM hNotFin
  | checkObj o p =>
      rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_⟩
      · split_ifs <;> simp [modeMeasure] <;> omega
      · by_cases h1 : ((SimRVal.getBG n V ((cfg m).mem (.bgReg o) (otherSide iKeep))).unlocked ||
            (st.side o).unlocked) = true
        · simp [h1, modeIsIdle]
        · by_cases h2 : n - k ≤ (st.prop o).card
          · simp [h1, h2, modeIsIdle]
          · simp [h1, h2, modeIsIdle]
  | bgWrite o E isInit ℓ =>
      rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ↓reduceIte]
      exact ⟨_, rfl, by simp [modeMeasure], by simp [modeIsIdle]⟩
  | bgRead o E isInit ℓ =>
      have hModeM := hIm.hMode iKeep st hP
      simp only [ModeInv, hM] at hModeM
      obtain ⟨hNE, hE, hFl, _, _⟩ := hModeM
      have hCardE : E.card ≤ n := le_trans (Finset.card_le_univ E) (by simp)
      let ot := (cfg m).mem (.bgReg o) (otherSide iKeep) |>.getBG n V
      let S := bgSnapshot n t dflt iKeep (st.side o) ot ℓ
      have hEllPos : 1 ≤ ℓ := by have := hFl.1; omega
      have hEllGe2 : ¬ ℓ ≤ S.card → 2 ≤ ℓ := by
        intro hNS
        have hSub : E ⊆ Finset.univ.filter fun q : Fin n =>
            combLevel n t iKeep (st.side o) ot q ≤ ℓ ∧ (combVal n t iKeep (st.side o) ot q).isSome := by
          intro q hqE
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨hOwn, _, hLvl, v0, _, _, hVal0⟩ := hE q hqE
          refine ⟨by simp [combLevel, hOwn, hLvl], by simp [combVal, hOwn, hVal0]⟩
        have h1 : 1 ≤ E.card := Finset.card_pos.mpr hNE
        have h2 : E.card ≤ S.card := by
          rw [show S.card = _ from card_bgSnapshot dflt iKeep (st.side o) ot ℓ]
          exact Finset.card_le_card hSub
        omega
      rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_⟩
      · by_cases hStop : ℓ ≤ S.card
        · cases isInit with
          | true => simp [hStop, S, ot, modeMeasure]; omega
          | false =>
              simp only [hStop, S, ot, ↓reduceIte, Bool.false_eq_true, modeMeasure, Finset.length_toList]
              omega
        · have h2 := hEllGe2 hStop
          simp [hStop, S, ot, modeMeasure]; omega
      · by_cases hStop : ℓ ≤ S.card
        · cases isInit <;> simp [hStop, S, ot, modeIsIdle]
        · simp [hStop, S, ot, modeIsIdle]
  | bgUnlock o E ℓ S =>
      rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ↓reduceIte]
      exact ⟨_, rfl, by simp [modeMeasure, Finset.length_toList], by simp [modeIsIdle]⟩
  | bgDeliver o rem ℓ S =>
      cases hRL : rem with
      | nil =>
          rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRL, ↓reduceIte]
          exact ⟨_, rfl, by simp [modeMeasure], by simp [modeIsIdle]⟩
      | cons p rest =>
          rw [hStepCfg]; simp only [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRL, ↓reduceIte]
          exact ⟨_, rfl, by simp [modeMeasure], by simp [modeIsIdle]⟩

private theorem exists_next_procStep_fin2 {sched : ℕ → StepEvent 2 Empty Empty.elim}
    {iKeep : Fin 2} (hInf : ∀ m0, ∃ m ≥ m0, sched m = .procStep iKeep) (m0 : ℕ) :
    ∃ m ≥ m0, sched m = .procStep iKeep ∧ ∀ r, m0 ≤ r → r < m → sched r ≠ .procStep iKeep := by
  classical
  let hEx := hInf m0
  let m := Nat.find hEx
  have hm := Nat.find_spec hEx
  refine ⟨m, hm.1, hm.2, fun r hr1 hr2 hrEq => Nat.find_min hEx hr2 ⟨hr1, hrEq⟩⟩

private theorem proc_stable_fin2 [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htn : t < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim}
    {iKeep : Fin 2} {m0 m : ℕ} (hle : m0 ≤ m)
    (hNo : ∀ r, m0 ≤ r → r < m → sched r ≠ .procStep iKeep) :
    (cfgAt (alg3 A hHalf htn k dflt) (initCARWConfig (alg3 A hHalf htn k dflt) inp2) sched m).proc iKeep =
    (cfgAt (alg3 A hHalf htn k dflt) (initCARWConfig (alg3 A hHalf htn k dflt) inp2) sched m0).proc iKeep := by
  have hAux : ∀ d, (∀ r, m0 ≤ r → r < m0 + d → sched r ≠ .procStep iKeep) →
      (cfgAt (alg3 A hHalf htn k dflt) (initCARWConfig (alg3 A hHalf htn k dflt) inp2) sched (m0 + d)).proc iKeep =
      (cfgAt (alg3 A hHalf htn k dflt) (initCARWConfig (alg3 A hHalf htn k dflt) inp2) sched m0).proc iKeep := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
        intro hNo'
        have hNe : (sched (m0 + d)).actor ≠ iKeep := by
          intro hEq
          have := swmr_event_eq_procStep (sched (m0 + d))
          rw [hEq] at this
          exact hNo' (m0 + d) (by omega) (by omega) this
        change (stepConfig _ _ (sched (m0 + d))).proc iKeep = _
        rw [stepConfig_proc_of_ne _ _ _ hNe]
        exact ih (fun r hr1 hr2 => hNo' r hr1 (by omega))
  have hEq : m0 + (m - m0) = m := by omega
  rw [← hEq]
  exact hAux (m - m0) (by simpa [hEq] using hNo)

/-- From any step `m0`, a non-deciding correct simulator `iKeep` reaches `.idle` (while preserving
`rrIdx` if already `.idle`, or advancing `rrIdx` by `+ 1 mod (n - t)` if non-`.idle`). -/
private theorem alg3_reaches_idle [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim} {iKeep : Fin 2}
    (hInf : ∀ m0, ∃ m ≥ m0, sched m = .procStep iKeep)
    (hNoDec : ∀ m v, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).decided iKeep ≠
      some v) :
    ∀ μ m0 st0,
      (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m0).proc iKeep =
        .running st0 →
      modeMeasure n st0.mode ≤ μ →
      ∃ m ≥ m0, sched m = .procStep iKeep ∧
        ∃ st, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
          (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).proc iKeep =
          .running st ∧
        st.mode = .idle ∧
        st.rrIdx = (if modeIsIdle st0.mode then st0.rrIdx else (st0.rrIdx + 1) % (n - t)) := by
  intro μ
  induction μ with
  | zero =>
      intro m0 st0 hP0 hMeas
      obtain ⟨stCheck, hPCheck, hNF0⟩ := alg3_not_finished (htk := htk) (hkn := hkn) hNoDec m0
      rw [hP0] at hPCheck; cases hPCheck
      have hIdle0 : st0.mode = .idle := by
        cases hM : st0.mode with
        | idle => rfl
        | finished => exact absurd hM hNF0
        | checkObj _ _ => simp [modeMeasure, hM] at hMeas
        | bgWrite _ _ _ _ => simp [modeMeasure, hM] at hMeas
        | bgRead _ _ _ _ => simp [modeMeasure, hM] at hMeas
        | bgUnlock _ _ _ _ => simp [modeMeasure, hM] at hMeas
        | bgDeliver _ _ _ _ => simp [modeMeasure, hM] at hMeas
      obtain ⟨m1, hm1, hAct1, hNo1⟩ := exists_next_procStep_fin2 hInf m0
      have hP1 := proc_stable_fin2 (A := A) (hHalf := hHalf) (htn := lt_of_le_of_lt htk hkn)
        (k := k) (dflt := dflt) (inp2 := inp2) hm1 hNo1
      rw [hP0] at hP1
      exact ⟨m1, hm1, hAct1, st0, hP1, hIdle0, by simp [hIdle0, modeIsIdle]⟩
  | succ μ ih =>
      intro m0 st0 hP0 hMeas
      by_cases hIdle0 : st0.mode = .idle
      · obtain ⟨m1, hm1, hAct1, hNo1⟩ := exists_next_procStep_fin2 hInf m0
        have hP1 := proc_stable_fin2 (A := A) (hHalf := hHalf) (htn := lt_of_le_of_lt htk hkn)
          (k := k) (dflt := dflt) (inp2 := inp2) hm1 hNo1
        rw [hP0] at hP1
        exact ⟨m1, hm1, hAct1, st0, hP1, hIdle0, by simp [hIdle0, modeIsIdle]⟩
      · obtain ⟨m1, hm1, hAct1, hNo1⟩ := exists_next_procStep_fin2 hInf m0
        have hP1 := proc_stable_fin2 (A := A) (hHalf := hHalf) (htn := lt_of_le_of_lt htk hkn)
          (k := k) (dflt := dflt) (inp2 := inp2) hm1 hNo1
        rw [hP0] at hP1
        obtain ⟨stCheck, hPCheck, hNF0⟩ := alg3_not_finished (htk := htk) (hkn := hkn) hNoDec m1
        rw [hP1] at hPCheck; cases hPCheck
        obtain ⟨st1, hP1', hLt, hRR1⟩ :=
          modeMeasure_step_lt (htk := htk) (hkn := hkn) hAct1 hP1 hIdle0 hNF0
        obtain ⟨m2, hm2, hAct2, st2, hP2, hIdle2, hRR2⟩ := ih (m1 + 1) st1 hP1' (by omega)
        refine ⟨m2, by omega, hAct2, st2, hP2, hIdle2, ?_⟩
        rw [hRR2, hRR1]
        have hNotM0 : modeIsIdle st0.mode = false := by
          cases hm : st0.mode with
          | idle => exact absurd hm hIdle0
          | _ => rfl
        cases modeIsIdle st1.mode <;> simp [hNotM0]

private theorem alg3_next_idle_advances [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim} {iKeep : Fin 2}
    (hInf : ∀ m0, ∃ m ≥ m0, sched m = .procStep iKeep)
    (hNoDec : ∀ m v, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).decided iKeep ≠
      some v)
    {m0 : ℕ} {st0 : SimState n OId State V}
    (hAct0 : sched m0 = .procStep iKeep)
    (hP0 : (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m0).proc iKeep =
      .running st0)
    (hIdle0 : st0.mode = .idle) :
    ∃ m1 > m0, sched m1 = .procStep iKeep ∧
      ∃ st1, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m1).proc iKeep =
        .running st1 ∧
      st1.mode = .idle ∧ st1.rrIdx = (st0.rrIdx + 1) % (n - t) := by
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let cfg := cfgAt algo (initCARWConfig algo inp2) sched
  have hStepCfg : cfg (m0 + 1) = stepConfig algo (cfg m0) (.procStep iKeep) := by
    show stepConfig algo (cfg m0) (sched m0) = _; rw [hAct0]
  change (cfg m0).proc iKeep = .running st0 at hP0
  have hPost : ∃ st', (cfg (m0 + 1)).proc iKeep = .running st' ∧
      (if modeIsIdle st'.mode then st'.rrIdx = (st0.rrIdx + 1) % (n - t) else st'.rrIdx = st0.rrIdx) := by
    let p := procOf n t hHalf htn iKeep st0.rrIdx
    cases hPp : st0.proc p with
    | halted =>
        rw [hStepCfg]; simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, modeIsIdle]
    | waiting ow vw cw =>
        rw [hStepCfg]; simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, modeIsIdle]
    | running s =>
        cases hAct : A.step p s with
        | readSWMR r target cont =>
            cases hOwnT : simOwner n t target with
            | none =>
                rw [hStepCfg]
                simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, hAct, hOwnT, modeIsIdle]
            | some j =>
                rw [hStepCfg]
                simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, hAct, hOwnT, modeIsIdle]
        | writeSWMR r val next =>
            rw [hStepCfg]
            simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, hAct, modeIsIdle]
        | localStep next =>
            rw [hStepCfg]
            simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, hAct, modeIsIdle]
        | done =>
            rw [hStepCfg]
            simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, hAct, modeIsIdle]
        | invokeOracle o v cont =>
            by_cases hDup : ((st0.side o).val p).isSome
            · rw [hStepCfg]
              simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, hAct, hDup, modeIsIdle]
            · rw [hStepCfg]
              simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, hAct, hDup, modeIsIdle]
        | decide out _ =>
            exfalso
            have hDecM1 : (cfg (m0 + 1)).decided iKeep = writeOnce ((cfg m0).decided iKeep) out := by
              rw [hStepCfg]; simp [stepConfig, hP0, algo, alg3_step_eq, alg3Step, hIdle0, p, hPp, hAct]
            cases hOld : (cfg m0).decided iKeep with
            | none => rw [hOld, writeOnce_none] at hDecM1; exact hNoDec (m0 + 1) out hDecM1
            | some v0 => exact hNoDec m0 v0 hOld
  obtain ⟨st', hP', hRR'⟩ := hPost
  obtain ⟨m1, hm1, hAct1, st1, hP1, hIdle1, hRR1⟩ :=
    alg3_reaches_idle (htk := htk) (hkn := hkn) hInf hNoDec (modeMeasure n st'.mode) (m0 + 1) st' hP' le_rfl
  refine ⟨m1, by omega, hAct1, st1, hP1, hIdle1, ?_⟩
  cases hI' : modeIsIdle st'.mode <;> simp [hI'] at hRR' hRR1 <;> rw [hRR1, hRR']

private theorem alg3_visits_all [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim} {iKeep : Fin 2}
    (hInf : ∀ m0, ∃ m ≥ m0, sched m = .procStep iKeep)
    (hNoDec : ∀ m v, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).decided iKeep ≠
      some v)
    (p : Fin n) (hpOwn : simOwner n t p = some iKeep) (m0 : ℕ) :
    ∃ m ≥ m0, sched m = .procStep iKeep ∧
      ∃ st, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).proc iKeep =
        .running st ∧
      st.mode = .idle ∧ procOf n t hHalf (lt_of_le_of_lt htk hkn) iKeep st.rrIdx = p := by
  have htn : t < n := lt_of_le_of_lt htk hkn
  obtain ⟨st0, hP0, _⟩ := alg3_not_finished (htk := htk) (hkn := hkn) hNoDec m0
  obtain ⟨m1, hm1, hAct1, st1, hP1, hIdle1, _⟩ :=
    alg3_reaches_idle (htk := htk) (hkn := hkn) hInf hNoDec (modeMeasure n st0.mode) m0 st0 hP0 le_rfl
  obtain ⟨target, hTargetLt, hTargetEq⟩ := exists_idx_procOf hHalf htn hpOwn
  have hStepD : ∀ d, ∃ md ≥ m1, sched md = .procStep iKeep ∧
      ∃ std, (cfgAt (alg3 A hHalf htn k dflt)
        (initCARWConfig (alg3 A hHalf htn k dflt) inp2) sched md).proc iKeep = .running std ∧
      std.mode = .idle ∧ std.rrIdx % (n - t) = (st1.rrIdx + d) % (n - t) := by
    intro d
    induction d with
    | zero => exact ⟨m1, le_rfl, hAct1, st1, hP1, hIdle1, by simp⟩
    | succ d ih =>
        obtain ⟨md, hmd, hActD, std, hPd, hIdleD, hModD⟩ := ih
        obtain ⟨md', hmd', hActD', std', hPd', hIdleD', hRR'⟩ :=
          alg3_next_idle_advances (htk := htk) (hkn := hkn) hInf hNoDec hActD hPd hIdleD
        refine ⟨md', by omega, hActD', std', hPd', hIdleD', ?_⟩
        have hStepEq : (std.rrIdx + 1) % (n - t) = (st1.rrIdx + (d + 1)) % (n - t) := by
          rw [Nat.add_mod, hModD, ← Nat.add_mod, Nat.add_assoc]
        rw [hRR', Nat.mod_mod, hStepEq]
  let cur := st1.rrIdx % (n - t)
  let d := (target + (n - t) - cur) % (n - t)
  obtain ⟨md, hmd, hActD, std, hPd, hIdleD, hModD⟩ := hStepD d
  refine ⟨md, by omega, hActD, std, hPd, hIdleD, ?_⟩
  have hCurLt : cur < n - t := Nat.mod_lt _ (by omega)
  have hModTarget : std.rrIdx % (n - t) = target := by
    rw [hModD]
    have h1 : (st1.rrIdx + d) % (n - t) = (cur + (target + (n - t) - cur)) % (n - t) := by
      dsimp [d, cur]; simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1]
    have h2 : cur + (target + (n - t) - cur) = target + (n - t) := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hTargetLt]
  have hProcEq : procOf n t hHalf htn iKeep std.rrIdx = procOf n t hHalf htn iKeep target := by
    apply Fin.ext; dsimp [procOf]; rw [hModTarget, Nat.mod_eq_of_lt hTargetLt]
  rw [hProcEq, hTargetEq]

private theorem invoked_none_of_not_keepInv [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim}
    {keepInv : Fin 2 → OId → Prop} {padSide : Option (Fin 2)}
    (hKeep : ∀ i o, ObjUnlocked (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o → keepInv i o)
    (hPad : ∀ i o, padSide = some i → keepInv i o)
    {o : OId} {q : Fin n} {i : Fin 2} (hOwn : simOwner n t q = some i) (hNK : ¬ keepInv i o) :
    ∀ m, ((simCfgAt A hHalf (lt_of_le_of_lt htk hkn) k dflt inp2 sched keepInv padSide m).oracle o).invoked q =
      none := by
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let cfg := cfgAt algo (initCARWConfig algo inp2) sched
  let ev := simEv A hHalf htn k dflt inp2 sched keepInv padSide
  let scfg := simCfgAt A hHalf htn k dflt inp2 sched keepInv padSide
  have hCV := simCouple_and_valid A hHalf htk hkn dflt inp2 sched keepInv padSide hKeep hPad
  change ∀ m, ((scfg m).oracle o).invoked q = none
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      have hStepS : scfg (m + 1) = match ev m with | none => scfg m | some e => stepConfig A (scfg m) e := rfl
      rw [hStepS]
      cases hEm : ev m with
      | none => exact ih
      | some e =>
          cases e with
          | oracleStep oi r S =>
              dsimp only [stepConfig]
              cases (scfg m).proc r with
              | running _ => exact ih
              | halted => exact ih
              | waiting oi' _ _ =>
                  dsimp only; split_ifs with h1
                  · dsimp only; split_ifs with h2
                    · subst h2; exact ih
                    · exact ih
                  · exact ih
          | procStep r =>
              by_cases hrq : r = q
              · subst r
                have hEvDef : ev m = simEvOf A hHalf htn keepInv padSide (cfg m) (sched m).actor := rfl
                rw [hEvDef] at hEm
                dsimp only [simEvOf] at hEm
                cases hP : (cfg m).proc (sched m).actor with
                | waiting oid _ _ => exact Empty.elim oid
                | halted => rw [hP] at hEm; cases hEm
                | running st =>
                    rw [hP] at hEm; dsimp only at hEm
                    cases hM : st.mode with
                    | finished => rw [hM] at hEm; cases hEm
                    | checkObj _ _ => rw [hM] at hEm; cases hEm
                    | bgWrite _ _ _ _ => rw [hM] at hEm; cases hEm
                    | bgRead _ _ _ _ => rw [hM] at hEm; cases hEm
                    | bgUnlock _ _ _ _ => rw [hM] at hEm; cases hEm
                    | bgDeliver _ rem _ _ => cases rem <;> simp [hM] at hEm
                    | idle =>
                        rw [hM] at hEm; dsimp only at hEm
                        have hOwnAct : simOwner n t (procOf n t hHalf htn (sched m).actor st.rrIdx) =
                            some (sched m).actor := simOwner_procOf n t hHalf htn (sched m).actor st.rrIdx
                        have hEqProc : procOf n t hHalf htn (sched m).actor st.rrIdx = q := by
                          cases hPp : st.proc (procOf n t hHalf htn (sched m).actor st.rrIdx) with
                          | waiting _ _ _ =>
                              rw [hPp] at hEm; dsimp only at hEm; split_ifs at hEm
                              cases Option.some.inj hEm; rfl
                          | halted =>
                              rw [hPp] at hEm; dsimp only at hEm; split_ifs at hEm
                              cases Option.some.inj hEm; rfl
                          | running s =>
                              rw [hPp] at hEm; dsimp only at hEm
                              cases hAct : A.step (procOf n t hHalf htn (sched m).actor st.rrIdx) s with
                              | invokeOracle oi _ _ =>
                                  rw [hAct] at hEm; dsimp only at hEm; split_ifs at hEm
                                  · cases Option.some.inj hEm; rfl
                                  · cases Option.some.inj hEm; rfl
                              | readSWMR _ _ _ => rw [hAct] at hEm; cases Option.some.inj hEm; rfl
                              | writeSWMR _ _ _ => rw [hAct] at hEm; cases Option.some.inj hEm; rfl
                              | localStep _ => rw [hAct] at hEm; cases Option.some.inj hEm; rfl
                              | decide _ _ => rw [hAct] at hEm; cases Option.some.inj hEm; rfl
                              | done => rw [hAct] at hEm; cases Option.some.inj hEm; rfl
                        have hEqI : (sched m).actor = i := by
                          rw [hEqProc, hOwn] at hOwnAct; exact Option.some.inj hOwnAct.symm
                        rw [hEqI] at hP hEm
                        dsimp only [stepConfig]
                        cases hCp : (scfg m).proc q with
                        | waiting _ _ _ => exact ih
                        | halted => exact ih
                        | running s =>
                            dsimp only
                            cases hAct : A.step q s with
                            | readSWMR _ _ _ => exact ih
                            | writeSWMR _ _ _ => exact ih
                            | localStep _ => exact ih
                            | decide _ _ => exact ih
                            | done => exact ih
                            | invokeOracle oi v cont =>
                                dsimp only; split_ifs with hInvN
                                · dsimp only; split_ifs with hO
                                  · exfalso
                                    subst hO
                                    -- Since `scfg m .proc q = .running s`, `st.proc q` must also be `.running s`!
                                    have hHp := (hCV m).1.hProc q; rw [hOwn] at hHp
                                    rcases hHp st hP (by rw [hM]; intro h; cases h) with
                                      hEqP | ⟨o', v', c', _, _, hW', _, _⟩
                                    · rw [hCp] at hEqP
                                      have hStP : st.proc (procOf n t hHalf htn i st.rrIdx) = .running s := by
                                        rw [← hEqI, hEqProc]; exact hEqP.symm
                                      rw [hStP] at hEm; dsimp only at hEm
                                      have hAct' : A.step (procOf n t hHalf htn i st.rrIdx) s =
                                          .invokeOracle o v cont := by
                                        rw [← hEqI, hEqProc]; exact hAct
                                      rw [hAct'] at hEm; dsimp only at hEm
                                      split_ifs at hEm with hDup
                                      have hU := (hCV m).1.hValUnl o q i st hOwn hP
                                        (by rw [← hEqI, hEqProc] at hDup; exact hDup)
                                        (fun _ _ hw => by rw [← hEqP] at hw; cases hw)
                                      exact hNK (hKeep i o hU)
                                    · have hStW : st.proc (procOf n t hHalf htn i st.rrIdx) =
                                          .waiting o' v' c' := by
                                        rw [← hEqI, hEqProc]; exact hW'
                                      rw [hStW] at hEm; dsimp only at hEm
                                      split_ifs at hEm with hPadEq
                                      exact hNK (hPad i o hPadEq)
                                  · exact ih
                                · exact ih
              · dsimp only [stepConfig]
                cases (scfg m).proc r with
                | waiting _ _ _ => exact ih
                | halted => exact ih
                | running s =>
                    dsimp only
                    cases A.step r s with
                    | readSWMR _ _ _ => exact ih
                    | writeSWMR _ _ _ => exact ih
                    | localStep _ => exact ih
                    | decide _ _ => exact ih
                    | done => exact ih
                    | invokeOracle oi _ _ =>
                        dsimp only; split_ifs with h1
                        · dsimp only; split_ifs with h2
                          · subst h2; simp [OracleState.withInvoked, Ne.symm hrq, ih]
                          · exact ih
                        · exact ih

/-- Termination of `alg3`: every correct simulator `iKeep ∈ correctQ` eventually decides. -/
theorem alg3_termination [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    (hA : SolvesConsensus A (kisOracleSpec n k OId V) t)
    (inp2 : Fin 2 → V) (correctQ : Finset (Fin 2)) (sched : ℕ → StepEvent 2 Empty Empty.elim)
    (hFair : FairOn (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) (emptyOracleSpec 2)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) correctQ sched)
    {iKeep : Fin 2} (hiKeep : iKeep ∈ correctQ) :
    ∃ m v, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).decided iKeep =
      some v := by
  classical
  by_contra hNoDec0
  have hNoDec : ∀ m v, (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m).decided iKeep ≠
      some v := fun m v hv => hNoDec0 ⟨m, v, hv⟩
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let cfg := cfgAt algo (initCARWConfig algo inp2) sched
  let keepInv : Fin 2 → OId → Prop := fun i o => i = iKeep ∨ ObjUnlocked cfg o
  let ev := simEv A hHalf htn k dflt inp2 sched keepInv (some iKeep)
  let scfg := simCfgAt A hHalf htn k dflt inp2 sched keepInv (some iKeep)
  let C0s := initCARWConfig A (inpSim n t inp2)
  let O := kisOracleSpec n k OId V
  have hKeepOk : ∀ i o, ObjUnlocked cfg o → keepInv i o := fun _ _ h => Or.inr h
  have hPadOk : ∀ i o, some iKeep = some i → keepInv i o := fun _ _ h => Or.inl (Option.some.inj h).symm
  have hCV := simCouple_and_valid A hHalf htk hkn dflt inp2 sched keepInv (some iKeep) hKeepOk hPadOk
  have hInfI : ∀ m0, ∃ m ≥ m0, sched m = .procStep iKeep := hFair.1 iKeep hiKeep
  -- Every process in `A_{iKeep}` emits `.procStep p` infinitely often!
  have hEvKeepInf : ∀ p, simOwner n t p = some iKeep → ∀ m0, ∃ m ≥ m0, ev m = some (.procStep p) := by
    intro p hpOwn m0
    obtain ⟨m, hm, hAct, st, hP, hIdle, hProcP⟩ :=
      alg3_visits_all (htk := htk) (hkn := hkn) hInfI hNoDec p hpOwn m0
    refine ⟨m, hm, ?_⟩
    have hActor : (sched m).actor = iKeep := by rw [hAct]; rfl
    change simEvOf A hHalf htn keepInv (some iKeep) (cfg m) (sched m).actor = some (.procStep p)
    rw [hActor]
    dsimp only [simEvOf]
    rw [hP]; dsimp only; rw [hIdle]; dsimp only; rw [hProcP]
    cases hPp : st.proc p with
    | waiting _ _ _ => simp
    | halted => simp
    | running s =>
        dsimp only
        cases hAstep : A.step p s with
        | invokeOracle o _ _ =>
            dsimp only
            split_ifs with hDup hK
            · rfl
            · rfl
            · exact absurd (Or.inl rfl) hK
        | readSWMR _ _ _ => rfl
        | writeSWMR _ _ _ => rfl
        | localStep _ => rfl
        | decide _ _ => rfl
        | done => rfl
  let p0 : Fin n := procOf n t hHalf htn iKeep 0
  have hp0Own : simOwner n t p0 = some iKeep := simOwner_procOf n t hHalf htn iKeep 0
  let isEv : ℕ → Bool := fun m => (ev m).isSome
  have hIsEvInf : ∀ m0, ∃ m ≥ m0, isEv m = true := by
    intro m0
    obtain ⟨m, hm, hEm⟩ := hEvKeepInf p0 hp0Own m0
    exact ⟨m, hm, by simp [isEv, hEm]⟩
  let schedSim : ℕ → StepEvent n OId (fun _ => Finset (Fin n × V)) :=
    fun j => (ev (nthTrue isEv hIsEvInf j)).get (nthTrue_true isEv hIsEvInf j)
  have hEvNth : ∀ j, ev (nthTrue isEv hIsEvInf j) = some (schedSim j) := fun j => by
    dsimp only [schedSim]
    exact (Option.some_get (nthTrue_true isEv hIsEvInf j)).symm
  have hCfgSimEq : ∀ m, cfgAt A C0s schedSim (countBefore isEv m) = scfg m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        have hScfgS : scfg (m + 1) = match ev m with | none => scfg m | some e => stepConfig A (scfg m) e := rfl
        cases hEm : ev m with
        | none =>
            have hF : isEv m = false := by simp [isEv, hEm]
            simp only [countBefore, hF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [hScfgS, hEm]
            exact ih
        | some e =>
            have hT : isEv m = true := by simp [isEv, hEm]
            have hCb : countBefore isEv (m + 1) = countBefore isEv m + 1 := by
              simp [countBefore, hT]
            have hNth : nthTrue isEv hIsEvInf (countBefore isEv m) = m :=
              nthTrue_countBefore isEv hIsEvInf hT
            have hEvJ : schedSim (countBefore isEv m) = e := by
              have h1 := hEvNth (countBefore isEv m)
              rw [hNth, hEm] at h1
              exact Option.some.inj h1.symm
            rw [hCb, hScfgS, hEm]
            change stepConfig A (cfgAt A C0s schedSim (countBefore isEv m)) (schedSim (countBefore isEv m)) = _
            rw [ih, hEvJ]
  have hCfgAtNth : ∀ j, cfgAt A C0s schedSim j = scfg (nthTrue isEv hIsEvInf j) := fun j =>
    calc cfgAt A C0s schedSim j
        = cfgAt A C0s schedSim (countBefore isEv (nthTrue isEv hIsEvInf j)) := by
            rw [countBefore_nthTrue isEv hIsEvInf j]
      _ = scfg (nthTrue isEv hIsEvInf j) := hCfgSimEq _
  have hValidSim : ValidInfRun A O C0s schedSim := by
    intro j
    rw [hCfgAtNth j]
    exact (hCV (nthTrue isEv hIsEvInf j)).2 (schedSim j) (hEvNth j)
  let C : Finset (Fin n) := sideProcs n t iKeep ∪
    (sideProcs n t (otherSide iKeep)).filter fun q => ∀ m0, ∃ m ≥ m0, ev m = some (.procStep q)
  have hCardC : n - t ≤ C.card := by
    have hSub : sideProcs n t iKeep ⊆ C := Finset.subset_union_left
    have hEq := card_sideProcs hHalf htn iKeep
    have := Finset.card_le_card hSub
    omega
  have hFairSim : FairOn A O C0s C schedSim := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp j0
      have hInfP : ∀ m0, ∃ m ≥ m0, ev m = some (.procStep p) := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact hEvKeepInf p (Finset.mem_filter.mp h1).2
        · exact (Finset.mem_filter.mp h2).2
      obtain ⟨m, hm, hEm⟩ := hInfP (nthTrue isEv hIsEvInf j0)
      have hT : isEv m = true := by simp [isEv, hEm]
      refine ⟨countBefore isEv m, ?_, ?_⟩
      · have := countBefore_mono isEv hm
        rw [countBefore_nthTrue isEv hIsEvInf j0] at this
        exact this
      · have h1 := hEvNth (countBefore isEv m)
        rw [nthTrue_countBefore isEv hIsEvInf hT, hEm] at h1
        exact Option.some.inj h1.symm
    · intro p hp j0
      by_cases hExit : ∃ j ≥ j0, match (cfgAt A C0s schedSim j).proc p with
          | .waiting _ _ _ => False | _ => True
      · obtain ⟨j, hj, hNotW⟩ := hExit
        refine ⟨j, hj, ?_⟩
        cases hPj : (cfgAt A C0s schedSim j).proc p <;> simp [hPj] at hNotW ⊢
      · -- `p` stays waiting forever from `j0` onward!
        have hAlwaysW : ∀ j ≥ j0, ∃ o v c, (cfgAt A C0s schedSim j).proc p = .waiting o v c := by
          intro j hj
          cases hPj : (cfgAt A C0s schedSim j).proc p with
          | waiting o v c => exact ⟨o, v, c, rfl⟩
          | running _ => exfalso; exact hExit ⟨j, hj, by simp [hPj]⟩
          | halted => exfalso; exact hExit ⟨j, hj, by simp [hPj]⟩
        obtain ⟨o0, v0, c0, hW0⟩ := hAlwaysW j0 le_rfl
        have hStayW : ∀ j ≥ j0, (cfgAt A C0s schedSim j).proc p = .waiting o0 v0 c0 := by
          intro j hj
          have hAux : ∀ d, (cfgAt A C0s schedSim (j0 + d)).proc p = .waiting o0 v0 c0 := by
            intro d
            induction d with
            | zero => exact hW0
            | succ d ihd =>
                obtain ⟨o', v', c', hW'⟩ := hAlwaysW (j0 + d + 1) (by omega)
                have hNextEq : cfgAt A C0s schedSim (j0 + (d + 1)) =
                    stepConfig A (cfgAt A C0s schedSim (j0 + d)) (schedSim (j0 + d)) := by
                  rw [← Nat.add_assoc]; rfl
                rw [hNextEq]
                cases hEvD : schedSim (j0 + d) with
                | procStep q =>
                    by_cases hqp : q = p
                    · subst hqp; simp [stepConfig, ihd]
                    · rw [stepConfig_proc_of_ne A _ (.procStep q) (by simp [StepEvent.actor, hqp])]
                      exact ihd
                | oracleStep oi q S =>
                    by_cases hqp : q = p
                    · subst hqp
                      have hW'' : (stepConfig A (cfgAt A C0s schedSim (j0 + d))
                          (.oracleStep oi q S)).proc q = .waiting o' v' c' := by
                        rw [← hEvD]; exact hW'
                      dsimp only [stepConfig] at hW'' ⊢
                      rw [ihd] at hW'' ⊢
                      dsimp only at hW'' ⊢
                      split_ifs at hW'' with hO
                      · simp at hW''
                      · simp [hO, ihd]
                    · rw [stepConfig_proc_of_ne A _ (.oracleStep oi q S) (by simp [StepEvent.actor, hqp])]
                      exact ihd
          have hEq : j0 + (j - j0) = j := by omega
          rw [← hEq]; exact hAux (j - j0)
        -- `p` MUST belong to `A_{iKeep}` (processes in `A_{other} ∩ C` only emit `.procStep p` when `.running`)
        have hpOwn : simOwner n t p = some iKeep := by
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exfalso
            have hOwnO : simOwner n t p = some (otherSide iKeep) :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            obtain ⟨m, hm, hEm⟩ := (Finset.mem_filter.mp h2).2 (nthTrue isEv hIsEvInf j0)
            have hT : isEv m = true := by simp [isEv, hEm]
            have hJge : j0 ≤ countBefore isEv m := by
              have := countBefore_mono isEv hm; rwa [countBefore_nthTrue isEv hIsEvInf j0] at this
            have hScfgW : (scfg m).proc p = .waiting o0 v0 c0 := by
              rw [← hCfgSimEq m]; exact hStayW (countBefore isEv m) hJge
            change simEvOf A hHalf htn keepInv (some iKeep) (cfg m) (sched m).actor = some (.procStep p) at hEm
            dsimp only [simEvOf] at hEm
            cases hP : (cfg m).proc (sched m).actor with
            | waiting oid _ _ => exact Empty.elim oid
            | halted => rw [hP] at hEm; cases hEm
            | running st =>
                rw [hP] at hEm; dsimp only at hEm
                cases hM : st.mode with
                | finished => rw [hM] at hEm; cases hEm
                | checkObj _ _ => rw [hM] at hEm; cases hEm
                | bgWrite _ _ _ _ => rw [hM] at hEm; cases hEm
                | bgRead _ _ _ _ => rw [hM] at hEm; cases hEm
                | bgUnlock _ _ _ _ => rw [hM] at hEm; cases hEm
                | bgDeliver _ rem _ _ => cases rem <;> simp [hM] at hEm
                | idle =>
                    rw [hM] at hEm; dsimp only at hEm
                    have hOwnAct := simOwner_procOf n t hHalf htn (sched m).actor st.rrIdx
                    have hEqP : procOf n t hHalf htn (sched m).actor st.rrIdx = p := by
                      cases hPp : st.proc (procOf n t hHalf htn (sched m).actor st.rrIdx) with
                      | waiting _ _ _ => rw [hPp] at hEm; dsimp only at hEm; split_ifs at hEm; cases hEm; rfl
                      | halted => rw [hPp] at hEm; dsimp only at hEm; split_ifs at hEm; cases hEm; rfl
                      | running s =>
                          rw [hPp] at hEm; dsimp only at hEm
                          cases hAs : A.step (procOf n t hHalf htn (sched m).actor st.rrIdx) s with
                          | invokeOracle _ _ _ =>
                              rw [hAs] at hEm; dsimp only at hEm; split_ifs at hEm <;> cases hEm <;> rfl
                          | readSWMR _ _ _ => rw [hAs] at hEm; cases hEm; rfl
                          | writeSWMR _ _ _ => rw [hAs] at hEm; cases hEm; rfl
                          | localStep _ => rw [hAs] at hEm; cases hEm; rfl
                          | decide _ _ => rw [hAs] at hEm; cases hEm; rfl
                          | done => rw [hAs] at hEm; cases hEm; rfl
                    have hActEq : (sched m).actor = otherSide iKeep := by
                      rw [hEqP, hOwnO] at hOwnAct; exact Option.some.inj hOwnAct.symm
                    rw [hEqP, hActEq] at hEm
                    have hNotPad : some iKeep ≠ some (otherSide iKeep) := fun h =>
                      otherSide_ne iKeep (Option.some.inj h).symm
                    cases hPp : st.proc p with
                    | waiting _ _ _ => rw [hPp] at hEm; simp [hNotPad] at hEm
                    | halted => rw [hPp] at hEm; simp [hNotPad] at hEm
                    | running s =>
                        have hHp := (hCV m).1.hProc p; rw [hOwnO] at hHp
                        rw [hActEq] at hP
                        rcases hHp st hP (by rw [hM]; intro h; cases h) with hEqC | ⟨_, _, _, _, _, hW', _, _⟩
                        · rw [hScfgW, hPp] at hEqC; cases hEqC
                        · rw [hPp] at hW'; cases hW'
        -- For `m1 ≥ nthTrue j0` at an idle visit of `iKeep` to `p`, show `¬ ObjUnlocked cfg o0` and
        -- `|invoked(o0)| < n - k`!
        have hNotUnl : ¬ ObjUnlocked cfg o0 := by
          rintro ⟨mU, jU, hjU⟩
          obtain ⟨m1, hm1, hAct1, st1, hP1, hIdle1, hProc1⟩ :=
            alg3_visits_all (htk := htk) (hkn := hkn) hInfI hNoDec p hpOwn
              (max mU (nthTrue isEv hIsEvInf j0))
          change (cfg m1).proc iKeep = .running st1 at hP1
          have hJ1 : j0 ≤ countBefore isEv m1 := by
            have := countBefore_mono isEv (le_trans (le_max_right _ _) hm1)
            rwa [countBefore_nthTrue isEv hIsEvInf j0] at this
          have hScfgW1 : (scfg m1).proc p = .waiting o0 v0 c0 := by
            rw [← hCfgSimEq m1]; exact hStayW _ hJ1
          have hSt1W : st1.proc p = .waiting o0 v0 c0 := by
            have hp1 := (hCV m1).1.hProc p; rw [hpOwn] at hp1
            rcases hp1 st1 hP1 (by rw [hIdle1]; intro h; cases h) with hEq | ⟨_, _, _, _, hNK, _, _, _⟩
            · rw [← hEq, hScfgW1]
            · exact absurd (Or.inl rfl) hNK
          have hStep1 : (cfg (m1 + 1)).proc iKeep = .running { st1 with mode := .checkObj o0 p } := by
            show (stepConfig algo (cfg m1) (sched m1)).proc iKeep = _
            rw [hAct1]; simp [stepConfig, hP1, algo, alg3_step_eq, alg3Step, hIdle1, hProc1, hSt1W]
          obtain ⟨m2, hm2, hAct2, hNo2⟩ := exists_next_procStep_fin2 hInfI (m1 + 1)
          have hP2 : (cfg m2).proc iKeep = .running { st1 with mode := .checkObj o0 p } := by
            have hStab := proc_stable_fin2 (k := k) (A := A) (hHalf := hHalf) (htn := htn)
              (dflt := dflt) (inp2 := inp2) hm2 hNo2
            change (cfg m2).proc iKeep = (cfg (m1 + 1)).proc iKeep at hStab
            rw [hStab, hStep1]
          have hIm2 : SimInv n t k dflt cfg m2 := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m2
          have hUnlAt2 : (readBG (cfg m2) o0 jU).unlocked = true :=
            (hIm2.hMono mU (by omega)).2.2 o0 jU hjU
          have hOrTrue : ((readBG (cfg m2) o0 (otherSide iKeep)).unlocked || (st1.side o0).unlocked) = true := by
            have hReadSelf2 : readBG (cfg m2) o0 iKeep = st1.side o0 := by
              have hS2 := hIm2.hSideSync iKeep _ o0 hP2
              simp [readBG, hS2, SimRVal.getBG]
            rcases fin2_eq_or_other iKeep jU with hEq | hEq
            · rw [hEq, hReadSelf2] at hUnlAt2; simp [hUnlAt2]
            · rw [hEq] at hUnlAt2; simp [hUnlAt2]
          have hStep2 : (cfg (m2 + 1)).proc iKeep = .running
              { st1 with prop := fnUpd st1.prop o0 ((st1.prop o0).erase p),
                         mode := .bgWrite o0 {p} false n } := by
            show (stepConfig algo (cfg m2) (sched m2)).proc iKeep = _
            rw [hAct2]
            dsimp only [readBG] at hOrTrue
            simp only [stepConfig, hP2, algo, alg3_step_eq, alg3Step, hOrTrue, ↓reduceIte]
          obtain ⟨m2', hm2', hAct2', hNo2'⟩ := exists_next_procStep_fin2 hInfI (m2 + 1)
          have hP2' : (cfg m2').proc iKeep = .running
              { st1 with prop := fnUpd st1.prop o0 ((st1.prop o0).erase p),
                         mode := .bgWrite o0 {p} false n } := by
            have hStab := proc_stable_fin2 (k := k) (A := A) (hHalf := hHalf) (htn := htn)
              (dflt := dflt) (inp2 := inp2) hm2' hNo2'
            change (cfg m2').proc iKeep = (cfg (m2 + 1)).proc iKeep at hStab
            rw [hStab, hStep2]
          have hValAt2' : globVal n t (cfg (m2' + 1)) o0 p = some v0 := by
            have hStep2' : cfg (m2' + 1) = stepConfig algo (cfg m2') (.procStep iKeep) := by
              show stepConfig algo (cfg m2') (sched m2') = _; rw [hAct2']
            simp [globVal, hpOwn, readBG, hStep2', stepConfig, hP2', algo, alg3_step_eq, alg3Step,
              SimRVal.getBG, argOfProc, hSt1W]
          obtain ⟨stPost, hPPost, _⟩ := alg3_not_finished (htk := htk) (hkn := hkn) hNoDec (m2' + 1)
          obtain ⟨m3, hm3, _, st3, hP3, hIdle3, _⟩ :=
            alg3_reaches_idle (htk := htk) (hkn := hkn) hInfI hNoDec (modeMeasure n stPost.mode)
              (m2' + 1) stPost hPPost le_rfl
          change (cfg m3).proc iKeep = .running st3 at hP3
          have hJ3 : j0 ≤ countBefore isEv m3 := by
            have := countBefore_mono isEv (show nthTrue isEv hIsEvInf j0 ≤ m3 by omega)
            rwa [countBefore_nthTrue isEv hIsEvInf j0] at this
          have hScfgW3 : (scfg m3).proc p = .waiting o0 v0 c0 := by
            rw [← hCfgSimEq m3]; exact hStayW _ hJ3
          have hSt3W : st3.proc p = .waiting o0 v0 c0 := by
            have hp3 := (hCV m3).1.hProc p; rw [hpOwn] at hp3
            rcases hp3 st3 hP3 (by rw [hIdle3]; intro h; cases h) with hEq | ⟨_, _, _, _, hNK, _, _, _⟩
            · rw [← hEq, hScfgW3]
            · exact absurd (Or.inl rfl) hNK
          have hIm3 : SimInv n t k dflt cfg m3 := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m3
          have hpInProp3 : p ∈ st3.prop o0 := by
            rcases hIm3.hWaitMem iKeep st3 p o0 v0 c0 hP3 hpOwn hSt3W with hIn | hAct
            · exact hIn
            · simp [InActiveMode, hIdle3] at hAct
          have hValNone3 : (st3.side o0).val p = none := (hIm3.hProp iKeep st3 o0 p hP3 hpInProp3).2.2.1
          have hValSome3 : globVal n t (cfg m3) o0 p = some v0 :=
            (hIm3.hMono (m2' + 1) hm3).2.1 o0 p v0 hValAt2'
          have hRead3 : readBG (cfg m3) o0 iKeep = st3.side o0 := by
            simp [readBG, hIm3.hSideSync iKeep st3 o0 hP3, SimRVal.getBG]
          simp [globVal, hpOwn, hRead3, hValNone3] at hValSome3
        -- Now prove `¬ O.ReadyToRespond o0 ((cfgAt A C0s schedSim j0).oracle o0) p`!
        refine ⟨j0, le_rfl, ?_⟩
        rw [hW0]
        intro hReady
        obtain ⟨_, _, hCardReady⟩ := hReady
        obtain ⟨m1, hm1, hAct1, st1, hP1, hIdle1, hProc1⟩ :=
          alg3_visits_all (htk := htk) (hkn := hkn) hInfI hNoDec p hpOwn (nthTrue isEv hIsEvInf j0)
        change (cfg m1).proc iKeep = .running st1 at hP1
        have hJ1 : j0 ≤ countBefore isEv m1 := by
          have := countBefore_mono isEv hm1
          rwa [countBefore_nthTrue isEv hIsEvInf j0] at this
        have hScfgW1 : (scfg m1).proc p = .waiting o0 v0 c0 := by
          rw [← hCfgSimEq m1]; exact hStayW _ hJ1
        have hSt1W : st1.proc p = .waiting o0 v0 c0 := by
          have hp1 := (hCV m1).1.hProc p; rw [hpOwn] at hp1
          rcases hp1 st1 hP1 (by rw [hIdle1]; intro h; cases h) with hEq | ⟨_, _, _, _, hNK, _, _, _⟩
          · rw [← hEq, hScfgW1]
          · exact absurd (Or.inl rfl) hNK
        have hInvMono : ∀ j1 j2, j1 ≤ j2 → ∀ q,
            (((cfgAt A C0s schedSim j1).oracle o0).invoked q).isSome →
            (((cfgAt A C0s schedSim j2).oracle o0).invoked q).isSome := by
          intro j1 j2 hj q hq
          have hAux : ∀ d, (((cfgAt A C0s schedSim (j1 + d)).oracle o0).invoked q).isSome := by
            intro d
            induction d with
            | zero => exact hq
            | succ d ihd =>
                obtain ⟨vq, hvq⟩ := Option.isSome_iff_exists.mp ihd
                rw [← Nat.add_assoc]
                change (((stepConfig A (cfgAt A C0s schedSim (j1 + d)) _).oracle o0).invoked q).isSome = true
                rw [stepConfig_invoked_mono A _ _ o0 q vq hvq]; rfl
          have hEq : j1 + (j2 - j1) = j2 := by omega
          rw [← hEq]; exact hAux (j2 - j1)
        have hIm1 : SimInv n t k dflt cfg m1 := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m1
        have hSubProp : (Finset.univ.filter fun q : Fin n =>
            (((cfgAt A C0s schedSim j0).oracle o0).invoked q).isSome) ⊆ st1.prop o0 := by
          intro q hq
          have hq1 : (((scfg m1).oracle o0).invoked q).isSome := by
            rw [← hCfgSimEq m1]
            exact hInvMono j0 (countBefore isEv m1) hJ1 q (Finset.mem_filter.mp hq).2
          cases hOwnQ : simOwner n t q with
          | none =>
              rw [(hCV m1).1.hInvNoneD o0 q hOwnQ] at hq1; cases hq1
          | some j =>
              rcases fin2_eq_or_other iKeep j with hEqJ | hEqJ
              · rw [hEqJ] at hOwnQ
                cases hValQ : (st1.side o0).val q with
                | some vq =>
                    by_cases hWq : ∃ v' c', st1.proc q = .waiting o0 v' c'
                    · obtain ⟨v', c', hW'⟩ := hWq
                      rcases hIm1.hWaitMem iKeep st1 q o0 v' c' hP1 hOwnQ hW' with hIn | hAct
                      · exfalso
                        have hN := (hIm1.hProp iKeep st1 o0 q hP1 hIn).2.2.1
                        rw [hValQ] at hN; cases hN
                      · simp [InActiveMode, hIdle1] at hAct
                    · exfalso
                      exact hNotUnl ((hCV m1).1.hValUnl o0 q iKeep st1 hOwnQ hP1
                        (by rw [hValQ]; rfl) (fun v' c' hw => hWq ⟨v', c', hw⟩))
                | none =>
                    by_cases hWq : ∃ v' c', st1.proc q = .waiting o0 v' c'
                    · obtain ⟨v', c', hW'⟩ := hWq
                      rcases hIm1.hWaitMem iKeep st1 q o0 v' c' hP1 hOwnQ hW' with hIn | hAct
                      · exact hIn
                      · simp [InActiveMode, hIdle1] at hAct
                    · exfalso
                      have hN := ((hCV m1).1.hInvRun o0 q iKeep st1 hOwnQ hP1).1 (Or.inl rfl) |>.2.2
                        hValQ (fun v' c' hw => hWq ⟨v', c', hw⟩)
                      rw [hN] at hq1; cases hq1
              · exfalso
                rw [hEqJ] at hOwnQ
                have hNK : ¬ keepInv (otherSide iKeep) o0 := by
                  rintro (hEq | hU)
                  · exact otherSide_ne iKeep hEq
                  · exact hNotUnl hU
                have hN := invoked_none_of_not_keepInv (htk := htk) (hkn := hkn) hKeepOk hPadOk
                  hOwnQ hNK m1
                rw [hN] at hq1; cases hq1
        have hPropBig : n - k ≤ (st1.prop o0).card := le_trans hCardReady (Finset.card_le_card hSubProp)
        have hStep1 : (cfg (m1 + 1)).proc iKeep = .running { st1 with mode := .checkObj o0 p } := by
          show (stepConfig algo (cfg m1) (sched m1)).proc iKeep = _
          rw [hAct1]; simp [stepConfig, hP1, algo, alg3_step_eq, alg3Step, hIdle1, hProc1, hSt1W]
        obtain ⟨m2, hm2, hAct2, hNo2⟩ := exists_next_procStep_fin2 hInfI (m1 + 1)
        have hP2 : (cfg m2).proc iKeep = .running { st1 with mode := .checkObj o0 p } := by
          have hStab := proc_stable_fin2 (k := k) (A := A) (hHalf := hHalf) (htn := htn)
            (dflt := dflt) (inp2 := inp2) hm2 hNo2
          change (cfg m2).proc iKeep = (cfg (m1 + 1)).proc iKeep at hStab
          rw [hStab, hStep1]
        have hIm2 : SimInv n t k dflt cfg m2 := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m2
        have hNotUnlOr : ((readBG (cfg m2) o0 (otherSide iKeep)).unlocked || (st1.side o0).unlocked) = false := by
          have h1 : (readBG (cfg m2) o0 (otherSide iKeep)).unlocked = false := by
            cases hu : (readBG (cfg m2) o0 (otherSide iKeep)).unlocked with
            | false => rfl
            | true => exact absurd ⟨m2, otherSide iKeep, hu⟩ hNotUnl
          have h2 : (st1.side o0).unlocked = false := by
            have hS2 := hIm2.hSideSync iKeep _ o0 hP2
            cases hu : (st1.side o0).unlocked with
            | false => rfl
            | true =>
                exfalso
                exact hNotUnl ⟨m2, iKeep, by simp [readBG, hS2, SimRVal.getBG, hu]⟩
          simp [h1, h2]
        have hStep2 : (cfg (m2 + 1)).proc iKeep = .running
            { st1 with prop := fnUpd st1.prop o0 ∅,
                       mode := .bgWrite o0 (st1.prop o0) true n } := by
          show (stepConfig algo (cfg m2) (sched m2)).proc iKeep = _
          rw [hAct2]
          dsimp only [readBG] at hNotUnlOr
          simp only [stepConfig, hP2, algo, alg3_step_eq, alg3Step, hNotUnlOr, Bool.false_eq_true,
            hPropBig, ↓reduceIte]
        obtain ⟨m2', hm2', hAct2', hNo2'⟩ := exists_next_procStep_fin2 hInfI (m2 + 1)
        have hP2' : (cfg m2').proc iKeep = .running
            { st1 with prop := fnUpd st1.prop o0 ∅,
                       mode := .bgWrite o0 (st1.prop o0) true n } := by
          have hStab := proc_stable_fin2 (k := k) (A := A) (hHalf := hHalf) (htn := htn)
            (dflt := dflt) (inp2 := inp2) hm2' hNo2'
          change (cfg m2').proc iKeep = (cfg (m2 + 1)).proc iKeep at hStab
          rw [hStab, hStep2]
        have hpInProp1 : p ∈ st1.prop o0 := by
          rcases hIm1.hWaitMem iKeep st1 p o0 v0 c0 hP1 hpOwn hSt1W with hIn | hAct
          · exact hIn
          · simp [InActiveMode, hIdle1] at hAct
        have hValAt2' : globVal n t (cfg (m2' + 1)) o0 p = some v0 := by
          have hStep2' : cfg (m2' + 1) = stepConfig algo (cfg m2') (.procStep iKeep) := by
            show stepConfig algo (cfg m2') (sched m2') = _; rw [hAct2']
          simp [globVal, hpOwn, readBG, hStep2', stepConfig, hP2', algo, alg3_step_eq, alg3Step,
            SimRVal.getBG, hpInProp1, argOfProc, hSt1W]
        obtain ⟨stPost, hPPost, _⟩ := alg3_not_finished (htk := htk) (hkn := hkn) hNoDec (m2' + 1)
        obtain ⟨m3, hm3, _, st3, hP3, hIdle3, _⟩ :=
          alg3_reaches_idle (htk := htk) (hkn := hkn) hInfI hNoDec (modeMeasure n stPost.mode)
            (m2' + 1) stPost hPPost le_rfl
        change (cfg m3).proc iKeep = .running st3 at hP3
        have hJ3 : j0 ≤ countBefore isEv m3 := by
          have := countBefore_mono isEv (show nthTrue isEv hIsEvInf j0 ≤ m3 by omega)
          rwa [countBefore_nthTrue isEv hIsEvInf j0] at this
        have hScfgW3 : (scfg m3).proc p = .waiting o0 v0 c0 := by
          rw [← hCfgSimEq m3]; exact hStayW _ hJ3
        have hSt3W : st3.proc p = .waiting o0 v0 c0 := by
          have hp3 := (hCV m3).1.hProc p; rw [hpOwn] at hp3
          rcases hp3 st3 hP3 (by rw [hIdle3]; intro h; cases h) with hEq | ⟨_, _, _, _, hNK, _, _, _⟩
          · rw [← hEq, hScfgW3]
          · exact absurd (Or.inl rfl) hNK
        have hIm3 : SimInv n t k dflt cfg m3 := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m3
        have hpInProp3 : p ∈ st3.prop o0 := by
          rcases hIm3.hWaitMem iKeep st3 p o0 v0 c0 hP3 hpOwn hSt3W with hIn | hAct
          · exact hIn
          · simp [InActiveMode, hIdle3] at hAct
        have hValNone3 : (st3.side o0).val p = none := (hIm3.hProp iKeep st3 o0 p hP3 hpInProp3).2.2.1
        have hValSome3 : globVal n t (cfg m3) o0 p = some v0 :=
          (hIm3.hMono (m2' + 1) hm3).2.1 o0 p v0 hValAt2'
        have hRead3 : readBG (cfg m3) o0 iKeep = st3.side o0 := by
          simp [readBG, hIm3.hSideSync iKeep st3 o0 hP3, SimRVal.getBG]
        simp [globVal, hpOwn, hRead3, hValNone3] at hValSome3
    · intro q hqNotC
      cases hOwnQ : simOwner n t q with
      | none =>
          refine ⟨0, fun j _ hEvJ => ?_⟩
          have h1 := hEvNth j; rw [hEvJ] at h1
          change simEvOf A hHalf htn keepInv (some iKeep) (cfg _) (sched _).actor = some (.procStep q) at h1
          dsimp only [simEvOf] at h1
          cases hP : (cfg (nthTrue isEv hIsEvInf j)).proc (sched (nthTrue isEv hIsEvInf j)).actor with
          | waiting oid _ _ => exact Empty.elim oid
          | halted => rw [hP] at h1; cases h1
          | running st =>
              rw [hP] at h1; dsimp only at h1
              cases hM : st.mode with
              | finished => rw [hM] at h1; cases h1
              | checkObj _ _ => rw [hM] at h1; cases h1
              | bgWrite _ _ _ _ => rw [hM] at h1; cases h1
              | bgRead _ _ _ _ => rw [hM] at h1; cases h1
              | bgUnlock _ _ _ _ => rw [hM] at h1; cases h1
              | bgDeliver _ rem _ _ => cases rem <;> simp [hM] at h1
              | idle =>
                  rw [hM] at h1; dsimp only at h1
                  let pAct := procOf n t hHalf htn (sched (nthTrue isEv hIsEvInf j)).actor st.rrIdx
                  have hOwnP : simOwner n t pAct = some (sched (nthTrue isEv hIsEvInf j)).actor :=
                    simOwner_procOf n t hHalf htn (sched (nthTrue isEv hIsEvInf j)).actor st.rrIdx
                  have hEqP : pAct = q := by
                    cases hPp : st.proc pAct with
                    | waiting _ _ _ => rw [hPp] at h1; dsimp only at h1; split_ifs at h1; cases h1; rfl
                    | halted => rw [hPp] at h1; dsimp only at h1; split_ifs at h1; cases h1; rfl
                    | running s =>
                        rw [hPp] at h1; dsimp only at h1
                        cases hAs : A.step pAct s with
                        | invokeOracle _ _ _ => rw [hAs] at h1; dsimp only at h1; split_ifs at h1 <;> cases h1 <;> rfl
                        | readSWMR _ _ _ => rw [hAs] at h1; cases h1; rfl
                        | writeSWMR _ _ _ => rw [hAs] at h1; cases h1; rfl
                        | localStep _ => rw [hAs] at h1; cases h1; rfl
                        | decide _ _ => rw [hAs] at h1; cases h1; rfl
                        | done => rw [hAs] at h1; cases h1; rfl
                  rw [hEqP, hOwnQ] at hOwnP; cases hOwnP
      | some j =>
          rcases fin2_eq_or_other iKeep j with rfl | rfl
          · exfalso
            exact hqNotC (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOwnQ⟩))
          · have hNotInf : ¬ ∀ m0, ∃ m ≥ m0, ev m = some (.procStep q) := fun hInfQ =>
              hqNotC (Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOwnQ⟩, hInfQ⟩))
            have hBound : ∃ M, ∀ m ≥ M, ev m ≠ some (.procStep q) := by
              by_contra hAll; apply hNotInf; intro m0
              by_contra hNone; apply hAll; exact ⟨m0, fun m hm hEq => hNone ⟨m, hm, hEq⟩⟩
            obtain ⟨M, hM⟩ := hBound
            refine ⟨countBefore isEv M, fun j hj hEvJ => ?_⟩
            have hGeM : M ≤ nthTrue isEv hIsEvInf j := by
              by_contra hLt
              have hLe : countBefore isEv (nthTrue isEv hIsEvInf j + 1) ≤ countBefore isEv M :=
                countBefore_mono isEv (by omega)
              have hT := nthTrue_true isEv hIsEvInf j
              have hInc : countBefore isEv (nthTrue isEv hIsEvInf j + 1) =
                  countBefore isEv (nthTrue isEv hIsEvInf j) + 1 := by simp [countBefore, hT]
              rw [hInc, countBefore_nthTrue isEv hIsEvInf j] at hLe
              omega
            have h1 := hEvNth j; rw [hEvJ] at h1
            exact hM _ hGeM h1
  obtain ⟨hTermSim, _⟩ := hA (inpSim n t inp2) C schedSim hCardC hValidSim hFairSim
  have hp0Mem : p0 ∈ C := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0Own⟩)
  obtain ⟨j, v, hv⟩ := hTermSim p0 hp0Mem
  rw [hCfgAtNth j] at hv
  have hDecNone : (cfg (nthTrue isEv hIsEvInf j)).decided iKeep = none := by
    cases hD : (cfg (nthTrue isEv hIsEvInf j)).decided iKeep with
    | none => rfl
    | some v' => exact absurd hD (hNoDec _ v')
  have hNoneP0 := (hCV (nthTrue isEv hIsEvInf j)).1.hDecNone iKeep hDecNone p0 hp0Own
  rw [hNoneP0] at hv
  cases hv

/-- Combining safety and termination: if `A` solves `t`-resilient consensus over
`kisOracleSpec n k` with `n ≤ 2 * t` and `t ≤ k < n`, then `alg3` solves 2-process wait-free
(`1`-resilient) consensus in pure SWMR atomic registers. -/
theorem alg3_solvesConsensus [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} (dflt : V)
    (hA : SolvesConsensus A (kisOracleSpec n k OId V) t) :
    SolvesConsensus (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) (emptyOracleSpec 2) 1 := by
  intro inp2 correctQ sched _ _ hF
  exact ⟨fun i hi => alg3_termination (htk := htk) (hkn := hkn) hA inp2 correctQ sched hF hi,
    fun M => alg3_safety (htk := htk) (hkn := hkn) hA inp2 sched M⟩

/-- **Theorem 7 (`Section 6`):** There is no algorithm implementing `t`-resilient consensus in
`CARW_{n,t}[n/2 ≤ t ≤ k < n, k-IS]` (and in particular throughout Zone C: `n/2 ≤ t ≤ k < n - 1`),
even under the strong `n - k` progress contract `kisOracleSpec n k`. -/
theorem theorem7_consensus_impossible_from_kIS {n t k : ℕ} {RId RVal OId State V : Type}
    [DecidableEq RId] [DecidableEq OId]
    (hHalf : n ≤ 2 * t) (htk : t ≤ k) (hkn : k < n) {v0 v1 : V} (hne : v0 ≠ v1)
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V) :
    ¬ SolvesConsensus A (kisOracleSpec n k OId V) t := by
  classical
  intro hA
  exact no_swmr_consensus_two hne (alg3_solvesConsensus (hHalf := hHalf) (htk := htk) (hkn := hkn) v0 hA)

/-- **Theorem 7 (resilient oracle form):** Impossibility of `t`-resilient consensus over the
`t`-resilient `k`-IS oracle contract `kisResilientOracleSpec n t k` whenever `n/2 ≤ t ≤ k < n`. -/
theorem theorem7_consensus_impossible_resilient {n t k : ℕ} {RId RVal OId State V : Type}
    [DecidableEq RId] [DecidableEq OId]
    (hHalf : n ≤ 2 * t) (htk : t ≤ k) (hkn : k < n) {v0 v1 : V} (hne : v0 ≠ v1)
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V) :
    ¬ SolvesConsensus A (kisResilientOracleSpec n t k OId V htk) t := fun hRes =>
  theorem7_consensus_impossible_from_kIS hHalf htk hkn hne A
    (solvesConsensus_resilient_to_strong htk A hRes)

/-- **Zone C Strict Separation (`Section 6`):** Throughout Zone C (`n/2 ≤ t ≤ k < n - 1`),
Consensus is strictly stronger than `k`-IS: Consensus implements `k`-IS (`Theorem 5`), whereas no
algorithm using `k`-IS objects can implement `t`-resilient Consensus (`Theorem 7`). -/
theorem theorem7_zoneC_strict_separation {n t k : ℕ} {V : Type} [DecidableEq V]
    (hHalf : n ≤ 2 * t) (htk : t ≤ k) (hkn1 : k < n - 1) {v0 v1 : V} (hne : v0 ≠ v1) :
    ImplementsKIS (compileIS (alg2 n k V)) (consOracleSpec n Unit (Finset (Fin n × V))) t k ∧
    ∀ {RId RVal OId State : Type} [DecidableEq RId] [DecidableEq OId]
      (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V),
      ¬ SolvesConsensus A (kisOracleSpec n k OId V) t :=
  ⟨theorem5_kIS_from_consensus htk,
    fun A => theorem7_consensus_impossible_from_kIS hHalf htk (by omega) hne A⟩

end Theorem7

end PNP.DelporteFRR22ConsensusSeparationTheorem

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DelporteFRR22ImpossibilityTheorem

/-!
# Repaired Two-Process Weighted Borowsky–Gafni Simulation for `k`-IS (Delporte et al. 2022, Section 6)

Auxiliary simulation core supporting Theorem 7 of
- Carole Delporte, Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *"$t$-Resilient $k$-Immediate Snapshot and its Relation with Agreement Problems"*
  (`arXiv:2010.00096v1`), published as *"Distributed computability: Relating $k$-immediate
  snapshot and $x$-set agreement"*, *Information and Computation* **285**, Art. 104815, 2022,
  `doi:10.1016/j.ic.2021.104815`.

## Main Contents

1. **Repaired two-process simulation (`alg3`):** Partitions `Fin n` into `A_0`, `A_1` of size
   `n - t` and initially crashed `D` of size `2 * t - n` whenever `n ≤ 2 * t` and `t ≤ k < n`.
   Two wait-free SWMR processes `Q_0, Q_1` simulate `A_0, A_1` in round-robin, resolving every
   simulated `k`-IS object `o` directly in pure SWMR memory via a weighted Borowsky–Gafni descent:
   an atomic initial batch of size `n - k` unlocks `o`, after which individual processes descend
   wait-freely to level `≥ n - k`. Decisions exit the simulation loop immediately.
2. **Trace invariants and canonical `k`-IS safety (`simInv_cfgAt`, `levelFrozen_ge`, `wbg_card_le`,
   `wbg_snapshot_canonical`, `isValidKIS_of_respTagged`):** Proves that at most `ℓ` processes ever
   reach global level `≤ ℓ`, so every stopping view at level `ℓ ∈ [n - k, n]` coincides with the
   canonical set of processes reaching `≤ ℓ` and satisfies all six `IsValidKIS k` axioms.
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22Alg3WeightedBG

open PNP.DelporteFRR22KISModelCore
open PNP.DelporteFRR22AgreementEquivTheorem
open PNP.DelporteFRR22ImpossibilityTheorem

/-! ## Section 1: Repaired Two-Process Weighted Borowsky–Gafni Simulation (`alg3`) -/

section SimAlg3

/-- The other simulator index in `Fin 2`. -/
def otherSide (i : Fin 2) : Fin 2 :=
  ⟨1 - i.val, by omega⟩

/-- `otherSide i` is distinct from `i`. -/
theorem otherSide_ne (i : Fin 2) : otherSide i ≠ i := by
  intro h
  have := congrArg Fin.val h
  dsimp [otherSide] at this
  omega

/-- `otherSide` is an involution. -/
theorem otherSide_invol (i : Fin 2) : otherSide (otherSide i) = i := by
  apply Fin.ext
  dsimp [otherSide]
  omega

/-- Any `j : Fin 2` equals either `i` or `otherSide i`. -/
theorem fin2_eq_or_other (i j : Fin 2) : j = i ∨ j = otherSide i := by
  by_cases h : j.val = i.val
  · exact Or.inl (Fin.ext h)
  · right; apply Fin.ext; dsimp [otherSide]; omega

/-- Partition of `Fin n` into `A_0` (`0 .. n - t - 1`), `A_1` (`n - t .. 2(n - t) - 1`),
and initially crashed `D` (`2(n - t) .. n - 1`). -/
def simOwner (n t : ℕ) (p : Fin n) : Option (Fin 2) :=
  if p.val < n - t then some 0
  else if p.val < 2 * (n - t) then some 1
  else none

/-- The `idx`-th simulated process owned by simulator `i : Fin 2` (modulo `n - t`). -/
def procOf (n t : ℕ) (hHalf : n ≤ 2 * t) (htn : t < n) (i : Fin 2) (idx : ℕ) : Fin n :=
  ⟨i.val * (n - t) + idx % (n - t), by
    have hMod : idx % (n - t) < n - t := Nat.mod_lt idx (by omega)
    have hi : i.val ≤ 1 := by omega
    have hMul : i.val * (n - t) ≤ n - t := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h0 | h1
      · simp [h0]
      · simp [h1]
    omega⟩

/-- `procOf` always belongs to simulator `i`. -/
theorem simOwner_procOf (n t : ℕ) (hHalf : n ≤ 2 * t) (htn : t < n) (i : Fin 2) (idx : ℕ) :
    simOwner n t (procOf n t hHalf htn i idx) = some i := by
  have hMod : idx % (n - t) < n - t := Nat.mod_lt idx (by omega)
  dsimp [simOwner, procOf]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show i.val ≤ 1 by omega) with h0 | h1
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0
    simp [hMod]
  · have hi1 : i = 1 := Fin.ext h1
    subst hi1
    have hNot : ¬ (n - t + idx % (n - t) < n - t) := by omega
    have hLt : n - t + idx % (n - t) < 2 * (n - t) := by omega
    simp [hNot, hLt]

/-- Every process owned by `i` is `procOf ... i idx` for a unique index `idx < n - t`. -/
theorem exists_idx_procOf {n t : ℕ} (hHalf : n ≤ 2 * t) (htn : t < n) {i : Fin 2} {p : Fin n}
    (hOwn : simOwner n t p = some i) :
    ∃ idx < n - t, procOf n t hHalf htn i idx = p := by
  dsimp [simOwner] at hOwn
  split_ifs at hOwn with h1 h2
  · have hi : i = 0 := Option.some.inj hOwn.symm
    subst hi
    refine ⟨p.val, h1, Fin.ext ?_⟩
    simp [procOf, Nat.mod_eq_of_lt h1]
  · have hi : i = 1 := Option.some.inj hOwn.symm
    subst hi
    refine ⟨p.val - (n - t), by omega, Fin.ext ?_⟩
    simp only [procOf, Fin.val_one, Nat.one_mul,
      Nat.mod_eq_of_lt (show p.val - (n - t) < n - t by omega)]
    omega

/-- The set `A_i` of simulated processes owned by simulator `i : Fin 2`. -/
def sideProcs (n t : ℕ) (i : Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n => simOwner n t p = some i

/-- Each simulator owns exactly `n - t` processes (`|A_i| = n - t`). -/
theorem card_sideProcs {n t : ℕ} (hHalf : n ≤ 2 * t) (htn : t < n) (i : Fin 2) :
    (sideProcs n t i).card = n - t := by
  let f : Fin (n - t) → Fin n := fun j => procOf n t hHalf htn i j.val
  have hInj : Function.Injective f := by
    intro a b hab
    have hv := congrArg Fin.val hab
    dsimp [f, procOf] at hv
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hv
    exact Fin.ext (by omega)
  have hEq : sideProcs n t i = Finset.univ.image f := by
    ext p
    simp only [sideProcs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hOwn
      obtain ⟨idx, hlt, heq⟩ := exists_idx_procOf hHalf htn hOwn
      exact ⟨⟨idx, hlt⟩, heq⟩
    · rintro ⟨j, rfl⟩
      exact simOwner_procOf n t hHalf htn i j.val
  rw [hEq, Finset.card_image_of_injective _ hInj, Finset.card_fin]

/-- Per-object SWMR state owned by one simulator (`Q_0` or `Q_1`) in the weighted Borowsky–Gafni
simulation of `k`-IS object `o`. -/
structure BGSide (n : ℕ) (V : Type) where
  -- Current Borowsky–Gafni descent level (`n + 1` until entered, monotone non-increasing).
  level : Fin n → ℕ
  -- Argument value written when a process enters its descent (write-once).
  val : Fin n → Option V
  -- Set to `true` once this simulator's initial batch of size `n - k` terminates on `o`.
  unlocked : Bool

/-- Initial empty `BGSide`: all processes at level `n + 1`, no values, unlocked `false`. -/
def BGSide.empty (n : ℕ) (V : Type) : BGSide n V :=
  { level := fun _ => n + 1, val := fun _ => none, unlocked := false }

/-- SWMR register identifiers for the 2-process simulation `alg3`. -/
inductive SimRId (n : ℕ) (RId OId : Type) where
  -- Simulated register `(r, p)` of `A`, written by `Q_i` when `p ∈ A_i`.
  | simMem (r : RId) (p : Fin n)
  -- Weighted Borowsky–Gafni coordination register for `k`-IS object `o`.
  | bgReg (o : OId)
  deriving DecidableEq

/-- SWMR register values for the 2-process simulation `alg3`. -/
inductive SimRVal (n : ℕ) (RVal V : Type) where
  -- Value of a simulated register `simMem`.
  | memVal (v : RVal)
  -- Value of a coordination register `bgReg`.
  | bgVal (b : BGSide n V)

/-- Extract a simulated register value with fallback `dflt`. -/
def SimRVal.getMem {n : ℕ} {RVal V : Type} (dflt : RVal) : SimRVal n RVal V → RVal
  | .memVal v => v
  | .bgVal _ => dflt

/-- Extract a `BGSide` value with fallback `BGSide.empty`. -/
def SimRVal.getBG (n : ℕ) (V : Type) {RVal : Type} : SimRVal n RVal V → BGSide n V
  | .bgVal b => b
  | .memVal _ => BGSide.empty n V

/-- Local execution mode of simulator `Q_i` (`i : Fin 2`). -/
inductive SimMode (n : ℕ) (OId V : Type) where
  -- Round-robin dispatch over `A_i`.
  | idle
  -- Reading `Q_{1-i}`'s `BGSide` for object `o` to test unlock or initial-batch threshold.
  | checkObj (o : OId) (p : Fin n)
  -- Atomically lowering the level of active entity `E` to `ℓ` in `Q_i`'s `bgReg o`.
  | bgWrite (o : OId) (E : Finset (Fin n)) (isInit : Bool) (ℓ : ℕ)
  -- Atomically reading `Q_{1-i}`'s `bgReg o` to form the snapshot view at level `ℓ`.
  | bgRead (o : OId) (E : Finset (Fin n)) (isInit : Bool) (ℓ : ℕ)
  -- Publishing `unlocked := true` before delivering the initial batch's view `S` at level `ℓ`.
  | bgUnlock (o : OId) (E : Finset (Fin n)) (ℓ : ℕ) (S : Finset (Fin n × V))
  -- Delivering view `S` (from stopping level `ℓ`) one simulated process at a time.
  | bgDeliver (o : OId) (rem : List (Fin n)) (ℓ : ℕ) (S : Finset (Fin n × V))
  -- Halted immediately after deciding (explicit loop exit).
  | finished

/-- Local state of simulator `Q_i` (`i : Fin 2`). -/
structure SimState (n : ℕ) (OId State V : Type) where
  -- Current round-robin cursor modulo `n - t`.
  rrIdx : ℕ
  -- Simulated `ProcStatus` for each process in `A_i`.
  proc : Fin n → ProcStatus OId (fun _ => V) (fun _ => Finset (Fin n × V)) State
  -- Pending processes in `A_i` waiting to enter weighted Borowsky–Gafni on object `o`.
  prop : OId → Finset (Fin n)
  -- Local exact mirror of `Q_i`'s own `bgReg o` SWMR register.
  side : OId → BGSide n V
  -- Current execution mode.
  mode : SimMode n OId V

/-- Combined level function seen by simulator `i` from `myS` and `otS`. -/
def combLevel (n t : ℕ) {V : Type} (i : Fin 2) (myS otS : BGSide n V) (q : Fin n) : ℕ :=
  match simOwner n t q with
  | some j => if j = i then myS.level q else otS.level q
  | none => n + 1

/-- Combined value function seen by simulator `i` from `myS` and `otS`. -/
def combVal (n t : ℕ) {V : Type} (i : Fin 2) (myS otS : BGSide n V) (q : Fin n) : Option V :=
  match simOwner n t q with
  | some j => if j = i then myS.val q else otS.val q
  | none => none

/-- Snapshot view at level `ℓ` formed by simulator `i` from `myS` and `otS`. -/
def bgSnapshot (n t : ℕ) {V : Type} [DecidableEq V] (dflt : V) (i : Fin 2)
    (myS otS : BGSide n V) (ℓ : ℕ) : Finset (Fin n × V) :=
  (Finset.univ.filter fun q : Fin n =>
      combLevel n t i myS otS q ≤ ℓ ∧ (combVal n t i myS otS q).isSome).image
    fun q => (q, (combVal n t i myS otS q).getD dflt)

/-- Membership characterization of `bgSnapshot` (independent of `dflt`). -/
theorem mem_bgSnapshot {n t : ℕ} {V : Type} [DecidableEq V] {dflt : V} {i : Fin 2}
    {myS otS : BGSide n V} {ℓ : ℕ} {q : Fin n} {v : V} :
    (q, v) ∈ bgSnapshot n t dflt i myS otS ℓ ↔
      combLevel n t i myS otS q ≤ ℓ ∧ combVal n t i myS otS q = some v := by
  constructor
  · intro h
    obtain ⟨q', hq', hEq⟩ := Finset.mem_image.mp h
    have hF := (Finset.mem_filter.mp hq').2
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hF.2
    simp only [hv', Option.getD_some, Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact ⟨hF.1, hv'⟩
  · rintro ⟨hle, hv⟩
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, by rw [hv]; rfl⟩,
      by rw [hv]; rfl⟩

/-- Cardinality of `bgSnapshot`: one pair per qualifying process. -/
theorem card_bgSnapshot {n t : ℕ} {V : Type} [DecidableEq V] (dflt : V) (i : Fin 2)
    (myS otS : BGSide n V) (ℓ : ℕ) :
    (bgSnapshot n t dflt i myS otS ℓ).card =
      (Finset.univ.filter fun q : Fin n =>
        combLevel n t i myS otS q ≤ ℓ ∧ (combVal n t i myS otS q).isSome).card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ hEq
  exact congrArg Prod.fst hEq

/-- Extract the invocation argument of `q` from `proc q` (falling back to `oldVal q`). -/
def argOfProc {n : ℕ} {OId State V : Type}
    (proc : Fin n → ProcStatus OId (fun _ => V) (fun _ => Finset (Fin n × V)) State)
    (oldVal : Fin n → Option V) (q : Fin n) : Option V :=
  match proc q with
  | .waiting _ v _ => some v
  | _ => oldVal q

/-- Helper for single-point function update. -/
def fnUpd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- One step of simulator `Q_i` in the repaired weighted Borowsky–Gafni simulation (`alg3`). -/
noncomputable def alg3Step {n t : ℕ} {RId RVal OId State V : Type}
    [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htn : t < n) (k : ℕ) (dflt : V)
    (i : Fin 2) (st : SimState n OId State V) :
    Action 2 (SimRId n RId OId) (SimRVal n RVal V) Empty Empty.elim Empty.elim
      (SimState n OId State V) V :=
  let nextRR := (st.rrIdx + 1) % (n - t)
  match st.mode with
  | .finished => .done
  | .idle =>
      let p := procOf n t hHalf htn i st.rrIdx
      match st.proc p with
      | .halted => .localStep { st with rrIdx := nextRR }
      | .waiting o _ _ => .localStep { st with mode := .checkObj o p }
      | .running s =>
          match A.step p s with
          | .readSWMR r target cont =>
              match simOwner n t target with
              | none =>
                  .localStep { st with
                    rrIdx := nextRR
                    proc := fnUpd st.proc p (.running (cont (A.initMem r target))) }
              | some j =>
                  .readSWMR (.simMem r target) j fun rv =>
                    { st with
                      rrIdx := nextRR
                      proc := fnUpd st.proc p (.running (cont (rv.getMem (A.initMem r target)))) }
          | .writeSWMR r val next =>
              .writeSWMR (.simMem r p) (.memVal val)
                { st with rrIdx := nextRR, proc := fnUpd st.proc p (.running next) }
          | .localStep next =>
              .localStep { st with rrIdx := nextRR, proc := fnUpd st.proc p (.running next) }
          | .done =>
              .localStep { st with rrIdx := nextRR, proc := fnUpd st.proc p .halted }
          | .decide out _ =>
              .decide out { st with mode := .finished }
          | .invokeOracle o v cont =>
              if ((st.side o).val p).isSome then
                .localStep { st with rrIdx := nextRR, proc := fnUpd st.proc p .halted }
              else
                .localStep { st with
                  proc := fnUpd st.proc p (.waiting o v cont)
                  prop := fnUpd st.prop o (insert p (st.prop o))
                  mode := .checkObj o p }
  | .checkObj o p =>
      .readSWMR (.bgReg o) (otherSide i) fun rv =>
        let ot := rv.getBG n V
        if ot.unlocked || (st.side o).unlocked then
          { st with
            prop := fnUpd st.prop o ((st.prop o).erase p)
            mode := .bgWrite o {p} false n }
        else if n - k ≤ (st.prop o).card then
          { st with
            prop := fnUpd st.prop o ∅
            mode := .bgWrite o (st.prop o) true n }
        else
          { st with rrIdx := nextRR, mode := .idle }
  | .bgWrite o E isInit ℓ =>
      let cur := st.side o
      let newSide : BGSide n V :=
        { level := fun q => if q ∈ E then ℓ else cur.level q
          val := fun q => if q ∈ E then argOfProc st.proc cur.val q else cur.val q
          unlocked := cur.unlocked }
      .writeSWMR (.bgReg o) (.bgVal newSide)
        { st with side := fnUpd st.side o newSide, mode := .bgRead o E isInit ℓ }
  | .bgRead o E isInit ℓ =>
      .readSWMR (.bgReg o) (otherSide i) fun rv =>
        let ot := rv.getBG n V
        let S := bgSnapshot n t dflt i (st.side o) ot ℓ
        if ℓ ≤ S.card then
          if isInit then
            { st with mode := .bgUnlock o E ℓ S }
          else
            { st with mode := .bgDeliver o E.toList ℓ S }
        else
          { st with mode := .bgWrite o E isInit (ℓ - 1) }
  | .bgUnlock o E ℓ S =>
      let newSide : BGSide n V := { st.side o with unlocked := true }
      .writeSWMR (.bgReg o) (.bgVal newSide)
        { st with side := fnUpd st.side o newSide, mode := .bgDeliver o E.toList ℓ S }
  | .bgDeliver o rem ℓ S =>
      match rem with
      | [] => .localStep { st with rrIdx := nextRR, mode := .idle }
      | p :: rest =>
          let nextP := match st.proc p with
            | .waiting _ _ cont => .running (cont S)
            | other => other
          .localStep { st with proc := fnUpd st.proc p nextP, mode := .bgDeliver o rest ℓ S }

/-- Repaired 2-process pure-SWMR simulation algorithm `alg3` for `n ≤ 2 * t`, `t ≤ k < n`. -/
noncomputable def alg3 {n t : ℕ} {RId RVal OId State V : Type}
    [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htn : t < n) (k : ℕ) (dflt : V) :
    SWMRAlgo 2 (SimRId n RId OId) (SimRVal n RVal V) (SimState n OId State V) V V where
  initMem
    | .simMem r p, _ => .memVal (A.initMem r p)
    | .bgReg _, _ => .bgVal (BGSide.empty n V)
  init _ v :=
    { rrIdx := 0
      proc := fun p => .running (A.init p v)
      prop := fun _ => ∅
      side := fun _ => BGSide.empty n V
      mode := .idle }
  step i st := alg3Step A hHalf htn k dflt i st

/-- Unfolding lemma for `(alg3 ...).step` without exposing `alg3` inside `cfgAt`. -/
theorem alg3_step_eq {n t : ℕ} {RId RVal OId State V : Type}
    [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htn : t < n) (k : ℕ) (dflt : V) (i : Fin 2)
    (st : SimState n OId State V) :
    (alg3 A hHalf htn k dflt).step i st = alg3Step A hHalf htn k dflt i st :=
  rfl

end SimAlg3

/-! ## Section 2: Weighted Borowsky–Gafni Invariants and `k`-IS Safety -/

section WeightedBG

variable {n t k : ℕ} {RId RVal OId State V : Type}

/-- Configuration abbreviation for the 2-process simulation `alg3`. -/
abbrev SimCfg (n : ℕ) (RId RVal OId State V : Type) : Type :=
  SWMRConfig 2 (SimRId n RId OId) (SimRVal n RVal V) (SimState n OId State V) V

/-- Read simulator `i`'s coordination register `bgReg o` from configuration `C`. -/
def readBG (C : SimCfg n RId RVal OId State V) (o : OId) (i : Fin 2) : BGSide n V :=
  (C.mem (.bgReg o) i).getBG n V

/-- Global level of simulated process `q` on `k`-IS object `o` in configuration `C`. -/
def globLevel (n t : ℕ) (C : SimCfg n RId RVal OId State V) (o : OId) (q : Fin n) : ℕ :=
  match simOwner n t q with
  | some j => (readBG C o j).level q
  | none => n + 1

/-- Global invocation argument of simulated process `q` on `k`-IS object `o` in `C`. -/
def globVal (n t : ℕ) (C : SimCfg n RId RVal OId State V) (o : OId) (q : Fin n) : Option V :=
  match simOwner n t q with
  | some j => (readBG C o j).val q
  | none => none

/-- Combined level from `readBG C o i` and `readBG C o (otherSide i)` equals `globLevel`. -/
theorem combLevel_readBG (C : SimCfg n RId RVal OId State V) (o : OId) (i : Fin 2) (q : Fin n) :
    combLevel n t i (readBG C o i) (readBG C o (otherSide i)) q = globLevel n t C o q := by
  dsimp [combLevel, globLevel]
  cases hOwn : simOwner n t q with
  | none => rfl
  | some j =>
      rcases fin2_eq_or_other i j with rfl | rfl
      · simp
      · simp [otherSide_ne i]

/-- Combined value from `readBG C o i` and `readBG C o (otherSide i)` equals `globVal`. -/
theorem combVal_readBG (C : SimCfg n RId RVal OId State V) (o : OId) (i : Fin 2) (q : Fin n) :
    combVal n t i (readBG C o i) (readBG C o (otherSide i)) q = globVal n t C o q := by
  dsimp [combVal, globVal]
  cases hOwn : simOwner n t q with
  | none => rfl
  | some j =>
      rcases fin2_eq_or_other i j with rfl | rfl
      · simp
      · simp [otherSide_ne i]

/-- Global snapshot view at level `ℓ` in configuration `C` (independent of simulator side `i`). -/
theorem mem_bgSnapshot_readBG [DecidableEq V] {dflt : V} {C : SimCfg n RId RVal OId State V}
    {o : OId} {i : Fin 2} {ℓ : ℕ} {q : Fin n} {v : V} :
    (q, v) ∈ bgSnapshot n t dflt i (readBG C o i) (readBG C o (otherSide i)) ℓ ↔
      globLevel n t C o q ≤ ℓ ∧ globVal n t C o q = some v := by
  rw [mem_bgSnapshot, combLevel_readBG, combVal_readBG]

/-- Per-object floor invariant ensuring every weighted Borowsky–Gafni descent stops at level
`ℓ ≥ n - k`, both for initial batches (`isInit = true`, `|E| ≥ n - k`) and post-unlock singletons
(`isInit = false`, witnessed by an already-reached set `W` disjoint from `E`). -/
def FloorInv (n t k : ℕ) (C : SimCfg n RId RVal OId State V) (o : OId)
    (E : Finset (Fin n)) (isInit : Bool) (ℓ : ℕ) : Prop :=
  n - k ≤ ℓ ∧ ℓ ≤ n ∧
  if isInit then n - k ≤ E.card
  else ∃ ℓs : ℕ, n - k ≤ ℓs ∧ ℓs ≤ n ∧ (if ℓs = n then ℓ = n else ℓs + 1 ≤ ℓ) ∧
    ∃ W : Finset (Fin n), ℓs ≤ W.card ∧ Disjoint E W ∧
      ∀ q ∈ W, globLevel n t C o q ≤ ℓs

/-- `FloorInv` is preserved whenever global levels only decrease. -/
theorem floorInv_mono {C C' : SimCfg n RId RVal OId State V} {o : OId}
    {E : Finset (Fin n)} {isInit : Bool} {ℓ : ℕ}
    (hF : FloorInv n t k C o E isInit ℓ)
    (hLe : ∀ q, globLevel n t C' o q ≤ globLevel n t C o q) :
    FloorInv n t k C' o E isInit ℓ := by
  refine ⟨hF.1, hF.2.1, ?_⟩
  cases isInit with
  | true => exact hF.2.2
  | false =>
      obtain ⟨ℓs, h1, h2, h3, W, hWcard, hDisj, hWle⟩ := hF.2.2
      exact ⟨ℓs, h1, h2, h3, W, hWcard, hDisj, fun q hq => le_trans (hLe q) (hWle q hq)⟩

/-- Active-entity membership predicate for a process `q` waiting on object `o`. -/
def InActiveMode (o : OId) (q : Fin n) : SimMode n OId V → Prop
  | .bgWrite o' E _ _ => o' = o ∧ q ∈ E
  | .bgRead o' E _ _ => o' = o ∧ q ∈ E
  | .bgUnlock o' E _ _ => o' = o ∧ q ∈ E
  | .bgDeliver o' rem _ _ => o' = o ∧ q ∈ rem
  | _ => False

/-- Per-mode well-formedness predicate for simulator `i` at step `m` of trace `cfg`. -/
def ModeInv [DecidableEq V] (n t k : ℕ) (dflt : V) (cfg : ℕ → SimCfg n RId RVal OId State V)
    (m : ℕ) (i : Fin 2) (st : SimState n OId State V) : Prop :=
  match st.mode with
  | .idle => True
  | .finished => True
  | .checkObj o p => p ∈ st.prop o
  | .bgWrite o E isInit ℓ =>
      E.Nonempty ∧
      (∀ q ∈ E, simOwner n t q = some i ∧ q ∉ st.prop o ∧ (st.side o).level q = ℓ + 1 ∧
        ∃ v cont, st.proc q = .waiting o v cont ∧
          ((st.side o).val q = none ∨ (st.side o).val q = some v)) ∧
      FloorInv n t k (cfg m) o E isInit ℓ ∧
      (ℓ < n → ∃ mw mr, mw < mr ∧ mr < m ∧
        (∀ q ∈ E, globLevel n t (cfg (mw + 1)) o q = ℓ + 1) ∧
        (Finset.univ.filter fun y : Fin n => globLevel n t (cfg mr) o y ≤ ℓ + 1).card < ℓ + 1) ∧
      (isInit = false → ∃ j, (readBG (cfg m) o j).unlocked = true)
  | .bgRead o E isInit ℓ =>
      E.Nonempty ∧
      (∀ q ∈ E, simOwner n t q = some i ∧ q ∉ st.prop o ∧ (st.side o).level q = ℓ ∧
        ∃ v cont, st.proc q = .waiting o v cont ∧ (st.side o).val q = some v) ∧
      FloorInv n t k (cfg m) o E isInit ℓ ∧
      (∃ mw < m, ∀ q ∈ E, globLevel n t (cfg (mw + 1)) o q = ℓ) ∧
      (isInit = false → ∃ j, (readBG (cfg m) o j).unlocked = true)
  | .bgUnlock o E ℓ S =>
      E.Nonempty ∧
      (∀ q ∈ E, simOwner n t q = some i ∧ q ∉ st.prop o ∧ (st.side o).level q = ℓ ∧
        ∃ v cont, st.proc q = .waiting o v cont ∧ (st.side o).val q = some v) ∧
      n - k ≤ ℓ ∧ ℓ ≤ n ∧ ℓ ≤ S.card ∧
      (∃ mr < m,
        S = bgSnapshot n t dflt i (readBG (cfg mr) o i) (readBG (cfg mr) o (otherSide i)) ℓ ∧
        ∀ q ∈ E, globLevel n t (cfg mr) o q = ℓ)
  | .bgDeliver o rem ℓ S =>
      rem.Nodup ∧
      (∀ q ∈ rem, simOwner n t q = some i ∧ q ∉ st.prop o ∧ (st.side o).level q = ℓ ∧
        ∃ v cont, st.proc q = .waiting o v cont ∧ (st.side o).val q = some v) ∧
      n - k ≤ ℓ ∧ ℓ ≤ n ∧ ℓ ≤ S.card ∧
      (∃ j, (readBG (cfg m) o j).unlocked = true) ∧
      (∃ mr < m,
        S = bgSnapshot n t dflt i (readBG (cfg mr) o i) (readBG (cfg mr) o (otherSide i)) ℓ ∧
        ∀ q ∈ rem, globLevel n t (cfg mr) o q = ℓ)

/-- Bundled trace invariant for a 2-process run `cfg` of `alg3` at step `m`. -/
structure SimInv [DecidableEq V] (n t k : ℕ) (dflt : V) (cfg : ℕ → SimCfg n RId RVal OId State V)
    (m : ℕ) : Prop where
  -- Each simulator's `side` mirrors its own `bgReg` SWMR register.
  hSideSync : ∀ i st o, (cfg m).proc i = .running st →
    (cfg m).mem (.bgReg o) i = .bgVal (st.side o)
  -- `bgReg` well-formedness: ownership isolation, bounds, `level ≤ n ↔ val.isSome`, unlock witness.
  hBG : ∀ i o,
    (∀ q, simOwner n t q ≠ some i →
      (readBG (cfg m) o i).level q = n + 1 ∧ (readBG (cfg m) o i).val q = none) ∧
    (∀ q, (readBG (cfg m) o i).level q ≤ n + 1) ∧
    (∀ q, (readBG (cfg m) o i).level q ≤ n ↔ ((readBG (cfg m) o i).val q).isSome) ∧
    ((readBG (cfg m) o i).unlocked = true →
      ∃ ℓs, n - k ≤ ℓs ∧ ℓs ≤ n ∧
        ℓs ≤ (Finset.univ.filter fun q : Fin n => globLevel n t (cfg m) o q ≤ ℓs).card)
  -- Every process in `st.prop o` belongs to `i`, is unstarted on `o`, and waits on `o`.
  hProp : ∀ i st o q, (cfg m).proc i = .running st → q ∈ st.prop o →
    simOwner n t q = some i ∧ (st.side o).level q = n + 1 ∧ (st.side o).val q = none ∧
    ∃ v cont, st.proc q = .waiting o v cont
  -- Every simulated process owned by `i` and waiting on `o` is either in `st.prop o` or active.
  hWaitMem : ∀ i st q o v cont, (cfg m).proc i = .running st → simOwner n t q = some i →
    st.proc q = .waiting o v cont → q ∈ st.prop o ∨ InActiveMode o q st.mode
  -- Per-mode invariant.
  hMode : ∀ i st, (cfg m).proc i = .running st → ModeInv n t k dflt cfg m i st
  -- Drop witness: reaching level `≤ ℓ < n` was preceded by a write and failing scan at `ℓ + 1`.
  hDrop : ∀ o q ℓ, ℓ < n → globLevel n t (cfg m) o q ≤ ℓ →
    ∃ mw mr, mw < mr ∧ mr < m ∧ globLevel n t (cfg (mw + 1)) o q = ℓ + 1 ∧
      (Finset.univ.filter fun y : Fin n => globLevel n t (cfg mr) o y ≤ ℓ + 1).card < ℓ + 1
  -- Monotonicity of `globLevel`, `globVal`, and `unlocked` up to step `m`.
  hMono : ∀ m1 ≤ m,
    (∀ o q, globLevel n t (cfg m) o q ≤ globLevel n t (cfg m1) o q) ∧
    (∀ o q v, globVal n t (cfg m1) o q = some v → globVal n t (cfg m) o q = some v) ∧
    (∀ o j, (readBG (cfg m1) o j).unlocked = true → (readBG (cfg m) o j).unlocked = true)

private theorem globLevel_le_n_iff_val [DecidableEq V] {dflt : V}
    {cfg : ℕ → SimCfg n RId RVal OId State V} {m : ℕ}
    (hI : SimInv n t k dflt cfg m) (o : OId) (q : Fin n) :
    globLevel n t (cfg m) o q ≤ n ↔ (globVal n t (cfg m) o q).isSome := by
  dsimp [globLevel, globVal]
  cases hOwn : simOwner n t q with
  | none => simp
  | some j => exact (hI.hBG j o).2.2.1 q

private theorem card_bgSnapshot_eq_filter_level [DecidableEq V] {dflt : V}
    {cfg : ℕ → SimCfg n RId RVal OId State V} {m : ℕ}
    (hI : SimInv n t k dflt cfg m) (o : OId) (i : Fin 2) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    (bgSnapshot n t dflt i (readBG (cfg m) o i) (readBG (cfg m) o (otherSide i)) ℓ).card =
      (Finset.univ.filter fun q : Fin n => globLevel n t (cfg m) o q ≤ ℓ).card := by
  rw [card_bgSnapshot]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, combLevel_readBG, combVal_readBG]
  constructor
  · exact fun h => h.1
  · intro hle
    exact ⟨hle, (globLevel_le_n_iff_val hI o q).mp (le_trans hle hℓ)⟩

private theorem modeInv_step_other [DecidableEq V] {dflt : V}
    {cfg : ℕ → SimCfg n RId RVal OId State V} {m : ℕ}
    {i : Fin 2} {st : SimState n OId State V}
    (hM : ModeInv n t k dflt cfg m i st)
    (hLe : ∀ o q, globLevel n t (cfg (m + 1)) o q ≤ globLevel n t (cfg m) o q)
    (hUnl : ∀ o j, (readBG (cfg m) o j).unlocked = true →
      (readBG (cfg (m + 1)) o j).unlocked = true) :
    ModeInv n t k dflt cfg (m + 1) i st := by
  cases hm : st.mode with
  | idle => simp [ModeInv, hm]
  | finished => simp [ModeInv, hm]
  | checkObj o p => simpa [ModeInv, hm] using hM
  | bgWrite o E isInit ℓ =>
      simp only [ModeInv, hm] at hM ⊢
      obtain ⟨hNE, hE, hFl, hPrev, hUnlE⟩ := hM
      refine ⟨hNE, hE, floorInv_mono hFl (hLe o), ?_, ?_⟩
      · intro hlt
        obtain ⟨mw, mr, h1, h2, h3, h4⟩ := hPrev hlt
        exact ⟨mw, mr, h1, by omega, h3, h4⟩
      · intro hf
        obtain ⟨j, hj⟩ := hUnlE hf
        exact ⟨j, hUnl o j hj⟩
  | bgRead o E isInit ℓ =>
      simp only [ModeInv, hm] at hM ⊢
      obtain ⟨hNE, hE, hFl, ⟨mw, hmw, hW⟩, hUnlE⟩ := hM
      refine ⟨hNE, hE, floorInv_mono hFl (hLe o), ⟨mw, by omega, hW⟩, ?_⟩
      intro hf
      obtain ⟨j, hj⟩ := hUnlE hf
      exact ⟨j, hUnl o j hj⟩
  | bgUnlock o E ℓ S =>
      simp only [ModeInv, hm] at hM ⊢
      obtain ⟨hNE, hE, h1, h2, h3, ⟨mr, hmr, hS, hL⟩⟩ := hM
      exact ⟨hNE, hE, h1, h2, h3, ⟨mr, by omega, hS, hL⟩⟩
  | bgDeliver o rem ℓ S =>
      simp only [ModeInv, hm] at hM ⊢
      obtain ⟨hND, hR, h1, h2, h3, ⟨j, hj⟩, ⟨mr, hmr, hS, hL⟩⟩ := hM
      exact ⟨hND, hR, h1, h2, h3, ⟨j, hUnl o j hj⟩, ⟨mr, by omega, hS, hL⟩⟩

private theorem simInv_step_mem_eq [DecidableEq V] {dflt : V}
    {cfg : ℕ → SimCfg n RId RVal OId State V} {m : ℕ}
    (hI : SimInv n t k dflt cfg m)
    (hBGMem : ∀ o j, (cfg (m + 1)).mem (.bgReg o) j = (cfg m).mem (.bgReg o) j)
    (iAct : Fin 2)
    (hOther : ∀ j ≠ iAct, (cfg (m + 1)).proc j = (cfg m).proc j)
    (hActSync : ∀ st o, (cfg (m + 1)).proc iAct = .running st →
      (cfg (m + 1)).mem (.bgReg o) iAct = .bgVal (st.side o))
    (hActProp : ∀ st o q, (cfg (m + 1)).proc iAct = .running st → q ∈ st.prop o →
      simOwner n t q = some iAct ∧ (st.side o).level q = n + 1 ∧ (st.side o).val q = none ∧
      ∃ v cont, st.proc q = .waiting o v cont)
    (hActWait : ∀ st q o v cont, (cfg (m + 1)).proc iAct = .running st →
      simOwner n t q = some iAct → st.proc q = .waiting o v cont →
      q ∈ st.prop o ∨ InActiveMode o q st.mode)
    (hActMode : ∀ st, (cfg (m + 1)).proc iAct = .running st →
      ModeInv n t k dflt cfg (m + 1) iAct st) :
    SimInv n t k dflt cfg (m + 1) := by
  have hReadEq : ∀ o j, readBG (cfg (m + 1)) o j = readBG (cfg m) o j := fun o j => by
    simp [readBG, hBGMem o j]
  have hLvlEq : ∀ o q, globLevel n t (cfg (m + 1)) o q = globLevel n t (cfg m) o q := fun o q => by
    simp [globLevel, hReadEq]
  have hValEq : ∀ o q, globVal n t (cfg (m + 1)) o q = globVal n t (cfg m) o q := fun o q => by
    simp [globVal, hReadEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i st o hi
    by_cases hEq : i = iAct
    · subst hEq; exact hActSync st o hi
    · rw [hOther i hEq] at hi; rw [hBGMem o i]; exact hI.hSideSync i st o hi
  · intro i o
    have hBGm := hI.hBG i o
    simp only [hReadEq, hLvlEq]
    exact hBGm
  · intro i st o q hi hq
    by_cases hEq : i = iAct
    · subst hEq; exact hActProp st o q hi hq
    · rw [hOther i hEq] at hi; exact hI.hProp i st o q hi hq
  · intro i st q o v cont hi hOwn hP
    by_cases hEq : i = iAct
    · subst hEq; exact hActWait st q o v cont hi hOwn hP
    · rw [hOther i hEq] at hi; exact hI.hWaitMem i st q o v cont hi hOwn hP
  · intro i st hi
    by_cases hEq : i = iAct
    · subst hEq; exact hActMode st hi
    · rw [hOther i hEq] at hi
      exact modeInv_step_other (hI.hMode i st hi) (fun o q => le_of_eq (hLvlEq o q))
        (fun o j hu => by rw [hReadEq]; exact hu)
  · intro o q ℓ hlt hle
    rw [hLvlEq] at hle
    obtain ⟨mw, mr, h1, h2, h3, h4⟩ := hI.hDrop o q ℓ hlt hle
    exact ⟨mw, mr, h1, by omega, h3, h4⟩
  · intro m1 hm1
    by_cases hEq : m1 = m + 1
    · subst hEq; exact ⟨fun _ _ => le_rfl, fun _ _ _ h => h, fun _ _ h => h⟩
    · have hm1' : m1 ≤ m := by omega
      obtain ⟨h1, h2, h3⟩ := hI.hMono m1 hm1'
      exact ⟨fun o q => by rw [hLvlEq]; exact h1 o q,
        fun o q v hv => by rw [hValEq]; exact h2 o q v hv,
        fun o j hu => by rw [hReadEq]; exact h3 o j hu⟩

/-- **Main invariant theorem:** `SimInv` holds at every step `m` of every 2-process run of `alg3`. -/
theorem simInv_cfgAt [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V)
    (hHalf : n ≤ 2 * t) (htk : t ≤ k) (hkn : k < n) (dflt : V)
    (inp2 : Fin 2 → V) (sched : ℕ → StepEvent 2 Empty Empty.elim) :
    ∀ m, SimInv n t k dflt (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) m := by
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let C0 := initCARWConfig algo inp2
  let cfg := cfgAt algo C0 sched
  change ∀ m, SimInv n t k dflt cfg m
  intro m
  induction m with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i st o hi
        have hEq : st = algo.init i (inp2 i) := by
          simp only [cfg, cfgAt, C0, initCARWConfig, ProcStatus.running.injEq] at hi
          exact hi.symm
        subst hEq
        rfl
      · intro i o
        refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => le_rfl, fun _ => ?_, fun h => by cases h⟩
        simp [cfg, cfgAt, C0, initCARWConfig, algo, alg3, readBG, SimRVal.getBG, BGSide.empty]
      · intro i st o q hi hq
        have hEq : st = algo.init i (inp2 i) := by
          simp only [cfg, cfgAt, C0, initCARWConfig, ProcStatus.running.injEq] at hi
          exact hi.symm
        subst hEq
        simp [algo, alg3] at hq
      · intro i st q o v cont hi _ hP
        have hEq : st = algo.init i (inp2 i) := by
          simp only [cfg, cfgAt, C0, initCARWConfig, ProcStatus.running.injEq] at hi
          exact hi.symm
        subst hEq
        simp [algo, alg3] at hP
      · intro i st hi
        have hEq : st = algo.init i (inp2 i) := by
          simp only [cfg, cfgAt, C0, initCARWConfig, ProcStatus.running.injEq] at hi
          exact hi.symm
        subst hEq
        simp [ModeInv, algo, alg3]
      · intro o q ℓ hlt hle
        exfalso
        have hG0 : globLevel n t (cfg 0) o q = n + 1 := by
          dsimp [globLevel, readBG, cfg, cfgAt, C0, initCARWConfig, algo, alg3]
          cases simOwner n t q <;> rfl
        change globLevel n t (cfg 0) o q ≤ ℓ at hle
        omega
      · intro m1 hm1
        have h0 : m1 = 0 := by omega
        subst h0
        exact ⟨fun _ _ => le_rfl, fun _ _ _ h => h, fun _ _ h => h⟩
  | succ m ih =>
      let iAct := (sched m).actor
      have hEv : sched m = .procStep iAct := swmr_event_eq_procStep (sched m)
      have hStepCfg : cfg (m + 1) = stepConfig algo (cfg m) (.procStep iAct) := by
        show stepConfig algo (cfg m) (sched m) = _; rw [hEv]
      have hOtherProc : ∀ j ≠ iAct, (cfg (m + 1)).proc j = (cfg m).proc j := by
        intro j hj
        rw [hStepCfg]
        exact stepConfig_proc_of_ne algo (cfg m) (.procStep iAct) (by simp [StepEvent.actor, Ne.symm hj])
      cases hP : (cfg m).proc iAct with
      | waiting oid _ _ => exact Empty.elim oid
      | halted =>
          have hEqCfg : cfg (m + 1) = cfg m := by rw [hStepCfg]; simp [stepConfig, hP]
          exact simInv_step_mem_eq ih (fun o j => by rw [hEqCfg]) iAct hOtherProc
            (fun st o h => by rw [hEqCfg, hP] at h; cases h)
            (fun st o q h => by rw [hEqCfg, hP] at h; cases h)
            (fun st q o v cont h => by rw [hEqCfg, hP] at h; cases h)
            (fun st h => by rw [hEqCfg, hP] at h; cases h)
      | running st =>
          have hSyncM := ih.hSideSync iAct st
          have hReadSelf : ∀ o, readBG (cfg m) o iAct = st.side o := fun o => by
            simp [readBG, hSyncM o hP, SimRVal.getBG]
          have hModeM := ih.hMode iAct st hP
          cases hM : st.mode with
          | finished =>
              have hStep : cfg (m + 1) = { cfg m with
                  proc := fun q => if q = iAct then .halted else (cfg m).proc q } := by
                rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM]
              exact simInv_step_mem_eq ih (fun o j => by rw [hStep]) iAct hOtherProc
                (fun st' o h => by rw [hStep] at h; simp at h)
                (fun st' o q h => by rw [hStep] at h; simp at h)
                (fun st' q o v cont h => by rw [hStep] at h; simp at h)
                (fun st' h => by rw [hStep] at h; simp at h)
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
                  refine simInv_step_mem_eq ih (fun o j => by rw [hStep]) iAct hOtherProc ?_ ?_ ?_ ?_
                  · intro st' o h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o hP
                  · intro st' o q h' hq; rw [hStep] at h'; simp at h'; subst h'
                    exact ih.hProp iAct st o q hP hq
                  · intro st' q o v cont h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                    exact ih.hWaitMem iAct st q o v cont hP hOwn hW
                  · intro st' h'; rw [hStep] at h'; simp at h'; subst h'; simp [ModeInv, hM]
              | waiting ow vw cw =>
                  have hpInProp : p ∈ st.prop ow := by
                    rcases ih.hWaitMem iAct st p ow vw cw hP hpOwn hPp with hIn | hAct
                    · exact hIn
                    · simp [InActiveMode, hM] at hAct
                  have hStep : cfg (m + 1) = { cfg m with
                      proc := fun q => if q = iAct then
                        .running { st with mode := .checkObj ow p }
                        else (cfg m).proc q } := by
                    rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp]
                  refine simInv_step_mem_eq ih (fun o j => by rw [hStep]) iAct hOtherProc ?_ ?_ ?_ ?_
                  · intro st' o h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o hP
                  · intro st' o q h' hq; rw [hStep] at h'; simp at h'; subst h'
                    exact ih.hProp iAct st o q hP hq
                  · intro st' q o v cont h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                    rcases ih.hWaitMem iAct st q o v cont hP hOwn hW with hIn | hAct
                    · exact Or.inl hIn
                    · simp [InActiveMode, hM] at hAct
                  · intro st' h'; rw [hStep] at h'; simp at h'; subst h'
                    simpa [ModeInv] using hpInProp
              | running s =>
                  have hpNotProp : ∀ o, p ∉ st.prop o := by
                    intro o hpIn
                    obtain ⟨_, _, _, v0, c0, hW0⟩ := ih.hProp iAct st o p hP hpIn
                    rw [hPp] at hW0; cases hW0
                  have hIdleUpd : ∀ (nextP : ProcStatus OId (fun _ => V)
                        (fun _ => Finset (Fin n × V)) State),
                      (∀ o v cont, nextP ≠ .waiting o v cont) →
                      (∀ o j, (cfg (m + 1)).mem (.bgReg o) j = (cfg m).mem (.bgReg o) j) →
                      (cfg (m + 1)).proc iAct = .running
                        { st with rrIdx := (st.rrIdx + 1) % (n - t),
                                  proc := fnUpd st.proc p nextP } →
                      SimInv n t k dflt cfg (m + 1) := by
                    intro nextP hNotWait hBGMem hNewProc
                    refine simInv_step_mem_eq ih hBGMem iAct hOtherProc ?_ ?_ ?_ ?_
                    · intro st' o h'; rw [hNewProc] at h'; cases h'
                      rw [hBGMem o iAct]; exact hSyncM o hP
                    · intro st' o q h' hq; rw [hNewProc] at h'; cases h'
                      have hqp := ih.hProp iAct st o q hP hq
                      have hne : q ≠ p := fun hEq => hpNotProp o (hEq ▸ hq)
                      obtain ⟨v0, c0, hW0⟩ := hqp.2.2.2
                      exact ⟨hqp.1, hqp.2.1, hqp.2.2.1, v0, c0, by simp [fnUpd, hne, hW0]⟩
                    · intro st' q o v cont h' hOwn hW; rw [hNewProc] at h'; cases h'
                      by_cases hqp : q = p
                      · subst hqp; simp [fnUpd] at hW; exact absurd hW (hNotWait o v cont)
                      · simp [fnUpd, hqp] at hW
                        rcases ih.hWaitMem iAct st q o v cont hP hOwn hW with hIn | hAct
                        · exact Or.inl hIn
                        · simp [InActiveMode, hM] at hAct
                    · intro st' h'; rw [hNewProc] at h'; cases h'; simp [ModeInv, hM]
                  cases hAct : A.step p s with
                  | readSWMR r target cont =>
                      cases hOwnT : simOwner n t target with
                      | none =>
                          refine hIdleUpd (.running (cont (A.initMem r target)))
                            (fun _ _ _ h => by cases h) ?_ ?_
                          · intro o j; rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                          · rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                      | some j =>
                          refine hIdleUpd (.running (cont (((cfg m).mem (.simMem r target) j).getMem
                              (A.initMem r target))))
                            (fun _ _ _ h => by cases h) ?_ ?_
                          · intro o j'; rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                          · rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                  | writeSWMR r val next =>
                      refine hIdleUpd (.running next) (fun _ _ _ h => by cases h) ?_ ?_
                      · intro o j; rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                      · rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                  | localStep next =>
                      refine hIdleUpd (.running next) (fun _ _ _ h => by cases h) ?_ ?_
                      · intro o j; rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                      · rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                  | done =>
                      refine hIdleUpd .halted (fun _ _ _ h => by cases h) ?_ ?_
                      · intro o j; rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                      · rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                  | decide out _ =>
                      have hStep : cfg (m + 1) = { cfg m with
                          decided := fun q => if q = iAct then writeOnce ((cfg m).decided iAct) out
                            else (cfg m).decided q
                          proc := fun q => if q = iAct then .running { st with mode := .finished }
                            else (cfg m).proc q } := by
                        rw [hStepCfg]
                        simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                      refine simInv_step_mem_eq ih (fun o j => by rw [hStep]) iAct hOtherProc ?_ ?_ ?_ ?_
                      · intro st' o h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o hP
                      · intro st' o q h' hq; rw [hStep] at h'; simp at h'; subst h'
                        exact ih.hProp iAct st o q hP hq
                      · intro st' q o v cont h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                        rcases ih.hWaitMem iAct st q o v cont hP hOwn hW with hIn | hActW
                        · exact Or.inl hIn
                        · simp [InActiveMode, hM] at hActW
                      · intro st' h'; rw [hStep] at h'; simp at h'; subst h'; simp [ModeInv]
                  | invokeOracle o v cont =>
                      by_cases hDup : ((st.side o).val p).isSome
                      · refine hIdleUpd .halted (fun _ _ _ h => by cases h) ?_ ?_
                        · intro o' j; rw [hStepCfg]
                          simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                        · rw [hStepCfg]
                          simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                      · have hValNone : (st.side o).val p = none := by
                          cases hv : (st.side o).val p with
                          | none => rfl
                          | some _ => rw [hv] at hDup; simp at hDup
                        have hLvlN1 : (st.side o).level p = n + 1 := by
                          have hB := ih.hBG iAct o
                          rw [hReadSelf o] at hB
                          have hLeN1 := hB.2.1 p
                          have hNotLe : ¬ (st.side o).level p ≤ n := by
                            intro hle
                            exact hDup ((hB.2.2.1 p).mp hle)
                          omega
                        have hStep : cfg (m + 1) = { cfg m with
                            proc := fun q => if q = iAct then
                              .running { st with
                                proc := fnUpd st.proc p (.waiting o v cont)
                                prop := fnUpd st.prop o (insert p (st.prop o))
                                mode := .checkObj o p }
                              else (cfg m).proc q } := by
                          rw [hStepCfg]
                          simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                        refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc
                          ?_ ?_ ?_ ?_
                        · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                        · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                          by_cases ho' : o' = o
                          · subst ho'
                            simp only [fnUpd, ↓reduceIte, Finset.mem_insert] at hq
                            rcases hq with rfl | hqOld
                            · exact ⟨hpOwn, hLvlN1, hValNone, v, cont, by simp [fnUpd]⟩
                            · have hqp := ih.hProp iAct st o' q hP hqOld
                              have hne : q ≠ p := fun hEq => hpNotProp o' (hEq ▸ hqOld)
                              obtain ⟨v0, c0, hW0⟩ := hqp.2.2.2
                              exact ⟨hqp.1, hqp.2.1, hqp.2.2.1, v0, c0, by simp [fnUpd, hne, hW0]⟩
                          · simp only [fnUpd, ho', ↓reduceIte] at hq
                            have hqp := ih.hProp iAct st o' q hP hq
                            have hne : q ≠ p := fun hEq => hpNotProp o' (hEq ▸ hq)
                            obtain ⟨v0, c0, hW0⟩ := hqp.2.2.2
                            exact ⟨hqp.1, hqp.2.1, hqp.2.2.1, v0, c0, by simp [fnUpd, hne, hW0]⟩
                        · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                          by_cases hqp : q = p
                          · subst hqp
                            simp only [fnUpd, ↓reduceIte, ProcStatus.waiting.injEq] at hW
                            obtain ⟨rfl, _, _⟩ := hW
                            exact Or.inl (by simp [fnUpd])
                          · simp only [fnUpd, hqp, ↓reduceIte] at hW
                            rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                            · left
                              by_cases ho' : o' = o
                              · subst ho'; simp [fnUpd, hIn]
                              · simp [fnUpd, ho', hIn]
                            · simp [InActiveMode, hM] at hActW
                        · intro st' h'; rw [hStep] at h'; simp at h'; subst h'
                          simp [ModeInv, fnUpd]
          | checkObj o p =>
              have hpProp : p ∈ st.prop o := by simpa [ModeInv, hM] using hModeM
              have hpInfo := ih.hProp iAct st o p hP hpProp
              let ot := readBG (cfg m) o (otherSide iAct)
              have hStepRead : ∀ (nxt : SimState n OId State V),
                  nxt = (if ot.unlocked || (st.side o).unlocked then
                      { st with prop := fnUpd st.prop o ((st.prop o).erase p),
                                mode := .bgWrite o {p} false n }
                    else if n - k ≤ (st.prop o).card then
                      { st with prop := fnUpd st.prop o ∅,
                                mode := .bgWrite o (st.prop o) true n }
                    else
                      { st with rrIdx := (st.rrIdx + 1) % (n - t), mode := .idle }) →
                  cfg (m + 1) = { cfg m with
                    proc := fun q => if q = iAct then .running nxt else (cfg m).proc q } := by
                intro nxt hNxt
                rw [hStepCfg, hNxt]
                simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ot, readBG]
              by_cases hUnlCond : (ot.unlocked || (st.side o).unlocked) = true
              · have hStep := hStepRead _ (by simp [hUnlCond]; rfl)
                have hExUnl : ∃ j, (readBG (cfg m) o j).unlocked = true := by
                  rcases Bool.or_eq_true_iff.mp hUnlCond with h1 | h2
                  · exact ⟨otherSide iAct, h1⟩
                  · exact ⟨iAct, by rw [hReadSelf o]; exact h2⟩
                obtain ⟨jU, hjU⟩ := hExUnl
                obtain ⟨ℓs, hℓs1, hℓs2, hWcard⟩ := (ih.hBG jU o).2.2.2 hjU
                let W := Finset.univ.filter fun q : Fin n => globLevel n t (cfg m) o q ≤ ℓs
                have hpNotW : p ∉ W := by
                  intro hpW
                  have hle := (Finset.mem_filter.mp hpW).2
                  have hEqN1 : globLevel n t (cfg m) o p = n + 1 := by
                    simp [globLevel, hpInfo.1, hReadSelf o, hpInfo.2.1]
                  omega
                refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc ?_ ?_ ?_ ?_
                · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                  by_cases ho' : o' = o
                  · subst ho'
                    simp only [fnUpd, ↓reduceIte, Finset.mem_erase] at hq
                    exact ih.hProp iAct st o' q hP hq.2
                  · simp only [fnUpd, ho', ↓reduceIte] at hq
                    exact ih.hProp iAct st o' q hP hq
                · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                  rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                  · by_cases ho' : o' = o
                    · subst ho'
                      by_cases hqp : q = p
                      · subst hqp; right; simp [InActiveMode]
                      · left; simp [fnUpd, hqp, hIn]
                    · left; simp [fnUpd, ho', hIn]
                  · simp [InActiveMode, hM] at hActW
                · intro st' h'; rw [hStep] at h'; simp at h'; subst h'
                  simp only [ModeInv]
                  refine ⟨Finset.singleton_nonempty p, ?_, ?_, fun hlt => by omega,
                    fun _ => ⟨jU, by simp [readBG, hStep]; exact hjU⟩⟩
                  · intro q hq
                    obtain rfl := Finset.mem_singleton.mp hq
                    obtain ⟨v0, c0, hW0⟩ := hpInfo.2.2.2
                    exact ⟨hpInfo.1, by simp [fnUpd], hpInfo.2.1, v0, c0, hW0, Or.inl hpInfo.2.2.1⟩
                  · refine ⟨by omega, le_rfl, ℓs, hℓs1, hℓs2, ?_, W, hWcard,
                      Finset.disjoint_singleton_left.mpr hpNotW, ?_⟩
                    · split_ifs with hEq <;> omega
                    · intro q hqW
                      have hEqG : globLevel n t (cfg (m + 1)) o q = globLevel n t (cfg m) o q := by
                        simp [globLevel, readBG, hStep]
                      rw [hEqG]
                      exact (Finset.mem_filter.mp hqW).2
              · by_cases hThresh : n - k ≤ (st.prop o).card
                · have hStep := hStepRead _ (by simp [hUnlCond, hThresh]; rfl)
                  refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc
                    ?_ ?_ ?_ ?_
                  · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                  · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                    by_cases ho' : o' = o
                    · subst ho'; simp [fnUpd] at hq
                    · simp only [fnUpd, ho', ↓reduceIte] at hq
                      exact ih.hProp iAct st o' q hP hq
                  · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                    rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                    · by_cases ho' : o' = o
                      · subst ho'; right; exact ⟨rfl, hIn⟩
                      · left; simp [fnUpd, ho', hIn]
                    · simp [InActiveMode, hM] at hActW
                  · intro st' h'; rw [hStep] at h'; simp at h'; subst h'
                    simp only [ModeInv]
                    refine ⟨⟨p, hpProp⟩, ?_, ⟨by omega, le_rfl, hThresh⟩, fun hlt => by omega,
                      fun hf => by cases hf⟩
                    intro q hq
                    have hqI := ih.hProp iAct st o q hP hq
                    obtain ⟨v0, c0, hW0⟩ := hqI.2.2.2
                    exact ⟨hqI.1, by simp [fnUpd], hqI.2.1, v0, c0, hW0, Or.inl hqI.2.2.1⟩
                · have hStep := hStepRead _ (by simp [hUnlCond, hThresh]; rfl)
                  refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc
                    ?_ ?_ ?_ ?_
                  · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                  · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                    exact ih.hProp iAct st o' q hP hq
                  · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                    rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                    · exact Or.inl hIn
                    · simp [InActiveMode, hM] at hActW
                  · intro st' h'; rw [hStep] at h'; simp at h'; subst h'; simp [ModeInv]
          | bgWrite o E isInit ℓ =>
              simp only [ModeInv, hM] at hModeM
              obtain ⟨hNE, hE, hFl, hPrev, hUnlE⟩ := hModeM
              let cur := st.side o
              let newSide : BGSide n V :=
                { level := fun q => if q ∈ E then ℓ else cur.level q
                  val := fun q => if q ∈ E then argOfProc st.proc cur.val q else cur.val q
                  unlocked := cur.unlocked }
              have hStep : cfg (m + 1) = { cfg m with
                  mem := fun r' j =>
                    if r' = .bgReg o ∧ j = iAct then .bgVal newSide else (cfg m).mem r' j
                  proc := fun q => if q = iAct then
                    .running { st with side := fnUpd st.side o newSide, mode := .bgRead o E isInit ℓ }
                    else (cfg m).proc q } := by
                rw [hStepCfg]
                simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, cur, newSide]
              have hReadNext : ∀ o' j, readBG (cfg (m + 1)) o' j =
                  if o' = o ∧ j = iAct then newSide else readBG (cfg m) o' j := by
                intro o' j
                by_cases hcond : o' = o ∧ j = iAct
                · rcases hcond with ⟨rfl, rfl⟩
                  simp [readBG, hStep, SimRVal.getBG]
                · simp [readBG, hStep, hcond]
              have hLvlNext : ∀ o' q, globLevel n t (cfg (m + 1)) o' q =
                  if o' = o ∧ q ∈ E then ℓ else globLevel n t (cfg m) o' q := by
                intro o' q
                by_cases hcond : o' = o ∧ q ∈ E
                · rcases hcond with ⟨rfl, hqE⟩
                  have hOwn := (hE q hqE).1
                  simp [globLevel, hOwn, hReadNext, newSide, hqE]
                · dsimp [globLevel]
                  cases hOwn : simOwner n t q with
                  | none => simp [hcond]
                  | some j =>
                      dsimp only
                      rw [hReadNext]
                      by_cases hj : o' = o ∧ j = iAct
                      · rcases hj with ⟨rfl, rfl⟩
                        have hNotE : q ∉ E := fun hqE => hcond ⟨rfl, hqE⟩
                        simp [newSide, hNotE, cur, hReadSelf o']
                      · simp [hcond, hj]
              have hLvlLe : ∀ o' q,
                  globLevel n t (cfg (m + 1)) o' q ≤ globLevel n t (cfg m) o' q := by
                intro o' q
                rw [hLvlNext]
                split_ifs with hcond
                · rcases hcond with ⟨rfl, hqE⟩
                  have hOwn := (hE q hqE).1
                  have hPrevL : globLevel n t (cfg m) o' q = ℓ + 1 := by
                    simp [globLevel, hOwn, hReadSelf o', (hE q hqE).2.2.1]
                  omega
                · exact le_rfl
              have hValMono : ∀ o' q v,
                  globVal n t (cfg m) o' q = some v → globVal n t (cfg (m + 1)) o' q = some v := by
                intro o' q v hv
                dsimp [globVal] at hv ⊢
                cases hOwn : simOwner n t q with
                | none => rw [hOwn] at hv; cases hv
                | some j =>
                    rw [hOwn] at hv
                    dsimp only at hv ⊢
                    rw [hReadNext]
                    by_cases hj : o' = o ∧ j = iAct
                    · rcases hj with ⟨rfl, rfl⟩
                      simp only [and_self, ↓reduceIte, newSide]
                      rw [hReadSelf o'] at hv
                      by_cases hqE : q ∈ E
                      · simp only [hqE, ↓reduceIte]
                        obtain ⟨v0, c0, hW0, hOld⟩ := (hE q hqE).2.2.2
                        simp only [argOfProc, hW0]
                        rcases hOld with hNone | hSome
                        · rw [hNone] at hv; cases hv
                        · rw [hSome] at hv; exact hv
                      · simp [hqE, cur, hv]
                    · simp [hj, hv]
              have hUnlEq : ∀ o' j,
                  (readBG (cfg (m + 1)) o' j).unlocked = (readBG (cfg m) o' j).unlocked := by
                intro o' j
                rw [hReadNext]
                split_ifs with hj
                · rcases hj with ⟨rfl, rfl⟩
                  simp [newSide, cur, hReadSelf o']
                · rfl
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro i st' o' hi
                by_cases hEq : i = iAct
                · subst hEq
                  rw [hStep] at hi; simp at hi; subst hi
                  by_cases ho' : o' = o
                  · subst ho'; simp [hStep, fnUpd]
                  · simp [hStep, fnUpd, ho', hSyncM o' hP]
                · rw [hOtherProc i hEq] at hi
                  rw [hStep]; simp [hEq]; exact ih.hSideSync i st' o' hi
              · intro i o'
                have hPrevBG := ih.hBG i o'
                by_cases hcond : o' = o ∧ i = iAct
                · rcases hcond with ⟨rfl, rfl⟩
                  rw [hReadNext]; simp only [and_self, ↓reduceIte]
                  rw [hReadSelf o'] at hPrevBG
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro q hNotOwn
                    have hNotE : q ∉ E := fun hqE => hNotOwn (hE q hqE).1
                    simpa [newSide, hNotE, cur] using hPrevBG.1 q hNotOwn
                  · intro q
                    dsimp [newSide]
                    split_ifs with hqE
                    · have := hFl.2.1; omega
                    · exact hPrevBG.2.1 q
                  · intro q
                    dsimp [newSide]
                    split_ifs with hqE
                    · obtain ⟨v0, c0, hW0, _⟩ := (hE q hqE).2.2.2
                      simp [hFl.2.1, argOfProc, hW0]
                    · exact hPrevBG.2.2.1 q
                  · intro hUnl
                    obtain ⟨ℓs, h1, h2, hCard⟩ := hPrevBG.2.2.2 hUnl
                    refine ⟨ℓs, h1, h2, le_trans hCard (Finset.card_le_card ?_)⟩
                    intro q hq
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
                    exact le_trans (hLvlLe o' q) hq
                · rw [hReadNext]; simp only [hcond, ↓reduceIte]
                  refine ⟨hPrevBG.1, hPrevBG.2.1, hPrevBG.2.2.1, ?_⟩
                  intro hUnl
                  obtain ⟨ℓs, h1, h2, hCard⟩ := hPrevBG.2.2.2 hUnl
                  refine ⟨ℓs, h1, h2, le_trans hCard (Finset.card_le_card ?_)⟩
                  intro q hq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
                  exact le_trans (hLvlLe o' q) hq
              · intro i st' o' q hi hq
                by_cases hEq : i = iAct
                · subst hEq
                  rw [hStep] at hi; simp at hi; subst hi
                  have hqp := ih.hProp iAct st o' q hP hq
                  by_cases ho' : o' = o
                  · subst ho'
                    have hNotE : q ∉ E := fun hqE => (hE q hqE).2.1 hq
                    simpa [fnUpd, newSide, hNotE, cur] using hqp
                  · simpa [fnUpd, ho'] using hqp
                · rw [hOtherProc i hEq] at hi
                  exact ih.hProp i st' o' q hi hq
              · intro i st' q o' v' c' hi hOwn hW
                by_cases hEq : i = iAct
                · subst hEq
                  rw [hStep] at hi; simp at hi; subst hi
                  rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                  · exact Or.inl hIn
                  · simp only [InActiveMode, hM] at hActW
                    exact Or.inr hActW
                · rw [hOtherProc i hEq] at hi
                  exact ih.hWaitMem i st' q o' v' c' hi hOwn hW
              · intro i st' hi
                by_cases hEq : i = iAct
                · subst hEq
                  rw [hStep] at hi; simp at hi; subst hi
                  simp only [ModeInv]
                  refine ⟨hNE, ?_, floorInv_mono hFl (hLvlLe o),
                    ⟨m, Nat.lt_succ_self m, fun q hqE => by simp [hLvlNext, hqE]⟩, ?_⟩
                  · intro q hqE
                    have hqI := hE q hqE
                    obtain ⟨v0, c0, hW0, _⟩ := hqI.2.2.2
                    exact ⟨hqI.1, hqI.2.1, by simp [fnUpd, newSide, hqE], v0, c0, hW0,
                      by simp [fnUpd, newSide, hqE, argOfProc, hW0]⟩
                  · intro hf
                    obtain ⟨j, hj⟩ := hUnlE hf
                    exact ⟨j, by rw [hUnlEq]; exact hj⟩
                · rw [hOtherProc i hEq] at hi
                  exact modeInv_step_other (ih.hMode i st' hi) hLvlLe
                    (fun o' j hu => by rw [hUnlEq]; exact hu)
              · intro o' q ℓ' hlt hle
                by_cases hOld : globLevel n t (cfg m) o' q ≤ ℓ'
                · obtain ⟨mw, mr, h1, h2, h3, h4⟩ := ih.hDrop o' q ℓ' hlt hOld
                  exact ⟨mw, mr, h1, by omega, h3, h4⟩
                · rw [hLvlNext] at hle
                  split_ifs at hle with hcond
                  · rcases hcond with ⟨rfl, hqE⟩
                    have hOwn := (hE q hqE).1
                    have hOldL : globLevel n t (cfg m) o' q = ℓ + 1 := by
                      simp [globLevel, hOwn, hReadSelf o', (hE q hqE).2.2.1]
                    have hEqL : ℓ = ℓ' := by omega
                    subst hEqL
                    obtain ⟨mw, mr, h1, h2, h3, h4⟩ := hPrev hlt
                    exact ⟨mw, mr, h1, by omega, h3 q hqE, h4⟩
                  · exact absurd hle hOld
              · intro m1 hm1
                by_cases hEq : m1 = m + 1
                · subst hEq; exact ⟨fun _ _ => le_rfl, fun _ _ _ h => h, fun _ _ h => h⟩
                · obtain ⟨h1, h2, h3⟩ := ih.hMono m1 (by omega)
                  exact ⟨fun o' q => le_trans (hLvlLe o' q) (h1 o' q),
                    fun o' q v hv => hValMono o' q v (h2 o' q v hv),
                    fun o' j hu => by rw [hUnlEq]; exact h3 o' j hu⟩
          | bgRead o E isInit ℓ =>
              simp only [ModeInv, hM] at hModeM
              obtain ⟨hNE, hE, hFl, ⟨mw, hmw, hWmw⟩, hUnlE⟩ := hModeM
              let ot := readBG (cfg m) o (otherSide iAct)
              let S := bgSnapshot n t dflt iAct (st.side o) ot ℓ
              have hS_eq : S = bgSnapshot n t dflt iAct (readBG (cfg m) o iAct)
                  (readBG (cfg m) o (otherSide iAct)) ℓ := by
                simp [S, ot, hReadSelf o]
              have hSCard : S.card =
                  (Finset.univ.filter fun q : Fin n => globLevel n t (cfg m) o q ≤ ℓ).card := by
                rw [hS_eq]
                exact card_bgSnapshot_eq_filter_level ih o iAct hFl.2.1
              have hStepRead : ∀ nxt : SimState n OId State V,
                  nxt = (if ℓ ≤ S.card then
                      if isInit then { st with mode := .bgUnlock o E ℓ S }
                      else { st with mode := .bgDeliver o E.toList ℓ S }
                    else { st with mode := .bgWrite o E isInit (ℓ - 1) }) →
                  cfg (m + 1) = { cfg m with
                    proc := fun q => if q = iAct then .running nxt else (cfg m).proc q } := by
                intro nxt hNxt
                rw [hStepCfg, hNxt]
                simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ot, S, readBG]
              by_cases hStop : ℓ ≤ S.card
              · cases hInit : isInit with
                | true =>
                    have hStep := hStepRead _ (by simp [hStop, hInit]; rfl)
                    refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc
                      ?_ ?_ ?_ ?_
                    · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                    · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                      exact ih.hProp iAct st o' q hP hq
                    · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                      rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                      · exact Or.inl hIn
                      · simp only [InActiveMode, hM] at hActW; exact Or.inr hActW
                    · intro st' h'; rw [hStep] at h'; simp at h'; subst h'
                      simp only [ModeInv]
                      refine ⟨hNE, hE, hFl.1, hFl.2.1, hStop, m, Nat.lt_succ_self m, hS_eq, ?_⟩
                      intro q hqE
                      simp [globLevel, (hE q hqE).1, hReadSelf o, (hE q hqE).2.2.1]
                | false =>
                    have hStep := hStepRead _ (by simp [hStop, hInit]; rfl)
                    refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc
                      ?_ ?_ ?_ ?_
                    · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                    · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                      exact ih.hProp iAct st o' q hP hq
                    · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                      rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                      · exact Or.inl hIn
                      · simp only [InActiveMode, hM] at hActW
                        exact Or.inr ⟨hActW.1, Finset.mem_toList.mpr hActW.2⟩
                    · intro st' h'; rw [hStep] at h'; simp at h'; subst h'
                      simp only [ModeInv]
                      obtain ⟨jU, hjU⟩ := hUnlE hInit
                      refine ⟨Finset.nodup_toList E,
                        fun q hq => hE q (Finset.mem_toList.mp hq),
                        hFl.1, hFl.2.1, hStop,
                        ⟨jU, by simp [readBG, hStep]; exact hjU⟩,
                        m, Nat.lt_succ_self m, hS_eq, ?_⟩
                      intro q hq
                      have hqE := Finset.mem_toList.mp hq
                      simp [globLevel, (hE q hqE).1, hReadSelf o, (hE q hqE).2.2.1]
              · have hStep := hStepRead _ (by simp [hStop]; rfl)
                have hEsub : E ⊆ Finset.univ.filter fun q : Fin n =>
                    globLevel n t (cfg m) o q ≤ ℓ := by
                  intro q hqE
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hOwn := (hE q hqE).1
                  simp [globLevel, hOwn, hReadSelf o, (hE q hqE).2.2.1]
                have hECardLe : E.card ≤ S.card := by
                  rw [hSCard]; exact Finset.card_le_card hEsub
                have hEllGe2 : 2 ≤ ℓ := by
                  have hPos : 1 ≤ E.card := Finset.card_pos.mpr hNE
                  omega
                have hFlNext : FloorInv n t k (cfg (m + 1)) o E isInit (ℓ - 1) := by
                  have hLvlEq : ∀ q, globLevel n t (cfg (m + 1)) o q = globLevel n t (cfg m) o q :=
                    fun q => by simp [globLevel, readBG, hStep]
                  cases hInit : isInit with
                  | true =>
                      have hECard : n - k ≤ E.card := by simpa [FloorInv, hInit] using hFl.2.2
                      exact ⟨by omega, by have := hFl.2.1; omega, hECard⟩
                  | false =>
                      have hF2 := hFl.2.2
                      simp only [hInit, Bool.false_eq_true, ↓reduceIte] at hF2
                      obtain ⟨ℓs, h1, h2, h3, W, hWcard, hDisj, hWle⟩ := hF2
                      by_cases hEqN : ℓs = n
                      · exfalso
                        have hℓN : ℓ = n := by simpa [hEqN] using h3
                        have hWsub : W ⊆ Finset.univ.filter fun q : Fin n =>
                            globLevel n t (cfg m) o q ≤ ℓ := by
                          intro q hqW
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                          have := hWle q hqW; omega
                        have := Finset.card_le_card hWsub
                        omega
                      · have h3' : ℓs + 1 ≤ ℓ := by simpa [hEqN] using h3
                        have hWsub : W ⊆ Finset.univ.filter fun q : Fin n =>
                            globLevel n t (cfg m) o q ≤ ℓ := by
                          intro q hqW
                          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                          have := hWle q hqW; omega
                        have hUsub : E ∪ W ⊆ Finset.univ.filter fun q : Fin n =>
                            globLevel n t (cfg m) o q ≤ ℓ :=
                          Finset.union_subset hEsub hWsub
                        have hUcard : E.card + W.card ≤ S.card := by
                          rw [hSCard, ← Finset.card_union_of_disjoint hDisj]
                          exact Finset.card_le_card hUsub
                        have hEpos : 1 ≤ E.card := Finset.card_pos.mpr hNE
                        refine ⟨by omega, by have := hFl.2.1; omega, ℓs, h1, h2,
                          by simp [hEqN]; omega, W, hWcard, hDisj, ?_⟩
                        intro q hqW
                        rw [hLvlEq q]
                        exact hWle q hqW
                refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc
                  ?_ ?_ ?_ ?_
                · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                  exact ih.hProp iAct st o' q hP hq
                · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                  rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                  · exact Or.inl hIn
                  · simp only [InActiveMode, hM] at hActW; exact Or.inr hActW
                · intro st' h'; rw [hStep] at h'; simp at h'; subst h'
                  simp only [ModeInv]
                  refine ⟨hNE, ?_, hFlNext, ?_, ?_⟩
                  · intro q hqE
                    have hqI := hE q hqE
                    obtain ⟨v0, c0, hW0, hVal0⟩ := hqI.2.2.2
                    exact ⟨hqI.1, hqI.2.1, by omega, v0, c0, hW0, Or.inr hVal0⟩
                  · intro _
                    refine ⟨mw, m, hmw, Nat.lt_succ_self m, ?_, ?_⟩
                    · intro q hqE; rw [hWmw q hqE]; omega
                    · have hSub1 : ℓ - 1 + 1 = ℓ := by omega
                      rw [hSub1]; omega
                  · intro hf
                    obtain ⟨j, hj⟩ := hUnlE hf
                    exact ⟨j, by simp [readBG, hStep]; exact hj⟩
          | bgUnlock o E ℓ S =>
              simp only [ModeInv, hM] at hModeM
              obtain ⟨hNE, hE, h1, h2, h3, ⟨mr, hmr, hS_eq, hLmr⟩⟩ := hModeM
              let newSide : BGSide n V := { st.side o with unlocked := true }
              have hStep : cfg (m + 1) = { cfg m with
                  mem := fun r' j =>
                    if r' = .bgReg o ∧ j = iAct then .bgVal newSide else (cfg m).mem r' j
                  proc := fun q => if q = iAct then
                    .running { st with side := fnUpd st.side o newSide,
                                       mode := .bgDeliver o E.toList ℓ S }
                    else (cfg m).proc q } := by
                rw [hStepCfg]
                simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, newSide]
              have hReadNext : ∀ o' j, readBG (cfg (m + 1)) o' j =
                  if o' = o ∧ j = iAct then newSide else readBG (cfg m) o' j := by
                intro o' j
                by_cases hcond : o' = o ∧ j = iAct
                · rcases hcond with ⟨rfl, rfl⟩
                  simp [readBG, hStep, SimRVal.getBG]
                · simp [readBG, hStep, hcond]
              have hLvlEq : ∀ o' q, globLevel n t (cfg (m + 1)) o' q = globLevel n t (cfg m) o' q := by
                intro o' q
                dsimp [globLevel]
                cases hOwn : simOwner n t q with
                | none => rfl
                | some j =>
                    dsimp only
                    rw [hReadNext]
                    split_ifs with hj
                    · rcases hj with ⟨rfl, rfl⟩; simp [newSide, hReadSelf o']
                    · rfl
              have hValEq : ∀ o' q, globVal n t (cfg (m + 1)) o' q = globVal n t (cfg m) o' q := by
                intro o' q
                dsimp [globVal]
                cases hOwn : simOwner n t q with
                | none => rfl
                | some j =>
                    dsimp only
                    rw [hReadNext]
                    split_ifs with hj
                    · rcases hj with ⟨rfl, rfl⟩; simp [newSide, hReadSelf o']
                    · rfl
              have hUnlMono : ∀ o' j,
                  (readBG (cfg m) o' j).unlocked = true →
                  (readBG (cfg (m + 1)) o' j).unlocked = true := by
                intro o' j hu
                rw [hReadNext]
                split_ifs with hj
                · rfl
                · exact hu
              have hCardAtM : ℓ ≤ (Finset.univ.filter fun q : Fin n =>
                  globLevel n t (cfg m) o q ≤ ℓ).card := by
                have hCardMr : S.card ≤ (Finset.univ.filter fun q : Fin n =>
                    globLevel n t (cfg m) o q ≤ ℓ).card := by
                  rw [hS_eq, card_bgSnapshot]
                  refine Finset.card_le_card fun q hq => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    combLevel_readBG, combVal_readBG] at hq ⊢
                  exact le_trans ((ih.hMono mr (by omega)).1 o q) hq.1
                exact le_trans h3 hCardMr
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro i st' o' hi
                by_cases hEq : i = iAct
                · subst hEq
                  rw [hStep] at hi; simp at hi; subst hi
                  by_cases ho' : o' = o
                  · subst ho'; simp [hStep, fnUpd]
                  · simp [hStep, fnUpd, ho', hSyncM o' hP]
                · rw [hOtherProc i hEq] at hi
                  rw [hStep]; simp [hEq]; exact ih.hSideSync i st' o' hi
              · intro i o'
                have hPrevBG := ih.hBG i o'
                by_cases hcond : o' = o ∧ i = iAct
                · rcases hcond with ⟨rfl, rfl⟩
                  rw [hReadNext]; simp only [and_self, ↓reduceIte]
                  rw [hReadSelf o'] at hPrevBG
                  refine ⟨hPrevBG.1, hPrevBG.2.1, hPrevBG.2.2.1, fun _ => ?_⟩
                  refine ⟨ℓ, h1, h2, ?_⟩
                  simpa [hLvlEq] using hCardAtM
                · rw [hReadNext]; simp only [hcond, ↓reduceIte]
                  refine ⟨hPrevBG.1, hPrevBG.2.1, hPrevBG.2.2.1, fun hu => ?_⟩
                  obtain ⟨ℓs, hs1, hs2, hsc⟩ := hPrevBG.2.2.2 hu
                  exact ⟨ℓs, hs1, hs2, by simpa [hLvlEq] using hsc⟩
              · intro i st' o' q hi hq
                by_cases hEq : i = iAct
                · subst hEq
                  rw [hStep] at hi; simp at hi; subst hi
                  have hqp := ih.hProp iAct st o' q hP hq
                  by_cases ho' : o' = o
                  · subst ho'; simpa [fnUpd, newSide] using hqp
                  · simpa [fnUpd, ho'] using hqp
                · rw [hOtherProc i hEq] at hi
                  exact ih.hProp i st' o' q hi hq
              · intro i st' q o' v' c' hi hOwn hW
                by_cases hEq : i = iAct
                · subst hEq
                  rw [hStep] at hi; simp at hi; subst hi
                  rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                  · exact Or.inl hIn
                  · simp only [InActiveMode, hM] at hActW
                    exact Or.inr ⟨hActW.1, Finset.mem_toList.mpr hActW.2⟩
                · rw [hOtherProc i hEq] at hi
                  exact ih.hWaitMem i st' q o' v' c' hi hOwn hW
              · intro i st' hi
                by_cases hEq : i = iAct
                · subst hEq
                  rw [hStep] at hi; simp at hi; subst hi
                  simp only [ModeInv]
                  refine ⟨Finset.nodup_toList E, ?_, h1, h2, h3,
                    ⟨iAct, by rw [hReadNext]; simp [newSide]⟩,
                    mr, by omega, hS_eq, fun q hq => hLmr q (Finset.mem_toList.mp hq)⟩
                  intro q hq
                  have hqE := Finset.mem_toList.mp hq
                  simpa [fnUpd, newSide] using hE q hqE
                · rw [hOtherProc i hEq] at hi
                  exact modeInv_step_other (ih.hMode i st' hi)
                    (fun o' q => le_of_eq (hLvlEq o' q)) hUnlMono
              · intro o' q ℓ' hlt hle
                rw [hLvlEq] at hle
                obtain ⟨mw, mr', h1', h2', h3', h4'⟩ := ih.hDrop o' q ℓ' hlt hle
                exact ⟨mw, mr', h1', by omega, h3', h4'⟩
              · intro m1 hm1
                by_cases hEq : m1 = m + 1
                · subst hEq; exact ⟨fun _ _ => le_rfl, fun _ _ _ h => h, fun _ _ h => h⟩
                · obtain ⟨ha, hb, hc⟩ := ih.hMono m1 (by omega)
                  exact ⟨fun o' q => by rw [hLvlEq]; exact ha o' q,
                    fun o' q v hv => by rw [hValEq]; exact hb o' q v hv,
                    fun o' j hu => hUnlMono o' j (hc o' j hu)⟩
          | bgDeliver o rem ℓ S =>
              simp only [ModeInv, hM] at hModeM
              obtain ⟨hND, hRem, h1, h2, h3, ⟨jU, hjU⟩, ⟨mr, hmr, hS_eq, hLmr⟩⟩ := hModeM
              cases hRemList : rem with
              | nil =>
                  have hStep : cfg (m + 1) = { cfg m with
                      proc := fun q => if q = iAct then
                        .running { st with rrIdx := (st.rrIdx + 1) % (n - t), mode := .idle }
                        else (cfg m).proc q } := by
                    rw [hStepCfg]
                    simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRemList]
                  refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc
                    ?_ ?_ ?_ ?_
                  · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                  · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                    exact ih.hProp iAct st o' q hP hq
                  · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                    rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                    · exact Or.inl hIn
                    · simp [InActiveMode, hM, hRemList] at hActW
                  · intro st' h'; rw [hStep] at h'; simp at h'; subst h'; simp [ModeInv]
              | cons p rest =>
                  have hpInfo := hRem p (by simp [hRemList])
                  obtain ⟨vp, contp, hWp, hValp⟩ := hpInfo.2.2.2
                  have hStep : cfg (m + 1) = { cfg m with
                      proc := fun q => if q = iAct then
                        .running { st with
                          proc := fnUpd st.proc p (.running (contp S))
                          mode := .bgDeliver o rest ℓ S }
                        else (cfg m).proc q } := by
                    rw [hStepCfg]
                    simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRemList, hWp]
                  have hND' : rest.Nodup := (List.nodup_cons.mp (hRemList ▸ hND)).2
                  have hpNotRest : p ∉ rest := (List.nodup_cons.mp (hRemList ▸ hND)).1
                  refine simInv_step_mem_eq ih (fun o' j => by rw [hStep]) iAct hOtherProc
                    ?_ ?_ ?_ ?_
                  · intro st' o' h'; rw [hStep] at h'; simp at h'; subst h'; rw [hStep]; exact hSyncM o' hP
                  · intro st' o' q h' hq; rw [hStep] at h'; simp at h'; subst h'
                    have hqp := ih.hProp iAct st o' q hP hq
                    have hne : q ≠ p := by
                      intro hEq; subst hEq
                      obtain ⟨_, _, _, v0, c0, hW0⟩ := hqp
                      rw [hWp] at hW0
                      cases hW0
                      exact hpInfo.2.1 hq
                    obtain ⟨v0, c0, hW0⟩ := hqp.2.2.2
                    exact ⟨hqp.1, hqp.2.1, hqp.2.2.1, v0, c0, by simp [fnUpd, hne, hW0]⟩
                  · intro st' q o' v' c' h' hOwn hW; rw [hStep] at h'; simp at h'; subst h'
                    by_cases hqp : q = p
                    · subst hqp; simp [fnUpd] at hW
                    · simp only [fnUpd, hqp, ↓reduceIte] at hW
                      rcases ih.hWaitMem iAct st q o' v' c' hP hOwn hW with hIn | hActW
                      · exact Or.inl hIn
                      · simp only [InActiveMode, hM, hRemList, List.mem_cons] at hActW
                        rcases hActW with ⟨rfl, rfl | hqRest⟩
                        · exact absurd rfl hqp
                        · exact Or.inr ⟨rfl, hqRest⟩
                  · intro st' h'; rw [hStep] at h'; simp at h'; subst h'
                    simp only [ModeInv]
                    refine ⟨hND', ?_, h1, h2, h3, ⟨jU, by simp [readBG, hStep]; exact hjU⟩,
                      mr, by omega, hS_eq, fun q hq => hLmr q (by simp [hRemList, hq])⟩
                    intro q hqRest
                    have hne : q ≠ p := fun hEq => hpNotRest (hEq ▸ hqRest)
                    have hqI := hRem q (by simp [hRemList, hqRest])
                    obtain ⟨v0, c0, hW0, hVal0⟩ := hqI.2.2.2
                    exact ⟨hqI.1, hqI.2.1, hqI.2.2.1, v0, c0, by simp [fnUpd, hne, hW0], hVal0⟩

/-- Predicate stating that `mode` is not an active `bgWrite`/`bgRead` descent containing `q` on `o`. -/
def ModeNotOn (o : OId) (q : Fin n) : SimMode n OId V → Prop
  | .bgWrite o' E _ _ => o' = o → q ∉ E
  | .bgRead o' E _ _ => o' = o → q ∉ E
  | _ => True

/-- A process `q`'s level on object `o` is frozen at step `m` once its value has been written
and its owning simulator is not currently executing a `bgWrite`/`bgRead` descent containing `q`. -/
def LevelFrozen (n t : ℕ) (cfg : ℕ → SimCfg n RId RVal OId State V)
    (o : OId) (q : Fin n) (m : ℕ) : Prop :=
  match simOwner n t q with
  | none => True
  | some i =>
      ((readBG (cfg m) o i).val q).isSome ∧
      ∀ st, (cfg m).proc i = .running st → ModeNotOn o q st.mode

private theorem swmr_stepConfig_mem_ne {m : ℕ} {RId RVal OId : Type}
    [DecidableEq RId] [DecidableEq OId] {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo m RId RVal OId OIn OOut State In Out)
    (C : CARWConfig m RId RVal OId OIn OOut State Out)
    {p q : Fin m} (hne : q ≠ p) (r : RId) :
    (stepConfig A C (.procStep p)).mem r q = C.mem r q := by
  dsimp only [stepConfig]
  cases hP : C.proc p with
  | running s =>
      dsimp only
      cases hA : A.step p s with
      | writeSWMR r' val next => simp [hne]
      | invokeOracle oid arg cont => dsimp only; split_ifs <;> rfl
      | readSWMR _ _ _ => rfl
      | decide _ _ => rfl
      | localStep _ => rfl
      | done => rfl
  | waiting _ _ _ => rfl
  | halted => rfl

private theorem levelFrozen_step [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim}
    {o : OId} {q : Fin n} {m : ℕ}
    (hF : LevelFrozen n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o q m) :
    LevelFrozen n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o q (m + 1) ∧
    globLevel n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched (m + 1)) o q =
    globLevel n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m) o q := by
  have htn : t < n := lt_of_le_of_lt htk hkn
  let algo := alg3 A hHalf htn k dflt
  let cfg := cfgAt algo (initCARWConfig algo inp2) sched
  have hIm : SimInv n t k dflt cfg m := simInv_cfgAt A hHalf htk hkn dflt inp2 sched m
  have hIm1 : SimInv n t k dflt cfg (m + 1) := simInv_cfgAt A hHalf htk hkn dflt inp2 sched (m + 1)
  change LevelFrozen n t cfg o q m at hF
  change LevelFrozen n t cfg o q (m + 1) ∧
    globLevel n t (cfg (m + 1)) o q = globLevel n t (cfg m) o q
  dsimp only [LevelFrozen] at hF ⊢
  cases hOwn : simOwner n t q with
  | none =>
      rw [hOwn] at hF
      exact ⟨trivial, by simp [globLevel, hOwn]⟩
  | some i =>
      rw [hOwn] at hF
      obtain ⟨hValSome, hNoMode⟩ := hF
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hValSome
      have hValNext : (readBG (cfg (m + 1)) o i).val q = some v0 := by
        have hGV : globVal n t (cfg m) o q = some v0 := by simp [globVal, hOwn, hv0]
        have hGV1 := (hIm1.hMono m (Nat.le_succ m)).2.1 o q v0 hGV
        simpa [globVal, hOwn] using hGV1
      let iAct := (sched m).actor
      have hEv : sched m = .procStep iAct := swmr_event_eq_procStep (sched m)
      have hStepCfg : cfg (m + 1) = stepConfig algo (cfg m) (.procStep iAct) := by
        show stepConfig algo (cfg m) (sched m) = _; rw [hEv]
      have hNoBGChange : (readBG (cfg (m + 1)) o i).level q = (readBG (cfg m) o i).level q ∧
          ∀ st', (cfg (m + 1)).proc i = .running st' → ModeNotOn o q st'.mode := by
        by_cases hEq : iAct = i
        · subst hEq
          cases hP : (cfg m).proc iAct with
          | waiting oid _ _ => exact Empty.elim oid
          | halted =>
              have hEqC : cfg (m + 1) = cfg m := by rw [hStepCfg]; simp [stepConfig, hP]
              exact ⟨by rw [hEqC], fun st' h => by rw [hEqC, hP] at h; cases h⟩
          | running st =>
              have hNoM := hNoMode st hP
              have hReadSelf : readBG (cfg m) o iAct = st.side o := by
                simp [readBG, hIm.hSideSync iAct st o hP, SimRVal.getBG]
              cases hM : st.mode with
              | finished =>
                  have hS : cfg (m + 1) = { cfg m with
                      proc := fun x => if x = iAct then .halted else (cfg m).proc x } := by
                    rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM]
                  exact ⟨by simp [readBG, hS], fun st' h => by rw [hS] at h; simp at h⟩
              | idle =>
                  let p := procOf n t hHalf htn iAct st.rrIdx
                  cases hPp : st.proc p with
                  | halted =>
                      have hS : cfg (m + 1) = { cfg m with
                          proc := fun x => if x = iAct then
                            .running { st with rrIdx := (st.rrIdx + 1) % (n - t) }
                            else (cfg m).proc x } := by
                        rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp]
                      exact ⟨by simp [readBG, hS], fun st' h => by
                        rw [hS] at h; simp at h; subst h; simp [ModeNotOn, hM]⟩
                  | waiting ow vw cw =>
                      have hS : cfg (m + 1) = { cfg m with
                          proc := fun x => if x = iAct then .running { st with mode := .checkObj ow p }
                            else (cfg m).proc x } := by
                        rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp]
                      exact ⟨by simp [readBG, hS], fun st' h => by
                        rw [hS] at h; simp at h; subst h; trivial⟩
                  | running s =>
                      cases hAct : A.step p s with
                      | readSWMR r target cont =>
                          cases hOwnT : simOwner n t target with
                          | none =>
                              have hS : cfg (m + 1) = { cfg m with
                                  proc := fun x => if x = iAct then .running { st with
                                    rrIdx := (st.rrIdx + 1) % (n - t)
                                    proc := fnUpd st.proc p (.running (cont (A.initMem r target))) }
                                  else (cfg m).proc x } := by
                                rw [hStepCfg]
                                simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                              exact ⟨by simp [readBG, hS], fun st' h => by
                                rw [hS] at h; simp at h; subst h; simp [ModeNotOn, hM]⟩
                          | some j =>
                              have hS : cfg (m + 1) = { cfg m with
                                  proc := fun x => if x = iAct then .running { st with
                                    rrIdx := (st.rrIdx + 1) % (n - t)
                                    proc := fnUpd st.proc p (.running (cont (((cfg m).mem (.simMem r target) j).getMem
                                      (A.initMem r target)))) }
                                  else (cfg m).proc x } := by
                                rw [hStepCfg]
                                simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hOwnT]
                              exact ⟨by simp [readBG, hS], fun st' h => by
                                rw [hS] at h; simp at h; subst h; simp [ModeNotOn, hM]⟩
                      | writeSWMR r val next =>
                          have hS : cfg (m + 1) = { cfg m with
                              mem := fun r' x => if r' = .simMem r p ∧ x = iAct then .memVal val
                                else (cfg m).mem r' x
                              proc := fun x => if x = iAct then .running { st with
                                rrIdx := (st.rrIdx + 1) % (n - t)
                                proc := fnUpd st.proc p (.running next) }
                              else (cfg m).proc x } := by
                            rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                          exact ⟨by simp [readBG, hS], fun st' h => by
                            rw [hS] at h; simp at h; subst h; simp [ModeNotOn, hM]⟩
                      | localStep next =>
                          have hS : cfg (m + 1) = { cfg m with
                              proc := fun x => if x = iAct then .running { st with
                                rrIdx := (st.rrIdx + 1) % (n - t)
                                proc := fnUpd st.proc p (.running next) }
                              else (cfg m).proc x } := by
                            rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                          exact ⟨by simp [readBG, hS], fun st' h => by
                            rw [hS] at h; simp at h; subst h; simp [ModeNotOn, hM]⟩
                      | done =>
                          have hS : cfg (m + 1) = { cfg m with
                              proc := fun x => if x = iAct then .running { st with
                                rrIdx := (st.rrIdx + 1) % (n - t)
                                proc := fnUpd st.proc p .halted }
                              else (cfg m).proc x } := by
                            rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                          exact ⟨by simp [readBG, hS], fun st' h => by
                            rw [hS] at h; simp at h; subst h; simp [ModeNotOn, hM]⟩
                      | decide out _ =>
                          have hS : cfg (m + 1) = { cfg m with
                              decided := fun x => if x = iAct then writeOnce ((cfg m).decided iAct) out
                                else (cfg m).decided x
                              proc := fun x => if x = iAct then .running { st with mode := .finished }
                                else (cfg m).proc x } := by
                            rw [hStepCfg]
                            simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct]
                          exact ⟨by simp [readBG, hS], fun st' h => by
                            rw [hS] at h; simp at h; subst h; trivial⟩
                      | invokeOracle oi vi ci =>
                          by_cases hDup : ((st.side oi).val p).isSome
                          · have hS : cfg (m + 1) = { cfg m with
                                proc := fun x => if x = iAct then .running { st with
                                  rrIdx := (st.rrIdx + 1) % (n - t)
                                  proc := fnUpd st.proc p .halted }
                                else (cfg m).proc x } := by
                              rw [hStepCfg]
                              simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                            exact ⟨by simp [readBG, hS], fun st' h => by
                              rw [hS] at h; simp at h; subst h; simp [ModeNotOn, hM]⟩
                          · have hS : cfg (m + 1) = { cfg m with
                                proc := fun x => if x = iAct then .running { st with
                                  proc := fnUpd st.proc p (.waiting oi vi ci)
                                  prop := fnUpd st.prop oi (insert p (st.prop oi))
                                  mode := .checkObj oi p }
                                else (cfg m).proc x } := by
                              rw [hStepCfg]
                              simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, p, hPp, hAct, hDup]
                            exact ⟨by simp [readBG, hS], fun st' h => by
                              rw [hS] at h; simp at h; subst h; trivial⟩
              | checkObj oi p =>
                  have hpProp : p ∈ st.prop oi := by simpa [ModeInv, hM] using hIm.hMode iAct st hP
                  have hqNotProp : oi = o → q ∉ st.prop oi := by
                    intro ho hqP; subst ho
                    have hN := (hIm.hProp iAct st oi q hP hqP).2.2.1
                    rw [hReadSelf] at hv0; rw [hN] at hv0; cases hv0
                  let ot := readBG (cfg m) oi (otherSide iAct)
                  have hS : cfg (m + 1) = { cfg m with
                      proc := fun x => if x = iAct then .running
                        (if ot.unlocked || (st.side oi).unlocked then
                          { st with prop := fnUpd st.prop oi ((st.prop oi).erase p),
                                    mode := .bgWrite oi {p} false n }
                        else if n - k ≤ (st.prop oi).card then
                          { st with prop := fnUpd st.prop oi ∅,
                                    mode := .bgWrite oi (st.prop oi) true n }
                        else { st with rrIdx := (st.rrIdx + 1) % (n - t), mode := .idle })
                        else (cfg m).proc x } := by
                    rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ot, readBG]
                  refine ⟨by simp [readBG, hS], fun st' h => ?_⟩
                  rw [hS] at h; simp at h; subst h
                  split_ifs
                  · intro ho hqS
                    have hqp := Finset.mem_singleton.mp hqS
                    exact hqNotProp ho (hqp ▸ hpProp)
                  · intro ho hqS
                    exact hqNotProp ho hqS
                  · trivial
              | bgWrite oi E isInit ℓ =>
                  have hNotE : oi = o → q ∉ E := by simpa [ModeNotOn, hM] using hNoM
                  let cur := st.side oi
                  let newSide : BGSide n V :=
                    { level := fun x => if x ∈ E then ℓ else cur.level x
                      val := fun x => if x ∈ E then argOfProc st.proc cur.val x else cur.val x
                      unlocked := cur.unlocked }
                  have hS : cfg (m + 1) = { cfg m with
                      mem := fun r' x => if r' = .bgReg oi ∧ x = iAct then .bgVal newSide
                        else (cfg m).mem r' x
                      proc := fun x => if x = iAct then .running
                        { st with side := fnUpd st.side oi newSide, mode := .bgRead oi E isInit ℓ }
                        else (cfg m).proc x } := by
                    rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, cur, newSide]
                  refine ⟨?_, fun st' h => ?_⟩
                  · by_cases ho : oi = o
                    · subst ho
                      rw [hReadSelf]
                      simp [readBG, hS, SimRVal.getBG, newSide, hNotE rfl, cur]
                    · have hne : o ≠ oi := Ne.symm ho
                      simp [readBG, hS, hne]
                  · rw [hS] at h; simp at h; subst h; exact hNotE
              | bgRead oi E isInit ℓ =>
                  have hNotE : oi = o → q ∉ E := by simpa [ModeNotOn, hM] using hNoM
                  let ot := readBG (cfg m) oi (otherSide iAct)
                  let S := bgSnapshot n t dflt iAct (st.side oi) ot ℓ
                  have hS : cfg (m + 1) = { cfg m with
                      proc := fun x => if x = iAct then .running
                        (if ℓ ≤ S.card then
                          if isInit then { st with mode := .bgUnlock oi E ℓ S }
                          else { st with mode := .bgDeliver oi E.toList ℓ S }
                        else { st with mode := .bgWrite oi E isInit (ℓ - 1) })
                        else (cfg m).proc x } := by
                    rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, ot, S, readBG]
                  refine ⟨by simp [readBG, hS], fun st' h => ?_⟩
                  rw [hS] at h; simp at h; subst h
                  split_ifs
                  · trivial
                  · trivial
                  · exact hNotE
              | bgUnlock oi E ℓ S =>
                  let newSide : BGSide n V := { st.side oi with unlocked := true }
                  have hS : cfg (m + 1) = { cfg m with
                      mem := fun r' x => if r' = .bgReg oi ∧ x = iAct then .bgVal newSide
                        else (cfg m).mem r' x
                      proc := fun x => if x = iAct then .running
                        { st with side := fnUpd st.side oi newSide,
                                  mode := .bgDeliver oi E.toList ℓ S }
                        else (cfg m).proc x } := by
                    rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, newSide]
                  refine ⟨?_, fun st' h => by rw [hS] at h; simp at h; subst h; trivial⟩
                  by_cases ho : oi = o
                  · subst ho; rw [hReadSelf]; simp [readBG, hS, SimRVal.getBG, newSide]
                  · simp [readBG, hS, Ne.symm ho]
              | bgDeliver oi rem ℓ S =>
                  cases hRL : rem with
                  | nil =>
                      have hS : cfg (m + 1) = { cfg m with
                          proc := fun x => if x = iAct then
                            .running { st with rrIdx := (st.rrIdx + 1) % (n - t), mode := .idle }
                            else (cfg m).proc x } := by
                        rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRL]
                      exact ⟨by simp [readBG, hS], fun st' h => by
                        rw [hS] at h; simp at h; subst h; trivial⟩
                  | cons p rest =>
                      have hS : cfg (m + 1) = { cfg m with
                          proc := fun x => if x = iAct then .running { st with
                            proc := fnUpd st.proc p (match st.proc p with
                              | .waiting _ _ cont => .running (cont S)
                              | other => other)
                            mode := .bgDeliver oi rest ℓ S }
                          else (cfg m).proc x } := by
                        rw [hStepCfg]; simp [stepConfig, hP, algo, alg3_step_eq, alg3Step, hM, hRL]
                      exact ⟨by simp [readBG, hS], fun st' h => by
                        rw [hS] at h; simp at h; subst h; trivial⟩
        · have hMemEq : (cfg (m + 1)).mem (.bgReg o) i = (cfg m).mem (.bgReg o) i := by
            rw [hStepCfg]
            exact swmr_stepConfig_mem_ne algo (cfg m) (Ne.symm hEq) (.bgReg o)
          have hProcEq : (cfg (m + 1)).proc i = (cfg m).proc i := by
            rw [hStepCfg]
            exact stepConfig_proc_of_ne algo (cfg m) (.procStep iAct) (by simp [StepEvent.actor, hEq])
          exact ⟨by simp [readBG, hMemEq], fun st' h => by rw [hProcEq] at h; exact hNoMode st' h⟩
      exact ⟨⟨by rw [hValNext]; rfl, hNoBGChange.2⟩, by simp [globLevel, hOwn, hNoBGChange.1]⟩

/-- Once `LevelFrozen` holds at step `m`, `globLevel` never changes again (`∀ m' ≥ m`). -/
theorem levelFrozen_ge [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim}
    {o : OId} {q : Fin n} {m : ℕ}
    (hF : LevelFrozen n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o q m) :
    ∀ m', m ≤ m' →
      globLevel n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m') o q =
      globLevel n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m) o q := by
  let cfg := cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
    (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched
  have hAux : ∀ d, LevelFrozen n t cfg o q (m + d) ∧
      globLevel n t (cfg (m + d)) o q = globLevel n t (cfg m) o q := by
    intro d
    induction d with
    | zero => exact ⟨hF, rfl⟩
    | succ d ih =>
        have hSt := levelFrozen_step (htk := htk) (hkn := hkn) ih.1
        exact ⟨hSt.1, hSt.2.trans ih.2⟩
  intro m' hm'
  have hEq : m + (m' - m) = m' := by omega
  rw [← hEq]
  exact (hAux (m' - m)).2

/-- Set of processes that ever reach global level `≤ ℓ` on object `o` in trace `cfg`. -/
noncomputable def reachedSet (n t : ℕ) (cfg : ℕ → SimCfg n RId RVal OId State V)
    (o : OId) (ℓ : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun q : Fin n => ∃ m, globLevel n t (cfg m) o q ≤ ℓ

/-- Membership in `reachedSet`. -/
theorem mem_reachedSet {cfg : ℕ → SimCfg n RId RVal OId State V} {o : OId} {ℓ : ℕ} {q : Fin n} :
    q ∈ reachedSet n t cfg o ℓ ↔ ∃ m, globLevel n t (cfg m) o q ≤ ℓ := by
  classical
  simp [reachedSet]

/-- **Core Weighted Borowsky–Gafni Bound:** At most `ℓ` processes ever reach global level `≤ ℓ`
on object `o`, for every `ℓ ≤ n`. -/
theorem wbg_card_le [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim}
    (o : OId) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    (reachedSet n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
      (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o ℓ).card ≤ ℓ := by
  classical
  let cfg := cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
    (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched
  change (reachedSet n t cfg o ℓ).card ≤ ℓ
  by_cases hEqN : ℓ = n
  · subst hEqN
    exact le_trans (Finset.card_le_univ _) (by simp)
  · have hLt : ℓ < n := by omega
    by_contra hBig
    have hGe : ℓ + 1 ≤ (reachedSet n t cfg o ℓ).card := by omega
    have hDropEx : ∀ q ∈ reachedSet n t cfg o ℓ,
        ∃ mw mr, mw < mr ∧ globLevel n t (cfg (mw + 1)) o q = ℓ + 1 ∧
          (Finset.univ.filter fun y : Fin n => globLevel n t (cfg mr) o y ≤ ℓ + 1).card < ℓ + 1 := by
      intro q hq
      obtain ⟨m, hm⟩ := mem_reachedSet.mp hq
      obtain ⟨mw, mr, h1, _, h3, h4⟩ :=
        (simInv_cfgAt A hHalf htk hkn dflt inp2 sched m).hDrop o q ℓ hLt hm
      exact ⟨mw, mr, h1, h3, h4⟩
    let mwOf : Fin n → ℕ := fun q =>
      if h : q ∈ reachedSet n t cfg o ℓ then Classical.choose (hDropEx q h) else 0
    have hNE : (reachedSet n t cfg o ℓ).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨qStar, hqStar, hMax⟩ := exists_max_measure mwOf (reachedSet n t cfg o ℓ) hNE
    have hSpecStar := Classical.choose_spec (hDropEx qStar hqStar)
    obtain ⟨mrStar, hltStar, _, hCardSmall⟩ := hSpecStar
    have hSub : reachedSet n t cfg o ℓ ⊆
        Finset.univ.filter fun y : Fin n => globLevel n t (cfg mrStar) o y ≤ ℓ + 1 := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hSpecQ := Classical.choose_spec (hDropEx q hq)
      obtain ⟨_, _, hLvlQ, _⟩ := hSpecQ
      have hLeMw : Classical.choose (hDropEx q hq) ≤ Classical.choose (hDropEx qStar hqStar) := by
        have hm := hMax q hq
        simp only [mwOf, hq, hqStar, ↓reduceDIte] at hm
        exact hm
      have hLeStep : Classical.choose (hDropEx q hq) + 1 ≤ mrStar := by omega
      have hMono := (simInv_cfgAt A hHalf htk hkn dflt inp2 sched mrStar).hMono _ hLeStep
      exact le_trans (hMono.1 o q) (le_of_eq hLvlQ)
    have hCardLe := Finset.card_le_card hSub
    omega

/-- **Canonical Weighted-BG Snapshot Theorem:** Any stopping snapshot `S` at level `ℓ ≤ n` with
`ℓ ≤ S.card` coincides identically with the canonical view of `reachedSet ... o ℓ`. -/
theorem wbg_snapshot_canonical [DecidableEq RId] [DecidableEq OId] [DecidableEq V]
    {A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V}
    {hHalf : n ≤ 2 * t} {htk : t ≤ k} {hkn : k < n} {dflt : V}
    {inp2 : Fin 2 → V} {sched : ℕ → StepEvent 2 Empty Empty.elim}
    {o : OId} {i : Fin 2} {mr ℓ : ℕ} {S : Finset (Fin n × V)}
    (hℓ : ℓ ≤ n) (hCard : ℓ ≤ S.card)
    (hS : S = bgSnapshot n t dflt i
      (readBG (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched mr) o i)
      (readBG (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched mr) o (otherSide i))
      ℓ) :
    ∀ q v, (q, v) ∈ S ↔
      q ∈ reachedSet n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched) o ℓ ∧
      ∃ m, globVal n t (cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
        (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched m) o q = some v := by
  let cfg := cfgAt (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt)
    (initCARWConfig (alg3 A hHalf (lt_of_le_of_lt htk hkn) k dflt) inp2) sched
  have hMemS : ∀ q v, (q, v) ∈ S ↔ globLevel n t (cfg mr) o q ≤ ℓ ∧ globVal n t (cfg mr) o q = some v := by
    intro q v
    rw [hS, mem_bgSnapshot_readBG]
  have hPidsSub : viewPids S ⊆ reachedSet n t cfg o ℓ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨r, vr⟩, hrv, hFst⟩
    dsimp at hFst; subst hFst
    exact mem_reachedSet.mpr ⟨mr, ((hMemS r vr).mp hrv).1⟩
  have hPidsCard : (viewPids S).card = S.card := by
    apply Finset.card_image_of_injOn
    rintro ⟨q1, v1⟩ h1 ⟨q2, v2⟩ h2 hFst
    dsimp at hFst; subst hFst
    have hv1 := ((hMemS q1 v1).mp h1).2
    have hv2 := ((hMemS q1 v2).mp h2).2
    rw [hv1] at hv2; cases Option.some.inj hv2; rfl
  have hReachCard : (reachedSet n t cfg o ℓ).card ≤ ℓ :=
    wbg_card_le (htk := htk) (hkn := hkn) o hℓ
  have hPidsEq : viewPids S = reachedSet n t cfg o ℓ :=
    Finset.eq_of_subset_of_card_le hPidsSub (by omega)
  have hValUnique : ∀ m1 m2 q v1 v2,
      globVal n t (cfg m1) o q = some v1 → globVal n t (cfg m2) o q = some v2 → v1 = v2 := by
    intro m1 m2 q v1 v2 h1 h2
    have hM := simInv_cfgAt A hHalf htk hkn dflt inp2 sched (max m1 m2)
    have h1' := (hM.hMono m1 (le_max_left m1 m2)).2.1 o q v1 h1
    have h2' := (hM.hMono m2 (le_max_right m1 m2)).2.1 o q v2 h2
    rw [h1'] at h2'
    exact Option.some.inj h2'
  intro q v
  constructor
  · intro hqv
    obtain ⟨hL, hV⟩ := (hMemS q v).mp hqv
    exact ⟨mem_reachedSet.mpr ⟨mr, hL⟩, ⟨mr, hV⟩⟩
  · rintro ⟨hqR, ⟨m, hm⟩⟩
    rw [← hPidsEq] at hqR
    rcases Finset.mem_image.mp hqR with ⟨⟨r, vr⟩, hrv, hFst⟩
    dsimp at hFst; subst hFst
    obtain ⟨hL, hV⟩ := (hMemS r vr).mp hrv
    have hEqV : vr = v := hValUnique mr m r vr v hV hm
    subst hEqV
    exact hrv

/-- Per-object response tagging predicate certifying that every response already recorded in
`os : OracleState n V (Finset (Fin n × V))` is a canonical weighted-BG view at a frozen level
`ℓ ∈ [n - k, n]`. -/
def RespTagged (n t k : ℕ) (cfg : ℕ → SimCfg n RId RVal OId State V)
    (o : OId) (os : OracleState n V (Finset (Fin n × V))) : Prop :=
  ∀ p S, os.resp p = some S →
    (os.invoked p).isSome ∧
    (∀ v, os.invoked p = some v → (p, v) ∈ S) ∧
    (∀ q v, (q, v) ∈ S → os.invoked q = some v) ∧
    ∃ ℓ, n - k ≤ ℓ ∧ ℓ ≤ n ∧ ℓ ≤ S.card ∧
      (∀ m, ℓ ≤ globLevel n t (cfg m) o p) ∧
      (∀ q v, (q, v) ∈ S ↔ q ∈ reachedSet n t cfg o ℓ ∧ ∃ m, globVal n t (cfg m) o q = some v)

/-- Any oracle state satisfying `RespTagged` automatically satisfies all six `IsValidKIS k`
axioms (`InvokedBeforeReturn`, `SelfInclusion`, `Validity`, `Containment`, `Immediacy`,
`OutputSize`). -/
theorem isValidKIS_of_respTagged {cfg : ℕ → SimCfg n RId RVal OId State V}
    {o : OId} {os : OracleState n V (Finset (Fin n × V))}
    (hTag : RespTagged n t k cfg o os) :
    IsValidKIS k os.toKISRun := by
  have hReachMono : ∀ {a b}, a ≤ b → reachedSet n t cfg o a ⊆ reachedSet n t cfg o b := by
    intro a b hab q hq
    obtain ⟨m, hm⟩ := mem_reachedSet.mp hq
    exact mem_reachedSet.mpr ⟨m, le_trans hm hab⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p S hS
    exact (hTag p S hS).1
  · intro p v S hpInv hS
    exact (hTag p S hS).2.1 v hpInv
  · intro p S q v hS hqv
    exact (hTag p S hS).2.2.1 q v hqv
  · intro i j Si Sj hSi hSj
    obtain ⟨_, _, _, ℓi, _, _, _, _, hCi⟩ := hTag i Si hSi
    obtain ⟨_, _, _, ℓj, _, _, _, _, hCj⟩ := hTag j Sj hSj
    rcases Nat.le_total ℓi ℓj with hle | hle
    · left
      intro ⟨q, v⟩ hqv
      obtain ⟨hqR, hm⟩ := (hCi q v).mp hqv
      exact (hCj q v).mpr ⟨hReachMono hle hqR, hm⟩
    · right
      intro ⟨q, v⟩ hqv
      obtain ⟨hqR, hm⟩ := (hCj q v).mp hqv
      exact (hCi q v).mpr ⟨hReachMono hle hqR, hm⟩
  · intro i j Si Sj v hSi hSj hiInSj
    obtain ⟨_, _, _, ℓi, _, _, _, hMinI, hCi⟩ := hTag i Si hSi
    obtain ⟨_, _, _, ℓj, _, _, _, _, hCj⟩ := hTag j Sj hSj
    obtain ⟨hiRj, _⟩ := (hCj i v).mp hiInSj
    obtain ⟨m, hm⟩ := mem_reachedSet.mp hiRj
    have hle : ℓi ≤ ℓj := le_trans (hMinI m) hm
    intro ⟨q, vq⟩ hqv
    obtain ⟨hqR, hmq⟩ := (hCi q vq).mp hqv
    exact (hCj q vq).mpr ⟨hReachMono hle hqR, hmq⟩
  · intro p S hS
    obtain ⟨_, _, _, ℓ, hnk, _, hCard, _, _⟩ := hTag p S hS
    exact le_trans hnk hCard

end WeightedBG

end PNP.DelporteFRR22Alg3WeightedBG

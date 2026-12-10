/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Heller86BPPExpCollapseAndSharpnessTheorem
import PNP.ClockedBFNWPublishableProofsRepairCore
import PNP.ConsFreeDataOrderHierarchyAtlas
import PNP.ConsFreeLogSpaceMachine

/-!
# Step-Charged `OracleTapeMachine` Repair Core for Heller (1986)

Defines the nine step-charged relativized complexity classes (`ClockedHellerInPA` through
`ClockedHellerInNEXPA`) over `OracleTapeMachine.Program`, refutes legacy unclocked
`Heller86.InPA Heller86.emptyOracle`, proves strict empty-oracle separation `P ⊊ EXP`, proves
Cantor anti-collapse across all nine classes against `2 ^ ℕ`, and builds the `CorePolyTimeFn`
two-tape oracle while-loop compiler (`otmBlockWhile`, `otmCoreWhile_core`) preserving
`doi:10.1016/s0019-9958(86)80012-2`.
-/

set_option autoImplicit false

namespace PNP.ClockedHeller86BPPExpRepairCore

open PNP.Heller86
open PNP.OracleTapeMachine
open PNP.ClockedAlternationCore hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.ClockedBFNWPublishableProofsRepairCore
open PNP.ConsFreePrograms hiding Word

/-- Binary word (`List Bool`) shared across clocked Heller86 definitions. -/
abbrev Word := List Bool

/-! ## Section 1: Refutation of Legacy Unclocked `Heller86.InPA` -/

section LegacyRefutations

/-- **Legacy Refutation of `Heller86.InPA Heller86.emptyOracle`:**
because `Heller86.OracleProgram.toPolyMachine` evaluates `evalTotal P.actionCode` in a single
transition (`stepCoeff = 1, stepDeg = 0`), every total `Nat.Partrec.Code` predicate lies in
`Heller86.InPA Heller86.emptyOracle`. -/
theorem refute_heller86_emptyOracle_all_computable (c : Nat.Partrec.Code)
    (hc : Heller86.IsTotalCode c) :
    Heller86.InPA Heller86.emptyOracle
      (fun x => Heller86.evalTotal c (Heller86.encodeWord x) ≠ 0) := by
  have hcEval : Computable (Heller86.evalTotal c) := Heller86.computable_evalTotal_of_isTotal hc
  have hArg : Primrec (fun n : ℕ => n.unpair.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hVal : Computable (fun n : ℕ => Heller86.evalTotal c n.unpair.1.unpair.1) := hcEval.comp hArg.to_comp
  have hStep : Computable (fun n : ℕ =>
      if Heller86.evalTotal c n.unpair.1.unpair.1 = 0 then Heller86.encodeHaltAction false
      else Heller86.encodeHaltAction true) :=
    Heller86.computable_ite_eq hVal (Computable.const 0) (Computable.const (Heller86.encodeHaltAction false))
      (Computable.const (Heller86.encodeHaltAction true))
  obtain ⟨ac, hacTot, hacSpec⟩ := Heller86.exists_total_code_of_computable hStep
  let P : Heller86.OracleProgram :=
    { stepCoeff := 1
      stepDeg := 0
      lenCoeff := 0
      lenDeg := 0
      initState := 0
      actionCode := ac }
  refine ⟨P, hacTot, fun x => ?_⟩
  have hsb : P.toPolyMachine.stepBound x.length = 1 := by
    simp [Heller86.OracleProgram.toPolyMachine, Heller86.OracleProgram.polyStepBound, Heller86.polyBound, P]
  have hst : P.toPolyMachine.step x [] 0 =
      .halt (decide (Heller86.evalTotal c (Heller86.encodeWord x) ≠ 0)) := by
    simp only [Heller86.OracleProgram.toPolyMachine, P, hacSpec, Nat.unpair_pair]
    by_cases hz : Heller86.evalTotal c (Heller86.encodeWord x) = 0
    · simp [hz]
    · simp [hz]
  unfold Heller86.runMachine Heller86.runMachinePair; rw [hsb]
  change Heller86.evalTotal c (Heller86.encodeWord x) ≠ 0 ↔
    (Heller86.execSteps P.toPolyMachine Heller86.emptyOracle x [] 1 0).1 = true
  simp [Heller86.execSteps, hst]

/-- Boolean-predicate specialization of `refute_heller86_emptyOracle_all_computable`: any
computable Boolean predicate `L : Word → Bool` lies in `Heller86.InPA Heller86.emptyOracle`. -/
theorem refute_heller86_emptyOracle_computable_bool (L : Word → Bool)
    (hL : Computable (fun n : ℕ => if L (Heller86.decodeWord n) then 1 else 0)) :
    Heller86.InPA Heller86.emptyOracle (fun x => L x = true) := by
  obtain ⟨c, hcTot, hcSpec⟩ := Heller86.exists_total_code_of_computable hL
  have hPA := refute_heller86_emptyOracle_all_computable c hcTot
  have hExt : (fun x : Word => Heller86.evalTotal c (Heller86.encodeWord x) ≠ 0) =
      (fun x : Word => L x = true) := by
    funext x; apply propext; rw [hcSpec (Heller86.encodeWord x), Heller86.decodeWord_encodeWord]
    cases L x <;> simp
  rwa [hExt] at hPA

/-- Concrete unclocked collapse witness: `ConsFreePrograms.diagExpLang` (which is provably outside
clocked `InBM_P`) belongs to legacy `Heller86.InPA Heller86.emptyOracle`. -/
theorem refute_heller86_emptyOracle_contains_diagExpLang :
    Heller86.InPA Heller86.emptyOracle (fun x => ConsFreePrograms.diagExpLang x = true) := by
  apply refute_heller86_emptyOracle_computable_bool ConsFreePrograms.diagExpLang
  have hStepLZ : Primrec₂ (fun (acc : ℕ) (b : Bool) => if b then 0 else acc + 1) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) (Primrec.const 0) (Primrec.succ.comp Primrec.fst)
  have hAux : Primrec (fun w : Word =>
      w.reverse.foldl (fun acc b => if b then 0 else acc + 1) 0) :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const 0) (Primrec.comp hStepLZ Primrec.snd).to₂
  have hLZ : Primrec ConsFreePrograms.leadingZeros := by
    refine hAux.of_eq fun w => ?_
    induction w with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        cases b <;> rfl
  have hEval : Primrec (fun w : Word =>
      BinaryMachine.evalCode (ConsFreePrograms.leadingZeros w) w (2 ^ w.length)) :=
    BinaryMachine.evalCode_primrec.comp (hLZ.pair (Primrec.id.pair (Heller86.primrec₂_pow.comp (Primrec.const 2)
        Primrec.list_length)))
  have hNat : Primrec (fun n : ℕ =>
      if ConsFreePrograms.diagExpLang (Heller86.decodeWord n) = true then 1 else 0) :=
    (Primrec.ite (Primrec.eq.comp (hEval.comp Heller86.primrec_decodeWord) (Primrec.const (some true)))
      (Primrec.const 0) (Primrec.const 1)).of_eq fun n => by
        dsimp only [ConsFreePrograms.diagExpLang]
        split_ifs with h <;> simp [h]
  exact hNat.to_comp

end LegacyRefutations

/-! ## Section 2: Step-Charged `OracleTapeMachine` Repair of Heller (1986) -/

section ClockedHeller86

/-- Polynomial step-budget function `ct * (n + 2) ^ kt` for step-charged `OracleTapeMachine`
computations. -/
def otmPolyFuel (ct kt n : Nat) : Nat := ct * (n + 2) ^ kt

/-- Exponential step-budget function `2 ^ (sc * (n + 2) ^ sd)` for step-charged
`OracleTapeMachine` exponential-time computations. -/
def otmExpFuel (sc sd n : Nat) : Nat := 2 ^ (sc * (n + 2) ^ sd)

/-- `otmPolyFuel` is monotone in input length `n`. -/
theorem otmPolyFuel_mono_n {ct kt n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    otmPolyFuel ct kt n₁ ≤ otmPolyFuel ct kt n₂ :=
  Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) kt)

/-- `otmExpFuel` is monotone in input length `n`. -/
theorem otmExpFuel_mono_n {sc sd n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    otmExpFuel sc sd n₁ ≤ otmExpFuel sc sd n₂ :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by omega) sd))

/-- Step-charged `P^A` over `OracleTapeMachine.Program`: `p` halts on every `x` within
`otmPolyFuel ct kt |x|` physical transitions with `b = true ↔ L x`. -/
def ClockedHellerInPA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ (p : OracleTapeMachine.Program) (ct kt : Nat), ∀ x : Word, ∃ b : Bool,
      OracleTapeMachine.evaluate p A x (otmPolyFuel ct kt x.length) = some b ∧
      (b = true ↔ L x)

/-- Step-charged `NP^A` over `OracleTapeMachine.Program`: total polynomial-time verifier on
`pairWord x w` with `|w| = polyBound wc wd |x|`. -/
def ClockedHellerInNPA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ (p : OracleTapeMachine.Program) (wc wd ct kt : Nat), (∀ x w : Word, w.length = Heller86.polyBound wc wd x.length →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x w) (otmPolyFuel ct kt x.length) = some b) ∧
    ∀ x : Word, L x ↔ ∃ w : Word, w.length = Heller86.polyBound wc wd x.length ∧
        OracleTapeMachine.evaluate p A (pairWord x w) (otmPolyFuel ct kt x.length) = some true

/-- Step-charged `co-NP^A` over `OracleTapeMachine.Program`: universal quantification over
polynomial-length witnesses checked by a total polynomial-time oracle machine. -/
def ClockedHellerInCoNPA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ (p : OracleTapeMachine.Program) (wc wd ct kt : Nat), (∀ x w : Word, w.length = Heller86.polyBound wc wd x.length →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x w) (otmPolyFuel ct kt x.length) = some b) ∧
    ∀ x : Word, L x ↔ ∀ w : Word, w.length = Heller86.polyBound wc wd x.length →
        OracleTapeMachine.evaluate p A (pairWord x w) (otmPolyFuel ct kt x.length) = some true

/-- Step-charged `Δ_2^{P,A} = P^{NP^A}` over `OracleTapeMachine.Program`. -/
def ClockedHellerInDelta2PA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ B : Heller86.Oracle, ClockedHellerInNPA A (fun w => B w = true) ∧ ClockedHellerInPA B L

/-- Step-charged `Σ_2^{P,A}` over `OracleTapeMachine.Program` on `pairWord x (y ++ z)`. -/
def ClockedHellerInSigma2PA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ (p : OracleTapeMachine.Program) (yc yd zc zd ct kt : Nat),
    (∀ x y z : Word, y.length = Heller86.polyBound yc yd x.length → z.length = Heller86.polyBound zc zd x.length →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x (y ++ z)) (otmPolyFuel ct kt x.length) = some b) ∧
    ∀ x : Word, L x ↔ ∃ y : Word, y.length = Heller86.polyBound yc yd x.length ∧
        ∀ z : Word, z.length = Heller86.polyBound zc zd x.length →
          OracleTapeMachine.evaluate p A (pairWord x (y ++ z)) (otmPolyFuel ct kt x.length) = some true

/-- Step-charged `Π_2^{P,A}` over `OracleTapeMachine.Program` on `pairWord x (y ++ z)`. -/
def ClockedHellerInPi2PA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ (p : OracleTapeMachine.Program) (yc yd zc zd ct kt : Nat),
    (∀ x y z : Word, y.length = Heller86.polyBound yc yd x.length → z.length = Heller86.polyBound zc zd x.length →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x (y ++ z)) (otmPolyFuel ct kt x.length) = some b) ∧
    ∀ x : Word, L x ↔ ∀ y : Word, y.length = Heller86.polyBound yc yd x.length →
        ∃ z : Word, z.length = Heller86.polyBound zc zd x.length ∧
          OracleTapeMachine.evaluate p A (pairWord x (y ++ z)) (otmPolyFuel ct kt x.length) = some true

/-- Exact count of accepting coin words `c : Fin (2 ^ m)` for a step-charged `OracleTapeMachine`. -/
def otmAcceptCount (p : OracleTapeMachine.Program) (A : Heller86.Oracle) (x : Word)
    (m fuel : Nat) : Nat :=
  (Finset.univ.filter fun c : Fin (2 ^ m) =>
    OracleTapeMachine.evaluate p A (pairWord x (Heller86.wordOfFin m c)) fuel == some true).card

/-- Exact rational acceptance probability of a step-charged `OracleTapeMachine`. -/
def otmAcceptProb (p : OracleTapeMachine.Program) (A : Heller86.Oracle) (x : Word)
    (m fuel : Nat) : ℚ :=
  (otmAcceptCount p A x m fuel : ℚ) / (2 ^ m : ℚ)

/-- Step-charged `BPP^A` over `OracleTapeMachine.Program`: total polynomial-time oracle machine
with acceptance probability `≥ 2/3` on YES inputs and `≤ 1/3` on NO inputs. -/
def ClockedHellerInBPPA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ (p : OracleTapeMachine.Program) (rc rd ct kt : Nat), (∀ x r : Word, r.length = Heller86.polyBound rc rd x.length →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x r) (otmPolyFuel ct kt x.length) = some b) ∧
    (∀ x : Word, L x → (2 : ℚ) / 3 ≤ otmAcceptProb p A x (Heller86.polyBound rc rd x.length)
        (otmPolyFuel ct kt x.length)) ∧
    (∀ x : Word, ¬ L x → otmAcceptProb p A x (Heller86.polyBound rc rd x.length)
        (otmPolyFuel ct kt x.length) ≤ (1 : ℚ) / 3)

/-- Step-charged `EXP^A` over `OracleTapeMachine.Program` within `2 ^ poly(|x|)` transitions. -/
def ClockedHellerInEXPA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ (p : OracleTapeMachine.Program) (sc sd : Nat), ∀ x : Word, ∃ b : Bool,
      OracleTapeMachine.evaluate p A x (otmExpFuel sc sd x.length) = some b ∧
      (b = true ↔ L x)

/-- Step-charged `NEXP^A` over `OracleTapeMachine.Program` with witnesses of length `2 ^ poly(|x|)`
and exponential transition budget `2 ^ poly(|x|)`. -/
def ClockedHellerInNEXPA (A : Heller86.Oracle) (L : Word → Prop) : Prop :=
  ∃ (p : OracleTapeMachine.Program) (wc wd sc sd : Nat),
    (∀ x w : Word, w.length = 2 ^ Heller86.polyBound wc wd x.length →
      ∃ b : Bool, OracleTapeMachine.evaluate p A (pairWord x w) (otmExpFuel sc sd x.length) = some b) ∧
    ∀ x : Word, L x ↔ ∃ w : Word, w.length = 2 ^ Heller86.polyBound wc wd x.length ∧
        OracleTapeMachine.evaluate p A (pairWord x w) (otmExpFuel sc sd x.length) = some true

/-- Step composition law for `OracleTapeMachine.run`. -/
theorem otm_run_add (p : OracleTapeMachine.Program) (A : Heller86.Oracle) :
    ∀ (m k : Nat) (s : OracleTapeMachine.Config), OracleTapeMachine.run p A (m + k) s =
        OracleTapeMachine.run p A k (OracleTapeMachine.run p A m s)
  | 0, k, s => by simp [OracleTapeMachine.run]
  | m + 1, k, s => by
      rw [show m + 1 + k = (m + k) + 1 by omega]
      cases hm : OracleTapeMachine.machine p s with
      | halt _ =>
          have hst : ∀ j, OracleTapeMachine.run p A j s = s := fun j => by
            cases j with | zero => rfl | succ j' => simp [OracleTapeMachine.run, hm]
          simp only [OracleTapeMachine.run, hm, hst k]
      | step d => simp only [OracleTapeMachine.run, hm]; exact otm_run_add p A m k d
      | query q next => simp only [OracleTapeMachine.run, hm]; exact otm_run_add p A m k (next (A q))

/-- Halted `OracleTapeMachine` configurations remain constant. -/
theorem otm_run_halt_const (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    {s : OracleTapeMachine.Config} {b : Option Bool}
    (hm : OracleTapeMachine.machine p s = .halt b) :
    ∀ k : Nat, OracleTapeMachine.run p A k s = s
  | 0 => rfl
  | k + 1 => by simp [OracleTapeMachine.run, hm]

/-- Fuel monotonicity of `OracleTapeMachine.evaluate`: once `evaluate p A xs f₁ = some b`,
any larger fuel `f₂ ≥ f₁` returns `some b`. -/
theorem otm_evaluate_mono (p : OracleTapeMachine.Program) (A : Heller86.Oracle) (xs : Word)
    {f₁ f₂ : Nat} {b : Bool} (hle : f₁ ≤ f₂)
    (hev : OracleTapeMachine.evaluate p A xs f₁ = some b) :
    OracleTapeMachine.evaluate p A xs f₂ = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; unfold OracleTapeMachine.evaluate at hev ⊢; rw [otm_run_add]
  have hm : ∃ out, OracleTapeMachine.machine p
      (OracleTapeMachine.run p A f₁ (OracleTapeMachine.initial xs)) = .halt out := by
    unfold OracleFuel.output at hev
    cases hm' : OracleTapeMachine.machine p (OracleTapeMachine.run p A f₁ (OracleTapeMachine.initial xs)) with
    | halt out => exact ⟨out, rfl⟩
    | step _ => simp [hm'] at hev
    | query _ _ => simp [hm'] at hev
  obtain ⟨out, hout⟩ := hm; rwa [otm_run_halt_const p A hout d]

private theorem otm_queryWord_of_toTape {t₁ t₂ : OracleTapeMachine.Tape}
    (h : BinaryMachine.toTape t₁ = BinaryMachine.toTape t₂) :
    OracleTapeMachine.queryWord t₁ = OracleTapeMachine.queryWord t₂ := by
  have hc : BinaryMachine.toConfig (0, t₁) = BinaryMachine.toConfig (0, t₂) := by simp [BinaryMachine.toConfig, h]
  have htw := tapeWord_of_toConfig_eq hc
  have hread : ∀ ss : List BinaryMachine.Symbol, readTapePrefix ss = OracleTapeMachine.readQuery ss := by
    intro ss; induction ss with
    | nil => rfl
    | cons a ss ih => cases a <;> simp [readTapePrefix, OracleTapeMachine.readQuery, ih]
  unfold OracleTapeMachine.queryWord; rw [← hread, ← hread]; exact htw

private theorem otm_toTape_head {t₁ t₂ : OracleTapeMachine.Tape}
    (h : BinaryMachine.toTape t₁ = BinaryMachine.toTape t₂) : t₁.2.1 = t₂.2.1 :=
  congrArg Turing.Tape.head h

private theorem otm_toTape_action (op : Nat) {t₁ t₂ u₁ : OracleTapeMachine.Tape}
    (h : BinaryMachine.toTape t₁ = BinaryMachine.toTape t₂)
    (ha : BinaryMachine.action op t₁ = some u₁) :
    ∃ u₂, BinaryMachine.action op t₂ = some u₂ ∧ BinaryMachine.toTape u₁ = BinaryMachine.toTape u₂ := by
  unfold BinaryMachine.action at ha ⊢
  split_ifs at ha with h1 h2 h3 h4 h5
  · cases Option.some.inj ha
    exact ⟨BinaryMachine.left t₂, by simp [h1], by
      rw [BinaryMachine.toTape_left, BinaryMachine.toTape_left, h]⟩
  · cases Option.some.inj ha
    exact ⟨BinaryMachine.right t₂, by simp [h2], by
      rw [BinaryMachine.toTape_right, BinaryMachine.toTape_right, h]⟩
  · cases Option.some.inj ha
    exact ⟨BinaryMachine.write none t₂, by simp [h3], by
      rw [BinaryMachine.toTape_write, BinaryMachine.toTape_write, h]⟩
  · cases Option.some.inj ha
    exact ⟨BinaryMachine.write (some false) t₂, by simp [h4], by
      rw [BinaryMachine.toTape_write, BinaryMachine.toTape_write, h]⟩
  · cases Option.some.inj ha
    exact ⟨BinaryMachine.write (some true) t₂, by simp [h5], by
      rw [BinaryMachine.toTape_write, BinaryMachine.toTape_write, h]⟩

private theorem otm_toTape_action_none (op : Nat) {t₁ t₂ : OracleTapeMachine.Tape}
    (ha : BinaryMachine.action op t₁ = none) :
    BinaryMachine.action op t₂ = none := by
  unfold BinaryMachine.action at ha ⊢
  split_ifs at ha with h1 h2 h3 h4 h5
  all_goals simp_all

private theorem otm_run_toTape_congr (p : OracleTapeMachine.Program) (A : Heller86.Oracle) :
    ∀ (t : Nat) (s₁ s₂ : OracleTapeMachine.Config), s₁.1 = s₂.1 →
      BinaryMachine.toTape s₁.2.1 = BinaryMachine.toTape s₂.2.1 →
      BinaryMachine.toTape s₁.2.2 = BinaryMachine.toTape s₂.2.2 →
      let r₁ := OracleTapeMachine.run p A t s₁
      let r₂ := OracleTapeMachine.run p A t s₂
      r₁.1 = r₂.1 ∧
      BinaryMachine.toTape r₁.2.1 = BinaryMachine.toTape r₂.2.1 ∧
      BinaryMachine.toTape r₁.2.2 = BinaryMachine.toTape r₂.2.2 ∧
      OracleFuel.output (OracleTapeMachine.machine p) r₁ =
        OracleFuel.output (OracleTapeMachine.machine p) r₂ := by
  intro t
  induction t with
  | zero =>
      intro s₁ s₂ hq hw hqt; have hheadW := otm_toTape_head hw; have hheadQ := otm_toTape_head hqt
      have hlk : OracleTapeMachine.lookup p s₁ = OracleTapeMachine.lookup p s₂ := by
        simp [OracleTapeMachine.lookup, hq, hheadW, hheadQ]
      have hout : OracleFuel.output (OracleTapeMachine.machine p) s₁ =
          OracleFuel.output (OracleTapeMachine.machine p) s₂ := by
        unfold OracleFuel.output OracleTapeMachine.machine; rw [hlk]
        cases hl : OracleTapeMachine.lookup p s₂ with
        | none => rfl
        | some ins =>
            by_cases h0 : ins.2.2 = 0
            · simp [h0, hheadW]
            · by_cases h11 : ins.2.2 = 11
              · simp [h11]; split_ifs <;> rfl
              · simp only [h0, h11, ↓reduceIte]
                split_ifs with hlt
                · unfold OracleTapeMachine.ordinary
                  split_ifs with hle5
                  · cases ha1 : BinaryMachine.action ins.2.2 s₁.2.1 with
                    | none =>
                        rw [otm_toTape_action_none _ ha1]; rfl
                    | some u₁ =>
                        obtain ⟨u₂, ha2, _⟩ := otm_toTape_action _ hw ha1; simp [ha2]
                  · cases ha1 : BinaryMachine.action (ins.2.2 - 5) s₁.2.2 with
                    | none =>
                        rw [otm_toTape_action_none _ ha1]; rfl
                    | some u₁ =>
                        obtain ⟨u₂, ha2, _⟩ := otm_toTape_action _ hqt ha1; simp [ha2]
                · rfl
      exact ⟨hq, hw, hqt, hout⟩
  | succ t ih =>
      intro s₁ s₂ hq hw hqt; have hheadW := otm_toTape_head hw; have hheadQ := otm_toTape_head hqt
      have hlk : OracleTapeMachine.lookup p s₁ = OracleTapeMachine.lookup p s₂ := by
        simp [OracleTapeMachine.lookup, hq, hheadW, hheadQ]
      cases hl : OracleTapeMachine.lookup p s₁ with
      | none =>
          have hm1 : OracleTapeMachine.machine p s₁ = .halt none := by simp [OracleTapeMachine.machine, hl]
          have hm2 : OracleTapeMachine.machine p s₂ = .halt none := by
            rw [hlk] at hl; simp [OracleTapeMachine.machine, hl]
          simp [OracleTapeMachine.run, hm1, hm2, OracleFuel.output, hq, hw, hqt]
      | some ins =>
          have hl2 : OracleTapeMachine.lookup p s₂ = some ins := hlk.symm.trans hl
          by_cases h0 : ins.2.2 = 0
          · have hm1 : OracleTapeMachine.machine p s₁ = .halt s₁.2.1.2.1 := by
              simp [OracleTapeMachine.machine, hl, h0]
            have hm2 : OracleTapeMachine.machine p s₂ = .halt s₂.2.1.2.1 := by
              simp [OracleTapeMachine.machine, hl2, h0]
            simp [OracleTapeMachine.run, hm1, hm2, OracleFuel.output, hq, hw, hqt, hheadW]
          · by_cases h11 : ins.2.2 = 11
            · by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length
              · have hqw := otm_queryWord_of_toTape hqt
                have hm1 : OracleTapeMachine.machine p s₁ = .query (OracleTapeMachine.queryWord s₁.2.2)
                      (fun b => (if b then ins.2.1 else ins.1, s₁.2)) := by
                  simp [OracleTapeMachine.machine, hl, h11, hv]
                have hm2 : OracleTapeMachine.machine p s₂ = .query (OracleTapeMachine.queryWord s₂.2.2)
                      (fun b => (if b then ins.2.1 else ins.1, s₂.2)) := by
                  simp [OracleTapeMachine.machine, hl2, h11, hv]
                simp only [OracleTapeMachine.run, hm1, hm2, hqw]
                exact ih _ _ (by cases A (OracleTapeMachine.queryWord s₂.2.2) <;> rfl) hw hqt
              · have hm1 : OracleTapeMachine.machine p s₁ = .halt none := by
                  simp [OracleTapeMachine.machine, hl, h11, hv]
                have hm2 : OracleTapeMachine.machine p s₂ = .halt none := by
                  simp [OracleTapeMachine.machine, hl2, h11, hv]
                simp [OracleTapeMachine.run, hm1, hm2, OracleFuel.output, hq, hw, hqt]
            · by_cases hlt : ins.1 < p.length
              · have hm_branch : ∀ s u, OracleTapeMachine.lookup p s = some ins →
                    OracleTapeMachine.ordinary ins.2.2 s.2 = u →
                    OracleTapeMachine.machine p s = match u with
                      | none => .halt none
                      | some tp => .step (ins.1, tp) := by
                  intro s u hsl hu; subst hu
                  cases hord : OracleTapeMachine.ordinary ins.2.2 s.2 <;>
                    simp [OracleTapeMachine.machine, hsl, h0, h11, hlt, hord]
                unfold OracleTapeMachine.ordinary at *
                by_cases hle5 : ins.2.2 ≤ 5
                · cases ha1 : BinaryMachine.action ins.2.2 s₁.2.1 with
                  | none =>
                      have ha2 := otm_toTape_action_none (t₂ := s₂.2.1) _ ha1
                      have hm1 := hm_branch s₁ none hl (by simp [hle5, ha1])
                      have hm2 := hm_branch s₂ none hl2 (by simp [hle5, ha2])
                      simp [OracleTapeMachine.run, hm1, hm2, OracleFuel.output, hq, hw, hqt]
                  | some u₁ =>
                      obtain ⟨u₂, ha2, htu⟩ := otm_toTape_action _ hw ha1
                      have hm1 := hm_branch s₁ (some (u₁, s₁.2.2)) hl (by simp [hle5, ha1])
                      have hm2 := hm_branch s₂ (some (u₂, s₂.2.2)) hl2 (by simp [hle5, ha2])
                      simp only [OracleTapeMachine.run, hm1, hm2]; exact ih _ _ rfl htu hqt
                · cases ha1 : BinaryMachine.action (ins.2.2 - 5) s₁.2.2 with
                  | none =>
                      have ha2 := otm_toTape_action_none (t₂ := s₂.2.2) _ ha1
                      have hm1 := hm_branch s₁ none hl (by simp [hle5, ha1])
                      have hm2 := hm_branch s₂ none hl2 (by simp [hle5, ha2])
                      simp [OracleTapeMachine.run, hm1, hm2, OracleFuel.output, hq, hw, hqt]
                  | some u₁ =>
                      obtain ⟨u₂, ha2, htu⟩ := otm_toTape_action _ hqt ha1
                      have hm1 := hm_branch s₁ (some (s₁.2.1, u₁)) hl (by simp [hle5, ha1])
                      have hm2 := hm_branch s₂ (some (s₂.2.1, u₂)) hl2 (by simp [hle5, ha2])
                      simp only [OracleTapeMachine.run, hm1, hm2]; exact ih _ _ rfl hw htu
              · have hm1 : OracleTapeMachine.machine p s₁ = .halt none := by
                  simp [OracleTapeMachine.machine, hl, h0, h11, hlt]
                have hm2 : OracleTapeMachine.machine p s₂ = .halt none := by
                  simp [OracleTapeMachine.machine, hl2, h0, h11, hlt]
                simp [OracleTapeMachine.run, hm1, hm2, OracleFuel.output, hq, hw, hqt]

private def otmNegateCell (haltState idx : Nat) (row : List OracleTapeMachine.Instruction) :
    OracleTapeMachine.Instruction :=
  match row[idx]? with
  | none => (0, 0, 99)
  | some ins =>
      if ins.2.2 = 0 then if idx < 3 then ins else if idx < 6 then (haltState, 0, 5) else (haltState, 0, 4)
      else ins

private def otmNegateRow (haltState : Nat) (row : List OracleTapeMachine.Instruction) :
    List OracleTapeMachine.Instruction :=
  [otmNegateCell haltState 0 row, otmNegateCell haltState 1 row, otmNegateCell haltState 2 row,
   otmNegateCell haltState 3 row, otmNegateCell haltState 4 row, otmNegateCell haltState 5 row,
   otmNegateCell haltState 6 row, otmNegateCell haltState 7 row, otmNegateCell haltState 8 row]

/-- Complement an `OracleTapeMachine.Program` by flipping `some false ↔ some true` at every
halting cell (`op = 0`) and halting at one extra row `p.length`. -/
def otmNegate (p : OracleTapeMachine.Program) : OracleTapeMachine.Program :=
  p.map (otmNegateRow p.length) ++ [List.replicate 9 (0, 0, 0)]

private theorem otmNegate_length (p : OracleTapeMachine.Program) :
    (otmNegate p).length = p.length + 1 := by
  simp [otmNegate]

private theorem otmNegateRow_getElem? (haltState : Nat) (row : List OracleTapeMachine.Instruction)
    {idx : Nat} (hidx : idx < 9) :
    let negRow := otmNegateRow haltState row
    negRow[idx]? = some (otmNegateCell haltState idx row) := by
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

private theorem otmNegate_halt_at_pLen (p : OracleTapeMachine.Program) (b' : Bool)
    (w qT : OracleTapeMachine.Tape) :
    OracleTapeMachine.machine (otmNegate p) (p.length, (BinaryMachine.write (some (!b')) w, qT)) =
      .halt (some (!b')) := by
  unfold OracleTapeMachine.machine OracleTapeMachine.lookup otmNegate
  have hlen : (p.map (otmNegateRow p.length)).length ≤ p.length := by simp
  rw [List.getElem?_append_right hlen, List.length_map, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.bind_some]
  cases b' <;> cases hq : qT.2.1 with
  | none => rfl
  | some c => cases c <;> rfl

private theorem otmNegate_lookup (p : OracleTapeMachine.Program) (s : OracleTapeMachine.Config)
    (hs : s.1 < p.length) :
    OracleTapeMachine.lookup (otmNegate p) s =
      match OracleTapeMachine.lookup p s with
      | none => some (0, 0, 99)
      | some ins =>
          if ins.2.2 = 0 then
            match s.2.1.2.1 with
            | none => some ins
            | some false => some (p.length, 0, 5)
            | some true => some (p.length, 0, 4)
          else some ins := by
  unfold OracleTapeMachine.lookup otmNegate; rw [List.getElem?_append_left (by simp [hs]), List.getElem?_map]
  cases hp : p[s.1]? with
  | none =>
      have := List.getElem?_eq_none_iff.mp hp; omega
  | some row =>
      simp only [Option.map_some, Option.bind_some]
      set idx := 3 * Encodable.encode s.2.1.2.1 + Encodable.encode s.2.2.2.1
      have hq : Encodable.encode s.2.2.2.1 < 3 := by
        cases hqH : s.2.2.2.1 with
        | none => decide
        | some b => cases b <;> decide
      have hidx : idx < 9 := by
        dsimp only [idx]
        cases hw : s.2.1.2.1 with
        | none =>
            have he0 : Encodable.encode (none : BinaryMachine.Symbol) = 0 := by decide
            rw [he0]; omega
        | some b =>
            cases b with
            | false =>
                have he1 : Encodable.encode (some false : BinaryMachine.Symbol) = 1 := by decide
                rw [he1]; omega
            | true =>
                have he2 : Encodable.encode (some true : BinaryMachine.Symbol) = 2 := by decide
                rw [he2]; omega
      have he := otmNegateRow_getElem? p.length row hidx; dsimp only at he; rw [he]; simp only [otmNegateCell]
      cases hcell : row[idx]? with
      | none => rfl
      | some ins =>
          simp only
          by_cases h0 : ins.2.2 = 0
          · simp only [h0, ↓reduceIte]
            cases hw : s.2.1.2.1 with
            | none =>
                have he0 : Encodable.encode (none : BinaryMachine.Symbol) = 0 := by decide
                have hlt : idx < 3 := by dsimp [idx]; rw [hw, he0]; omega
                simp [hlt]
            | some b =>
                cases b with
                | false =>
                    have he1 : Encodable.encode (some false : BinaryMachine.Symbol) = 1 := by decide
                    have hge : ¬ idx < 3 := by dsimp [idx]; rw [hw, he1]; omega
                    have hlt : idx < 6 := by dsimp [idx]; rw [hw, he1]; omega
                    simp [hge, hlt]
                | true =>
                    have he2 : Encodable.encode (some true : BinaryMachine.Symbol) = 2 := by decide
                    have hge3 : ¬ idx < 3 := by dsimp [idx]; rw [hw, he2]; omega
                    have hge6 : ¬ idx < 6 := by dsimp [idx]; rw [hw, he2]; omega
                    simp [hge3, hge6]
          · simp [h0]

private theorem otmNegate_halt_some_spec {p : OracleTapeMachine.Program}
    {s : OracleTapeMachine.Config} {b' : Bool}
    (hm : OracleTapeMachine.machine p s = .halt (some b')) :
    s.2.1.2.1 = some b' ∧
    s.1 < p.length ∧
    OracleTapeMachine.machine (otmNegate p) s =
      .step (p.length, (BinaryMachine.write (some (!b')) s.2.1, s.2.2)) := by
  unfold OracleTapeMachine.machine at hm
  cases hl : OracleTapeMachine.lookup p s with
  | none => simp [hl] at hm
  | some ins =>
      simp only [hl] at hm
      by_cases h0 : ins.2.2 = 0
      · simp only [h0, ↓reduceIte, OracleFuel.Instruction.halt.injEq] at hm
        have hs_lt : s.1 < p.length := by
          unfold OracleTapeMachine.lookup at hl
          cases hp : p[s.1]? with
          | none => simp [hp] at hl
          | some _ => exact (List.getElem?_eq_some_iff.mp hp).1
        have hlk := otmNegate_lookup p s hs_lt; rw [hl] at hlk; dsimp only at hlk
        rw [h0, hm] at hlk; refine ⟨hm, hs_lt, ?_⟩; unfold OracleTapeMachine.machine; rw [hlk]
        cases b' <;> simp [otmNegate_length, OracleTapeMachine.ordinary, BinaryMachine.action]
      · by_cases h11 : ins.2.2 = 11
        · by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length <;> simp [h11, hv] at hm
        · by_cases hlt : ins.1 < p.length
          · simp only [h0, h11, hlt, ↓reduceIte] at hm
            cases hord : OracleTapeMachine.ordinary ins.2.2 s.2 <;> simp [hord] at hm
          · simp [h0, h11, hlt] at hm

/-- If `p` halts with `some b` within `fuel` steps, `otmNegate p` halts with `some (!b)` within
`fuel + 1` steps. -/
theorem evaluate_otmNegate_of_some (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    (xs : Word) (fuel : Nat) (b : Bool)
    (hev : OracleTapeMachine.evaluate p A xs fuel = some b) :
    OracleTapeMachine.evaluate (otmNegate p) A xs (fuel + 1) = some (!b) := by
  have hgen : ∀ (t : Nat) (s : OracleTapeMachine.Config), s.1 ≤ p.length →
      (∃ b', OracleFuel.output (OracleTapeMachine.machine p) (OracleTapeMachine.run p A t s) = some b' ∧ b' = b) →
      OracleFuel.output (OracleTapeMachine.machine (otmNegate p))
        (OracleTapeMachine.run (otmNegate p) A (t + 1) s) = some (!b) := by
    intro t
    induction t with
    | zero =>
        intro s _ ⟨b', hb', hbeq⟩; subst hbeq; simp only [OracleTapeMachine.run, OracleFuel.output] at hb'
        cases hm : OracleTapeMachine.machine p s with
        | step _ => simp [hm] at hb'
        | query _ _ => simp [hm] at hb'
        | halt out =>
            rw [hm] at hb'; subst hb'; have hspec := otmNegate_halt_some_spec hm
            have hm_halt := otmNegate_halt_at_pLen p b' s.2.1 s.2.2
            simp only [OracleTapeMachine.run, hspec.2.2, OracleFuel.output, hm_halt]
    | succ t ih =>
        intro s _ ⟨b', hb', hbeq⟩; subst hbeq
        cases hm : OracleTapeMachine.machine p s with
        | halt out =>
            simp only [OracleTapeMachine.run, hm, OracleFuel.output] at hb'; subst hb'
            have hspec := otmNegate_halt_some_spec hm; have hm_halt := otmNegate_halt_at_pLen p b' s.2.1 s.2.2
            simp only [OracleTapeMachine.run, hspec.2.2, OracleFuel.output, hm_halt]
        | step d =>
            have hs_lt : s.1 < p.length := by
              unfold OracleTapeMachine.machine at hm
              cases hl : OracleTapeMachine.lookup p s with
              | none => simp [hl] at hm
              | some _ =>
                  unfold OracleTapeMachine.lookup at hl
                  cases hp : p[s.1]? with
                  | none => simp [hp] at hl
                  | some _ => exact (List.getElem?_eq_some_iff.mp hp).1
            have hd_lt : d.1 < p.length := by
              have hfc := OracleTapeMachine.machine_finite_control p s; simpa [hm] using hfc
            have hm_neg : OracleTapeMachine.machine (otmNegate p) s = .step d := by
              have hlk := otmNegate_lookup p s hs_lt; unfold OracleTapeMachine.machine at hm ⊢
              cases hl : OracleTapeMachine.lookup p s with
              | none => simp [hl] at hm
              | some ins =>
                  rw [hl] at hlk; dsimp only at hlk; simp only [hl] at hm
                  by_cases h0 : ins.2.2 = 0
                  · simp [h0] at hm
                  · by_cases h11 : ins.2.2 = 11
                    · by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length <;> simp [h11, hv] at hm
                    · by_cases hlt : ins.1 < p.length
                      · simp only [h0, h11, hlt, ↓reduceIte] at hm ⊢
                        simp only [hlk, h0, ↓reduceIte, h11, otmNegate_length, Nat.lt_succ_of_lt hlt]
                        cases hord : OracleTapeMachine.ordinary ins.2.2 s.2 with
                        | none => simp [hord] at hm
                        | some tp => simp [hord] at hm ⊢; exact hm
                      · simp [h0, h11, hlt] at hm
            simp only [OracleTapeMachine.run, hm] at hb'; simp only [OracleTapeMachine.run, hm_neg]
            exact ih d (Nat.le_of_lt hd_lt) ⟨b', hb', rfl⟩
        | query q next =>
            have hs_lt : s.1 < p.length := by
              unfold OracleTapeMachine.machine at hm
              cases hl : OracleTapeMachine.lookup p s with
              | none => simp [hl] at hm
              | some _ =>
                  unfold OracleTapeMachine.lookup at hl
                  cases hp : p[s.1]? with
                  | none => simp [hp] at hl
                  | some _ => exact (List.getElem?_eq_some_iff.mp hp).1
            have hnext_lt : (next (A q)).1 < p.length := by
              have hfc := OracleTapeMachine.machine_finite_control p s; simp only [hm] at hfc; exact hfc (A q)
            have hm_neg : OracleTapeMachine.machine (otmNegate p) s = .query q next := by
              have hlk := otmNegate_lookup p s hs_lt; unfold OracleTapeMachine.machine at hm ⊢
              cases hl : OracleTapeMachine.lookup p s with
              | none => simp [hl] at hm
              | some ins =>
                  rw [hl] at hlk; dsimp only at hlk; simp only [hl] at hm
                  by_cases h0 : ins.2.2 = 0
                  · simp [h0] at hm
                  · by_cases h11 : ins.2.2 = 11
                    · by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length
                      · simp [h11, hv] at hm
                        simp [h11, hlk, otmNegate_length, Nat.lt_succ_of_lt hv.1, Nat.lt_succ_of_lt hv.2, hm.1, hm.2]
                      · simp [h11, hv] at hm
                    · by_cases hlt : ins.1 < p.length
                      · simp only [h0, h11, hlt, ↓reduceIte] at hm
                        cases hord : OracleTapeMachine.ordinary ins.2.2 s.2 <;> simp [hord] at hm
                      · simp [h0, h11, hlt] at hm
            simp only [OracleTapeMachine.run, hm] at hb'; simp only [OracleTapeMachine.run, hm_neg]
            exact ih (next (A q)) (Nat.le_of_lt hnext_lt) ⟨b', hb', rfl⟩
  exact hgen fuel (OracleTapeMachine.initial xs) (Nat.zero_le _) ⟨b, hev, rfl⟩

private def otmTapeOpW (op : Nat) (tW : Word) : Word :=
  if op = 1 then leftTapeW tW
  else if op = 2 then rightTapeW tW
  else if op = 3 then writeTapeW none tW
  else if op = 4 then writeTapeW (some false) tW
  else if op = 5 then writeTapeW (some true) tW
  else tW

private theorem core_otmTapeOpW (op : Nat) : CorePolyTimeFn (otmTapeOpW op) :=
  match op with
  | 1 => core_leftTapeW.of_eq fun _ => rfl
  | 2 => core_rightTapeW.of_eq fun _ => rfl
  | 3 => (core_writeTapeW none).of_eq fun _ => rfl
  | 4 => (core_writeTapeW (some false)).of_eq fun _ => rfl
  | 5 => (core_writeTapeW (some true)).of_eq fun _ => rfl
  | 0 => core_id.of_eq fun _ => rfl
  | _ + 6 => core_id.of_eq fun _ => rfl

private theorem core_otmApplyInstrW_local (progLen : Nat) (ins : OracleTapeMachine.Instruction)
    {O : Word → Word → Bool}
    (hO : CorePolyTimeFn (fun z => [O (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z => otmApplyInstrW progLen ins O (fstWord z) (sndWord z)) := by
  have htapes := core_snd_of core_snd; have hw := core_fst_of htapes; have hq := core_snd_of htapes
  by_cases h0 : ins.2.2 = 0
  · exact core_snd.of_eq fun z => by simp [otmApplyInstrW, h0]
  · by_cases h11 : ins.2.2 = 11
    · by_cases hv : ins.1 < progLen ∧ ins.2.1 < progLen
      · have hqhr := core_append (core_fst_of (core_snd_of hq)) (core_snd_of (core_snd_of hq))
        have hqword := core_comp core_extractTapeWord hqhr
        have hans : CorePolyTimeFn (fun z =>
            [O (fstWord z) (extractTapeWordW (sndWord (sndWord (sndWord z))))]) :=
          (core_comp hO (core_pair core_fst hqword)).of_eq fun z => by simp [extractTapeWordW, List.foldl_append]
        exact (core_pair (core_iteBool hans (core_const (List.replicate ins.2.1 true))
            (core_const (List.replicate ins.1 true)))
          htapes).of_eq fun z => by
            simp only [otmApplyInstrW, h11, hv, and_self, ↓reduceIte]
            cases O (fstWord z) (extractTapeWordW (sndWord (sndWord (sndWord z)))) <;> rfl
      · exact core_snd.of_eq fun z => by simp [otmApplyInstrW, h11, hv]
    · by_cases hlt : ins.1 < progLen
      · by_cases hwop : 1 ≤ ins.2.2 ∧ ins.2.2 ≤ 5
        · exact (core_pair (core_const (List.replicate ins.1 true))
            (core_pair (core_comp (core_otmTapeOpW ins.2.2) hw) hq)).of_eq fun _ => by
              have hle : ins.2.2 = 1 ∨ ins.2.2 = 2 ∨ ins.2.2 = 3 ∨ ins.2.2 = 4 ∨
                  ins.2.2 = 5 := by omega
              rcases hle with h | h | h | h | h <;>
                simp [otmApplyInstrW, otmTapeOpW, hlt, h]
        · by_cases hqop : 6 ≤ ins.2.2 ∧ ins.2.2 ≤ 10
          · exact (core_pair (core_const (List.replicate ins.1 true))
              (core_pair hw (core_comp (core_otmTapeOpW (ins.2.2 - 5)) hq))).of_eq fun _ => by
                have hle : ins.2.2 = 6 ∨ ins.2.2 = 7 ∨ ins.2.2 = 8 ∨ ins.2.2 = 9 ∨
                    ins.2.2 = 10 := by omega
                rcases hle with h | h | h | h | h <;>
                  simp [otmApplyInstrW, otmTapeOpW, hlt, h]
          · exact core_snd.of_eq fun _ => by
              have hne : ins.2.2 ≠ 1 ∧ ins.2.2 ≠ 2 ∧ ins.2.2 ≠ 3 ∧ ins.2.2 ≠ 4 ∧ ins.2.2 ≠ 5 ∧
                  ins.2.2 ≠ 6 ∧ ins.2.2 ≠ 7 ∧ ins.2.2 ≠ 8 ∧ ins.2.2 ≠ 9 ∧
                  ins.2.2 ≠ 10 := by omega
              simp [otmApplyInstrW, h0, h11, hlt, hne]
      · exact core_snd.of_eq fun z => by simp [otmApplyInstrW, h0, h11, hlt]

/-- Encoded single step of `OracleTapeMachine` lies in `CorePolyTimeFn`. -/
theorem core_otmStepW_local (prog : OracleTapeMachine.Program) {O : Word → Word → Bool}
    (hO : CorePolyTimeFn (fun z => [O (fstWord z) (sndWord z)])) :
    CorePolyTimeFn (fun z => otmStepW prog O (fstWord z) (sndWord z)) := by
  have hdisp : ∀ row : List OracleTapeMachine.Instruction,
      CorePolyTimeFn (fun z => otmDispatchRowW prog.length row O (fstWord z) (sndWord z)) := by
    intro row; have htapes := core_snd_of core_snd; have hwH := core_fst_of (core_snd_of (core_fst_of htapes))
    have hqH := core_fst_of (core_snd_of (core_snd_of htapes))
    have hc : ∀ idx : Nat, CorePolyTimeFn (fun z =>
        match row[idx]? with
        | none => sndWord z | some ins => otmApplyInstrW prog.length ins O (fstWord z) (sndWord z)) :=
      fun idx => match h : row[idx]? with
        | none => core_snd
        | some ins => core_otmApplyInstrW_local prog.length ins hO
    let br (i0 i1 i2 : Nat) :=
      core_iteBool (core_eq hqH (core_const (encSym none))) (hc i0)
        (core_iteBool (core_eq hqH (core_const (encSym (some false)))) (hc i1)
          (core_iteBool (core_eq hqH (core_const (encSym (some true)))) (hc i2) core_snd))
    exact (core_iteBool (core_eq hwH (core_const (encSym none))) (br 0 1 2)
      (core_iteBool (core_eq hwH (core_const (encSym (some false)))) (br 3 4 5)
        (core_iteBool (core_eq hwH (core_const (encSym (some true)))) (br 6 7 8) core_snd))).of_eq fun _ => rfl
  have haux : ∀ (base : Nat) (rows : List (List OracleTapeMachine.Instruction)),
      CorePolyTimeFn (fun z => otmStepRowsW prog.length base rows O (fstWord z) (sndWord z)) := by
    intro base rows; induction rows generalizing base with
    | nil => exact core_snd
    | cons r rs ih =>
        exact (core_iteBool (core_eq (core_fst_of core_snd) (core_const (List.replicate base true)))
          (hdisp r) (ih (base + 1))).of_eq fun _ => rfl
  exact haux 0 prog

private def otmPredRowW (onlyTrue : Bool) (cell : OracleTapeMachine.Instruction → Bool)
    (row : List OracleTapeMachine.Instruction) (cfgW : Word) : Bool :=
  let tapesW := sndWord cfgW
  let wHead := fstWord (sndWord (fstWord tapesW))
  let qHead := fstWord (sndWord (sndWord tapesW))
  let chk (idx : Nat) : Bool :=
    match row[idx]? with | some ins => cell ins | none => false
  let br (i0 i1 i2 : Nat) : Bool :=
    if qHead == encSym none then chk i0
    else if qHead == encSym (some false) then chk i1
    else if qHead == encSym (some true) then chk i2 else false
  if onlyTrue then if wHead == encSym (some true) then br 6 7 8 else false
  else if wHead == encSym none then br 0 1 2
  else if wHead == encSym (some false) then br 3 4 5
  else if wHead == encSym (some true) then br 6 7 8 else false

private def otmPredRowsW (onlyTrue : Bool) (cell : OracleTapeMachine.Instruction → Bool) :
    Nat → List (List OracleTapeMachine.Instruction) → Word → Bool
  | _, [], _ => false
  | q, row :: rows, cfgW =>
      if fstWord cfgW == List.replicate q true then otmPredRowW onlyTrue cell row cfgW
      else otmPredRowsW onlyTrue cell (q + 1) rows cfgW

private theorem core_otmPredRowsW (onlyTrue : Bool) (cell : OracleTapeMachine.Instruction → Bool)
    (prog : OracleTapeMachine.Program) :
    CorePolyTimeFn (fun cfgW => [otmPredRowsW onlyTrue cell 0 prog cfgW]) := by
  have hrow : ∀ row : List OracleTapeMachine.Instruction,
      CorePolyTimeFn (fun cfgW => [otmPredRowW onlyTrue cell row cfgW]) := by
    intro row; have hwH := core_fst_of (core_snd_of (core_fst_of core_snd))
    have hqH := core_fst_of (core_snd_of (core_snd_of core_snd))
    let chk (idx : Nat) : Bool :=
      match row[idx]? with | some ins => cell ins | none => false
    let br (i0 i1 i2 : Nat) : CorePolyTimeFn (fun cfgW =>
        [let qHead := fstWord (sndWord (sndWord (sndWord cfgW)))
         if qHead == encSym none then chk i0
         else if qHead == encSym (some false) then chk i1
         else if qHead == encSym (some true) then chk i2 else false]) :=
      (core_iteBool (core_eq hqH (core_const (encSym none))) (core_const [chk i0])
        (core_iteBool (core_eq hqH (core_const (encSym (some false)))) (core_const [chk i1])
          (core_iteBool (core_eq hqH (core_const (encSym (some true)))) (core_const [chk i2])
            (core_const [false])))).of_eq fun cfgW => by
        dsimp only
        by_cases h0 : (fstWord (sndWord (sndWord (sndWord cfgW))) == encSym none) = true
        · simp [h0]
        · by_cases h1 :
              (fstWord (sndWord (sndWord (sndWord cfgW))) == encSym (some false)) = true
          · simp [h0, h1]
          · by_cases h2 :
                (fstWord (sndWord (sndWord (sndWord cfgW))) == encSym (some true)) = true <;>
              simp [h0, h1, h2]
    by_cases ho : onlyTrue
    · refine (core_iteBool (core_eq hwH (core_const (encSym (some true)))) (br 6 7 8)
        (core_const [false])).of_eq fun cfgW => ?_
      dsimp only [otmPredRowW, chk]; simp only [ho, ite_true]
      cases (fstWord (sndWord (fstWord (sndWord cfgW))) == encSym (some true)) <;> rfl
    · refine (core_iteBool (core_eq hwH (core_const (encSym none))) (br 0 1 2)
        (core_iteBool (core_eq hwH (core_const (encSym (some false)))) (br 3 4 5)
          (core_iteBool (core_eq hwH (core_const (encSym (some true)))) (br 6 7 8)
            (core_const [false])))).of_eq fun cfgW => ?_
      dsimp only [otmPredRowW, chk]; simp only [ho, Bool.false_eq_true, ite_false]
      by_cases hw0 : (fstWord (sndWord (fstWord (sndWord cfgW))) == encSym none) = true
      · simp [hw0]
      · by_cases hw1 : (fstWord (sndWord (fstWord (sndWord cfgW))) == encSym (some false)) = true
        · simp [hw0, hw1]
        · by_cases hw2 :
              (fstWord (sndWord (fstWord (sndWord cfgW))) == encSym (some true)) = true <;>
            simp [hw0, hw1, hw2]
  have haux : ∀ (base : Nat) (rows : List (List OracleTapeMachine.Instruction)),
      CorePolyTimeFn (fun cfgW => [otmPredRowsW onlyTrue cell base rows cfgW]) := by
    intro base rows; induction rows generalizing base with
    | nil => exact core_const [false]
    | cons r rs ih =>
        exact (core_iteBool (core_eq core_fst (core_const (List.replicate base true)))
          (hrow r) (ih (base + 1))).of_eq fun cfgW => by
            dsimp only [otmPredRowsW]; cases (fstWord cfgW == List.replicate base true) <;> rfl
  exact haux 0 prog

/-- Halted-accept predicate on encoded configurations lies in `CorePolyTimeFn`. -/
theorem core_otmHaltedTrueW_local (prog : OracleTapeMachine.Program) :
    CorePolyTimeFn (fun cfgW => [otmHaltedTrueW prog cfgW]) :=
  (core_otmPredRowsW true (fun ins => ins.2.2 == 0) prog).of_eq fun cfgW => by
    suffices h : ∀ (base : Nat) (rows : List (List OracleTapeMachine.Instruction)),
        otmPredRowsW true (fun ins => ins.2.2 == 0) base rows cfgW =
          otmHaltedTrueRowsW base rows cfgW from congrArg (fun b => [b]) (h 0 prog)
    intro base rows; induction rows generalizing base with
    | nil => rfl
    | cons r rs ih =>
        unfold otmPredRowsW otmHaltedTrueRowsW
        split_ifs
        · unfold otmPredRowW otmHaltedTrueRowW; simp only [↓reduceIte]; split_ifs <;> rfl
        · exact ih (base + 1)

/-- Predicate detecting an oracle-query instruction on an encoded configuration. -/
def otmIsQueryW (prog : OracleTapeMachine.Program) (cfgW : Word) : Bool :=
  otmPredRowsW false (fun ins => decide (ins.2.2 = 11 ∧ ins.1 < prog.length ∧ ins.2.1 < prog.length)) 0 prog cfgW

/-- `otmIsQueryW` lies in `CorePolyTimeFn`. -/
theorem core_otmIsQueryW (prog : OracleTapeMachine.Program) :
    CorePolyTimeFn (fun cfgW => [otmIsQueryW prog cfgW]) :=
  core_otmPredRowsW false _ prog

/-- Equivalence between `otmIsQueryW (encOTMCfg c)` and `.query` state of `c`. -/
theorem otmIsQueryW_enc (prog : OracleTapeMachine.Program) (c : OracleTapeMachine.Config) :
    otmIsQueryW prog (encOTMCfg c) =
      match OracleTapeMachine.machine prog c with
      | .query _ _ => true
      | _ => false := by
  let cell (ins : OracleTapeMachine.Instruction) :=
    decide (ins.2.2 = 11 ∧ ins.1 < prog.length ∧ ins.2.1 < prog.length)
  have haux : ∀ (base : Nat) (rows : List (List OracleTapeMachine.Instruction)),
      (∀ i, rows[i]? = prog[base + i]?) → base ≤ c.1 →
      otmPredRowsW false cell base rows (encOTMCfg c) =
        match OracleTapeMachine.machine prog c with | .query _ _ => true | _ => false := by
    intro base rows; induction rows generalizing base with
    | nil =>
        intro hget hle
        have hn : prog[c.1]? = none := by
          have h := hget (c.1 - base); rw [Nat.add_sub_cancel' hle] at h; simpa using h.symm
        simp [otmPredRowsW, OracleTapeMachine.machine, OracleTapeMachine.lookup, hn]
    | cons r rs ih =>
        intro hget hle; unfold otmPredRowsW
        have hfst : fstWord (encOTMCfg c) = List.replicate c.1 true := fstWord_pairWord _ _; rw [hfst]
        by_cases heq : c.1 = base
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte]
          have hr : prog[c.1]? = some r := by simpa using (hget 0).symm
          have hdisp : otmPredRowW false cell r (encOTMCfg c) =
              match r[3 * Encodable.encode c.2.1.2.1 + Encodable.encode c.2.2.2.1]? with
              | some ins => cell ins | none => false := by
            unfold otmPredRowW
            simp only [encOTMCfg, sndWord_pairWord, fstWord_pairWord, encTapeW, Bool.false_eq_true, ↓reduceIte]
            cases c.2.1.2.1 with
            | none => cases c.2.2.2.1 with | none => rfl | some b => cases b <;> rfl
            | some b₁ => cases b₁ <;> cases c.2.2.2.1 with
                | none => rfl | some b₂ => cases b₂ <;> rfl
          rw [hdisp]; unfold OracleTapeMachine.machine OracleTapeMachine.lookup; rw [hr]; simp only [Option.bind_some]
          cases hcell : r[3 * Encodable.encode c.2.1.2.1 + Encodable.encode c.2.2.2.1]? with
          | none => rfl
          | some ins =>
              by_cases h0 : ins.2.2 = 0
              · simp [cell, h0]
              · by_cases h11 : ins.2.2 = 11
                · by_cases hv : ins.1 < prog.length ∧ ins.2.1 < prog.length
                  · simp [cell, h11, hv]
                  · have hcf : cell ins = false := decide_eq_false (by simp [h11, hv])
                    simp [hcf, h11, hv]
                · by_cases hlt : ins.1 < prog.length
                  · simp only [cell, h0, h11, hlt, ↓reduceIte]
                    cases OracleTapeMachine.ordinary ins.2.2 c.2 <;> rfl
                  · simp [cell, h0, h11, hlt]
        · have hne : (List.replicate c.1 true == List.replicate base true) = false := by
            rw [beq_eq_false_iff_ne]; intro he
            have := congrArg List.length he; simp only [List.length_replicate] at this; exact heq this
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih (base + 1) (fun i => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hget (i + 1))
            (by omega)
  exact haux 0 prog (fun _ => by simp) (Nat.zero_le _)

/-- Total non-blank tape cells across left and right stacks. -/
def otmCellTotal (t : BinaryMachine.TapeData) : Nat := t.1.length + t.2.2.length

private theorem otmCellTotal_action {op : Nat} {t u : BinaryMachine.TapeData}
    (h : BinaryMachine.action op t = some u) : otmCellTotal u ≤ otmCellTotal t + 1 := by
  unfold BinaryMachine.action at h; split_ifs at h
  · cases Option.some.inj h; rcases t with ⟨l, hd, r⟩; cases l <;>
      (simp [otmCellTotal, BinaryMachine.left]; try omega)
  · cases Option.some.inj h; rcases t with ⟨l, hd, r⟩; cases r <;>
      (simp [otmCellTotal, BinaryMachine.right]; try omega)
  · cases Option.some.inj h; simp [otmCellTotal, BinaryMachine.write]
  · cases Option.some.inj h; simp [otmCellTotal, BinaryMachine.write]
  · cases Option.some.inj h; simp [otmCellTotal, BinaryMachine.write]

/-- Finite-control and tape-cell growth invariant for `OracleTapeMachine.run`. -/
theorem otm_run_state_and_size_local (prog : OracleTapeMachine.Program) (O : Word → Bool)
    (c : OracleTapeMachine.Config) (hc : c.1 ≤ prog.length) :
    ∀ m : Nat, let d := OracleTapeMachine.run prog O m c
      d.1 ≤ prog.length ∧
      otmCellTotal d.2.1 + otmCellTotal d.2.2 ≤ otmCellTotal c.2.1 + otmCellTotal c.2.2 + m := by
  intro m; induction m generalizing c with
  | zero => exact ⟨hc, Nat.le_refl _⟩
  | succ m ih =>
      dsimp only [OracleTapeMachine.run]; have hfc := OracleTapeMachine.machine_finite_control prog c
      cases hm : OracleTapeMachine.machine prog c with
      | halt _ => exact ⟨hc, Nat.le_add_right _ _⟩
      | step d =>
          simp only [hm] at hfc
          have hsz : otmCellTotal d.2.1 + otmCellTotal d.2.2 ≤
              otmCellTotal c.2.1 + otmCellTotal c.2.2 + 1 := by
            unfold OracleTapeMachine.machine at hm
            cases hl : OracleTapeMachine.lookup prog c with
            | none => simp [hl] at hm
            | some ins =>
                simp only [hl] at hm; split_ifs at hm
                cases hord : OracleTapeMachine.ordinary ins.2.2 c.2 with
                | none => simp [hord] at hm
                | some t' =>
                    simp only [hord] at hm; injection hm with hd; subst hd
                    unfold OracleTapeMachine.ordinary at hord; split_ifs at hord
                    · obtain ⟨u, hu, heq⟩ := Option.map_eq_some_iff.mp hord
                      cases heq; have hact := otmCellTotal_action hu; dsimp only; omega
                    · obtain ⟨u, hu, heq⟩ := Option.map_eq_some_iff.mp hord
                      cases heq; have hact := otmCellTotal_action hu; dsimp only; omega
          have ⟨h1, h2⟩ := ih d (Nat.le_of_lt hfc); dsimp only at h1 h2 ⊢; exact ⟨h1, by omega⟩
      | query q next =>
          simp only [hm] at hfc
          have hsame : (next (O q)).2 = c.2 := by
            unfold OracleTapeMachine.machine at hm
            cases hl : OracleTapeMachine.lookup prog c with
            | none => simp [hl] at hm
            | some ins =>
                simp only [hl] at hm; split_ifs at hm
                · injection hm with _ hnx; subst hnx; rfl
                · cases hord : OracleTapeMachine.ordinary ins.2.2 c.2 <;> simp [hord] at hm
          have ⟨h1, h2⟩ := ih (next (O q)) (Nat.le_of_lt (hfc (O q))); dsimp only at h1 h2 ⊢
          rw [hsame] at h2; exact ⟨h1, by omega⟩

/-- Length upper bound on `encOTMCfg c`. -/
theorem encOTMCfg_length_le_local (c : OracleTapeMachine.Config) :
    (encOTMCfg c).length ≤ 2 * c.1 + 8 * (otmCellTotal c.2.1 + otmCellTotal c.2.2) + 40 := by
  simp only [encOTMCfg, encTapeW, otmCellTotal, pairWord_length, List.length_replicate,
    encSymList_length, encSym_length]; omega

/-- Query word length bound in terms of `otmCellTotal`. -/
theorem otm_queryWord_length_le (t : BinaryMachine.TapeData) :
    (OracleTapeMachine.queryWord t).length ≤ otmCellTotal t + 1 := by
  have hq : ∀ r : List BinaryMachine.Symbol, (OracleTapeMachine.readQuery r).length ≤ r.length := by
    intro r; induction r with
    | nil => rfl
    | cons a rs ih => cases a with
        | none => simp [OracleTapeMachine.readQuery]
        | some b => simp only [OracleTapeMachine.readQuery, List.length_cons]; omega
  have := hq (t.2.1 :: t.2.2); simp only [List.length_cons] at this; exact le_trans this (by simp [otmCellTotal])

/-- Every language in step-charged `ClockedHellerInPA emptyOracle` is decidable in `InBM_P`. -/
theorem clockedHellerInPA_emptyOracle_subset_inBM_P {L : Word → Bool}
    (hL : ClockedHellerInPA Heller86.emptyOracle (fun x => L x = true)) :
    ClockedAlternationCore.InBM_P L := by
  obtain ⟨p, ct, kt, hp⟩ := hL
  let O : Word → Word → Bool := fun _ _ => false
  have hO : CorePolyTimeFn (fun z => [O (fstWord z) (sndWord z)]) := core_const [false]
  let budFn : Word → Word := fun x => List.replicate (otmPolyFuel ct kt x.length) true
  have hbud : CorePolyTimeFn budFn := by
    cases ct with
    | zero => exact (core_const []).of_eq fun x => by simp [budFn, otmPolyFuel]
    | succ ct' =>
        exact (core_polyBudget_of (core_const (List.replicate ct' true))
          (core_consBit_of core_id true) kt).of_eq fun x => by simp [budFn, otmPolyFuel, List.length_cons]
  have hinitOTM : CorePolyTimeFn (fun x => encOTMCfg (OracleTapeMachine.initial x)) :=
    (core_pair (core_const []) (core_pair (core_snd_of (core_comp core_initCfgW core_id))
        (core_const (encTapeW OracleTapeMachine.blank)))).of_eq fun x => by
      simp [encOTMCfg, encTapeW, encCfg, OracleTapeMachine.initial]
  let T (x : Word) := otmPolyFuel ct kt x.length
  let kB := max kt 1; let cB := 2 * p.length + 8 * ct * 2 ^ kt + 16 + 40
  let stepC : Bool → Word → Word → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc
    else pairWord (fstWord acc).tail (otmStepW p O [] (sndWord acc))
  have hstepC : CorePolyTimeFn (fun q =>
      stepC ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_ite (core_isNil_of (core_fst_of (core_fst_of core_snd))) (core_fst_of core_snd)
      (core_pair (core_tailW_of (core_fst_of (core_fst_of core_snd))) (core_comp (core_otmStepW_local p hO)
          (core_pair (core_const []) (core_snd_of (core_fst_of core_snd)))))).of_eq fun q => by
      dsimp only [stepC]
      cases fstWord (fstWord (sndWord q)) <;> rfl
  let cB' := 2 * ct * 2 ^ kt + cB + 4
  let Inv : Word → Word → Prop := fun x acc =>
    ∃ m ≤ T x, acc = pairWord (List.replicate (T x - m) true)
      (encOTMCfg (OracleTapeMachine.run p Heller86.emptyOracle m (OracleTapeMachine.initial x)))
  have hloop := core_loopBits_bounded (stepFn := stepC) hbud (core_pair hbud hinitOTM) hstepC Inv
    cB' kB (fun x => ⟨0, Nat.zero_le _, by simp [budFn, T, OracleTapeMachine.run]⟩)
    (fun x _ acc ⟨m, hm, hacc⟩ => by
      subst hacc; have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
      have h1k : 1 ≤ (x.length + 1) ^ kB := Nat.one_le_pow kB _ hn1
      have hT_le : T x ≤ ct * 2 ^ kt * (x.length + 1) ^ kB := by
        have hb : x.length + 2 ≤ 2 * (x.length + 1) := by omega
        have hp2 := Nat.pow_le_pow_left hb kt
        rw [Nat.mul_pow] at hp2; exact le_trans (Nat.mul_le_mul_left ct hp2) (by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _))))
      have hx_pow : x.length + 1 ≤ (x.length + 1) ^ kB := Nat.le_self_pow (by omega) _
      have hinit_sz : otmCellTotal (OracleTapeMachine.initial x).2.1 +
          otmCellTotal (OracleTapeMachine.initial x).2.2 ≤ x.length := by
        simp only [OracleTapeMachine.initial, OracleTapeMachine.blank, BinaryMachine.initial,
          otmCellTotal, List.length_nil, Nat.zero_add, Nat.add_zero]
        cases x <;> simp
      have hrun_sz := otm_run_state_and_size_local p Heller86.emptyOracle
        (OracleTapeMachine.initial x) (Nat.zero_le _) m
      have hcfg_len := encOTMCfg_length_le_local
        (OracleTapeMachine.run p Heller86.emptyOracle m (OracleTapeMachine.initial x))
      constructor
      · simp only [pairWord_length, List.length_replicate]
        have hlen_le : (encOTMCfg (OracleTapeMachine.run p Heller86.emptyOracle m
            (OracleTapeMachine.initial x))).length ≤ cB * (x.length + 1) ^ kB := by
          dsimp only [cB]
          have h1 : 2 * p.length ≤ (2 * p.length) * (x.length + 1) ^ kB := Nat.le_mul_of_pos_right _ h1k
          have h2 : 8 * m ≤ (8 * ct * 2 ^ kt) * (x.length + 1) ^ kB := by
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 8 (le_trans hm hT_le)
          have h3 : 8 * x.length ≤ 16 * (x.length + 1) ^ kB := by omega
          have h4 : 40 ≤ 40 * (x.length + 1) ^ kB := Nat.le_mul_of_pos_right _ h1k; simp only [Nat.add_mul]; omega
        have h2T : 2 * (T x - m) ≤ (2 * ct * 2 ^ kt) * (x.length + 1) ^ kB := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (le_trans (Nat.sub_le (T x) m) hT_le)
        have h4k : 1 ≤ 4 * (x.length + 1) ^ kB := by omega
        dsimp only [cB']; simp only [Nat.add_mul]; omega
      · cases hsub : T x - m with
        | zero => refine ⟨m, hm, ?_⟩; simp [stepC, hsub]
        | succ d' =>
            refine ⟨m + 1, by omega, ?_⟩
            have hOeq : O [] = Heller86.emptyOracle := rfl
            simp only [stepC, fstWord_pairWord, sndWord_pairWord, List.replicate_succ,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
              otmStepW_enc, hOeq, show T x - (m + 1) = d' by omega]
            rw [← otm_run_add])
  have hfold : ∀ (x : Word) (k m : Nat), (List.replicate k true).foldl (fun a b => stepC b a x)
        (pairWord (List.replicate k true)
          (encOTMCfg (OracleTapeMachine.run p Heller86.emptyOracle m (OracleTapeMachine.initial x)))) =
      pairWord [] (encOTMCfg (OracleTapeMachine.run p Heller86.emptyOracle (m + k)
        (OracleTapeMachine.initial x))) := by
    intro x k; induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        have hst : stepC true (pairWord (true :: List.replicate k true)
            (encOTMCfg (OracleTapeMachine.run p Heller86.emptyOracle m (OracleTapeMachine.initial x))))
            x = pairWord (List.replicate k true) (encOTMCfg (OracleTapeMachine.run p
              Heller86.emptyOracle (m + 1) (OracleTapeMachine.initial x))) := by
          have hOeq : O [] = Heller86.emptyOracle := rfl
          simp only [stepC, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, otmStepW_enc, hOeq]
          rw [← otm_run_add]
        simpa [List.foldl_cons, List.replicate_succ, ih (m + 1), Nat.add_assoc, Nat.add_comm 1 k] using
          congrArg (fun acc => (List.replicate k true).foldl (fun a b => stepC b a x) acc) hst
  have hCore : CorePolyTimeFn (fun x => [L x]) :=
    (core_comp (core_otmHaltedTrueW_local p) (core_snd_of hloop)).of_eq fun x => by
      have hf := hfold x (T x) 0; simp only [Nat.zero_add, OracleTapeMachine.run] at hf
      change [otmHaltedTrueW p (sndWord ((budFn x).foldl (fun a b => stepC b a x)
        (pairWord (budFn x) (encOTMCfg (OracleTapeMachine.initial x)))))] = [L x]
      rw [show budFn x = List.replicate (T x) true from rfl, hf, sndWord_pairWord, otmHaltedTrueW_enc]
      obtain ⟨b, hb, hiff⟩ := hp x
      change [OracleTapeMachine.evaluate p Heller86.emptyOracle x (T x) == some true] = [L x]; rw [hb]
      cases b with
      | false =>
          have hLf : L x = false := Bool.eq_false_iff.mpr fun h => by have := hiff.mpr h; cases this
          simp [hLf]
      | true =>
          have hLt : L x = true := hiff.mp rfl; simp [hLt]
  exact bmPolyTimeFn_bool_to_inBM_P ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hCore)

/-- Step-charged `P^A ⊆ EXP^A` inclusion for every oracle `A`. -/
theorem clockedHellerInPA_subset_inEXPA (A : Heller86.Oracle) (L : Word → Prop)
    (h : ClockedHellerInPA A L) : ClockedHellerInEXPA A L := by
  obtain ⟨p, ct, kt, hp⟩ := h; refine ⟨p, ct + kt + 2, 1, fun x => ?_⟩; obtain ⟨b, hb, hiff⟩ := hp x
  have hle : otmPolyFuel ct kt x.length ≤ otmExpFuel (ct + kt + 2) 1 x.length := by
    unfold otmPolyFuel otmExpFuel; have hct : ct ≤ 2 ^ ct := Nat.lt_two_pow_self.le
    have hpow : (x.length + 2) ^ kt ≤ 2 ^ (kt * (x.length + 2)) := by
      have h1 : x.length + 2 ≤ 2 ^ (x.length + 2) := Nat.lt_two_pow_self.le
      exact (Nat.pow_le_pow_left h1 kt).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm])
    have hexp : ct + kt * (x.length + 2) ≤ (ct + kt + 2) * (x.length + 2) ^ 1 := by
      simp only [Nat.pow_one]
      have h1 : 1 ≤ x.length + 2 := by omega
      nlinarith
    exact (Nat.mul_le_mul hct hpow).trans
      ((le_of_eq (Nat.pow_add 2 _ _).symm).trans (Nat.pow_le_pow_right (by decide) hexp))
  exact ⟨b, otm_evaluate_mono p A x hle hb, hiff⟩

/-- **Strict Empty-Oracle Time Separation (`ClockedHellerInPA emptyOracle ⊊ ClockedHellerInEXPA emptyOracle`):**
every language in `ClockedHellerInPA emptyOracle` lies in `ClockedHellerInEXPA emptyOracle`, while
`diagExpLang` lies in `ClockedHellerInEXPA emptyOracle \ ClockedHellerInPA emptyOracle`. -/
theorem clocked_heller86_p_strictly_subset_exp_emptyOracle :
    (∀ L : Word → Prop, ClockedHellerInPA Heller86.emptyOracle L → ClockedHellerInEXPA Heller86.emptyOracle L) ∧
    ∃ L : Word → Prop, ClockedHellerInEXPA Heller86.emptyOracle L ∧ ¬ ClockedHellerInPA Heller86.emptyOracle L := by
  obtain ⟨Lexp, hExp, hNotP⟩ := ConsFreePrograms.inBM_p_strictly_below_exptime.2
  refine ⟨clockedHellerInPA_subset_inEXPA Heller86.emptyOracle, fun x => Lexp x = true, ?_, ?_⟩
  · obtain ⟨p, c, k, hp⟩ := hExp
    refine ⟨liftBMToOTM p, 2 * c, k, fun x => ?_⟩; refine ⟨Lexp x, ?_, Iff.rfl⟩; rw [evaluate_liftBMToOTM]
    have hle : c * 2 ^ (c * (x.length + 2) ^ k) ≤ otmExpFuel (2 * c) k x.length := by
      unfold otmExpFuel; have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
      have hpow : 1 ≤ (x.length + 2) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hcp : c ≤ c * (x.length + 2) ^ k := Nat.le_mul_of_pos_right c hpow
      have hpow2 : c ≤ 2 ^ (c * (x.length + 2) ^ k) := le_trans hc (Nat.pow_le_pow_right (by decide) hcp)
      have hexp : c * (x.length + 2) ^ k + c * (x.length + 2) ^ k ≤ 2 * c * (x.length + 2) ^ k := by
        rw [Nat.two_mul, Nat.add_mul]
      exact (Nat.mul_le_mul_right _ hpow2).trans
        ((le_of_eq (Nat.pow_add 2 _ _).symm).trans (Nat.pow_le_pow_right (by decide) hexp))
    have hev := hp x; obtain ⟨t, ht, final, hex, ho⟩ := (BinaryMachine.evaluate_spec p x _ _).mp hev
    exact (BinaryMachine.evaluate_spec p x _ _).mpr ⟨t, le_trans ht hle, final, hex, ho⟩
  · intro hPA
    exact hNotP (clockedHellerInPA_emptyOracle_subset_inBM_P hPA)

private theorem exists_not_in_countable_prop_class {𝒞 : (Word → Prop) → Prop}
    (hCount : ∃ enum : Nat → Word → Prop, ∀ L, 𝒞 L → ∃ e, ∀ x, L x ↔ enum e x) :
    ∃ L : Word → Prop, ¬ 𝒞 L := by
  obtain ⟨enum, henum⟩ := hCount; refine ⟨fun x => ¬ enum x.length x, fun hC => ?_⟩; obtain ⟨e, he⟩ := henum _ hC
  have h := he (List.replicate e true); simp only [List.length_replicate] at h
  by_cases hmem : enum e (List.replicate e true)
  · exact h.mpr hmem hmem
  · exact hmem (h.mp hmem)

/-- **Countable Cantor Anti-Collapse Across ALL Nine Clocked Heller86 Classes:**
for EVERY oracle `A : Word → Bool`, each of the nine step-charged classes (`PA`, `NPA`, `CoNPA`,
`Delta2PA`, `Sigma2PA`, `Pi2PA`, `BPPA`, `EXPA`, `NEXPA`) omits an explicit diagonal language. -/
theorem clocked_heller86_all9_cantor_anti_collapse (A : Heller86.Oracle) :
    (∃ L : Word → Prop, ¬ ClockedHellerInPA A L) ∧
    (∃ L : Word → Prop, ¬ ClockedHellerInNPA A L) ∧
    (∃ L : Word → Prop, ¬ ClockedHellerInCoNPA A L) ∧
    (∃ L : Word → Prop, ¬ ClockedHellerInDelta2PA A L) ∧
    (∃ L : Word → Prop, ¬ ClockedHellerInSigma2PA A L) ∧
    (∃ L : Word → Prop, ¬ ClockedHellerInPi2PA A L) ∧
    (∃ L : Word → Prop, ¬ ClockedHellerInBPPA A L) ∧
    (∃ L : Word → Prop, ¬ ClockedHellerInEXPA A L) ∧
    (∃ L : Word → Prop, ¬ ClockedHellerInNEXPA A L) := by
  classical
  have hPA : ∃ L : Word → Prop, ¬ ClockedHellerInPA A L :=
    exists_not_in_countable_prop_class ⟨fun e x => OracleTapeMachine.evaluate
        (OracleTapeMachine.decodeProgram e.unpair.1) A x
        (otmPolyFuel e.unpair.2.unpair.1 e.unpair.2.unpair.2 x.length) = some true,
      fun L ⟨p, ct, kt, hp⟩ => ⟨Nat.pair (Encodable.encode p) (Nat.pair ct kt), fun x => by
        obtain ⟨b, hb, hiff⟩ := hp x; simp only [Nat.unpair_pair, OracleTapeMachine.decodeProgram_encode, hb]
        cases b <;> simpa using hiff.symm⟩⟩
  have hNPA : ∃ L : Word → Prop, ¬ ClockedHellerInNPA A L :=
    exists_not_in_countable_prop_class ⟨fun e x => ∃ w : Word,
        w.length = Heller86.polyBound e.unpair.2.unpair.1 e.unpair.2.unpair.2.unpair.1 x.length ∧
        OracleTapeMachine.evaluate (OracleTapeMachine.decodeProgram e.unpair.1) A (pairWord x w)
          (otmPolyFuel e.unpair.2.unpair.2.unpair.2.unpair.1
            e.unpair.2.unpair.2.unpair.2.unpair.2 x.length) = some true,
      fun L ⟨p, wc, wd, ct, kt, _, hL⟩ => ⟨Nat.pair (Encodable.encode p)
        (Nat.pair wc (Nat.pair wd (Nat.pair ct kt))), fun x => by
        simpa [OracleTapeMachine.decodeProgram_encode] using hL x⟩⟩
  have hCoNPA : ∃ L : Word → Prop, ¬ ClockedHellerInCoNPA A L :=
    exists_not_in_countable_prop_class ⟨fun e x => ∀ w : Word,
        w.length = Heller86.polyBound e.unpair.2.unpair.1 e.unpair.2.unpair.2.unpair.1 x.length →
        OracleTapeMachine.evaluate (OracleTapeMachine.decodeProgram e.unpair.1) A (pairWord x w)
          (otmPolyFuel e.unpair.2.unpair.2.unpair.2.unpair.1
            e.unpair.2.unpair.2.unpair.2.unpair.2 x.length) = some true,
      fun L ⟨p, wc, wd, ct, kt, _, hL⟩ => ⟨Nat.pair (Encodable.encode p)
        (Nat.pair wc (Nat.pair wd (Nat.pair ct kt))), fun x => by
        simpa [OracleTapeMachine.decodeProgram_encode] using hL x⟩⟩
  have hDelta2 : ∃ L : Word → Prop, ¬ ClockedHellerInDelta2PA A L := by
    apply exists_not_in_countable_prop_class
    refine ⟨fun e x => let eB := e.unpair.1; let eP := e.unpair.2
      let B : Heller86.Oracle := fun z => decide (∃ w : Word,
        w.length = Heller86.polyBound eB.unpair.2.unpair.1 eB.unpair.2.unpair.2.unpair.1 z.length ∧
        OracleTapeMachine.evaluate (OracleTapeMachine.decodeProgram eB.unpair.1) A (pairWord z w)
          (otmPolyFuel eB.unpair.2.unpair.2.unpair.2.unpair.1
            eB.unpair.2.unpair.2.unpair.2.unpair.2 z.length) = some true)
      OracleTapeMachine.evaluate (OracleTapeMachine.decodeProgram eP.unpair.1) B x
        (otmPolyFuel eP.unpair.2.unpair.1 eP.unpair.2.unpair.2 x.length) = some true,
      fun L ⟨B, ⟨pB, wc, wd, ctB, ktB, _, hB⟩, ⟨p, ct, kt, hp⟩⟩ => ?_⟩
    refine ⟨Nat.pair (Nat.pair (Encodable.encode pB) (Nat.pair wc (Nat.pair wd (Nat.pair ctB ktB))))
      (Nat.pair (Encodable.encode p) (Nat.pair ct kt)), fun x => ?_⟩
    simp only [Nat.unpair_pair, OracleTapeMachine.decodeProgram_encode]
    have hBeq : (fun z => decide (∃ w : Word, w.length = Heller86.polyBound wc wd z.length ∧
        OracleTapeMachine.evaluate pB A (pairWord z w) (otmPolyFuel ctB ktB z.length) =
          some true)) = B := by
      funext z; by_cases hBz : B z = true
      · simp [hBz, (hB z).mp hBz]
      · simp [Bool.eq_false_iff.mpr hBz, ← hB z]
    rw [hBeq]; obtain ⟨b, hb, hiff⟩ := hp x; rw [hb]; cases b <;> simpa using hiff.symm
  have hSigma2 : ∃ L : Word → Prop, ¬ ClockedHellerInSigma2PA A L :=
    exists_not_in_countable_prop_class ⟨fun e x => let r := e.unpair.2; ∃ y : Word,
        y.length = Heller86.polyBound r.unpair.1 r.unpair.2.unpair.1 x.length ∧ ∀ z : Word,
        z.length = Heller86.polyBound r.unpair.2.unpair.2.unpair.1 r.unpair.2.unpair.2.unpair.2.unpair.1 x.length →
        OracleTapeMachine.evaluate (OracleTapeMachine.decodeProgram e.unpair.1) A
          (pairWord x (y ++ z)) (otmPolyFuel r.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
            r.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 x.length) = some true,
      fun L ⟨p, yc, yd, zc, zd, ct, kt, _, hL⟩ => ⟨Nat.pair (Encodable.encode p)
        (Nat.pair yc (Nat.pair yd (Nat.pair zc (Nat.pair zd (Nat.pair ct kt))))), fun x => by
        simpa [OracleTapeMachine.decodeProgram_encode] using hL x⟩⟩
  have hPi2 : ∃ L : Word → Prop, ¬ ClockedHellerInPi2PA A L :=
    exists_not_in_countable_prop_class ⟨fun e x => let r := e.unpair.2; ∀ y : Word,
        y.length = Heller86.polyBound r.unpair.1 r.unpair.2.unpair.1 x.length → ∃ z : Word,
        z.length = Heller86.polyBound r.unpair.2.unpair.2.unpair.1 r.unpair.2.unpair.2.unpair.2.unpair.1 x.length ∧
        OracleTapeMachine.evaluate (OracleTapeMachine.decodeProgram e.unpair.1) A
          (pairWord x (y ++ z)) (otmPolyFuel r.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
            r.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 x.length) = some true,
      fun L ⟨p, yc, yd, zc, zd, ct, kt, _, hL⟩ => ⟨Nat.pair (Encodable.encode p)
        (Nat.pair yc (Nat.pair yd (Nat.pair zc (Nat.pair zd (Nat.pair ct kt))))), fun x => by
        simpa [OracleTapeMachine.decodeProgram_encode] using hL x⟩⟩
  have hBPP : ∃ L : Word → Prop, ¬ ClockedHellerInBPPA A L :=
    exists_not_in_countable_prop_class ⟨fun e x => let r := e.unpair.2
        (2 : ℚ) / 3 ≤ otmAcceptProb (OracleTapeMachine.decodeProgram e.unpair.1) A x
          (Heller86.polyBound r.unpair.1 r.unpair.2.unpair.1 x.length)
          (otmPolyFuel r.unpair.2.unpair.2.unpair.1 r.unpair.2.unpair.2.unpair.2 x.length),
      fun L ⟨p, rc, rd, ct, kt, _, hYes, hNo⟩ => ⟨Nat.pair (Encodable.encode p)
        (Nat.pair rc (Nat.pair rd (Nat.pair ct kt))), fun x => by
        simp only [Nat.unpair_pair, OracleTapeMachine.decodeProgram_encode]
        exact ⟨hYes x, fun hGe => by_contra fun hn => by have := hNo x hn; linarith⟩⟩⟩
  have hEXP : ∃ L : Word → Prop, ¬ ClockedHellerInEXPA A L :=
    exists_not_in_countable_prop_class ⟨fun e x => OracleTapeMachine.evaluate
        (OracleTapeMachine.decodeProgram e.unpair.1) A x
        (otmExpFuel e.unpair.2.unpair.1 e.unpair.2.unpair.2 x.length) = some true,
      fun L ⟨p, sc, sd, hp⟩ => ⟨Nat.pair (Encodable.encode p) (Nat.pair sc sd), fun x => by
        obtain ⟨b, hb, hiff⟩ := hp x; simp only [Nat.unpair_pair, OracleTapeMachine.decodeProgram_encode, hb]
        cases b <;> simpa using hiff.symm⟩⟩
  have hNEXP : ∃ L : Word → Prop, ¬ ClockedHellerInNEXPA A L :=
    exists_not_in_countable_prop_class ⟨fun e x => ∃ w : Word,
        w.length = 2 ^ Heller86.polyBound e.unpair.2.unpair.1 e.unpair.2.unpair.2.unpair.1 x.length ∧
        OracleTapeMachine.evaluate (OracleTapeMachine.decodeProgram e.unpair.1) A (pairWord x w)
          (otmExpFuel e.unpair.2.unpair.2.unpair.2.unpair.1
            e.unpair.2.unpair.2.unpair.2.unpair.2 x.length) = some true,
      fun L ⟨p, wc, wd, sc, sd, _, hL⟩ => ⟨Nat.pair (Encodable.encode p)
        (Nat.pair wc (Nat.pair wd (Nat.pair sc sd))), fun x => by
        simpa [OracleTapeMachine.decodeProgram_encode] using hL x⟩⟩
  exact ⟨hPA, hNPA, hCoNPA, hDelta2, hSigma2, hPi2, hBPP, hEXP, hNEXP⟩

/-! ### Block B2b: Step-Charged Relativized `OracleTapeMachine` Combinators & Heller (1986) Collapse -/

/-- Lift a fixed relocatable prefix of `BinaryMachine` instruction rows to `OracleTapeMachine`
rows via `liftBMRow`. -/
def liftBMRowsToOTM (rows : List (List BinaryMachine.Instruction)) : OracleTapeMachine.Program := rows.map liftBMRow

private theorem otm_sym_enc_lt3 (a : BinaryMachine.Symbol) : Encodable.encode a < 3 := by
  cases a with | none => decide | some b => cases b <;> decide

private theorem otm_padding_tape (l r : List BinaryMachine.Symbol) (a : BinaryMachine.Symbol)
    (nl nr : Nat) :
    BinaryMachine.toTape (l ++ List.replicate nl none, a, r ++ List.replicate nr none) =
      BinaryMachine.toTape (l, a, r) :=
  congrArg (fun z => z.Tape) (BinaryTapeCongruence.padding 0 l r a nl nr)

private theorem otm_toTape_blanks_eq_blank (nl nr : Nat) :
    BinaryMachine.toTape (List.replicate nl none, none, List.replicate nr none) =
      BinaryMachine.toTape OracleTapeMachine.blank := by
  simpa [OracleTapeMachine.blank] using otm_padding_tape [] [] none nl nr

private theorem otm_step_of_liftBMRow {bmProg : BinaryMachine.Program}
    {otmProg : OracleTapeMachine.Program} {M : Nat}
    (hlen : M < otmProg.length) (hbmLen : bmProg.length ≤ M + 1)
    (hmatch : ∀ q < M, otmProg[q]? = (bmProg[q]?).map liftBMRow)
    {c d : BinaryMachine.Config} (hc : c.1 < M)
    (hstep : BinaryMachine.step bmProg c = some d) (qT : OracleTapeMachine.Tape) :
    OracleTapeMachine.machine otmProg (c.1, (c.2, qT)) = .step (d.1, (d.2, qT)) := by
  unfold BinaryMachine.step BinaryMachine.lookup at hstep
  cases hq : bmProg[c.1]? with
  | none => simp [hq] at hstep
  | some row =>
      simp only [hq, Option.bind_some] at hstep
      cases hins : row[Encodable.encode c.2.2.1]? with
      | none => simp [hins] at hstep
      | some ins =>
          simp only [hins, Option.bind_some] at hstep
          by_cases hltbm : ins.1 < bmProg.length
          · simp only [hltbm, ↓reduceIte] at hstep
            cases ha : BinaryMachine.action ins.2 c.2 with
            | none => simp [ha] at hstep
            | some t' =>
                simp only [ha, Option.map_some, Option.some.injEq] at hstep
                have hop5 : ins.2 ≤ 5 := by unfold BinaryMachine.action at ha; split_ifs at ha <;> omega
                have h0 : ins.2 ≠ 0 := by unfold BinaryMachine.action at ha; split_ifs at ha <;> omega
                have hq1 : ins.1 < otmProg.length := by
                  have hd1 : d.1 = ins.1 := (congrArg Prod.fst hstep).symm; omega
                have hlk : OracleTapeMachine.lookup otmProg (c.1, (c.2, qT)) =
                    some (liftBMInstr ins) := by
                  unfold OracleTapeMachine.lookup; rw [hmatch c.1 hc, hq, Option.map_some, Option.bind_some]
                  unfold liftBMRow
                  cases hw : c.2.2.1 with
                  | none =>
                      have he0 : Encodable.encode (none : BinaryMachine.Symbol) = 0 := by decide
                      rw [hw, he0] at hins
                      cases qT.2.1 with | none => simp [hins] | some b => cases b <;> simp [hins]
                  | some b =>
                      cases b with
                      | false =>
                          have he1 : Encodable.encode (some false : BinaryMachine.Symbol) = 1 := by decide
                          rw [hw, he1] at hins
                          cases qT.2.1 with
                          | none => simp [hins] | some b' => cases b' <;> simp [hins]
                      | true =>
                          have he2 : Encodable.encode (some true : BinaryMachine.Symbol) = 2 := by decide
                          rw [hw, he2] at hins
                          cases qT.2.1 with
                          | none => simp [hins] | some b' => cases b' <;> simp [hins]
                have hne11 : ins.2 ≠ 11 := by omega
                unfold OracleTapeMachine.machine; simp only [hlk, liftBMInstr, hop5, ↓reduceIte, h0, hne11, hq1,
                  OracleTapeMachine.ordinary, ha, Option.map_some]
                exact congrArg (fun p => OracleFuel.Instruction.step (p.1, p.2, qT)) hstep
          · simp [hltbm] at hstep

private theorem otm_run_of_bm_executes {bmProg : BinaryMachine.Program}
    {otmProg : OracleTapeMachine.Program} (A : Heller86.Oracle) {M : Nat}
    (hlen : M < otmProg.length) (hbmLen : bmProg.length ≤ M + 1)
    (hmatch : ∀ q < M, otmProg[q]? = (bmProg[q]?).map liftBMRow)
    (hM_halt : ∀ w : BinaryMachine.TapeData, BinaryMachine.step bmProg (M, w) = none) :
    ∀ {T : Nat} {c : BinaryMachine.Config} {wFin : BinaryMachine.TapeData},
      c.1 < M →
      ClockedSearch.Executes (BinaryMachine.step bmProg) c T (M, wFin) →
      ∀ qT : OracleTapeMachine.Tape, OracleTapeMachine.run otmProg A T (c.1, (c.2, qT)) = (M, (wFin, qT)) := by
  intro T c wFin hc hex qT
  generalize hfin : (M, wFin) = cFin at hex
  induction hex with
  | refl => cases hfin; omega
  | @next a b c' n hab hbc ih =>
      have hst : OracleTapeMachine.machine otmProg (a.1, (a.2, qT)) = .step (b.1, (b.2, qT)) :=
        otm_step_of_liftBMRow hlen hbmLen hmatch hc hab qT
      simp only [OracleTapeMachine.run, hst]
      cases hbc with
      | refl =>
          have hb_eq : b = (M, wFin) := hfin.symm; simp [OracleTapeMachine.run, hb_eq]
      | @next _ d _ m hbd hdc =>
          have hb_lt : b.1 < M := by
            by_contra hge
            have hb_le : b.1 ≤ M := by
              unfold BinaryMachine.step BinaryMachine.lookup at hab
              cases hq : bmProg[a.1]? with
              | none => simp [hq] at hab
              | some row =>
                  simp only [hq, Option.bind_some] at hab
                  cases hins : row[Encodable.encode a.2.2.1]? with
                  | none => simp [hins] at hab
                  | some ins =>
                      simp only [hins, Option.bind_some] at hab
                      by_cases hlt : ins.1 < bmProg.length
                      · simp only [hlt, ↓reduceIte] at hab
                        cases ha : BinaryMachine.action ins.2 a.2 with
                        | none => simp [ha] at hab
                        | some _ =>
                            simp only [ha, Option.map_some, Option.some.injEq] at hab
                            have hb1 : b.1 = ins.1 := (congrArg Prod.fst hab).symm; omega
                      · simp [hlt] at hab
            have hb_eq : b.1 = M := by omega
            have hstepM : BinaryMachine.step bmProg b = none := by
              rcases b with ⟨q, t⟩; dsimp only at hb_eq; subst hb_eq; exact hM_halt t
            rw [hstepM] at hbd
            cases hbd
          exact ih hb_lt hfin

private def otmWhileEpilogue (stepEntry epBase : Nat) : OracleTapeMachine.Program :=
  [ [(epBase + 1, epBase + 1, 4), (epBase + 1, epBase + 1, 4), (epBase + 1, epBase + 1, 4),
     (epBase + 2, epBase + 2, 3), (epBase + 2, epBase + 2, 3), (epBase + 2, epBase + 2, 3),
     (epBase + 1, epBase + 1, 0), (epBase + 1, epBase + 1, 0), (epBase + 1, epBase + 1, 0)],
    List.replicate 9 (0, 0, 0), List.replicate 9 (epBase + 3, epBase + 3, 2),
    List.replicate 9 (epBase + 4, epBase + 4, 2),
    [(epBase + 8, epBase + 8, 6), (epBase + 8, epBase + 8, 6), (epBase + 8, epBase + 8, 6),
     (epBase + 5, epBase + 5, 9), (epBase + 5, epBase + 5, 9), (epBase + 5, epBase + 5, 9),
     (epBase + 5, epBase + 5, 10), (epBase + 5, epBase + 5, 10), (epBase + 5, epBase + 5, 10)],
    List.replicate 9 (epBase + 6, epBase + 6, 3), List.replicate 9 (epBase + 7, epBase + 7, 7),
    List.replicate 9 (epBase + 4, epBase + 4, 2),
    [(epBase + 9, epBase + 9, 7), (epBase + 8, epBase + 8, 6), (epBase + 8, epBase + 8, 6),
     (epBase + 9, epBase + 9, 7), (epBase + 8, epBase + 8, 6), (epBase + 8, epBase + 8, 6),
     (epBase + 9, epBase + 9, 7), (epBase + 8, epBase + 8, 6), (epBase + 8, epBase + 8, 6)],
    List.replicate 9 (epBase + 10, epBase + 11, 11), List.replicate 9 (epBase + 12, epBase + 12, 4),
    List.replicate 9 (epBase + 12, epBase + 12, 5),
    [(stepEntry, stepEntry, 8), (epBase + 13, epBase + 13, 8), (epBase + 13, epBase + 13, 8),
     (stepEntry, stepEntry, 8), (epBase + 13, epBase + 13, 8), (epBase + 13, epBase + 13, 8),
     (stepEntry, stepEntry, 8), (epBase + 13, epBase + 13, 8), (epBase + 13, epBase + 13, 8)],
    List.replicate 9 (epBase + 12, epBase + 12, 7) ]

private theorem otmWhileEpilogue_lookup (P pre : OracleTapeMachine.Program) (stepEnt : Nat)
    (hP : P = pre ++ otmWhileEpilogue stepEnt pre.length) (j : Nat) (_hj : j < 14)
    (w qT : OracleTapeMachine.Tape) :
    OracleTapeMachine.lookup P (pre.length + j, (w, qT)) =
      let rows := otmWhileEpilogue stepEnt pre.length
      rows[j]?.bind (fun row => row[3 * Encodable.encode w.2.1 + Encodable.encode qT.2.1]?) := by
  unfold OracleTapeMachine.lookup; rw [hP, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem warena_cons (w : Word) (ws : List Word) :
    warena (w :: ws) = wslot w ++ warena ws := rfl

private theorem warena_rep_nil : ∀ m : Nat, warena (List.replicate m []) = blanks m
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, warena_cons, wslot, blanks, warena_rep_nil m]

private theorem stoList_tag3 {k : Nat} (hk : 2 ≤ k) (s : SState (k + 1))
    (hclear : ∀ i : Fin (k + 1), 3 ≤ i.val → s i = []) :
    stoList s = [s ⟨0, by omega⟩, s ⟨1, by omega⟩, s ⟨2, by omega⟩] ++
      List.replicate (k - 2) [] := by
  apply List.ext_getElem
  · simp [stoList]; omega
  · intro i hi1 _
    have hlt : i < k + 1 := by simpa [stoList] using hi1
    simp only [stoList, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    by_cases h0 : i = 0
    · subst h0; rfl
    · by_cases h1 : i = 1
      · subst h1; rfl
      · by_cases h2 : i = 2
        · subst h2; rfl
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          exact hclear ⟨i, hlt⟩ (show 3 ≤ (⟨i, hlt⟩ : Fin (k + 1)).val by dsimp only; omega)

private theorem stoList_initSState_eq (k : Nat) (x : Word) :
    stoList (initSState k x) = x :: List.replicate k [] := by
  apply List.ext_getElem (by simp [stoList])
  intro i _ _; simp only [stoList, List.getElem_map, List.getElem_finRange, initSState]
  cases i with | zero => rfl | succ _ => simp

private theorem otm_epilogue_copy_qWord {P pre : OracleTapeMachine.Program} {stepEnt : Nat}
    (hP : P = pre ++ otmWhileEpilogue stepEnt pre.length) (A : Heller86.Oracle) :
    ∀ (remQ : Word) (L_w restW : List BinaryMachine.Symbol) (qL : List BinaryMachine.Symbol),
      OracleTapeMachine.run P A (4 * remQ.length)
        (pre.length + 4, (rView L_w (remQ.map some ++ restW), (qL, none, []))) =
        (pre.length + 4, (rView (List.replicate remQ.length none ++ L_w) restW,
          ((remQ.map some).reverse ++ qL, none, []))) := by
  intro remQ
  induction remQ with
  | nil => intro L_w restW qL; simp [OracleTapeMachine.run]
  | cons b bs ih =>
      intro L_w restW qL
      have hlt : ∀ j < 14, pre.length + j < P.length := by
        intro j hj; rw [hP, List.length_append]
        have : (otmWhileEpilogue stepEnt pre.length).length = 14 := rfl; omega
      have h4 : OracleTapeMachine.machine P
          (pre.length + 4, (rView L_w (some b :: (bs.map some ++ restW)), (qL, none, []))) =
          .step (pre.length + 5, (rView L_w (some b :: (bs.map some ++ restW)), (qL, some b, []))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 4 (by decide)
          (rView L_w (some b :: (bs.map some ++ restW))) (qL, none, [])
        unfold OracleTapeMachine.machine; rw [hlk]
        cases b <;> simp [otmWhileEpilogue, hlt 5 (by decide), OracleTapeMachine.ordinary,
          BinaryMachine.action, BinaryMachine.write, rView]
      have h5 : OracleTapeMachine.machine P
          (pre.length + 5, (rView L_w (some b :: (bs.map some ++ restW)), (qL, some b, []))) =
          .step (pre.length + 6, (rView L_w (none :: (bs.map some ++ restW)), (qL, some b, []))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 5 (by decide)
          (rView L_w (some b :: (bs.map some ++ restW))) (qL, some b, [])
        unfold OracleTapeMachine.machine; rw [hlk]
        cases b <;> simp [otmWhileEpilogue, hlt 6 (by decide), OracleTapeMachine.ordinary,
          BinaryMachine.action, BinaryMachine.write, rView]
      have h6 : OracleTapeMachine.machine P
          (pre.length + 6, (rView L_w (none :: (bs.map some ++ restW)), (qL, some b, []))) =
          .step (pre.length + 7, (rView L_w (none :: (bs.map some ++ restW)), (some b :: qL, none, []))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 6 (by decide)
          (rView L_w (none :: (bs.map some ++ restW))) (qL, some b, [])
        unfold OracleTapeMachine.machine; rw [hlk]
        cases b <;> simp [otmWhileEpilogue, hlt 7 (by decide), OracleTapeMachine.ordinary,
          BinaryMachine.action, BinaryMachine.right, rView]
      have h7 : OracleTapeMachine.machine P
          (pre.length + 7, (rView L_w (none :: (bs.map some ++ restW)), (some b :: qL, none, []))) =
          .step (pre.length + 4, (rView (none :: L_w) (bs.map some ++ restW), (some b :: qL, none, []))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 7 (by decide)
          (rView L_w (none :: (bs.map some ++ restW))) (some b :: qL, none, [])
        have he0 : Encodable.encode (none : BinaryMachine.Symbol) = 0 := by decide
        have hhw : (rView L_w (none :: (bs.map some ++ restW))).2.1 = none := rfl
        have hhq : ((some b :: qL, (none : BinaryMachine.Symbol),
            ([] : List BinaryMachine.Symbol)) : OracleTapeMachine.Tape).2.1 = none := rfl
        rw [hhw, hhq, he0] at hlk
        have hr : BinaryMachine.right (rView L_w (none :: (bs.map some ++ restW))) =
            rView (none :: L_w) (bs.map some ++ restW) := by
          cases bs with | nil => cases restW <;> rfl | cons c cs => rfl
        unfold OracleTapeMachine.machine; rw [hlk]
        simp only [otmWhileEpilogue, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.bind_some, Nat.mul_zero, Nat.add_zero, List.getElem?_replicate,
          show (0 : Nat) < 9 by decide, ↓reduceIte, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 11 by decide,
          hlt 4 (by decide), OracleTapeMachine.ordinary, show (2 : Nat) ≤ 5 by decide, BinaryMachine.action, hr]
        rfl
      rw [show 4 * (b :: bs).length = 4 + 4 * bs.length by simp; omega, otm_run_add]
      have h4s : OracleTapeMachine.run P A 4
          (pre.length + 4, (rView L_w (some b :: (bs.map some ++ restW)), (qL, none, []))) =
          (pre.length + 4, (rView (none :: L_w) (bs.map some ++ restW), (some b :: qL, none, []))) := by
        simp [OracleTapeMachine.run, h4, h5, h6, h7]
      rw [show (b :: bs).map some = some b :: bs.map some from rfl, List.cons_append, h4s,
        ih (none :: L_w) restW (some b :: qL)]
      simp [List.replicate_succ']

private theorem otm_epilogue_rewind_q {P pre : OracleTapeMachine.Program} {stepEnt : Nat}
    (hP : P = pre ++ otmWhileEpilogue stepEnt pre.length) (A : Heller86.Oracle)
    (wT : OracleTapeMachine.Tape) :
    ∀ (revPrefix : Word) (h : Bool) (restQ : List BinaryMachine.Symbol),
      let wFull := (revPrefix.reverse ++ [h]).map some
      OracleTapeMachine.run P A (revPrefix.length + 2) (pre.length + 8, (wT, (revPrefix.map some, some h, restQ))) =
        (pre.length + 9, (wT, ([none], wFull.head?.getD none, wFull.tail ++ restQ))) := by
  intro revPrefix
  induction revPrefix with
  | nil =>
      intro h restQ
      have hlt : ∀ j < 14, pre.length + j < P.length := by
        intro j hj; rw [hP, List.length_append]
        have : (otmWhileEpilogue stepEnt pre.length).length = 14 := rfl; omega
      have hs0 : OracleTapeMachine.machine P (pre.length + 8, (wT, ([], some h, restQ))) =
          .step (pre.length + 8, (wT, ([], none, some h :: restQ))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 8 (by decide) wT ([], some h, restQ)
        unfold OracleTapeMachine.machine; rw [hlk]
        cases wT.2.1 with
        | none => cases h <;> simp [otmWhileEpilogue, hlt 8 (by decide), OracleTapeMachine.ordinary,
            BinaryMachine.action, BinaryMachine.left]
        | some bw => cases bw <;> cases h <;> simp [otmWhileEpilogue, hlt 8 (by decide),
            OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.left]
      have hs1 : OracleTapeMachine.machine P (pre.length + 8, (wT, ([], none, some h :: restQ))) =
          .step (pre.length + 9, (wT, ([none], some h, restQ))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 8 (by decide) wT ([], none, some h :: restQ)
        unfold OracleTapeMachine.machine; rw [hlk]
        cases wT.2.1 with
        | none => simp [otmWhileEpilogue, hlt 9 (by decide), OracleTapeMachine.ordinary,
            BinaryMachine.action, BinaryMachine.right]
        | some bw => cases bw <;> simp [otmWhileEpilogue, hlt 9 (by decide),
            OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.right]
      simp [OracleTapeMachine.run, hs0, hs1]
  | cons a as ih =>
      intro h restQ
      have hlt : ∀ j < 14, pre.length + j < P.length := by
        intro j hj; rw [hP, List.length_append]
        have : (otmWhileEpilogue stepEnt pre.length).length = 14 := rfl; omega
      have hs0 : OracleTapeMachine.machine P (pre.length + 8, (wT, (some a :: as.map some, some h, restQ))) =
          .step (pre.length + 8, (wT, (as.map some, some a, some h :: restQ))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 8 (by decide) wT (some a :: as.map some, some h, restQ)
        unfold OracleTapeMachine.machine; rw [hlk]
        cases wT.2.1 with
        | none => cases h <;> simp [otmWhileEpilogue, hlt 8 (by decide), OracleTapeMachine.ordinary,
            BinaryMachine.action, BinaryMachine.left]
        | some bw => cases bw <;> cases h <;> simp [otmWhileEpilogue, hlt 8 (by decide),
            OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.left]
      rw [show (a :: as).length + 2 = 1 + (as.length + 2) by simp; omega, otm_run_add]
      have h1 : OracleTapeMachine.run P A 1 (pre.length + 8, (wT, (some a :: as.map some, some h, restQ))) =
          (pre.length + 8, (wT, (as.map some, some a, some h :: restQ))) := by
        simp [OracleTapeMachine.run, hs0]
      rw [List.map_cons, h1, ih a (some h :: restQ)]
      cases hrev : as.reverse with
      | nil => simp [List.reverse_cons, hrev]
      | cons c cs => simp [List.reverse_cons, hrev, List.append_assoc]

private theorem otm_epilogue_erase_q {P pre : OracleTapeMachine.Program} {stepEnt : Nat}
    (hP : P = pre ++ otmWhileEpilogue stepEnt pre.length) (hstep : stepEnt < P.length)
    (A : Heller86.Oracle) (wT : OracleTapeMachine.Tape) :
    ∀ (remQ : Word) (qL : List BinaryMachine.Symbol), OracleTapeMachine.run P A (2 * remQ.length + 1)
        (pre.length + 12, (wT, (qL, (remQ.map some ++ [none]).head?.getD none, (remQ.map some ++ [none]).tail))) =
        (stepEnt, (wT, (List.replicate remQ.length none ++ qL, none, []))) := by
  intro remQ
  induction remQ with
  | nil =>
      intro qL
      have hs0 : OracleTapeMachine.machine P (pre.length + 12, (wT, (qL, none, []))) =
          .step (stepEnt, (wT, (qL, none, []))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 12 (by decide) wT (qL, none, [])
        unfold OracleTapeMachine.machine; rw [hlk]
        cases wT.2.1 with
        | none => simp [otmWhileEpilogue, hstep, OracleTapeMachine.ordinary, BinaryMachine.action,
            BinaryMachine.write]
        | some bw => cases bw <;> simp [otmWhileEpilogue, hstep, OracleTapeMachine.ordinary,
            BinaryMachine.action, BinaryMachine.write]
      simp [OracleTapeMachine.run, hs0]
  | cons b bs ih =>
      intro qL
      have hlt : ∀ j < 14, pre.length + j < P.length := by
        intro j hj; rw [hP, List.length_append]
        have : (otmWhileEpilogue stepEnt pre.length).length = 14 := rfl; omega
      have hs0 : OracleTapeMachine.machine P (pre.length + 12, (wT, (qL, some b, bs.map some ++ [none]))) =
          .step (pre.length + 13, (wT, (qL, none, bs.map some ++ [none]))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 12 (by decide) wT (qL, some b, bs.map some ++ [none])
        unfold OracleTapeMachine.machine; rw [hlk]
        cases wT.2.1 with
        | none => cases b <;> simp [otmWhileEpilogue, hlt 13 (by decide),
            OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.write]
        | some bw => cases bw <;> cases b <;> simp [otmWhileEpilogue, hlt 13 (by decide),
            OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.write]
      have hs1 : OracleTapeMachine.machine P (pre.length + 13, (wT, (qL, none, bs.map some ++ [none]))) =
          .step (pre.length + 12, (wT, (none :: qL,
            (bs.map some ++ [none]).head?.getD none, (bs.map some ++ [none]).tail))) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 13 (by decide) wT (qL, none, bs.map some ++ [none])
        unfold OracleTapeMachine.machine; rw [hlk]
        have hr : BinaryMachine.right (qL, none, bs.map some ++ [none]) =
            (none :: qL, (bs.map some ++ [none]).head?.getD none, (bs.map some ++ [none]).tail) := by
          cases bs <;> simp [BinaryMachine.right]
        cases wT.2.1 with
        | none => simp [otmWhileEpilogue, hlt 12 (by decide), OracleTapeMachine.ordinary, BinaryMachine.action, hr]
        | some bw => cases bw <;> simp [otmWhileEpilogue, hlt 12 (by decide),
            OracleTapeMachine.ordinary, BinaryMachine.action, hr]
      rw [show 2 * (b :: bs).length + 1 = 2 + (2 * bs.length + 1) by simp; omega, otm_run_add]
      have h2 : OracleTapeMachine.run P A 2 (pre.length + 12, (wT, (qL, some b, bs.map some ++ [none]))) =
          (pre.length + 12, (wT, (none :: qL,
            (bs.map some ++ [none]).head?.getD none, (bs.map some ++ [none]).tail))) := by
        simp [OracleTapeMachine.run, hs0, hs1]
      rw [show (b :: bs).map some ++ [none] = some b :: (bs.map some ++ [none]) from rfl,
        List.head?_cons, Option.getD_some, List.tail_cons, h2, ih (none :: qL)]
      simp [List.replicate_succ']

private theorem otmWhileEpilogue_exec_step (P pre : OracleTapeMachine.Program)
    (stepEnt : Nat) (hP : P = pre ++ otmWhileEpilogue stepEnt pre.length)
    (hstep : stepEnt < P.length) (A : Heller86.Oracle)
    {k : Nat} (hk : 2 ≤ k) (s : SState (k + 1)) (nl nr : Nat)
    (hclear : ∀ i : Fin (k + 1), 3 ≤ i.val → s i = []) :
    let tag := s ⟨0, by omega⟩
    let qWord := s ⟨1, by omega⟩
    let nextPkt := s ⟨2, by omega⟩
    let w0 := rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))
    (tag = [] → OracleFuel.output (OracleTapeMachine.machine P)
        (OracleTapeMachine.run P A 2 (pre.length, (w0, OracleTapeMachine.blank))) = some false) ∧
    (tag = [true] → OracleFuel.output (OracleTapeMachine.machine P)
        (OracleTapeMachine.run P A 1 (pre.length, (w0, OracleTapeMachine.blank))) = some true) ∧
    (tag = [false] → ∃ wOut qT', BinaryMachine.toTape wOut = BinaryMachine.toTape (rView (blanks 0)
          (warena (stoList (initSState k (A qWord :: nextPkt))) ++ blanks 1)) ∧
        BinaryMachine.toTape qT' = BinaryMachine.toTape OracleTapeMachine.blank ∧
        OracleTapeMachine.run P A (7 * qWord.length + 8) (pre.length, (w0, OracleTapeMachine.blank)) =
          (stepEnt, (wOut, qT'))) := by
  dsimp only
  set tag := s ⟨0, by omega⟩
  set qWord := s ⟨1, by omega⟩
  set nextPkt := s ⟨2, by omega⟩
  have hlt : ∀ j < 14, pre.length + j < P.length := by
    intro j hj; rw [hP, List.length_append]; have : (otmWhileEpilogue stepEnt pre.length).length = 14 := rfl; omega
  have hsto : warena (stoList s) ++ blanks (nr + 1) =
      wslot tag ++ wslot qWord ++ wslot nextPkt ++ blanks (k - 1 + nr) := by
    rw [stoList_tag3 hk s hclear]; simp only [List.cons_append, List.nil_append]
    rw [warena_cons, warena_cons, warena_cons, warena_rep_nil]; simp only [blanks, List.append_assoc]
    rw [show List.replicate (k - 2) none ++ List.replicate (nr + 1) none =
        List.replicate (k - 1 + nr) none by rw [← List.replicate_add]; congr 1; omega]
  have hhalt1 : ∀ b w1 q1, OracleTapeMachine.machine P (pre.length + 1, (BinaryMachine.write (some b) w1, q1)) =
        .halt (some b) := by
    intro b w1 q1
    have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 1 (by decide) (BinaryMachine.write (some b) w1) q1
    unfold OracleTapeMachine.machine; rw [hlk]
    have hw : (BinaryMachine.write (some b) w1).2.1 = some b := by simp [BinaryMachine.write]
    cases b <;> cases q1.2.1 with
    | none => simp [otmWhileEpilogue, hw]
    | some c => cases c <;> simp [otmWhileEpilogue, hw]
  refine ⟨fun hnil => ?_, fun htrue => ?_, fun hfalse => ?_⟩
  · have hhead : (rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))).2.1 = none := by
      rw [hsto, hnil]; simp [wslot, rView]
    have hstep0 : OracleTapeMachine.machine P (pre.length,
        (rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1)), OracleTapeMachine.blank)) =
        .step (pre.length + 1, (BinaryMachine.write (some false)
          (rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))), OracleTapeMachine.blank)) := by
      have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 0 (by decide)
        (rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))) OracleTapeMachine.blank
      rw [Nat.add_zero] at hlk; unfold OracleTapeMachine.machine; rw [hlk]
      simp [otmWhileEpilogue, hhead, OracleTapeMachine.blank, hlt 1 (by decide),
        OracleTapeMachine.ordinary, BinaryMachine.action]
    simp only [OracleTapeMachine.run, hstep0, OracleFuel.output, hhalt1 false]
  · have hhead : (rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))).2.1 = some true := by
      rw [hsto, htrue]; simp [wslot, rView]
    have hhalt0 : OracleTapeMachine.machine P (pre.length,
        (rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1)), OracleTapeMachine.blank)) =
        .halt (some true) := by
      have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 0 (by decide)
        (rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))) OracleTapeMachine.blank
      rw [Nat.add_zero] at hlk; unfold OracleTapeMachine.machine; rw [hlk]
      simp [otmWhileEpilogue, hhead, OracleTapeMachine.blank]
    simp [OracleTapeMachine.run, hhalt0, OracleFuel.output]
  · let rwRest := nextPkt.map some ++ [none] ++ blanks (k - 1 + nr)
    let tailW := wslot qWord ++ wslot nextPkt ++ blanks (k - 1 + nr)
    have htw_ne : tailW = qWord.map some ++ (none :: rwRest) := by simp [tailW, rwRest, wslot, List.append_assoc]
    have hhead : rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1)) =
        rView (blanks nl) (some false :: none :: tailW) := by
      rw [hsto, hfalse]; simp [wslot, tailW, List.append_assoc]
    have h3 : OracleTapeMachine.run P A 3
        (pre.length, (rView (blanks nl) (some false :: none :: tailW), OracleTapeMachine.blank)) =
        (pre.length + 4, (rView (blanks (nl + 2)) (qWord.map some ++ (none :: rwRest)), ([], none, []))) := by
      have hm0 : OracleTapeMachine.machine P
          (pre.length, (rView (blanks nl) (some false :: none :: tailW), OracleTapeMachine.blank)) =
          .step (pre.length + 2, (rView (blanks nl) (none :: none :: tailW), OracleTapeMachine.blank)) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 0 (by decide)
          (rView (blanks nl) (some false :: none :: tailW)) OracleTapeMachine.blank
        rw [Nat.add_zero] at hlk; unfold OracleTapeMachine.machine; rw [hlk]
        simp [otmWhileEpilogue, OracleTapeMachine.blank, hlt 2 (by decide),
          OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.write, rView]
      have hm2 : OracleTapeMachine.machine P
          (pre.length + 2, (rView (blanks nl) (none :: none :: tailW), OracleTapeMachine.blank)) =
          .step (pre.length + 3, (rView (blanks (nl + 1)) (none :: tailW), OracleTapeMachine.blank)) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 2 (by decide)
          (rView (blanks nl) (none :: none :: tailW)) OracleTapeMachine.blank
        unfold OracleTapeMachine.machine; rw [hlk]
        simp [otmWhileEpilogue, OracleTapeMachine.blank, hlt 3 (by decide),
          OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.right, rView, blanks, List.replicate_succ]
      have hm3 : OracleTapeMachine.machine P
          (pre.length + 3, (rView (blanks (nl + 1)) (none :: tailW), OracleTapeMachine.blank)) =
          .step (pre.length + 4, (rView (blanks (nl + 2)) tailW, OracleTapeMachine.blank)) := by
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 3 (by decide)
          (rView (blanks (nl + 1)) (none :: tailW)) OracleTapeMachine.blank
        have he0 : Encodable.encode (none : BinaryMachine.Symbol) = 0 := by decide
        have hhw : (rView (blanks (nl + 1)) (none :: tailW)).2.1 = none := rfl
        have hhq : OracleTapeMachine.blank.2.1 = none := rfl; rw [hhw, hhq, he0] at hlk
        have hr : BinaryMachine.right (rView (blanks (nl + 1)) (none :: tailW)) =
            rView (blanks (nl + 2)) tailW := by
          rw [htw_ne]; cases qWord <;> simp [rView, BinaryMachine.right, blanks, List.replicate_succ]
        unfold OracleTapeMachine.machine; rw [hlk]
        simp only [otmWhileEpilogue, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.bind_some, Nat.mul_zero, Nat.add_zero, List.getElem?_replicate,
          show (0 : Nat) < 9 by decide, ↓reduceIte, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 11 by decide,
          hlt 4 (by decide), OracleTapeMachine.ordinary, show (2 : Nat) ≤ 5 by decide, BinaryMachine.action, hr]
        rfl
      rw [← htw_ne]; dsimp only [OracleTapeMachine.run, OracleTapeMachine.blank] at hm0 hm2 hm3 ⊢
      rw [hm0]; dsimp only; rw [hm2]; dsimp only; rw [hm3]
    have hcopy := otm_epilogue_copy_qWord hP A qWord (blanks (nl + 2)) (none :: rwRest) []
    rw [List.append_nil, show List.replicate qWord.length none ++ blanks (nl + 2) =
      blanks (nl + 2 + qWord.length) by simp [blanks, Nat.add_comm]] at hcopy
    let wMid := rView (blanks (nl + 2 + qWord.length)) (none :: rwRest)
    let qMid : OracleTapeMachine.Tape :=
      ([none], (qWord.map some ++ [none]).head?.getD none, (qWord.map some ++ [none]).tail)
    have h4to9 : OracleTapeMachine.run P A (qWord.length + 2)
        (pre.length + 4, (wMid, ((qWord.map some).reverse, none, []))) =
        (pre.length + 9, (wMid, qMid)) := by
      have hm4_nil : ∀ rq : Word, OracleTapeMachine.machine P
          (pre.length + 4, (wMid, ((rq.map some).reverse, none, []))) =
          .step (pre.length + 8, (wMid, BinaryMachine.left ((rq.map some).reverse, none, []))) := by
        intro rq
        have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 4 (by decide) wMid ((rq.map some).reverse, none, [])
        unfold OracleTapeMachine.machine; rw [hlk]
        simp [otmWhileEpilogue, hlt 8 (by decide), OracleTapeMachine.ordinary, BinaryMachine.action, wMid, rView]
      cases hqRev : qWord using List.reverseRecOn with
      | nil =>
          have h4n := hm4_nil []
          simp only [List.map_nil, List.reverse_nil, BinaryMachine.left, List.tail_nil,
            List.head?_nil, Option.getD_none] at h4n
          have hm8 : OracleTapeMachine.machine P (pre.length + 8, (wMid, ([], none, [none]))) =
              .step (pre.length + 9, (wMid, ([none], none, []))) := by
            have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 8 (by decide) wMid ([], none, [none])
            unfold OracleTapeMachine.machine; rw [hlk]
            simp [otmWhileEpilogue, hlt 9 (by decide), OracleTapeMachine.ordinary,
              BinaryMachine.action, BinaryMachine.right, wMid, rView]
          simp [qMid, hqRev, OracleTapeMachine.run, h4n, hm8]
      | append_singleton qInit qLast =>
          have h4q := hm4_nil (qInit ++ [qLast])
          simp only [List.map_append, List.map_singleton, List.reverse_append,
            List.reverse_singleton, List.singleton_append, BinaryMachine.left, List.tail_cons,
            List.head?_cons, Option.getD_some] at h4q
          have hs4 : OracleTapeMachine.run P A 1
              (pre.length + 4, (wMid, (((qInit ++ [qLast]).map some).reverse, none, []))) =
              (pre.length + 8, (wMid, (qInit.reverse.map some, some qLast, [none]))) := by
            unfold OracleTapeMachine.run; simp only [List.map_append, List.map_singleton, List.reverse_append,
              List.reverse_singleton, List.singleton_append]
            rw [h4q]; simp [OracleTapeMachine.run, List.map_reverse]
          have hrew := otm_epilogue_rewind_q hP A wMid qInit.reverse qLast [none]
          rw [show (qInit ++ [qLast]).length + 2 = 1 + (qInit.reverse.length + 2) by simp; omega,
            otm_run_add, hs4, hrew]
          dsimp only [qMid]; rw [hqRev, List.reverse_reverse]
          cases qInit <;> simp
    have hqw_eq : OracleTapeMachine.queryWord qMid = qWord := by
      dsimp only [qMid, OracleTapeMachine.queryWord]
      cases qWord with
      | nil => rfl
      | cons b bs =>
          have hread : ∀ (xs : Word) (ys : List BinaryMachine.Symbol),
              OracleTapeMachine.readQuery (xs.map some ++ none :: ys) = xs := by
            intro xs ys; induction xs with
            | nil => rfl | cons a as ih => simp [OracleTapeMachine.readQuery, ih]
          simpa using hread (b :: bs) []
    have h9 : OracleTapeMachine.machine P (pre.length + 9, (wMid, qMid)) = .query (OracleTapeMachine.queryWord qMid)
          (fun b => (if b then pre.length + 11 else pre.length + 10, (wMid, qMid))) := by
      have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 9 (by decide) wMid qMid
      unfold OracleTapeMachine.machine; rw [hlk]
      cases wMid.2.1 with
      | none => cases qMid.2.1 with
        | none => simp [otmWhileEpilogue, hlt 10 (by decide), hlt 11 (by decide)]
        | some c => cases c <;> simp [otmWhileEpilogue, hlt 10 (by decide), hlt 11 (by decide)]
      | some bw => cases bw <;> cases qMid.2.1 with
        | none => simp [otmWhileEpilogue, hlt 10 (by decide), hlt 11 (by decide)]
        | some c => cases c <;> simp [otmWhileEpilogue, hlt 10 (by decide), hlt 11 (by decide)]
    let wAns := rView (blanks (nl + 2 + qWord.length)) (some (A qWord) :: rwRest)
    have h9to12 : OracleTapeMachine.run P A 2 (pre.length + 9, (wMid, qMid)) =
        (pre.length + 12, (wAns, qMid)) := by
      have h1011 : OracleTapeMachine.machine P (if A qWord then pre.length + 11 else pre.length + 10, (wMid, qMid)) =
          .step (pre.length + 12, (wAns, qMid)) := by
        cases hA : A qWord with
        | false =>
            have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 10 (by decide) wMid qMid
            unfold OracleTapeMachine.machine; simp only [Bool.false_eq_true, ↓reduceIte, hlk]
            cases qMid.2.1 with
            | none => simp [otmWhileEpilogue, hlt 12 (by decide), OracleTapeMachine.ordinary,
                BinaryMachine.action, BinaryMachine.write, wMid, wAns, hA, rView]
            | some c => cases c <;> simp [otmWhileEpilogue, hlt 12 (by decide),
                OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.write, wMid, wAns, hA, rView]
        | true =>
            have hlk := otmWhileEpilogue_lookup P pre stepEnt hP 11 (by decide) wMid qMid
            unfold OracleTapeMachine.machine; simp only [↓reduceIte, hlk]
            cases qMid.2.1 with
            | none => simp [otmWhileEpilogue, hlt 12 (by decide), OracleTapeMachine.ordinary,
                BinaryMachine.action, BinaryMachine.write, wMid, wAns, hA, rView]
            | some c => cases c <;> simp [otmWhileEpilogue, hlt 12 (by decide),
                OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.write, wMid, wAns, hA, rView]
      simp [OracleTapeMachine.run, h9, hqw_eq, h1011]
    have herase := otm_epilogue_erase_q hP hstep A wAns qWord [none]
    have hsplit : 7 * qWord.length + 8 =
        3 + (4 * qWord.length + ((qWord.length + 2) + (2 + (2 * qWord.length + 1)))) := by omega
    refine ⟨wAns, (List.replicate qWord.length none ++ [none], none, []), ?_, ?_, ?_⟩
    · rw [stoList_initSState_eq, warena_cons, wslot, warena_rep_nil]
      simp only [wAns, rwRest, blanks, List.map_cons, List.cons_append, List.append_assoc]
      have h1 := otm_padding_tape [] (nextPkt.map some ++ [none]) (some (A qWord))
        (nl + 2 + qWord.length) (k - 1 + nr)
      have h2 := otm_padding_tape [] (nextPkt.map some ++ [none]) (some (A qWord)) 0 (k + 1)
      have h1' : BinaryMachine.toTape (rView (List.replicate (nl + 2 + qWord.length) none)
          (some (A qWord) :: (nextPkt.map some ++ ([none] ++ List.replicate (k - 1 + nr) none)))) =
          BinaryMachine.toTape ([], some (A qWord), nextPkt.map some ++ [none]) := by
        simpa [rView, List.append_assoc] using h1
      have h2' : BinaryMachine.toTape (rView (List.replicate 0 none) (some (A qWord) :: (nextPkt.map some ++
            ([none] ++ (List.replicate k none ++ List.replicate 1 none))))) =
          BinaryMachine.toTape ([], some (A qWord), nextPkt.map some ++ [none]) := by
        have hk1 : List.replicate k (none : BinaryMachine.Symbol) ++ List.replicate 1 none =
            List.replicate (k + 1) none := by
          simp [List.replicate_succ']
        rw [hk1]; simpa [rView, List.append_assoc] using h2
      exact h1'.trans h2'.symm
    · rw [← List.replicate_succ']
      exact otm_toTape_blanks_eq_blank (qWord.length + 1) 0
    · rw [hhead, hsplit, otm_run_add, h3, otm_run_add, hcopy, otm_run_add, h4to9, otm_run_add, h9to12, herase]

/-- Termination predicate for `otmOracleWhile`: either `b = false` with empty stack `0`, or
`b = true` with `[true]` in stack `0`. -/
def OTMWhileDone (b : Bool) (tag : Word) : Prop := (b = false ∧ tag = []) ∨ (b = true ∧ tag = [true])

/-- Step transition invariant for `otmBlockWhile` at remaining iteration budget `n`. -/
def OTMWhileStep (bOut : Bool) (Qbd : Nat) (Inv : Nat → Word → Prop) (A : Heller86.Oracle) :
    Nat → Word → Word → Word → Prop
  | 0, tag, _, _ => OTMWhileDone bOut tag
  | n' + 1, tag, q, pkt => OTMWhileDone bOut tag ∨ (tag = [false] ∧ q.length ≤ Qbd ∧ Inv n' (A q :: pkt))

/-- Transition cost upper bound when compiling an `(t, m)`-bounded `SProg (k + 1)` into
`OracleTapeMachine` rows via `compileSProg`. -/
def sprogStepCost (k t m : Nat) : Nat := 16 * t * (m + k + 2)

private theorem sprogStepCost_mono {k t₁ t₂ m₁ m₂ : Nat} (ht : t₁ ≤ t₂) (hm : m₁ ≤ m₂) :
    sprogStepCost k t₁ m₁ ≤ sprogStepCost k t₂ m₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 16 ht) (by omega)

private theorem toTape_initial_eq_initSState (k : Nat) (x : Word) :
    BinaryMachine.toTape (OracleTapeMachine.initial x).2.1 = BinaryMachine.toTape (rView (blanks 0)
        (warena (stoList (initSState k x)) ++ blanks 1)) := by
  rw [stoList_initSState_eq, warena_cons, wslot, warena_rep_nil]; simp only [List.append_assoc]
  cases x with
  | nil =>
      have hp := otm_padding_tape [] [] none 0 (k + 1)
      have hk1 : blanks k ++ blanks 1 = List.replicate (k + 1) none := by simp [blanks, List.replicate_succ']
      have hrep : ([].map some ++ ([none] ++ (blanks k ++ blanks 1))) =
          none :: List.replicate (k + 1) none := by
        rw [hk1]; simp
      rw [hrep]; simpa [OracleTapeMachine.initial, BinaryMachine.initial, rView, blanks] using hp.symm
  | cons b xs =>
      have hp := otm_padding_tape [] (xs.map some) (some b) 0 (k + 2)
      have hk1 : blanks k ++ blanks 1 = List.replicate (k + 1) none := by simp [blanks, List.replicate_succ']
      have hk2 : [none] ++ (blanks k ++ blanks 1) = List.replicate (k + 2) none := by
        rw [hk1]; exact (List.replicate_succ).symm
      rw [List.map_cons, List.cons_append, hk2]
      simpa [OracleTapeMachine.initial, BinaryMachine.initial, rView, blanks] using hp.symm

/-! ### Block B2b-2: `CorePolyTimeFn` Two-Tape Oracle Loop (`otmCoreWhile`) & Inclusions -/

private theorem supd_self_s {k : Nat} (s : SState k) (j : Fin k) (v : Word) :
    supd s j v j = v := by simp [supd]

private theorem supd_ne_s {k : Nat} (s : SState k) {i j : Fin k} (h : i ≠ j) (v : Word) :
    supd s j v i = s i := by simp [supd, h]

private theorem supd_idem_s {k : Nat} (s : SState k) (j : Fin k) (u v : Word) :
    supd (supd s j u) j v = supd s j v := by
  funext i; by_cases hi : i = j <;> simp [supd, hi]

private theorem supd_same_s {k : Nat} (s : SState k) (j : Fin k) : supd s j (s j) = s := by
  funext i; by_cases hi : i = j <;> simp [supd, hi]

private theorem supd_eq_self_s {k : Nat} (s : SState k) {j : Fin k} {v : Word} (h : s j = v) :
    supd s j v = s := by subst h; exact supd_same_s s j

private theorem supd_comm_s {k : Nat} (s : SState k) {i j : Fin k} (h : i ≠ j) (u v : Word) :
    supd (supd s i u) j v = supd (supd s j v) i u := by
  funext x; unfold supd; split_ifs with h1 h2
  · exact False.elim (h (h2.symm.trans h1))
  all_goals rfl

private theorem totalLen_supd_push_s {k : Nat} (s : SState k) (j : Fin k) (b : Bool) :
    totalLen (supd s j (b :: s j)) = totalLen s + 1 := by
  have := totalLen_supd s j (b :: s j); simp only [List.length_cons] at this; omega

private theorem totalLen_supd_cons_s {k : Nat} (s : SState k) (j : Fin k) (b : Bool) (bs : Word)
    (h : s j = b :: bs) : totalLen (supd s j bs) + 1 = totalLen s := by
  have := totalLen_supd s j bs; rw [h] at this; simp only [List.length_cons] at this; omega

private def revMoveS {k : Nat} (src dst : Fin k) : SProg k :=
  .whilePop src (.push dst false) (.push dst true)

private theorem revMoveS_run {k : Nat} {src dst : Fin k} (hne : src ≠ dst) :
    ∀ (w : Word) (s : SState k), s src = w →
      SRun (revMoveS src dst) s (supd (supd s dst (w.reverse ++ s dst)) src []) (2 * w.length + 1) (totalLen s + 1)
  | [], s, h => by
      rw [List.reverse_nil, List.nil_append, supd_same_s, supd_eq_self_s _ h]
      exact ⟨1, totalLen s, by omega, by omega, SRuns.whileNil h⟩
  | b :: bs, s, h => by
      let s1 := supd s src bs; let s2 := supd s1 dst (b :: s1 dst)
      obtain ⟨t, m, ht, hm, hr⟩ := revMoveS_run hne bs s2 (by dsimp [s2, s1]; rw [supd_ne_s _ hne, supd_self_s])
      have hfin : supd (supd s2 dst (bs.reverse ++ s2 dst)) src [] =
          supd (supd s dst ((b :: bs).reverse ++ s dst)) src [] := by
        dsimp [s2, s1]; rw [supd_self_s, supd_ne_s _ hne.symm, supd_idem_s, List.reverse_cons,
          List.append_assoc, List.singleton_append, supd_comm_s _ hne, supd_idem_s, supd_comm_s _ hne.symm]
      rw [hfin] at hr; have hl1 : totalLen s1 + 1 = totalLen s := totalLen_supd_cons_s s src b bs h
      have hl2 : totalLen s2 = totalLen s := by
        rw [show s2 = supd s1 dst (b :: s1 dst) from rfl, totalLen_supd_push_s, ← hl1]
      exact ⟨1 + t + 1, max (totalLen s) (max (totalLen s1 + 1) m),
        by simp; omega, by omega, SRuns.whileCons h (by cases b <;> exact SRuns.push dst _ s1) hr⟩

private def peelPairS {k : Nat} (src dst cnt tmp : Fin k) : SProg k :=
  .seq (.seq (.push tmp true) (.whilePop tmp .nop (.pop src .nop .nop (.seq (.push cnt true) (.push tmp true)))))
    (.whilePop cnt .nop (.pop src .nop (.push dst false) (.push dst true)))

private theorem peelPairS_run {k : Nat} {src dst cnt tmp : Fin k}
    (hsd : src ≠ dst) (hsc : src ≠ cnt) (hst : src ≠ tmp)
    (hdc : dst ≠ cnt) (hdt : dst ≠ tmp) (hct : cnt ≠ tmp) (a b : Word) (s : SState k)
    (hsrc : s src = pairWord a b) (hdst : s dst = []) (hcnt : s cnt = []) (htmp : s tmp = []) :
    SRun (peelPairS src dst cnt tmp) s (supd (supd s src b) dst a.reverse)
      (7 * a.length + 5) (totalLen s + a.length + 2) := by
  have hind1 : ∀ (m : Nat) (pre : Word) (s1 : SState k), s1 src = List.replicate m true ++ false :: (a ++ b) →
      s1 cnt = pre → s1 dst = s dst → s1 tmp = [true] →
      SRun (.whilePop tmp .nop (.pop src .nop .nop (.seq (.push cnt true) (.push tmp true)))) s1
        (supd (supd (supd s1 tmp []) src (a ++ b)) cnt (List.replicate m true ++ pre))
        (4 * m + 3) (totalLen s1 + m + 1) := by
    intro m; induction m with
    | zero =>
        intro pre s1 hs1 hc1 hd1 ht1; simp only [List.replicate_zero, List.nil_append] at hs1 ⊢
        let sa := supd s1 tmp []; let sb := supd sa src (a ++ b)
        have hnil : sb tmp = [] := by dsimp [sb, sa]; rw [supd_ne_s _ hst.symm, supd_self_s]
        have hce : sb cnt = pre := by dsimp [sb, sa]; rw [supd_ne_s _ hsc.symm, supd_ne_s _ hct, hc1]
        have hsrc_sa : sa src = false :: (a ++ b) := by dsimp [sa]; rw [supd_ne_s _ hst, hs1]
        have hl1 : totalLen sa + 1 = totalLen s1 := totalLen_supd_cons_s s1 tmp true [] ht1
        have hl2 : totalLen sb + 1 = totalLen sa := totalLen_supd_cons_s sa src false (a ++ b) hsrc_sa
        rw [supd_eq_self_s sb hce]; exact ⟨3, _, by omega, by dsimp only [sa, sb] at *; omega,
          SRuns.whileCons ht1 (SRuns.popCons (b := false) hsrc_sa (SRuns.nop _)) (SRuns.whileNil hnil)⟩
    | succ m' ih =>
        intro pre s1 hs1 hc1 hd1 ht1; rw [List.replicate_succ, List.cons_append] at hs1
        let sa := supd s1 tmp []
        let sb := supd sa src (List.replicate m' true ++ false :: (a ++ b))
        let sc := supd sb cnt (true :: pre)
        let sd := supd sc tmp [true]
        have hsrc_sa : sa src = true :: List.replicate m' true ++ false :: (a ++ b) := by
          dsimp [sa]; rw [supd_ne_s _ hst, hs1]
        have hc_sb : sb cnt = pre := by dsimp [sb, sa]; rw [supd_ne_s _ hsc.symm, supd_ne_s _ hct, hc1]
        have ht_sc : sc tmp = [] := by
          dsimp [sc, sb, sa]; rw [supd_ne_s _ hct.symm, supd_ne_s _ hst.symm, supd_self_s]
        have hl1 : totalLen sa + 1 = totalLen s1 := totalLen_supd_cons_s s1 tmp true [] ht1
        have hl2 : totalLen sb + 1 = totalLen sa := totalLen_supd_cons_s sa src true _ hsrc_sa
        have hl3 : totalLen sc = totalLen sa := by
          rw [show sc = supd sb cnt (true :: sb cnt) from by rw [hc_sb], totalLen_supd_push_s, ← hl2]
        have hl4 : totalLen sd = totalLen s1 := by
          rw [show sd = supd sc tmp (true :: sc tmp) from by rw [ht_sc], totalLen_supd_push_s, hl3, hl1]
        have hp1 : SRuns (.push cnt true) sb 1 (totalLen sb + 1) sc := by
          have he : supd sb cnt (true :: sb cnt) = sc := by dsimp [sc]; rw [hc_sb]
          rw [← he]; exact SRuns.push cnt true sb
        have hp2 : SRuns (.push tmp true) sc 1 (totalLen sc + 1) sd := by
          have he : supd sc tmp (true :: sc tmp) = sd := by dsimp [sd]; rw [ht_sc]
          rw [← he]; exact SRuns.push tmp true sc
        have hbody : SRuns (.pop src .nop .nop (.seq (.push cnt true) (.push tmp true))) sa 3
            (max (totalLen sa) (max (totalLen sb + 1) (totalLen sc + 1))) sd := by
          refine SRuns.popCons (b := true) hsrc_sa ?_
          simp only [↓reduceIte]; exact SRuns.seq hp1 hp2
        obtain ⟨tr, mr, htr, hmr, hrr⟩ := ih (true :: pre) sd
          (by dsimp [sd, sc, sb]; rw [supd_ne_s _ hst, supd_ne_s _ hsc, supd_self_s])
          (by dsimp [sd, sc]; rw [supd_ne_s _ hct, supd_self_s])
          (by dsimp [sd, sc, sb, sa]; rw [supd_ne_s _ hdt, supd_ne_s _ hdc,
            supd_ne_s _ hsd.symm, supd_ne_s _ hdt, hd1])
          (supd_self_s sc tmp [true])
        have hfin : supd (supd (supd sd tmp []) src (a ++ b)) cnt (List.replicate m' true ++ true :: pre) =
            supd (supd (supd s1 tmp []) src (a ++ b)) cnt (List.replicate (m' + 1) true ++ pre) := by
          funext i; dsimp [sd, sc, sb, sa, supd]; rw [List.replicate_succ']; split_ifs <;> simp_all
        rw [hfin] at hrr
        exact ⟨3 + tr + 1, max (totalLen s1) (max (max (totalLen sa) (max (totalLen sb + 1) (totalLen sc + 1))) mr),
          by omega, by omega, SRuns.whileCons ht1 (by simpa only [↓reduceIte] using hbody) hrr⟩
  let sp := supd s tmp [true]
  have hp : SRun (.push tmp true) s sp 1 (totalLen s + 1) := by
    have he : supd s tmp (true :: s tmp) = sp := by rw [htmp]
    rw [← he]; exact ⟨1, totalLen s + 1, le_rfl, le_rfl, SRuns.push tmp true s⟩
  have hL1 := hind1 a.length [] sp (by dsimp [sp]; rw [supd_ne_s _ hst, hsrc]; simp [pairWord, SATCertificate.unary])
    (by dsimp [sp]; rw [supd_ne_s _ hct, hcnt]) (by dsimp [sp]; rw [supd_ne_s _ hdt])
    (supd_self_s s tmp [true])
  have hsA_eq : supd (supd (supd sp tmp []) src (a ++ b)) cnt (List.replicate a.length true ++ []) =
      supd (supd s src (a ++ b)) cnt (List.replicate a.length true) := by
    funext i; dsimp [sp, supd]; split_ifs <;> simp_all
  rw [hsA_eq] at hL1
  have hind2 : ∀ (xs rem : Word) (s2 : SState k),
      s2 src = xs ++ b → s2 cnt = List.replicate xs.length true → s2 dst = rem →
      SRun (.whilePop cnt .nop (.pop src .nop (.push dst false) (.push dst true))) s2
        (supd (supd (supd s2 cnt []) src b) dst (xs.reverse ++ rem))
        (3 * xs.length + 1) (totalLen s2 + 1) := by
    intro xs; induction xs with
    | nil =>
        intro rem s2 hs2 hc2 hd2
        simp only [List.nil_append, List.length_nil, List.replicate_zero, List.reverse_nil] at hs2 hc2 ⊢
        rw [supd_eq_self_s _ hc2, supd_eq_self_s _ hs2, supd_eq_self_s _ hd2]
        exact ⟨1, totalLen s2, le_rfl, by omega, SRuns.whileNil hc2⟩
    | cons x' xs' ih =>
        intro rem s2 hs2 hc2 hd2; rw [List.length_cons, List.replicate_succ] at hc2
        let sa := supd s2 cnt (List.replicate xs'.length true)
        let sb := supd sa src (xs' ++ b)
        let sc := supd sb dst (x' :: rem)
        have hs_sa : sa src = x' :: (xs' ++ b) := by simpa [sa, supd_ne_s _ hsc] using hs2
        have hd_sb : sb dst = rem := by dsimp [sb, sa]; rw [supd_ne_s _ hsd.symm, supd_ne_s _ hdc, hd2]
        have hl1 : totalLen sa + 1 = totalLen s2 := totalLen_supd_cons_s s2 cnt true _ hc2
        have hl2 : totalLen sb + 1 = totalLen sa := totalLen_supd_cons_s sa src x' _ hs_sa
        have hl3 : totalLen sc = totalLen sa := by
          rw [show sc = supd sb dst (x' :: sb dst) from by rw [hd_sb], totalLen_supd_push_s, ← hl2]
        have hp_d : SRuns (.push dst x') sb 1 (totalLen sb + 1) sc := by
          have he : supd sb dst (x' :: sb dst) = sc := by dsimp [sc]; rw [hd_sb]
          rw [← he]; exact SRuns.push dst x' sb
        have hbody : SRuns (.pop src .nop (.push dst false) (.push dst true)) sa 2
            (max (totalLen sa) (totalLen sb + 1)) sc := by
          refine SRuns.popCons (b := x') hs_sa ?_
          cases x' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hp_d
        obtain ⟨tr, mr, htr, hmr, hrr⟩ := ih (x' :: rem) sc (by dsimp [sc, sb]; rw [supd_ne_s _ hsd, supd_self_s])
          (by dsimp [sc, sb, sa]; rw [supd_ne_s _ hdc.symm, supd_ne_s _ hsc.symm, supd_self_s])
          (supd_self_s sb dst (x' :: rem))
        have hfin : supd (supd (supd sc cnt []) src b) dst (xs'.reverse ++ x' :: rem) =
            supd (supd (supd s2 cnt []) src b) dst ((x' :: xs').reverse ++ rem) := by
          funext i; dsimp [sc, sb, sa, supd]; rw [List.reverse_cons, List.append_assoc, List.singleton_append]
          split_ifs <;> rfl
        rw [hfin] at hrr; exact ⟨2 + tr + 1, max (totalLen s2) (max (max (totalLen sa) (totalLen sb + 1)) mr),
          by simp; omega, by omega, SRuns.whileCons hc2 hbody hrr⟩
  let sMid := supd (supd s src (a ++ b)) cnt (List.replicate a.length true)
  have hL2 := hind2 a [] sMid (by dsimp [sMid]; rw [supd_ne_s _ hsc, supd_self_s])
    (supd_self_s _ cnt _) (by dsimp [sMid]; rw [supd_ne_s _ hdc, supd_ne_s _ hsd.symm, hdst])
  have hfin : supd (supd (supd sMid cnt []) src b) dst (a.reverse ++ []) =
      supd (supd s src b) dst a.reverse := by
    funext i; dsimp [sMid, supd]; split_ifs <;> simp_all
  rw [hfin] at hL2
  have hl_sp : totalLen sp = totalLen s + 1 := by
    have he : supd s tmp (true :: s tmp) = sp := by rw [htmp]
    rw [← he, totalLen_supd_push_s]
  have hl_mid : totalLen sMid ≤ totalLen s := by
    have ha := totalLen_supd s src (a ++ b)
    have hb := totalLen_supd (supd s src (a ++ b)) cnt (List.replicate a.length true)
    have hsc_ne : supd s src (a ++ b) cnt = [] := by rw [supd_ne_s _ hsc.symm, hcnt]
    rw [hsc_ne] at hb; rw [hsrc] at ha; dsimp only [sMid]; simp [pairWord, SATCertificate.unary] at ha hb; omega
  exact (SRun.seq (SRun.seq hp hL1) hL2).mono (by omega) (by omega)

private def split3SProg : SProg 5 :=
  .seq (peelPairS 0 3 1 4) <| .seq (peelPairS 0 2 1 4) <|
  .seq (revMoveS 0 4) <| .seq (revMoveS 2 1) <|
  .seq (revMoveS 4 2) (revMoveS 3 0)

private theorem split3SProg_pos : 0 < (compileSProg split3SProg).len := by
  simp [split3SProg, peelPairS, revMoveS, compileSProg]

private theorem split3SProg_run (tag qWord nextPkt : Word) (htag : tag.length ≤ 1) :
    let inp := pairWord tag (pairWord qWord nextPkt)
    let sOut : SState 5 := fun i =>
      if i.val = 0 then tag else if i.val = 1 then qWord else if i.val = 2 then nextPkt else []
    SRun split3SProg (initSState 4 inp) sOut (20 * inp.length + 30) (3 * inp.length + 10) := by
  intro inp sOut
  have hrev_tag : tag.reverse = tag := by rcases tag with _ | ⟨b, _ | ⟨c, cs⟩⟩ <;> simp at htag ⊢
  have h1 := @peelPairS_run 5 0 3 1 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) tag (pairWord qWord nextPkt) (initSState 4 inp)
    rfl rfl rfl rfl
  let s1 := supd (supd (initSState 4 inp) 0 (pairWord qWord nextPkt)) 3 tag.reverse
  have h2 := @peelPairS_run 5 0 2 1 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) qWord nextPkt s1
    (by dsimp [s1]; rw [supd_ne_s _ (by decide), supd_self_s])
    (by dsimp [s1]; rw [supd_ne_s _ (by decide), supd_ne_s _ (by decide)]; rfl)
    (by dsimp [s1]; rw [supd_ne_s _ (by decide), supd_ne_s _ (by decide)]; rfl)
    (by dsimp [s1]; rw [supd_ne_s _ (by decide), supd_ne_s _ (by decide)]; rfl)
  let s2 := supd (supd s1 0 nextPkt) 2 qWord.reverse
  have h3 := revMoveS_run (by decide : (0 : Fin 5) ≠ 4) nextPkt s2
    (by dsimp [s2]; rw [supd_ne_s _ (by decide), supd_self_s])
  let s3 := supd (supd s2 4 (nextPkt.reverse ++ s2 4)) 0 []
  have h4 := revMoveS_run (by decide : (2 : Fin 5) ≠ 1) qWord.reverse s3
    (by dsimp [s3, s2, s1]; rw [supd_ne_s _ (by decide), supd_ne_s _ (by decide), supd_self_s])
  let s4 := supd (supd s3 1 (qWord.reverse.reverse ++ s3 1)) 2 []
  have h5 := revMoveS_run (by decide : (4 : Fin 5) ≠ 2) nextPkt.reverse s4
    (by dsimp [s4, s3, s2, s1]; simp [supd, initSState])
  let s5 := supd (supd s4 2 (nextPkt.reverse.reverse ++ s4 2)) 4 []
  have h6 := revMoveS_run (by decide : (3 : Fin 5) ≠ 0) tag.reverse s5 (by dsimp [s5, s4, s3, s2, s1]; simp [supd])
  have hfin : supd (supd s5 0 (tag.reverse.reverse ++ s5 0)) 3 [] = sOut := by
    funext i; dsimp [s5, s4, s3, s2, s1, supd, sOut, initSState]
    rw [List.reverse_reverse, List.reverse_reverse, hrev_tag]
    fin_cases i <;> simp
  rw [hfin] at h6
  have hl0 : totalLen (initSState 4 inp) = inp.length := by simp [totalLen, stoList_initSState_eq]
  have hl1 : totalLen s1 ≤ inp.length + 1 := by
    have ha := totalLen_supd (initSState 4 inp) 0 (pairWord qWord nextPkt)
    have hb := totalLen_supd (supd (initSState 4 inp) 0 (pairWord qWord nextPkt)) 3 tag.reverse
    have hi0 : initSState 4 inp 0 = inp := rfl
    have hs03 : supd (initSState 4 inp) 0 (pairWord qWord nextPkt) 3 = [] := by simp [supd, initSState]
    rw [hl0, hi0] at ha; rw [hs03] at hb; dsimp only [s1]; simp only [List.length_nil, List.length_reverse] at ha hb
    have hpi : (pairWord qWord nextPkt).length ≤ inp.length := by simp [inp, pairWord_length]; omega
    omega
  have hl2 : totalLen s2 ≤ inp.length + 1 := by
    have ha := totalLen_supd s1 0 nextPkt; have hb := totalLen_supd (supd s1 0 nextPkt) 2 qWord.reverse
    have hs10 : s1 0 = pairWord qWord nextPkt := by simp [s1, supd]
    have hsp2 : supd s1 0 nextPkt 2 = [] := by simp [s1, supd, initSState]
    rw [hs10] at ha; rw [hsp2] at hb; dsimp only [s2]
    simp only [List.length_reverse, pairWord_length] at ha hb; omega
  have hl3 : totalLen s3 ≤ inp.length + 1 := by
    have ha := totalLen_supd s2 4 (nextPkt.reverse ++ s2 4)
    have hb := totalLen_supd (supd s2 4 (nextPkt.reverse ++ s2 4)) 0 []
    have hs2_4 : s2 4 = [] := by dsimp [s2, s1]; simp [supd, initSState]
    have hs2_0 : s2 0 = nextPkt := by dsimp [s2]; rw [supd_ne_s _ (by decide), supd_self_s]
    dsimp only [s3]; rw [hs2_4, List.append_nil] at ha hb ⊢
    rw [supd_ne_s _ (by decide : (0 : Fin 5) ≠ 4), hs2_0] at hb
    simp only [List.length_nil, List.length_reverse] at ha hb; omega
  have hl4 : totalLen s4 ≤ inp.length + 1 := by
    have ha := totalLen_supd s3 1 (qWord.reverse.reverse ++ s3 1)
    have hb := totalLen_supd (supd s3 1 (qWord.reverse.reverse ++ s3 1)) 2 []
    have hs3_1 : s3 1 = [] := by dsimp [s3, s2, s1]; simp [supd, initSState]
    have hs3_2 : s3 2 = qWord.reverse := by
      dsimp [s3, s2]; rw [supd_ne_s _ (by decide), supd_ne_s _ (by decide), supd_self_s]
    dsimp only [s4]; rw [hs3_1, List.append_nil, List.reverse_reverse] at ha hb ⊢
    rw [supd_ne_s _ (by decide : (2 : Fin 5) ≠ 1), hs3_2] at hb
    simp only [List.length_nil, List.length_reverse] at ha hb; omega
  have hl5 : totalLen s5 ≤ inp.length + 1 := by
    have ha := totalLen_supd s4 2 (nextPkt.reverse.reverse ++ s4 2)
    have hb := totalLen_supd (supd s4 2 (nextPkt.reverse.reverse ++ s4 2)) 4 []
    have hs4_2 : s4 2 = [] := by dsimp [s4]; rw [supd_self_s]
    have hs4_4 : s4 4 = nextPkt.reverse := by dsimp [s4, s3, s2, s1]; simp [supd, initSState]
    dsimp only [s5]; rw [hs4_2, List.append_nil, List.reverse_reverse] at ha hb ⊢
    rw [supd_ne_s _ (by decide : (4 : Fin 5) ≠ 2), hs4_4] at hb
    simp only [List.length_nil, List.length_reverse] at ha hb; omega
  have hsz : tag.length + qWord.length + nextPkt.length ≤ inp.length := by simp [inp, pairWord_length]; omega
  simp only [List.length_reverse] at h4 h5 h6
  exact (SRun.seq h1 (SRun.seq h2 (SRun.seq h3 (SRun.seq h4 (SRun.seq h5 h6))))).mono (by omega) (by omega)

private def prepFieldBlock : BinaryBlock.Block 1 := BinaryBlock.Block.branch3 (0, 3) (0, 1) (0, 1)

private def wrapCoreBlock (B : BinaryBlock.Block 1) : BinaryBlock.Block 1 :=
  prepFieldBlock.seq (B.seq ((BinaryBlock.Block.atom 2).seq (compileSProg split3SProg)))

private theorem wrapCoreBlock_pos (B : BinaryBlock.Block 1) : 0 < (wrapCoreBlock B).len := by
  simp [wrapCoreBlock, prepFieldBlock]

/-- Generalized two-phase clocked oracle-loop machine using arbitrary single-exit `Block 1` blocks
around `otmWhileEpilogue`. -/
def otmBlockWhile (blk1 blk2 : BinaryBlock.Block 1) : OracleTapeMachine.Program :=
  let epBase := blk1.len + blk2.len
  let stepEnt := BinaryBlock.entry blk2 blk1.len (BinaryBlock.exits1 epBase)
  liftBMRowsToOTM (blk1.rows 0 (BinaryBlock.exits1 epBase)) ++
  liftBMRowsToOTM (blk2.rows blk1.len (BinaryBlock.exits1 epBase)) ++
  otmWhileEpilogue stepEnt epBase

private theorem warena_initSState4 (w : Word) :
    warena (stoList (initSState 4 w)) ++ blanks 1 = SATUniversalSearch.encodeFields [w] ++ blanks 5 := by
  rw [stoList_initSState_eq, warena_cons, wslot, warena_rep_nil]
  simp only [SATUniversalSearch.encodeFields, blanks, List.append_assoc,
    show List.replicate 4 (none : BinaryMachine.Symbol) ++ List.replicate 1 none =
      List.replicate 5 none from by decide]

private theorem toTape_stoList3_pad {k : Nat} (hk : 2 ≤ k) (s : SState (k + 1))
    (hclr : ∀ i : Fin (k + 1), 3 ≤ i.val → s i = []) (nl nr : Nat) :
    BinaryMachine.toTape (rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))) =
      BinaryMachine.toTape (rView (blanks 0) (warena (stoList s) ++ blanks 1)) := by
  have hsto : ∀ n, warena (stoList s) ++ blanks (n + 1) =
      (wslot (s ⟨0, by omega⟩) ++ wslot (s ⟨1, by omega⟩) ++ wslot (s ⟨2, by omega⟩)) ++
        blanks (k - 1 + n) := by
    intro n; rw [stoList_tag3 hk s hclr]
    simp only [List.cons_append, List.nil_append, warena_cons, warena_rep_nil, blanks, List.append_assoc]
    congr 3; rw [← List.replicate_add]; congr 1; omega
  have hL := congrArg (fun l => BinaryMachine.toTape (rView (blanks nl) l)) (hsto nr)
  have hR := congrArg (fun l => BinaryMachine.toTape (rView (blanks 0) l)) (hsto 0)
  rw [hL, hR]; simp only [Nat.add_zero]
  have hne : wslot (s ⟨0, by omega⟩) ++ wslot (s ⟨1, by omega⟩) ++ wslot (s ⟨2, by omega⟩) ≠ [] := by
    cases s ⟨0, by omega⟩ <;> simp [wslot]
  obtain ⟨h, t, ht⟩ := List.exists_cons_of_ne_nil hne; rw [ht, List.cons_append, List.cons_append]
  have h1 := otm_padding_tape [] t h nl (k - 1 + nr); have h2 := otm_padding_tape [] t h 0 (k - 1)
  simpa [rView, blanks] using h1.trans h2.symm

private theorem wrapCoreBlock_exec (f : Word → Word) (B : BinaryBlock.Block 1)
    (cB dB : Nat) (_hB_pos : 0 < B.len)
    (hB : ∀ {p base exits} (L : List BinaryMachine.Symbol) (M : Nat),
      BinaryBlock.Installed B p base exits → ∀ x : Word, ∃ t M', t ≤ cB * (x.length + 10) ^ dB ∧
        ClockedSearch.Executes (BinaryMachine.step p)
          (base, L, none, SATUniversalSearch.encodeFields [x] ++ blanks M) t
          (exits 0, L, none, SATUniversalSearch.encodeFields [f x] ++ blanks M'))
    {bmProg : BinaryMachine.Program} {base epBase : Nat}
    (hInst : BinaryBlock.Installed (wrapCoreBlock B) bmProg base (BinaryBlock.exits1 epBase))
    (w tag qWord nextPkt : Word) (htag : tag.length ≤ 1)
    (hfw : f w = pairWord tag (pairWord qWord nextPkt)) :
    let sOut : SState 5 := fun i =>
      if i.val = 0 then tag else if i.val = 1 then qWord else if i.val = 2 then nextPkt else []
    ∃ T_bm wFin, T_bm ≤ 2 + cB * (w.length + 10) ^ dB + sprogStepCost 4 (20 * (f w).length + 30)
          (3 * (f w).length + 10) ∧
      ClockedSearch.Executes (BinaryMachine.step bmProg)
        (BinaryBlock.entry (wrapCoreBlock B) base (BinaryBlock.exits1 epBase),
          rView (blanks 0) (warena (stoList (initSState 4 w)) ++ blanks 1))
        T_bm (epBase, wFin) ∧
      BinaryMachine.toTape wFin =
        BinaryMachine.toTape (rView (blanks 0) (warena (stoList sOut) ++ blanks 1)) := by
  intro sOut
  have hTail1Pos : 0 < (B.seq ((BinaryBlock.Block.atom 2).seq (compileSProg split3SProg))).len := by
    simp [BinaryBlock.Block.atom_len]
  have hTail2Pos : 0 < ((BinaryBlock.Block.atom 2).seq (compileSProg split3SProg)).len := by
    simp [BinaryBlock.Block.atom_len]
  have iPrep := hInst.seq_left (Or.inr hTail1Pos); have iB := hInst.seq_right.seq_left (Or.inr hTail2Pos)
  have iAtom := hInst.seq_right.seq_right.seq_left (Or.inr split3SProg_pos)
  have iSplit := hInst.seq_right.seq_right.seq_right
  have hentW : BinaryBlock.entry (wrapCoreBlock B) base (BinaryBlock.exits1 epBase) = base :=
    BinaryBlock.entry_of_pos (wrapCoreBlock_pos B) _ _
  have hEx1 : BinaryBlock.entry (B.seq ((BinaryBlock.Block.atom 2).seq (compileSProg split3SProg)))
      (base + prepFieldBlock.len) (BinaryBlock.exits1 epBase) = base + 1 := by
    rw [BinaryBlock.entry_of_pos hTail1Pos]; simp [prepFieldBlock]
  have hExB : BinaryBlock.entry ((BinaryBlock.Block.atom 2).seq (compileSProg split3SProg))
      (base + prepFieldBlock.len + B.len) (BinaryBlock.exits1 epBase) = base + 1 + B.len := by
    rw [BinaryBlock.entry_of_pos hTail2Pos]; simp [prepFieldBlock, Nat.add_assoc]
  have hExA : BinaryBlock.entry (compileSProg split3SProg)
      (base + prepFieldBlock.len + B.len + (BinaryBlock.Block.atom 2).len)
      (BinaryBlock.exits1 epBase) = base + 1 + B.len + 1 := by
    rw [BinaryBlock.entry_of_pos split3SProg_pos]; simp [prepFieldBlock, BinaryBlock.Block.atom_len, Nat.add_assoc]
  rw [hentW, warena_initSState4]
  let M_in := match w with | [] => 4 | _ :: _ => 5
  have h1 : ClockedSearch.Executes (BinaryMachine.step bmProg)
      (base, rView (blanks 0) (SATUniversalSearch.encodeFields [w] ++ blanks 5)) 1
      (base + 1, ([], none, SATUniversalSearch.encodeFields [w] ++ blanks M_in)) := by
    cases w with
    | nil =>
        have e1 := BinaryBlock.Block.branch3_exec iPrep
          (t := ([], none, blanks 5)) (t' := ([], none, blanks 5)) rfl
        rw [BinaryBlock.exits1_app, hEx1] at e1
        simpa [prepFieldBlock, rView, SATUniversalSearch.encodeFields, blanks, M_in, List.replicate_succ] using e1
    | cons b bs =>
        have e1 := BinaryBlock.Block.branch3_exec iPrep
          (t := ([], some b, bs.map some ++ [none] ++ blanks 5))
          (t' := ([], none, some b :: (bs.map some ++ [none] ++ blanks 5)))
          (by cases b <;> rfl)
        rw [BinaryBlock.exits1_app, hEx1] at e1
        simpa [prepFieldBlock, rView, SATUniversalSearch.encodeFields, blanks, M_in, List.append_assoc] using e1
  obtain ⟨tB, M', htB, eB⟩ := hB [] M_in iB w; simp only [BinaryBlock.exits1_app, hExB] at eB
  have ha2 := BinaryBlock.Block.atom_exec iAtom
    (t := ([], none, SATUniversalSearch.encodeFields [f w] ++ blanks M'))
    (t' := BinaryMachine.right ([], none, SATUniversalSearch.encodeFields [f w] ++ blanks M')) rfl
  simp only [BinaryBlock.exits1_app, prepFieldBlock] at ha2
  have hCfgEq : BinaryMachine.toConfig (base + 1 + B.len + 1,
        BinaryMachine.right ([], none, SATUniversalSearch.encodeFields [f w] ++ blanks M')) =
      BinaryMachine.toConfig (BinaryBlock.entry (compileSProg split3SProg)
        (base + prepFieldBlock.len + B.len + (BinaryBlock.Block.atom 2).len)
        (BinaryBlock.exits1 epBase),
        rView (blanks 0) (warena (stoList (initSState 4 (f w))) ++ blanks 1)) := by
    rw [hExA, warena_initSState4]
    cases hfx : f w with
    | nil =>
        have ha := BinaryTapeCongruence.padding (base + 1 + B.len + 1) [none] [] none 0 M'
        have hb := BinaryTapeCongruence.padding (base + 1 + B.len + 1) [] [] none 0 5
        simpa [SATUniversalSearch.encodeFields, blanks, BinaryMachine.right, rView, List.replicate_succ] using
          ha.trans ((BinaryTapeCongruence.left_blanks _ 1 none []).trans hb.symm)
    | cons c cs =>
        have ha := BinaryTapeCongruence.padding (base + 1 + B.len + 1) [none] (cs.map some ++ [none]) (some c) 0 M'
        have hb := BinaryTapeCongruence.padding (base + 1 + B.len + 1) [] (cs.map some ++ [none]) (some c) 0 5
        simpa [SATUniversalSearch.encodeFields, blanks, BinaryMachine.right, rView, List.append_assoc] using
          ha.trans ((BinaryTapeCongruence.left_blanks _ 1 (some c) _).trans hb.symm)
  obtain ⟨tS, mS, htS, hmS, hsr⟩ := split3SProg_run tag qWord nextPkt htag; rw [← hfw] at hsr htS hmS
  obtain ⟨T_sp, nl', nr', hTsp, eSp⟩ := compileSProg_exec hsr iSplit 0 0
  have hTsp_le : T_sp ≤ sprogStepCost 4 (20 * (f w).length + 30) (3 * (f w).length + 10) :=
    le_trans hTsp (sprogStepCost_mono htS hmS)
  obtain ⟨cEnd, eSpTr, hCfgEnd⟩ := BinaryTapeCongruence.executes bmProg eSp hCfgEq.symm
  have hLab : cEnd.1 = epBase := (BinaryTapeCongruence.label_eq hCfgEnd).symm.trans rfl
  rcases cEnd with ⟨qEnd, wFin⟩; dsimp only at hLab; subst hLab
  have hwFin_tape : BinaryMachine.toTape wFin =
      BinaryMachine.toTape (rView (blanks 0) (warena (stoList sOut) ++ blanks 1)) := by
    have ht1 : BinaryMachine.toTape (rView (blanks nl') (warena (stoList sOut) ++ blanks (nr' + 1))) =
        BinaryMachine.toTape wFin := congrArg (fun z => z.Tape) hCfgEnd
    have hclrOut : ∀ i : Fin 5, 3 ≤ i.val → sOut i = [] := fun i hi => by dsimp [sOut]; fin_cases i <;> simp at hi ⊢
    exact ht1.symm.trans (toTape_stoList3_pad (by decide) sOut hclrOut nl' nr')
  refine ⟨1 + tB + 1 + T_sp, wFin, by omega,
    BinaryBlock.execComp (BinaryBlock.execComp (BinaryBlock.execComp h1 eB) ha2) eSpTr, hwFin_tape⟩

private theorem otmCoreWhile_exec (fInit fStep : Word → Word)
    (B1 B2 : BinaryBlock.Block 1) (c1 d1 c2 d2 : Nat)
    (hB1_pos : 0 < B1.len) (hB2_pos : 0 < B2.len)
    (hB1 : ∀ {p base exits} (L : List BinaryMachine.Symbol) (M : Nat),
      BinaryBlock.Installed B1 p base exits → ∀ x : Word, ∃ t M', t ≤ c1 * (x.length + 10) ^ d1 ∧
        ClockedSearch.Executes (BinaryMachine.step p)
          (base, L, none, SATUniversalSearch.encodeFields [x] ++ blanks M) t
          (exits 0, L, none, SATUniversalSearch.encodeFields [fInit x] ++ blanks M'))
    (hB2 : ∀ {p base exits} (L : List BinaryMachine.Symbol) (M : Nat),
      BinaryBlock.Installed B2 p base exits → ∀ x : Word, ∃ t M', t ≤ c2 * (x.length + 10) ^ d2 ∧
        ClockedSearch.Executes (BinaryMachine.step p)
          (base, L, none, SATUniversalSearch.encodeFields [x] ++ blanks M) t
          (exits 0, L, none, SATUniversalSearch.encodeFields [fStep x] ++ blanks M'))
    (A : Heller86.Oracle) (x : Word) (bOut : Bool) (N Qbd Lbd : Nat) (Inv : Nat → Word → Prop)
    (tag0 q0 pkt0 : Word) (htag0 : tag0.length ≤ 1)
    (hfInit : fInit x = pairWord tag0 (pairWord q0 pkt0))
    (hinitL : (fInit x).length ≤ Lbd)
    (hinitOut : OTMWhileDone bOut tag0 ∨ (tag0 = [false] ∧ q0.length ≤ Qbd ∧ Inv N (A q0 :: pkt0)))
    (hstep : ∀ (n : Nat) (pkt : Word), Inv n pkt → pkt.length ≤ Lbd ∧
      ∃ tag' q' nextPkt', tag'.length ≤ 1 ∧ fStep pkt = pairWord tag' (pairWord q' nextPkt') ∧
        (fStep pkt).length ≤ Lbd ∧
        OTMWhileStep bOut Qbd Inv A n tag' q' nextPkt') :
    ∃ fuel, fuel ≤ (2 + c1 * (x.length + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10)) +
        (N + 2) * (2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10) + 2 ∧
      OracleTapeMachine.evaluate (otmBlockWhile (wrapCoreBlock B1) (wrapCoreBlock B2)) A x fuel =
        some bOut := by
  let blk1 := wrapCoreBlock B1
  let blk2 := wrapCoreBlock B2
  let epBase := blk1.len + blk2.len
  let stepEnt := BinaryBlock.entry blk2 blk1.len (BinaryBlock.exits1 epBase)
  let rows1 := blk1.rows 0 (BinaryBlock.exits1 epBase)
  let rows2 := blk2.rows blk1.len (BinaryBlock.exits1 epBase)
  let pre := liftBMRowsToOTM rows1 ++ liftBMRowsToOTM rows2
  let P := otmBlockWhile blk1 blk2
  have hr1Len : rows1.length = blk1.len := blk1.rows_length _ _
  have hr2Len : rows2.length = blk2.len := blk2.rows_length _ _
  have hpreLen : pre.length = epBase := by simp [pre, liftBMRowsToOTM, epBase, hr1Len, hr2Len]
  have hP_eq : P = pre ++ otmWhileEpilogue stepEnt pre.length := by rw [hpreLen]; rfl
  have hPLen : P.length = epBase + 14 := by rw [hP_eq, List.length_append, hpreLen]; rfl
  let bmRows := rows1 ++ rows2
  let bmProg := bmRows ++ [BinaryBlock.constRow epBase 0]
  have hbmRLen : bmRows.length = epBase := by simp [bmRows, epBase, hr1Len, hr2Len]
  have hbmLen : bmProg.length ≤ epBase + 1 := by simp [bmProg, hbmRLen]
  have hbmM_halt : ∀ w, BinaryMachine.step bmProg (epBase, w) = none := by
    intro w
    have hget : bmProg[epBase]? = some (BinaryBlock.constRow epBase 0) := by
      unfold bmProg; rw [List.getElem?_append_right (by rw [hbmRLen]), hbmRLen, Nat.sub_self]; rfl
    simp [BinaryMachine.step, BinaryMachine.lookup, hget, BinaryBlock.constRow_get, BinaryMachine.action]
  have hmatch : ∀ q < epBase, P[q]? = (bmProg[q]?).map liftBMRow := by
    intro q hq; rw [hP_eq, List.getElem?_append_left (by rw [hpreLen]; exact hq)]
    have hq_bm : bmProg[q]? = bmRows[q]? := List.getElem?_append_left (by rw [hbmRLen]; exact hq)
    rw [hq_bm]; unfold pre bmRows liftBMRowsToOTM; rw [← List.map_append, List.getElem?_map]
  have hstepEnt_lt : stepEnt < P.length := by
    have : stepEnt = blk1.len := BinaryBlock.entry_of_pos (wrapCoreBlock_pos B2) _ _
    rw [this, hPLen]; dsimp [epBase]; have := wrapCoreBlock_pos B2; omega
  have hInst1 : BinaryBlock.Installed blk1 bmProg 0 (BinaryBlock.exits1 epBase) := by
    refine ⟨fun _ => by simp [BinaryBlock.exits1, bmProg, hbmRLen],
      by simp [bmProg, hbmRLen, epBase, blk1]; have := wrapCoreBlock_pos B1; omega, fun j hj => ?_⟩
    rw [Nat.zero_add]; unfold bmProg bmRows
    rw [List.getElem?_append_left (by rw [List.length_append, hr1Len, hr2Len]; omega),
      List.getElem?_append_left (by rw [hr1Len]; exact hj)]
  have hInst2 : BinaryBlock.Installed blk2 bmProg blk1.len (BinaryBlock.exits1 epBase) := by
    refine ⟨fun _ => by simp [BinaryBlock.exits1, bmProg, hbmRLen],
      by simp [bmProg, hbmRLen, epBase], fun j hj => ?_⟩
    unfold bmProg bmRows; rw [List.getElem?_append_left (by rw [List.length_append, hr1Len, hr2Len]; omega),
      List.getElem?_append_right (by rw [hr1Len]; omega), hr1Len]
    simp [rows2]
  have hEvalSOut : ∀ (tag qWord nextPkt : Word) (wFin : BinaryMachine.TapeData), BinaryMachine.toTape wFin =
        BinaryMachine.toTape (rView (blanks 0) (warena (stoList (fun i : Fin 5 =>
          if i.val = 0 then tag else if i.val = 1 then qWord
          else if i.val = 2 then nextPkt else [])) ++ blanks 1)) →
      (OTMWhileDone bOut tag → ∃ T_d ≤ 2, OracleFuel.output (OracleTapeMachine.machine P)
          (OracleTapeMachine.run P A T_d (epBase, (wFin, OracleTapeMachine.blank))) = some bOut) ∧
      (tag = [false] → ∃ wOut qT', BinaryMachine.toTape wOut = BinaryMachine.toTape (rView (blanks 0)
          (warena (stoList (initSState 4 (A qWord :: nextPkt))) ++ blanks 1)) ∧
        BinaryMachine.toTape qT' = BinaryMachine.toTape OracleTapeMachine.blank ∧
        OracleTapeMachine.run P A (7 * qWord.length + 8) (epBase, (wFin, OracleTapeMachine.blank)) =
          (stepEnt, (wOut, qT'))) := by
    intro tag qWord nextPkt wFin hwFin
    let sOut : SState 5 := fun i =>
      if i.val = 0 then tag else if i.val = 1 then qWord else if i.val = 2 then nextPkt else []
    have hclr : ∀ i : Fin 5, 3 ≤ i.val → sOut i = [] := fun i hi => by dsimp [sOut]; fin_cases i <;> simp at hi ⊢
    have hep := otmWhileEpilogue_exec_step P pre stepEnt hP_eq hstepEnt_lt A (by decide) sOut 0 0 hclr
    rw [hpreLen] at hep
    have hs0 : sOut ⟨0, by omega⟩ = tag := rfl
    have hs1 : sOut ⟨1, by omega⟩ = qWord := rfl
    have hs2 : sOut ⟨2, by omega⟩ = nextPkt := rfl
    rw [hs0, hs1, hs2] at hep
    constructor
    · intro hdone
      rcases hdone with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
      · have hcong := otm_run_toTape_congr P A 2 (epBase, (wFin, OracleTapeMachine.blank))
          (epBase, (rView (blanks 0) (warena (stoList sOut) ++ blanks 1), OracleTapeMachine.blank))
          rfl hwFin rfl
        exact ⟨2, by omega, hcong.2.2.2.trans (hep.1 h0)⟩
      · have hcong := otm_run_toTape_congr P A 1 (epBase, (wFin, OracleTapeMachine.blank))
          (epBase, (rView (blanks 0) (warena (stoList sOut) ++ blanks 1), OracleTapeMachine.blank))
          rfl hwFin rfl
        exact ⟨1, by omega, hcong.2.2.2.trans (hep.2.1 h1)⟩
    · intro htag
      obtain ⟨wOut, qT', hwO, hqO, hrunE⟩ := hep.2.2 htag
      have hcong := otm_run_toTape_congr P A (7 * qWord.length + 8) (epBase, (wFin, OracleTapeMachine.blank))
        (epBase, (rView (blanks 0) (warena (stoList sOut) ++ blanks 1), OracleTapeMachine.blank))
        rfl hwFin rfl
      rw [hrunE] at hcong
      set r1 := OracleTapeMachine.run P A (7 * qWord.length + 8) (epBase, (wFin, OracleTapeMachine.blank))
      refine ⟨r1.2.1, r1.2.2, hcong.2.1.trans hwO, hcong.2.2.1.trans hqO, ?_⟩; exact Prod.ext hcong.1 rfl
  have hLoop : ∀ (n : Nat) (pkt : Word), Inv n pkt → ∃ fuel, fuel ≤ (n + 1) * (2 + c2 * (Lbd + 10) ^ d2 +
          sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10) ∧
        OracleFuel.output (OracleTapeMachine.machine P) (OracleTapeMachine.run P A fuel
            (stepEnt, (rView (blanks 0) (warena (stoList (initSState 4 pkt)) ++ blanks 1),
              OracleTapeMachine.blank))) = some bOut := by
    intro n
    have hstep_lt : stepEnt < epBase := by
      have h2p : 0 < blk2.len := wrapCoreBlock_pos B2
      change BinaryBlock.entry blk2 blk1.len (BinaryBlock.exits1 epBase) < epBase
      rw [BinaryBlock.entry_of_pos h2p]; dsimp [epBase]; omega
    induction n with
    | zero =>
        intro pkt hinv; obtain ⟨hpkt_le, tag', q', nextPkt', htag', hf', hfl', hdone'⟩ := hstep 0 pkt hinv
        obtain ⟨T_bm, wFin, hTbm, hex, hwFin⟩ :=
          wrapCoreBlock_exec fStep B2 c2 d2 hB2_pos hB2 hInst2 pkt tag' q' nextPkt' htag' hf'
        have hrun := otm_run_of_bm_executes A (by rw [hPLen]; omega) hbmLen hmatch hbmM_halt
          hstep_lt hex OracleTapeMachine.blank
        obtain ⟨T_d, hTd, hout⟩ := (hEvalSOut tag' q' nextPkt' wFin hwFin).1 hdone'
        have hT1 : T_bm ≤ 2 + c2 * (Lbd + 10) ^ d2 +
            sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) := by
          have hp := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left (show pkt.length + 10 ≤ Lbd + 10 by omega) d2)
          have hs := sprogStepCost_mono (k := 4) (show 20 * (fStep pkt).length + 30 ≤ 20 * Lbd + 30 by omega)
            (show 3 * (fStep pkt).length + 10 ≤ 3 * Lbd + 10 by omega)
          omega
        refine ⟨T_bm + T_d, by rw [Nat.one_mul]; omega, ?_⟩
        rw [otm_run_add, hrun]; exact hout
    | succ n' ih =>
        intro pkt hinv; obtain ⟨hpkt_le, tag', q', nextPkt', htag', hf', hfl', hnext⟩ := hstep (n' + 1) pkt hinv
        obtain ⟨T_bm, wFin, hTbm, hex, hwFin⟩ :=
          wrapCoreBlock_exec fStep B2 c2 d2 hB2_pos hB2 hInst2 pkt tag' q' nextPkt' htag' hf'
        have hrun := otm_run_of_bm_executes A (by rw [hPLen]; omega) hbmLen hmatch hbmM_halt
          hstep_lt hex OracleTapeMachine.blank
        have hT1 : T_bm ≤ 2 + c2 * (Lbd + 10) ^ d2 +
            sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) := by
          have hp := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left (show pkt.length + 10 ≤ Lbd + 10 by omega) d2)
          have hs := sprogStepCost_mono (k := 4) (show 20 * (fStep pkt).length + 30 ≤ 20 * Lbd + 30 by omega)
            (show 3 * (fStep pkt).length + 10 ≤ 3 * Lbd + 10 by omega)
          omega
        rcases hnext with hdone' | ⟨htagEq, hqlen, hinv'⟩
        · obtain ⟨T_d, hTd, hout⟩ := (hEvalSOut tag' q' nextPkt' wFin hwFin).1 hdone'
          have h1 : T_bm + T_d ≤ 1 * (2 + c2 * (Lbd + 10) ^ d2 +
              sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10) := by
            rw [Nat.one_mul]; omega
          have h2 : 1 * (2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10) ≤
              (n' + 1 + 1) * (2 + c2 * (Lbd + 10) ^ d2 +
              sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10) :=
            Nat.mul_le_mul_right _ (by omega)
          refine ⟨T_bm + T_d, le_trans h1 h2, ?_⟩; rw [otm_run_add, hrun]; exact hout
        · obtain ⟨wOut, qT', hwOut, hqT', hrunE⟩ :=
            (hEvalSOut tag' q' nextPkt' wFin hwFin).2 htagEq
          obtain ⟨fuel', hfuel', hout'⟩ := ih (A q' :: nextPkt') hinv'
          have hcong := otm_run_toTape_congr P A fuel' (stepEnt, (wOut, qT'))
            (stepEnt, (rView (blanks 0) (warena (stoList (initSState 4 (A q' :: nextPkt'))) ++ blanks 1),
              OracleTapeMachine.blank))
            rfl hwOut hqT'
          refine ⟨T_bm + (7 * q'.length + 8) + fuel', ?_, ?_⟩
          · rw [show (n' + 1 + 1) * (2 + c2 * (Lbd + 10) ^ d2 +
                sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10) =
                (n' + 1) * (2 + c2 * (Lbd + 10) ^ d2 +
                  sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10) +
                (2 + c2 * (Lbd + 10) ^ d2 +
                  sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10) from Nat.succ_mul _ _]
            have hq7 : 7 * q'.length + 8 ≤ 7 * Qbd + 10 := by omega
            omega
          · rw [otm_run_add, otm_run_add, hrun, hrunE, hcong.2.2.2]; exact hout'
  obtain ⟨T_bm0, wFin0, hTbm0, hex0, hwFin0⟩ :=
    wrapCoreBlock_exec fInit B1 c1 d1 hB1_pos hB1 hInst1 x tag0 q0 pkt0 htag0 hfInit
  have hent0 : BinaryBlock.entry blk1 0 (BinaryBlock.exits1 epBase) = 0 :=
    BinaryBlock.entry_of_pos (wrapCoreBlock_pos B1) _ _
  have hlt0 : BinaryBlock.entry blk1 0 (BinaryBlock.exits1 epBase) < epBase := by
    have h1p : 0 < blk1.len := wrapCoreBlock_pos B1; rw [hent0]; dsimp [epBase]; omega
  have hrun0 := otm_run_of_bm_executes A (by rw [hPLen]; omega) hbmLen hmatch hbmM_halt
    hlt0 hex0 OracleTapeMachine.blank
  rw [hent0] at hrun0
  have hstart : ∀ t, OracleFuel.output (OracleTapeMachine.machine P) (OracleTapeMachine.run P A t
        (0, (rView (blanks 0) (warena (stoList (initSState 4 x)) ++ blanks 1), OracleTapeMachine.blank))) =
      OracleTapeMachine.evaluate P A x t := fun t =>
    (otm_run_toTape_congr P A t
      (0, (rView (blanks 0) (warena (stoList (initSState 4 x)) ++ blanks 1), OracleTapeMachine.blank))
      (OracleTapeMachine.initial x) rfl (toTape_initial_eq_initSState 4 x).symm rfl).2.2.2
  have hT0 : T_bm0 ≤ 2 + c1 * (x.length + 10) ^ d1 +
      sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) :=
    le_trans hTbm0 (Nat.add_le_add_left (sprogStepCost_mono (k := 4)
      (show 20 * (fInit x).length + 30 ≤ 20 * Lbd + 30 by omega)
      (show 3 * (fInit x).length + 10 ≤ 3 * Lbd + 10 by omega)) _)
  rcases hinitOut with hdone0 | ⟨htag0Eq, hq0len, hinv0⟩
  · obtain ⟨T_d0, hTd0, hout0⟩ := (hEvalSOut tag0 q0 pkt0 wFin0 hwFin0).1 hdone0
    refine ⟨T_bm0 + T_d0, by omega, ?_⟩
    rw [← hstart, otm_run_add, hrun0]; exact hout0
  · obtain ⟨wOut0, qT0, hwOut0, hqT0, hrunE0⟩ :=
      (hEvalSOut tag0 q0 pkt0 wFin0 hwFin0).2 htag0Eq
    obtain ⟨fuel', hfuel', hout'⟩ := hLoop N (A q0 :: pkt0) hinv0
    have hcong := otm_run_toTape_congr P A fuel' (stepEnt, (wOut0, qT0))
      (stepEnt, (rView (blanks 0) (warena (stoList (initSState 4 (A q0 :: pkt0))) ++ blanks 1),
        OracleTapeMachine.blank))
      rfl hwOut0 hqT0
    refine ⟨T_bm0 + (7 * q0.length + 8) + fuel', ?_, ?_⟩
    · have hq7 : 7 * q0.length + 8 ≤ 7 * Qbd + 10 := by omega
      rw [show N + 2 = (N + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
    · rw [← hstart, otm_run_add, otm_run_add, hrun0, hrunE0, hcong.2.2.2]; exact hout'

/-- Extract oracle query word from an encoded `OracleTapeMachine` configuration. -/
def otmQueryWordW (cfgW : Word) : Word := extractTapeWordW (sndWord (sndWord cfgW))

/-- `otmQueryWordW` lies in `CorePolyTimeFn`. -/
theorem core_otmQueryWordW : CorePolyTimeFn otmQueryWordW :=
  let hq := core_snd_of core_snd
  (core_comp core_extractTapeWord
    (core_append (core_fst_of (core_snd_of hq)) (core_snd_of (core_snd_of hq)))).of_eq fun _ => rfl

private theorem foldl_readPrefix_nil_loc (xs revOut u : Word) :
    xs.foldl (fun a b => readPrefixStep b a u) (pairWord [] revOut) = pairWord [] revOut := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.foldl_cons, readPrefixStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]; exact ih

private theorem foldl_readPrefix_enc_loc : ∀ (s0 xs0 revOut0 u0 : Word) (ss0 : List BinaryMachine.Symbol),
    s0 = encSymList ss0 → ss0.length ≤ xs0.length →
    xs0.foldl (fun a b => readPrefixStep b a u0) (pairWord s0 revOut0) =
      pairWord [] ((readTapePrefix ss0).reverse ++ revOut0)
  | _, xs0, revOut0, u0, [], rfl, _ => by
      simpa [encSymList, readTapePrefix] using foldl_readPrefix_nil_loc xs0 revOut0 u0
  | _, _ :: xs, revOut0, u0, none :: ts, rfl, _ => by
      have hst : ∀ c, readPrefixStep c (pairWord (encSymList (none :: ts)) revOut0) u0 = pairWord [] revOut0 :=
        fun _ => by simp [encSymList, encSym, readPrefixStep]
      rw [List.foldl_cons, hst]; simpa [readTapePrefix] using foldl_readPrefix_nil_loc xs revOut0 u0
  | _, _ :: xs, revOut0, u0, some b :: ss, rfl, hl => by
      have hst : ∀ c, readPrefixStep c (pairWord (encSymList (some b :: ss)) revOut0) u0 =
          pairWord (encSymList ss) (b :: revOut0) := fun _ => by cases b <;> simp [encSymList, encSym, readPrefixStep]
      rw [List.foldl_cons, hst, foldl_readPrefix_enc_loc _ xs (b :: revOut0) u0 ss rfl (by simp at hl; omega)]
      simp [readTapePrefix, List.reverse_cons, List.append_assoc]

private theorem extractTapeWordW_enc_loc (t : BinaryMachine.TapeData) :
    extractTapeWordW (encTapeW t) = OracleTapeMachine.queryWord t := by
  unfold extractTapeWordW encTapeW OracleTapeMachine.queryWord; simp only [fstWord_pairWord, sndWord_pairWord]
  have hst : encSym t.2.1 ++ encSymList t.2.2 = encSymList (t.2.1 :: t.2.2) := rfl
  rw [hst, foldl_readPrefix_enc_loc _ _ [] _ (t.2.1 :: t.2.2) rfl (by simp [encSymList_length]),
    sndWord_pairWord, List.append_nil, List.reverse_reverse]
  clear hst; induction (t.2.1 :: t.2.2) with
  | nil => rfl | cons s ss ih => cases s <;> simp [readTapePrefix, OracleTapeMachine.readQuery, ih]

/-- Correctness of `otmQueryWordW (encOTMCfg c)`. -/
theorem otmQueryWordW_enc (c : OracleTapeMachine.Config) :
    otmQueryWordW (encOTMCfg c) = OracleTapeMachine.queryWord c.2.2 := by
  simp only [otmQueryWordW, encOTMCfg, sndWord_pairWord]; exact extractTapeWordW_enc_loc c.2.2

/-- Soundness of `otmStepW` supplied with an external oracle answer bit. -/
theorem otmStepW_enc_of_oracle (p : OracleTapeMachine.Program) (A : Heller86.Oracle)
    (bAns : Bool) (c : OracleTapeMachine.Config)
    (hb : otmIsQueryW p (encOTMCfg c) = true → bAns = A (OracleTapeMachine.queryWord c.2.2)) :
    otmStepW p (fun flag _ => flag.headD false) [bAns] (encOTMCfg c) =
      encOTMCfg (OracleTapeMachine.run p A 1 c) := by
  rw [otmStepW_enc]; apply congrArg encOTMCfg; dsimp only [OracleTapeMachine.run]
  cases hm : OracleTapeMachine.machine p c with
  | halt _ | step _ => rfl
  | query q next =>
      have hq : q = OracleTapeMachine.queryWord c.2.2 := by
        unfold OracleTapeMachine.machine at hm; cases hl : OracleTapeMachine.lookup p c with
        | none => simp [hl] at hm
        | some ins =>
            simp only [hl] at hm
            by_cases h0 : ins.2.2 = 0
            · simp [h0] at hm
            · by_cases h11 : ins.2.2 = 11
              · simp only [h11, show (11 = 0) = False from by decide, ↓reduceIte] at hm
                by_cases hv : ins.1 < p.length ∧ ins.2.1 < p.length
                · simp only [hv, and_self, ↓reduceIte] at hm
                  exact (OracleFuel.Instruction.query.inj hm).1.symm
                · simp [hv] at hm
              · simp only [h0, h11, ↓reduceIte] at hm
                by_cases hlt : ins.1 < p.length
                · simp only [hlt, ↓reduceIte] at hm
                  cases hord : OracleTapeMachine.ordinary ins.2.2 c.2 <;> simp [hord] at hm
                · simp [hlt] at hm
      subst hq; rw [hb (by rw [otmIsQueryW_enc, hm])]; rfl

/-- List reversal closure for `CorePolyTimeFn`. -/
theorem core_reverse_of_local {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => (f u).reverse) := by
  have wf := Classical.choice hf
  let st : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  let hacc := core_fst_of core_snd; let hrem := core_fst_of hacc; let hout := core_snd_of hacc
  have hst : CorePolyTimeFn
      (fun p => st ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite hrem (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [st]
      rcases fstWord (fstWord (sndWord p)) with _ | ⟨_ | _, _⟩ <;> simp
  have hloop := core_loopBits_bounded (stepFn := st) hf (core_pair hf (core_const [])) hst
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (f u).length)
    (3 * wf.coeff + 2) wf.deg (fun u => ⟨f u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, ha, hl⟩ => by
      subst ha; have hfl := wf.len_le u; have h1p := Nat.one_le_pow wf.deg (u.length + 1) (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length]; nlinarith, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [st], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp [st], by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfd : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => st b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with | nil => rfl | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h; cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, st, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]; simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun u => by
    rw [hfd (f u) (f u) [] u rfl, sndWord_pairWord, List.append_nil]

/-- Prefix drop closure for `CorePolyTimeFn`. -/
theorem core_dropW_of {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => (f u).drop (g u).length) := by
  have wf := Classical.choice hf
  refine (core_loopBits_bounded (stepFn := fun _ acc _ => acc.tail) hg hf (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (f u).length) wf.coeff wf.deg (fun _ => le_rfl)
    (fun u _ acc hle => ⟨le_trans hle (wf.len_le u), le_trans (by cases acc <;> simp) hle⟩)).of_eq fun u => ?_
  have hfDrop : ∀ (k w : Word), k.foldl (fun a _ => a.tail) w = w.drop k.length := by
    intro k; induction k with
    | nil => intro _; simp
    | cons _ xs ih =>
        intro w; have hwt : w.tail.drop xs.length = w.drop (xs.length + 1) := by cases w <;> simp
        simp [List.foldl_cons, ih w.tail, hwt]
  exact hfDrop (g u) (f u)

/-- Prefix take closure for `CorePolyTimeFn`. -/
theorem core_takeW_of {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => (f u).take (g u).length) := by
  have wg := Classical.choice hg
  let st : Bool → Word → Word → Word := fun b acc _ =>
    if (sndWord acc).isEmpty then acc else pairWord (b :: fstWord acc) (sndWord acc).tail
  let hacc := core_fst_of core_snd; let hout := core_fst_of hacc; let hrem := core_snd_of hacc
  have hst : CorePolyTimeFn
      (fun p => st ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair
      (core_ite core_fst (core_consBit_of hout true) (core_consBit_of hout false))
      (core_tailW_of hrem))).of_eq fun p => by
      dsimp only [st]
      rcases fstWord p with _ | ⟨_ | _, _⟩ <;> rcases sndWord (fstWord (sndWord p)) with _ | ⟨_, _⟩ <;> simp
  have hl := core_loopBits_bounded (stepFn := st) hf (core_pair (core_const []) hg) hst
    (fun u acc => ∃ out rem, acc = pairWord out rem ∧ out.length + rem.length ≤ (g u).length)
    (2 * wg.coeff + 2) wg.deg (fun _ => ⟨[], g _, rfl, Nat.zero_add _ ▸ le_rfl⟩)
    (fun u b _ ⟨out, rem, ha, hlen⟩ => by
      subst ha; have hg' := wg.len_le u; have h1p := Nat.one_le_pow wg.deg (u.length + 1) (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; nlinarith, ?_⟩
      cases rem with
      | nil => exact ⟨out, [], by simp [st], hlen⟩
      | cons _ rs => exact ⟨b :: out, rs, by simp [st], by simp only [List.length_cons] at hlen ⊢; omega⟩)
  refine (core_reverse_of_local (core_fst_of hl)).of_eq fun u => ?_
  have hfd_nil : ∀ (xs revA : Word), xs.foldl (fun a b => st b a u) (pairWord revA []) = pairWord revA [] := by
    intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih =>
      intro revA; simpa [List.foldl_cons, st] using ih revA
  have hfd : ∀ (xs revA rem : Word), xs.foldl (fun a b => st b a u) (pairWord revA rem) =
      pairWord ((xs.take rem.length).reverse ++ revA) (rem.drop xs.length) := by
    intro xs; induction xs with
    | nil => intro _ _; simp
    | cons b xs ih =>
        intro revA rem; cases rem with
        | nil => simpa using hfd_nil (b :: xs) revA
        | cons _ rs =>
            simp only [List.foldl_cons, st, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons, List.take_succ_cons,
              List.reverse_cons, List.append_assoc, List.singleton_append, List.drop_succ_cons]
            exact ih (b :: revA) rs
  rw [congrArg (fun w => (fstWord w).reverse) (hfd (f u) [] (g u)), fstWord_pairWord,
    List.append_nil, List.reverse_reverse]

/-- Bitwise XOR closure for `CorePolyTimeFn`. -/
theorem core_xorWord_of {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => Heller86.xorWord (f u) (g u)) := by
  have wg := Classical.choice hg
  let st : Bool → Word → Word → Word := fun a acc _ =>
    if (sndWord acc).isEmpty then acc
    else pairWord (xor a ((sndWord acc).headD false) :: fstWord acc) (sndWord acc).tail
  let hacc := core_fst_of core_snd; let hout := core_fst_of hacc; let hrem := core_snd_of hacc
  have hst : CorePolyTimeFn
      (fun p => st ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair
      (core_ite core_fst (core_ite hrem (core_consBit_of hout false) (core_consBit_of hout true))
        (core_ite hrem (core_consBit_of hout true) (core_consBit_of hout false)))
      (core_tailW_of hrem))).of_eq fun p => by
      dsimp only [st]
      rcases fstWord p with _ | ⟨_ | _, _⟩ <;> rcases sndWord (fstWord (sndWord p)) with _ | ⟨_ | _, _⟩ <;> simp
  have hl := core_loopBits_bounded (stepFn := st) hf (core_pair (core_const []) hg) hst
    (fun u acc => ∃ out rem, acc = pairWord out rem ∧ out.length + rem.length ≤ (g u).length)
    (2 * wg.coeff + 2) wg.deg (fun _ => ⟨[], g _, rfl, Nat.zero_add _ ▸ le_rfl⟩)
    (fun u a _ ⟨out, rem, ha, hlen⟩ => by
      subst ha; have hg' := wg.len_le u; have h1p := Nat.one_le_pow wg.deg (u.length + 1) (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; nlinarith, ?_⟩
      cases rem with
      | nil => exact ⟨out, [], by simp [st], hlen⟩
      | cons b rs =>
          exact ⟨xor a b :: out, rs, by simp [st], by simp only [List.length_cons] at hlen ⊢; omega⟩)
  refine (core_reverse_of_local (core_fst_of hl)).of_eq fun u => ?_
  have hfd_nil : ∀ (xs revA : Word), xs.foldl (fun a b => st b a u) (pairWord revA []) = pairWord revA [] := by
    intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih =>
      intro revA; simpa [List.foldl_cons, st] using ih revA
  have hfd : ∀ (xs revA rem : Word), xs.foldl (fun a b => st b a u) (pairWord revA rem) =
      pairWord ((Heller86.xorWord xs rem).reverse ++ revA) (rem.drop xs.length) := by
    intro xs; induction xs with
    | nil => intro _ _; simp [Heller86.xorWord]
    | cons a xs ih =>
        intro revA rem; cases rem with
        | nil => simpa [Heller86.xorWord] using hfd_nil (a :: xs) revA
        | cons b rs =>
            have hst1 : st a (pairWord revA (b :: rs)) u = pairWord (xor a b :: revA) rs := by simp [st]
            rw [List.foldl_cons, hst1]
            simp only [Heller86.xorWord, List.zipWith_cons_cons, List.reverse_cons,
              List.append_assoc, List.singleton_append, List.length_cons, List.drop_succ_cons]
            exact ih (xor a b :: revA) rs
  rw [congrArg (fun w => (fstWord w).reverse) (hfd (f u) [] (g u)), fstWord_pairWord,
    List.append_nil, List.reverse_reverse]

private def decBinStep (b : Bool) (acc : Word) : Word :=
  if (fstWord acc).isEmpty then pairWord [] (b :: sndWord acc)
  else if b then pairWord [] (false :: sndWord acc) else pairWord [true] (true :: sndWord acc)

/-- Fixed-width binary word decrement (LSB first). -/
def decBinWord (w : Word) : Word :=
  (sndWord (w.foldl (fun a b => decBinStep b a) (pairWord [true] []))).reverse

private theorem decBinFold_shift : ∀ (w f s rem : Word),
    w.foldl (fun a b => decBinStep b a) (pairWord f (s ++ rem)) =
      let res := w.foldl (fun a b => decBinStep b a) (pairWord f s)
      pairWord (fstWord res) (sndWord res ++ rem)
  | [], _, _, _ => by simp
  | b :: bs, f, s, rem => by
      cases f with
      | nil =>
          have h1 : decBinStep b (pairWord [] (s ++ rem)) = pairWord [] ((b :: s) ++ rem) := rfl
          have h2 : decBinStep b (pairWord [] s) = pairWord [] (b :: s) := rfl
          rw [List.foldl_cons, h1]; conv_rhs => rw [List.foldl_cons, h2]
          exact decBinFold_shift bs [] (b :: s) rem
      | cons a as =>
          cases b with
          | false =>
              have h1 : ∀ t, decBinStep false (pairWord (a :: as) t) = pairWord [true] (true :: t) :=
                fun _ => by simp [decBinStep]
              rw [List.foldl_cons, h1]; conv_rhs => rw [List.foldl_cons, h1]
              exact decBinFold_shift bs [true] (true :: s) rem
          | true =>
              have h1 : ∀ t, decBinStep true (pairWord (a :: as) t) = pairWord [] (false :: t) :=
                fun _ => by simp [decBinStep]
              rw [List.foldl_cons, h1]; conv_rhs => rw [List.foldl_cons, h1]
              exact decBinFold_shift bs [] (false :: s) rem

private theorem decBinFold_nil : ∀ (w rem : Word),
    w.foldl (fun a b => decBinStep b a) (pairWord [] rem) = pairWord [] (w.reverse ++ rem)
  | [], _ => by simp
  | b :: bs, rem => by
      have h1 : decBinStep b (pairWord [] rem) = pairWord [] (b :: rem) := rfl
      rw [List.foldl_cons, h1, decBinFold_nil bs (b :: rem)]; simp [List.reverse_cons, List.append_assoc]

private theorem decBinWord_true (bs : Word) : decBinWord (true :: bs) = false :: bs := by
  have hst : (true :: bs).foldl (fun a b => decBinStep b a) (pairWord [true] []) =
      bs.foldl (fun a b => decBinStep b a) (pairWord [] [false]) := rfl
  rw [decBinWord, hst, decBinFold_nil bs [false], sndWord_pairWord]; simp

private theorem decBinWord_false (bs : Word) : decBinWord (false :: bs) = true :: decBinWord bs := by
  have hst : (false :: bs).foldl (fun a b => decBinStep b a) (pairWord [true] []) =
      bs.foldl (fun a b => decBinStep b a) (pairWord [true] ([] ++ [true])) := rfl
  rw [decBinWord, hst, decBinFold_shift bs [true] [] [true], sndWord_pairWord]; simp [decBinWord]

/-- `decBinWord` preserves binary word length. -/
theorem decBinWord_length (w : Word) : (decBinWord w).length = w.length := by
  induction w with | nil => rfl | cons b _ ih => cases b <;> simp [decBinWord_true, decBinWord_false, ih]

/-- `decBinWord` closure for `CorePolyTimeFn`. -/
theorem core_decBinWord_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => decBinWord (f u)) := by
  have wf := Classical.choice hf
  let st : Bool → Word → Word → Word := fun _ acc _ =>
    if (sndWord acc).isEmpty then acc
    else pairWord (decBinStep ((sndWord acc).headD false) (fstWord acc)) (sndWord acc).tail
  let hacc := core_fst_of core_snd; let hres := core_fst_of hacc; let hrem := core_snd_of hacc
  let hbr := core_fst_of hres; let hout := core_snd_of hres
  have hst : CorePolyTimeFn
      (fun p => st ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair
      (core_ite (core_isNil_of hbr)
        (core_pair (core_const []) (core_ite hrem (core_consBit_of hout true) (core_consBit_of hout false)))
        (core_ite hrem (core_pair (core_const []) (core_consBit_of hout false))
          (core_pair (core_const [true]) (core_consBit_of hout true))))
      (core_tailW_of hrem))).of_eq fun p => by
      dsimp only [st, decBinStep]
      rcases sndWord (fstWord (sndWord p)) with _ | ⟨_ | _, _⟩ <;>
        rcases fstWord (fstWord (fstWord (sndWord p))) with _ | ⟨_, _⟩ <;> simp
  have hloop := core_loopBits_bounded (stepFn := st) hf
    (core_pair (core_const (pairWord [true] [])) hf) hst
    (fun u acc => ∃ br out rem, acc = pairWord (pairWord br out) rem ∧
      br.length ≤ 1 ∧ out.length + rem.length ≤ (f u).length)
    (4 * wf.coeff + 10) wf.deg (fun _ => ⟨[true], [], f _, rfl, le_rfl, by simp⟩)
    (fun u _ _ ⟨br, out, rem, ha, h1, h2⟩ => by
      subst ha; have hf' := wf.len_le u; have h1p := Nat.one_le_pow wf.deg (u.length + 1) (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length, pairWord_length]; nlinarith, ?_⟩
      cases rem with
      | nil => exact ⟨br, out, [], by simp [st], h1, h2⟩
      | cons b rs =>
          simp only [st, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.headD_cons, List.tail_cons, decBinStep]
          cases br <;> cases b <;>
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] <;>
            exact ⟨_, _, rs, rfl, by simp, by simp only [List.length_cons] at h2 ⊢; omega⟩)
  have hfd : ∀ (xs rem br out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => st b a u) (pairWord (pairWord br out) rem) =
        pairWord (rem.foldl (fun a b => decBinStep b a) (pairWord br out)) [] := by
    intro xs; induction xs with
    | nil => intro rem br out u h; cases rem with | nil => rfl | cons _ _ => simp at h
    | cons c xs ih =>
        intro rem br out u h; cases rem with
        | nil => simp at h
        | cons b rs =>
            have hst1 : st c (pairWord (pairWord br out) (b :: rs)) u =
                pairWord (decBinStep b (pairWord br out)) rs := by simp [st]
            have hsp : ∃ br' out', decBinStep b (pairWord br out) = pairWord br' out' := by
              cases br with
              | nil => exact ⟨[], b :: out, by simp [decBinStep]⟩
              | cons _ _ => cases b with
                | false => exact ⟨[true], true :: out, by simp [decBinStep]⟩
                | true => exact ⟨[], false :: out, by simp [decBinStep]⟩
            obtain ⟨br', out', hbo⟩ := hsp
            rw [List.foldl_cons, hst1, hbo]; conv_rhs => rw [List.foldl_cons, hbo]
            exact ih rs br' out' u (Nat.succ.inj h)
  exact (core_reverse_of_local (core_snd_of (core_fst_of hloop))).of_eq fun u => by
    have hfl := congrArg (fun w => (sndWord (fstWord w)).reverse) (hfd (f u) (f u) [true] [] u rfl)
    simpa [decBinWord] using hfl

/-- All-false check on a `CorePolyTimeFn` word lies in `CorePolyTimeFn`. -/
theorem core_isZeroBin_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).all (!·)]) := by
  let st : Bool → Word → Word → Word := fun b acc _ => if b then [false] else acc
  have hst : CorePolyTimeFn
      (fun p => st ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite core_fst (core_const [false]) (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [st]; rcases fstWord p with _ | ⟨_ | _, _⟩ <;> simp
  refine (core_loopBits_bounded (stepFn := st) hf (core_const [true]) hst (fun _ acc => acc.length ≤ 1) 1 0
    (fun _ => le_rfl) (fun _ b _ hle => ⟨le_trans hle (by simp),
      by cases b with | false => exact hle | true => simp [st]⟩)).of_eq
    fun u => ?_
  have hf_all : ∀ (w : Word) (a : Bool),
      w.foldl (fun (acc : Word) (b : Bool) => st b acc u) [a] = [a && w.all (!·)] := by
    intro w; induction w with
    | nil => intro _; simp
    | cons b _ ih => intro _; cases b <;> simp [st, List.foldl_cons, ih]
  exact hf_all (f u) true

/-- Arithmetic decrement identity for `Heller86.natOfWord (decBinWord w)`. -/
theorem natOfWord_decBinWord {w : Word} (hz : w.all (!·) = false) :
    Heller86.natOfWord (decBinWord w) + 1 = Heller86.natOfWord w := by
  induction w with
  | nil => simp at hz
  | cons b bs ih => cases b with
    | false =>
        simp only [List.all_cons, Bool.not_false, Bool.true_and] at hz
        have hih := ih hz
        simp [decBinWord_false, Heller86.natOfWord]; omega
    | true => simp [decBinWord_true, Heller86.natOfWord]; omega

/-- All-false word equivalence `w.all (!·) = true ↔ natOfWord w = 0`. -/
theorem all_not_eq_true_iff_natOfWord_zero (w : Word) :
    w.all (!·) = true ↔ Heller86.natOfWord w = 0 := by
  induction w with | nil => simp [Heller86.natOfWord] | cons b _ ih => cases b <;> simp [Heller86.natOfWord, ih]

/-- All-true `m`-bit word represents `2 ^ m - 1`. -/
theorem natOfWord_replicate_true (m : Nat) :
    Heller86.natOfWord (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have := Nat.one_le_pow m 2 (by decide)
      simp [List.replicate_succ, Heller86.natOfWord, ih, Nat.pow_succ]; omega

/-- Unary polynomial clock budget `c * (|(f u)| + 2) ^ d` lies in `CorePolyTimeFn`. -/
theorem core_polyBudget_mul (c d : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (c * ((f u).length + 2) ^ d) true) := by
  cases c with
  | zero => exact (core_const []).of_eq fun _ => by simp
  | succ c' =>
      exact (core_polyBudget_of (core_const (List.replicate c' true)) (core_consBit_of hf true) d).of_eq
        fun _ => by simp [List.length_cons, List.length_replicate]

/-- Initial encoded configuration on `fstWord inp` lies in `CorePolyTimeFn`. -/
theorem core_otmInitFst :
    CorePolyTimeFn (fun inp => encOTMCfg (OracleTapeMachine.initial (fstWord inp))) :=
  (core_pair (core_const []) (core_pair (core_snd_of (core_comp core_initCfgW core_fst))
    (core_const (encTapeW OracleTapeMachine.blank)))).of_eq fun _ => by
    simp [encOTMCfg, encTapeW, encCfg, OracleTapeMachine.initial]

/-- Single encoded OTM step driven by `pkt.headD false` lies in `CorePolyTimeFn`. -/
theorem core_otmStepHead (p : OracleTapeMachine.Program) :
    CorePolyTimeFn
      (fun pkt => otmStepW p (fun flag _ => flag.headD false) [pkt.headD false] (sndWord (sndWord pkt))) :=
  have hO' : CorePolyTimeFn (fun z => [(fun flag _ : Word => flag.headD false) (fstWord z) (sndWord z)]) :=
    (core_ite core_fst (core_const [true]) (core_const [false])).of_eq fun z => by
      rcases fstWord z with _ | ⟨_ | _, _⟩ <;> simp
  have hflag : CorePolyTimeFn (fun pkt : Word => [pkt.headD false]) :=
    (core_ite core_id (core_const [true]) (core_const [false])).of_eq fun pkt => by
      cases pkt with | nil => rfl | cons b _ => cases b <;> rfl
  core_comp (core_otmStepW_local p hO') (core_pair hflag (core_snd_of (core_snd_of core_id)))

/-- Combined encoded length and query-word properties along `OracleTapeMachine.run`. -/
theorem otmCfgAt_prop (p : OracleTapeMachine.Program) (A : Heller86.Oracle) (x : Word)
    (m M : Nat) (hm : m ≤ M) :
    let c := OracleTapeMachine.run p A m (OracleTapeMachine.initial x)
    (encOTMCfg c).length ≤ 2 * p.length + 8 * (x.length + m) + 40 ∧
    otmQueryWordW (encOTMCfg c) = OracleTapeMachine.queryWord c.2.2 ∧
    (otmQueryWordW (encOTMCfg c)).length ≤ x.length + M + 1 := by
  have hinit_sz : otmCellTotal (OracleTapeMachine.initial x).2.1 +
      otmCellTotal (OracleTapeMachine.initial x).2.2 ≤ x.length := by
    simp only [OracleTapeMachine.initial, OracleTapeMachine.blank, BinaryMachine.initial, otmCellTotal,
      List.length_nil, Nat.zero_add, Nat.add_zero]; cases x <;> simp
  have hrs := otm_run_state_and_size_local p A (OracleTapeMachine.initial x) (Nat.zero_le _) m
  have hlen := encOTMCfg_length_le_local (OracleTapeMachine.run p A m (OracleTapeMachine.initial x))
  have hqlen := otm_queryWord_length_le (OracleTapeMachine.run p A m (OracleTapeMachine.initial x)).2.2
  refine ⟨by omega, otmQueryWordW_enc _, ?_⟩; rw [otmQueryWordW_enc]; omega

/-- Constructive compiler for polynomial-time `CorePolyTimeFn` while-loops over `OracleTapeMachine`. -/
theorem otmCoreWhile_core (fInit fStep : Word → Word)
    (hfInit : CorePolyTimeFn fInit) (hfStep : CorePolyTimeFn fStep) :
    ∃ (P : OracleTapeMachine.Program) (c1 d1 c2 d2 : Nat), 1 ≤ c1 ∧ 1 ≤ c2 ∧
      ∀ (A : Heller86.Oracle) (x : Word) (bOut : Bool) (N Qbd Lbd : Nat) (Inv : Nat → Word → Prop)
        (tag0 q0 pkt0 : Word), tag0.length ≤ 1 → fInit x = pairWord tag0 (pairWord q0 pkt0) →
        (fInit x).length ≤ Lbd →
        (OTMWhileDone bOut tag0 ∨ (tag0 = [false] ∧ q0.length ≤ Qbd ∧ Inv N (A q0 :: pkt0))) →
        (∀ (n : Nat) (pkt : Word), Inv n pkt → pkt.length ≤ Lbd ∧ ∃ tag' q' nextPkt', tag'.length ≤ 1 ∧
          fStep pkt = pairWord tag' (pairWord q' nextPkt') ∧ (fStep pkt).length ≤ Lbd ∧
          OTMWhileStep bOut Qbd Inv A n tag' q' nextPkt') →
        ∃ fuel, fuel ≤ (2 + c1 * (x.length + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10)) +
            (N + 2) * (2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) +
              7 * Qbd + 10) + 2 ∧
          OracleTapeMachine.evaluate P A x fuel = some bOut := by
  obtain ⟨B1, c1, d1, hB1p, _, hB1⟩ :=
    (PNP.PolyTimeTransducerBridge.corePolyTimeFn_iff_polyTimeBlockMap fInit).mp hfInit
  obtain ⟨B2, c2, d2, hB2p, _, hB2⟩ :=
    (PNP.PolyTimeTransducerBridge.corePolyTimeFn_iff_polyTimeBlockMap fStep).mp hfStep
  refine ⟨otmBlockWhile (wrapCoreBlock B1) (wrapCoreBlock B2), c1 + 1, d1, c2 + 1, d2, by omega, by omega,
    fun A x bOut N Qbd Lbd Inv tag0 q0 pkt0 htag0 hfI hIL hO hS => ?_⟩
  obtain ⟨fuel, hf, he⟩ := otmCoreWhile_exec fInit fStep B1 B2 c1 d1 c2 d2 hB1p hB2p hB1 hB2
    A x bOut N Qbd Lbd Inv tag0 q0 pkt0 htag0 hfI hIL hO hS
  refine ⟨fuel, le_trans hf (Nat.add_le_add_right (Nat.add_le_add
    (by have := Nat.mul_le_mul_right ((x.length + 10) ^ d1) (by omega : c1 ≤ c1 + 1); omega)
    (Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right ((Lbd + 10) ^ d2) (by omega : c2 ≤ c2 + 1); omega)))
    2), he⟩

/-- Polynomial transition bound covering `otmCoreWhile_core`. -/
theorem otmCore_le_polyFuel {c1 d1 c2 d2 K D n xLen N Qbd Lbd : Nat} (hK : 1 ≤ K)
    (hx : xLen ≤ K * (n + 2) ^ D) (hN : N ≤ K * (n + 2) ^ D)
    (hQ : Qbd ≤ K * (n + 2) ^ D) (hL : Lbd ≤ K * (n + 2) ^ D) :
    (2 + c1 * (xLen + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10)) +
      (N + 2) * (2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) +
        7 * Qbd + 10) + 2 ≤
      otmPolyFuel ((K + 3) * ((c1 + c2 + 8020) * (K + 10) ^ (max d1 d2 + 2)) + 2)
        (D * (max d1 d2 + 3)) n := by
  let P := (n + 2) ^ D; let dM := max d1 d2 + 2; let C := (K + 10) ^ dM
  have h1P : 1 ≤ P := Nat.one_le_pow D _ (by omega)
  have hPow : ∀ (v d : Nat), v ≤ K * P → d ≤ dM → (v + 10) ^ d ≤ C * P ^ dM := fun v d hv hd => by
    have ha : v + 10 ≤ (K + 10) * P := by simp only [Nat.add_mul]; omega
    exact (Nat.pow_le_pow_left ha d).trans (by
      rw [Nat.mul_pow]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd) (Nat.pow_le_pow_right h1P hd))
  have hSprog : sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) ≤ 8000 * C * P ^ dM := by
    have h2 := hPow Lbd 2 hL (by omega); unfold sprogStepCost
    calc 16 * (20 * Lbd + 30) * (3 * Lbd + 10 + 4 + 2) ≤ 16 * (20 * (Lbd + 10)) * (16 * (Lbd + 10)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) (by omega)
      _ = 5120 * (Lbd + 10) ^ 2 := by ring
      _ ≤ 8000 * (C * P ^ dM) := Nat.mul_le_mul (by omega) h2
      _ = 8000 * C * P ^ dM := by ring
  have hP1 : 1 ≤ C * P ^ dM := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ h1P)
  have hp1 := Nat.mul_le_mul_left c1 (hPow xLen d1 hx (le_trans (le_max_left d1 d2) (by omega)))
  have hp2 := Nat.mul_le_mul_left c2 (hPow Lbd d2 hL (le_trans (le_max_right d1 d2) (by omega)))
  have hpm : P ≤ P ^ dM := Nat.le_self_pow (by omega) P; have hcm : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  have h20 : 20 ≤ 20 * (C * P ^ dM) := Nat.le_mul_of_pos_right 20 hP1
  have hInit : 2 + c1 * (xLen + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) ≤
      ((c1 + c2 + 8020) * C) * P ^ dM := by nlinarith
  have hq : 7 * Qbd ≤ 7 * K * P := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 7 hQ
  have hq' : 7 * Qbd ≤ 7 * (C * P ^ dM) := by
    have : K ≤ C := le_trans (by omega : K ≤ K + 10) (Nat.le_self_pow (by omega) (K + 10)); nlinarith
  have hStep : 2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10 ≤
      ((c1 + c2 + 8020) * C) * P ^ dM := by nlinarith
  have hN2 : N + 2 ≤ (K + 2) * P := by
    calc N + 2 ≤ K * P + 2 * P := Nat.add_le_add hN (Nat.le_mul_of_pos_right 2 h1P)
      _ = (K + 2) * P := by ring
  have hMul := Nat.mul_le_mul hN2 hStep
  have hPP : P * P ^ dM = P ^ (dM + 1) := by rw [Nat.mul_comm P (P ^ dM)]; conv_rhs => rw [Nat.pow_succ]
  have hPdd : P ^ dM ≤ P ^ (dM + 1) := Nat.pow_le_pow_right h1P (Nat.le_succ dM)
  have h1PP : 1 ≤ P ^ (dM + 1) := Nat.one_le_pow _ _ h1P
  have hPowEq : P ^ (dM + 1) = (n + 2) ^ (D * (max d1 d2 + 3)) := by
    dsimp [P, dM]; rw [← Nat.pow_mul]
  rw [show (K + 2) * P * ((c1 + c2 + 8020) * C * P ^ dM) =
      (K + 2) * ((c1 + c2 + 8020) * C) * P ^ (dM + 1) by rw [← hPP]; ring] at hMul
  have hInit' : 2 + c1 * (xLen + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) ≤
      ((c1 + c2 + 8020) * C) * P ^ (dM + 1) :=
    le_trans hInit (Nat.mul_le_mul_left _ hPdd)
  unfold otmPolyFuel; rw [← hPowEq]
  have h2le : 2 ≤ 2 * P ^ (dM + 1) := Nat.mul_le_mul_left 2 h1PP
  calc _ ≤ ((c1 + c2 + 8020) * C) * P ^ (dM + 1) +
        (K + 2) * ((c1 + c2 + 8020) * C) * P ^ (dM + 1) + 2 * P ^ (dM + 1) := by omega
    _ = ((K + 3) * ((c1 + c2 + 8020) * C) + 2) * P ^ (dM + 1) := by ring

/-- Exponential transition bound covering wide `otmCoreWhile_core` loops. -/
theorem otmCore_le_expFuel_wide {c1 d1 c2 d2 E xLen N Qbd Lbd : Nat} (hE : 1 ≤ E)
    (hx : xLen ≤ 2 ^ E) (hN : N ≤ 2 ^ E) (hQ : Qbd ≤ 2 ^ E) (hL : Lbd ≤ 2 ^ E) :
    (2 + c1 * (xLen + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10)) +
      (N + 2) * (2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) +
        7 * Qbd + 10) + 2 ≤
      2 ^ ((3 * ((c1 + c2 + 8000) * 16 ^ (max d1 d2 + 2) + 20) + max d1 d2 + 3) * E) := by
  let dM := max d1 d2 + 2; let C := 16 ^ dM; let P := 2 ^ E
  have h1P : 1 ≤ P := Nat.one_le_pow E 2 (by decide)
  have hPow : ∀ (v d : Nat), v ≤ P → d ≤ dM → (v + 10) ^ d ≤ C * P ^ dM := fun v d hv hd => by
    have ha : v + 10 ≤ 16 * P := by omega
    exact (Nat.pow_le_pow_left ha d).trans (by
      rw [Nat.mul_pow]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd) (Nat.pow_le_pow_right h1P hd))
  have hSprog : sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) ≤ 8000 * C * P ^ dM := by
    have h2 := hPow Lbd 2 hL (by omega); unfold sprogStepCost
    calc 16 * (20 * Lbd + 30) * (3 * Lbd + 10 + 4 + 2) ≤ 16 * (20 * (Lbd + 10)) * (16 * (Lbd + 10)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) (by omega)
      _ = 5120 * (Lbd + 10) ^ 2 := by ring
      _ ≤ 8000 * (C * P ^ dM) := Nat.mul_le_mul (by omega) h2
      _ = 8000 * C * P ^ dM := by ring
  have hP1 : 1 ≤ C * P ^ dM := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ h1P)
  have hp1 := Nat.mul_le_mul_left c1 (hPow xLen d1 hx (le_trans (le_max_left d1 d2) (by omega)))
  have hp2 := Nat.mul_le_mul_left c2 (hPow Lbd d2 hL (le_trans (le_max_right d1 d2) (by omega)))
  have hpm : P ≤ P ^ dM := Nat.le_self_pow (by omega) P; let M := (c1 + c2 + 8000) * C + 20
  have h20 : 20 ≤ 20 * (C * P ^ dM) := Nat.le_mul_of_pos_right 20 hP1
  have hInit : 4 + c1 * (xLen + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) ≤ M * P ^ dM := by
    dsimp [M]; nlinarith
  have hq7 : 7 * Qbd ≤ 7 * P ^ dM := Nat.le_trans (Nat.mul_le_mul_left 7 hQ) (Nat.mul_le_mul_left 7 hpm)
  have h10P : 10 ≤ 10 * P ^ dM := Nat.le_mul_of_pos_right 10 (Nat.one_le_pow _ _ h1P)
  have hStep : 2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) + 7 * Qbd + 10 ≤
      M * P ^ dM := by dsimp [M]; nlinarith
  have hMul := Nat.mul_le_mul (by omega : N + 2 ≤ 3 * P) hStep
  have hPP : P * P ^ dM = P ^ (dM + 1) := by rw [Nat.mul_comm P (P ^ dM)]; conv_rhs => rw [Nat.pow_succ]
  have hPdd : P ^ dM ≤ P ^ (dM + 1) := Nat.pow_le_pow_right h1P (Nat.le_succ dM)
  have h1PP : 1 ≤ P ^ (dM + 1) := Nat.one_le_pow _ _ h1P
  have hInit' : 4 + c1 * (xLen + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) ≤ M * P ^ (dM + 1) :=
    le_trans hInit (Nat.mul_le_mul_left _ hPdd)
  rw [show 3 * P * (M * P ^ dM) = 3 * M * P ^ (dM + 1) by rw [← hPP]; ring] at hMul
  have hTot : (2 + c1 * (xLen + 10) ^ d1 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10)) +
      (N + 2) * (2 + c2 * (Lbd + 10) ^ d2 + sprogStepCost 4 (20 * Lbd + 30) (3 * Lbd + 10) +
        7 * Qbd + 10) + 2 ≤ (4 * M) * P ^ (dM + 1) := by
    have h13 : M * P ^ (dM + 1) + 3 * M * P ^ (dM + 1) = (4 * M) * P ^ (dM + 1) := by ring
    omega
  have h4M : 4 * M ≤ 2 ^ (3 * M) := by
    have h20M : 20 ≤ M := by dsimp [M]; exact Nat.le_add_left 20 _
    have h4M2 : 4 ≤ 2 ^ M :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have hM2 : 4 * M ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul h4M2 Nat.lt_two_pow_self.le
    rw [← Nat.pow_add, show M + M = 2 * M by omega] at hM2
    exact le_trans hM2 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  have h4ME : 4 * M ≤ 2 ^ (3 * M * E) :=
    le_trans h4M (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hE))
  calc _ ≤ (4 * M) * P ^ (dM + 1) := hTot
    _ ≤ 2 ^ (3 * M * E) * 2 ^ ((dM + 1) * E) :=
        Nat.mul_le_mul h4ME (le_of_eq (by dsimp [P]; rw [← Nat.pow_mul, Nat.mul_comm E]))
    _ = 2 ^ ((3 * M + max d1 d2 + 3) * E) := by
        rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by dsimp [dM]; ring)

end ClockedHeller86

end PNP.ClockedHeller86BPPExpRepairCore

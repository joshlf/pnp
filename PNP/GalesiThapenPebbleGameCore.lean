/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasDalmauWidthDuality

/-!
# Galesi–Thapen `k`-Pebble Prover–Delayer Game, Local Formulas, & Narrow Resolution Equivalence

This module formalizes the `k`-pebble Prover–Delayer game and narrow-resolution equivalence of
Nicola Galesi and Neil Thapen (*Resolution and Pebbling Games*, SAT 2005, LNCS vol. 3569,
pp. 76–90, `doi:10.1007/11499107_6`), with zero custom axioms (`[propext, Quot.sound,
Classical.choice]`, and choice-free compilers `gtProverStrategy_to_narrowDAGResProof` and
`narrowDAGResProof_to_gtProverStrategy`):

1. **Local Formulas and Narrow vs. `k`-Wide Resolution (`Section 1`):**
   - Defines `k`-local formulas (`IsKLocalCNF F k := cnfWidth F ≤ k`), `λ`-local variable-width
     formulas (`IsLambdaLocalCNF F lam`), narrow width-`k` Resolution (`NarrowRes F k`,
     `HasNarrowRes F k`), and standard `k`-wide Resolution (`KWideRes F k`, `HasKWideRes F k`),
     bridging them via `narrowRes_iff_kWideRes_of_kLocal`.
2. **The Galesi–Thapen `k`-Pebble Prover–Delayer Game (`Section 2`):**
   - Formalizes constructive Prover winning strategies (`GTProverStrategy F k ρ`), where Prover
     holds at most `k` persistent pebbles (`assignCard ρ ≤ k`) before querying a variable `v`,
     forgets arbitrary subsets of pebbles (`SubAssign ρ' ρ`), and wins upon falsifying an axiom
     clause of `F` (`GTPebbleGame F k := Nonempty (GTProverStrategy F k (emptyAssign n))`).
   - Formalizes explicit Delayer winning strategies (`GTDelayerStrategy F k`), proves mutual
     exclusion (`gtProver_gtDelayer_disjoint`), and gives exact bridges to
     `ExistentialPebbleConsistencyCore.DuplicatorWinningStrategy F (k + 1)` and
     `KConsistencyFamily F (k + 1)`.
3. **Constructive Compilers, Exact Determinacy, & Width Equivalence (`Section 3`):**
   - Choice-free compiler `gtProverStrategy_to_narrowDAGResProof` compiling any
     `GTProverStrategy F k (emptyAssign n)` into a `NarrowDAGResProof F k`.
   - Choice-free compiler `narrowDAGResProof_to_gtProverStrategy` compiling any
     `NarrowDAGResProof F k` into a `GTProverStrategy F k (emptyAssign n)`.
   - Choice-free finite-horizon compiler `spoilerWinPos_to_gtProverStrategy` yielding constructive
     determinacy `gtPebbleGameDecide F k : Sum (GTProverStrategy F k (emptyAssign n))
     (GTDelayerStrategy F k)` and the master equivalence `gt_pebble_game_iff_narrow_res`.
4. **Unsatisfiability Soundness and `BSW` Width-to-Size Corollaries (`Section 4`):**
   - Derives `gtPebbleGame_sound_unsat`, `gtDelayer_blocks_narrow_res`, and
     `gtDelayer_bsw_size_lb` directly from `DAGResolutionWidthSize.bsw_dag_width_to_size`.

## References

- Nicola Galesi and Neil Thapen (2005), *Resolution and Pebbling Games*, SAT 2005, LNCS 3569,
  pp. 76–90, `doi:10.1007/11499107_6`.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GalesiThapenPebbleGameCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality

/-! ## Section 1: `k`-Local / `λ`-Local Formulas and Narrow vs. `k`-Wide Resolution -/

/-- A CNF formula `F` is **`k`-local** (`IsKLocalCNF F k`) when every initial clause of `F` has
literal width at most `k` (`cnfWidth F ≤ k`). -/
def IsKLocalCNF {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  cnfWidth F ≤ k

/-- A CNF formula `F` is **`λ`-local** (`IsLambdaLocalCNF F lam`) when every initial clause of
`F` mentions at most `lam` distinct propositional variables (`clauseVarWidth c ≤ lam`). -/
def IsLambdaLocalCNF {n : Nat} (F : CNF n) (lam : Nat) : Prop :=
  ∀ c ∈ F, clauseVarWidth c ≤ lam

/-- Every `k`-local CNF is `k`-variable-local (`IsKLocalCNF F k → IsLambdaLocalCNF F k`). -/
theorem isKLocalCNF_implies_isLambdaLocalCNF {n k : Nat} {F : CNF n} (h : IsKLocalCNF F k) :
    IsLambdaLocalCNF F k := fun c hc =>
  Nat.le_trans (clauseVarWidth_le_clauseWidth c) (Nat.le_trans (clauseWidth_le_cnfWidth hc) h)

/-- Monotonicity of `IsKLocalCNF` in the locality bound `k`. -/
theorem isKLocalCNF_mono {n k₁ k₂ : Nat} {F : CNF n} (hle : k₁ ≤ k₂) (h : IsKLocalCNF F k₁) :
    IsKLocalCNF F k₂ :=
  Nat.le_trans h hle

/-- Monotonicity of `IsLambdaLocalCNF` in the variable-locality bound `lam`. -/
theorem isLambdaLocalCNF_mono {n l₁ l₂ : Nat} {F : CNF n} (hle : l₁ ≤ l₂)
    (h : IsLambdaLocalCNF F l₁) : IsLambdaLocalCNF F l₂ :=
  fun c hc => Nat.le_trans (h c hc) hle

/-- Narrow width-`k` Resolution refutation (`NarrowRes F k`): every derived (`.weaken` or
`.resolve`) step has `clauseWidth ≤ k`, while initial `.axiomClause` steps may use any `c ∈ F`. -/
abbrev NarrowRes {n : Nat} (F : CNF n) (k : Nat) : Type :=
  NarrowDAGResProof F k

/-- Existence of a narrow width-`≤ k` Resolution refutation of `F`. -/
abbrev HasNarrowRes {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  HasNarrowWidthRefutation F k

/-- Standard `k`-wide Resolution refutation (`KWideRes F k`): a valid `DAGResProof F` whose
overall clause width (including axioms) satisfies `proof.width ≤ k`. -/
structure KWideRes {n : Nat} (F : CNF n) (k : Nat) where
  -- Underlying general DAG Resolution refutation of `F`.
  proof : DAGResProof F
  -- Uniform width upper bound `proof.width ≤ k` over all steps.
  width_le : proof.width ≤ k

/-- Existence of a standard width-`≤ k` DAG Resolution refutation of `F`. -/
def HasKWideRes {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  Nonempty (KWideRes F k)

/-- Every `KWideRes F k` refutation is in particular a `NarrowRes F k` refutation. -/
def KWideRes.toNarrowRes {n k : Nat} {F : CNF n} (π : KWideRes F k) : NarrowRes F k :=
  ⟨π.proof, Nat.le_trans (narrowWidth_le_width π.proof) π.width_le⟩

/-- On any `k`-local CNF (`IsKLocalCNF F k`), every `NarrowRes F k` refutation is already a
standard `KWideRes F k` refutation. -/
def narrowResToKWideRes {n k : Nat} {F : CNF n} (hloc : IsKLocalCNF F k)
    (π : NarrowRes F k) : KWideRes F k :=
  ⟨π.proof, Nat.le_trans (width_le_max_narrowWidth_cnfWidth π.proof) (Nat.max_le.mpr ⟨π.narrow, hloc⟩)⟩

/-- Monotonicity of `HasNarrowRes` in the width budget `k`. -/
theorem hasNarrowRes_mono {n k₁ k₂ : Nat} {F : CNF n} (hle : k₁ ≤ k₂)
    (h : HasNarrowRes F k₁) : HasNarrowRes F k₂ := by
  rcases h with ⟨⟨π, hn⟩⟩
  exact ⟨⟨π, Nat.le_trans hn hle⟩⟩

/-- Monotonicity of `HasKWideRes` in the width budget `k`. -/
theorem hasKWideRes_mono {n k₁ k₂ : Nat} {F : CNF n} (hle : k₁ ≤ k₂)
    (h : HasKWideRes F k₁) : HasKWideRes F k₂ := by
  rcases h with ⟨⟨π, hw⟩⟩
  exact ⟨⟨π, Nat.le_trans hw hle⟩⟩

/-- On any `k`-local CNF (`IsKLocalCNF F k`), narrow width-`k` Resolution coincides exactly with
standard `k`-wide DAG Resolution. -/
theorem narrowRes_iff_kWideRes_of_kLocal {n k : Nat} {F : CNF n} (hloc : IsKLocalCNF F k) :
    HasNarrowRes F k ↔ HasKWideRes F k :=
  ⟨fun ⟨π⟩ => ⟨narrowResToKWideRes hloc π⟩, fun ⟨π⟩ => ⟨π.toNarrowRes⟩⟩

/-! ## Section 2: Galesi–Thapen `k`-Pebble Prover–Delayer Game (`GTPebbleGame F k`) -/

/-- Constructive Prover winning strategy tree **`GTProverStrategy F k ρ`** in the Galesi–Thapen
`k`-pebble Prover–Delayer game on `F : CNF n` starting from partial assignment `ρ`:
- `axiomWin c hc hf`: Prover wins immediately because `ρ` falsifies an axiom clause `c ∈ F`.
- `forget ρ' hsub strat`: Prover lifts a subset of pebbles, moving to `ρ' ⊆ ρ` (`SubAssign ρ' ρ`).
- `query v hcard onFalse onTrue`: whenever Prover holds at most `k` pebbles (`assignCard ρ ≤ k`),
  Prover queries variable `v : Fin n` and wins against both Delayer answers `false` and `true`
  (temporarily using a `(k + 1)`-st pebble until either winning at an axiom or forgetting). -/
inductive GTProverStrategy {n : Nat} (F : CNF n) (k : Nat) : PartialAssign n → Type where
  -- Immediate Prover victory when the current board `ρ` falsifies an axiom clause `c ∈ F`.
  | axiomWin {ρ : PartialAssign n} (c : Clause n) (hc : c ∈ F)
      (hf : c.falsifiedBy ρ = true) : GTProverStrategy F k ρ
  -- Forgetting move: Prover removes pebbles from `ρ` to a sub-assignment `ρ' ⊆ ρ`.
  | forget {ρ : PartialAssign n} (ρ' : PartialAssign n) (hsub : SubAssign ρ' ρ)
      (strat : GTProverStrategy F k ρ') : GTProverStrategy F k ρ
  -- Query move: holding `≤ k` pebbles, Prover queries `v` and covers both Delayer replies.
  | query {ρ : PartialAssign n} (v : Fin n) (hcard : assignCard ρ ≤ k)
      (onFalse : GTProverStrategy F k (assignSet ρ v false))
      (onTrue : GTProverStrategy F k (assignSet ρ v true)) : GTProverStrategy F k ρ

/-- Maximum number of variable queries along any root-to-leaf play of `P : GTProverStrategy F k ρ`. -/
def GTProverStrategy.queryDepth {n k : Nat} {F : CNF n} :
    ∀ {ρ : PartialAssign n}, GTProverStrategy F k ρ → Nat
  | _, .axiomWin _ _ _ => 0
  | _, .forget _ _ strat => strat.queryDepth
  | _, .query _ _ onF onT => max onF.queryDepth onT.queryDepth + 1

/-- Total number of strategy nodes in `P : GTProverStrategy F k ρ`. -/
def GTProverStrategy.nodeCount {n k : Nat} {F : CNF n} :
    ∀ {ρ : PartialAssign n}, GTProverStrategy F k ρ → Nat
  | _, .axiomWin _ _ _ => 1
  | _, .forget _ _ strat => strat.nodeCount + 1
  | _, .query _ _ onF onT => onF.nodeCount + onT.nodeCount + 1

/-- Monotonicity of `GTProverStrategy` in the pebble budget `k`. -/
def GTProverStrategy.weakenK {n k₁ k₂ : Nat} {F : CNF n} (hle : k₁ ≤ k₂) :
    ∀ {ρ : PartialAssign n}, GTProverStrategy F k₁ ρ → GTProverStrategy F k₂ ρ
  | _, .axiomWin c hc hf => .axiomWin c hc hf
  | _, .forget ρ' hsub strat => .forget ρ' hsub (strat.weakenK hle)
  | _, .query v hcard onF onT =>
      .query v (Nat.le_trans hcard hle) (onF.weakenK hle) (onT.weakenK hle)

/-- Propositional victory predicate **`GTPebbleGame F k`**: Prover has a winning strategy in the
Galesi–Thapen `k`-pebble game on `F` starting from the empty board `emptyAssign n`. -/
def GTPebbleGame {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  Nonempty (GTProverStrategy F k (emptyAssign n))

/-- Monotonicity of `GTPebbleGame F k` in the pebble budget `k`. -/
theorem gtPebbleGame_mono {n k₁ k₂ : Nat} {F : CNF n} (hle : k₁ ≤ k₂)
    (h : GTPebbleGame F k₁) : GTPebbleGame F k₂ := by
  rcases h with ⟨P⟩
  exact ⟨P.weakenK hle⟩

/-- Explicit winning strategy **`GTDelayerStrategy F k`** for Delayer against a `k`-pebble Prover
in the Galesi–Thapen game on `F`: maintains a safe invariant `safe` containing `emptyAssign n`,
bounded in domain size by `k + 1`, never falsifying any clause of `F`, closed under Prover's
forgetting moves (`SubAssign`), and accompanied by a concrete Boolean reply `respond ρ v`
preserving `safe` whenever Prover queries `v` from a board `ρ` of size `≤ k`. -/
structure GTDelayerStrategy {n : Nat} (F : CNF n) (k : Nat) where
  -- Set of partial assignments maintained safe by Delayer.
  safe : PartialAssign n → Prop
  -- Explicit Boolean answer `respond ρ v` returned by Delayer when Prover queries `v` at `ρ`.
  respond : PartialAssign n → Fin n → Bool
  -- Initial empty board is safe.
  init_safe : safe (emptyAssign n)
  -- Every safe board uses at most `k + 1` pebbles (at most `k` persistent plus `1` query).
  card_le : ∀ {ρ : PartialAssign n}, safe ρ → assignCard ρ ≤ k + 1
  -- No safe board falsifies any clause of `F`.
  no_axiom_falsified : ∀ {ρ : PartialAssign n}, safe ρ → LocallyConsistent F ρ
  -- Safety is preserved whenever Prover forgets pebbles (`ρ' ⊆ ρ`).
  forget_safe : ∀ {ρ' ρ : PartialAssign n}, safe ρ → SubAssign ρ' ρ → safe ρ'
  -- Whenever `ρ` is safe with `≤ k` pebbles, Delayer's reply `respond ρ v` stays safe.
  query_safe : ∀ {ρ : PartialAssign n} (v : Fin n),
    safe ρ → assignCard ρ ≤ k → safe (assignSet ρ v (respond ρ v))

/-- Anti-monotonicity of `GTDelayerStrategy` in the pebble budget `k`. -/
def GTDelayerStrategy.restrictK {n k₁ k₂ : Nat} {F : CNF n} (hle : k₁ ≤ k₂)
    (D : GTDelayerStrategy F k₂) : GTDelayerStrategy F k₁ where
  safe ρ := assignCard ρ ≤ k₁ + 1 ∧ D.safe ρ
  respond := D.respond
  init_safe := ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le _, D.init_safe⟩
  card_le h := h.1
  no_axiom_falsified h := D.no_axiom_falsified h.2
  forget_safe h hsub :=
    ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) h.1, D.forget_safe h.2 hsub⟩
  query_safe v h hcard :=
    ⟨Nat.le_trans (assignCard_assignSet_le _ v _) (Nat.succ_le_succ hcard),
      D.query_safe v h.2 (Nat.le_trans hcard hle)⟩

/-- **Mutual Exclusion (`gtProver_gtDelayer_disjoint`):** No safe position `ρ` of a
`GTDelayerStrategy F k` can admit a Prover winning strategy `GTProverStrategy F k ρ`. -/
theorem gtProver_gtDelayer_disjoint {n k : Nat} {F : CNF n}
    (D : GTDelayerStrategy F k) :
    ∀ {ρ : PartialAssign n}, D.safe ρ → GTProverStrategy F k ρ → False
  | ρ, hρ, .axiomWin c hc hf => by
      have hnf := (locallyConsistent_iff F ρ).mp (D.no_axiom_falsified hρ) c hc
      rw [hnf] at hf
      cases hf
  | _, hρ, .forget ρ' hsub strat =>
      gtProver_gtDelayer_disjoint D (D.forget_safe hρ hsub) strat
  | ρ, hρ, .query v hcard onF onT => by
      have hnext := D.query_safe v hρ hcard
      cases hb : D.respond ρ v with
      | false =>
          rw [hb] at hnext
          exact gtProver_gtDelayer_disjoint D hnext onF
      | true =>
          rw [hb] at hnext
          exact gtProver_gtDelayer_disjoint D hnext onT

/-- If Delayer has a winning strategy `GTDelayerStrategy F k`, Prover cannot win `GTPebbleGame F k`. -/
theorem gtDelayerStrategy_blocks_gtPebbleGame {n k : Nat} {F : CNF n}
    (D : GTDelayerStrategy F k) : ¬ GTPebbleGame F k :=
  fun ⟨P⟩ => gtProver_gtDelayer_disjoint D D.init_safe P

/-- Canonical conversion from `GTDelayerStrategy F k` to Atserias–Dalmau
`DuplicatorWinningStrategy F (k + 1)`. -/
def GTDelayerStrategy.toDuplicatorStrategy {n k : Nat} {F : CNF n}
    (D : GTDelayerStrategy F k) : DuplicatorWinningStrategy F (k + 1) where
  safe := D.safe
  respond := D.respond
  init_safe := D.init_safe
  card_le := D.card_le
  locally_consistent := D.no_axiom_falsified
  lift_safe := D.forget_safe
  step_safe v h hcard := D.query_safe v h (Nat.le_of_succ_le_succ hcard)

/-- Canonical conversion from Atserias–Dalmau `DuplicatorWinningStrategy F (k + 1)` to
`GTDelayerStrategy F k`. -/
def duplicatorStrategyToGTDelayer {n k : Nat} {F : CNF n}
    (S : DuplicatorWinningStrategy F (k + 1)) : GTDelayerStrategy F k where
  safe := S.safe
  respond := S.respond
  init_safe := S.init_safe
  card_le := S.card_le
  no_axiom_falsified := S.locally_consistent
  forget_safe := S.lift_safe
  query_safe v h hcard := S.step_safe v h (Nat.succ_le_succ hcard)

/-- Canonical conversion from `GTDelayerStrategy F k` to `KConsistencyFamily F (k + 1)`. -/
def GTDelayerStrategy.toKConsistencyFamily {n k : Nat} {F : CNF n}
    (D : GTDelayerStrategy F k) : KConsistencyFamily F (k + 1) :=
  D.toDuplicatorStrategy.toKConsistencyFamily

/-! ## Section 3: Constructive Compilers, Exact Determinacy, & Width Equivalence -/

/-- A certified narrow width-`≤ k` `DAGRes` derivation of a single clause `c` from `F`. -/
structure NarrowClauseDeriv {n : Nat} (F : CNF n) (k : Nat) where
  -- Step sequence deriving `clause`.
  steps : List (DAGResStep n)
  -- Non-emptiness of `steps`.
  nonempty : steps ≠ []
  -- Validity and derived-step width bound `≤ k`.
  valid : narrowStepsValid F k [] steps = true
  -- Final derived clause of `steps`.
  clause : Clause n
  -- Exact match between the last step and `clause`.
  last_eq : (steps.getLast nonempty).clause = clause

private theorem dagStepsValid_append_local {n : Nat} {F : CNF n} {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid F prev (s₁ ++ s₂) =
        (dagStepsValid F prev s₁ && dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil =>
      intro prev
      simp only [List.nil_append, dagStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
        List.singleton_append, Bool.and_assoc]
      rfl

private theorem shiftDAGStep_valid_local {n : Nat} {F : CNF n} {pref prev : List (Clause n)}
    {s : DAGResStep n} (hv : s.isValid F prev = true) :
    (shiftDAGStep pref.length s).isValid F (pref ++ prev) = true := by
  let p := pref ++ prev
  cases s with
  | axiomClause c => exact hv
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some c₀ =>
          rw [hget] at hv
          have hget' : p[pref.length + idx]? = some c₀ := by
            dsimp only [p]
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact hget
          dsimp only [shiftDAGStep, DAGResStep.isValid, p]
          rw [hget']
          exact hv
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hL : prev[iL]? with
      | none => rw [hL] at hv; cases hv
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hv; cases hv
          | some cR =>
              rw [hL, hR] at hv
              have hL' : p[pref.length + iL]? = some cL := by
                dsimp only [p]
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                exact hL
              have hR' : p[pref.length + iR]? = some cR := by
                dsimp only [p]
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                exact hR
              dsimp only [shiftDAGStep, DAGResStep.isValid, p]
              rw [hL', hR']
              exact hv

private theorem dagStepsValid_shift_local {n : Nat} {F : CNF n} (pref : List (Clause n))
    (ss : List (DAGResStep n)) :
    ∀ {prev : List (Clause n)}, dagStepsValid F prev ss = true →
      dagStepsValid F (pref ++ prev) (ss.map (shiftDAGStep pref.length)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨shiftDAGStep_valid_local hv.1, ?_⟩
      have h := ih hv.2
      rwa [← List.append_assoc, ← shiftDAGStep_clause] at h

/-- Constructive axiom derivation in `NarrowClauseDeriv F k`. -/
def NarrowClauseDeriv.ofAxiom {n k : Nat} {F : CNF n} (c : Clause n) (hc : c ∈ F) :
    NarrowClauseDeriv F k where
  steps := [.axiomClause c]
  nonempty := List.cons_ne_nil _ _
  valid := by
    simp only [narrowStepsValid, dagStepsValid, DAGResStep.isValid, hc, decide_true,
      List.all_cons, List.all_nil, isNarrowStep, Bool.and_self]
  clause := c
  last_eq := rfl

/-- Constructive resolution combinator on `NarrowClauseDeriv F k`: given narrow derivations of
`cL` (containing `⟨x, true⟩`) and `cR` (containing `⟨x, false⟩`) whose `canonResolvent` has
`clauseWidth ≤ k`, constructs a narrow derivation of `canonResolvent x cL cR`. -/
def NarrowClauseDeriv.resolve {n k : Nat} {F : CNF n} {x : Fin n}
    (dL dR : NarrowClauseDeriv F k)
    (hxL : ⟨x, true⟩ ∈ dL.clause) (hxR : ⟨x, false⟩ ∈ dR.clause)
    (hw : clauseWidth (canonResolvent x dL.clause dR.clause) ≤ k) :
    NarrowClauseDeriv F k := by
  let R := canonResolvent x dL.clause dR.clause
  let iL := dL.steps.length - 1
  let iR := dL.steps.length + (dR.steps.length - 1)
  let sR_sh := dR.steps.map (shiftDAGStep dL.steps.length)
  let stepRes : DAGResStep n := .resolve x iL iR R
  let steps := dL.steps ++ sR_sh ++ [stepRes]
  have hne : steps ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hvL := dL.valid
  have hvR := dR.valid
  simp only [narrowStepsValid, Bool.and_eq_true] at hvL hvR
  refine ⟨steps, hne, ?_, R, ?_⟩
  · simp only [narrowStepsValid, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [dagStepsValid_append_local, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [dagStepsValid_append_local, Bool.and_eq_true]
        refine ⟨hvL.1, ?_⟩
        rw [List.nil_append]
        have hsh := dagStepsValid_shift_local (dL.steps.map DAGResStep.clause) dR.steps
          (prev := []) hvR.1
        rw [List.append_nil, List.length_map] at hsh
        exact hsh
      · dsimp only [dagStepsValid]
        rw [Bool.and_true, List.nil_append]
        let prev := (dL.steps ++ sR_sh).map DAGResStep.clause
        change stepRes.isValid F prev = true
        have hposL : 0 < dL.steps.length := List.length_pos_of_ne_nil dL.nonempty
        have hposR : 0 < dR.steps.length := List.length_pos_of_ne_nil dR.nonempty
        have hiL_lt : iL < dL.steps.length := Nat.sub_lt hposL Nat.one_pos
        have hiR_sub : dR.steps.length - 1 < dR.steps.length := Nat.sub_lt hposR Nat.one_pos
        have hgetL : prev[iL]? = some dL.clause := by
          dsimp only [prev]
          rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hiL_lt),
            List.getElem?_map, List.getElem?_eq_getElem hiL_lt, Option.map_some,
            ← List.getLast_eq_getElem dL.nonempty, dL.last_eq]
        have hgetR : prev[iR]? = some dR.clause := by
          dsimp only [prev, iR, sR_sh]
          rw [List.map_append,
            List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _),
            List.length_map, Nat.add_sub_cancel_left, List.map_map, List.getElem?_map,
            List.getElem?_eq_getElem hiR_sub, Option.map_some, Function.comp_apply,
            shiftDAGStep_clause, ← List.getLast_eq_getElem dR.nonempty, dR.last_eq]
        dsimp only [stepRes, DAGResStep.isValid]
        rw [hgetL, hgetR]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨hxL, hxR⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
        · by_cases heq : lt = ⟨x, true⟩
          · exact Or.inl heq
          · refine Or.inr (mem_dedupLits.mpr (List.mem_append_left _ ?_))
            exact List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩
        · by_cases heq : lt = ⟨x, false⟩
          · exact Or.inl heq
          · refine Or.inr (mem_dedupLits.mpr (List.mem_append_right _ ?_))
            exact List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩
    · rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hvL.2, ?_⟩, ?_⟩
      · rw [List.all_map]
        refine List.all_eq_true.mpr fun s hs => ?_
        rw [Function.comp_apply, shiftDAGStep_isNarrowStep]
        exact List.all_eq_true.mp hvR.2 s hs
      · simp only [List.all_cons, List.all_nil, Bool.and_true, stepRes,
          isNarrowStep, decide_eq_true_eq]
        exact hw
  · dsimp only [steps]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

private theorem falsifiedBy_of_assignSet_false_not_mem {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    {c : Clause n} (hf : c.falsifiedBy (assignSet ρ v false) = true)
    (hnin : (⟨v, true⟩ : Lit n) ∉ c) : c.falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff] at hf ⊢
  intro lt hlt
  have hlt_f := hf lt hlt
  by_cases hv : lt.var = v
  · exfalso
    cases lt with
    | mk lv ls =>
        dsimp only at hv hlt_f
        subst hv
        rw [assignSet_self] at hlt_f
        cases ls
        · cases hlt_f
        · exact hnin hlt
  · rwa [assignSet_ne ρ hv] at hlt_f

private theorem falsifiedBy_of_assignSet_true_not_mem {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    {c : Clause n} (hf : c.falsifiedBy (assignSet ρ v true) = true)
    (hnin : (⟨v, false⟩ : Lit n) ∉ c) : c.falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff] at hf ⊢
  intro lt hlt
  have hlt_t := hf lt hlt
  by_cases hv : lt.var = v
  · exfalso
    cases lt with
    | mk lv ls =>
        dsimp only at hv hlt_t
        subst hv
        rw [assignSet_self] at hlt_t
        cases ls
        · exact hnin hlt
        · cases hlt_t
  · rwa [assignSet_ne ρ hv] at hlt_t

/-- If `cF` is falsified by `assignSet ρ v false` and `cT` is falsified by `assignSet ρ v true`,
their canonical resolvent `canonResolvent v cF cT` is falsified by `ρ`. -/
theorem canonResolvent_falsifiedBy {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    {cF cT : Clause n}
    (hfF : cF.falsifiedBy (assignSet ρ v false) = true)
    (hfT : cT.falsifiedBy (assignSet ρ v true) = true) :
    (canonResolvent v cF cT).falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff]
  intro lt hlt
  dsimp only [canonResolvent] at hlt
  rcases List.mem_append.mp (mem_dedupLits.mp hlt) with hL | hR
  · obtain ⟨hlt_F, hne_v⟩ := List.mem_filter.mp hL
    have hne_v' : lt ≠ ⟨v, true⟩ := of_decide_eq_true hne_v
    have hlt_f := (Clause.falsifiedBy_iff _ cF).mp hfF lt hlt_F
    by_cases hv : lt.var = v
    · exfalso
      rw [hv, assignSet_self] at hlt_f
      have hs := Option.some.inj hlt_f
      apply hne_v'
      cases lt with
      | mk lv ls =>
          dsimp only at hv hs
          subst hv
          cases ls <;> first | rfl | cases hs
    · rwa [assignSet_ne ρ hv] at hlt_f
  · obtain ⟨hlt_T, hne_v⟩ := List.mem_filter.mp hR
    have hne_v' : lt ≠ ⟨v, false⟩ := of_decide_eq_true hne_v
    have hlt_t := (Clause.falsifiedBy_iff _ cT).mp hfT lt hlt_T
    by_cases hv : lt.var = v
    · exfalso
      rw [hv, assignSet_self] at hlt_t
      have hs := Option.some.inj hlt_t
      apply hne_v'
      cases lt with
      | mk lv ls =>
          dsimp only at hv hs
          subst hv
          cases ls <;> first | rfl | cases hs
    · rwa [assignSet_ne ρ hv] at hlt_t

/-- Constructive choice-free compiler from any `GTProverStrategy F k ρ` into a narrow width-`≤ k`
derivation of a clause falsified by `ρ` (`[propext, Quot.sound]`). -/
def gtProverStrategyToDeriv {n k : Nat} {F : CNF n} :
    ∀ {ρ : PartialAssign n}, GTProverStrategy F k ρ →
      { d : NarrowClauseDeriv F k // d.clause.falsifiedBy ρ = true }
  | _, .axiomWin c hc hf =>
      ⟨NarrowClauseDeriv.ofAxiom c hc, hf⟩
  | _, .forget _ hsub strat =>
      let ⟨d, hd⟩ := gtProverStrategyToDeriv strat
      ⟨d, Clause.falsifiedBy_of_sub hsub hd⟩
  | ρ, .query v hcard onF onT =>
      let ⟨dF, hfF⟩ := gtProverStrategyToDeriv onF
      let ⟨dT, hfT⟩ := gtProverStrategyToDeriv onT
      if hmemF : (⟨v, true⟩ : Lit n) ∈ dF.clause then
        if hmemT : (⟨v, false⟩ : Lit n) ∈ dT.clause then
          have hfR : (canonResolvent v dF.clause dT.clause).falsifiedBy ρ = true :=
            canonResolvent_falsifiedBy hfF hfT
          have hwR : clauseWidth (canonResolvent v dF.clause dT.clause) ≤ k :=
            Nat.le_trans (clauseWidth_le_assignCard_of_falsifiedBy hfR) hcard
          ⟨NarrowClauseDeriv.resolve dF dT hmemF hmemT hwR, hfR⟩
        else
          ⟨dT, falsifiedBy_of_assignSet_true_not_mem hfT hmemT⟩
      else
        ⟨dF, falsifiedBy_of_assignSet_false_not_mem hfF hmemF⟩

/-- **Constructive Compiler `GTProverStrategy → NarrowRes` (`gtProverStrategy_to_narrowDAGResProof`):**
Compiles any `GTProverStrategy F k (emptyAssign n)` directly into a certified `NarrowRes F k`
refutation without `Classical.choice`. -/
def gtProverStrategy_to_narrowDAGResProof {n k : Nat} {F : CNF n}
    (P : GTProverStrategy F k (emptyAssign n)) : NarrowRes F k :=
  let ⟨d, hf⟩ := gtProverStrategyToDeriv P
  have hnil : d.clause = [] := (Clause.falsifiedBy_emptyAssign_iff d.clause).mp hf
  have hv := d.valid
  have hv_and : dagStepsValid F [] d.steps = true ∧ d.steps.all (isNarrowStep k) = true :=
    (Bool.and_eq_true _ _).mp hv
  let π : DAGResProof F :=
    { steps := d.steps
      valid := hv_and.1
      nonempty := d.nonempty
      last_nil := d.last_eq.trans hnil }
  ⟨π, (narrowWidth_le_iff_all_isNarrowStep π).mpr hv_and.2⟩

private theorem dagStepsValid_step_at {n : Nat} {F : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid F prev steps = true →
      ∀ (i : Nat) (hi : i < steps.length),
        (steps[i]'hi).isValid F (prev ++ (steps.take i).map DAGResStep.clause) = true
  | [], _, _, _, hi => nomatch hi
  | s :: ss, prev, hv, 0, _ => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simpa only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero] using hv.1
  | s :: ss, prev, hv, i + 1, hi => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hi' : i < ss.length := Nat.lt_of_succ_lt_succ hi
      have ih := dagStepsValid_step_at ss (prev ++ [s.clause]) hv.2 i hi'
      simpa only [List.take_succ_cons, List.map_cons, List.append_assoc, List.singleton_append,
        List.getElem_cons_succ] using ih

private theorem getElem?_take_map {α β : Type} (xs : List α) (f : α → β) {i j : Nat}
    (hj : j < i) (hi : i ≤ xs.length) :
    let ys := (xs.take i).map f
    ys[j]? = some (f (xs[j]'(Nat.lt_of_lt_of_le hj hi))) := by
  intro ys
  dsimp only [ys]
  have hj_take : j < (xs.take i).length := by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨hj, Nat.lt_of_lt_of_le hj hi⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem hj_take, Option.map_some, List.getElem_take]

private theorem index_lt_of_getElem?_take_map {α β : Type} (xs : List α) (f : α → β)
    {i j : Nat} {b : β} (h : GetElem?.getElem? (List.map f (xs.take i)) j = some b) :
    j < i ∧ j < xs.length := by
  have hlt : j < (List.map f (xs.take i)).length := by
    rcases Nat.lt_or_ge j (List.map f (xs.take i)).length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at h
      cases h
  rw [List.length_map, List.length_take] at hlt
  exact ⟨Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _),
    Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)⟩

private theorem falsifiedBy_resolve_left {n : Nat} {σ : PartialAssign n} {v : Fin n}
    {cL c : Clause n}
    (hsubL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hfc : c.falsifiedBy σ = true) (hσv : σ v = some false) :
    cL.falsifiedBy σ = true := by
  rw [Clause.falsifiedBy_iff] at hfc ⊢
  intro lt hlt
  rcases hsubL lt hlt with rfl | hlt_c
  · exact hσv
  · exact hfc lt hlt_c

private theorem falsifiedBy_resolve_right {n : Nat} {σ : PartialAssign n} {v : Fin n}
    {cR c : Clause n}
    (hsubR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c)
    (hfc : c.falsifiedBy σ = true) (hσv : σ v = some true) :
    cR.falsifiedBy σ = true := by
  rw [Clause.falsifiedBy_iff] at hfc ⊢
  intro lt hlt
  rcases hsubR lt hlt with rfl | hlt_c
  · exact hσv
  · exact hfc lt hlt_c

private def narrowStepsToStrategyAux {n k : Nat} {F : CNF n}
    (steps : List (DAGResStep n))
    (hvalid : dagStepsValid F [] steps = true)
    (hnarrow : steps.all (isNarrowStep k) = true) :
    ∀ (fuel i : Nat) (_hfuel : i < fuel) (hi : i < steps.length) (ρ : PartialAssign n),
      (steps[i]'hi).clause.falsifiedBy ρ = true → GTProverStrategy F k ρ
  | 0, _, hfuel, _, _, _ => False.elim (Nat.not_lt_zero _ hfuel)
  | fuel + 1, i, hfuel, hi, ρ, hf => by
      have hstep := dagStepsValid_step_at steps [] hvalid i hi
      rw [List.nil_append] at hstep
      have hstep_n : isNarrowStep k (steps[i]'hi) = true :=
        List.all_eq_true.mp hnarrow (steps[i]'hi) (List.getElem_mem hi)
      let pref := List.map DAGResStep.clause (steps.take i)
      cases hs : steps[i] with
      | axiomClause c =>
          rw [hs] at hstep hf
          have hc : c ∈ F := of_decide_eq_true hstep
          exact .axiomWin c hc hf
      | weaken idx c =>
          rw [hs] at hstep hf
          change (match pref[idx]? with
            | none => false
            | some c₀ => c₀.all fun lt => decide (lt ∈ c)) = true at hstep
          cases hget : pref[idx]? with
          | none => rw [hget] at hstep; cases hstep
          | some c₀ =>
              rw [hget, List.all_eq_true] at hstep
              obtain ⟨hidx_lt, hidx_len⟩ := index_lt_of_getElem?_take_map steps DAGResStep.clause hget
              have hget_eq := getElem?_take_map steps DAGResStep.clause hidx_lt (Nat.le_of_lt hi)
              change pref[idx]? = some (steps[idx]'hidx_len).clause at hget_eq
              rw [hget] at hget_eq
              have hc₀_eq : c₀ = (steps[idx]'hidx_len).clause := Option.some.inj hget_eq
              have hf₀ : (steps[idx]'hidx_len).clause.falsifiedBy ρ = true := by
                rw [← hc₀_eq, Clause.falsifiedBy_iff]
                intro lt hlt
                exact (Clause.falsifiedBy_iff ρ c).mp hf lt (of_decide_eq_true (hstep lt hlt))
              have hidx_fuel : idx < fuel := Nat.lt_of_lt_of_le hidx_lt (Nat.le_of_lt_succ hfuel)
              exact narrowStepsToStrategyAux steps hvalid hnarrow fuel idx hidx_fuel hidx_len ρ hf₀
      | resolve v iL iR c =>
          rw [hs] at hstep hstep_n hf
          change (match pref[iL]?, pref[iR]? with
            | some cL, some cR =>
                decide (⟨v, true⟩ ∈ cL) && decide (⟨v, false⟩ ∈ cR) &&
                  (cL.all fun lt => decide (lt = ⟨v, true⟩) || decide (lt ∈ c)) &&
                  (cR.all fun lt => decide (lt = ⟨v, false⟩) || decide (lt ∈ c))
            | _, _ => false) = true at hstep
          cases hL : pref[iL]? with
          | none => rw [hL] at hstep; cases hstep
          | some cL =>
              cases hR : pref[iR]? with
              | none => rw [hL, hR] at hstep; cases hstep
              | some cR =>
                  rw [hL, hR] at hstep
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hstep
                  obtain ⟨⟨_, hsubL⟩, hsubR⟩ := hstep
                  obtain ⟨hiL_lt, hiL_len⟩ :=
                    index_lt_of_getElem?_take_map steps DAGResStep.clause hL
                  obtain ⟨hiR_lt, hiR_len⟩ :=
                    index_lt_of_getElem?_take_map steps DAGResStep.clause hR
                  have hcL_eq : cL = (steps[iL]'hiL_len).clause := by
                    have h := getElem?_take_map steps DAGResStep.clause hiL_lt (Nat.le_of_lt hi)
                    change pref[iL]? = some (steps[iL]'hiL_len).clause at h
                    rw [hL] at h
                    exact Option.some.inj h
                  have hcR_eq : cR = (steps[iR]'hiR_len).clause := by
                    have h := getElem?_take_map steps DAGResStep.clause hiR_lt (Nat.le_of_lt hi)
                    change pref[iR]? = some (steps[iR]'hiR_len).clause at h
                    rw [hR] at h
                    exact Option.some.inj h
                  have hiL_fuel : iL < fuel := Nat.lt_of_lt_of_le hiL_lt (Nat.le_of_lt_succ hfuel)
                  have hiR_fuel : iR < fuel := Nat.lt_of_lt_of_le hiR_lt (Nat.le_of_lt_succ hfuel)
                  have hcw : clauseWidth c ≤ k := of_decide_eq_true hstep_n
                  let ρ₀ := assignRestrict ρ (clauseVars c)
                  have hsub₀ : SubAssign ρ₀ ρ := assignRestrict_subAssign ρ (clauseVars c)
                  have hcard₀ : assignCard ρ₀ ≤ k :=
                    Nat.le_trans (assignCard_assignRestrict_le ρ (clauseVars c))
                      (Nat.le_trans (clauseVarWidth_le_clauseWidth c) hcw)
                  have hfc₀ : c.falsifiedBy ρ₀ = true :=
                    falsifiedBy_assignRestrict_of_vars_sub
                      (fun _ hlt => var_mem_clauseVars_of_mem hlt) hf
                  cases hrv : ρ₀ v with
                  | some val =>
                      cases val with
                      | false =>
                          have hfL : (steps[iL]'hiL_len).clause.falsifiedBy ρ₀ = true := by
                            rw [← hcL_eq]
                            exact falsifiedBy_resolve_left hsubL hfc₀ hrv
                          exact .forget ρ₀ hsub₀
                            (narrowStepsToStrategyAux steps hvalid hnarrow fuel iL hiL_fuel hiL_len ρ₀ hfL)
                      | true =>
                          have hfR : (steps[iR]'hiR_len).clause.falsifiedBy ρ₀ = true := by
                            rw [← hcR_eq]
                            exact falsifiedBy_resolve_right hsubR hfc₀ hrv
                          exact .forget ρ₀ hsub₀
                            (narrowStepsToStrategyAux steps hvalid hnarrow fuel iR hiR_fuel hiR_len ρ₀ hfR)
                  | none =>
                      have hfcF : c.falsifiedBy (assignSet ρ₀ v false) = true :=
                        Clause.falsifiedBy_of_sub (subAssign_assignSet_of_none hrv false) hfc₀
                      have hfcT : c.falsifiedBy (assignSet ρ₀ v true) = true :=
                        Clause.falsifiedBy_of_sub (subAssign_assignSet_of_none hrv true) hfc₀
                      have hfL : (steps[iL]'hiL_len).clause.falsifiedBy (assignSet ρ₀ v false) = true := by
                        rw [← hcL_eq]
                        exact falsifiedBy_resolve_left hsubL hfcF (assignSet_self ρ₀ v false)
                      have hfR : (steps[iR]'hiR_len).clause.falsifiedBy (assignSet ρ₀ v true) = true := by
                        rw [← hcR_eq]
                        exact falsifiedBy_resolve_right hsubR hfcT (assignSet_self ρ₀ v true)
                      exact .forget ρ₀ hsub₀
                        (.query v hcard₀
                          (narrowStepsToStrategyAux steps hvalid hnarrow fuel iL hiL_fuel hiL_len
                            (assignSet ρ₀ v false) hfL)
                          (narrowStepsToStrategyAux steps hvalid hnarrow fuel iR hiR_fuel hiR_len
                            (assignSet ρ₀ v true) hfR))

/-- **Constructive Compiler `NarrowRes → GTProverStrategy` (`narrowDAGResProof_to_gtProverStrategy`):**
Compiles any `NarrowRes F k` refutation directly into a `GTProverStrategy F k (emptyAssign n)`
without `Classical.choice`. -/
def narrowDAGResProof_to_gtProverStrategy {n k : Nat} {F : CNF n}
    (π : NarrowRes F k) : GTProverStrategy F k (emptyAssign n) := by
  have hpos : 0 < π.proof.steps.length := List.length_pos_of_ne_nil π.proof.nonempty
  have hlast_lt : π.proof.steps.length - 1 < π.proof.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hnarrow : π.proof.steps.all (isNarrowStep k) = true :=
    (narrowWidth_le_iff_all_isNarrowStep π.proof).mp π.narrow
  have hlast_nil : (π.proof.steps[π.proof.steps.length - 1]'hlast_lt).clause = [] := by
    rw [← List.getLast_eq_getElem π.proof.nonempty]
    exact π.proof.last_nil
  have hf : (π.proof.steps[π.proof.steps.length - 1]'hlast_lt).clause.falsifiedBy
      (emptyAssign n) = true := by
    rw [hlast_nil]
    rfl
  exact narrowStepsToStrategyAux π.proof.steps π.proof.valid hnarrow
    π.proof.steps.length (π.proof.steps.length - 1) hlast_lt hlast_lt (emptyAssign n) hf

/-- Constructive choice-free compiler from operational `r`-round Atserias–Dalmau Spoiler victory
`spoilerWinPos F (k + 1) r ρ = true` directly to `GTProverStrategy F k ρ` with `queryDepth ≤ r`. -/
def spoilerWinPos_to_gtProverStrategy {n k : Nat} (F : CNF n) :
    ∀ (r : Nat) (ρ : PartialAssign n),
      spoilerWinPos F (k + 1) r ρ = true →
      { P : GTProverStrategy F k ρ // P.queryDepth ≤ r }
  | 0, ρ, hwin => by
      dsimp only [spoilerWinPos, CNF.hasFalsifiedClause] at hwin
      cases hfind : F.find? (fun c => c.falsifiedBy ρ) with
      | some c =>
          exact ⟨.axiomWin c (List.mem_of_find?_eq_some hfind) (List.find?_some hfind), Nat.le_refl 0⟩
      | none =>
          exfalso
          obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp hwin
          have hnf := List.find?_eq_none.mp hfind c hc
          rw [hf] at hnf
          cases hnf rfl
  | r + 1, ρ, hwin => by
      cases hfind : F.find? (fun c => c.falsifiedBy ρ) with
      | some c =>
          exact ⟨.axiomWin c (List.mem_of_find?_eq_some hfind) (List.find?_some hfind),
            Nat.zero_le _⟩
      | none =>
          let pred : PartialAssign n → Bool := fun ρ' =>
            (List.finRange n).any fun v =>
              spoilerWinPos F (k + 1) r (assignSet ρ' v false) &&
                spoilerWinPos F (k + 1) r (assignSet ρ' v true)
          cases hsub_find : (subAssignsCardLt n (k + 1) ρ).find? pred with
          | some ρ' =>
              have hρ'_mem := List.mem_of_find?_eq_some hsub_find
              obtain ⟨hcard_succ, hsub⟩ := (mem_subAssignsCardLt_iff ρ ρ').mp hρ'_mem
              have hcard' : assignCard ρ' ≤ k := Nat.le_of_succ_le_succ hcard_succ
              have hpred : pred ρ' = true := List.find?_some hsub_find
              let vpred : Fin n → Bool := fun v =>
                spoilerWinPos F (k + 1) r (assignSet ρ' v false) &&
                  spoilerWinPos F (k + 1) r (assignSet ρ' v true)
              cases hv_find : (List.finRange n).find? vpred with
              | some v =>
                  have hboth := (Bool.and_eq_true _ _).mp (List.find?_some (p := vpred) hv_find)
                  let ⟨onF, hdepthF⟩ :=
                    spoilerWinPos_to_gtProverStrategy F r (assignSet ρ' v false) hboth.1
                  let ⟨onT, hdepthT⟩ :=
                    spoilerWinPos_to_gtProverStrategy F r (assignSet ρ' v true) hboth.2
                  refine ⟨.forget ρ' hsub (.query v hcard' onF onT), ?_⟩
                  dsimp only [GTProverStrategy.queryDepth]
                  exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hdepthF, hdepthT⟩)
              | none =>
                  exfalso
                  obtain ⟨v, hv, hv_ok⟩ := List.any_eq_true.mp hpred
                  have hnf := List.find?_eq_none.mp hv_find v hv
                  exact hnf hv_ok
          | none =>
              exfalso
              rcases (spoilerWinPos_succ_eq_true_iff F (k + 1) r ρ).mp hwin with
                hf | ⟨ρ', hsub, v, hF, hT⟩
              · dsimp only [CNF.hasFalsifiedClause] at hf
                obtain ⟨c, hc, hfc⟩ := List.any_eq_true.mp hf
                have hnf := List.find?_eq_none.mp hfind c hc
                exact hnf hfc
              · have hρ'_mem : ρ' ∈ subAssignsCardLt n (k + 1) ρ :=
                  (mem_subAssignsCardLt_iff ρ ρ').mpr hsub
                have hpred : pred ρ' = true :=
                  List.any_eq_true.mpr ⟨v, List.mem_finRange v, (Bool.and_eq_true _ _).mpr ⟨hF, hT⟩⟩
                have hnf := List.find?_eq_none.mp hsub_find ρ' hρ'_mem
                exact hnf hpred

/-- **Constructive Choice-Free Determinacy (`gtPebbleGameDecide`):**
For every `F : CNF n` and every `k : Nat`, explicitly computes either a Prover winning strategy
`GTProverStrategy F k (emptyAssign n)` or a Delayer winning strategy `GTDelayerStrategy F k`,
strictly within `[propext, Quot.sound]`. -/
def gtPebbleGameDecide {n : Nat} (F : CNF n) (k : Nat) :
    Sum (GTProverStrategy F k (emptyAssign n)) (GTDelayerStrategy F k) :=
  let R := (allPartAssignsLe n (k + 1)).length
  match hw : SpoilerWinsInRounds F (k + 1) R with
  | true =>
      Sum.inl (spoilerWinPos_to_gtProverStrategy F R (emptyAssign n) hw).1
  | false =>
      Sum.inr (duplicatorStrategyToGTDelayer (maximalDuplicatorStrategy F hw))

/-- **Exact Propositional Determinacy (`gt_pebble_game_determinacy`):**
For every `F : CNF n` and `k : Nat`, exactly one of Prover (`GTPebbleGame F k`) or Delayer
(`Nonempty (GTDelayerStrategy F k)`) has a winning strategy in the Galesi–Thapen `k`-pebble game. -/
theorem gt_pebble_game_determinacy {n : Nat} (F : CNF n) (k : Nat) :
    (GTPebbleGame F k ∨ Nonempty (GTDelayerStrategy F k)) ∧
    ¬ (GTPebbleGame F k ∧ Nonempty (GTDelayerStrategy F k)) ∧
    (GTPebbleGame F k ↔ IsEmpty (GTDelayerStrategy F k)) ∧
    (Nonempty (GTDelayerStrategy F k) ↔ ¬ GTPebbleGame F k) := by
  have hexcl : ∀ (hP : GTPebbleGame F k) (hD : Nonempty (GTDelayerStrategy F k)), False := by
    rintro ⟨P⟩ ⟨D⟩
    exact gtProver_gtDelayer_disjoint D D.init_safe P
  have hor : GTPebbleGame F k ∨ Nonempty (GTDelayerStrategy F k) :=
    match gtPebbleGameDecide F k with
    | Sum.inl P => Or.inl ⟨P⟩
    | Sum.inr D => Or.inr ⟨D⟩
  refine ⟨hor, fun ⟨hP, hD⟩ => hexcl hP hD, ?_, ?_⟩
  · exact ⟨fun hP => ⟨fun D => hexcl hP ⟨D⟩⟩,
      fun hemp => hor.resolve_right fun ⟨D⟩ => hemp.false D⟩
  · exact ⟨fun hD hP => hexcl hP hD,
      fun hnot => hor.resolve_left hnot⟩

/-- **Galesi–Thapen Exact Determinacy & Width Equivalence (`gt_pebble_game_iff_narrow_res`):**
For every `F : CNF n` and every `k : Nat` (with zero initial-width restriction):
1. `GTPebbleGame F k ↔ HasNarrowRes F k` (via explicit choice-free compilers in both directions),
2. `GTPebbleGame F k ↔ SpoilerWinsPebbleGame F (k + 1)`,
3. `GTPebbleGame F k ↔ IsEmpty (KConsistencyFamily F (k + 1))`,
4. `GTPebbleGame F k ↔ IsEmpty (GTDelayerStrategy F k)`,
5. `Nonempty (GTDelayerStrategy F k) ↔ Nonempty (KConsistencyFamily F (k + 1))`,
6. Whenever `IsKLocalCNF F k`, `GTPebbleGame F k ↔ HasKWideRes F k`. -/
theorem gt_pebble_game_iff_narrow_res {n : Nat} (F : CNF n) (k : Nat) :
    (GTPebbleGame F k ↔ HasNarrowRes F k) ∧
    (GTPebbleGame F k ↔ SpoilerWinsPebbleGame F (k + 1)) ∧
    (GTPebbleGame F k ↔ IsEmpty (KConsistencyFamily F (k + 1))) ∧
    (GTPebbleGame F k ↔ IsEmpty (GTDelayerStrategy F k)) ∧
    (Nonempty (GTDelayerStrategy F k) ↔ Nonempty (KConsistencyFamily F (k + 1))) ∧
    (IsKLocalCNF F k → (GTPebbleGame F k ↔ HasKWideRes F k)) := by
  have h1 : GTPebbleGame F k ↔ HasNarrowRes F k :=
    ⟨fun ⟨P⟩ => ⟨gtProverStrategy_to_narrowDAGResProof P⟩,
     fun ⟨π⟩ => ⟨narrowDAGResProof_to_gtProverStrategy π⟩⟩
  have hdet := gt_pebble_game_determinacy F k
  have h2 : GTPebbleGame F k ↔ SpoilerWinsPebbleGame F (k + 1) := by
    constructor
    · intro hP
      have hnoD : ¬ Nonempty (GTDelayerStrategy F k) := fun hD => hdet.2.1 ⟨hP, hD⟩
      let R := (allPartAssignsLe n (k + 1)).length
      cases hw : SpoilerWinsInRounds F (k + 1) R with
      | true => exact ⟨R, hw⟩
      | false =>
          exfalso
          exact hnoD ⟨duplicatorStrategyToGTDelayer (maximalDuplicatorStrategy F hw)⟩
    · rintro ⟨r, hr⟩
      exact ⟨(spoilerWinPos_to_gtProverStrategy F r (emptyAssign n) hr).1⟩
  have h3 : GTPebbleGame F k ↔ IsEmpty (KConsistencyFamily F (k + 1)) :=
    h2.trans (spoiler_wins_pebble_game_duality F k).1
  have h5 : Nonempty (GTDelayerStrategy F k) ↔ Nonempty (KConsistencyFamily F (k + 1)) := by
    constructor
    · rintro ⟨D⟩
      exact ⟨D.toKConsistencyFamily⟩
    · rintro ⟨H⟩
      exact hdet.2.2.2.mpr fun hP => (h3.mp hP).false H
  exact ⟨h1, h2, h3, hdet.2.2.1, h5, fun hloc => h1.trans (narrowRes_iff_kWideRes_of_kLocal hloc)⟩

/-! ## Section 4: Unsatisfiability Soundness and `BSW` Width-to-Size Corollaries -/

/-- Any winning Prover strategy in `GTPebbleGame F k` certifies `F.Unsatisfiable`. -/
theorem gtPebbleGame_sound_unsat {n k : Nat} {F : CNF n} (h : GTPebbleGame F k) :
    F.Unsatisfiable := by
  rcases h with ⟨P⟩
  exact dagRes_sound (gtProverStrategy_to_narrowDAGResProof P).proof

/-- Any Delayer winning strategy `GTDelayerStrategy F k` forces every `DAGResProof F` to have
both narrow width and standard width at least `k + 1`. -/
theorem gtDelayer_blocks_narrow_res {n k : Nat} {F : CNF n}
    (D : GTDelayerStrategy F k) (π : DAGResProof F) :
    k + 1 ≤ narrowWidth π ∧ k + 1 ≤ π.width := by
  have hno : ¬ HasNarrowRes F k :=
    fun href => gtDelayerStrategy_blocks_gtPebbleGame D
      ((gt_pebble_game_iff_narrow_res F k).1.mpr href)
  have hnw : k + 1 ≤ narrowWidth π := by
    rcases Nat.lt_or_ge (narrowWidth π) (k + 1) with hlt | hge
    · exact False.elim (hno ⟨⟨π, Nat.le_of_lt_succ hlt⟩⟩)
    · exact hge
  exact ⟨hnw, Nat.le_trans hnw (narrowWidth_le_width π)⟩

/-- **Galesi–Thapen Delayer-to-`BSW` Size Lower Bound (`gtDelayer_bsw_size_lb`):**
Any Delayer winning strategy `GTDelayerStrategy F k` unconditionally forces every
`DAGResProof F` to satisfy `2 ^ ((k + 1 - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size`. -/
theorem gtDelayer_bsw_size_lb {n k : Nat} {F : CNF n}
    (D : GTDelayerStrategy F k) (π : DAGResProof F) :
    2 ^ ((k + 1 - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size := by
  have hmin : ∀ π' : DAGResProof F, k + 1 ≤ π'.width :=
    fun π' => (gtDelayer_blocks_narrow_res D π').2
  exact bsw_dag_width_to_size hmin π

end PNP.GalesiThapenPebbleGameCore

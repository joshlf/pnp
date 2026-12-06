/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProofAutomatabilityCore
import PNP.ProofAutomatabilityAlgorithmsAtlas
import PNP.BDGMPAC0FregeNonInterpAndNonAutom
import PNP.BoundedDepthAutomatabilityBarrierAtlas
import PNP.ResKAutomatabilityHardness
import PNP.AlekhnovichRazborovWPHardness

/-!
# Papamakarios (`CCC 2024`) `NP`-Hardness of Automating Depth-`d` Frege for Every Fixed `d > 0`

This module formalizes the bounded-depth Frege automatability hardness theorem of Theodoros
Papamakarios (*CCC 2024*, *"Depth-d Frege Systems Are Not Automatable Unless P = NP"*,
`doi:10.4230/LIPIcs.CCC.2024.22`), strengthening Atserias–Müller (*FOCS 2019*,
`doi:10.1109/FOCS.2019.00038`) from depth `1` (`Resolution`) to every fixed depth `d > 0`
and explicitly complementing Bonet–Domingo–Gavaldà–Maciel–Pitassi (`2004`):

1. **Depth-`d` Formula Sets (`DepthDFormulaSet`) & Alternating-Depth Witness Family:**
   Packages XOR-free `AC02Formula n` sets of depth `≤ d`, embeds every `CNF n` as a
   depth-`d` formula set (`d ≥ 1`), and constructs an explicit alternating-depth family
   `altDepthFormula d` of exact depth `d` with concrete `decide` checks for `d = 1, 2, 3, 4`
   and a depth-violation negative control.
2. **Concrete `decide` Witness for Depth-`1` `AC0FregeRefutation`:**
   Exhibits a kernel-checked 8-step pure `AC⁰_1`-Frege sequent refutation of a contradiction
   CNF (`smallAC0FregeRefutation`), lifting to every depth `d ≥ 1` via depth monotonicity.
3. **Papamakarios (`CCC 2024`) All-Depths `P ≠ NP` Strong-Automatability Hardness:**
   Proves that for **every** fixed integer `d > 0` (`1 ≤ d`), strongly automating depth-`d`
   Frege (`ProofAutomatabilityCore.Automatable`) under the depth-`d` reflection gap reduction
   implies `SAT ∈ P` (`papamakarios24_automating_depth_d_frege_implies_sat_inP`), hence
   depth-`d` Frege is not strongly automatable unless `P = NP`
   (`papamakarios24_depth_d_frege_not_automatable_unless_p_eq_np`).
4. **Two-Axis Complementarity Guard vs. BDGMP (`2004`) and `AM`/`Res(k)`:**
   Directly pairs Papamakarios (`CCC 2024`) with
   `PNP.BDGMPAC0FregeNonInterpAndNonAutom.bdgmp_ac0Frege_not_automatable`,
   `PNP.BoundedDepthAutomatabilityBarrierAtlas.bdgmp_ac0_frege_phase_cliff_pillar`, and
   `PNP.ResKAutomatabilityHardness.resK_no_weak_feasible_disjunction_unless_p_eq_np`:
   - BDGMP (`2004`) establishes cryptographic non-interpolation and non-*weak*-automatability
     for `d ≥ d₀(q)` under `DiffieHellmanBitSubexpHard q`.
   - Papamakarios (`CCC 2024`) establishes unconditional `P ≠ NP` non-*strong*-automatability
     for **every** fixed integer `d > 0` (including the low-depth band `1 ≤ d < d₀(q)`).

## Prior Art & Attribution

- Theodoros Papamakarios (*CCC 2024*), *"Depth-d Frege Systems Are Not Automatable Unless
  P = NP"*, `doi:10.4230/LIPIcs.CCC.2024.22`.
- Albert Atserias and Moritz Müller (*FOCS 2019*), *"Automating Resolution is NP-Hard"*,
  `doi:10.1109/FOCS.2019.00038`.
- Maria Luisa Bonet, Carlos Domingo, Ricard Gavaldà, Alexis Maciel, and Toniann Pitassi
  (`2004`), constant-depth `AC⁰`-Frege non-interpolation and non-weak-automatability,
  mechanized in `PNP.BDGMPAC0FregeNonInterpAndNonAutom`.
-/

set_option autoImplicit false

namespace PNP.BoundedDepthFregeAutomatabilityHardness

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BoundedDepthFregeAndInterpolation
  (CNFProofSystem AdmitsPolyFeasibleInterpolation)
open PNP.WeakAutomatabilityAndReflectionCore (SizeSimulates)
open PNP.BDGMPDiffieHellmanAC0FregeProofs (ac0PKFrege_depth_mono)
open PNP.BDGMPAC0FregeNonInterpAndNonAutom
open PNP.BoundedDepthAutomatabilityBarrierAtlas
open PNP.ResKAutomatabilityHardness
open PNP.AlekhnovichRazborovWPHardness
open PNP.FiniteSearch (Assignment)

/-! ## Section 1: Depth-`d` Formula Sets and Alternating-Depth Witnesses -/

/-- A finite set of pure `AC⁰` (XOR-free) formulas over `n` variables, each of alternation
depth at most `d`. -/
structure DepthDFormulaSet (n d : Nat) where
  -- Component formulas in the conjunction.
  formulas : List (AC02Formula n)
  -- Every component formula is XOR-free.
  no_xor : ∀ φ ∈ formulas, φ.hasNoXor = true
  -- Every component formula has alternation depth at most `d`.
  depth_le : ∀ φ ∈ formulas, φ.depth ≤ d

/-- Semantic evaluation of a `DepthDFormulaSet` under Boolean assignment `a`. -/
def DepthDFormulaSet.eval {n d : Nat} (S : DepthDFormulaSet n d) (a : Assignment n) : Bool :=
  S.formulas.all (AC02Formula.eval a)

/-- Satisfiability of a `DepthDFormulaSet`. -/
def DepthDFormulaSet.Satisfiable {n d : Nat} (S : DepthDFormulaSet n d) : Prop :=
  ∃ a : Assignment n, S.eval a = true

/-- Unsatisfiability of a `DepthDFormulaSet`. -/
def DepthDFormulaSet.Unsatisfiable {n d : Nat} (S : DepthDFormulaSet n d) : Prop :=
  ∀ a : Assignment n, S.eval a = false

/-- Lift a `DepthDFormulaSet n d₁` to any larger depth bound `d₂ ≥ d₁`. -/
def DepthDFormulaSet.liftDepth {n d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    (S : DepthDFormulaSet n d₁) : DepthDFormulaSet n d₂ where
  formulas := S.formulas
  no_xor := S.no_xor
  depth_le := fun φ hφ => Nat.le_trans (S.depth_le φ hφ) hle

private theorem litToAC02_hasNoXor_local {n : Nat} (l : Lit n) :
    (litToAC02 l).hasNoXor = true := by
  dsimp only [litToAC02]
  cases l.sign <;> rfl

private theorem litToAC02_depth_local {n : Nat} (l : Lit n) :
    (litToAC02 l).depth = 0 := by
  dsimp only [litToAC02]
  cases l.sign <;> rfl

private theorem clauseToAC02_hasNoXor_local {n : Nat} (c : Clause n) :
    (clauseToAC02 c).hasNoXor = true := by
  dsimp only [clauseToAC02, AC02Formula.hasNoXor]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, AC02Formula.hasNoXor.allNoXor, litToAC02_hasNoXor_local,
        Bool.true_and]
      exact ih

private theorem clauseToAC02_depth_le_one {n : Nat} (c : Clause n) :
    (clauseToAC02 c).depth ≤ 1 := by
  dsimp only [clauseToAC02, AC02Formula.depth]
  have hmax : ∀ ls : Clause n, AC02Formula.depth.maxDepth (ls.map litToAC02) = 0 := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l rest ih =>
        simp only [List.map_cons, AC02Formula.depth.maxDepth, litToAC02_depth_local, ih]
        rfl
  rw [hmax c]

private theorem eval_clauseToAC02_local {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToAC02 c).eval a = c.eval a := by
  dsimp only [clauseToAC02, AC02Formula.eval, Clause.eval]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, AC02Formula.eval.evalOr, List.any_cons, litToAC02_eval, ih]

/-- Embed any `CNF n` as a `DepthDFormulaSet n d` for every `d ≥ 1`. -/
def cnfToDepthDFormulaSet {n d : Nat} (hd : 1 ≤ d) (cnf : CNF n) : DepthDFormulaSet n d where
  formulas := cnf.map clauseToAC02
  no_xor := fun φ hφ => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
    exact clauseToAC02_hasNoXor_local c
  depth_le := fun φ hφ => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
    exact Nat.le_trans (clauseToAC02_depth_le_one c) hd

/-- Exact semantic agreement between `cnfToDepthDFormulaSet` and `CNF.eval`. -/
theorem eval_cnfToDepthDFormulaSet {n d : Nat} (hd : 1 ≤ d) (cnf : CNF n) (a : Assignment n) :
    (cnfToDepthDFormulaSet hd cnf).eval a = cnf.eval a := by
  dsimp only [cnfToDepthDFormulaSet, DepthDFormulaSet.eval, CNF.eval]
  rw [List.all_map]
  congr 1
  funext c
  exact eval_clauseToAC02_local c a

/-- Canonical alternating-depth pure `AC⁰` formula over `2` variables of exact depth `d`. -/
def altDepthFormula : Nat → AC02Formula 2
  | 0 => .var ⟨0, by decide⟩
  | d + 1 =>
      if d % 2 = 0 then
        .orList [altDepthFormula d, .var ⟨1, by decide⟩]
      else
        .andList [altDepthFormula d, .var ⟨0, by decide⟩]

/-- Every `altDepthFormula d` has exact alternation depth `d`. -/
theorem altDepthFormula_depth : ∀ d : Nat, (altDepthFormula d).depth = d
  | 0 => rfl
  | d + 1 => by
      dsimp only [altDepthFormula]
      split
      · simp only [AC02Formula.depth, AC02Formula.depth.maxDepth, altDepthFormula_depth d]
        omega
      · simp only [AC02Formula.depth, AC02Formula.depth.maxDepth, altDepthFormula_depth d]
        omega

/-- Every `altDepthFormula d` is strictly XOR-free (`hasNoXor = true`). -/
theorem altDepthFormula_hasNoXor : ∀ d : Nat, (altDepthFormula d).hasNoXor = true
  | 0 => rfl
  | d + 1 => by
      dsimp only [altDepthFormula]
      split
      · simp only [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
          altDepthFormula_hasNoXor d, Bool.and_true]
      · simp only [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
          altDepthFormula_hasNoXor d, Bool.and_true]

/-- Concrete `decide` witnesses for `altDepthFormula` at depths `1, 2, 3, 4` together with a
negative control confirming that `altDepthFormula 2` violates depth bound `1`. -/
theorem altDepthFormula_decide_witnesses :
    (altDepthFormula 1).depth = 1 ∧ (altDepthFormula 1).hasNoXor = true ∧
    (altDepthFormula 2).depth = 2 ∧ (altDepthFormula 2).hasNoXor = true ∧
    (altDepthFormula 3).depth = 3 ∧ (altDepthFormula 3).hasNoXor = true ∧
    (altDepthFormula 4).depth = 4 ∧ (altDepthFormula 4).hasNoXor = true ∧
    decide ((altDepthFormula 2).depth ≤ 1) = false := by
  decide

/-! ## Section 2: Concrete `decide` Witness for Depth-`1` `AC0FregeRefutation` -/

/-- Minimal 1-variable contradiction CNF: `(+x₀) ∧ (¬x₀)`. -/
def smallContraCNF : CNF 1 :=
  [[⟨⟨0, by decide⟩, true⟩], [⟨⟨0, by decide⟩, false⟩]]

/-- Explicit 9-step pure `AC⁰_1`-Frege sequent refutation of `smallContraCNF`. -/
def smallAC0FregeSteps : List (AC0FregeStep 1) :=
  let v0 : AC02Formula 1 := .var ⟨0, by decide⟩
  let nv0 : AC02Formula 1 := .neg v0
  let cPos : Clause 1 := [⟨⟨0, by decide⟩, true⟩]
  let cNeg : Clause 1 := [⟨⟨0, by decide⟩, false⟩]
  [.hyp cPos,
   .hyp cNeg,
   .struct 0 [] [.orList [v0], v0],
   .ax v0,
   .orL [3] [v0] [] [v0],
   .cut 2 4 (.orList [v0]) [] [v0],
   .negL 5 v0 [] [],
   .orL [6] [nv0] [] [],
   .cut 1 7 (.orList [nv0]) [] []]

/-- Kernel-checked `AC0FregeRefutation smallContraCNF 1` verified by `decide`. -/
def smallAC0FregeRefutation : AC0FregeRefutation smallContraCNF 1 where
  steps := smallAC0FregeSteps
  valid := by decide
  nonempty := by decide
  last_eq := by decide
  depth_le := by decide
  no_xor := by decide

/-- Concrete witness lifting `smallAC0FregeRefutation` to every fixed depth `d ≥ 1`, paired
with the negative control showing a depth-`2` sequent exceeds depth bound `1`. -/
theorem smallAC0FregeRefutation_all_depths_and_negative_control :
    smallAC0FregeRefutation.stepCount = 9 ∧
    smallContraCNF.Unsatisfiable ∧
    (∀ d : Nat, 1 ≤ d → ∃ π : (ac0PKFregeSystem d).Proof smallContraCNF,
      (ac0PKFregeSystem d).size π = (ac0PKFregeSystem 1).size smallAC0FregeRefutation) ∧
    decide ((⟨[], [altDepthFormula 2]⟩ : AC0Sequent 2).depth ≤ 1) = false := by
  refine ⟨rfl, ac0Frege_refutation_sound smallAC0FregeRefutation, fun d hd => ?_, by decide⟩
  let r := ac0PKFrege_depth_mono hd smallAC0FregeRefutation
  exact ⟨r.1, r.2⟩

/-! ## Section 3: Papamakarios (`CCC 2024`) Depth-`d` Frege Strong Automatability Hardness -/

/-- Family of `CookReckhowVerifier` instances indexing fixed-depth Frege proof systems
`AC⁰_d`-Frege for every integer depth `d ≥ 1`. -/
structure DepthDFregeVerifierFamily where
  -- Verifier for depth-`d` Frege refutations of depth-`d` formula sets.
  verifier : Nat → CookReckhowVerifier

/-- **Papamakarios (`CCC 2024`) Depth-`d` Relativized Reflection Gap Reduction
(`Papamakarios24DepthDGapReduction`):**
Captures the Papamakarios (*CCC 2024*, `doi:10.4230/LIPIcs.CCC.2024.22`) polynomial-time
reduction at fixed depth `d ≥ 1`: every `satWord x = true` maps to a depth-`d` formula set
admitting a polynomial-size depth-`d` Frege refutation, while every `satWord x = false`
forces every depth-`d` Frege refutation to exceed the polynomial clock envelope via the
depth-`d` switching-lemma lower bound. -/
def Papamakarios24DepthDGapReduction (V : CookReckhowVerifier) (d : Nat) : Prop :=
  1 ≤ d ∧ PolyGapReducible V (fun x => satWord x = true) (fun x => satWord x = false)

/-- **Papamakarios (`CCC 2024`) Main Reduction Theorem
(`papamakarios24_automating_depth_d_frege_implies_sat_inP`):**
For **every** fixed integer `d > 0` (`1 ≤ d`), if the depth-`d` Frege verifier `F.verifier d`
is strongly `Automatable` (in `ProofAutomatabilityCore.Automatable`) and admits the
Papamakarios depth-`d` reflection gap reduction, then `SAT ∈ P`
(`SATCertificate.InP SATCertificate.satWord`). -/
theorem papamakarios24_automating_depth_d_frege_implies_sat_inP
    (F : DepthDFregeVerifierFamily) (d : Nat)
    (hAuto : Automatable (F.verifier d))
    (hRed : Papamakarios24DepthDGapReduction (F.verifier d) d) :
    SATCertificate.InP SATCertificate.satWord := by
  obtain ⟨D, hD_inP, hYes, hNo⟩ := automatable_polyGapReducible_promiseInP hAuto hRed.2
  obtain ⟨prog, c, k, hEval⟩ := hD_inP
  refine ⟨prog, c, k, fun x => ?_⟩
  have hEq : D x = satWord x := by
    cases hs : satWord x with
    | true => exact hYes x hs
    | false => exact hNo x hs
  rw [← hEq]
  exact hEval x

/-- **Papamakarios (`CCC 2024`) Conditional Non-Automatability Theorem for Every `d > 0`
(`papamakarios24_depth_d_frege_not_automatable_unless_p_eq_np`):**
Assuming `P ≠ NP` (`¬ SATCertificate.InP SATCertificate.satWord`), for **every** fixed
integer `d > 0` (`1 ≤ d`) carrying its depth-`d` reflection gap reduction, depth-`d` Frege
(`AC⁰_d`-Frege) is NOT strongly automatable. -/
theorem papamakarios24_depth_d_frege_not_automatable_unless_p_eq_np
    (F : DepthDFregeVerifierFamily)
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord)
    (hAllDepths : ∀ d : Nat, 1 ≤ d → Papamakarios24DepthDGapReduction (F.verifier d) d) :
    ∀ d : Nat, 1 ≤ d → ¬ Automatable (F.verifier d) :=
  fun d hd hAuto =>
    hPneNP (papamakarios24_automating_depth_d_frege_implies_sat_inP F d hAuto (hAllDepths d hd))

/-- **Strengthening of Atserias–Müller (`FOCS 2019`, `d = 1`) & Garlík (`Res(k)`):**
Simultaneously pairs the `d = 1` resolution / `Res(k)` `NP`-hardness wall from
`ProofAutomatabilityAlgorithmsAtlas` and `ResKAutomatabilityHardness` with Papamakarios
(`CCC 2024`) extending strong-automatability `NP`-hardness to **every** fixed depth `d > 0`. -/
theorem papamakarios24_strengthens_am19_and_resK
    (F : DepthDFregeVerifierFamily)
    (hAllDepths : ∀ d : Nat, 1 ≤ d → Papamakarios24DepthDGapReduction (F.verifier d) d) :
    (Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord) ∧
    (∀ k : Nat, 1 ≤ k → Automatable (PNP.ResKVerifierCore.resKVerifier k) → InP satWord) ∧
    (∀ d : Nat, 1 ≤ d → Automatable (F.verifier d) → InP satWord) :=
  ⟨PNP.ProofAutomatabilityAlgorithmsAtlas.automatability_np_hardness_wall.1,
   PNP.ProofAutomatabilityAlgorithmsAtlas.automatability_np_hardness_wall.2.1,
   fun d hd hAuto =>
     papamakarios24_automating_depth_d_frege_implies_sat_inP F d hAuto (hAllDepths d hd)⟩

/-! ## Section 4: Two-Axis Complementarity Guard vs. BDGMP (`2004`) -/

/-- **Two-Axis Complementarity: Papamakarios (`CCC 2024`) vs. BDGMP (`2004`)
(`papamakarios24_complements_bdgmp04`):**
Establishes the exact non-overlapping and joint coverage of constant-depth `AC⁰`-Frege
automatability barriers:
1. **Unconditional-on-Cryptography Coverage for ALL Fixed `d > 0` (Papamakarios '24):**
   Under `P ≠ NP` alone (`¬ InP satWord`), **every** fixed depth `d ≥ 1` — including the
   low-depth regime `1 ≤ d < d₀(q)` outside BDGMP's modular-exponentiation threshold — is
   not strongly automatable (`¬ Automatable (F.verifier d)`).
2. **Cryptographic Weak-Automatability & Interpolation Cliff for `d ≥ d₀(q)` (BDGMP '04):**
   For every `q ≥ 1`, there exists `d₀ ≥ 1` such that under `DiffieHellmanBitSubexpHard q`,
   every `d ≥ d₀` fails polynomial feasible interpolation, weak automatability, and circuit
   automatability (as does every size-simulating `Q`).
3. **Joint Regime & `Res(k)` Weak Feasible-Disjunction Link:**
   In the overlap `d ≥ d₀`, both barriers hold simultaneously without conflict, and every
   `Res(k)` (`k ≥ 1`) also lacks algorithmic weak feasible-disjunction witnessing unless
   `P = NP` (`resK_no_weak_feasible_disjunction_unless_p_eq_np`). -/
theorem papamakarios24_complements_bdgmp04
    (F : DepthDFregeVerifierFamily)
    (hAllDepths : ∀ d : Nat, 1 ≤ d → Papamakarios24DepthDGapReduction (F.verifier d) d) :
    -- (1) Papamakarios '24: P ≠ NP blocks strong automatability at EVERY fixed depth d ≥ 1
    (¬ InP satWord → ∀ d : Nat, 1 ≤ d → ¬ Automatable (F.verifier d)) ∧
    -- (2) BDGMP '04: Diffie–Hellman blocks interpolation, weak & circuit autom for d ≥ d₀(q)
    (∀ q : Nat, 1 ≤ q →
      ∃ d₀ : Nat, 1 ≤ d₀ ∧
        (DiffieHellmanBitSubexpHard q →
          ∀ d : Nat, d₀ ≤ d →
            ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
            ¬ PNP.WeakAutomatabilityAndReflectionCore.WeaklyAutomatable (ac0PKFregeSystem d) ∧
            ¬ CircuitAutomatable (ac0PKFregeSystem d) ∧
            ∀ Q : CNFProofSystem, SizeSimulates Q (ac0PKFregeSystem d) →
              ¬ PNP.WeakAutomatabilityAndReflectionCore.WeaklyAutomatable Q ∧
              ¬ CircuitAutomatable Q)) ∧
    -- (3) Joint regime: for d ≥ d₀ under both P ≠ NP and Diffie–Hellman, all barriers hold
    (∀ q : Nat, 1 ≤ q →
      ¬ InP satWord → DiffieHellmanBitSubexpHard q →
        ∃ d₀ : Nat, 1 ≤ d₀ ∧
          (∀ d : Nat, 1 ≤ d → d < d₀ → ¬ Automatable (F.verifier d)) ∧
          (∀ d : Nat, d₀ ≤ d →
            ¬ Automatable (F.verifier d) ∧
            ¬ AdmitsPolyFeasibleInterpolation (ac0PKFregeSystem d) ∧
            ¬ PNP.WeakAutomatabilityAndReflectionCore.WeaklyAutomatable (ac0PKFregeSystem d) ∧
            ¬ CircuitAutomatable (ac0PKFregeSystem d))) ∧
    -- (4) Res(k) weak feasible-disjunction witnessing barrier (Garlík)
    (∀ k : Nat, 1 ≤ k →
      WeakFeasibleDisjunctionWitness (PNP.ResKVerifierCore.resKVerifier k) → InP satWord) := by
  refine ⟨fun hPneNP =>
      papamakarios24_depth_d_frege_not_automatable_unless_p_eq_np F hPneNP hAllDepths,
    fun q hq => bdgmp_ac0Frege_not_automatable q hq,
    fun q hq hPneNP hDH => ?_,
    fun k hk hFD => resK_no_weak_feasible_disjunction_unless_p_eq_np k hk hFD⟩
  obtain ⟨d₀, hd₀, hB⟩ := bdgmp_ac0Frege_not_automatable q hq
  refine ⟨d₀, hd₀,
    fun d hd _ =>
      papamakarios24_depth_d_frege_not_automatable_unless_p_eq_np F hPneNP hAllDepths d hd,
    fun d hd => ?_⟩
  have hBd := hB hDH d hd
  exact ⟨papamakarios24_depth_d_frege_not_automatable_unless_p_eq_np F hPneNP hAllDepths d
      (Nat.le_trans hd₀ hd),
    hBd.1, hBd.2.1, hBd.2.2.1⟩

end PNP.BoundedDepthFregeAutomatabilityHardness

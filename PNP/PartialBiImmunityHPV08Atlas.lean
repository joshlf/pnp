/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HPV08PartialBiImmunityAndHeuristicsCore
import PNP.HPV08HonestReductionsAndNPCompletenessCore
import PNP.HPV08ExpGreedyExistenceAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Unified Atlas: Partial Bi-Immunity, Honest Reductions, and `EXP` Existence (Hitchcock–Pavan–Vinodchandran 2008)

This capstone atlas unites the three preceding Hitchcock–Pavan–Vinodchandran (2008 / 2004)
formalization modules (`PNP.HPV08PartialBiImmunityAndHeuristicsCore`,
`PNP.HPV08HonestReductionsAndNPCompletenessCore`, and
`PNP.HPV08ExpGreedyExistenceAndSharpnessTheorem`) and connects them through five live public
cross-module bridges across the repository:

1. **Regular Finite-List Languages Violate Half-Exponential Partial Bi-Immunity
   (`hpv08_finite_automata_not_half_exp_bi_immune_bridge`):**
   Bridges `PNP.FiniteAutomata` by compiling every finite word list `words : List Word` into an
   explicit linear-time `Prog` (`memWordListProg`), proving `InP (PNP.FiniteAutomata.decideWord words)`,
   deducing `¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 1)) (PNP.FiniteAutomata.decideWord words)`,
   and showing that no regular finite-list language is `P`-isomorphic to `expBiImmuneLang`.
2. **Primitive-Recursive Peano Proof Checking vs. Unconditional `EXP` Greedy Partial Bi-Immunity
   (`hpv08_peano_proof_vs_exp_partial_bi_immunity_bridge`):**
   Bridges `PNP.ComputablePeanoProof`, pairing sound primitive-recursive Peano proof checking
   (`checkProofPeanoNat_iff`, `primrecRel_proof_peano`, `primrecPred_proof_peano`,
   `checkProofBlueprint_eval_nat`, and `checkProofPeanoNat_thirteen_iff`) with the equivalence
   between partial `P`-bi-immunity and sparse consistent `P`-heuristics, the universal `f = 1`
   impossibility floor, and unconditional `(2 * n + 1)`-partial `P`-bi-immunity in `InEXP`.
3. **Alternating Complexity (`APTIME = PSPACE`, `APSPACE = EXPTIME`, `Σ_k ⊆ DSPACE`) vs.
   `expBiImmuneLang ∈ EXP \ P` (`hpv08_cks_alternation_vs_exp_partial_bi_immunity_bridge`):**
   Bridges `PNP.CKSAPTimeEqPSPACETheorem`, placing Chandra–Kozen–Stockmeyer's alternating
   time/space simulations alongside `expBiImmuneLang_inEXP`, polynomial and subexponential partial
   `P`-bi-immunity of `expBiImmuneLang`, and the unconditional separation `InP ≠ InEXP`.
4. **`OracleQBF` Self-Reducibility vs. `CNF-SAT` Dense Core and `expBiImmuneLang` Non-Cylinder
   Structure (`hpv08_self_reducible_qbf_vs_partial_bi_immunity_bridge`):**
   Bridges `PNP.SelfReduciblePSPACE`, contrasting `QBF`-collapsing oracle existence and uniform
   solver refutation (`qbfOracleSatBool_iff_sat`, `bstarQBF_collapsing`,
   `no_uniform_qbf_collapsing_solver`) against the dense syntactic `UNSAT` core of `cnfSatLang`,
   the preclusion of `1-1`, `P`-invertible reductions into `expBiImmuneLang`, and the `P ≠ NP`
   and non-isomorphism consequences of subexponential partial `P`-bi-immunity in `InNP`.
5. **Grand Barrier Synthesis Capstone (`hpv08_grand_barrier_synthesis_bridge`):**
   Bridges `PNP.GrandBarrierSynthesis` (strictly isolating `[Entailment.Consistent Peano]` on
   this single theorem while keeping the main unified atlas `hpv08_partial_bi_immunity_atlas`
   completely free of Peano consistency assumptions), pairing the flagship partial bi-immunity
   theorems with the constructive non-uniform circuit lower bound, the seven-way
   `¬ SATCertificate.InP satWord` equivalence, and the four-barrier time-space ceilings.

## Honest Scope and Modeling Notes

- Complexity classes (`InFP`, `InP`, `InNP`, `InEXP`), `P`-isomorphism (`PIsomorphic`,
  `LinearPIsomorphic`), and `1-1`, `P`-invertible reductions (`IsPInvertibleWitness`) are
  formalized over the concrete, countable clocked word-program algebra `Prog` with explicit fuel
  accounting (`evalSteps`, `evalOut`, `polyClock`, `expClock`) and bounded universal
  self-simulation (`Prog.univSim`).
- Almost-everywhere `f(n)`-partial `P`-bi-immunity (`IsAEPartialPBiImmune`) is proved equivalent
  to slice-consistent 3-valued `P`-heuristic sparsity (`hpv08_partial_bi_immune_iff_heuristic_bound`),
  shown impossible at threshold `f(n) = 1` for every language (`hpv08_ae_one_partial_bi_immune_impossible`),
  refuted on `InP` at `2 ^ (n - 1)` and on `cnfSatLang` at `2 ^ (n - 3)`, and realized
  unconditionally in `InEXP` at linear threshold `2 * n + 1` via greedy unfixed-witness matching
  (`hpv08_exists_linear_ae_partial_bi_immune_in_exp`).
- All proofs use only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`).

## References

- John M. Hitchcock, Aduri Pavan, and N. V. Vinodchandran (2008), *Partial Bi-immunity, Scaled
  Dimension, and NP-Completeness*, Theory of Computing Systems 42(1):131–142
  (`doi:10.1007/s00224-007-9000-2`).
- John M. Hitchcock, Aduri Pavan, and N. V. Vinodchandran (2004), *Partial Bi-immunity, Scaled
  Dimension, and NP-Completeness*, Proceedings of the 19th Annual IEEE Conference on Computational
  Complexity (CCC 2004), pp. 136–143 (`doi:10.1109/ccc.2004.1313842`).
-/

namespace PNP.HPV08

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Regular Languages Violate Partial Bi-Immunity) -/

/-- Explicit sequential `Prog` deciding membership in a fixed finite list `words : List Word`
by cascading constant-word equality tests (`Prog.eqPair`) and conditionals (`Prog.cond`). -/
def memWordListProg : List Word → Prog
  | [] => .const [false]
  | w :: ws =>
      .cond (.comp .eqPair (.pair .id (.const w))) (.const [true]) (memWordListProg ws)

/-- Linear fuel slope constant sufficient for `memWordListProg words` on any input length. -/
def memWordListCost : List Word → Nat
  | [] => 2
  | w :: ws => 3 * w.length + 12 + memWordListCost ws

/-- Exact evaluation and linear-time step bound for `memWordListProg`. -/
theorem memWordListProg_eval (words : List Word) (x : Word) :
    evalOut (memWordListProg words) x (polyClock (memWordListCost words) 1 x.length) =
      some [decide (x ∈ words)] := by
  induction words with
  | nil =>
      have hconst : evalOut (.const [false]) x 2 = some [false] := by
        unfold evalOut
        simp [evalSteps, spendFuel]
      have hle : 2 ≤ polyClock (memWordListCost []) 1 x.length := by
        simp [memWordListCost, polyClock]
      simpa [memWordListProg] using evalOut_mono hle hconst
  | cons w ws ih =>
      have hid : evalOut .id x 1 = some x := by
        unfold evalOut
        simp [evalSteps]
      have hcw : evalOut (.const w) x (w.length + 1) = some w := by
        unfold evalOut
        simp [evalSteps, spendFuel]
      have heq : evalOut (.comp .eqPair (.pair .id (.const w))) x
          ((1 + (w.length + 1) + (pairWord x w).length + 1) + ((pairWord x w).length + 1) + 1) =
            some [decide (x = w)] :=
        evalOut_comp (evalOut_pair hid hcw)
          (show evalOut .eqPair (pairWord x w) ((pairWord x w).length + 1) =
              some [decide (x = w)] by
            unfold evalOut
            simp [evalSteps, spendFuel])
      have hpair : (pairWord x w).length = 2 * x.length + 1 + w.length := pairWord_length x w
      have hmul : 3 * w.length + 12 + 4 * x.length ≤ (3 * w.length + 12) * (x.length + 1) := by
        nlinarith
      by_cases hxw : x = w
      · have hct : evalOut (.const [true]) x 2 = some [true] := by
          unfold evalOut
          simp [evalSteps, spendFuel]
        have hcond := evalOut_cond_true (pF := memWordListProg ws) heq (by simp [hxw]) hct
        have htot :
            ((1 + (w.length + 1) + (pairWord x w).length + 1) + ((pairWord x w).length + 1) + 1) +
              2 + 1 ≤ polyClock (memWordListCost (w :: ws)) 1 x.length := by
          unfold polyClock
          simp only [pow_one, memWordListCost]
          rw [hpair]
          nlinarith
        simpa [memWordListProg, hxw] using evalOut_mono htot hcond
      · have hcond := evalOut_cond_false (pT := .const [true]) heq (by simp [hxw]) ih
        have htot :
            ((1 + (w.length + 1) + (pairWord x w).length + 1) + ((pairWord x w).length + 1) + 1) +
              polyClock (memWordListCost ws) 1 x.length + 1 ≤
              polyClock (memWordListCost (w :: ws)) 1 x.length := by
          unfold polyClock
          simp only [pow_one, memWordListCost]
          rw [hpair]
          nlinarith
        simpa [memWordListProg, hxw] using evalOut_mono htot hcond

/-- Every compiled finite-list regular language `PNP.FiniteAutomata.decideWord words` lies in
`InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨memWordListProg words, memWordListCost words, 1, fun x => ?_⟩
  have hdec : decide (x ∈ words) = PNP.FiniteAutomata.decideWord words x := by
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (PNP.FiniteAutomata.decideWord_iff words x).symm
  simpa [hdec] using memWordListProg_eval words x

/-- No polynomial-time language `L ∈ InP` can be `P`-isomorphic to `expBiImmuneLang`. -/
theorem inP_not_pIsomorphic_expBiImmune {L : Lang} (hL : InP L) :
    ¬ PIsomorphic L expBiImmuneLang := by
  rintro ⟨g, inv, _, hinv, _, hright, hmem⟩
  have hEq : expBiImmuneLang = fun y => L (inv y) := by
    funext y
    have hm := hmem (inv y)
    rw [hright y] at hm
    exact hm.symm
  have hexpP : InP expBiImmuneLang := by
    rw [hEq]
    exact inP_pullback hinv hL
  exact hpv08_exp_not_inP.1 hexpP

/-- **Live Bridge 1 (`hpv08_finite_automata_not_half_exp_bi_immune_bridge`):**
Compiles every finite-list regular language from `PNP.FiniteAutomata` into a linear-time `Prog`
inside `InP`, proving live that `PNP.FiniteAutomata.decideWord words` violates
`2 ^ (n - 1)`-partial `P`-bi-immunity and cannot be `P`-isomorphic to `expBiImmuneLang`, alongside
`PNP.FiniteAutomata.list_language_regular` and `PNP.FiniteAutomata.diagonal_language_regular`. -/
theorem hpv08_finite_automata_not_half_exp_bi_immune_bridge :
    (∀ words : List Word,
      _root_.Language.IsRegular ({input | input ∈ words} : _root_.Language Bool) ∧
      (∀ x : Word, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 1)) (PNP.FiniteAutomata.decideWord words) ∧
      ¬ PIsomorphic (PNP.FiniteAutomata.decideWord words) expBiImmuneLang) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      _root_.Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : _root_.Language Bool)) := by
  refine ⟨fun words => ?_, PNP.FiniteAutomata.diagonal_language_regular⟩
  have hP := finiteAutomata_decideWord_inP words
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words,
    hP,
    hpv08_no_lang_in_P_is_half_exp_bi_immune hP,
    inP_not_pIsomorphic_expBiImmune hP⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Peano Proof Checking vs. `EXP` Bi-Immunity) -/

open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
  FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic in
open scoped FFL.FirstOrder.Arithmetic in
/-- **Live Bridge 2 (`hpv08_peano_proof_vs_exp_partial_bi_immunity_bridge`):**
Pairs sound primitive-recursive Peano proof verification (`PNP.ComputablePeanoProof`: exact
equivalence `checkProofPeanoNat_iff`, `primrecRel_proof_peano`, `primrecPred_proof_peano`,
`checkProofBlueprint_eval_nat`, and `checkProofPeanoNat_thirteen_iff` for falsum proofs) with
Hitchcock–Pavan–Vinodchandran's consistent-heuristic characterization of partial `P`-bi-immunity,
the universal `f = 1` impossibility floor, and unconditional `(2 * n + 1)`-partial `P`-bi-immunity
in `InEXP` (with zero Peano consistency assumptions). -/
theorem hpv08_peano_proof_vs_exp_partial_bi_immunity_bridge :
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof (V := Nat) Peano d φ) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
        Proof Peano d φ) ∧
    (∀ m : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
        PNP.FiniteObstruction.badCode m) ∧
    (∀ (f : Nat → Nat) (L : Lang),
      IsAEPartialPBiImmune f L ↔
        ∀ h : Word → TriVal, IsPHeuristic h →
          ∃ N : Nat, ∀ n ≥ N, IsSliceConsistentHeuristic h L n →
            sliceCard (heuristicPos h) n < f n ∧
            sliceCard (heuristicNeg h) n < f n ∧
            sliceCard (heuristicDecided h) n < 2 * f n) ∧
    ((∀ L : Lang, ¬ IsAEPartialPBiImmune (fun _ => 1) L) ∧
      (∃ L : Lang, InEXP L ∧ IsAEPartialPBiImmune (fun n => 2 * n + 1) L)) ∧
    (¬ InP expBiImmuneLang ∧ InP ≠ InEXP) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofBlueprint_eval_nat,
   PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff,
   hpv08_partial_bi_immune_iff_heuristic_bound,
   hpv08_sharpness_floor_vs_exp_linear,
   hpv08_exp_not_inP⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Alternation vs. `EXP` Partial Bi-Immunity) -/

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore in
/-- **Live Bridge 3 (`hpv08_cks_alternation_vs_exp_partial_bi_immunity_bridge`):**
Places Chandra–Kozen–Stockmeyer's alternating complexity characterizations
(`aptime_pspace_simulations`, `apspace_exptime_simulations`, and `sigma_in_dspace` from
`PNP.CKSAPTimeEqPSPACETheorem`) alongside `expBiImmuneLang ∈ InEXP`, its linear (`2 * n + 1`),
polynomial (`n ^ d` for `d ≥ 2`), and subexponential (`2 ^ (intRoot k n)` for `k ≥ 1`)
almost-everywhere partial `P`-bi-immunity, and the unconditional separation `InP ≠ InEXP`. -/
theorem hpv08_cks_alternation_vs_exp_partial_bi_immunity_bridge :
    (InEXP expBiImmuneLang ∧
      IsAEPartialPBiImmune (fun n => 2 * n + 1) expBiImmuneLang ∧
      (∀ d : Nat, 2 ≤ d → IsAEPartialPBiImmune (fun n => n ^ d) expBiImmuneLang) ∧
      (∀ k : Nat, 1 ≤ k → IsAEPartialPBiImmune (fun n => 2 ^ (intRoot k n)) expBiImmuneLang) ∧
      ¬ InP expBiImmuneLang ∧ InP ≠ InEXP) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : Nat),
        ∀ x : List Bool,
          dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.EXPTIME1 L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ) (T : ℕ → ℕ) (k : ℕ),
        ∀ x : List Bool,
          (L x = true ↔
            (tableauATM
                (M.tableau (PNP.CKSAPTimeEqPSPACETheorem.inputCfg q₀ blank sym x))
                (Finset.univ : Finset (Γ × Option Q)).toList
                ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
              (2 * T x.length + 1) (.root (T x.length)) = true) ∧
          (tableauATM
              (M.tableau (PNP.CKSAPTimeEqPSPACETheorem.inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound
            TabCfg.size
            (2 * (x.length ^ k + k) + 7) (.root (T x.length))) :=
  ⟨⟨expBiImmuneLang_inEXP,
    expBiImmuneLang_ae_partial_bi_immune,
    fun _ hd => hpv08_exp_poly_bi_immune hd,
    fun _ hk => hpv08_exp_subexp_bi_immune hk,
    hpv08_exp_not_inP.1,
    hpv08_exp_not_inP.2⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
   PNP.CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations.2⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (`QBF` Cylinder vs. Non-Cylinder Structure) -/

open PNP.OracleTapeMachine in
/-- **Live Bridge 4 (`hpv08_self_reducible_qbf_vs_partial_bi_immunity_bridge`):**
Contrasts the `PSPACE`-complete `OracleQBF` self-reducible structure and collapsing-oracle
non-uniformity (`qbfOracleSatBool_iff_sat`, `bstarQBF_collapsing`,
`no_uniform_qbf_collapsing_solver` from `PNP.SelfReduciblePSPACE`) with the dense syntactic
`UNSAT` core of `cnfSatLang`, the non-`P`-isomorphism and `1-1` `P`-invertible hardness
obstruction for `expBiImmuneLang`, and the `P ≠ NP` and non-isomorphism consequences of
subexponential partial `P`-bi-immunity in `InNP`. -/
theorem hpv08_self_reducible_qbf_vs_partial_bi_immunity_bridge :
    InNP cnfSatLang ∧
    (¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 1)) cnfSatLang ∧
      ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 3)) cnfSatLang) ∧
    (∀ {L : Lang}, PIsomorphic L cnfSatLang →
      ∃ d : Nat, 1 ≤ d ∧ ¬ IsAEPartialPBiImmune (fun n => 2 ^ (intRoot d n)) L) ∧
    (¬ PIsomorphic expBiImmuneLang cnfSatLang ∧
      ∀ (g inv : Word → Word), IsPInvertibleWitness g inv →
        ¬ (∀ x : Word, zeroPrefixLang x = expBiImmuneLang (g x))) ∧
    ((∃ L : Lang, InNP L ∧ ∀ k : Nat, 1 ≤ k →
        IsAEPartialPBiImmune (fun n => 2 ^ (intRoot k n)) L) →
      InP ≠ InNP ∧ ∃ L : Lang, InNP L ∧ ¬ InP L ∧ ¬ PIsomorphic L cnfSatLang) ∧
    (∀ (A : Word → Bool) (xs : Word),
      PNP.SelfReduciblePSPACE.qbfOracleSatBool A xs = true ↔
        PNP.SelfReduciblePSPACE.OracleQBF.Sat A xs) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨cnfSatLang_inNP,
   hpv08_sat_not_dense_partial_bi_immune,
   fun hiso => hpv08_pIsomorphic_sat_not_subexp_bi_immune hiso,
   hpv08_exp_not_pIsomorphic_sat_and_not_inv_hard,
   hpv08_np_partial_bi_immune_consequences,
   PNP.SelfReduciblePSPACE.qbfOracleSatBool_iff_sat,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 5: Unified Main Atlas Theorem (Zero Peano Consistency Assumptions) -/

/-- **Unified Atlas (`hpv08_partial_bi_immunity_atlas`):**
Master Peano-consistency-free theorem uniting all pillars of the Hitchcock–Pavan–Vinodchandran
(2008 / 2004) formalization and its live repository bridges:
1. Equivalence of `IsAEPartialPBiImmune` with sparse consistent 3-valued `P`-heuristics,
   half-exponential refutation on all `InP` languages, and universal `f = 1` impossibility;
2. Many-one preimage density transfer, dense `UNSAT` core refutation on `cnfSatLang`,
   `1-1` `P`-invertible stretch-`k` obstruction, and the `P ≠ NP` / non-isomorphism consequences
   of subexponential and linear-exponent partial `P`-bi-immunity in `InNP`;
3. Unconditional `InEXP` existence of a `(2 * n + 1)`-partially `P`-bi-immune language
   (`expBiImmuneLang`), its polynomial/subexponential corollaries, `InP ≠ InEXP`, and sharpness
   against `f = 1`;
4. All three kernel-checked (`decide`) witnesses (four size-`5` sets greedy matching, singleton
   collision impossibility, and concrete `cnfSatLang` dense `UNSAT` core counts at `n = 3, 5`);
5. Live Peano-consistency-free bridges to `PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`,
   `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`, and the Peano-free components of
   `PNP.GrandBarrierSynthesis`. -/
theorem hpv08_partial_bi_immunity_atlas :
    -- (1) Core Partial Bi-Immunity & Consistent `P`-Heuristics:
    ((∀ (f : Nat → Nat) (L : Lang),
        IsAEPartialPBiImmune f L ↔
          ∀ h : Word → TriVal, IsPHeuristic h →
            ∃ N : Nat, ∀ n ≥ N, IsSliceConsistentHeuristic h L n →
              sliceCard (heuristicPos h) n < f n ∧
              sliceCard (heuristicNeg h) n < f n ∧
              sliceCard (heuristicDecided h) n < 2 * f n) ∧
      (∀ {L : Lang}, InP L → ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 1)) L) ∧
      (∀ L : Lang, ¬ IsAEPartialPBiImmune (fun _ => 1) L)) ∧
    -- (2) Honest Reductions, `CNF-SAT` Core Obstruction, and `NP` Consequences:
    ((∀ {f : Nat → Nat} {L₀ L₁ C : Lang} {g : Word → Word},
        InFP g → (∀ x : Word, L₀ x = L₁ (g x)) → InP C → IsAEPartialPBiImmune f L₀ →
          InP (fun x => C (g x)) ∧
          ((∀ y : Word, C y = true → L₁ y = true) →
            ∃ N : Nat, ∀ n ≥ N, sliceCard (fun x => C (g x)) n < f n) ∧
          ((∀ y : Word, C y = true → complLang L₁ y = true) →
            ∃ N : Nat, ∀ n ≥ N, sliceCard (fun x => C (g x)) n < f n)) ∧
      (¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 1)) cnfSatLang ∧
        ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 3)) cnfSatLang) ∧
      (∀ {A : Lang} {g inv : Word → Word} {c k : Nat},
        IsPInvertibleWitness g inv →
        (∀ x : Word, zeroPrefixLang x = A (g x)) →
        (∀ x : Word, (g x).length ≤ c * (x.length + 1) ^ k) →
          ¬ IsAEPartialPBiImmune (fun n => 2 ^ (intRoot (k + 1) n)) A) ∧
      ((∃ L : Lang, InNP L ∧ ∀ k : Nat, 1 ≤ k →
          IsAEPartialPBiImmune (fun n => 2 ^ (intRoot k n)) L) →
        InP ≠ InNP ∧ ∃ L : Lang, InNP L ∧ ¬ InP L ∧ ¬ PIsomorphic L cnfSatLang) ∧
      ((∃ L : Lang, InNP L ∧ ∀ k : Nat, 1 ≤ k →
          IsAEPartialPBiImmune (fun n => 2 ^ (n / (k + 1))) L) →
        InP ≠ InNP ∧ ∃ L : Lang, InNP L ∧ ¬ InP L ∧ ¬ LinearPIsomorphic L cnfSatLang)) ∧
    -- (3) Unconditional `EXP` Greedy Existence, Corollaries, and Sharpness:
    ((∃ L : Lang, InEXP L ∧ IsAEPartialPBiImmune (fun n => 2 * n + 1) L) ∧
      (∀ d : Nat, 2 ≤ d → IsAEPartialPBiImmune (fun n => n ^ d) expBiImmuneLang) ∧
      (∀ k : Nat, 1 ≤ k → IsAEPartialPBiImmune (fun n => 2 ^ (intRoot k n)) expBiImmuneLang) ∧
      (¬ InP expBiImmuneLang ∧ InP ≠ InEXP) ∧
      (¬ PIsomorphic expBiImmuneLang cnfSatLang ∧
        ∀ (g inv : Word → Word), IsPInvertibleWitness g inv →
          ¬ (∀ x : Word, zeroPrefixLang x = expBiImmuneLang (g x)))) ∧
    -- (4) Kernel-Checked `decide` Sharpness Witnesses:
    (((greedyAssign fourSetsOfFive).length = 4 ∧
        (tableKeys (greedyAssign fourSetsOfFive)).Nodup ∧
        fourSetsOfFive.all
          (fun r => r.1.any (fun y => tableLookup (greedyAssign fourSetsOfFive) y == some (!r.2))) =
          true) ∧
      (∀ b : Bool,
        ¬ (([false, false, false] ∈ [[false, false, false]] ∧ b = false) ∧
           ([false, false, false] ∈ [[false, false, false]] ∧ b = true))) ∧
      (((List.range 8).map (fixedBits 3) |>.filter (fun w => zeroPrefixLang w)).length = 4 ∧
        ((List.range 8).map (fixedBits 3) |>.filter (fun w => cnfTrivialUnsatCore w)).length = 1 ∧
        ((List.range 32).map (fixedBits 5) |>.filter (fun w => zeroPrefixLang w)).length = 16 ∧
        ((List.range 32).map (fixedBits 5) |>.filter (fun w => cnfTrivialUnsatCore w)).length = 4)) ∧
    -- (5) Live Peano-Consistency-Free Repository Bridges:
    ((∀ words : List Word,
        InP (PNP.FiniteAutomata.decideWord words) ∧
        ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 1)) (PNP.FiniteAutomata.decideWord words)) ∧
      PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hw1 := witness_greedy_four_sets_of_five
  have hw3 := witness_cnf_unsat_core_dense
  exact ⟨⟨hpv08_partial_bi_immune_iff_heuristic_bound,
      fun hP => hpv08_no_lang_in_P_is_half_exp_bi_immune hP,
      hpv08_ae_one_partial_bi_immune_impossible⟩,
    ⟨fun hg hred hC hbi => hpv08_m_reduction_preimage_bound hg hred hC hbi,
      hpv08_sat_not_dense_partial_bi_immune,
      fun hinv hred hstr => hpv08_honest_inv_hard_not_subexp_bi_immune hinv hred hstr,
      hpv08_np_partial_bi_immune_consequences,
      hpv08_np_linear_partial_bi_immune_consequences⟩,
    ⟨hpv08_exists_linear_ae_partial_bi_immune_in_exp,
      fun _ hd => hpv08_exp_poly_bi_immune hd,
      fun _ hk => hpv08_exp_subexp_bi_immune hk,
      hpv08_exp_not_inP,
      hpv08_exp_not_pIsomorphic_sat_and_not_inv_hard⟩,
    ⟨hw1,
      witness_singleton_collision_impossible,
      ⟨hw3.1, hw3.2.1, hw3.2.2.2.2.1, hw3.2.2.2.2.2.1⟩⟩,
    ⟨fun words =>
        ⟨finiteAutomata_decideWord_inP words,
         hpv08_no_lang_in_P_is_half_exp_bi_immune (finiteAutomata_decideWord_inP words)⟩,
      PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
      PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-! ## Section 6: Bridge 5 — `PNP.GrandBarrierSynthesis` (Isolated Peano-Consistent Capstone) -/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **Live Bridge 5 (`hpv08_grand_barrier_synthesis_bridge`):**
Isolated `[Entailment.Consistent Peano]` capstone connecting the flagship
Hitchcock–Pavan–Vinodchandran partial `P`-bi-immunity theorems (unconditional `InEXP` linear
partial bi-immunity, universal `f = 1` impossibility, non-`P`-isomorphism to `cnfSatLang`, and
`NP` partial bi-immunity consequences) with `PNP.GrandBarrierSynthesis` (constructive non-uniform
circuit lower bound, seven-way `¬ SATCertificate.InP satWord` equivalence, and the four-barrier
time-space trade-off ceilings). -/
theorem hpv08_grand_barrier_synthesis_bridge [Entailment.Consistent Peano] :
    ((∃ L : Lang, InEXP L ∧ IsAEPartialPBiImmune (fun n => 2 * n + 1) L) ∧
      (∀ L : Lang, ¬ IsAEPartialPBiImmune (fun _ => 1) L) ∧
      (¬ PIsomorphic expBiImmuneLang cnfSatLang ∧
        ∀ (g inv : Word → Word), IsPInvertibleWitness g inv →
          ¬ (∀ x : Word, zeroPrefixLang x = expBiImmuneLang (g x))) ∧
      ((∃ L : Lang, InNP L ∧ ∀ k : Nat, 1 ≤ k →
          IsAEPartialPBiImmune (fun n => 2 ^ (intRoot k n)) L) →
        InP ≠ InNP ∧ ∃ L : Lang, InNP L ∧ ¬ InP L ∧ ¬ PIsomorphic L cnfSatLang)) ∧
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) := by
  have hgrand := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hpv08_exists_linear_ae_partial_bi_immune_in_exp,
      hpv08_ae_one_partial_bi_immune_impossible,
      hpv08_exp_not_pIsomorphic_sat_and_not_inv_hard,
      hpv08_np_partial_bi_immune_consequences⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
      hgrand.2.2.1.2.1,
      hgrand.2.2.1.2.2⟩⟩

end PNP.HPV08

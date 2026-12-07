/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AH91StatDistAndSZKModelCore
import PNP.AH91SimulatorEntropyAndSZKInAMCore
import PNP.AH91SharpnessAndWitnessTheorem
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Aiello–Håstad (1991) Statistical Zero-Knowledge Atlas: Five Bridges and Grand Synthesis

This module connects our formalization of William Aiello & Johan Håstad, *"Statistical
zero-knowledge languages can be recognized in two rounds"*, *Journal of Computer and System
Sciences* **42**(3):327–345 (1991), `doi:10.1016/0022-0000(91)90006-q`, to five live modules of
this library and assembles all flagship results into a unified Atlas theorem.

## Underlying Modules

1. `PNP.AH91StatDistAndSZKModelCore`: pure-`ℚ` finite-support probability distributions (`FinDist`),
   statistical distance (`statDist`) with symmetry, triangle inequality, data-processing inequality,
   product-distribution subadditivity, and event Lipschitz bounds; pairwise-independent hashing
   (`PairwiseIndepHash`, `zmodAffineHash`, `gf2VecPairwiseIndepHash`) and the Goldwasser–Sipser
   `2`-round set lower-bound protocol (`gsLowerBoundProtocol`, completeness `≥ 3 / 4`, soundness
   `≤ 1 / 4`); general `k`-round private-coin interactive proofs (`KRoundVerifier`, `KRoundProver`);
   and certified `CorePolyTimeFn` interactive systems, simulators, `AMProtocol` (`InAM`, `InCoAM`),
   and `InSZKParams` / `InSZK`.
2. `PNP.AH91SimulatorEntropyAndSZKInAMCore`: simulator-coin vs. real-transcript heavy-coin mass
   analysis (`yes_heavyCoinMass_le`, `no_reject_or_heavyCoin_ge`, `heavyCoin_fakeProver_ratio`);
   general `k`-round private-coin mimicking-prover hybrid coupling (`kRound_mimicProver_statDist_le`,
   `kRound_no_instance_statDist_gap`, `ah91_parallel_product_statDist_bound`); Flagship Theorem 1
   `ah91_szk_subset_am` (`InSZK L → InAM L`); Flagship Theorem 2 `ah91_szk_subset_co_am`
   (`InSZK L → InCoAM L`); unified `ah91_szk_subset_am_inter_co_am`; embedding into clocked
   `BinaryMachine` `InBM_AM`; and the `PH = Σ₂ᵖ = Π₂ᵖ` collapse corollary
   `ah91_szk_np_complete_implies_ph_collapse`.
3. `PNP.AH91SharpnessAndWitnessTheorem`: sharpness contrasts (`ah91_trivial_stat_dist_one_collapses`,
   `satWord_delta_one_vs_szk_collapse`, `ah91_zero_gap_fails_separation`,
   `ah91_round_compression_contrast`) and four `decide`-checked finite witnesses paired with exact
   `FinDist` / `statDist` / `hashHitProb` rational companions.

## Five Live Public `PNP` Bridges

1. **`PNP.MerlinArthurProofSystemsAndCollapse` (Section 1 — `ah91_merlin_arthur_bridge`):**
   Embeds every `L ∈ InSZK` into `InBM_AM L ∧ InBM_AM (langCompl L)`, places `L` inside
   `InBM_PiP 2 L ∧ InBM_SigmaP 2 L` and `InNPPoly L ∧ InCoNPPoly L`, and shows `InSZK satWord`
   collapses `InBM_PH` to `InBM_SigmaP 2 = InBM_PiP 2` with `coNP ⊆ NP/poly`.
2. **`PNP.ConstructiveKarpLipton` (Section 2 — `ah91_karp_lipton_bridge`):**
   Pairs Aiello–Håstad's non-uniform consequence (`InSZK L → InNPPoly L ∧ InCoNPPoly L`, and
   `InSZK satWord → InCoNPPoly satWord ∧ PH = Σ₂ᵖ`) with constructive Karp–Lipton
   (`InPPoly satWord → (Π₂ ↔ Σ₂)`) and the unconditional Shannon lower bound
   `¬ InPPoly diagonalHardLang` (contrasting with `InSZKParams (1 / 2) (1 / 2) 0 diagonalHardLang`).
3. **`PNP.FiniteAutomata` (Section 3 — `ah91_finite_automata_bridge`):**
   Compiles every finite-state `DFA Bool Q` (`[Fintype Q] [DecidableEq Q]`, including
   `FiniteAutomata.compile words` and `FiniteAutomata.diagonalDFA run p`) to a certified
   `CorePolyTimeFn` decider, placing every regular language trivially inside
   `InSZKParams 1 0 0` (`0` statistical error!), `InSZK`, `InAM`, and `InCoAM`.
4. **`PNP.CKSAPTimeEqPSPACETheorem` (Section 4 — `ah91_cks_aptime_pspace_bridge`):**
   Compiles every `L ∈ InSZK` through `InBM_SigmaP 2 L` into `CKSAPTimeEqPSPACETheorem.sigmaATM`
   (`sigmaATM_eval`) and the polynomial-space path-replay evaluator `dfsEval` (`sigma_in_dspace`),
   witnessing `SZK ⊆ AM ∩ co-AM ⊆ Σ₂ᵖ ∩ Π₂ᵖ ⊆ APTIME = PSPACE`.
5. **`PNP.GrandBarrierSynthesis` (Section 5 — `ah91_grand_barrier_atlas_synthesis`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this section,
   uniting all Aiello–Håstad (1991) theorems and Bridges 1–4 with unconditional separations and the
   four-barrier synthesis of `PNP.GrandBarrierSynthesis`.

## Scope Notes

- **Certified `CorePolyTimeFn` `SZK ⊆ AM ∩ co-AM`:** `InSZK` is formalized for certified
  `CorePolyTimeFn` `1`-round public-coin interactive proof systems (`InteractiveSystem`) with
  explicit soundness `ε = 1 / 1024`, completeness `≥ 1 - 1 / 1024`, and honest-verifier statistical
  simulation error `δ = 1 / 32` (`ah91_szkParams_subset_am` and `ah91_szkParams_subset_co_am` give
  the parameterized thresholds). Both `AM` and `co-AM` protocols are concrete certified
  `CorePolyTimeFn` `2`-round verifiers embedding directly into clocked `BinaryMachine` `InBM_AM`.
- **General `k`-round private-coin protocols:** For arbitrary finite-round private-coin protocols
  (`KRoundVerifier`, `KRoundProver`), `kRound_mimicProver_statDist_le` proves the exact
  `(2k + 1)δ` mimicking-prover hybrid coupling bound, `kRound_no_instance_statDist_gap` proves the
  soundness-forced `1 / 2 - ε` statistical gap on NO-instances, and
  `ah91_parallel_product_statDist_bound` bounds parallel repetition. Compiling general `k`-round
  private-coin protocols all the way down to `CorePolyTimeFn` `2`-round `co-AM` via `t`-fold
  entropic/branching-factor hashing and Goldwasser–Sipser private-to-public coin conversion is not
  mechanized here; `InSZK` captures the `1`-round public-coin specialization.
- **Open separations:** No unrelativized separation (`P ≠ NP`, `NP ⊈ SZK`, `NP ≠ co-NP`,
  `PH ≠ PSPACE`) is claimed; `InSZK satWord` and `InPPoly satWord` appear solely as hypotheses of
  collapse theorems.
-/

set_option autoImplicit false

namespace PNP.StatZeroKnowledgeAMAielloHastad91Atlas

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length fstWord_pairWord
  sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_ite core_iteBool core_headBit core_loopBits_bounded)
open PNP.ImpagliazzoFiveWorldsCore (InNP)
open PNP.BogdanovTrevisanAMDerandCore (InCoNP InNPPoly InCoNPPoly inCoreAMPoly_implies_inNPPoly)
open PNP.PolyTimeTransducerBridge (inBM_NP_cookLevin_reduction)
open PNP.SecondOrderBoundedArith (InBM_P)
open PNP.SecondOrderPHHierarchy
  (altQuantSat InBM_SigmaP InBM_PiP InBM_PH inBM_PiP_compl_iff_inBM_SigmaP)
open PNP.MerlinArthurProofSystems
  (InBM_AM inBM_AM_subset_inBM_PiP2 inBM_AM_to_inCoreAMPoly coNP_in_AM_implies_ph_collapse_sigma2)
open PNP.ConstructiveKarpLipton
  (InPPoly diagonalHardLang diagonalHardLang_not_inPPoly evalPi2 restrictMany circuitSelfReduce
    inPPoly_satWord_imp_pi2_iff_sigma2)
open PNP.SATCertificate (satWord encodeFormula)
open PNP.CKSAlternatingTimeVsSpaceCore (dfsEval Calls)
open PNP.CKSAPTimeEqPSPACETheorem (QPred sigmaATM sigmaATM_eval sigma_in_dspace)
open PNP.AH91StatDistAndSZKModelCore
open PNP.AH91SimulatorEntropyAndSZKInAMCore
open PNP.AH91SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.MerlinArthurProofSystemsAndCollapse` -/

open Classical in
/-- **Bridge 1 (`ah91_merlin_arthur_bridge` — `PNP.MerlinArthurProofSystemsAndCollapse`):**
1. Every `L ∈ InSZK` embeds into clocked `BinaryMachine` `InBM_AM L ∧ InBM_AM (langCompl L)`,
   lies in both `InBM_PiP 2 L ∧ InBM_SigmaP 2 L`, and admits non-uniform `InNPPoly L ∧ InCoNPPoly L`.
2. If `SATCertificate.satWord ∈ InSZK`, then `co-NP ⊆ InBM_AM`, the Polynomial Hierarchy collapses
   to `InBM_SigmaP 2 = InBM_PiP 2`, every `co-NP` language lies in `InNPPoly`, and
   `InCoNPPoly satWord`. -/
theorem ah91_merlin_arthur_bridge :
    (∀ L : Lang, InSZK L →
      InBM_AM L ∧ InBM_AM (langCompl L) ∧
      InBM_PiP 2 L ∧ InBM_SigmaP 2 L ∧
      InNPPoly L ∧ InCoNPPoly L) ∧
    (InSZK satWord →
      (∀ K : Lang, InCoNP K → InBM_AM K) ∧
      (∀ K : Lang, InBM_PH K → InBM_SigmaP 2 K) ∧
      (∀ (m : Nat) (K : Lang), InBM_PiP m K → InBM_SigmaP 2 K) ∧
      (∀ K : Lang, InBM_SigmaP 2 K ↔ InBM_PiP 2 K) ∧
      ((∀ K : Lang, InCoNP K → InNPPoly K) ∧ InCoNPPoly satWord)) := by
  constructor
  · intro L hSZK
    have hBM_AM : InBM_AM L := ah91_inAM_implies_inBM_AM (ah91_szk_subset_am hSZK)
    have hBM_CoAM : InBM_AM (langCompl L) :=
      ah91_inCoAM_implies_compl_inBM_AM (ah91_szk_subset_co_am hSZK)
    have hPi2 : InBM_PiP 2 L := inBM_AM_subset_inBM_PiP2 hBM_AM
    have hPi2_c : InBM_PiP 2 (langCompl L) := inBM_AM_subset_inBM_PiP2 hBM_CoAM
    have hSig2 : InBM_SigmaP 2 L := (inBM_PiP_compl_iff_inBM_SigmaP 2 L).mp hPi2_c
    have hNPP : InNPPoly L := inCoreAMPoly_implies_inNPPoly (inBM_AM_to_inCoreAMPoly hBM_AM)
    have hCoNPP : InCoNPPoly L :=
      inCoreAMPoly_implies_inNPPoly (inBM_AM_to_inCoreAMPoly hBM_CoAM)
    exact ⟨hBM_AM, hBM_CoAM, hPi2, hSig2, hNPP, hCoNPP⟩
  · intro hSZK
    have hcol := ah91_szk_np_complete_implies_ph_collapse hSZK
      (fun K hK => inBM_NP_cookLevin_reduction hK)
    exact ⟨fun K hK => (hcol.1 K hK).2, hcol.2.1, hcol.2.2.1, hcol.2.2.2.1, hcol.2.2.2.2⟩

/-! ## Section 2: Bridge 2 — `PNP.ConstructiveKarpLipton` -/

open Classical in
/-- **Bridge 2 (`ah91_karp_lipton_bridge` — `PNP.ConstructiveKarpLipton`):**
Connects Aiello–Håstad's `SZK ⊆ AM ∩ co-AM` non-uniform consequences directly with constructive
Karp–Lipton collapse and the unconditional Shannon non-uniform lower bound:
1. Every `L ∈ InSZK` lies in `InNPPoly L ∧ InCoNPPoly L`.
2. If `satWord ∈ InSZK`, then `InCoNPPoly satWord` and `InBM_PH ⊆ InBM_SigmaP 2`.
3. Companion Karp–Lipton collapse: `InPPoly satWord` collapses every $\Pi_2$-QBF formula to an
   explicit polynomial-size $\Sigma_2$ witness-circuit list (`inPPoly_satWord_imp_pi2_iff_sigma2`).
4. Unconditional non-uniform separation: `¬ InPPoly diagonalHardLang`, paired with the zero-gap
   sharpness witness `InSZKParams (1 / 2) (1 / 2) 0 diagonalHardLang`. -/
theorem ah91_karp_lipton_bridge :
    (∀ L : Lang, InSZK L → InNPPoly L ∧ InCoNPPoly L) ∧
    (InSZK satWord → InCoNPPoly satWord ∧ ∀ K : Lang, InBM_PH K → InBM_SigmaP 2 K) ∧
    (InPPoly satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (circuitSelfReduce Cs (restrictMany φ u hu)) i) = true) ∧
    (¬ InPPoly diagonalHardLang ∧ InSZKParams ((1 : ℚ) / 2) ((1 : ℚ) / 2) 0 diagonalHardLang) := by
  have hma := ah91_merlin_arthur_bridge
  exact ⟨fun L hSZK => ⟨(hma.1 L hSZK).2.2.2.2.1, (hma.1 L hSZK).2.2.2.2.2⟩,
    fun hSZK => ⟨(hma.2 hSZK).2.2.2.2.2, (hma.2 hSZK).2.1⟩,
    inPPoly_satWord_imp_pi2_iff_sigma2,
    ⟨diagonalHardLang_not_inPPoly, ah91_zero_gap_fails_separation.2.1⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.FiniteAutomata` -/

-- Finite lookup dispatch on unary word length `≤ k`, certified as `CorePolyTimeFn`.
private def dispatchNat : Nat → (Nat → Word) → Word → Word
  | 0, f, _ => f 0
  | k + 1, f, u => if u.length = k + 1 then f (k + 1) else dispatchNat k f u

private theorem dispatchNat_eq (k : Nat) (f : Nat → Word) (u : Word) (hu : u.length ≤ k) :
    dispatchNat k f u = f u.length := by
  induction k with
  | zero =>
      have h0 : u.length = 0 := Nat.le_zero.mp hu
      simp [dispatchNat, h0]
  | succ k ih =>
      by_cases heq : u.length = k + 1
      · simp [dispatchNat, heq]
      · simp only [dispatchNat, heq, ↓reduceIte]
        exact ih (by omega)

private theorem dispatchNat_length_le (k B : Nat) (f : Nat → Word)
    (hf : ∀ j, (f j).length ≤ B) (acc : Word) :
    (dispatchNat k f acc).length ≤ B := by
  induction k with
  | zero => exact hf 0
  | succ m ih =>
      by_cases h : acc.length = m + 1
      · simp [dispatchNat, h, hf (m + 1)]
      · simp only [dispatchNat, h, ↓reduceIte]
        exact ih

private theorem core_dispatchNat (k : Nat) (f : Nat → Word) {uFn : Word → Word}
    (hu : CorePolyTimeFn uFn) :
    CorePolyTimeFn (fun z => dispatchNat k f (uFn z)) := by
  induction k with
  | zero => exact core_const (f 0)
  | succ k ih =>
      have hcond : CorePolyTimeFn (fun z => [decide ((uFn z).length = k + 1)]) :=
        (core_lenEqFun hu (core_const (List.replicate (k + 1) true))).of_eq fun z => by
          simp [List.length_replicate]
      exact (core_iteBool hcond (core_const (f (k + 1))) ih).of_eq fun z => by
        by_cases h : (uFn z).length = k + 1 <;> simp [dispatchNat, h]

open Classical in
/-- Every finite-state `DFA Bool Q` (`[Fintype Q] [DecidableEq Q]`) admits a certified
`CorePolyTimeFn` decider recognizing `fun x => decide (x ∈ M.accepts)`. -/
theorem dfa_accepts_corePolyTimeFn {Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA Bool Q) :
    CorePolyTimeFn (fun x => [decide (x ∈ M.accepts)]) := by
  let N : Nat := Fintype.card Q
  let e : Q ≃ Fin N := Fintype.equivFin Q
  let encState : Q → Word := fun q => List.replicate (e q).val true
  let nextT : Nat → Word := fun i =>
    if h : i < N then encState (M.step (e.symm ⟨i, h⟩) true) else []
  let nextF : Nat → Word := fun i =>
    if h : i < N then encState (M.step (e.symm ⟨i, h⟩) false) else []
  let stepFn : Bool → Word → Word → Word := fun b acc _ =>
    if b then dispatchNat N nextT acc else dispatchNat N nextF acc
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hbit : CorePolyTimeFn (fun p : Word => [(fstWord p).headD false]) :=
    (core_ite (core_comp core_headBit core_fst) (core_const [true]) (core_const [false])).of_eq
      fun p => by
        cases fstWord p with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  have hstep : CorePolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hbit (core_dispatchNat N nextT hacc) (core_dispatchNat N nextF hacc)).of_eq
      fun p => by
        cases (fstWord p).headD false <;> rfl
  have hnextT_le : ∀ j, (nextT j).length ≤ N := fun j => by
    dsimp only [nextT, encState]
    split_ifs with h
    · simp only [List.length_replicate]; exact Nat.le_of_lt (e _).isLt
    · simp
  have hnextF_le : ∀ j, (nextF j).length ≤ N := fun j => by
    dsimp only [nextF, encState]
    split_ifs with h
    · simp only [List.length_replicate]; exact Nat.le_of_lt (e _).isLt
    · simp
  have hloop : CorePolyTimeFn
      (fun x => x.foldl (fun acc b => stepFn b acc x) (encState M.start)) :=
    core_loopBits_bounded core_id (core_const (encState M.start)) hstep
      (fun _ acc => acc.length ≤ N) N 0
      (fun _ => by simp only [encState, List.length_replicate]; exact Nat.le_of_lt (e M.start).isLt)
      (fun _ b acc hle => by
        refine ⟨by simpa using hle, ?_⟩
        cases b
        · exact dispatchNat_length_le N N nextF hnextF_le acc
        · exact dispatchNat_length_le N N nextT hnextT_le acc)
  have hfold_eq : ∀ (x : Word) (q : Q) (u : Word),
      x.foldl (fun acc b => stepFn b acc u) (encState q) = encState (M.evalFrom q x) := by
    intro x
    induction x with
    | nil => intro q u; rfl
    | cons b bs ih =>
        intro q u
        simp only [List.foldl_cons, DFA.evalFrom_cons]
        have hstep_q : stepFn b (encState q) u = encState (M.step q b) := by
          have hlen : (encState q).length = (e q).val := List.length_replicate
          have hle : (encState q).length ≤ N := by rw [hlen]; exact Nat.le_of_lt (e q).isLt
          have hlt : (e q).val < N := (e q).isLt
          cases b
          · simp only [stepFn, Bool.false_eq_true, ↓reduceIte, dispatchNat_eq N nextF _ hle, hlen,
              nextF, hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
          · simp only [stepFn, ↓reduceIte, dispatchNat_eq N nextT _ hle, hlen, nextT, hlt,
              ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
        rw [hstep_q, ih (M.step q b) u]
  let accTab : Nat → Word := fun i =>
    if h : i < N then [decide (e.symm ⟨i, h⟩ ∈ M.accept)] else [false]
  refine (core_dispatchNat N accTab hloop).of_eq fun x => ?_
  rw [hfold_eq x M.start x]
  have hlen : (encState (M.evalFrom M.start x)).length = (e (M.evalFrom M.start x)).val :=
    List.length_replicate
  have hle : (encState (M.evalFrom M.start x)).length ≤ N := by
    rw [hlen]; exact Nat.le_of_lt (e _).isLt
  have hlt : (e (M.evalFrom M.start x)).val < N := (e _).isLt
  rw [dispatchNat_eq N accTab _ hle, hlen]
  simp only [accTab, hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  rfl

open Classical in
/-- **Bridge 3 (`ah91_finite_automata_bridge` — `PNP.FiniteAutomata`):**
1. Every regular language over `Bool` (given by any finite-state `DFA Bool Q`) lies trivially in
   `InSZKParams 1 0 0` (`0` statistical error, perfect completeness `1`, perfect soundness `0`),
   as well as in `InSZK`, `InAM`, and `InCoAM`.
2. In particular, every compiled finite-word automaton `PNP.FiniteAutomata.decideWord words`
   and every finite-diagonal language `PNP.FiniteDiagonal.language run p` (via `diagonalDFA`)
   lies in `InSZKParams 1 0 0 ∩ InSZK ∩ InAM ∩ InCoAM`. -/
theorem ah91_finite_automata_bridge :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA Bool Q),
      let L : Lang := fun x => decide (x ∈ M.accepts)
      InSZKParams 1 0 0 L ∧ InSZK L ∧ InAM L ∧ InCoAM L) ∧
    (∀ words : List Word,
      let L : Lang := PNP.FiniteAutomata.decideWord words
      InSZKParams 1 0 0 L ∧ InSZK L ∧ InAM L ∧ InCoAM L) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      let L : Lang := PNP.FiniteDiagonal.language run p
      InSZKParams 1 0 0 L ∧ InSZK L ∧ InAM L ∧ InCoAM L) := by
  have hdfa : ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA Bool Q),
      let L : Lang := fun x => decide (x ∈ M.accepts)
      InSZKParams 1 0 0 L ∧ InSZK L ∧ InAM L ∧ InCoAM L := by
    intro Q _ _ M
    have hcore := dfa_accepts_corePolyTimeFn M
    obtain ⟨h0, hszk⟩ := corePolyTimeFn_subset_inSZK hcore
    have ham := ah91_szk_subset_am_inter_co_am _ hszk
    exact ⟨h0, hszk, ham.1, ham.2⟩
  refine ⟨hdfa, fun words => ?_, fun run p => ?_⟩
  · have heq : PNP.FiniteAutomata.decideWord words =
        fun x => decide (x ∈ (PNP.FiniteAutomata.compile words).accepts) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.compile_accepts,
        decide_eq_true_eq]
    rw [heq]
    exact hdfa (PNP.FiniteAutomata.compile words)
  · have heq : PNP.FiniteDiagonal.language run p =
        fun x => decide (x ∈ (PNP.FiniteAutomata.diagonalDFA run p).accepts) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [PNP.FiniteAutomata.diagonalDFA_accepts, decide_eq_true_eq]
    rw [heq]
    exact hdfa (PNP.FiniteAutomata.diagonalDFA run p)

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`SZK ⊆ Σ₂ᵖ ⊆ APTIME = PSPACE`) -/

/-- Variable-length-to-fixed-width block decoder: takes the first `m + 1` bits, skips leading
`false` padding bits, and strips the delimiter `true` bit, always returning a word of length `≤ m`. -/
def decodePaddedBlock (m : Nat) (b : Word) : Word :=
  ((b.take (m + 1)).dropWhile (fun bit => !bit)).tail

/-- Exact-length `W`-bit block encoder for a word `w` with `w.length ≤ m` and `m + 1 ≤ W`. -/
def encodePaddedBlock (m W : Nat) (w : Word) : Word :=
  List.replicate (m - w.length) false ++ (true :: w) ++ List.replicate (W - (m + 1)) false

/-- `decodePaddedBlock m b` always returns a word of length `≤ m`. -/
theorem decodePaddedBlock_length_le (m : Nat) (b : Word) :
    (decodePaddedBlock m b).length ≤ m := by
  have hdw_le : ∀ (p : Bool → Bool) (l : List Bool), (l.dropWhile p).length ≤ l.length := by
    intro p l
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.dropWhile_cons]
        split_ifs
        · exact Nat.le_trans ih (Nat.le_succ _)
        · exact Nat.le_refl _
  unfold decodePaddedBlock
  have hlen1 : ((b.take (m + 1)).dropWhile (fun bit => !bit)).length ≤ m + 1 :=
    le_trans (hdw_le _ _) (List.length_take_le _ _)
  cases h : (b.take (m + 1)).dropWhile (fun bit => !bit) with
  | nil => simp
  | cons a rest =>
      rw [h, List.length_cons] at hlen1
      simp only [List.tail_cons]
      omega

/-- `encodePaddedBlock m W w` has exact length `W` whenever `w.length ≤ m` and `m + 1 ≤ W`. -/
theorem encodePaddedBlock_length {m W : Nat} {w : Word} (hw : w.length ≤ m) (hW : m + 1 ≤ W) :
    (encodePaddedBlock m W w).length = W := by
  simp only [encodePaddedBlock, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- `decodePaddedBlock m` inverts `encodePaddedBlock m W` on every word `w` of length `≤ m`. -/
theorem decodePaddedBlock_encodePaddedBlock {m W : Nat} {w : Word} (hw : w.length ≤ m) :
    decodePaddedBlock m (encodePaddedBlock m W w) = w := by
  unfold decodePaddedBlock encodePaddedBlock
  have hpref_len : (List.replicate (m - w.length) false ++ (true :: w)).length = m + 1 := by
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [List.take_left' hpref_len]
  have hdw : ∀ k : Nat, (List.replicate k false ++ (true :: w)).dropWhile (fun bit => !bit) =
      true :: w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hdw (m - w.length), List.tail_cons]

/-- Two-block verifier compiling an `InBM_SigmaP 2` matrix `(degs, R)` at input `x` into the
fixed-width `List (List Bool) → Bool` interface of `CKSAPTimeEqPSPACETheorem.sigmaATM`. -/
def ah91Sigma2BlockVerifier (degs : Fin 2 → Nat) (R : Word → Bool) (x : Word)
    (m₁ m₂ : Nat) : List (List Bool) → Bool
  | [b₁, b₂] =>
      let w₁ := decodePaddedBlock m₁ b₁
      let w₂ := decodePaddedBlock m₂ b₂
      if w₂.length ≤ ((pairWord x w₁).length + 2) ^ (degs 1) then
        R (pairWord (pairWord x w₁) w₂)
      else true
  | _ => false

/-- Exact equivalence between `altQuantSat true 2 degs R x` and `CKSAPTimeEqPSPACETheorem.QPred`. -/
theorem altQuantSat2_iff_cks_QPred (degs : Fin 2 → Nat) (R : Word → Bool) (x : Word) :
    let m₁ := (x.length + 2) ^ (degs 0)
    let m₂ := (2 * x.length + m₁ + 3) ^ (degs 1)
    let W := max m₁ m₂ + 1
    altQuantSat true 2 degs R x ↔
      QPred W (ah91Sigma2BlockVerifier degs R x m₁ m₂) 2 true [] := by
  intro m₁ m₂ W
  simp only [altQuantSat, QPred, List.nil_append, List.cons_append, ah91Sigma2BlockVerifier]
  have hm₁W : m₁ + 1 ≤ W := by dsimp only [W]; omega
  have hm₂W : m₂ + 1 ≤ W := by dsimp only [W]; omega
  have hbd2 : ∀ w₁ : Word, w₁.length ≤ m₁ →
      ((pairWord x w₁).length + 2) ^ (degs 1) ≤ m₂ := fun w₁ hw₁ => by
    refine Nat.pow_le_pow_left ?_ (degs 1)
    rw [pairWord_length]
    omega
  constructor
  · rintro ⟨w₁, hw₁, hall⟩
    refine ⟨encodePaddedBlock m₁ W w₁, encodePaddedBlock_length hw₁ hm₁W, fun b₂ _ => ?_⟩
    rw [decodePaddedBlock_encodePaddedBlock hw₁]
    split_ifs with hlen2
    · exact hall (decodePaddedBlock m₂ b₂) hlen2
    · rfl
  · rintro ⟨b₁, _, hall⟩
    let w₁ := decodePaddedBlock m₁ b₁
    have hw₁ : w₁.length ≤ m₁ := decodePaddedBlock_length_le m₁ b₁
    refine ⟨w₁, hw₁, fun w₂ hw₂ => ?_⟩
    have hw₂m : w₂.length ≤ m₂ := le_trans hw₂ (hbd2 w₁ hw₁)
    have h := hall (encodePaddedBlock m₂ W w₂) (encodePaddedBlock_length hw₂m hm₂W)
    rw [decodePaddedBlock_encodePaddedBlock hw₂m] at h
    have hw₂' : w₂.length ≤ ((pairWord x (decodePaddedBlock m₁ b₁)).length + 2) ^ (degs 1) := hw₂
    simpa only [hw₂', ↓reduceIte] using h

open Classical in
/-- **Bridge 4 (`ah91_cks_aptime_pspace_bridge` — `PNP.CKSAPTimeEqPSPACETheorem`):**
Every `L ∈ InSZK` compiles pointwise through `InBM_SigmaP 2 L` into the two-block alternating
machine `CKSAPTimeEqPSPACETheorem.sigmaATM` (at depth `2 * (W + 1)` with polynomial block width
`W = max m₁ m₂ + 1`) and into the polynomial-space path-replay evaluator `dfsEval` whose recursion
stack never exceeds `2 * (W + 1)` binary branch indices (`SZK ⊆ AM ∩ co-AM ⊆ Σ₂ᵖ ⊆ APTIME = PSPACE`). -/
theorem ah91_cks_aptime_pspace_bridge {L : Lang} (hSZK : InSZK L) :
    ∃ (degs : Fin 2 → Nat) (R : Word → Bool), InBM_P R ∧ ∀ x : Word,
      let m₁ := (x.length + 2) ^ (degs 0)
      let m₂ := (2 * x.length + m₁ + 3) ^ (degs 1)
      let W := max m₁ m₂ + 1
      let M := sigmaATM W (ah91Sigma2BlockVerifier degs R x m₁ m₂)
      (L x = true ↔ M.eval (2 * (W + 1)) ⟨2, true, [], []⟩ = true) ∧
      (L x = true ↔ dfsEval M ⟨2, true, [], []⟩ (2 * (W + 1)) [] = true) ∧
      (∀ t' q, Calls M ⟨2, true, [], []⟩ (2 * (W + 1)) [] t' q →
        q.length ≤ 2 * (W + 1) ∧ ∀ i ∈ q, i < 2) := by
  have hSig2 : InBM_SigmaP 2 L := (ah91_merlin_arthur_bridge.1 L hSZK).2.2.2.1
  obtain ⟨degs, R, hRP, hSat⟩ := hSig2
  refine ⟨degs, R, hRP, fun x => ?_⟩
  intro m₁ m₂ W M
  have hQ : L x = true ↔ QPred W (ah91Sigma2BlockVerifier degs R x m₁ m₂) 2 true [] :=
    (hSat x).trans (altQuantSat2_iff_cks_QPred degs R x)
  have hATM := sigmaATM_eval W (ah91Sigma2BlockVerifier degs R x m₁ m₂) 2 true []
  have hDS := sigma_in_dspace W (ah91Sigma2BlockVerifier degs R x m₁ m₂) 2 true
  exact ⟨hQ.trans hATM.symm, hQ.trans hDS.1.symm, hDS.2⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` and Unified Atlas Theorem -/

open Classical in
/-- **Unified Aiello–Håstad (1991) Grand Atlas Synthesis (`ah91_grand_barrier_atlas_synthesis`):**
Unites every flagship result of our Aiello–Håstad (1991) formalization with all five live public
`PNP` bridges and the unconditional separations and four-barrier synthesis of
`PNP.GrandBarrierSynthesis` (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
strictly to this theorem):
1. `SZK ⊆ AM ∩ co-AM`, clocked `InBM_AM`, `InBM_SigmaP 2 ∩ InBM_PiP 2`, and `InNPPoly ∩ InCoNPPoly`;
2. General `k`-round mimicking-prover `(2k + 1)δ` coupling bound, soundness-forced `1 / 2 - ε`
   NO-instance statistical gap, and parallel product distance bound;
3. Goldwasser–Sipser `2`-round set lower-bound protocol (`≥ 3 / 4` completeness, `≤ 1 / 4` soundness);
4. `NP`-hard `SZK` language (in particular `SATCertificate.satWord ∈ InSZK`) ⇒ `PH = Σ₂ᵖ = Π₂ᵖ`
   and `co-NP ⊆ NP/poly`;
5. All three sharpness contrasts (`δ = 1` collapse, `c = s = 1 / 2` zero-gap failure, `2`-round vs.
   `1`-round compression) and all four `decide`-checked witnesses;
6. Bridges to `ConstructiveKarpLipton`, `FiniteAutomata` (`DFA ⊆ SZKParams 1 0 0`), and
   `CKSAPTimeEqPSPACETheorem` (`SZK ⊆ sigmaATM` / `dfsEval`);
7. `GrandBarrierSynthesis` unconditional constructive separations (`satActiveVars = sat`,
   `¬ InPPoly diagonalHardLang`) and four-barrier synthesis (relativization, Razborov–Rudich natural
   proofs, quartic tableau ceiling, and Williams/meta-complexity barrier). -/
theorem ah91_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Main Theorem: `SZK ⊆ AM ∩ co-AM ⊆ Σ₂ᵖ ∩ Π₂ᵖ` and `InNPPoly ∩ InCoNPPoly`:
    (∀ L : Lang, InSZK L →
      InAM L ∧ InCoAM L ∧ InBM_AM L ∧ InBM_AM (langCompl L) ∧
      InBM_SigmaP 2 L ∧ InBM_PiP 2 L ∧ InNPPoly L ∧ InCoNPPoly L) ∧
    -- (2) General `k`-round mimicking-prover coupling `(2k + 1)δ` and NO-instance gap:
    ((∀ {k R A B : Nat} (V : KRoundVerifier k R A B) (P₀ : KRoundProver k A B)
        (D_sim : FinDist (Fin R × KRoundConv k A B)) {δ : ℚ},
        statDist (kRoundRealTranscript V P₀) D_sim ≤ δ →
        statDist (kRoundRealTranscript V (kRoundMimicProver V D_sim))
          (kRoundRealTranscript V P₀) ≤ 2 * (k : ℚ) * δ ∧
        statDist (kRoundRealTranscript V (kRoundMimicProver V D_sim)) D_sim ≤
          (2 * (k : ℚ) + 1) * δ) ∧
      (∀ {k R A B : Nat} (V : KRoundVerifier k R A B)
        (D_sim : FinDist (Fin R × KRoundConv k A B)) {ε : ℚ},
        (∀ P : KRoundProver k A B, kRoundAcceptProb V P ≤ ε) →
        probEvent D_sim (kRoundAcceptEvent V) ≤ (1 : ℚ) / 2 ∨
          (1 : ℚ) / 2 - ε ≤
            statDist D_sim (kRoundRealTranscript V (kRoundMimicProver V D_sim)))) ∧
    -- (3) Goldwasser–Sipser `2`-round set lower-bound protocol completeness & soundness:
    (∀ {m : Nat} (S : Finset (Fin m → Bool)) (K : Nat),
      (1 ≤ K → K ≤ S.card → (3 : ℚ) / 4 ≤ gsLowerBoundProtocol S K) ∧
      (4 * S.card ≤ K → gsLowerBoundProtocol S K ≤ (1 : ℚ) / 4)) ∧
    -- (4) Structural collapse corollary: `satWord ∈ InSZK ⇒ PH = Σ₂ᵖ = Π₂ᵖ ∧ coNP ⊆ NP/poly`:
    (InSZK satWord →
      (∀ K : Lang, InBM_PH K → InBM_SigmaP 2 K) ∧
      (∀ K : Lang, InBM_SigmaP 2 K ↔ InBM_PiP 2 K) ∧
      (∀ K : Lang, InCoNP K → InNPPoly K) ∧ InCoNPPoly satWord) ∧
    -- (5) Sharpness contrasts (`δ = 1`, `c = s = 1 / 2`, `2` vs `1` round) & `decide` witnesses:
    (InSZKParams 1 0 1 satWord ∧
      (∀ L : Lang, InSZKParams ((1 : ℚ) / 2) ((1 : ℚ) / 2) 0 L) ∧
      ((∀ L : Lang, InCoAM L → InNP L) → ∀ L : Lang, InNP L ↔ InCoNP L) ∧
      execL1 witnessWeightsP witnessWeightsQ = 6 ∧
      execZMod5HitCount [0, 1, 2, 3] 0 = 17 ∧
      execZMod5HitCount [0] 0 = 5 ∧
      execL1 witnessCheatingWeights witnessUniformWeights = 6 ∧
      execL1 witnessPointZeroWeights witnessPointOneWeights = 2) ∧
    -- (6) Bridges to `FiniteAutomata` and `CKSAPTimeEqPSPACETheorem`:
    ((∀ words : List Word,
        InSZKParams 1 0 0 (PNP.FiniteAutomata.decideWord words) ∧
        InSZK (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ L : Lang, InSZK L →
        ∃ (degs : Fin 2 → Nat) (R : Word → Bool), InBM_P R ∧ ∀ x : Word,
          let m₁ := (x.length + 2) ^ (degs 0)
          let m₂ := (2 * x.length + m₁ + 3) ^ (degs 1)
          let W := max m₁ m₂ + 1
          let M := sigmaATM W (ah91Sigma2BlockVerifier degs R x m₁ m₂)
          (L x = true ↔ dfsEval M ⟨2, true, [], []⟩ (2 * (W + 1)) [] = true) ∧
          (∀ t' q, Calls M ⟨2, true, [], []⟩ (2 * (W + 1)) [] t' q →
            q.length ≤ 2 * (W + 1) ∧ ∀ i ∈ q, i < 2))) ∧
    -- (7) `GrandBarrierSynthesis`: constructive separations & four-barrier synthesis:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ InPPoly diagonalHardLang ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hma := ah91_merlin_arthur_bridge
  have hfa := ah91_finite_automata_bridge
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun L hSZK => ?_,
    ⟨fun V P₀ D _ hzk => kRound_mimicProver_statDist_le V P₀ D hzk,
      fun V D _ hsnd => kRound_no_instance_statDist_gap V D hsnd⟩,
    fun S _ => ⟨fun h1 h2 => gsLowerBoundProtocol_complete S h1 h2,
      fun h2 => gsLowerBoundProtocol_sound S h2⟩,
    fun hSZK => let h := hma.2 hSZK; ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    ⟨satWord_delta_one_vs_szk_collapse.1,
      ah91_zero_gap_fails_separation.1,
      ah91_round_compression_contrast.2.2.2,
      ah91_witness_fin4_statDist_decide.2.2.1,
      ah91_witness_gs_zmod5_hash_decide.1,
      ah91_witness_gs_zmod5_hash_decide.2.1,
      ah91_witness_coin_concentration_decide.2.2.1,
      ah91_witness_delta_one_vacuous_decide.1⟩,
    ⟨fun words => ⟨(hfa.2.1 words).1, (hfa.2.1 words).2.1⟩,
      fun L hSZK => by
        obtain ⟨degs, R, hRP, hspec⟩ := ah91_cks_aptime_pspace_bridge hSZK
        exact ⟨degs, R, hRP, fun x => ⟨(hspec x).2.1, (hspec x).2.2⟩⟩⟩,
    ⟨hcf.1, hcf.2.1,
      ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩,
      h4b.2.1.1, h4b.2.2.1.1, h4b.2.2.2.1⟩⟩
  · have h1 := ah91_szk_subset_am_inter_co_am L hSZK
    have h2 := hma.1 L hSZK
    exact ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩

end PNP.StatZeroKnowledgeAMAielloHastad91Atlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AW93SharpnessAndWitnessTheorem
import PNP.WilliamsTC0AndNonUniformBarrier
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Allender–Wagner (1993) Counting Hierarchy and `TC^0` Atlas (`PNP.CountingHierarchyAllenderWagner93Atlas`)

This capstone module unites the complete Lean 4 formalization of **Eric Allender & Klaus W. Wagner
(1993)**, *"Counting Hierarchies: Polynomial Time and Constant Depth Circuits"*, *Current Trends in
Theoretical Computer Science*, World Scientific, pp. 469–483 (`doi:10.1142/9789812794499_0035`),
with five live public bridges across the repository:

1. **Core Allender–Wagner (1993) Theorems (Modules 1–6):**
   - Wagner–Torán counting operator calculus (`ExistsOp`, `ForallOp`, `COp`, `CeqOp`, `ParityOp`,
     `BPOp`, `BPExpOp`), complement closure of every level `C_k^P`, upward collapse
     (`CH_k = CH_{k+1} → CH = CH_k`), and the inclusion lattice
     `P ⊆ NP/coNP/C_=P/BPP ⊆ PP ⊆ CH ⊆ PSPACE`;
   - **Flagship Theorem 1 (`aw93_counting_hierarchy_eq_exp_tc0`):** Exact characterization
     `InCH L ↔ InUniformExpTC0Any L` (`CH = U_D`-uniform `exp-TC^0`) with explicit level bounds
     `InCHLevel k L → InUniformExpTC0 (2 * k + 2) L` and `InUniformExpTC0 d L → InCHLevel d L`;
   - **Flagship Theorem 2 (`aw93_tc0_scaled_to_ch`):** Polynomial-size `TC^0 ⊆ P ⊆ CH ⊆ PSPACE`
     and exponential padding (`expPadLang`) lifting uniform `TC^0` onto `InLinExpTC0 d ⊆ C_d^P`,
     establishing `(CH = PSPACE) ↔ (U_D-exp-TC^0 = PSPACE)`;
   - **Flagship Theorem 3 (`aw93_ph_collapse_into_p_pp_and_ch`):** Toda–Torán collapse
     `PH ⊆ BP·⊕P ⊆ P^{PP} ⊆ C_2^P ⊆ CH ⊆ PSPACE` via Valiant–Vazirani isolation and iterated
     polynomial modulus amplification (`todaPoly`, `todaIter`, `todaModVal`);
   - **Three Sharpness Contrasts & Five Executable `decide` Witnesses:** Polynomial-size `TC^0 ⊆ P`
     with depth-1 `majorityWord` vs depth-2 `parityWord` and depth-1 failure on `parityWord`
     (`n ≥ 2`), `AC^0[3]` failure on both `parityWord` and `majorityWord`, and non-uniform
     depth-2 `exp-TC^0` universality (`∀ L, InNonUniformExpTC0 2 L`).
2. **Five Live Public `PNP` Bridges:**
   - **Bridge 1 (`aw93_bridge_ac0_parity_and_majority_to_tc0_ch`):** `PNP.AC0ParityLowerBound`
     unconditional `PARITY, MAJORITY ∉ AC^0[3]` contrasted against `TC^0 ⊆ P ⊆ PP = C_1^P ⊆ CH`;
   - **Bridge 2 (`aw93_bridge_williams_tc0_barrier_and_ch_scaling`):**
     `PNP.WilliamsTC0AndNonUniformBarrier` (`tc0_batch_eval_state_space_barrier`, degree-`n`
     `IntPTF` parity barrier, depth-2 `TC^0` `IP_2` lower bound) paired with `aw93_tc0_scaled_to_ch`;
   - **Bridge 3 (`aw93_bridge_constructive_karp_lipton_and_ph_ch`):** `PNP.ConstructiveKarpLipton`
     (`diagonalHardLang ∉ P/poly` yet `diagonalHardLang ∈ InNonUniformExpTC0 2`, plus constructive
     circuit-assisted `Π_2 → Σ_2` collapse paired with `PH ⊆ C_2^P ⊆ CH ⊆ PSPACE`);
   - **Bridge 4 (`aw93_bridge_finite_automata_regular_in_ch`):** `PNP.FiniteAutomata` — explicit
     `WordProg` compilation placing every finite-list regular language `decideWord words` inside
     `InP = InCHLevel 0 ⊆ InPP ⊆ InCH = U_D-exp-TC^0`;
   - **Bridge 5 (`aw93_bridge_grand_barrier_synthesis`):** `PNP.GrandBarrierSynthesis` — choice-free
     constructive separations (`satActiveVars`, `¬InPPoly diagonalHardLang`) and
     `four_barrier_and_escape_route_synthesis` (isolating `[FFL.Entailment.Consistent Peano]`
     strictly to Bridge 5 and the unified Atlas).

## Scope Boundaries

- Every counting-class, polynomial-hierarchy, threshold-circuit, and barrier result is proved
  unconditionally inside the concrete `WordProg` / `OracleWordProg` / `UniformTC0` /
  `UniformExpTC0` / `AC0Circuit` / `BinaryMachine` models. Unrelativized `P vs NP`, `CH vs PSPACE`,
  and `TC^0 vs NC^1` remain open.
-/

namespace PNP.CountingHierarchyAllenderWagner93Atlas

open PNP.AW93CountingOperatorAndCHCore
open PNP.AW93ThresholdCircuitAndCHEquivCore
open PNP.AW93CHEquivAndScalingCore
open PNP.AW93TodaToranPHCollapseCore
open PNP.AW93TodaAmplificationCore
open PNP.AW93SharpnessAndWitnessTheorem
open PNP.AC0ParityLowerBound hiding Word
open PNP.ConstructiveKarpLipton (wordsOfLen)

/-! ## Section 1: Bridge 1 — `AC^0[3]` Lower Bounds vs `TC^0` and `CH = U_D-exp-TC^0` -/

/-- **Bridge 1 (`PNP.AC0ParityLowerBound`):**
Both `parityWord` and `majorityWord` escape constant-depth polynomial-size `AC^0[3]` (and hence
`AC^0`), yet both lie in `DLOGTIME`-uniform `TC^0` (`majorityWord` at depth `1`, `parityWord` at
depth `2`) and hence in `P = C_0^P ⊆ PP = C_1^P ⊆ CH = U_D`-uniform `exp-TC^0`, while no single
depth-1 weighted threshold gate computes `parityWord` on length `n ≥ 2`. -/
theorem aw93_bridge_ac0_parity_and_majority_to_tc0_ch :
    (∀ d A k (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (∀ d A k (M : Nat → AC0Circuit),
      (∀ n, (M n).WellFormed) → (∀ n, (M n).varCount = n) →
      (∀ n, (M n).depth ≤ d) → (∀ n, (M n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (M n).eval x = majorityWord x)) ∧
    (InUniformTC0 1 majorityWord ∧ InUniformExpTC0Any majorityWord) ∧
    (InUniformTC0 2 parityWord ∧ InUniformExpTC0Any parityWord) ∧
    (∀ n ≥ 2, ∀ weights thresh,
      ¬ (∀ x : Word, x.length = n → evalWeightedThreshold weights thresh x = parityWord x)) := by
  have hAc0 := aw93_ac0_misses_maj_and_pp
  exact ⟨hAc0.1, hAc0.2.1,
    ⟨hAc0.2.2.1.1, (aw93_counting_hierarchy_eq_exp_tc0 majorityWord).mp hAc0.2.2.1.2.2.2⟩,
    ⟨hAc0.2.2.2.1, (aw93_counting_hierarchy_eq_exp_tc0 parityWord).mp hAc0.2.2.2.2.2.2⟩,
    fun n hn w t => parity_not_depth1_threshold n hn w t⟩

/-! ## Section 2: Bridge 2 — Williams `TC^0` State-Space Barrier and `CH` Scaling -/

/-- **Bridge 2 (`PNP.WilliamsTC0AndNonUniformBarrier`):**
Pairs the unconditional `TC^0` state-space, degree-`n` `IntPTF` parity, and depth-2 `TC^0` `IP_2`
exponential lower-bound barriers (`tc0_batch_eval_state_space_barrier`) with Allender–Wagner
exponential scaling (`aw93_tc0_scaled_to_ch`) lifting uniform `TC^0` onto `exp-TC^0 = CH`. -/
theorem aw93_bridge_williams_tc0_barrier_and_ch_scaling (n s W : Nat) :
    ((n ≤ s * PNP.WilliamsTC0AndNonUniformBarrier.floorLog2 (2 * W + 1) →
        2 ^ n ≤ (2 * W + 1) ^ s) ∧
      (∀ P : PNP.WilliamsACC0Bridge.IntPTF n,
        (∀ x : Word, x.length = n →
          P.evalMask (PNP.WilliamsPolynomialMethod.wordToMask x) =
            (PNP.WilliamsACC0Bridge.majMajParity n).eval x) →
        n ≤ P.deg) ∧
      (∀ C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
          C.eval (x ++ y) = PNP.ThresholdAndNaturalProofsFrontier.ip2 x y) →
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1))) ∧
    ((∀ L, InUniformTC0Any L → InP L) ∧
      (∀ d L, InUniformTC0 d (expPadLang L) → InLinExpTC0 d L ∧ InCHLevel d L) ∧
      ((∀ L, InCH L ↔ InPSPACE L) ↔ (∀ L, InUniformExpTC0Any L ↔ InPSPACE L))) := by
  have hw := PNP.WilliamsTC0AndNonUniformBarrier.tc0_batch_eval_state_space_barrier n s W
  have hsc := aw93_tc0_scaled_to_ch
  exact ⟨⟨hw.1.1, hw.2.2.2.1.2.1.2.2, fun C hW hEv => (hw.2.2.2.2 C hW hEv).2⟩,
    ⟨hsc.1, hsc.2.2.2.1, hsc.2.2.2.2⟩⟩

/-! ## Section 3: Bridge 3 — Constructive Karp–Lipton and `PH ⊆ C_2^P ⊆ CH ⊆ PSPACE` -/

/-- **Bridge 3 (`PNP.ConstructiveKarpLipton`):**
Connects the non-uniform circuit separation `diagonalHardLang ∉ P/poly` (and `∉ P`) with our
non-uniform exponential threshold universality (`diagonalHardLang ∈ InNonUniformExpTC0 2`), and
pairs constructive circuit-assisted `Π_2 → Σ_2` collapse (`constructive_karp_lipton_word_packet`)
with the unconditional Toda–Torán collapse `PH ⊆ P^{PP} ⊆ C_2^P ⊆ CH ⊆ PSPACE`. -/
theorem aw93_bridge_constructive_karp_lipton_and_ph_ch :
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      InNonUniformExpTC0 2 PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ {n₁ n₂ c k : Nat} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
        ∃ C : PNP.OracleCircuit.Circuit,
          (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
          PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
      (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ pkt : Word,
          pkt.length ≤ (2 * c + 3) * ((PNP.SATCertificate.encodeFormula φ).length + 1) ^ (k + 1) ∧
          ∀ (u : Word) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce
                  (PNP.ConstructiveKarpLipton.packetCircuits pkt)
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) ∧
    ((∀ L : Lang, InPH L → ∃ O : Lang, InPP O ∧ InPWith O L) ∧
      (∀ L : Lang, InPH L → InCHLevel 2 L) ∧
      (∀ L : Lang, InCH L → InPSPACE L)) := by
  have hToda := aw93_ph_collapse_into_p_pp_and_ch
  exact ⟨⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
      PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP,
      aw93_nonuniform_exp_tc0_includes_all PNP.ConstructiveKarpLipton.diagonalHardLang⟩,
    fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_word_packet φ hSat,
    ⟨hToda.2.2.2.1, hToda.2.2.2.2.2.1, hToda.2.2.2.2.2.2.2⟩⟩

/-! ## Section 4: Bridge 4 — Finite Automata Regular Languages Inside `C_0^P = P ⊆ CH` -/

private def matchWordBits : Word → Nat → WordProg
  | [], _ => .const true
  | b :: bs, i =>
      .conj (if b then .inBit (.const i) else .neg (.inBit (.const i))) (matchWordBits bs (i + 1))

private theorem eval_matchWordBits (w x : Word) (i : Nat) :
    (matchWordBits w i).eval0 x [] =
      decide (∀ j < w.length, x.getD (i + j) false = w.getD j false) := by
  induction w generalizing i with
  | nil => simp [matchWordBits, WordProg.eval0, WordProg.eval]
  | cons b bs ih =>
      simp only [matchWordBits, WordProg.eval0, WordProg.eval]
      have hih := ih (i + 1)
      simp only [WordProg.eval0] at hih
      rw [hih, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      have hb : ((if b then WordProg.inBit (.const i)
          else (WordProg.inBit (.const i)).neg).eval x [] [] = true) ↔ x.getD i false = b := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, WordProg.eval, NatExpr.eval,
            Bool.not_eq_true']
        · simp only [↓reduceIte, WordProg.eval, NatExpr.eval]
      rw [hb]
      constructor
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa using h0
        | succ j' =>
            have h1 := hrest j' (by simp at hj; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h1
      · intro hall
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ _), fun j hj => ?_⟩
        have h1 := hall (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1

/-- Explicit `WordProg` deciding exact equality with a fixed Boolean word `w`. -/
def wordEqProg (w : Word) : WordProg :=
  .conj (.eq .inLen (.const w.length)) (matchWordBits w 0)

/-- `wordEqProg w` decides `x = w` identically on every input word `x`. -/
theorem eval_wordEqProg (w x : Word) :
    (wordEqProg w).eval0 x [] = decide (x = w) := by
  unfold wordEqProg
  simp only [WordProg.eval0, WordProg.eval, NatExpr.eval]
  have hbits := eval_matchWordBits w x 0
  simp only [WordProg.eval0, Nat.zero_add] at hbits
  rw [hbits, Bool.eq_iff_iff, Bool.and_eq_true]
  simp only [decide_eq_true_iff]
  constructor
  · rintro ⟨hlen, hget⟩
    apply List.ext_getElem (of_decide_eq_true hlen)
    intro j hj1 hj2
    have h1 := hget j hj2
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2, Option.getD_some] using h1
  · rintro rfl
    exact ⟨decide_eq_true rfl, fun _ _ => rfl⟩

/-- Explicit `WordProg` deciding membership in a finite list of Boolean words `words`. -/
def wordListProg : List Word → WordProg
  | [] => .const false
  | w :: ws => .disj (wordEqProg w) (wordListProg ws)

/-- `wordListProg words` decides `PNP.FiniteAutomata.decideWord words` identically on all inputs. -/
theorem eval_wordListProg (words : List Word) (x : Word) :
    (wordListProg words).eval0 x [] = PNP.FiniteAutomata.decideWord words x := by
  induction words with
  | nil =>
      rw [Bool.eq_iff_iff, PNP.FiniteAutomata.decideWord_iff]
      simp [wordListProg, WordProg.eval0, WordProg.eval]
  | cons w ws ih =>
      simp only [wordListProg, WordProg.eval0, WordProg.eval]
      have hw := eval_wordEqProg w x
      simp only [WordProg.eval0] at hw
      simp only [WordProg.eval0] at ih
      rw [hw, ih, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq,
        PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.decideWord_iff, List.mem_cons]

/-- Every finite-list DFA language (`PNP.FiniteAutomata.decideWord words`) lies in `InP = C_0^P`,
`InPP = C_1^P`, `InCH`, and `InUniformExpTC0Any`. -/
theorem finiteAutomata_decideWord_inP_and_ch (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InCHLevel 0 (PNP.FiniteAutomata.decideWord words) ∧
    InPP (PNP.FiniteAutomata.decideWord words) ∧
    InCH (PNP.FiniteAutomata.decideWord words) ∧
    InUniformExpTC0Any (PNP.FiniteAutomata.decideWord words) := by
  have hP : InP (PNP.FiniteAutomata.decideWord words) :=
    ⟨wordListProg words, fun x => eval_wordListProg words x⟩
  have hPP : InPP (PNP.FiniteAutomata.decideWord words) :=
    aw93_inclusion_lattice.2.2.1 _ (aw93_inclusion_lattice.1 _ hP)
  have hCH : InCH (PNP.FiniteAutomata.decideWord words) := ⟨0, hP⟩
  exact ⟨hP, hP, hPP, hCH, (aw93_counting_hierarchy_eq_exp_tc0 _).mp hCH⟩

/-- **Bridge 4 (`PNP.FiniteAutomata`):**
Every finite-list language is regular (`list_language_regular`) and belongs to
`P = C_0^P ⊆ PP = C_1^P ⊆ CH = U_D`-uniform `exp-TC^0`, alongside regularity of finite prefixes of
the diagonal language (`diagonal_language_regular`). -/
theorem aw93_bridge_finite_automata_regular_in_ch :
    (∀ words : List Word,
      Language.IsRegular ({ x : Word | x ∈ words } : Language Bool) ∧
      InP (PNP.FiniteAutomata.decideWord words) ∧
      InCHLevel 0 (PNP.FiniteAutomata.decideWord words) ∧
      InPP (PNP.FiniteAutomata.decideWord words) ∧
      InCH (PNP.FiniteAutomata.decideWord words) ∧
      InUniformExpTC0Any (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ x : Word | PNP.FiniteDiagonal.language run p x = true } :
        Language Bool)) :=
  ⟨fun words =>
    let h := finiteAutomata_decideWord_inP_and_ch words
    ⟨PNP.FiniteAutomata.list_language_regular words, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Peano Consistency Isolated) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites the choice-free constructive separations (`satActiveVars`, `¬InPPoly diagonalHardLang`)
and the four-barrier synthesis (`four_barrier_and_escape_route_synthesis`, isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
unified Atlas) with `CH = U_D`-uniform `exp-TC^0`, `PH ⊆ C_2^P ⊆ CH ⊆ PSPACE`, and all three
`AC^0` / uniformity sharpness contrasts. -/
theorem aw93_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    ((∀ L : Lang, InCH L ↔ InUniformExpTC0Any L) ∧
      (∀ L : Lang, InPH L → InCHLevel 2 L) ∧
      (∀ L : Lang, InCH L → InPSPACE L) ∧
      (∀ L : Lang, InNonUniformExpTC0 2 L)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hToda := aw93_ph_collapse_into_p_pp_and_ch
  exact ⟨⟨hcf.1, hcf.2.1⟩,
    ⟨h4.1.1, h4.2.1.1, h4.2.2.2.1⟩,
    ⟨aw93_counting_hierarchy_eq_exp_tc0, hToda.2.2.2.2.2.1, hToda.2.2.2.2.2.2.2,
      aw93_nonuniform_exp_tc0_includes_all⟩⟩

/-! ## Section 6: Unified Allender–Wagner (1993) Atlas Theorem -/

/-- **Unified Allender–Wagner (1993) Counting Hierarchy and `TC^0` Atlas:**
Packages the full seven-module formalization of Allender & Wagner (1993) together with all three
flagship theorems, the Wagner–Torán operator calculus & complement/collapse laws, all three
sharpness contrasts, all five executable `decide` witnesses, and all five live public `PNP`
bridges. `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to
Bridge 5 and this capstone. -/
theorem counting_hierarchy_allender_wagner93_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Exact characterization `CH = U_D-exp-TC^0`, complement closure, upward collapse, lattice
    ((∀ L : Lang, InCH L ↔ InUniformExpTC0Any L) ∧
      (∀ k L, InCHLevel k L → InCHLevel k (complLang L)) ∧
      (∀ k, (∀ L, InCHLevel (k + 1) L → InCHLevel k L) →
        ∀ L, InCH L → InCHLevel k L) ∧
      (∀ L, InP L → InNP L) ∧ (∀ L, InNP L → InPP L) ∧
      (∀ L, InPP L → InCH L) ∧ (∀ L, InCH L → InPSPACE L)) ∧
    -- (2) Exponential scaling `TC^0` -> `exp-TC^0 = CH` and `CH = PSPACE` iff `exp-TC^0 = PSPACE`
    ((∀ L, InUniformTC0Any L → InP L) ∧
      (∀ d L, InUniformTC0 d (expPadLang L) → InLinExpTC0 d L ∧ InCHLevel d L) ∧
      ((∀ L, InCH L ↔ InPSPACE L) ↔ (∀ L, InUniformExpTC0Any L ↔ InPSPACE L))) ∧
    -- (3) Toda–Torán collapse `PH ⊆ BP·⊕P ⊆ P^{PP} ⊆ C_2^P ⊆ CH ⊆ PSPACE`
    ((∀ L : Lang, InPH L → BPExpOp InParityP L) ∧
      (∀ L : Lang, BPOp InParityP L → ∃ O : Lang, InPP O ∧ InPWith O L) ∧
      (∀ L : Lang, InPH L → InCHLevel 2 L)) ∧
    -- (4) Three sharpness contrasts (`TC^0 ⊆ P`, `PARITY/MAJ ∉ AC^0[3]`, non-uniform universality)
    ((InUniformTC0 1 majorityWord ∧ InUniformTC0 2 parityWord ∧
      (∀ n ≥ 2, ∀ weights thresh,
        ¬ (∀ x : Word, x.length = n → evalWeightedThreshold weights thresh x = parityWord x))) ∧
      (∀ d A k (M : Nat → AC0Circuit),
        (∀ n, (M n).WellFormed) → (∀ n, (M n).varCount = n) →
        (∀ n, (M n).depth ≤ d) → (∀ n, (M n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ wordsOfLen n, (M n).eval x = majorityWord x)) ∧
      (∀ L : Lang, InNonUniformExpTC0 2 L)) ∧
    -- (5) Five live public `PNP` bridges (AC^0, Williams TC^0, Karp-Lipton, FiniteAutomata, Grand)
    ((∀ words : List Word,
        Language.IsRegular ({ x : Word | x ∈ words } : Language Bool) ∧
        InP (PNP.FiniteAutomata.decideWord words) ∧
        InUniformExpTC0Any (PNP.FiniteAutomata.decideWord words)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        InNonUniformExpTC0 2 PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (∀ n W,
        ∀ C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n),
          (∀ g ∈ C.gates, g.weightSum ≤ W) →
          (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
            C.eval (x ++ y) = PNP.ThresholdAndNaturalProofsFrontier.ip2 x y) →
          2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hLat := aw93_inclusion_lattice
  have hSc := aw93_tc0_scaled_to_ch
  have hToda := aw93_ph_collapse_into_p_pp_and_ch
  have hB1 := aw93_bridge_ac0_parity_and_majority_to_tc0_ch
  have hB3 := aw93_bridge_constructive_karp_lipton_and_ph_ch
  have hB4 := aw93_bridge_finite_automata_regular_in_ch
  have hB5 := aw93_bridge_grand_barrier_synthesis
  refine ⟨⟨aw93_counting_hierarchy_eq_exp_tc0,
      fun k _ h => chLevel_compl_closed k h,
      fun k hcol L hch => ((chLevel_collapse_upward k hcol).2 L).mp hch,
      hLat.1, hLat.2.2.1, hLat.2.2.2.2.2.2.1, hLat.2.2.2.2.2.2.2.2⟩,
    ⟨hSc.1, hSc.2.2.2.1, hSc.2.2.2.2⟩,
    ⟨hToda.1, hToda.2.2.1, hToda.2.2.2.2.2.1⟩,
    ⟨⟨hB1.2.2.1.1, hB1.2.2.2.1.1, hB1.2.2.2.2⟩, hB1.2.1, aw93_nonuniform_exp_tc0_includes_all⟩,
    ⟨fun words => let h := hB4.1 words; ⟨h.1, h.2.1, h.2.2.2.2.2⟩,
      ⟨hB3.1.1, hB3.1.2.2⟩,
      fun n W C hW hEv => (aw93_bridge_williams_tc0_barrier_and_ch_scaling n 0 W).1.2.2 C hW hEv,
      hB5.2.1.1.2.2.2.2.2.2⟩⟩

end PNP.CountingHierarchyAllenderWagner93Atlas

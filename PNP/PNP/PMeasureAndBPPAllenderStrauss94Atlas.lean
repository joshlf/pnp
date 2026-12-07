/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AS94DependencyOrderAndSharpnessTheorem
import PNP.Nisan91AC0DesignCore
import PNP.NaturalProofsBarrier
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Allender–Strauss (1994) Atlas: `P`-Measure, `BPP` Derandomization, and Cross-Module Bridges

This module is the fifth and capstone file formalizing Eric Allender and Martin Strauss,
*"Measure on Small Complexity Classes, with Applications for BPP"*, *Proceedings of the 35th Annual
Symposium on Foundations of Computer Science (FOCS '94)*, pp. 807–818, IEEE Computer Society, 1994
(`doi:10.1109/sfcs.1994.365713`).

## Contents

1. **Bridge 1 (`PNP.Nisan91AC0DesignCore`, substantive + co-stated):**
   Proves the exact counting identity `unifProb_eq_wordsOfLen_count` equating Nisan's finite
   uniform probability `unifProb` over `Fin m → Bool` with the `wordsOfLen m` tape-counting model
   of `AS94`, and pairs Yao's next-bit predictor (`yao_hybrid_next_bit_predictor`) with the
   Allender–Strauss `E_{1/r}`-measure and universal `E`-measure theorems for `BPP`.
2. **Bridge 2 (`PNP.NaturalProofsBarrier`, substantive + co-stated):**
   Proves that the truth-table language induced by `isFirstHardProp S` is `1`-sparse
   (`firstHardSliceLang_isSparseWith_one`), hence lies in a `P`-measure-zero slice under
   `hasPMeasureZero_sparseWith 1 0`, uniting Razborov–Rudich natural-proof anti-largeness with
   Allender–Strauss resource-bounded measure.
3. **Bridge 3 (`PNP.FiniteAutomata`, substantive):**
   Proves that every finite-list language compiled by `FiniteAutomata.compile words`
   (`decideWord words`) is simultaneously regular (`list_language_regular`), `words.length`-sparse,
   decidable in `InP` (with `P`-measure-zero bad oracle set via `hasPMeasureZero_badOracles_iff_inP`),
   and excluded from every `E`-random oracle (`not_inP_of_isERandom`).
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`, co-stated):**
   Pairs the Chandra–Kozen–Stockmeyer `ALOGSPACE = P` and `APSPACE = EXPTIME` simulations with
   Allender–Strauss `P`-measure conservation (`¬ HasPMeasureZero InP`), `HasEMeasureZero InP`,
   and `LogBPP ⊆ P`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`, isolated `Peano` consistency):**
   Unites Allender–Strauss dependency sharpness and Lutz separation with the choice-free
   constructive separations and four-barrier synthesis of `PNP.GrandBarrierSynthesis`. The
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` hypothesis is isolated strictly to
   Bridge 5 and the unified Atlas theorem below.
6. **Unified Atlas Theorem (`pMeasureAndBPPAllenderStrauss94_atlas`):**
   Assembles the complete Allender–Strauss (1994) theorem suite (conservation, Ville's inequality,
   `P`-measure axioms, constructive `P`-union closure, `¬ HasPMeasureZero InP` vs.
   `HasEMeasureZero InP`, `TALLY` / `SparseWith` / `SPARSE` sharpness, `LogBPP ⊆ P`,
   `HasPMeasureZero {A | ¬ InPA A L} ↔ InP L`, `E_{1/r}` and universal `E` measure-zero theorems
   for `BPP`, random-oracle derandomization, five `decide`-verified witnesses, and Bridges 1–5).
-/

set_option autoImplicit false

namespace PNP.PMeasureAndBPPAllenderStrauss94Atlas

open PNP.AS94OrderMartingaleAndPMeasureCore
open PNP.AS94PMeasureUnionAndConservationCore
open PNP.AS94SparseBPPAndBorelCantelliCore
open PNP.AS94DependencyOrderAndSharpnessTheorem

/-! ## Bridge 1: `PNP.Nisan91AC0DesignCore` (Uniform Tape Probability & Yao Hybrid Predictor) -/

/-- Exact bijection lemma equating `Nisan91AC0DesignCore.unifProb E` over `Fin m → Bool` with
the `AS94` uniform random-tape frequency over `wordsOfLen m`. -/
theorem unifProb_eq_wordsOfLen_count {m : ℕ} (E : (Fin m → Bool) → Bool) :
    PNP.Nisan91AC0DesignCore.unifProb E =
      (((wordsOfLen m).filter (fun w => E (fun i => w.getD i.val false))).length : ℚ) /
        (2 ^ m : ℚ) := by
  unfold PNP.Nisan91AC0DesignCore.unifProb
  congr 1
  norm_cast
  have hnd : ((wordsOfLen m).filter (fun w => E (fun i => w.getD i.val false))).Nodup :=
    (wordsOfLen_nodup m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun (y : Fin m → Bool) _ => List.ofFn y) ?_ ?_ ?_
  · intro y hy
    have hEy : E y = true := (Finset.mem_filter.mp hy).2
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff]
    refine ⟨List.length_ofFn, ?_⟩
    have hfun : (fun i : Fin m => (List.ofFn y).getD i.val false) = y := by
      funext i
      simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [hfun]; exact hEy
  · intro y₁ _ y₂ _ hEq
    funext i
    have hget := congrArg (fun l : List Bool => l.getD i.val false) hEq
    simpa [List.getD_eq_getElem?_getD, i.isLt] using hget
  · intro w hw
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hw
    refine ⟨fun i : Fin m => w.getD i.val false, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hw.2
    · apply List.ext_getElem
      · simp [hw.1]
      · intro i hi1 hi2
        simp [List.getD_eq_getElem?_getD, hi2]

/-- **Bridge 1 (`Nisan91AC0DesignCore` ↔ `AS94`):**
Equates Nisan's uniform distribution `unifProb` with `AS94`'s `wordsOfLen` tape space and pairs
Yao's next-bit hybrid predictor with the Allender–Strauss `E_{1/r}` and universal `E`-measure
zero theorems for `BPP` derandomization. -/
theorem bridge1_nisan91_prg_and_as94_bpp_measure :
    (∀ {m : ℕ} (E : (Fin m → Bool) → Bool),
      PNP.Nisan91AC0DesignCore.unifProb E =
        (((wordsOfLen m).filter (fun w => E (fun i => w.getD i.val false))).length : ℚ) /
          (2 ^ m : ℚ)) ∧
    (∀ {t m : ℕ}, 1 ≤ m →
      ∀ (G : (Fin t → Bool) → (Fin m → Bool)) (E : (Fin m → Bool) → Bool),
        ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
          PNP.Nisan91AC0DesignCore.distAdv G E / (m : ℚ) ≤
            PNP.Nisan91AC0DesignCore.genProb G
              (fun y => PNP.Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) -
              (1 : ℚ) / 2) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {L : Lang}, InBPP L →
      HasEepsMeasureZero r {A : Oracle | ¬ InPA A L}) ∧
    HasEMeasureZero {A : Oracle | ¬ ∀ L : Lang, InBPP L → InPA A L} :=
  ⟨fun E => unifProb_eq_wordsOfLen_count E,
   fun hm G E => PNP.Nisan91AC0DesignCore.yao_hybrid_next_bit_predictor hm G E,
   fun hr _ hL => hasEepsMeasureZero_badOracles_bpp hr hL,
   hasEMeasureZero_not_bpp_subset_PA⟩


/-! ## Bridge 2: `PNP.NaturalProofsBarrier` (Anti-Large Properties Are `1`-Sparse in `AS94`) -/

/-- Truth-table language accepting at each power-of-two length `2 ^ n` only the unique hard table
picked by `PNP.NaturalProofsBarrier.isFirstHardProp S n`. -/
def firstHardSliceLang (S : ℕ → ℕ) : Lang :=
  fun w => decide (w.length = 2 ^ Nat.log 2 w.length) &&
    PNP.NaturalProofsBarrier.isFirstHardProp S (Nat.log 2 w.length) w

/-- Every `firstHardSliceLang S` accepts at most `1` word of every length `m` (`1`-sparse). -/
theorem firstHardSliceLang_isSparseWith_one (S : ℕ → ℕ) :
    IsSparseWith (fun n => 1 * (n + 1) ^ 0) (firstHardSliceLang S) := by
  intro m
  have hsub : ∀ w ∈ (wordsOfLen m).filter (fun x => firstHardSliceLang S x),
      w = PNP.ConstructiveKarpLipton.firstHardTable (Nat.log 2 m) (S (Nat.log 2 m)) := by
    intro w hw
    rw [List.mem_filter, mem_wordsOfLen_iff] at hw
    have h2 : PNP.NaturalProofsBarrier.isFirstHardProp S (Nat.log 2 w.length) w = true :=
      ((Bool.and_eq_true _ _).mp hw.2).2
    rw [hw.1] at h2
    exact beq_iff_eq.mp h2
  have hnd := (wordsOfLen_nodup m).filter (fun x => firstHardSliceLang S x)
  cases hf : (wordsOfLen m).filter (fun x => firstHardSliceLang S x) with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b _ =>
          rw [hf] at hnd hsub
          have ha := hsub a (List.mem_cons_self ..)
          have hb := hsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact absurd (by simp [ha.trans hb.symm]) (List.nodup_cons.mp hnd).1

/-- **Bridge 2 (`NaturalProofsBarrier` ↔ `AS94`):**
Every anti-large truth-table property `firstHardSliceLang S` lies in the `1`-sparse slice (which
has Allender–Strauss `P`-measure zero by `hasPMeasureZero_sparseWith 1 0`), paired with the
Razborov–Rudich natural-proofs barrier and anti-largeness evasion theorem. -/
theorem bridge2_natural_proofs_and_as94_sparse_pmeasure :
    (∀ S : ℕ → ℕ, IsSparseWith (fun n => 1 * (n + 1) ^ 0) (firstHardSliceLang S)) ∧
    HasPMeasureZero {L : Lang | IsSparseWith (fun n => 1 * (n + 1) ^ 0) L} ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ S : ℕ → ℕ, (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : ℕ, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) :=
  ⟨firstHardSliceLang_isSparseWith_one,
   hasPMeasureZero_sparseWith 1 0,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS =>
     let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩⟩


/-! ## Bridge 3: `PNP.FiniteAutomata` (Compiled Finite DFA Languages Inside `P` & `SPARSE`) -/

/-- The constant-`false` empty language belongs to `InP`. -/
theorem emptyLang_inP : InP (fun _ : Word => false) := by
  refine ⟨.constVal .nil, 4, 0, rfl, fun x => ?_⟩
  rcases (runsIn_mono (runsIn_const emptyOracle [.word x] .nil) (B' := 4 * (x.length + 1) ^ 0)
    (by simp [valSize])).eval with ⟨r, hr⟩
  exact ⟨r, hr⟩

/-- Every finite-list DFA language `decideWord words` is `words.length`-sparse. -/
theorem finiteAutomata_decideWord_isSparseWith (words : List Word) :
    IsSparseWith (fun n => words.length * (n + 1) ^ 0)
      (fun w => PNP.FiniteAutomata.decideWord words w) := by
  intro n
  have hsub : ∀ x ∈ (wordsOfLen n).filter (fun x => PNP.FiniteAutomata.decideWord words x),
      x ∈ words := fun x hx =>
    (PNP.FiniteAutomata.decideWord_iff words x).mp (List.mem_filter.mp hx).2
  have hnd : ((wordsOfLen n).filter (fun x => PNP.FiniteAutomata.decideWord words x)).Nodup :=
    (wordsOfLen_nodup n).filter _
  have hc1 : ((wordsOfLen n).filter
      (fun x => PNP.FiniteAutomata.decideWord words x)).toFinset.card ≤ words.toFinset.card :=
    Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hc2 : ((wordsOfLen n).filter
      (fun x => PNP.FiniteAutomata.decideWord words x)).toFinset.card =
      ((wordsOfLen n).filter (fun x => PNP.FiniteAutomata.decideWord words x)).length :=
    List.toFinset_card_of_nodup hnd
  have hc3 : words.toFinset.card ≤ words.length := List.toFinset_card_le words
  simp only [pow_zero, mul_one]
  exact le_trans (by rw [← hc2]; exact hc1) hc3

/-- Every finite-list DFA language `decideWord words` belongs to `InP` (decided in linear time
by a single oracle-free `tableLookup` over the finite table `words.map (·, true)`). -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (fun w => PNP.FiniteAutomata.decideWord words w) := by
  let tbl : List (Word × Bool) := words.map (fun w => (w, true))
  let prog : WordProg := .prim .tableLookup (.mkPair (.constVal (encodeTable tbl)) (.var 0))
  have hlookup : ∀ (xs : List Word) (x : Word),
      lookupTable (xs.map (fun w => (w, true))) x = decide (x ∈ xs) := by
    intro xs x
    induction xs with
    | nil => simp [lookupTable]
    | cons a as ih =>
        rw [List.map_cons, lookupTable_cons]
        by_cases hax : a = x
        · subst hax; simp
        · simp [hax, Ne.symm hax, ih]
  have hdec : ∀ x : Word, lookupTable tbl x = PNP.FiniteAutomata.decideWord words x := fun x => by
    rw [hlookup words x]
    cases h : PNP.FiniteAutomata.decideWord words x with
    | true => exact decide_eq_true ((PNP.FiniteAutomata.decideWord_iff words x).mp h)
    | false =>
        exact decide_eq_false fun hm => by
          have := (PNP.FiniteAutomata.decideWord_iff words x).mpr hm
          rw [h] at this; cases this
  refine ⟨prog, 4 * valSize (encodeTable tbl) + 20, 1, by simp [prog, WordProg.isOracleFree], ?_⟩
  intro x
  have hlu := runsIn_prim (op := .tableLookup)
    (runsIn_mkPair (runsIn_const emptyOracle [.word x] (encodeTable tbl))
      (runsIn_var_eq (A := emptyOracle) (env := [.word x]) (i := 0) (v := .word x) rfl))
  simp only [evalPrim, valToWord, decodeTable_encodeTable, hdec, List.append_nil] at hlu
  have hpc : primCost .tableLookup (.pair (encodeTable tbl) (.word x)) ≤
      valSize (encodeTable tbl) + x.length + 4 := by
    simp only [primCost, evalPrim, valToWord, decodeTable_encodeTable, valSize]
    have := valSize_boolVal_le (lookupTable tbl x); omega
  refine (runsIn_mono hlu ?_).eval
  simp only [pow_one, valSize]
  have h1 : valSize (encodeTable tbl) ≤ valSize (encodeTable tbl) * (x.length + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hmul : (4 * valSize (encodeTable tbl) + 20) * (x.length + 1) =
      4 * (valSize (encodeTable tbl) * (x.length + 1)) + 20 * (x.length + 1) := by ring
  omega

/-- **Bridge 3 (`FiniteAutomata` ↔ `AS94`, substantive):**
Every compiled finite-list DFA language `decideWord words` is simultaneously regular,
`words.length`-sparse, in `InP`, has `P`-measure-zero bad oracle set
(`HasPMeasureZero {A | ¬ InPA A (decideWord words)}`), and is never `E`-random. -/
theorem bridge3_finite_automata_in_p_sparse_and_non_erandom (words : List Word) :
    Language.IsRegular ({w : Word | w ∈ words} : Language Bool) ∧
    (∀ w : Word, PNP.FiniteAutomata.decideWord words w = true ↔ w ∈ words) ∧
    IsSparseWith (fun n => words.length * (n + 1) ^ 0)
      (fun w => PNP.FiniteAutomata.decideWord words w) ∧
    InP (fun w => PNP.FiniteAutomata.decideWord words w) ∧
    HasPMeasureZero {A : Oracle | ¬ InPA A (fun w => PNP.FiniteAutomata.decideWord words w)} ∧
    ¬ IsERandom (fun w => PNP.FiniteAutomata.decideWord words w) :=
  ⟨PNP.FiniteAutomata.list_language_regular words,
   PNP.FiniteAutomata.decideWord_iff words,
   finiteAutomata_decideWord_isSparseWith words,
   finiteAutomata_decideWord_inP words,
   (hasPMeasureZero_badOracles_iff_inP _).mpr (finiteAutomata_decideWord_inP words),
   fun hER => not_inP_of_isERandom hER (finiteAutomata_decideWord_inP words)⟩


/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` (`ALOGSPACE = P` / `APSPACE = EXPTIME` & Measure) -/

/-- **Bridge 4 (`CKSAPTimeEqPSPACETheorem` ↔ `AS94`):**
Pairs the Chandra–Kozen–Stockmeyer alternating simulations (`ALOGSPACE = P` and
`APSPACE = EXPTIME`) with Allender–Strauss's `LogBPP ⊆ P`, `P`-measure conservation on `InP`,
and Lutz's `HasEMeasureZero InP` separation. -/
theorem bridge4_cks_alternation_and_as94_measure_hierarchy :
    (∀ L : Lang, InLogBPP L → InP L ∧ HasPMeasureZero {A : Oracle | ¬ InPA A L}) ∧
    (¬ HasPMeasureZero InP ∧ HasEMeasureZero InP) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ), ∀ x : Word,
        (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
          (c * Nat.log 2 x.length + c)).card ≤
          Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
            ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
        PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card *
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (S : ℕ → ℕ) (b : ℕ),
        PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧
        ∀ x : Word,
        (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (S x.length))
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (S x.length)).card) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
          (S x.length)).card ≤
          Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
        PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (S x.length)) ≤
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (S x.length)).card *
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (S x.length)).card * (b + 1)) :=
  ⟨fun _ hL => ⟨inLogBPP_subset_inP hL, hasPMeasureZero_badOracles_logBPP hL⟩,
   ⟨not_hasPMeasureZero_inP, hasEMeasureZero_inP⟩,
   PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations.1⟩


/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Isolated `Peano` Consistency) -/

/-- **Bridge 5 (`GrandBarrierSynthesis` ↔ `AS94`, isolated `Peano` consistency):**
Unites Allender–Strauss dependency sharpness, `P`-measure conservation, and `BPP` measure-zero
bad-oracle theorems with the choice-free constructive separations (non-polynomial-hierarchy
conjuncts: active-variable SAT equivalence and `¬ InPPoly diagonalHardLang`) and the
four-barrier synthesis (`relativization`, `natural proofs`, `indirect diagonalization`, and
`Williams / meta-complexity`). -/
theorem bridge5_grand_barrier_synthesis_as94
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (¬ HasPMeasureZero InP ∧ HasEMeasureZero InP) ∧
    ((∀ c k : ℕ, HasPMeasureZero {L : Lang | IsSparseWith (fun n => c * (n + 1) ^ k) L}) ∧
      ¬ HasPMeasureZero {L : Lang | IsPolySparse L} ∧
      HasEMeasureZero {L : Lang | IsPolySparse L}) ∧
    HasEMeasureZero {A : Oracle | ¬ ∀ L : Lang, InBPP L → InPA A L} := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hcf.1, hcf.2.1,
    ⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
    ⟨not_hasPMeasureZero_inP, hasEMeasureZero_inP⟩,
    ⟨hasPMeasureZero_sparseWith, not_hasPMeasureZero_polySparse, hasEMeasureZero_polySparse⟩,
    hasEMeasureZero_not_bpp_subset_PA⟩


/-! ## Unified Allender–Strauss (1994) Atlas Capstone -/

/-- **Allender–Strauss (1994) Unified Atlas Theorem (`pMeasureAndBPPAllenderStrauss94_atlas`):**
Master synthesis of the five-module formalization of Allender & Strauss (*FOCS '94*, pp. 807–818,
`doi:10.1109/sfcs.1994.365713`):
1. Exact pure-`ℚ` martingale conservation (`kraft_conservation`) and Ville's maximal prefix
   inequality (`ville_maximal_prefix_inequality`).
2. `P`-measure axioms (`∅`, monotonicity, finite union) and measure conservation
   (`¬ HasPMeasureZero InP`, `¬ HasPMeasureZero Set.univ`).
3. Sparse-set measure sharpness: `HasPMeasureZero TALLY`, `HasPMeasureZero (SparseWith p)` for
   every fixed polynomial `p`, `¬ HasPMeasureZero SPARSE`, and `HasEMeasureZero SPARSE`.
4. `BPP` measure theorems: `LogBPP ⊆ P` with `P`-measure-zero bad oracles, exact `P`-measure
   characterization `HasPMeasureZero {A | ¬ InPA A L} ↔ InP L`, subexponential
   `HasEepsMeasureZero r {A | ¬ InPA A L}` for all `r ≥ 1` and `L ∈ InBPP`, universal
   `HasEMeasureZero {A | ¬ ∀ L, InBPP L → InPA A L}`, and random-oracle derandomization
   `IsEepsRandom r A → ∀ L, InBPP L → InPA A L`.
5. Order-dependence (`standard_lex_prefix_exp_size`), dependency forcing
   (`bet_bit_forces_dep_mem`), and Lutz's strict separation (`lutz_strict_separation_P_vs_E`).
6. Five executable `decide`-verified witnesses and live public bridges 1–5 (with `Peano`
   consistency isolated strictly to Bridge 5 and this capstone). -/
theorem pMeasureAndBPPAllenderStrauss94_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Martingale conservation & Ville's maximal prefix inequality:
    ((∀ {d : RatMartingale}, IsMartingale d → ∀ (w : List Bool) (n : ℕ),
        (∑ x : Fin n → Bool, d (w ++ List.ofFn x)) = (2 : ℚ) ^ n * d w) ∧
      (∀ {d : RatMartingale}, IsMartingale d → ∀ (w : List Bool) (n : ℕ) (k : ℚ), 0 < k →
        ((Finset.univ.filter (fun x : Fin n → Bool =>
            ∃ j : Fin (n + 1), k ≤ d (w ++ (List.ofFn x).take j.val))).card : ℚ) ≤
          (2 : ℚ) ^ n * d w / k)) ∧
    -- (2) `P`-measure axioms & measure conservation:
    (HasPMeasureZero (∅ : Set Lang) ∧
      (∀ {X Y : Set Lang}, X ⊆ Y → HasPMeasureZero Y → HasPMeasureZero X) ∧
      (∀ {X Y : Set Lang}, HasPMeasureZero X → HasPMeasureZero Y → HasPMeasureZero (X ∪ Y)) ∧
      ¬ HasPMeasureZero InP ∧ ¬ HasPMeasureZero (Set.univ : Set Lang)) ∧
    -- (3) `TALLY` / `SparseWith` / `SPARSE` sharpness:
    (HasPMeasureZero {L : Lang | IsTally L} ∧
      (∀ c k : ℕ, HasPMeasureZero {L : Lang | IsSparseWith (fun n => c * (n + 1) ^ k) L}) ∧
      ¬ HasPMeasureZero {L : Lang | IsPolySparse L} ∧
      HasEMeasureZero {L : Lang | IsPolySparse L}) ∧
    -- (4) `BPP` measure theorems & random-oracle derandomization:
    ((∀ {L : Lang}, InLogBPP L → InP L ∧ HasPMeasureZero {A : Oracle | ¬ InPA A L}) ∧
      (∀ L : Lang, HasPMeasureZero {A : Oracle | ¬ InPA A L} ↔ InP L) ∧
      (∀ {r : ℕ}, 1 ≤ r → ∀ {L : Lang}, InBPP L →
        HasEepsMeasureZero r {A : Oracle | ¬ InPA A L}) ∧
      HasEMeasureZero {A : Oracle | ¬ ∀ L : Lang, InBPP L → InPA A L} ∧
      (∀ {r : ℕ}, 1 ≤ r → ∀ {A : Oracle}, IsEepsRandom r A →
        ∀ L : Lang, InBPP L → InPA A L)) ∧
    -- (5) Dependency-order sharpness & Lutz `P` vs `E` strict separation:
    ((∀ (p : WordProg) (c k : ℕ), ∃ x : Word, ∀ (A : Oracle) (v : Val) (tr : List Word) (r : ℕ),
        evalProg A (c * (x.length + 1) ^ k) [.word x] p = some (v, tr, r) →
        ∃ y : Word, wordToNat y < wordToNat x ∧ y ∉ tr) ∧
      (∀ (M : PTimeMartingale) (y : Word) (w : List Bool),
        w.length = wordToNat y → M.d (w ++ [false]) ≠ M.d (w ++ [true]) →
        y ∈ M.dep (nextWord y)) ∧
      ((∀ X : Set Lang, HasPMeasureZero X → HasEMeasureZero X) ∧
        (¬ HasPMeasureZero InP ∧ HasEMeasureZero InP) ∧
        (¬ HasPMeasureZero {L : Lang | IsPolySparse L} ∧
          HasEMeasureZero {L : Lang | IsPolySparse L}))) ∧
    -- (6) Five executable `decide` witnesses + Bridges 1–5:
    ((((wordsOfLen 3).map witSparseNum).sum = 8 * 8 * witSparseNum [] ∧
        ((wordsOfLen 3).filter (fun w => decide (16 ≤ witSparseNum w))).length ≤ 4) ∧
      (witDiagPrefix witSparseNum 4 = [true, true, true, true] ∧
        witSparseNum (witDiagPrefix witSparseNum 4) ≤ 2 ^ 4) ∧
      (witSparseNum [false, false, false] = 27 ∧
        witSparseMart [false, false, false] = 27 / 8) ∧
      (((wordsOfLen 3).map (fun w => witSparseNum w + witDualNum w)).sum = 8 * 16) ∧
      (∀ words : List Word,
        Language.IsRegular ({w : Word | w ∈ words} : Language Bool) ∧
        InP (fun w => PNP.FiniteAutomata.decideWord words w) ∧
        ¬ IsERandom (fun w => PNP.FiniteAutomata.decideWord words w)) ∧
      (∀ S : ℕ → ℕ, IsSparseWith (fun n => 1 * (n + 1) ^ 0) (firstHardSliceLang S)) ∧
      (∀ {m : ℕ} (E : (Fin m → Bool) → Bool),
        PNP.Nisan91AC0DesignCore.unifProb E =
          (((wordsOfLen m).filter (fun w => E (fun i => w.getD i.val false))).length : ℚ) /
            (2 ^ m : ℚ)) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hb5 := bridge5_grand_barrier_synthesis_as94
  refine ⟨⟨fun hd w n => kraft_conservation hd w n,
      fun hd w n k hk => ville_maximal_prefix_inequality hd.isSuperMartingale hk w n⟩,
    ⟨hasPMeasureZero_empty, fun hsub hY => hasPMeasureZero_mono hsub hY,
      fun hX hY => hasPMeasureZero_union hX hY, not_hasPMeasureZero_inP, not_hasPMeasureZero_univ⟩,
    ⟨hasPMeasureZero_tally, hasPMeasureZero_sparseWith, not_hasPMeasureZero_polySparse,
      hasEMeasureZero_polySparse⟩,
    ⟨fun hL => ⟨inLogBPP_subset_inP hL, hasPMeasureZero_badOracles_logBPP hL⟩,
      hasPMeasureZero_badOracles_iff_inP,
      fun {_} hr {_} hL => hasEepsMeasureZero_badOracles_bpp hr hL,
      hasEMeasureZero_not_bpp_subset_PA,
      fun {_} hr {_} hA => bpp_subset_PA_of_isEepsRandom hr hA⟩,
    ⟨standard_lex_prefix_exp_size, bet_bit_forces_dep_mem, lutz_strict_separation_P_vs_E⟩,
    ⟨witness_kraft_conservation_and_ville_3bit,
      ⟨witness_monotone_diagBit_4bit.1, witness_monotone_diagBit_4bit.2.2.2.2⟩,
      ⟨witness_sparse_betting_hits_27_8.1, witSparseMart_three_false_eq⟩,
      witness_convex_combination_2machine.1,
      fun words =>
        let hb3 := bridge3_finite_automata_in_p_sparse_and_non_erandom words
        ⟨hb3.1, hb3.2.2.2.1, hb3.2.2.2.2.2⟩,
      firstHardSliceLang_isSparseWith_one,
      fun E => unifProb_eq_wordsOfLen_count E,
      hb5.2.1⟩⟩

end PNP.PMeasureAndBPPAllenderStrauss94Atlas

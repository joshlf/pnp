/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AJ09AutomataPolyBridgeCore
import PNP.AJ09HadamardNC2AndSearchCore
import PNP.AJ09MonotoneCFGAndIdealCore

/-!
# Arvind–Joglekar (2009) Monomial Algebra and Finite Automata Atlas

This module is the unified `0`-Mathlib-import atlas for V. Arvind and Pushkar S. Joglekar,
*Arithmetic Circuit Size, Identity Testing, and Finite Automata* (*FCT* 2009 / *ECCC* `TR09-026`,
2009), packaging all core formalizations across the three AJ09 core layers:

1. **Automata–Polynomial Quotienting & Splitting (`AJ09AutomataPolyBridgeCore`):**
   - `Theorem 1` / `Proposition 1`: DFA circuit splitting (`circuitSplitDFA`), homogeneous ABP
     splitting (`abpFilterDFA`), and layered `NCABP` splitting (`ncabpFilterDFA`).
   - `Corollary 1(1)`: Deterministic polynomial-time PIT for DFA-quotiented and intersected
     `HomogNCABP` (`abpDFAFilterZeroTest`) and `NCFormula` (`ncFormulaDFAFilterZeroTest`).
   - `Theorem 2`: Commutative DFA splitting via abelianization (`thm2_comm_circuit_split`,
     `thm2_comm_abp_split`).
2. **Hadamard Products, Monomial Search, and `NC²` PIT (`AJ09HadamardNC2AndSearchCore`):**
   - `Lemma 2`: Hadamard product of `HomogNCABP` (`homogABPHadamard`), `NCABP` (`ncabpHadamard`,
     including Nisan rank bound `rank_nisanMat_ncabpHadamard_le`), and `NCCircuit` + ABP
     (`circuitABPHadamard`).
   - `Theorem 5`: Deterministic nonzero monomial search for `HomogNCABP` (`abpMonomialSearch`)
     and `NCFormula` (`ncFormulaMonomialSearch`).
   - `Theorem 8`: `NC²` Boolean circuit identity testing over `ℤ` and `ℚ`
     (`abpIntZeroTestNC2Circ`, `abpRatZeroTestNC2Circ`) with a `ZMod 2` negative control.
3. **Acyclic CFGs, Monotone Separations, Ideals, and NFA Dichotomy (`AJ09MonotoneCFGAndIdealCore`):**
   - `Definition 5` & `Proposition 2`: Polynomial-size equivalence between monotone `NCCircuit ℚ`
     and acyclic CNF context-free grammars (`IsAcyclicCNF`).
   - `Theorem 10`: Exponential monotone Hadamard separation (`L₁ ∩ L₂ = {w w^R w}`) with explicit
     `n = 4` counterexamples explaining non-unique single-nonterminal decomposition.
   - `Definition 6`, `Theorem 13`, `Theorem 15`, & repaired `Corollary 2`: `TwoSidedIdeal`
     equivalence, inline `[AC75]` substring DFA (`idealSubstringDFA`, `≤ 1 + ∑ |m_i|`),
     commutative `Perm_n` ideal congruence, guarded `2^n ≤ P.totalSize · (1 + r · n)` bound,
     and an explicit `P = 0` unguarded counterexample.
   - `Theorems 16, 17, 19`: `Perm_n = Formula (mod NFA)` (`permColRepeatNFA`, `3n` states),
     exponential `Perm_n` lower bound for `P (div N)` over `ℚ`, poly-time and `NC²` PIT for
     `P (div N)` over `ℚ`, and `ZMod 2` `a_m = 2` negative controls.
-/

set_option autoImplicit false

namespace PNP.AJ09MonomialAlgebraAtlas

open PNP.RS59FiniteAutomataCore
open PNP.CS63DyckAndCFGCore
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.RazShpilkaDeterministicNCPIT
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.BCP83ParallelMatrixPowerNC2Core
open PNP.AJ09AutomataPolyBridgeCore
open PNP.AJ09HadamardNC2AndSearchCore
open PNP.AJ09MonotoneCFGAndIdealCore

/-- Unified `Prop` bundle aggregating the `12`-theorem Arvind–Joglekar (`AJ09`) formalization
and its characteristic-`2` / unguarded counterexamples across all modules. -/
structure AJ09Package.{u} : Prop where
  -- `Theorem 1` (circuits): DFA split preserves monotonicity, bounds size, and computes `div`/`mod`.
  thm1_circuit_split :
    ∀ {F : Type u} [Semiring F] {s n : Nat}
      (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool),
      (circuitSplitDFA A C divMode).evalOut =
        (if divMode then polyDivDFA A C.evalOut else polyModDFA A C.evalOut) ∧
      (circuitSplitDFA A C divMode).size ≤ 1 + 2 * C.size * s ^ 3 + s
  -- `Theorem 1` (monotone circuits): DFA split preserves `IsMonotoneCircuit`.
  thm1_circuit_split_monotone :
    ∀ {F : Type u} [Semiring F] [Preorder F] {s n : Nat}
      (A : RS59DFA (Fin s) (Fin n)) (C : NCCircuit F n) (divMode : Bool),
      IsMonotoneCircuit C → IsMonotoneCircuit (circuitSplitDFA A C divMode)
  -- `Theorem 1` (`HomogNCABP`): DFA filter computes `div`/`mod` with width `W * s`.
  thm1_abp_split :
    ∀ {R : Type u} [CommRing R] {s n d W : Nat}
      (A : RS59DFA (Fin s) (Fin n)) (P : HomogNCABP R n d W) (divMode : Bool),
      (abpFilterDFA A P divMode).evalFormal =
        if divMode then polyDivDFA A P.evalFormal else polyModDFA A P.evalFormal
  -- `Theorem 1` (`NCABP`): DFA filter computes `div`/`mod` with total size `B.totalSize * s`.
  thm1_ncabp_split :
    ∀ {F : Type u} [Semiring F] {s n d : Nat}
      (A : RS59DFA (Fin s) (Fin n)) (B : NCABP F n d) (divMode : Bool),
      (ncabpFilterDFA A B divMode).evalPoly =
        (if divMode then polyDivDFA A B.evalPoly else polyModDFA A B.evalPoly) ∧
      (ncabpFilterDFA A B divMode).totalSize = B.totalSize * s
  -- `Corollary 1(1)`: Deterministic PIT for DFA-filtered `HomogNCABP` and `NCFormula`.
  cor1_dfa_pit :
    (∀ {F : Type u} [Field F] [DecidableEq F] {s n d W : Nat}
      (A : RS59DFA (Fin s) (Fin n)) (P : HomogNCABP F n d W),
      (abpDFAFilterZeroTest A P false = true ↔ polyModDFA A P.evalFormal = 0) ∧
      (abpDFAFilterZeroTest A P true = true ↔ polyDivDFA A P.evalFormal = 0)) ∧
    (∀ {F : Type u} [Field F] [DecidableEq F] {s n : Nat}
      (A : RS59DFA (Fin s) (Fin n)) (Fform : NonCommutativeFormulaAndABP.NCFormula F n),
      (ncFormulaDFAFilterZeroTest A Fform false = true ↔ polyModDFA A Fform.evalFormal = 0) ∧
      (ncFormulaDFAFilterZeroTest A Fform true = true ↔ polyDivDFA A Fform.evalFormal = 0))
  -- `Theorem 2`: Commutative DFA quotienting/intersection for circuits and ABPs.
  thm2_comm_split :
    (∀ {F : Type u} [CommSemiring F] {s n : Nat}
      (A : RS59DFA (Fin s) (Fin n)), IsCommutativeDFA A →
      ∀ (C : NCCircuit F n) (divMode : Bool),
        abelianize (circuitSplitDFA A C divMode).evalOut =
          (if divMode then mvPolyDivDFA A (abelianize C.evalOut)
           else mvPolyModDFA A (abelianize C.evalOut)) ∧
        (circuitSplitDFA A C divMode).size ≤ 1 + 2 * C.size * s ^ 3 + s) ∧
    (∀ {R : Type u} [CommRing R] {s n d W : Nat}
      (A : RS59DFA (Fin s) (Fin n)), IsCommutativeDFA A →
      ∀ (P : HomogNCABP R n d W) (divMode : Bool),
        abelianize (abpFilterDFA A P divMode).evalFormal =
          if divMode then mvPolyDivDFA A (abelianize P.evalFormal)
          else mvPolyModDFA A (abelianize P.evalFormal))
  -- `Lemma 2`: Hadamard product for `HomogNCABP`, `NCABP` (with Nisan rank bound), and circuit–ABP.
  lem2_hadamard :
    (∀ {R : Type u} [CommRing R] {n d W₁ W₂ : Nat}
      (A : HomogNCABP R n d W₁) (B : HomogNCABP R n d W₂),
      (homogABPHadamard A B).evalFormal = ncHadamard A.evalFormal B.evalFormal) ∧
    (∀ {F : Type u} [Field F] {n d : Nat} (A B : NCABP F n d) (k : Nat) (hk : k ≤ d),
      (ncabpHadamard A B).evalPoly = ncHadamard A.evalPoly B.evalPoly ∧
      (nisanMat (ncabpHadamard A B).evalPoly d k).rank ≤
        A.width ⟨k, Nat.lt_succ_of_le hk⟩ * B.width ⟨k, Nat.lt_succ_of_le hk⟩) ∧
    (∀ {F : Type u} [CommRing F] {n : Nat} (hn : 0 < n) (d : Nat) (hd : 1 ≤ d)
      (C : NCCircuit F n) {W : Nat} (B : HomogNCABP F n d W),
      (circuitABPHadamard hn d hd C B).toNCCircuit.evalOut = ncHadamard C.evalOut B.evalFormal ∧
      (circuitABPHadamard hn d hd C B).size =
        (1 + n + d) + ((d + 2) + C.size * (d + 1) * (2 * d + 1)) *
          (d + 1) * (W * W) * (2 * W + 2) + 3 * (W * W))
  -- `Theorem 5`: Deterministic nonzero monomial search for `HomogNCABP` and `NCFormula`.
  thm5_monomial_search :
    (∀ {F : Type u} [Field F] [DecidableEq F] {n d W : Nat}
      (P : HomogNCABP F n d W),
      (∀ w, abpMonomialSearch P = some w → w.length = d ∧ ncCoeff w P.evalFormal ≠ 0) ∧
      (abpMonomialSearch P = none ↔ P.evalFormal = 0)) ∧
    (∀ {F : Type u} [Field F] [DecidableEq F] {n : Nat}
      (Fform : NonCommutativeFormulaAndABP.NCFormula F n),
      (∀ w, ncFormulaMonomialSearch Fform = some w → ncCoeff w Fform.evalFormal ≠ 0) ∧
      (ncFormulaMonomialSearch Fform = none ↔ Fform.evalFormal = 0)) ∧
    (∀ n d : Nat, 1 + abpExtendLoopQueries n d ≤ 1 + d * n)
  -- `Theorem 8`: `NC²` Boolean circuit zero-testing over `ℤ`/`ℚ` plus `ZMod 2` negative control.
  thm8_nc2_zero_test :
    (∀ {n d W : Nat} (P : HomogNCABP ℤ n d W),
      (abpIntZeroTestNC2Circ P).eval (abpIntZeroTestInput P) 0 = decide (P.evalFormal = 0) ∧
      (let params := abpIntNC2Params P
       let M := 2 * max 1 (W * W)
       (abpIntZeroTestNC2Circ P).depth ≤
         params.1 * (12 * Nat.clog 2 M + 18 * params.2 + 13) + (2 * params.2 + 3) ∧
       (abpIntZeroTestNC2Circ P).size ≤
         2 ^ params.1 * (M ^ 2 * ((172 * M + 55) * (2 ^ params.2) ^ 2)) + 9 * 2 ^ params.2)) ∧
    (∀ {n d W : Nat} (P : HomogNCABP ℚ n d W),
      (abpRatZeroTestNC2Circ P).eval (abpIntZeroTestInput (abpRatClearDenom P)) 0 =
        decide (P.evalFormal = 0)) ∧
    (∃ (P : HomogNCABP (ZMod 2) 2 1 1),
      P.evalFormal ≠ 0 ∧ (homogABPHadamard P P).evalPoint (fun _ => 1) = 0)
  -- `Proposition 2`: Polynomial-size equivalence between monotone `ℚ` circuits and acyclic CNF CFGs.
  prop2_monotone_acyclic_cfg :
    (∀ {n : Nat} (C : NCCircuit ℚ n), IsMonotoneCircuit C →
      (circuitToAcyclicPreCFG C).rules.length ≤ 2 * C.size ∧
      (∀ w : List (Fin n), w ∈ (circuitToAcyclicPreCFG C).lang ↔ ncCoeff w C.evalOut ≠ 0) ∧
      (circuitToAcyclicCNF C).StartSeparated ∧
      IsCNF (circuitToAcyclicCNF C).toCFG ∧
      IsAcyclicCNF (circuitToAcyclicCNF C) ∧
      Fintype.card (Fin (C.out.val + 1)) ≤ C.size ∧
      (∀ w : List (Fin n), w ∈ (circuitToAcyclicCNF C).toCFG.lang ↔ ncCoeff w C.evalOut ≠ 0)) ∧
    (∀ {n : Nat} {N : Type} [Fintype N] [DecidableEq N]
      (G : CNFGrammar (Fin n) N) (hacyc : IsAcyclicCNF G), G.StartSeparated →
      let C := cnfToMonotoneCircuit G hacyc
      IsMonotoneCircuit C ∧
      C.size ≤ 3 + n + 2 * G.binRules.length + G.termRules.length ∧
      (∀ w : List (Fin n), ncCoeff w C.evalOut = (cnfTotalTreeCount G hacyc w : ℚ)) ∧
      (∀ w : List (Fin n), ncCoeff w C.evalOut ≠ 0 ↔ w ∈ G.toCFG.lang))
  -- `Theorem 10`: Exponential monotone Hadamard separation + explicit `n = 4` counterexamples.
  thm10_monotone_hadamard_sep :
    (∀ {n : Nat}, 1 ≤ n → ∀ (C : NCCircuit ℚ n), IsMonotoneCircuit C →
      (∀ x, ncCoeff x C.evalOut ≠ 0 ↔
        ncCoeff x (ncHadamard (circL1 n).evalOut (circL2 n).evalOut) ≠ 0) →
      IsMonotoneCircuit (circL1 n) ∧ IsMonotoneCircuit (circL2 n) ∧
      (circL1 n).size ≤ 3 * n * n + 4 * n + 3 ∧
      (circL2 n).size ≤ 3 * n * n + 4 * n + 3 ∧
      n ^ n ≤ C.size * (n + 1) ∧ n ^ n / (2 * n + 1) ≤ C.size ∧
      (2 ≤ n → 2 ^ n / (2 * n + 1) ≤ C.size)) ∧
    (∃ (w₁ w₂ : Fin 4 → Fin 4), w₁ ≠ w₂ ∧
      (thm10Word 4 w₁).take 8 = ((thm10Word 4 w₂).drop 2).take 8 ∧
      (∃ (u₁ u₂ : Fin 4 → Fin 4), u₁ ≠ u₂ ∧
        (thm10Word 4 u₁).take 2 = (thm10Word 4 u₂).take 2)) ∧
    (∃ (w₁ w₂ : Fin 4 → Fin 4), w₁ ≠ w₂ ∧
      ((thm10Word 4 w₁).drop 1).take 5 = ((thm10Word 4 w₂).drop 1).take 5 ∧
      let swapped := (thm10Word 4 w₂).take 1 ++
        ((thm10Word 4 w₁).drop 1).take 5 ++ (thm10Word 4 w₂).drop 6
      (langL1 4 swapped ∧ langL2 4 swapped))
  -- `Definition 6` & `Theorem 13`: `TwoSidedIdeal` equivalence, inline `[AC75]` DFA PIT, and
  -- `ZMod 2` negative control.
  thm13_monomial_ideal_pit :
    (∀ {F : Type u} [Ring F] {n : Nat}
      (gens : List (List (Fin n))) (f : Nisan91NonCommABPCore.NCPoly F n),
      InMonomialIdeal gens f ↔ f ∈ TwoSidedIdeal.span (monomialGeneratorSet F gens)) ∧
    (∀ {n : Nat} (gens : List (List (Fin n))) (w : List (Fin n)),
      ((idealSubstringDFA gens).accepts w ↔ HasMonomialInfix gens w) ∧
      (acPrefixes gens).length ≤ 1 + (gens.map List.length).sum) ∧
    (∀ {F : Type u} [Field F] [DecidableEq F] {n d W : Nat}
      (gens : List (List (Fin n))) (P : HomogNCABP F n d W),
      (abpDFAFilterZeroTest (idealSubstringDFA gens) P false = true ↔
        InMonomialIdeal gens P.evalFormal) ∧
      (let S := 1 + (gens.map List.length).sum
       (abpIdealZeroTestCounted gens P).ops ≤
         6 * d * n * (W * S) ^ 3 + 2 * (W * S) ^ 2 + W * S + 1)) ∧
    (∀ {F : Type u} [Field F] [DecidableEq F] {n : Nat}
      (gens : List (List (Fin n))) (Fform : NonCommutativeFormulaAndABP.NCFormula F n),
      ncFormulaDFAFilterZeroTest (idealSubstringDFA gens) Fform false = true ↔
        InMonomialIdeal gens Fform.evalFormal) ∧
    (∀ {n : Nat} (gens : List (List (Fin n))) (C : NCCircuit ℚ n) (hmono : IsMonotoneCircuit C),
      let C' := circuitSplitDFA (idealSubstringDFA gens) C false
      IsMonotoneCircuit C' ∧
      C'.size ≤ 1 + 2 * C.size * (1 + (gens.map List.length).sum) ^ 3 +
        (1 + (gens.map List.length).sum) ∧
      (InMonomialIdeal gens C.evalOut ↔ circEvalPoint C' (fun _ : Fin n => (1 : ℚ)) = 0)) ∧
    (let Fform : NonCommutativeFormulaAndABP.NCFormula (ZMod 2) 2 :=
       .add (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)
     let gens : List (List (Fin 2)) := [[⟨0, by decide⟩, ⟨1, by decide⟩]]
     Fform.evalPoint (fun _ => 1) = 0 ∧ ¬ InMonomialIdeal gens Fform.evalFormal)
  -- `Theorem 15` & repaired `Corollary 2`: Commutative `Perm_n` ideal congruence, guarded ABP lower
  -- bound `2^n ≤ P.totalSize * (1 + r * n)`, and `P = 0` counterexample.
  thm15_cor2_perm_ideal :
    (∀ (F : Type u) [CommRing F] (n : Nat),
      NonCommutativeFormulaAndABP.NCFormula.size (permRowProdFormula F n) ≤
        3 * n * n + 3 * n + 1 ∧
      (commPermIdealGens n).length ≤ n * n * n ∧
      ncToMvPoly ((permRowProdFormula F n).evalFormal : Nisan91NonCommABPCore.NCPoly F (n * n)) -
        ncToMvPoly (ncPerm F n) ∈ commPermIdeal F n) ∧
    (∀ {F : Type u} [Field F] {n : Nat} (gens : List (List (Fin (n * n))))
      (P : NCABP F (n * n) n),
      ModMonomialIdealEq gens P.evalPoly (ncPerm F n) →
      (∀ σ : Equiv.Perm (Fin n), ¬ HasMonomialInfix gens (List.ofFn (permWord n σ))) →
      2 ^ n ≤ P.totalSize * (1 + gens.length * n) ∧
      2 ^ n ≤ (max P.totalSize (1 + gens.length * n)) ^ 2) ∧
    (∀ (n : Nat) (hn : 1 ≤ n),
      let P : NCABP ℚ (n * n) n :=
        { width := fun _ => 0
          init := fun x => Fin.elim0 x
          final := fun x => Fin.elim0 x
          edge := fun _ _ _ => 0 }
      let gens : List (List (Fin (n * n))) :=
        (List.finRange n).map fun c => [matVarIdx n ⟨0, hn⟩ c]
      P.totalSize = 0 ∧ ModMonomialIdealEq gens P.evalPoly (ncPerm ℚ n) ∧
        P.totalSize * (1 + gens.length * n) < 2 ^ n)
  -- `Theorems 16, 17, 19`: NFA quotienting vs intersection dichotomy over `ℚ` and `ZMod 2`
  -- negative controls.
  thm16_17_19_nfa_dichotomy :
    (∀ (F : Type u) [CommRing F] (n : Nat),
      Fintype.card (Fin n × Fin 3) = 3 * n ∧
      Fintype.card (Fin n × Fin 3) ≤ 3 * n ^ 3 + 1 ∧
      polyModNFA (permColRepeatNFA n)
        ((permRowProdFormula F n).evalFormal : Nisan91NonCommABPCore.NCPoly F (n * n)) =
          ncPerm F n) ∧
    (∀ {n s : Nat} (N : RS59NFA (Fin s) (Fin (n * n))) (P : NCABP ℚ (n * n) n),
      ncPerm ℚ n = polyDivNFA N P.evalPoly →
      (∀ k : Nat, (hk : k ≤ n) → n.choose k ≤ P.width ⟨k, Nat.lt_succ_of_le hk⟩ * s) ∧
      2 ^ n ≤ P.totalSize * s ∧ 2 ^ n ≤ (n + 1) * P.totalSize * s) ∧
    (∀ {s n d W : Nat} (N : RS59NFA (Fin s) (Fin n)) (P : HomogNCABP ℚ n d W),
      (nfaDivZeroTest N P = true ↔ polyDivNFA N P.evalFormal = 0) ∧
      (nfaDivZeroTestCounted N P).ops ≤ 6 * d * n * (W * s) ^ 3 + 2 * (W * s) ^ 2 + W * s + 1 ∧
      (BoolCirc.eval (nfaDivZeroTestNC2Circ N P) (nfaDivZeroTestNC2Input N P) 0 = true ↔
        polyDivNFA N P.evalFormal = 0)) ∧
    (∃ (P : HomogNCABP (ZMod 2) 1 1 1) (N : RS59NFA (Fin 2) (Fin 1)),
      polyDivNFA N P.evalFormal ≠ 0 ∧
      (homogABPHadamard P (nfaCountHomogABP (ZMod 2) N 1)).evalFormal = 0)

/-- Canonical inhabitant of `AJ09Package`, assembling every theorem of Arvind–Joglekar (`2009`)
from the core modules (placeholder-free, `0` Mathlib imports in this atlas). -/
theorem aj09_monomial_algebra_atlas.{u} : AJ09Package.{u} where
  thm1_circuit_split A C divMode :=
    ⟨circuitSplitDFA_evalOut A C divMode, circuitSplitDFA_size_le A C divMode⟩
  thm1_circuit_split_monotone A C divMode hmono :=
    circuitSplitDFA_monotone A C divMode hmono
  thm1_abp_split A P divMode := abpFilterDFA_evalFormal A P divMode
  thm1_ncabp_split A B divMode :=
    ⟨ncabpFilterDFA_evalPoly A B divMode, ncabpFilterDFA_totalSize A B divMode⟩
  cor1_dfa_pit :=
    ⟨fun A P => ⟨thm1_cor1_abp_pit_modDFA A P, thm1_cor1_abp_pit_divDFA A P⟩,
     fun A Fform => ⟨ncFormulaDFAFilterZeroTest_mod_iff A Fform,
       ncFormulaDFAFilterZeroTest_div_iff A Fform⟩⟩
  thm2_comm_split :=
    ⟨fun A hcomm C divMode => thm2_comm_circuit_split A hcomm C divMode,
     fun A hcomm P divMode => thm2_comm_abp_split A hcomm P divMode⟩
  lem2_hadamard :=
    ⟨fun A B => evalFormal_homogABPHadamard A B,
     fun A B k hk => ⟨evalPoly_ncabpHadamard A B, rank_nisanMat_ncabpHadamard_le A B k hk⟩,
     fun {F} _ {n} hn d hd C {W} B =>
       ⟨evalOut_circuitABPHadamard hn d hd C B, size_circuitABPHadamard hn d hd C B⟩⟩
  thm5_monomial_search :=
    ⟨fun P => ⟨fun _ hw => thm5_abp_monomial_search_some P hw, thm5_abp_monomial_search_none_iff P⟩,
     fun Fform => ⟨fun _ hw => ncFormulaMonomialSearch_some Fform hw,
       ncFormulaMonomialSearch_none_iff Fform⟩,
     fun n d => abpMonomialSearch_queries_le n d⟩
  thm8_nc2_zero_test :=
    ⟨fun P => ⟨thm8_abpIntZeroTestNC2Circ_sound P,
       thm8_abpIntZeroTestNC2Circ_depth_le P, thm8_abpIntZeroTestNC2Circ_size_le P⟩,
     fun P => thm8_abpRatZeroTestNC2Circ_sound P,
     thm8_zmod2_negative_control⟩
  prop2_monotone_acyclic_cfg :=
    ⟨fun C hmono => prop2_monotone_circuit_to_acyclic_cfg C hmono,
     fun G hacyc hsep => prop2_acyclic_cnf_to_monotone_circuit G hacyc hsep⟩
  thm10_monotone_hadamard_sep :=
    ⟨fun hn C hmono hsupp => thm10_monotone_hadamard_separation hn C hmono hsupp,
     thm10_n4_k2_single_nonterm_counterexample,
     thm10_n4_k5_larger_child_counterexample⟩
  thm13_monomial_ideal_pit :=
    ⟨fun gens f => inMonomialIdeal_iff_mem_twoSidedIdeal gens f,
     fun gens w => ⟨idealSubstringDFA_accepts_iff gens w, acPrefixes_length_le gens⟩,
     fun gens P => ⟨thm13_ncabp_ideal_zero_test_iff gens P, thm13_ncabp_ideal_opCount_le gens P⟩,
     fun gens Fform => thm13_formula_ideal_zero_test_iff gens Fform,
     fun gens C hmono => thm13_monotone_rat_ideal_zero_test_iff gens C hmono,
     thm13_zmod2_negative_control⟩
  thm15_cor2_perm_ideal :=
    ⟨fun F _ n => ⟨permRowProdFormula_size_le F n, commPermIdealGens_length_le n,
       thm15_comm_perm_mod_ideal F n⟩,
     fun gens P hmod hsurv =>
       ⟨cor2_monomial_ideal_perm_congr_lb gens P hmod hsurv,
        by
          have h := cor2_monomial_ideal_perm_congr_lb gens P hmod hsurv
          exact Nat.le_trans h (by rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))⟩,
     fun n hn => cor2_unguarded_congr_counterexample n hn⟩
  thm16_17_19_nfa_dichotomy :=
    ⟨fun F _ n => ⟨(permColRepeatNFA_card_states n).1, (permColRepeatNFA_card_states n).2,
       thm16_perm_eq_formula_mod_nfa F n⟩,
     fun N P hdiv => thm17_perm_nfa_div_abp_lb N P hdiv,
     fun N P => ⟨thm19_nfa_div_zero_test_iff N P, thm19_nfa_div_zero_test_opCount_le N P,
       thm19_nfa_div_zero_test_nc2_iff N P⟩,
     ⟨{ startVec := fun _ => 1, layerWeight := fun _ _ _ _ => 1, acceptVec := fun _ => 1 },
      { start := fun _ => true, step := fun q _ q' => decide (q = q'), accept := fun _ => true },
      thm19_zmod2_negative_control⟩⟩

/-- Finite kernel-decidable (`decide`) sanity checks exercising computable definitions across the
AJ09 atlas (`hasInfixAny`, `permColRepeatNFA`, `commPermIdealGens`, `nfaAcceptCount`, and
`thm10Word`). -/
theorem aj09_finite_kernel_checks :
    hasInfixAny ([[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨1, by decide⟩, ⟨1, by decide⟩]] :
        List (List (Fin 2))) [0, 0, 1, 0] = true ∧
      hasInfixAny ([[⟨0, by decide⟩, ⟨1, by decide⟩]] : List (List (Fin 2))) [1, 0, 0] = false ∧
      vCol 3 (matVarIdx 3 ⟨2, by decide⟩ ⟨1, by decide⟩) = ⟨1, by decide⟩ ∧
      nextRepeatCnt ⟨0, by decide⟩ true = ⟨1, by decide⟩ ∧
      nextRepeatCnt ⟨1, by decide⟩ true = ⟨2, by decide⟩ ∧
      (permColRepeatNFA 3).accept (⟨0, by decide⟩, ⟨2, by decide⟩) = true ∧
      (commPermIdealGens 3).length = 9 ∧
      (NonCommutativeFormulaAndABP.NCFormula.size (permRowProdFormula ℚ 3) ≤ 37) ∧
      nfaAcceptCount
          ({ start := fun _ => true
             step := fun q _ q' => decide (q = q')
             accept := fun _ => true } : RS59NFA (Fin 2) (Fin 1)) [0] = 2 ∧
      (thm10Word 2 (fun i : Fin 2 => i) = [0, 1, 1, 0, 0, 1]) := by
  decide

end PNP.AJ09MonomialAlgebraAtlas

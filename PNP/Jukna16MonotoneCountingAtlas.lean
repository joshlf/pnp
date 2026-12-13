/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MonotoneAlgebraicCore
import PNP.TropicalSemiringNonSubtractionCore
import PNP.JerrumSnirMonotoneSeparations
import PNP.AlonBoppanaSunflowerApproxCore
import PNP.NaturalProofsBarrier
import PNP.CH89EnumerativeCountingAndSharpPCore
import PNP.HeytingFPBinaryBridge
import PNP.PolyTimeTransducerBridge
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.Jukna16MonotoneCountingCore
import PNP.Jukna16IsolPerLowerBoundTheorem
import PNP.Jukna16TropicalSliceProp16Theorem

/-!
# Master Atlas: Jukna '16 Monotone Counting & Tropical Circuit Lower Bounds

This zero-direct-Mathlib master atlas integrates all three preceding Jukna '16 modules:

1. `PNP.Jukna16MonotoneCountingCore`: `{+, ×}` counting-circuit semantics (`C_{0/1}` / `NonIdemp`,
   support preservation `lemma5_counting_sup_eq`, `D(f) ≤ C_{0/1}(f) ≤ C(f)`, `T(f)`), `Claim 10`,
   `Claims 11–12`, balanced decomposition `Lemma 6`, and rank-product `Lemma 13`;
2. `PNP.Jukna16IsolPerLowerBoundTheorem`: repaired `[JUK16-E1]` `Isol'_m` factorization (`O(m^2)`),
   exhaustive `2 × 2` grid & Boolean-flattening rejection (`2 ≠ 4`), `Theorem 8` & `Corollary 1`
   (`2 ^ ((m + 2) / 3) ≤ C_{0/1}(Per_m)`), `Theorem 2` (`Per^*` & `lin(Isol'_m)`), `Theorem 3`
   (`Per_m + ∑ x_{ij}`), and repaired `[JUK16-E2]` `Corollary 2` partial design lower bound with
   finite `GF(5)` witnesses;
3. `PNP.Jukna16TropicalSliceProp16Theorem`: self-contained `[JUK16-0BB]` min-degree pruning slice
   `pruneMinDegTropCirc` over `{min, +}` anchored to `PNP.TropicalSemiring.TropCirc`, the
   exponential tropical lower bound `2 ^ ((m + 2) / 3) ≤ T(lin(Isol'_m))`, concrete `K_{2,2}` &
   `2x₀` controls, and `Proposition 16` separating `C_{0/1}` and `T`,

with clocked `Type 0` `WordProg` / `BMPolyTimeFn` / `InP` / `InBM_P` deciders, live monotone
algebraic, tropical, and sunflower lower bounds (`JerrumSnirMonotoneSeparations`,
`TropicalSemiringNonSubtractionCore`, `AlonBoppanaSunflowerApproxCore`), and all four classical
Peano-free complexity barriers, culminating in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Prior Literature

- **Primary literature:** Stasys Jukna, *Lower Bounds for Monotone Counting Circuits*, ECCC
  TR14-169 (`https://eccc.weizmann.ac.il/report/2014/169/`), arXiv:1502.01865
  (`https://arxiv.org/abs/1502.01865`), and *Discrete Applied Mathematics* **211** (2016),
  `doi:10.1016/j.dam.2016.04.024` (`§4.1`, `§4.2`, `Theorem 2`, `Theorem 3`, `Theorem 8`,
  `Corollary 1`, `Corollary 2`, `Proposition 16`).
- **Scope fence:** All lower bounds in this atlas apply unconditionally to monotone `{+, ×}` counting
  circuits, non-idempotent `{+, ×}` algebraic circuits, and subtraction-free `{min, +}` tropical
  circuits. Unrelativized `P` versus `NP`, `NP ⊈ P/poly`, and general classical `S¹₂` / `PA`
  circuit lower bounds remain completely open and neutral outside the single Peano-conditional
  grand capstone.
-/

set_option autoImplicit false

namespace PNP.Jukna16MonotoneCountingAtlas

open PNP.MonotoneAlgebraicCore
open PNP.JerrumSnirMonotoneSeparations (permMonomial matIdx)
open PNP.Jukna16MonotoneCountingCore
open PNP.Jukna16IsolPerLowerBoundTheorem
open PNP.Jukna16TropicalSliceProp16Theorem

/-! ## Section 1: Clocked `Type 0` Deciders (`WordProg` / `BMPolyTimeFn`) & Witness Receipts -/

/-- Extract bit `0` of a binary input word (defaulting to `false`). -/
def headBit0W : List Bool → Bool
  | [] => false
  | b :: _ => b

/-- Decode the first `4` bits of a binary word into a `2 × 2` Boolean matrix `Fin 4 → Bool`. -/
def wordToVec4 (x : List Bool) : Fin 4 → Bool
  | 0 => headBit0W x
  | 1 => headBit0W x.tail
  | 2 => headBit0W x.tail.tail
  | 3 => headBit0W x.tail.tail.tail

private theorem core_headBit0W_of
    {f : List Bool → List Bool}
    (hf : PNP.HeytingFPBinaryBridge.CorePolyTimeFn f) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [headBit0W (f x)]) := by
  refine (PNP.HeytingFPBinaryBridge.core_eq
    (PNP.HeytingFPBinaryBridge.core_comp PNP.HeytingFPBinaryBridge.core_headBit hf)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq ?_
  intro x
  cases f x with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem core_vec4_0 :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [wordToVec4 x 0]) :=
  core_headBit0W_of PNP.HeytingFPBinaryBridge.core_id

private theorem core_vec4_1 :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [wordToVec4 x 1]) :=
  core_headBit0W_of (PNP.HeytingFPBinaryBridge.core_tailW_of PNP.HeytingFPBinaryBridge.core_id)

private theorem core_vec4_2 :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [wordToVec4 x 2]) :=
  core_headBit0W_of (PNP.HeytingFPBinaryBridge.core_tailW_of
    (PNP.HeytingFPBinaryBridge.core_tailW_of PNP.HeytingFPBinaryBridge.core_id))

private theorem core_vec4_3 :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [wordToVec4 x 3]) :=
  core_headBit0W_of (PNP.HeytingFPBinaryBridge.core_tailW_of
    (PNP.HeytingFPBinaryBridge.core_tailW_of
      (PNP.HeytingFPBinaryBridge.core_tailW_of PNP.HeytingFPBinaryBridge.core_id)))

private theorem wordToVec4_eta (x : List Bool) :
    wordToVec4 x = ![wordToVec4 x 0, wordToVec4 x 1, wordToVec4 x 2, wordToVec4 x 3] := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- `Type 0` Boolean decider checking whether a `4`-bit `2 × 2` matrix prefix has every row
and every column non-zero (`evalBoolMono (isolPrimeExpr 2)`). -/
def isol2x2SupportBool (x : List Bool) : Bool :=
  ((wordToVec4 x 0 || wordToVec4 x 1) && (wordToVec4 x 2 || wordToVec4 x 3)) &&
    ((wordToVec4 x 0 || wordToVec4 x 2) && (wordToVec4 x 1 || wordToVec4 x 3))

/-- `Type 0` Boolean decider for the `2 × 2` permanent (`(x₀₀ ∧ x₁₁) ∨ (x₀₁ ∧ x₁₀)`). -/
def per2MatchBool (x : List Bool) : Bool :=
  (wordToVec4 x 0 && wordToVec4 x 3) || (wordToVec4 x 1 && wordToVec4 x 2)

/-- `Type 0` Boolean decider testing the exact `Isol'_2(x) = 4` Hamming-weight-`3` regime. -/
def isol2x2CountEq4Bool (x : List Bool) : Bool :=
  let v := wordToVec4 x
  (!v 0 && v 1 && v 2 && v 3) ||
    (v 0 && !v 1 && v 2 && v 3) ||
    (v 0 && v 1 && !v 2 && v 3) ||
    (v 0 && v 1 && v 2 && !v 3)

/-- `isol2x2SupportBool x` agrees identically with `evalBoolMono (isolPrimeExpr 2)` on the
decoded `4`-bit matrix `wordToVec4 x`. -/
theorem isol2x2SupportBool_eq_evalBoolMono (x : List Bool) :
    isol2x2SupportBool x = evalBoolMono (isolPrimeExpr 2) (wordToVec4 x) := by
  rw [wordToVec4_eta x]
  dsimp only [isol2x2SupportBool]
  cases wordToVec4 x 0 <;> cases wordToVec4 x 1 <;> cases wordToVec4 x 2 <;>
    cases wordToVec4 x 3 <;> decide

/-- `per2MatchBool x = true` holds iff at least one permutation monomial of `Per_2` accepts
the `4`-bit matrix `wordToVec4 x`. -/
theorem per2MatchBool_iff_perm_positive (x : List Bool) :
    per2MatchBool x = true ↔
      0 < (permSubsetPoly 2 Finset.univ).eval (boolToNatVec (wordToVec4 x)) := by
  dsimp only [per2MatchBool]
  constructor
  · intro h
    cases h03 : wordToVec4 x 0 && wordToVec4 x 3 with
    | true =>
        rw [Bool.and_eq_true] at h03
        obtain ⟨h0, h3⟩ := h03
        have hm : permMonomial (Equiv.refl (Fin 2)) ∈ (permSubsetPoly 2 Finset.univ).supp :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hev : (permMonomial (Equiv.refl (Fin 2))).eval (boolToNatVec (wordToVec4 x)) = 1 := by
          rw [monomial_eval_boolToNatVec, varSupport_permMonomial]
          refine ite_eq_left_iff.mpr fun hnot => False.elim <| hnot fun i hi => ?_
          have hpair : i = 0 ∨ i = 3 := by
            simp only [permSet, Finset.mem_image, Finset.mem_univ, true_and,
              Equiv.refl_apply, Fin.exists_fin_two, matIdx] at hi
            rcases hi with rfl | rfl <;> simp
          rcases hpair with rfl | rfl <;> simp [h0, h3]
        have hsingle : (permSubsetPoly 2 Finset.univ).coeff (permMonomial (Equiv.refl (Fin 2))) *
              (permMonomial (Equiv.refl (Fin 2))).eval (boolToNatVec (wordToVec4 x)) ≤
            (permSubsetPoly 2 Finset.univ).eval (boolToNatVec (wordToVec4 x)) :=
          Finset.single_le_sum (f := fun m : Monomial 4 =>
            (permSubsetPoly 2 Finset.univ).coeff m * m.eval (boolToNatVec (wordToVec4 x)))
            (fun _ _ => Nat.zero_le _) hm
        have h1eq : (permSubsetPoly 2 Finset.univ).coeff (permMonomial (Equiv.refl (Fin 2))) *
              (permMonomial (Equiv.refl (Fin 2))).eval (boolToNatVec (wordToVec4 x)) = 1 := by
          simp [permSubsetPoly, hev]
        omega
    | false =>
        have h12 : (wordToVec4 x 1 && wordToVec4 x 2) = true := by simpa [h03] using h
        rw [Bool.and_eq_true] at h12
        obtain ⟨h1, h2⟩ := h12
        have hm : permMonomial (Equiv.swap (0 : Fin 2) 1) ∈ (permSubsetPoly 2 Finset.univ).supp :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hev : (permMonomial (Equiv.swap (0 : Fin 2) 1)).eval
            (boolToNatVec (wordToVec4 x)) = 1 := by
          rw [monomial_eval_boolToNatVec, varSupport_permMonomial]
          refine ite_eq_left_iff.mpr fun hnot => False.elim <| hnot fun i hi => ?_
          have hpair : i = 1 ∨ i = 2 := by
            simp only [permSet, Finset.mem_image, Finset.mem_univ, true_and,
              Fin.exists_fin_two, Equiv.swap_apply_left, Equiv.swap_apply_right, matIdx] at hi
            rcases hi with rfl | rfl <;> simp
          rcases hpair with rfl | rfl <;> simp [h1, h2]
        have hsingle : (permSubsetPoly 2 Finset.univ).coeff (permMonomial (Equiv.swap (0 : Fin 2) 1)) *
              (permMonomial (Equiv.swap (0 : Fin 2) 1)).eval (boolToNatVec (wordToVec4 x)) ≤
            (permSubsetPoly 2 Finset.univ).eval (boolToNatVec (wordToVec4 x)) :=
          Finset.single_le_sum (f := fun m : Monomial 4 =>
            (permSubsetPoly 2 Finset.univ).coeff m * m.eval (boolToNatVec (wordToVec4 x)))
            (fun _ _ => Nat.zero_le _) hm
        have h1eq : (permSubsetPoly 2 Finset.univ).coeff (permMonomial (Equiv.swap (0 : Fin 2) 1)) *
              (permMonomial (Equiv.swap (0 : Fin 2) 1)).eval
                (boolToNatVec (wordToVec4 x)) = 1 := by
          simp [permSubsetPoly, hev]
        omega
  · intro hpos
    by_contra hfalse
    have h03 : (wordToVec4 x 0 && wordToVec4 x 3) = false :=
      Bool.eq_false_iff.mpr fun ht => hfalse (by simp [ht])
    have h12 : (wordToVec4 x 1 && wordToVec4 x 2) = false :=
      Bool.eq_false_iff.mpr fun ht => hfalse (by simp [ht])
    have hzero : (permSubsetPoly 2 Finset.univ).eval (boolToNatVec (wordToVec4 x)) = 0 := by
      unfold MonoFormalPoly.eval
      refine Finset.sum_eq_zero fun m hm => ?_
      simp only [permSubsetPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm
      obtain ⟨σ, rfl⟩ := hm
      have hev0 : (permMonomial σ).eval (boolToNatVec (wordToVec4 x)) = 0 := by
        rw [monomial_eval_boolToNatVec, varSupport_permMonomial]
        refine ite_eq_right_iff.mpr fun hall => False.elim ?_
        by_cases hs : σ 0 = 0
        · have hs1 : σ 1 = 1 := by
            have hne : (σ 1).1 ≠ 0 := fun h => by cases σ.injective ((Fin.ext h).trans hs.symm)
            have hlt := (σ 1).2
            exact Fin.ext (by omega)
          have h0m : (0 : Fin 4) ∈ permSet 2 σ :=
            Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [hs, matIdx]⟩
          have h3m : (3 : Fin 4) ∈ permSet 2 σ :=
            Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [hs1, matIdx]⟩
          have h0t := hall 0 h0m
          have h3t := hall 3 h3m
          rw [h0t, h3t] at h03
          cases h03
        · have hs0 : σ 0 = 1 := by
            have hne : (σ 0).1 ≠ 0 := fun h => hs (Fin.ext h)
            have hlt := (σ 0).2
            exact Fin.ext (by omega)
          have hs1 : σ 1 = 0 := by
            have hne : (σ 1).1 ≠ 1 := fun h => by cases σ.injective ((Fin.ext h).trans hs0.symm)
            have hlt := (σ 1).2
            exact Fin.ext (by omega)
          have h1m : (1 : Fin 4) ∈ permSet 2 σ :=
            Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [hs0, matIdx]⟩
          have h2m : (2 : Fin 4) ∈ permSet 2 σ :=
            Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp [hs1, matIdx]⟩
          have h1t := hall 1 h1m
          have h2t := hall 2 h2m
          rw [h1t, h2t] at h12
          cases h12
      rw [hev0, Nat.mul_zero]
    omega

/-- `isol2x2CountEq4Bool x = true` iff `evalMonotone (isolPrimeCirc 2) (boolToNatVec (wordToVec4 x)) = 4`. -/
theorem isol2x2CountEq4Bool_iff_eval_eq_four (x : List Bool) :
    isol2x2CountEq4Bool x = true ↔
      evalMonotone (isolPrimeCirc 2) (boolToNatVec (wordToVec4 x)) = 4 := by
  have hv := (isol2_2x2_grid_exact (wordToVec4 x)).2
  rw [hv]
  dsimp only [isol2x2CountEq4Bool]
  cases wordToVec4 x 0 <;> cases wordToVec4 x 1 <;> cases wordToVec4 x 2 <;>
    cases wordToVec4 x 3 <;> decide

private theorem in_p_and_bm_of_core
    (L : PNP.CH89EnumerativeCountingAndSharpPCore.Lang)
    (hc : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [L x])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [L x]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x]) ∧
      (∃ P : PNP.CH89EnumerativeCountingAndSharpPCore.WordProg, ∀ x, P.fn x = [L x]) ∧
      PNP.CH89EnumerativeCountingAndSharpPCore.InP L ∧
      PNP.SecondOrderBoundedArith.InBM_P L ∧
      PNP.ClockedAlternationCore.InBM_P L := by
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hc
  have hinp : PNP.CH89EnumerativeCountingAndSharpPCore.InP L :=
    (PNP.CH89EnumerativeCountingAndSharpPCore.inP_iff_corePolyTimeFn L).mpr hc
  exact ⟨hc, hbm, hinp, hinp,
    (PNP.CH89EnumerativeCountingAndSharpPCore.inP_iff_inBM_P L).mp hinp,
    (PNP.CH89EnumerativeCountingAndSharpPCore.inP_iff_clockedInBM_P L).mp hinp⟩

/-- Clocked `Type 0` polynomial-time certificate (`CorePolyTimeFn`, `BMPolyTimeFn`, `WordProg`,
`InP`, and `InBM_P`) for `isol2x2SupportBool`. -/
theorem isol2x2SupportBool_in_p_and_bm :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [isol2x2SupportBool x]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [isol2x2SupportBool x]) ∧
      (∃ P : PNP.CH89EnumerativeCountingAndSharpPCore.WordProg,
        ∀ x, P.fn x = [isol2x2SupportBool x]) ∧
      PNP.CH89EnumerativeCountingAndSharpPCore.InP isol2x2SupportBool ∧
      PNP.SecondOrderBoundedArith.InBM_P isol2x2SupportBool ∧
      PNP.ClockedAlternationCore.InBM_P isol2x2SupportBool := by
  apply in_p_and_bm_of_core isol2x2SupportBool
  exact PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_orBool core_vec4_0 core_vec4_1)
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_orBool core_vec4_2 core_vec4_3))
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_orBool core_vec4_0 core_vec4_2)
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_orBool core_vec4_1 core_vec4_3))

/-- Clocked `Type 0` polynomial-time certificate (`CorePolyTimeFn`, `BMPolyTimeFn`, `WordProg`,
`InP`, and `InBM_P`) for `per2MatchBool`. -/
theorem per2MatchBool_in_p_and_bm :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [per2MatchBool x]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [per2MatchBool x]) ∧
      (∃ P : PNP.CH89EnumerativeCountingAndSharpPCore.WordProg,
        ∀ x, P.fn x = [per2MatchBool x]) ∧
      PNP.CH89EnumerativeCountingAndSharpPCore.InP per2MatchBool ∧
      PNP.SecondOrderBoundedArith.InBM_P per2MatchBool ∧
      PNP.ClockedAlternationCore.InBM_P per2MatchBool := by
  apply in_p_and_bm_of_core per2MatchBool
  exact PNP.CH89EnumerativeCountingAndSharpPCore.core_orBool
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool core_vec4_0 core_vec4_3)
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool core_vec4_1 core_vec4_2)

/-- Clocked `Type 0` polynomial-time certificate (`CorePolyTimeFn`, `BMPolyTimeFn`, `WordProg`,
`InP`, and `InBM_P`) for `isol2x2CountEq4Bool`. -/
theorem isol2x2CountEq4Bool_in_p_and_bm :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun x => [isol2x2CountEq4Bool x]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [isol2x2CountEq4Bool x]) ∧
      (∃ P : PNP.CH89EnumerativeCountingAndSharpPCore.WordProg,
        ∀ x, P.fn x = [isol2x2CountEq4Bool x]) ∧
      PNP.CH89EnumerativeCountingAndSharpPCore.InP isol2x2CountEq4Bool ∧
      PNP.SecondOrderBoundedArith.InBM_P isol2x2CountEq4Bool ∧
      PNP.ClockedAlternationCore.InBM_P isol2x2CountEq4Bool := by
  apply in_p_and_bm_of_core isol2x2CountEq4Bool
  have hn0 := PNP.CH89EnumerativeCountingAndSharpPCore.core_notBool core_vec4_0
  have hn1 := PNP.CH89EnumerativeCountingAndSharpPCore.core_notBool core_vec4_1
  have hn2 := PNP.CH89EnumerativeCountingAndSharpPCore.core_notBool core_vec4_2
  have hn3 := PNP.CH89EnumerativeCountingAndSharpPCore.core_notBool core_vec4_3
  have c0 := PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool hn0 core_vec4_1)
      core_vec4_2) core_vec4_3
  have c1 := PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool core_vec4_0 hn1)
      core_vec4_2) core_vec4_3
  have c2 := PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool core_vec4_0 core_vec4_1)
      hn2) core_vec4_3
  have c3 := PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_andBool core_vec4_0 core_vec4_1)
      core_vec4_2) hn3
  exact PNP.CH89EnumerativeCountingAndSharpPCore.core_orBool
    (PNP.CH89EnumerativeCountingAndSharpPCore.core_orBool
      (PNP.CH89EnumerativeCountingAndSharpPCore.core_orBool c0 c1) c2) c3

/-- **Clocked `Type 0` Deciders & Constructive Kernel Witnesses Packet (`jukna16_type0_kernel_and_witness_receipts`):**
packages the three concrete `WordProg` / `BMPolyTimeFn` / `InBM_P` deciders together with `[JUK16-E1]`
`isol2_2x2_grid_exact` and `isol2_boolean_flattening_rejected`, `[JUK16-E2]` `gf5_partial_design_witnesses`,
and `[JUK16-0BB]` `k22_positive_minDeg_slice_witness` and `bad2x0_rejected_against_isol2`. -/
theorem jukna16_type0_kernel_and_witness_receipts :
    (type_of% @isol2x2SupportBool_eq_evalBoolMono) ∧
    (type_of% @per2MatchBool_iff_perm_positive) ∧
    (type_of% @isol2x2CountEq4Bool_iff_eval_eq_four) ∧
    (type_of% @isol2x2SupportBool_in_p_and_bm) ∧
    (type_of% @per2MatchBool_in_p_and_bm) ∧
    (type_of% @isol2x2CountEq4Bool_in_p_and_bm) ∧
    (type_of% @isol2_2x2_grid_exact) ∧
    (type_of% @isol2_boolean_flattening_rejected) ∧
    (type_of% @gf5_partial_design_witnesses) ∧
    (type_of% @k22_positive_minDeg_slice_witness) ∧
    (type_of% @bad2x0_rejected_against_isol2) :=
  ⟨@isol2x2SupportBool_eq_evalBoolMono,
   @per2MatchBool_iff_perm_positive,
   @isol2x2CountEq4Bool_iff_eval_eq_four,
   isol2x2SupportBool_in_p_and_bm,
   per2MatchBool_in_p_and_bm,
   isol2x2CountEq4Bool_in_p_and_bm,
   @isol2_2x2_grid_exact,
   isol2_boolean_flattening_rejected,
   gf5_partial_design_witnesses,
   k22_positive_minDeg_slice_witness,
   bad2x0_rejected_against_isol2⟩

/-! ## Section 2: Jukna '16 Monotone Counting Theorems, Live Bridges & Peano-Free Barrier Fence -/

/-- **Jukna '16 Monotone Counting & Tropical Lower-Bound Package (`jukna16_monotone_counting_core_package`):**
bundles `Claim 10`, `Lemma 5`, `Claims 11–12`, `Lemma 6`, `Lemma 13`, `Theorem 8`, `Corollary 1`,
`permSubsetPoly_univ_eq_permFamily`, `Theorem 3`, `[JUK16-E2]` `Corollary 2`, `Theorem 2` (`Per^*` &
`Isol'_m`), `[JUK16-0BB]` `jukna16_theorem2_isolPrime_tropical_lb`, and `Proposition 16`. -/
theorem jukna16_monotone_counting_core_package :
    (type_of% @claim10_intPoly_eq_on_grid) ∧
    (type_of% @claim10_monoPoly_eq_on_grid) ∧
    (type_of% @lemma5_counts_iff_linPoly_eq) ∧
    (type_of% @lemma5_counting_sup_eq) ∧
    (type_of% @lemma5_deciding_iff_minSets_eq) ∧
    (type_of% @decidingComplexity_le_countingComplexity) ∧
    (type_of% @countingComplexity_le_computingComplexity) ∧
    (type_of% @claim11_subadditive_tree_weighting) ∧
    (type_of% @claim12_gate_factorization) ∧
    (type_of% @lemma6_balanced_decomposition) ∧
    (type_of% @lemma6_counting_decomposition) ∧
    (type_of% @lemma13_setJoin_card_le) ∧
    (type_of% @jukna16_theorem8) ∧
    (type_of% @jukna16_cor1_perm_subset) ∧
    (type_of% @jukna16_cor1_per_exp_lb) ∧
    (type_of% @permSubsetPoly_univ_eq_permFamily) ∧
    (type_of% @jukna16_theorem3_per_plus_sum) ∧
    (type_of% @jukna16_cor2_partial_design) ∧
    (type_of% @jukna16_theorem2_perStar) ∧
    (type_of% @jukna16_theorem2_isolPrime) ∧
    (type_of% @jukna16_theorem2_isolPrime_tropical_lb) ∧
    (type_of% @jukna16_prop16_tropical_vs_counting_incomparable) :=
  ⟨@claim10_intPoly_eq_on_grid,
   @claim10_monoPoly_eq_on_grid,
   @lemma5_counts_iff_linPoly_eq,
   @lemma5_counting_sup_eq,
   @lemma5_deciding_iff_minSets_eq,
   @decidingComplexity_le_countingComplexity,
   @countingComplexity_le_computingComplexity,
   @claim11_subadditive_tree_weighting,
   @claim12_gate_factorization,
   @lemma6_balanced_decomposition,
   @lemma6_counting_decomposition,
   @lemma13_setJoin_card_le,
   @jukna16_theorem8,
   @jukna16_cor1_perm_subset,
   @jukna16_cor1_per_exp_lb,
   @permSubsetPoly_univ_eq_permFamily,
   @jukna16_theorem3_per_plus_sum,
   @jukna16_cor2_partial_design,
   @jukna16_theorem2_perStar,
   @jukna16_theorem2_isolPrime,
   @jukna16_theorem2_isolPrime_tropical_lb,
   jukna16_prop16_tropical_vs_counting_incomparable⟩

/-- **Live Monotone, Tropical & Sunflower Lower-Bound Bridges (`jukna16_algebraic_sunflower_tropical_bridges`):**
connects Jukna '16 monotone counting and tropical circuit lower bounds directly to:
1. `PNP.JerrumSnirMonotoneSeparations` (`mVP ⊊ mVNP`, `mVP ⊊ VP`, and Boolean/algebraic synthesis);
2. `PNP.TropicalSemiring.tropical_vs_ring_subtraction_contrast`;
3. `PNP.AlonBoppanaSunflowerApproxCore` (`alon_boppana_clique_coloring_monotone_lb` and
   `alon_boppana_superpoly_clique_coloring_lb`). -/
theorem jukna16_algebraic_sunflower_tropical_bridges :
    (type_of% @PNP.JerrumSnirMonotoneSeparations.mvp_strict_subset_mvnp) ∧
    (type_of% @PNP.JerrumSnirMonotoneSeparations.mvp_strict_subset_vp) ∧
    (type_of% @PNP.JerrumSnirMonotoneSeparations.monotone_vs_general_boolean_and_algebraic_synthesis) ∧
    (type_of% @PNP.TropicalSemiring.tropical_vs_ring_subtraction_contrast) ∧
    (type_of% @PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_clique_coloring_monotone_lb) ∧
    (type_of% @PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_superpoly_clique_coloring_lb) :=
  ⟨PNP.JerrumSnirMonotoneSeparations.mvp_strict_subset_mvnp,
   PNP.JerrumSnirMonotoneSeparations.mvp_strict_subset_vp,
   PNP.JerrumSnirMonotoneSeparations.monotone_vs_general_boolean_and_algebraic_synthesis,
   @PNP.TropicalSemiring.tropical_vs_ring_subtraction_contrast,
   @PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_clique_coloring_monotone_lb,
   @PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_superpoly_clique_coloring_lb⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`jukna16_peano_free_barriers_fence`):**
fences all Jukna '16 monotone lower bounds against the four live classical `P` vs. `NP` and
bounded-arithmetic barriers without assuming `[FFL.Entailment.Consistent Peano]`:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` and
   `firstHardTable_useful_yet_anti_large`;
3. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant` and
   `vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`;
4. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
   `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence` /
   `uniform_refuters_unconditional_is12_peano_free_atlas`. -/
theorem jukna16_peano_free_barriers_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas⟩

/-! ## Section 3: Master Peano-Free Atlas & Isolated Peano-Conditional Grand Capstone -/

/-- **Unified Peano-Free Jukna '16 Monotone Counting & Tropical Master Atlas
(`jukna16_peano_free_master_atlas`):**
unites the clocked `Type 0` kernel deciders and finite witnesses (`Section 1`), the full Jukna '16
counting/tropical theorem suite, the live monotone/tropical/sunflower bridges, and the Peano-free
four-barrier fence (`Section 2`). -/
theorem jukna16_peano_free_master_atlas :
    (type_of% @jukna16_type0_kernel_and_witness_receipts) ∧
    (type_of% @jukna16_monotone_counting_core_package) ∧
    (type_of% @jukna16_algebraic_sunflower_tropical_bridges) ∧
    (type_of% @jukna16_peano_free_barriers_fence) :=
  ⟨jukna16_type0_kernel_and_witness_receipts,
   jukna16_monotone_counting_core_package,
   jukna16_algebraic_sunflower_tropical_bridges,
   jukna16_peano_free_barriers_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`jukna16_peano_free_master_atlas` with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
`NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat`, and
`UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone`, keeping
unrelativized `P` versus `NP` and general `S¹₂` / `PA` circuit lower bounds completely open and
neutral. -/
theorem jukna16_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @jukna16_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone) :=
  ⟨jukna16_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone⟩

end PNP.Jukna16MonotoneCountingAtlas

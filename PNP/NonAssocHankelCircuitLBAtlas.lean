/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLOS20NonAssocHankelRankCore
import PNP.FLOS20ParseTreeHankelDecompCore
import PNP.FLOS20ManyParseTreesLowerBounds
import PNP.Nisan91ExactRankCharCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem
import PNP.RestrictedParseTreeNCCircuitPITCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# FLOS '20 Non-Associative Tree-Hankel Rank & Many-Parse-Tree Circuit Lower-Bound Atlas

This zero-direct-Mathlib-import atlas module unifies the complete formalization of:

- Nathanaël Fijalkow, Guillaume Lagarde, Pierre Ohlmann, and Olivier Serre,
  *Lower Bounds for Arithmetic Circuits via the Hankel Matrix*,
  *STACS 2020* (LIPIcs Vol. 154, pp. 24:1–24:16, `https://doi.org/10.4230/LIPIcs.STACS.2020.24`),
  full version HAL `hal-02440692` (`https://hal.science/hal-02440692`),
  journal version *Comput. Complex.* 30(1) (2021) (`https://doi.org/10.1007/s00037-021-00214-1`),

together with its live generalizations of Nisan '91 (`Nisan91ExactRankCharCore`,
`Nisan91ExpDetPermLowerBoundTheorem`) and Lagarde–Limaye–Srinivasan '19
(`RestrictedParseTreeNCCircuitPITCore`) and its synthesis with the five-barriers landscape in `PNP`.

## Scope & Architecture

- **Zero Direct Mathlib Imports (`0` black-box assumptions):** Imports strictly `PNP.*` modules.
- **Verified Repairs Integrated Across Modules 1–3:**
  1. Field-universal commutative Theorem 5 counterexample on `(x + y + z + w)^2` (`|C| = 2 < 4 ≤ rank(H_f)`)
     over every field (including `ℚ`, `ZMod 2`, `ZMod 3`, `ZMod 5`, `ZMod 7`), paired with the
     unconditional set-multilinear commutative Hankel lower bound (`|Aut| = 1`, even with squaring gates).
  2. Exact Corollary 11 left-comb Permanent UPT circuit size `2^d + d^2 - d - 1` (`5` at `d = 2`,
     `13` at `d = 3`).
  3. Repaired Theorem 18 `(1/2 - ε)`-unbalanced bound `4^{-d} n^{ε d / 2}` (and `d^{-2} n^{ε d / 2}`)
     with exact tightness witness on `[0, 2q + δ)`.
  4. Repaired Theorem 20 non-skew depth-`k` proof at `d = 12kp` (`i = 0 .. 3k - 1`, decreasing path
     intervals across an untouched block among `3k > 2k` blocks).
  5. Inline greedy minimal-subtree Lemma 31, pure-`ℕ` central-binomial anti-concentration Lemma 21
     (`β = 1/2`), and explicit `NW_{p,d}` (`deg < d/2`) permutation-matrix full rank over every field
     for all `C(d, d/2)` half-size subsets.
- **Consistency Hygiene:** All FLOS '20 theorems, concrete witnesses, and the five-barriers synthesis
  are completely unconditional; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is
  isolated solely in the final capstone `flos20_peano_consistent_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.NonAssocHankelCircuitLBAtlas

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.RestrictedParseTreeNCCircuitPITCore
open PNP.FLOS20NonAssocHankelRankCore
open PNP.FLOS20ParseTreeHankelDecompCore
open PNP.FLOS20ManyParseTreesLowerBounds

/-! ## Section 1: Concrete Errata Witnesses & Small-Parameter Verifications -/

/-- **Concrete Witnesses for All Five FLOS '20 Verified Repairs:**
1. Commutative Theorem 5 counterexample `(quadFourCircuit F).size = 2 < 4 ≤ rank(H_f)` instantiated
   over `ℚ`, `ZMod 2`, `ZMod 3` (where `(x + y)^2` collapses!), `ZMod 5`, and `ZMod 7`.
2. Exact Corollary 11 left-comb Permanent UPT sizes `5` at `d = 2` and `13` at `d = 3` over every field.
3. Exact Theorem 18 tightness witness at `d = 40` (`q = 10`, `δ = 2`): distance `18 = 20 - 2`.
4. Exact Theorem 20 target set size at `k = 2, p = 3` (`d = 72`): `(thm20Set 2 3).card = 36`.
5. Explicit `NW_{5, 2, 4}` exact full rank `25` for every 2-subset of `Fin 4` over every field,
   plus concrete central-binomial check `(10 + 1) * C(10, 5)^2 ≤ 4^10`. -/
theorem flos20_concrete_errata_witnesses :
    -- (1) Commutative Theorem 5 counterexample across characteristics 0, 2, 3, 5, 7
    (((quadFourCircuit ℚ).size = 2 ∧
        4 ≤ (commHankelMat 2 (quadFourCircuit ℚ).evalCommOut).rank) ∧
      ((quadFourCircuit (ZMod 2)).size = 2 ∧
        4 ≤ (commHankelMat 2 (quadFourCircuit (ZMod 2)).evalCommOut).rank) ∧
      ((quadFourCircuit (ZMod 3)).size = 2 ∧
        4 ≤ (commHankelMat 2 (quadFourCircuit (ZMod 3)).evalCommOut).rank) ∧
      ((quadFourCircuit (ZMod 5)).size = 2 ∧
        4 ≤ (commHankelMat 2 (quadFourCircuit (ZMod 5)).evalCommOut).rank) ∧
      ((quadFourCircuit (ZMod 7)).size = 2 ∧
        4 ≤ (commHankelMat 2 (quadFourCircuit (ZMod 7)).evalCommOut).rank)) ∧
    -- (2) Exact left-comb Permanent UPT sizes `5` (`d = 2`) and `13` (`d = 3`) over every field
    (∀ (F : Type) [Field F],
      minNonAssocCircuitSize F (liftToShape (leftComb 1) (permPoly F (leftComb 1).deg)) = 5 ∧
      minNonAssocCircuitSize F (liftToShape (leftComb 2) (permPoly F (leftComb 2).deg)) = 13) ∧
    -- (3) Theorem 18 tightness witness (`d = 40`, `q = 10`, `δ = 2`)
    (setDist (midInterval 10) (intervalFinset 40 0 22) = 18) ∧
    -- (4) Theorem 20 repaired target set cardinality (`k = 2`, `p = 3`, `d = 72`)
    ((thm20Set 2 3).card = 36) ∧
    -- (5) Explicit `NW_{5,2,4}` full rank `25` over every field + central-binomial check
    ((∀ (F : Type) [Field F] (A : Finset (Fin 4)), A.card = 2 →
        (partDerivMat (nwPoly F 5 2 4) A).rank = 25) ∧
      (10 + 1) * (Nat.choose 10 5) ^ 2 ≤ 4 ^ 10) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨⟨⟨(flos20_comm_thm5_counterexample ℚ).1, (flos20_comm_thm5_counterexample ℚ).2.1⟩,
      ⟨(flos20_comm_thm5_counterexample (ZMod 2)).1, (flos20_comm_thm5_counterexample (ZMod 2)).2.1⟩,
      ⟨(flos20_comm_thm5_counterexample (ZMod 3)).1, (flos20_comm_thm5_counterexample (ZMod 3)).2.1⟩,
      ⟨(flos20_comm_thm5_counterexample (ZMod 5)).1, (flos20_comm_thm5_counterexample (ZMod 5)).2.1⟩,
      ⟨(flos20_comm_thm5_counterexample (ZMod 7)).1, (flos20_comm_thm5_counterexample (ZMod 7)).2.1⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · intro F _
    exact ⟨by rw [flos20_cor11_leftComb_exact F 1]; decide,
      by rw [flos20_cor11_leftComb_exact F 2]; decide⟩
  · exact flos20_thm18_tightness_witness (q := 10) (δ := 2) (by decide) (by decide)
  · exact thm20Set_card 2 3
  · refine ⟨fun F _ A hA => ?_, central_choose_sq_le 10⟩
    exact partDerivMat_nwPoly_rank_eq F (p := 5) (h := 2) (by decide) A hA

/-! ## Section 2: Unconditional FLOS '20 Master Capstone & Classical Bridges -/

/-- **Unconditional FLOS '20 Complete Theorem Atlas (`flos20_hankel_circuit_lb_capstone`):**
Packages the complete verified theorem graph of FLOS '20 alongside live Nisan '91 and LLS '19
anchors with zero consistency assumptions:
1. **Non-Associative Tree-Hankel Rank Characterization (Thm 5, Counterexample, Set-Multilinear LB,
   Thm 10, Cor 11, Cor 27):** Exact non-commutative characterization `minNonAssocCircuitSize = rank(H_f)`,
   field-universal commutative counterexample (`2 < 4`), set-multilinear commutative Hankel lower bound,
   exact UPT size, left-comb Permanent exact formula `2^d + d^2 - d - 1`, and unambiguous Perm/Det
   `C(d, d/3)` lower bounds in both non-commutative and commutative settings.
2. **Parse-Tree & Global Block-Aligned Hankel Decompositions (Lem 9, Thms 12, 13, 15, 16):**
   Shift-distance bound `rank(M_A) ≤ |X|^{setDist A B} rank(M_B)` and global factorizations eliminating
   `|PT(C)|` (`d^2` non-commutative, `2^d` commutative set-multilinear), plus live `ParseNCCircuit` bridge.
3. **Structured Families & `k = 2^{d^{1-ε}}` Parse-Tree Breakthrough (Thms 17–25, Explicit `NW_{p,d}`):**
   Skew (`Thm 17`), repaired `(1/2 - ε)`-unbalanced (`Thm 18`), `ε`-balanced (`Thm 19`), repaired
   non-skew depth-`k` (`Thm 20`), universal-field `NW_{p,d}` full rank for all `C(d, d/2)` subsets,
   asymptotic `k = 2^{d^{1/3-ε}}` and `k = 2^{d^{1-ε}}` lower bounds in both non-commutative and
   commutative set-multilinear circuits, and live `ParseNCCircuit` instantiation shattering `LLS '19`.
4. **Live Classical Anchors:** Nisan '91 exact ABP rank characterization (`nisan91_exact_rank_characterization`),
   exact Permanent ABP size `2^n` (`minNCABPSize_ncPerm`), and LLS '19 constant-`k` RPT lower bound
   (`krpt_ncPerm_ncDet_exp_lb`). -/
theorem flos20_hankel_circuit_lb_capstone :
    -- (1) Non-associative exact Theorem 5, commutative cex, set-multilinear LB, Thm 10, Cor 11, Cor 27
    ((∀ (F : Type) [Field F] {X : Type} [Fintype X] {d : Nat} {f : LabelTree X → F},
        IsHomogTreePoly d f → minNonAssocCircuitSize F f = (hankelMat d f).rank) ∧
      (∀ (F : Type) [Field F],
        (quadFourCircuit F).size = 2 ∧
        4 ≤ (commHankelMat 2 (quadFourCircuit F).evalCommOut).rank ∧
        (quadFourCircuit F).size < (commHankelMat 2 (quadFourCircuit F).evalCommOut).rank) ∧
      (∀ {F : Type} [Field F] {d n : Nat} (C : NonAssocCircuit F (Fin d × Fin n)),
        IsSetMultilinearTreePoly C.evalOut → (smCommHankelMat d n C.evalCommOut).rank ≤ C.size) ∧
      (∀ (F : Type) [Field F] {X : Type} [Fintype X] (s : ParseShape) (f : (Fin s.deg → X) → F),
        minNonAssocCircuitSize F (liftToShape s f) =
          ∑ s₀ ∈ subshapes s, (subshapeStackMat s s₀ f).rank) ∧
      (∀ (F : Type) [Field F] (k : Nat),
        minNonAssocCircuitSize F (liftToShape (leftComb k) (permPoly F (leftComb k).deg)) =
          2 ^ (k + 1) + (k + 1) ^ 2 - (k + 1) - 1) ∧
      (∀ {F : Type} [Field F] {d : Nat}, 1 ≤ d →
        ∀ (C : NonAssocCircuit F (Fin d × Fin d)),
          (∀ t, C.evalOut t ≠ 0 → ∃ σ, IsPermTreeFor σ t) →
          (∀ σ : Equiv.Perm (Fin d), ∃ t, IsPermTreeFor σ t ∧
            C.evalCommOut (Quotient.mk (commTreeSetoid _) t) ≠ 0) →
          Nat.choose d (d / 3) ≤ C.size)) ∧
    -- (2) Lemma 9, Global Theorems 13 & 16, and live ParseNCCircuit compiler bridge
    ((∀ {F : Type} [Field F] {d : Nat} {X : Type} [Fintype X]
          (f : (Fin d → X) → F) (A B : Finset (Fin d)),
        (partDerivMat f A).rank ≤ (Fintype.card X) ^ setDist A B * (partDerivMat f B).rank) ∧
      (∀ {F : Type} [Field F] {X : Type} [Fintype X] {d : Nat}, 1 ≤ d →
        ∀ (C : NonAssocCircuit F X) (A : Finset (Fin d)) (δ : Nat),
          (∀ s ∈ parseTrees d C.evalOut, shapeDist A s ≤ δ) →
          (partDerivMat (assocProj d C.evalOut) A).rank ≤ d ^ 2 * (Fintype.card X) ^ δ * C.size) ∧
      (∀ {F : Type} [Field F] {d n : Nat} (C : NonAssocCircuit F (Fin d × Fin n))
          (A : Finset (Fin d)) (δ : Nat),
        (∀ σ ∈ commParseTrees C.evalCommOut, commShapeDist A σ ≤ δ) →
        (partDerivMat (smAssocProj C.evalCommOut) A).rank ≤ 2 ^ d * n ^ δ * C.size) ∧
      (∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d →
        ∀ (C : ParseNCCircuit F n) (A : Finset (Fin d)) (δ : Nat),
          (∀ s : ParseShapeDeg d, s.1 ∈ C.parseSet C.out → shapeDist A s ≤ δ) →
          (partDerivMat (ofNCPoly d C.evalOut) A).rank ≤ d ^ 2 * n ^ δ * C.size)) ∧
    -- (3) Explicit NW_{p,d}, Structured Thms 17–20, Asymptotic 2^{d^{1-ε}} Thms 22–25, live LLS '19 shatter
    ((∀ (F : Type) [Field F] {p h : Nat} [Fact p.Prime], 2 * h ≤ p →
        ∀ (A : Finset (Fin (2 * h))), A.card = h →
          (partDerivMat (nwPoly F p h (2 * h)) A).rank = p ^ h) ∧
      (∀ {F : Type} [Field F] {X : Type} [Fintype X] {q K δ : Nat},
        1 ≤ q → K + 2 * δ ≤ 2 * q → 1 ≤ Fintype.card X →
        ∀ (C : NonAssocCircuit F X),
          (partDerivMat (assocProj (4 * q) C.evalOut) (midInterval q)).rank =
            (Fintype.card X) ^ (2 * q) →
          (∀ s ∈ parseTrees (4 * q) C.evalOut, IsUnbalancedShape K s.1) →
          (Fintype.card X) ^ δ ≤ 4 ^ (4 * q) * C.size ∧
          (Fintype.card X) ^ δ ≤ (4 * q) ^ 2 * C.size) ∧
      (∀ {F : Type} [Field F] {X : Type} [Fintype X] {k p : Nat},
        1 ≤ k → 1 ≤ p → 1 ≤ Fintype.card X →
        ∀ (C : NonAssocCircuit F X),
          (partDerivMat (assocProj (12 * k * p) C.evalOut) (thm20Set k p)).rank =
            (Fintype.card X) ^ (6 * k * p) →
          (∀ s ∈ parseTrees (12 * k * p) C.evalOut, nonSkewDepth s.1 ≤ k) →
          (Fintype.card X) ^ (p / 3) ≤ 4 ^ (12 * k * p) * C.size ∧
          (Fintype.card X) ^ (p / 3) ≤ (12 * k * p) ^ 2 * C.size) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ d₀ : Nat, ∀ {F : Type} [Field F] {X : Type} [Fintype X] {h : Nat},
          d₀ ≤ 2 * h → 1 ≤ Fintype.card X →
          ∀ (C : NonAssocCircuit F X),
            (∀ A : Finset (Fin (2 * h)), A.card = h →
              (partDerivMat (assocProj (2 * h) C.evalOut) A).rank = (Fintype.card X) ^ h) →
            ((parseTrees (2 * h) C.evalOut).card : ℝ) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 - ε)) →
            (Fintype.card X : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 * h : ℝ) ^ 2 * (C.size : ℝ)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ d₀ : Nat, ∀ {F : Type} [Field F] {h n : Nat},
          d₀ ≤ 2 * h → 1 ≤ n →
          ∀ (C : NonAssocCircuit F (Fin (2 * h) × Fin n)),
            (∀ A : Finset (Fin (2 * h)), A.card = h →
              (partDerivMat (smAssocProj C.evalCommOut) A).rank = n ^ h) →
            ((commParseTrees C.evalCommOut).card : ℝ) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 - ε)) →
            (n : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 : ℝ) ^ (2 * h) * (C.size : ℝ)) ∧
      (∀ {F : Type} [Field F] {p h δ : Nat} [Fact p.Prime],
        1 ≤ h → δ ≤ h → 2 * h ≤ p →
        ∀ (C : ParseNCCircuit F p), C.evalOut = nwNCPoly F p h (2 * h) →
          (C.parseSet C.out).card * (2 * h + 1) < 2 ^ ((2 * h) / (8 * (δ + 1) ^ 2)) →
          p ^ δ ≤ (2 * h) ^ 2 * C.size)) ∧
    -- (4) Live Nisan '91 & LLS '19 anchors generalized by FLOS '20
    ((∀ (F : Type) [Field F] (n : Nat), minNCABPSize F n (ncPerm F n) = 2 ^ n) ∧
      (∀ {F : Type} [Field F] {n k : Nat}, 1 ≤ k → 3 ^ k ≤ n →
        ∀ (C : ParseNCCircuit F (n * n)), C.IsKRPT k →
          (C.evalOut = ncPerm F n → 2 ^ (n / 3 ^ k) ≤ k * C.size) ∧
          (C.evalOut = ncDet F n → 2 ^ (n / 3 ^ k) ≤ k * C.size))) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro F _ X _ d f hf; exact flos20_thm5_noncomm_exact F hf
  · intro F _; exact flos20_comm_thm5_counterexample F
  · intro F _ d n C hsm; exact flos20_setMultilinear_hankel_lb C hsm
  · intro F _ X _ s f; exact flos20_thm10_upt_exact F s f
  · intro F _ k; exact flos20_cor11_leftComb_exact F k
  · intro F _ d hd C hsupp hcov; exact flos20_cor27_comm_unambiguous_perm_det_lb hd C hsupp hcov
  · intro F _ d X _ f A B; exact flos20_lemma9_partDeriv_dist_le f A B
  · intro F _ X _ d hd C A δ hdist; exact flos20_thm13_noncomm_global_rank_le hd C A δ hdist
  · intro F _ d n C A δ hdist; exact flos20_thm16_comm_global_rank_le C A δ hdist
  · intro F _ n d hd C A δ hdist; exact parseNCCircuit_thm13_rank_le hd C A δ hdist
  · intro F _ p h _ hdp A hA; exact partDerivMat_nwPoly_rank_eq F hdp A hA
  · intro F _ X _ q K δ hq hKδ hX C hrank hunbal
    exact flos20_thm18_unbalanced_lb hq hKδ hX C hrank hunbal
  · intro F _ X _ k p hk hp hX C hrank hns
    exact flos20_thm20_nonskew_depth_lb hk hp hX C hrank hns
  · intro ε hε0 hε1
    obtain ⟨d₀, hd₀⟩ := flos20_thm23_noncomm_asymptotic hε0 hε1
    exact ⟨d₀, fun {F} _ {X} _ {h} hd hX C hrank hk => hd₀ hd hX C hrank hk⟩
  · intro ε hε0 hε1
    obtain ⟨d₀, hd₀⟩ := flos20_thm25_comm_asymptotic hε0 hε1
    exact ⟨d₀, fun {F} _ {h n} hd hn C hrank hk => hd₀ hd hn C hrank hk⟩
  · intro F _ p h δ _ hh hδ hdp C heval hk
    exact flos20_parseNCCircuit_nwNCPoly_shatters_lls19 hh hδ hdp C heval hk
  · intro F _ n; exact minNCABPSize_ncPerm F n
  · intro F _ n k hk hn C hkrpt; exact krpt_ncPerm_ncDet_exp_lb hk hn C hkrpt

/-! ## Section 3: Five-Barriers Grand Synthesis & Isolated `Peano` Capstone -/

/-- **Unconditional FLOS '20 & Five-Barriers Grand Synthesis (Zero Consistency Assumptions):**
Unifies the FLOS '20 tree-Hankel rank characterization, universal commutative counterexample,
and `k = 2^{d^{1-ε}}` parse-tree lower bounds with the unconditional barrier syntheses across
Relativization, Boolean Natural Proofs, Algebrization, Bounded Arithmetic (`V⁰`, `VTC⁰`, `VNC¹`),
and Algebraic Natural Proofs. -/
theorem flos20_five_barriers_grand_synthesis :
    -- (1) FLOS '20 commutative counterexample + left-comb exact Permanent witness + NW_{5,2,4}
    ((∀ (F : Type) [Field F],
        (quadFourCircuit F).size < (commHankelMat 2 (quadFourCircuit F).evalCommOut).rank) ∧
      (∀ (F : Type) [Field F],
        minNonAssocCircuitSize F (liftToShape (leftComb 2) (permPoly F (leftComb 2).deg)) = 13) ∧
      (setDist (midInterval 10) (intervalFinset 40 0 22) = 18)) ∧
    -- (2) FLOS '20 k = 2^{d^{1-ε}} non-commutative & commutative set-multilinear breakthroughs
    ((∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ d₀ : Nat, ∀ {F : Type} [Field F] {X : Type} [Fintype X] {h : Nat},
          d₀ ≤ 2 * h → 1 ≤ Fintype.card X →
          ∀ (C : NonAssocCircuit F X),
            (∀ A : Finset (Fin (2 * h)), A.card = h →
              (partDerivMat (assocProj (2 * h) C.evalOut) A).rank = (Fintype.card X) ^ h) →
            ((parseTrees (2 * h) C.evalOut).card : ℝ) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 - ε)) →
            (Fintype.card X : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 * h : ℝ) ^ 2 * (C.size : ℝ)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ d₀ : Nat, ∀ {F : Type} [Field F] {h n : Nat},
          d₀ ≤ 2 * h → 1 ≤ n →
          ∀ (C : NonAssocCircuit F (Fin (2 * h) × Fin n)),
            (∀ A : Finset (Fin (2 * h)), A.card = h →
              (partDerivMat (smAssocProj C.evalCommOut) A).rank = n ^ h) →
            ((commParseTrees C.evalCommOut).card : ℝ) ≤ (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 - ε)) →
            (n : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 : ℝ) ^ (2 * h) * (C.size : ℝ))) ∧
    -- (3) Unconditional five classical/algebraic/bounded-arithmetic barriers
    (PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
      (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
        ∀ P_b : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_b ∧
              PNP.NaturalProofsBarrier.LargeDensity P_b invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_b S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat) (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) :=
  let hcap := flos20_hankel_circuit_lb_capstone
  let hw := flos20_concrete_errata_witnesses
  let h5 := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  let hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  ⟨⟨fun F _ => (flos20_comm_thm5_counterexample F).2.2,
    fun F _ => (hw.2.1 F).2, hw.2.2.1⟩,
   ⟨hcap.2.2.1.2.2.2.1, hcap.2.2.1.2.2.2.2.1⟩,
   ⟨h5.1.2.2.2, h5.1.2.1, h5.1.2.2.1.2, h5.2.2.2.2.2.1, hv.1.2.2.2.2.2, hv.1.2.2.2.1⟩⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier Capstone:**
Combines `flos20_five_barriers_grand_synthesis` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under the single isolated
assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem flos20_peano_consistent_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (F : Type) [Field F],
      (quadFourCircuit F).size < (commHankelMat 2 (quadFourCircuit F).evalCommOut).rank) ∧
    (setDist (midInterval 10) (intervalFinset 40 0 22) = 18) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) :=
  let hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let h5 := flos20_five_barriers_grand_synthesis
  ⟨h5.1.1, h5.1.2.2, ⟨hg.1.1.1, hg.1.1.2.2.2.2.2.2⟩, hg.2.2.2.1, hg.2.2.2.2.2.1⟩

end PNP.NonAssocHankelCircuitLBAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRS25NonAssocAlgebraCore
import PNP.MRS25HomogenizationCore
import PNP.MRS25CommutativePITReductionCore
import PNP.MRS25WhiteBoxAndClockedPITCore
import PNP.MRS25ClockedGF2PITCore
import PNP.MRS25BlackBoxAndWhiteBoxPITTheorem
import PNP.NonAssocHankelCircuitLBAtlas
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# MRS25 Deterministic Nonassociative PIT & Algebraic Lower-Bound / Barrier Atlas

This zero-direct-Mathlib-import atlas module unifies the complete zero-black-box formalization of:

- Partha Mukhopadhyay, C. Ramya, and Pratik Shastri,
  *Efficient Polynomial Identity Testing over Nonassociative Algebras*,
  *APPROX/RANDOM 2025* (LIPIcs Vol. 353, pp. 56:1–56:20, `10.4230/LIPIcs.APPROX/RANDOM.2025.56`),
  ECCC `TR25-061` (`https://eccc.weizmann.ac.il/report/2025/061/`),
  `https://arxiv.org/abs/2509.11349`,

with the nonassociative circuit lower-bound atlas of Fijalkow–Lagarde–Ohlmann–Serre (*STACS 2020*,
`PNP.NonAssocHankelCircuitLBAtlas`), the algebraic natural proofs hitting-set duality
(`PNP.AlgebraicNaturalProofsBarrier`), and the five classical, algebraic, and bounded-arithmetic
barriers in `PNP`.

## Scope & Architecture

- **Zero Direct Mathlib Imports (`0` black-box assumptions, `0` `Spec`s):** Imports strictly
  `PNP.*` modules.
- **Verified Repairs Integrated Across Modules 1–6:**
  1. **`[MRS25-E1]` Unital `C_d` Guard `(2 : F) ≠ 0`:** Explicit `GF(8)` (`|F| = 8 > d = 4`)
     counterexample showing unguarded commutative evaluation in `C_d` fails in characteristic `2`
     where anticommutator squaring collapses, paired with characteristic-guarded `Lemma 1`,
     `Theorem 2`, `Lemma 17`, and `Theorem 4`, plus characteristic-universal noncommutative
     `Lemma 10`, `Theorem 12`, `Lemma 20`, `Theorem 15`, and white-box `Theorem 3`.
  2. **`[MRS25-E2]` Symmetric Product-Gate Double-Counting Guard:** Exact disjoint-child formula
     preventing the naive swap-sum factor-of-`2` error on `u₁ = u₂` (`x₀ * x₀`), paired with
     characteristic-2 `ZMod 2` white-box witnesses (`x₀ * x₀ ≠ 0`, `(x₀ + x₀) * x₀ = 0`).
  3. **`[MRS25-E3]` Depth-Index Alignment & Unknown-Degree Constant Probe:** Correct column slice
     index `k₁ + d_g` matching variable-shifting trees, together with the explicit `0`-point
     constant-term probe and union over degree slots `1 ≤ d' ≤ d`.
  4. **`[MRS25-E4]` Constant-Elimination / `1`-Indexed Initialization:** Constant-free invariant
     `(evalGateMv v).coeff 0 = 0` at every internal and output gate of the set-multilinearization.
  5. **Cold-P2 Field-Size Guard `D_max < |S|`:** Explicit finite evaluation subset hypotheses
     `mrs25UnambigMaxDeg m d s Δ < S.card` and `mrs25NonAssocMaxDeg n d s Δ < S.card` on
     `Theorems 5, 4, 15` (without unformalized field-extension overhead) plus infinite-field
     corollaries and `Type 0` clocked `BMDecidableInP` decider `mrs25GF2PITLang`.
- **Consistency Hygiene:** All MRS25 theorems, concrete errata witnesses, FLOS '20 dual lower
  bounds, and the five-barriers synthesis are completely unconditional;
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated solely in
  `mrs25_peano_consistent_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.MRS25NonAssocPITAtlas

open scoped BigOperators
open PNP.NonAssocHankelCircuitLBAtlas
open PNP.FLOS20NonAssocHankelRankCore
open PNP.FLOS20ParseTreeHankelDecompCore
open PNP.SchwartzZippelPIT
open PNP.KS01IsolatingWeightCore
open PNP.MRS25NonAssocAlgebraCore
open PNP.MRS25HomogenizationCore
open PNP.MRS25CommutativePITReductionCore
open PNP.MRS25WhiteBoxAndClockedPITCore
open PNP.MRS25ClockedGF2PITCore
open PNP.MRS25BlackBoxAndWhiteBoxPITTheorem
open PNP.HeytingFPBinaryBridge
open PNP.ClockedAlternationCore

/-! ## Section 1: Concrete Errata Witnesses (`[MRS25-E1..E4]`) -/

/-- **Concrete Witnesses for All Four MRS25 Verified Repairs:**
1. **`[MRS25-E1a/b/c]` Characteristic-2 & `GF(8)` Counterexample:** `literalAnticommutator`
   fails unitality in char `2`; `cMul x x = (0, x.2 ^ 2)` collapses; and `mrs25E1Poly` of degree
   `4` vanishes everywhere on `(CElem GF8 4)^2` (`|GF(8)| = 8 > 4`) while remaining nonzero over
   `ℚ` and `ZMod 5`.
2. **`[MRS25-E2]` Double-Counting & `ZMod 2` White-Box Witnesses:** `commProductGateCoeff x₀ x₀`
   gives `1` (matching `x₀ * x₀`) whereas `naiveSwapGateCoeff` gives `2` in `ℚ` and `0` in
   `ZMod 2`; `nonAssocWhiteBoxPIT` rejects `x₀ * x₀` and accepts `(x₀ + x₀) * x₀` over `ZMod 2`.
3. **`[MRS25-E3]` Matrix-Slice Collision & Unknown-Degree Union:** Exact vanishing on the diagonal
   slice `c = r + d₂` vs nonvanishing on `c = r + d_g`, plus `x₀ * x₁` (`deg = 2`) detected at slot
   `kdeg = 1` when embedded at `d = 3`.
4. **`[MRS25-E4]` Zero-Constant Invariant:** Every gate of `setMultilinearComm` and
   `setMultilinearNonComm` is constant-free (`coeff 0 = 0`) over any `[CommSemiring F]`. -/
theorem mrs25_concrete_errata_witnesses :
    -- (1) [MRS25-E1] char-2 anticommutator unitality failure, squaring collapse, and GF(8) cex
    ((∀ (F : Type) [CommSemiring F] [Nontrivial F] (d : Nat),
        (literalAnticommutator (d := d) aOne aOne).2 = (2 : F) ∧
        ((2 : F) = 0 → ¬ ∃ e : AElem F d, ∀ x : AElem F d, literalAnticommutator e x = x)) ∧
      (∀ (F : Type) [CommSemiring F] (h2 : (2 : F) = 0) {d : Nat} (x : CElem F d),
        cMul x x = (0, x.2 ^ 2)) ∧
      ((have : Fact (Nat.Prime 2) := ⟨by decide⟩
        let GF8 := GaloisField 2 3
        Nat.card GF8 = 8 ∧ 4 < Nat.card GF8 ∧
        mrs25E1Poly GF8 ≠ (0, 0) ∧ (mrs25E1Poly GF8).HasDegreeLe 4 ∧
        ∀ b : Fin 2 → CElem GF8 4, evalInCd (mrs25E1Poly GF8) b = (0, 0)) ∧
       (∃ bq : Fin 2 → CElem ℚ 4, evalInCd (mrs25E1Poly ℚ) bq ≠ (0, 0)) ∧
       (have : Fact (Nat.Prime 5) := ⟨by decide⟩
        ∃ bp : Fin 2 → CElem (ZMod 5) 4, evalInCd (mrs25E1Poly (ZMod 5)) bp ≠ (0, 0)))) ∧
    -- (2) [MRS25-E2] symmetric double-count witness and ZMod 2 white-box witness
    (((let x₀q : CommNonAssocPoly ℚ 1 := CommNonAssocPoly.var 0
       let t₀q : CommTree (Fin 1) := commTreeLeaf 0
       commProductGateCoeff x₀q x₀q t₀q t₀q = 1 ∧
       naiveSwapGateCoeff x₀q x₀q t₀q t₀q = 2 ∧
       naiveSwapGateCoeff x₀q x₀q t₀q t₀q ≠
         (CommNonAssocPoly.mul x₀q x₀q).2 (commTreeNode t₀q t₀q)) ∧
      (let x₀₂ : CommNonAssocPoly (ZMod 2) 1 := CommNonAssocPoly.var 0
       let t₀₂ : CommTree (Fin 1) := commTreeLeaf 0
       commProductGateCoeff x₀₂ x₀₂ t₀₂ t₀₂ = 1 ∧
       naiveSwapGateCoeff x₀₂ x₀₂ t₀₂ t₀₂ = 0 ∧
       naiveSwapGateCoeff x₀₂ x₀₂ t₀₂ t₀₂ ≠
         (CommNonAssocPoly.mul x₀₂ x₀₂).2 (commTreeNode t₀₂ t₀₂))) ∧
      (let C₁ : NonAssocArithCircuit (ZMod 2) 1 := ⟨[.var 0, .mul 0 0], 1⟩
       let C₂ : NonAssocArithCircuit (ZMod 2) 1 := ⟨[.var 0, .linComb 1 0 1 0, .mul 1 0], 2⟩
       nonAssocWhiteBoxPIT C₁ 2 = false ∧ C₁.evalComm ≠ (0, 0) ∧
       nonAssocWhiteBoxPIT C₂ 2 = true ∧ C₂.evalComm = (0, 0))) ∧
    -- (3) [MRS25-E3] matrix-slice alignment and unknown-degree detection
    (phiCommTree ℚ 2 2 (.leaf ⟨0, by decide⟩) ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 ∧
      phiCommTree ℚ 2 2 (.leaf ⟨0, by decide⟩) ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ≠ 0 ∧
      (let C : NonAssocArithCircuit ℚ 2 := ⟨[.var ⟨0, by decide⟩, .var ⟨1, by decide⟩, .mul 0 1], 2⟩
       (setMultilinearComm (d := 3) C ⟨2, by decide⟩).toMvPoly = 0 ∧
       (setMultilinearComm (d := 3) C ⟨1, by decide⟩).toMvPoly ≠ 0)) ∧
    -- (4) [MRS25-E4] universal zero-constant-term invariant on set-multilinearized circuits
    (∀ {F : Type} [CommSemiring F] {n d : Nat}
        (C : NonAssocArithCircuit F n), C.WellFormed = true → ∀ kdeg : Fin d,
        (∀ v, ((setMultilinearComm C kdeg).evalGateMv v).coeff 0 = 0) ∧
        (∀ v, ((setMultilinearNonComm C kdeg).evalGateMv v).coeff 0 = 0)) := by
  refine ⟨⟨fun F _ _ d => literalAnticommutator_not_unital_in_char2,
      fun F _ h2 {d} x => cd_char2_square_collapses h2 x, mrs25_e1_gf8_char2_counterexample⟩,
    ⟨mrs25_e2_double_count_witness, theorem3_zmod2_x0sq_witness⟩,
    mrs25_e3_l1313_collision_witness,
    fun C hwf kdeg => mrs25_e4_one_indexed_witness C hwf kdeg⟩

/-! ## Section 2: Unconditional MRS25 Complete Formalization Capstone -/

/-- **Unconditional MRS25 Complete Theorem Atlas (`mrs25_nonassoc_pit_capstone`):**
Packages every main theorem of MRS25 across Modules 1–6 with zero external black-boxes and
zero consistency assumptions:
1. **Free Nonassociative Structure & Randomized PIT (`Lem 8`, `Obs 9`, `Lem 1`, `Thm 2`, `Lem 10`,
   `Thm 12`):** Prefix-free yield-level characterization, disjoint commutative fibers, `C_d` / `A_d`
   non-PI witnesses, and randomized black-box PIT (`error ≤ d / |S|`).
2. **Homogenization & Set-Multilinear Reductions (`homogNonAssoc_nonzero_iff`, `Lem 17`, `Lem 20`,
   `[MRS25-E3/E4]`):** Depth-preserving homogenization and unknown-degree reductions combining the
   `0`-point probe with degree-`kdeg + 1` unambiguous associative circuits.
3. **White-Box `Theorem 3` & Uniform `Type 0` Clocked `GF(2)` Decider (`Claim 14`, `Thm 3`,
   `nonAssocWhiteBoxPITCounted_spec`, `BMDecidableInP`):** Exact pivot-basis span invariant,
   `O(n * s^2 + d^2 * s^4)` field-operation decider over every field, and pure clocked
   `BinaryMachine` decider `mrs25GF2PITLang`.
4. **Deterministic Black-Box `Theorems 5, 4, 15` (`Lem 24`, `Thm 22`, Cold-P2):** Prefix-sum basis
   isolation weights and explicit `(n * d * s)^{O(Δ + 1)}` hitting sets over every field satisfying
   `D_max < S.card` (with `(2 : F) ≠ 0` in the commutative case) and infinite-field corollaries. -/
theorem mrs25_nonassoc_pit_capstone :
    -- (1) Structure theory, non-PI algebras C_d / A_d, and randomized PIT (Thms 2 & 12)
    ((∀ {X : Type} {t₁ t₂ : LabelTree X},
        t₁.yield = t₂.yield → treeLevels t₁ = treeLevels t₂ → t₁ = t₂) ∧
      (∀ {X : Type} [Fintype X] {u₁ u₂ : CommTree X}, u₁ ≠ u₂ →
        ∀ t₁ ∈ commTreeFiber u₁, ∀ t₂ ∈ commTreeFiber u₂, t₁.1 ≠ t₂.1) ∧
      (∀ {F : Type} [Field F] [DecidableEq F], (2 : F) ≠ 0 → ∀ {n d : Nat}
          (f : CommNonAssocPoly F n), f.HasDegreeLe d → f ≠ (0, 0) →
          ∀ (S : Finset F), d < S.card →
          ((gridPoints (n * algDim d) S).filter fun b =>
              evalPolyInCd (RingHom.id F) f (vecToAlgTuple b) = (0, 0)).card ≤
            d * S.card ^ (n * algDim d - 1) ∧
          ∃ b ∈ gridPoints (n * algDim d) S,
            evalPolyInCd (RingHom.id F) f (vecToAlgTuple b) ≠ (0, 0)) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] {n d : Nat}
          (f : NonAssocPoly F n), f.HasDegreeLe d → f ≠ (0, 0) →
          ∀ (S : Finset F), d < S.card →
          ((gridPoints (n * algDim d) S).filter fun b =>
              evalPolyInAd (RingHom.id F) f (vecToAlgTuple b) = (0, 0)).card ≤
            d * S.card ^ (n * algDim d - 1) ∧
          ∃ b ∈ gridPoints (n * algDim d) S,
            evalPolyInAd (RingHom.id F) f (vecToAlgTuple b) ≠ (0, 0))) ∧
    -- (2) Homogenization, set-multilinearization Lemmas 17 & 20, and unknown-degree reductions
    ((∀ {F : Type} [Field F] {n d : Nat}, (2 : F) ≠ 0 →
          ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → ∀ (kdeg : Fin d),
        let Ψ := setMultilinearComm C kdeg
        Ψ.WellFormed = true ∧ Ψ.IsConstFree ∧ Ψ.IsUnambiguous ∧
        Ψ.size ≤ 3 * d ^ 4 * C.size + 1 ∧ Ψ.maxProdDepth ≤ C.maxProdDepth ∧
        (Ψ.toMvPoly ≠ 0 ↔ ∃ u₀ : CommTree (Fin n), u₀.deg = kdeg.val + 1 ∧ C.evalComm.2 u₀ ≠ 0)) ∧
      (∀ {F : Type} [Field F] {n d : Nat}
          (C : NonAssocArithCircuit F n), C.WellFormed = true → ∀ (kdeg : Fin d),
        let Ψ := setMultilinearNonComm C kdeg
        Ψ.WellFormed = true ∧ Ψ.IsConstFree ∧ Ψ.IsUnambiguous ∧
        Ψ.size ≤ 3 * d ^ 4 * C.size + 1 ∧ Ψ.maxProdDepth ≤ C.maxProdDepth ∧
        (Ψ.toMvPoly ≠ 0 ↔ ∃ t₀ : LabelTree (Fin n), t₀.deg = kdeg.val + 1 ∧ C.evalNonComm.2 t₀ ≠ 0)) ∧
      (∀ {F : Type} [Field F] {n d : Nat}, (2 : F) ≠ 0 →
          ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true →
          C.evalComm.HasDegreeLe d →
        (C.evalComm ≠ (0, 0) ↔
          evalPolyInCd (RingHom.id F) C.evalComm (fun _ => ((0 : A'Elem F d), (0 : F))) ≠ (0, 0) ∨
          ∃ kdeg : Fin d, (setMultilinearComm C kdeg).toMvPoly ≠ 0)) ∧
      (∀ {F : Type} [Field F] {n d : Nat}
          (C : NonAssocArithCircuit F n), C.WellFormed = true →
          C.evalNonComm.HasDegreeLe d →
        (C.evalNonComm ≠ (0, 0) ↔
          evalPolyInAd (RingHom.id F) C.evalNonComm (fun _ => ((0 : A'Elem F d), (0 : F))) ≠ (0, 0) ∨
          ∃ kdeg : Fin d, (setMultilinearNonComm C kdeg).toMvPoly ≠ 0))) ∧
    -- (3) White-box Theorem 3 (Claim 14, poly-op count) and Type 0 clocked GF(2) decider
    ((∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
          (C : NonAssocArithCircuit F n), C.WellFormed = true → ∀ (d : Nat),
        C.evalComm.HasDegreeLe d → (nonAssocWhiteBoxPIT C d = true ↔ C.evalComm = (0, 0))) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
          (C : NonAssocArithCircuit F n) (d : Nat),
        (nonAssocWhiteBoxPITCounted C d).val = nonAssocWhiteBoxPIT C d ∧
        (nonAssocWhiteBoxPITCounted C d).ops ≤
          3 * C.size + n * (2 * C.size ^ 2 + 5 * C.size + 1) +
            d * d * C.size ^ 2 * (2 * C.size ^ 2 + 7 * C.size + 1)) ∧
      (CorePolyTimeFn (fun u => [mrs25GF2PITLang u]) ∧ BMDecidableInP mrs25GF2PITLang ∧
        ∀ (n d : Nat) (C : NonAssocArithCircuit (ZMod 2) n),
          C.WellFormed = true → C.evalComm.HasDegreeLe d →
          (mrs25GF2PITLang (encodeGF2PITInst n d C) = true ↔ C.evalComm = (0, 0)))) ∧
    -- (4) Deterministic black-box isolation & hitting sets (Lem 24, Thms 22, 5, 4, 15, Cold-P2)
    ((∀ {F : Type} [Field F] {m d : Nat}
          (Ψ : AssocDAGCircuit F m), Ψ.WellFormed = true → Ψ.IsUnambiguous →
          (∀ u ∈ Ψ.allParseTrees, u.deg ≤ d) →
        ∃ (ks : Fin (Ψ.maxProdDepth + 1) → Fin (mrs25TupleBoundN m Ψ.size Ψ.maxProdDepth))
          (S : Finset (Fin m →₀ Nat)),
          let wt := mrs25TupleWeight m d Ψ.size Ψ.maxProdDepth ks
          IsGateBasisIsolatingWeight F Ψ wt S ∧ S.card ≤ Ψ.size ∧
          (∀ i : Fin m, 1 ≤ wt i ∧
            wt i < mrs25BaseB m d Ψ.size Ψ.maxProdDepth ^ (Ψ.maxProdDepth + 2)) ∧
          (substWeights wt Ψ.toMvPoly ≠ 0 ↔ Ψ.toMvPoly ≠ 0)) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] {m d s Δ : Nat}
          (S : Finset F), mrs25UnambigMaxDeg m d s Δ < S.card →
          (blackBoxUnambiguousHS m d s Δ S).card ≤
            (mrs25TupleBoundN m s Δ) ^ (Δ + 1) * S.card ∧
          ∀ (Ψ : AssocDAGCircuit F m), Ψ.WellFormed = true → Ψ.IsUnambiguous →
            Ψ.size ≤ s → Ψ.maxProdDepth ≤ Δ → (∀ u ∈ Ψ.allParseTrees, u.deg ≤ d) →
            (Ψ.toMvPoly ≠ 0 ↔ ∃ x ∈ blackBoxUnambiguousHS m d s Δ S, Ψ.evalIn x ≠ 0)) ∧
      (∀ {F : Type} [Field F] [DecidableEq F], (2 : F) ≠ 0 → ∀ {n d s Δ : Nat}
          (S : Finset F), mrs25NonAssocMaxDeg n d s Δ < S.card →
          (commNonAssocBlackBoxHS n d s Δ S).card ≤
            1 + (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) * S.card ∧
          ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
            C.maxProdDepth ≤ Δ → C.evalComm.HasDegreeLe d →
            (C.evalComm ≠ (0, 0) ↔ ∃ x ∈ commNonAssocBlackBoxHS n d s Δ S, C.evalIn x ≠ 0)) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] {n d s Δ : Nat}
          (S : Finset F), mrs25NonAssocMaxDeg n d s Δ < S.card →
          (nonCommNonAssocBlackBoxHS n d s Δ S).card ≤
            1 + (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) * S.card ∧
          ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
            C.maxProdDepth ≤ Δ → C.evalNonComm.HasDegreeLe d →
            (C.evalNonComm ≠ (0, 0) ↔
              ∃ x ∈ nonCommNonAssocBlackBoxHS n d s Δ S, C.evalIn x ≠ 0)) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] [Infinite F], (2 : F) ≠ 0 → ∀ (n d s Δ : Nat),
        ∃ H : Finset (Fin n → CdAlg F d),
          H.card ≤ 1 + (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) *
            (mrs25NonAssocMaxDeg n d s Δ + 1) ∧
          ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
            C.maxProdDepth ≤ Δ → C.evalComm.HasDegreeLe d →
            (C.evalComm ≠ (0, 0) ↔ ∃ x ∈ H, C.evalIn x ≠ 0)) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] [Infinite F] (n d s Δ : Nat),
        ∃ H : Finset (Fin n → AdAlg F d),
          H.card ≤ 1 + (mrs25TupleBoundN (n * d * d) (3 * d ^ 4 * s + 1) Δ) ^ (Δ + 1) *
            (mrs25NonAssocMaxDeg n d s Δ + 1) ∧
          ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
            C.maxProdDepth ≤ Δ → C.evalNonComm.HasDegreeLe d →
            (C.evalNonComm ≠ (0, 0) ↔ ∃ x ∈ H, C.evalIn x ≠ 0))) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro X t₁ t₂ h1 h2; exact lemma8_labelTree_eq_of_yield_levels h1 h2
  · intro X _ u₁ u₂ hne t₁ ht₁ t₂ ht₂; exact observation9_commTreeFiber_disjoint hne t₁ ht₁ t₂ ht₂
  · intro F _ _ h2 n d f hdeg hf S hS
    exact mrs25_thm2_randomized_comm_blackbox_pit h2 f hdeg hf S hS
  · intro F _ _ n d f hdeg hf S hS
    exact mrs25_thm12_randomized_noncomm_blackbox_pit f hdeg hf S hS
  · intro F _ n d h2 C hwf kdeg; exact lemma17_setMultilinearComm_correct h2 C hwf kdeg
  · intro F _ n d C hwf kdeg; exact lemma20_setMultilinearNonComm_correct C hwf kdeg
  · intro F _ n d h2 C hwf hdeg; exact setMultilinearComm_unknownDeg_nonzero_iff h2 C hwf hdeg
  · intro F _ n d C hwf hdeg; exact setMultilinearNonComm_unknownDeg_nonzero_iff C hwf hdeg
  · intro F _ _ n C hwf d hdeg; exact theorem3_whitebox_nonassoc_pit C hwf d hdeg
  · intro F _ _ n C d; exact nonAssocWhiteBoxPITCounted_spec C d
  · exact mrs25GF2PITLang_corePolyTimeFn
  · exact mrs25GF2PITLang_bmDecidableInP
  · intro n d C hwf hdeg; exact mrs25GF2PITLang_correct n d C hwf hdeg
  · intro F _ m d Ψ hwf huna hdeg; exact theorem22_basis_isolating_weight Ψ hwf huna hdeg
  · intro F _ _ m d s Δ S hS
    exact ⟨card_blackBoxUnambiguousHS_le m d s Δ S,
      fun Ψ hwf huna hs hΔ hdeg => theorem5_unambiguous_blackbox_pit S hS Ψ hwf huna hs hΔ hdeg⟩
  · intro F _ _ h2 n d s Δ S hS
    exact ⟨card_commNonAssocBlackBoxHS_le n d s Δ S,
      fun C hwf hs hΔ hdeg => theorem4_comm_nonassoc_blackbox_pit h2 S hS C hwf hs hΔ hdeg⟩
  · intro F _ _ n d s Δ S hS
    exact ⟨card_nonCommNonAssocBlackBoxHS_le n d s Δ S,
      fun C hwf hs hΔ hdeg => theorem15_noncomm_blackbox_pit S hS C hwf hs hΔ hdeg⟩
  · intro F _ _ _ h2 n d s Δ; exact theorem4_comm_nonassoc_blackbox_pit_infinite h2 n d s Δ
  · intro F _ _ _ n d s Δ; exact theorem15_noncomm_blackbox_pit_infinite n d s Δ

/-! ## Section 3: Nonassociative PIT × `FLOS '20` Dual Lower Bounds × Five-Barriers Synthesis -/

/-- **Unconditional Nonassociative PIT, Lower Bounds, & Five-Barriers Grand Synthesis:**
Synthesizes MRS25's deterministic white-box (`Theorem 3`), `Type 0` clocked `GF(2)` decider
(`BMDecidableInP`), deterministic black-box hitting sets (`Theorems 4 & 15`, guarded by Cold-P2
and `[MRS25-E1]`), and `GF(8)` char-2 counterexample with the dual FLOS '20 nonassociative
circuit lower bounds (`PNP.NonAssocHankelCircuitLBAtlas`) and the unconditional five classical,
algebraic, and bounded-arithmetic barriers (`PNP.AlgebraicNaturalProofsBarrier`,
`PNP.PichVTC0AndVNC1Unprovability`). Zero consistency assumptions are required. -/
theorem mrs25_flos20_five_barriers_grand_synthesis :
    -- (1) MRS25 deterministic white-box PIT, clocked GF(2) decider, black-box PIT, & GF(8) cex
    ((∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
          (C : NonAssocArithCircuit F n), C.WellFormed = true → ∀ (d : Nat),
        C.evalComm.HasDegreeLe d → (nonAssocWhiteBoxPIT C d = true ↔ C.evalComm = (0, 0))) ∧
      (BMDecidableInP mrs25GF2PITLang ∧
        ∀ (n d : Nat) (C : NonAssocArithCircuit (ZMod 2) n),
          C.WellFormed = true → C.evalComm.HasDegreeLe d →
          (mrs25GF2PITLang (encodeGF2PITInst n d C) = true ↔ C.evalComm = (0, 0))) ∧
      (∀ {F : Type} [Field F] [DecidableEq F], (2 : F) ≠ 0 → ∀ {n d s Δ : Nat}
          (S : Finset F), mrs25NonAssocMaxDeg n d s Δ < S.card →
          ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
            C.maxProdDepth ≤ Δ → C.evalComm.HasDegreeLe d →
            (C.evalComm ≠ (0, 0) ↔ ∃ x ∈ commNonAssocBlackBoxHS n d s Δ S, C.evalIn x ≠ 0)) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] {n d s Δ : Nat}
          (S : Finset F), mrs25NonAssocMaxDeg n d s Δ < S.card →
          ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
            C.maxProdDepth ≤ Δ → C.evalNonComm.HasDegreeLe d →
            (C.evalNonComm ≠ (0, 0) ↔
              ∃ x ∈ nonCommNonAssocBlackBoxHS n d s Δ S, C.evalIn x ≠ 0)) ∧
      (have : Fact (Nat.Prime 2) := ⟨by decide⟩
       let GF8 := GaloisField 2 3
       4 < Nat.card GF8 ∧ mrs25E1Poly GF8 ≠ (0, 0) ∧
       ∀ b : Fin 2 → CElem GF8 4, evalInCd (mrs25E1Poly GF8) b = (0, 0))) ∧
    -- (2) Dual FLOS '20 nonassociative circuit lower bounds (exponential in k = 2^{d^{1-ε}})
    ((∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ d₀ : Nat, ∀ {F : Type} [Field F] {X : Type} [Fintype X] {h : Nat},
          d₀ ≤ 2 * h → 1 ≤ Fintype.card X →
          ∀ (C : NonAssocCircuit F X),
            (∀ A : Finset (Fin (2 * h)), A.card = h →
              (partDerivMat (assocProj (2 * h) C.evalOut) A).rank =
                (Fintype.card X) ^ h) →
            ((parseTrees (2 * h) C.evalOut).card : ℝ) ≤
              (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 - ε)) →
            (Fintype.card X : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 * h : ℝ) ^ 2 * (C.size : ℝ)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ d₀ : Nat, ∀ {F : Type} [Field F] {h n : Nat},
          d₀ ≤ 2 * h → 1 ≤ n →
          ∀ (C : NonAssocCircuit F (Fin (2 * h) × Fin n)),
            (∀ A : Finset (Fin (2 * h)), A.card = h →
              (partDerivMat (smAssocProj C.evalCommOut) A).rank = n ^ h) →
            ((commParseTrees C.evalCommOut).card : ℝ) ≤
              (2 : ℝ) ^ ((2 * h : ℝ) ^ (1 - ε)) →
            (n : ℝ) ^ ((2 * h : ℝ) ^ (ε / 4)) ≤ (2 : ℝ) ^ (2 * h) * (C.size : ℝ))) ∧
    -- (3) Unconditional five classical, algebraic-natural-proof, & bounded-arithmetic barriers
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
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  let hcap := mrs25_nonassoc_pit_capstone
  let h5 := flos20_five_barriers_grand_synthesis
  have he1 := mrs25_e1_gf8_char2_counterexample
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h5.2.1, h5.2.2⟩
  · exact hcap.2.2.1.1
  · exact hcap.2.2.1.2.2.2
  · intro F _ _ h2 n d s Δ S hS; exact (hcap.2.2.2.2.2.1 h2 S hS).2
  · intro F _ _ n d s Δ S hS; exact (hcap.2.2.2.2.2.2.1 S hS).2
  · exact ⟨he1.1.2.1, he1.1.2.2.1, he1.1.2.2.2.2⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier & Nonassociative PIT Capstone:**
Combines `mrs25_flos20_five_barriers_grand_synthesis` and `flos20_peano_consistent_barrier_capstone`
with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under the single isolated
assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem mrs25_peano_consistent_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
        (C : NonAssocArithCircuit F n), C.WellFormed = true → ∀ (d : Nat),
      C.evalComm.HasDegreeLe d → (nonAssocWhiteBoxPIT C d = true ↔ C.evalComm = (0, 0))) ∧
    (BMDecidableInP mrs25GF2PITLang ∧
      ∀ (n d : Nat) (C : NonAssocArithCircuit (ZMod 2) n),
        C.WellFormed = true → C.evalComm.HasDegreeLe d →
        (mrs25GF2PITLang (encodeGF2PITInst n d C) = true ↔ C.evalComm = (0, 0))) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n d s Δ : Nat}
        (S : Finset F), mrs25NonAssocMaxDeg n d s Δ < S.card →
        ∀ (C : NonAssocArithCircuit F n), C.WellFormed = true → C.size ≤ s →
          C.maxProdDepth ≤ Δ → C.evalNonComm.HasDegreeLe d →
          (C.evalNonComm ≠ (0, 0) ↔
            ∃ x ∈ nonCommNonAssocBlackBoxHS n d s Δ S, C.evalIn x ≠ 0)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) := by
  let hm := mrs25_flos20_five_barriers_grand_synthesis
  let hp := flos20_peano_consistent_barrier_capstone
  exact ⟨hm.1.1, hm.1.2.1, hm.1.2.2.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

end PNP.MRS25NonAssocPITAtlas

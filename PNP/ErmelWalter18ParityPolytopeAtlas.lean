/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ErmelWalter18SeparationAndBarrierTheorem

/-!
# Ermel–Walter 2018 Parity Polytope Extended Formulations Atlas (`0`-Direct-`Mathlib`)

Self-contained umbrella atlas bundling all verified theorems and errata witnesses for Dominik Ermel
and Matthias Walter, *"Parity Polytopes and Binarization"*, *Discrete Applied Mathematics*
(preliminary `arXiv:1803.10561v2`, `doi:10.48550/arXiv.1803.10561`,
`doi:10.1016/j.dam.2018.04.008`) across four strictly additive `0`-Mathlib `ℚ`-rational modules:

1. **`PNP.ErmelWalter18OrderedParityCore`:** `ℚ`-rational finite sums and convex hulls, ordered
   vectors `XOrd`/`POrdQ`, constructive Abel convex decomposition eliminating total unimodularity,
   alternating parity linear functional `altParityFn` bridged to
   `PNP.FMP82FullBasisFormulaCore.parityFn`, layered `s`-`t` flow polytope `IsSTFlow` with
   constructive path peeling, `[EW18-E1]` Carr–Konjevod arc fix and `k ≥ 2` guard.
2. **`PNP.ErmelWalter18GluingAndOuterDescTheorem`:** Sum-index Cartesian product of convex hulls,
   pure-`ℚ` gluing (`lemma2_gluing`), constructive `0`-BB Fourier–Motzkin/LP-duality-free proof of
   Jeroslow's outer descriptions (`jeroslow_even_parity_outer`, `jeroslow_odd_parity_outer`),
   **Theorem 1** (`thm1_pEven_outer`), **Corollary 3** (`cor3_pOdd_outer`), and `[EW18-E4]` `r = ![0]`
   guard witness (`ew18_e4_r_zero_empty_witness`).
3. **`PNP.ErmelWalter18SeparationAndBarrierTheorem`:** Exact linear-time parity cut separator
   `separateParity` (**Theorem 4**, **Corollary 5**, `separateParityCost_linear`), GTSP
   strengthened blossom equivalence (`gtsp_strengthened_blossom_equiv`), `[EW18-E2]`/`[EW18-E3]`
   repaired Lemma 6 minimax margin `γ(n, z) = min(1/2, z, n - z)` (`lemma6_upper_bound`,
   `lemma6_witness_spec`, `lemma6_alternating_margin`, `ew18_e2_e3_neg_controls`), **Theorem 7**
   binarization obstruction (`thm7_binarization_obstruction`), and the GTSP two-middle-edges cheat
   witness (`gtsp_two_middle_edges_cheat`).
4. **`PNP.ErmelWalter18ParityPolytopeAtlas` (`this module`):** Zero-Mathlib umbrella package,
   ground executable checks, and unified parity-separation synthesis.
-/

set_option autoImplicit false

namespace PNP.ErmelWalter18ParityPolytopeAtlas

open PNP.ErmelWalter18OrderedParityCore
open PNP.ErmelWalter18GluingAndOuterDescTheorem
open PNP.ErmelWalter18SeparationAndBarrierTheorem

/-- Complete bundled package of all verified `ErmelWalter18` extended-formulation, outer
description, linear-time separation, GTSP blossom, minimax-margin, binarization-barrier, errata
witness, and `FMP82FullBasisFormulaCore` parity-formula theorems. -/
structure ErmelWalter18ParityPolytopePackage : Prop where
  -- Constructive Abel convex decomposition of `P_ord^m`
  abelDecomp : ∀ {m : Nat} {x : Fin m → Rat},
    POrdQ x → IsConvexWeights (abelWeights x) ∧ x = convCombo (abelWeights x) fun w => prefixVecQ m ↑w
  -- Outer inequality vs. convex-hull inner equivalence for `P_ord^m`
  pOrdInnerOuter : ∀ {m : Nat} (x : Fin m → Rat), POrdQ x ↔ InConvHull XOrd x
  -- Alternating parity linear functional evaluation on prefix vectors
  altParityPrefix : ∀ (m w : Nat), w ≤ m → altParityFn (prefixVecQ m w) = if w % 2 = 1 then 1 else 0
  -- Unit interval bounds `[0, 1]` for `altParityFn` on `P_ord^m`
  altParityBounds : ∀ {m : Nat} {x : Fin m → Rat}, POrdQ x → 0 ≤ altParityFn x ∧ altParityFn x ≤ 1
  -- Exact Boolean parity agreement between `altParityFn` and `FMP82FullBasisFormulaCore.parityFn`
  altParityB2Bridge : ∀ {m : Nat} {x : Fin m → Rat},
    XOrd x → (altParityFn x = 1 ↔ (PNP.FMP82FullBasisFormulaCore.parityFn m fun i => decide (x i = 1)) = true)
  -- Constructive greedy layer-by-layer DAG path-peeling decomposition (0-BB TUM replacement)
  stFlowPathDecomp : ∀ {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat) (y : Fin k → Bool → Nat → Rat),
    IsConservedFlow r y →
      ∃ (m : Nat) (w : Fin m → Rat) (paths : Fin m → Fin k → Nat),
        (∀ (j : Fin m), 0 ≤ w j) ∧
          ratFinSum w = layerOut r y ⟨0, hk⟩ false ∧
            (∀ (j : Fin m), IsEvenPathVec r (paths j)) ∧
              ∀ (i : Fin k) (α : Bool) (l : Nat), l ≤ r i → y i α l = ratFinSum fun j => w j * pathFlow (paths j) i α l
  -- Soundness of the layered `s`-`t` flow projection into `P_even^r`
  stFlowProjSound : ∀ {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat) {y : Fin k → Bool → Nat → Rat},
    IsSTFlow hk r y →
      InConvHull
        (fun (z : (Σ i : Fin k, Fin (r i)) → Rat) =>
          (∀ (i : Fin k), XOrd fun j => z ⟨i, j⟩) ∧
            (PNP.FMP82FullBasisFormulaCore.finSum fun i =>
                  PNP.FMP82FullBasisFormulaCore.finCount fun j => decide (z ⟨i, j⟩ = 1)) %
                2 =
              0)
        fun p => orderedFlowProj r y p.fst p.snd
  -- Lifting any point of `P_even^r` to an explicit feasible `s`-`t` flow
  stFlowLifting : ∀ {k : Nat} (hk : 1 ≤ k) (r : Fin k → Nat) {x : (i : Fin k) → Fin (r i) → Rat},
    (InConvHull
        (fun (z : (Σ i : Fin k, Fin (r i)) → Rat) =>
          (∀ (i : Fin k), XOrd fun j => z ⟨i, j⟩) ∧
            (PNP.FMP82FullBasisFormulaCore.finSum fun i =>
                  PNP.FMP82FullBasisFormulaCore.finCount fun j => decide (z ⟨i, j⟩ = 1)) %
                2 =
              0)
        fun p => x p.fst p.snd) →
      ∃ y, IsSTFlow hk r y ∧ orderedFlowProj r y = x
  -- `[EW18-E1]` Repaired Carr–Konjevod projection agreement for `r ≡ 1, k ≥ 2`
  ckRepairedEquiv : ∀ (k : Nat) (hk : 2 ≤ k) {y : Fin k → Bool → Nat → Rat},
    IsConservedFlow (fun _ => 1) y →
      ∀ (i : Fin k), ckRepairedProj k hk y i = orderedFlowProj (fun _ => 1) y i ⟨0, Nat.zero_lt_one⟩
  -- `[EW18-E1]` Concrete `k = 1` vs `k = 2` boundary arc witnesses
  ew18E1Witness : isValidArc (fun _ => 1) ⟨0, Nat.zero_lt_one⟩ false 1 = false ∧
    isValidArc (fun _ => 2) ⟨0, Nat.zero_lt_one⟩ false 1 = false ∧
      isValidArc (fun _ => 2) ⟨0, Nat.zero_lt_one⟩ false 2 = true
  -- Sum-index Cartesian product of finite rational convex hulls
  prodConvHull : ∀ {ι₁ ι₂ : Type} {S₁ : (ι₁ → Rat) → Prop}
    {S₂ : (ι₂ → Rat) → Prop} {x₁ : ι₁ → Rat} {x₂ : ι₂ → Rat},
    InConvHull S₁ x₁ →
      InConvHull S₂ x₂ →
        InConvHull (fun z => (S₁ fun i => z (Sum.inl i)) ∧ S₂ fun j => z (Sum.inr j)) (Sum.elim x₁ x₂)
  -- Lemma 2 pure-`ℚ` gluing of convex hulls across shared 0/1-valued linear functionals
  gluingLemma : ∀ {ι₁ ι₂ : Type} {S₁ : (ι₁ → Rat) → Prop} {S₂ : (ι₂ → Rat) → Prop} {g₁ : (ι₁ → Rat) → Rat}
    {g₂ : (ι₂ → Rat) → Rat},
    (∀ (m : Nat) (lam : Fin m → Rat) (v : Fin m → ι₁ → Rat),
        IsConvexWeights lam → g₁ (convCombo lam v) = ratFinSum fun q => lam q * g₁ (v q)) →
      (∀ (m : Nat) (lam : Fin m → Rat) (v : Fin m → ι₂ → Rat),
          IsConvexWeights lam → g₂ (convCombo lam v) = ratFinSum fun q => lam q * g₂ (v q)) →
        (∀ (v₁ : ι₁ → Rat), S₁ v₁ → g₁ v₁ = 0 ∨ g₁ v₁ = 1) →
          (∀ (v₂ : ι₂ → Rat), S₂ v₂ → g₂ v₂ = 0 ∨ g₂ v₂ = 1) →
            ∀ (x₁ : ι₁ → Rat) (x₂ : ι₂ → Rat),
              InConvHull
                  (fun z =>
                    (S₁ fun i => z (Sum.inl i)) ∧
                      (S₂ fun j => z (Sum.inr j)) ∧ (g₁ fun i => z (Sum.inl i)) = g₂ fun j => z (Sum.inr j))
                  (Sum.elim x₁ x₂) ↔
                InConvHull S₁ x₁ ∧ InConvHull S₂ x₂ ∧ g₁ x₁ = g₂ x₂
  -- Constructive `0`-BB proof of Jeroslow's outer description for the even binary parity polytope
  jeroslowEven : ∀ {n : Nat} (x : Fin n → Rat),
    PEvenBool n x ↔
      (∀ (i : Fin n), 0 ≤ x i ∧ x i ≤ 1) ∧
        ∀ (F : Fin n → Bool), PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 → 1 ≤ parityCutVal x F
  -- Constructive `0`-BB proof of Jeroslow's outer description for the odd binary parity polytope
  jeroslowOdd : ∀ {n : Nat} (x : Fin n → Rat),
    POddBool n x ↔
      (∀ (i : Fin n), 0 ≤ x i ∧ x i ≤ 1) ∧
        ∀ (F : Fin n → Bool), PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 0 → 1 ≤ parityCutVal x F
  -- Theorem 1 (`[EW18-E4]` guarded): full outer description of `P_even^r` for positive `r_i ≥ 1`
  thm1Outer : ∀ {k : Nat} {r : Fin k → Nat},
    (∀ (i : Fin k), 1 ≤ r i) →
      ∀ (x : (i : Fin k) → Fin (r i) → Rat),
        PEven r x ↔
          (∀ (i : Fin k), POrdQ (x i)) ∧
            ∀ (F : Fin k → Bool),
              PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 → 1 ≤ parityCutVal (fun i => altParityFn (x i)) F
  -- Corollary 3 (`[EW18-E4]` guarded): full outer description of `P_odd^r` for positive `r_i ≥ 1`
  cor3Outer : ∀ {k : Nat} {r : Fin k → Nat},
    (∀ (i : Fin k), 1 ≤ r i) →
      ∀ (x : (i : Fin k) → Fin (r i) → Rat),
        POdd r x ↔
          (∀ (i : Fin k), POrdQ (x i)) ∧
            ∀ (F : Fin k → Bool),
              PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 0 → 1 ≤ parityCutVal (fun i => altParityFn (x i)) F
  -- `[EW18-E4]` Witness refuting empty block size `r = ![0]` in `POdd`
  ew18E4Witness : let r0 := fun (_ : Fin 1) => 0;
    let x0 := fun (_ : Fin 1) (j : Fin 0) => j.elim0;
    (¬∀ (i : Fin 1), 1 ≤ r0 i) ∧
      (∀ (x : (i : Fin 1) → Fin (r0 i) → Rat), ¬POdd r0 x) ∧
        (∀ (i : Fin 1), POrdQ (x0 i)) ∧ (parityCutVal (fun i => altParityFn (x0 i)) fun _ => false) = 0
  -- Linear `O(∑ r_i)` cost bound for `separateParity`
  separateCostLinear : ∀ {k : Nat} {r : Fin k → Nat},
    (∀ (i : Fin k), 1 ≤ r i) → separateParityCost r ≤ 8 * PNP.FMP82FullBasisFormulaCore.finSum r + 2
  -- Theorem 4: sound and complete exact linear-time parity separation for `P_even^r`
  thm4SepEven : ∀ {k : Nat} {r : Fin k → Nat},
    (∀ (i : Fin k), 1 ≤ r i) →
      ∀ (x : (i : Fin k) → Fin (r i) → Rat),
        (∀ (i : Fin k), POrdQ (x i)) →
          ((separateParity 1 fun i => altParityFn (x i)) = none ↔ PEven r x) ∧
            ∀ (F : Fin k → Bool),
              (separateParity 1 fun i => altParityFn (x i)) = some F →
                PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 ∧
                  parityCutVal (fun i => altParityFn (x i)) F < 1 ∧ ¬PEven r x
  -- Corollary 5: sound and complete exact linear-time parity separation for `P_odd^r`
  cor5SepOdd : ∀ {k : Nat} {r : Fin k → Nat},
    (∀ (i : Fin k), 1 ≤ r i) →
      ∀ (x : (i : Fin k) → Fin (r i) → Rat),
        (∀ (i : Fin k), POrdQ (x i)) →
          ((separateParity 0 fun i => altParityFn (x i)) = none ↔ POdd r x) ∧
            ∀ (F : Fin k → Bool),
              (separateParity 0 fun i => altParityFn (x i)) = some F →
                PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 0 ∧
                  parityCutVal (fun i => altParityFn (x i)) F < 1 ∧ ¬POdd r x
  -- Section 4.1 equivalence with GTSP strengthened blossom inequalities
  gtspBlossomEquiv : ∀ {k : Nat} {r : Fin k → Nat},
    (∀ (i : Fin k), 1 ≤ r i) →
      ∀ (x : (i : Fin k) → Fin (r i) → Rat),
        (∀ (F : Fin k → Bool),
            gtspStrengthenedBlossomLHS r x F ≤ ↑(PNP.FMP82FullBasisFormulaCore.finCount F) - 1 ↔
              1 ≤ parityCutVal (fun i => altParityFn (x i)) F) ∧
          (PEven r x ↔
              (∀ (i : Fin k), POrdQ (x i)) ∧
                ∀ (F : Fin k → Bool),
                  PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
                    gtspStrengthenedBlossomLHS r x F ≤ ↑(PNP.FMP82FullBasisFormulaCore.finCount F) - 1) ∧
            (POdd r x ↔
              (∀ (i : Fin k), POrdQ (x i)) ∧
                ∀ (F : Fin k → Bool),
                  PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 0 →
                    gtspStrengthenedBlossomLHS r x F ≤ ↑(PNP.FMP82FullBasisFormulaCore.finCount F) - 1)
  -- `[EW18-E2]` Repaired upper bound of Lemma 6 over `P_ord^n`
  lemma6Upper : ∀ {n : Nat} {x : Fin n → Rat},
    POrdQ x →
      let z := ratFinSum x;
      altParityFn x ≤ z ∧
        (if n % 2 = 0 then altParityFn x ≤ ↑n - z else 1 - altParityFn x ≤ ↑n - z) ∧
          min (altParityFn x) (1 - altParityFn x) ≤ gamma n z
  -- `[EW18-E3]` Constructive `cheatWitness` specification across `n = 0, 1, 2, ≥ 3`
  lemma6WitnessSpec : ∀ (n : Nat) (z : Rat),
    0 ≤ z →
      z ≤ ↑n →
        POrdQ (cheatWitness n z) ∧
          ratFinSum (cheatWitness n z) = z ∧
            min (altParityFn (cheatWitness n z)) (1 - altParityFn (cheatWitness n z)) = gamma n z ∧
              (2 ≤ n → 2⁻¹ ≤ z → z ≤ ↑n - 2⁻¹ → altParityFn (cheatWitness n z) = 2⁻¹)
  -- Lemma 6 tight minimax margin equality `max min(f_n(x), 1 - f_n(x)) = γ(n, z)`
  lemma6MinimaxMargin : ∀ (n : Nat) (z : Rat),
    0 ≤ z →
      z ≤ ↑n →
        (∃ x : Fin n → Rat, POrdQ x ∧ ratFinSum x = z ∧ min (altParityFn x) (1 - altParityFn x) = gamma n z) ∧
          ∀ (x : Fin n → Rat), POrdQ x → ratFinSum x = z → min (altParityFn x) (1 - altParityFn x) ≤ gamma n z
  -- `[EW18-E2]` & `[EW18-E3]` Concrete negative control refutation witnesses
  ew18E2E3NegControls : let xE2 : Fin 3 → Rat := vec3 1 1 ((9 : Rat) * (10 : Rat)⁻¹);
    (POrdQ xE2 ∧ 1 - (xE2 0 - (2 - xE2 1)) = 1 ∧ 1 - altParityFn xE2 = (3 : Nat) - ratFinSum xE2 ∧
        (3 : Rat) - ratFinSum xE2 < 1) ∧
      (∀ (k : Nat), ¬(k ≠ 0 ∧ k ≠ 1 ∧ -(2 : Rat)⁻¹ ≤ (2 : Rat)⁻¹ - ↑k ∧ (2 : Rat)⁻¹ - ↑k ≤ (2 : Rat)⁻¹)) ∧
        min (altParityFn (cheatWitness 1 (2 : Rat)⁻¹)) (1 - altParityFn (cheatWitness 1 (2 : Rat)⁻¹)) =
            gamma 1 (2 : Rat)⁻¹ ∧
          altParityFn (cheatWitness 2 1) = (2 : Rat)⁻¹
  -- Theorem 7 exact binarization obstruction barrier (`∑ γ(r_i, z_i) ≥ 1`)
  thm7Obstruction : ∀ {k : Nat} {r : Fin k → Nat},
    (∀ (i : Fin k), 1 ≤ r i) →
      ∀ (z : Fin k → Rat),
        (∀ (i : Fin k), 0 ≤ z i ∧ z i ≤ ↑(r i)) →
          ((∃ x : (i : Fin k) → Fin (r i) → Rat,
              (∀ (i : Fin k), POrdQ (x i) ∧ ratFinSum (x i) = z i) ∧ PEven r x ∧ POdd r x) ↔
            1 ≤ ratFinSum fun i => gamma (r i) (z i))
  -- Concrete `![1/2, 1/2, 0]` vs `![1/4, 1/2, 0]` separation & GTSP two-middle-edges cheat witness
  gtspTwoMiddleCheat : let r1 := fun (_ : Fin 3) => 1;
    let zA := vec3 (2 : Rat)⁻¹ (2 : Rat)⁻¹ 0;
    let zB := vec3 (4 : Rat)⁻¹ (2 : Rat)⁻¹ 0;
    (∃ x : (i : Fin 3) → Fin (r1 i) → Rat,
        (∀ (i : Fin 3), POrdQ (x i) ∧ ratFinSum (x i) = zA i) ∧ PEven r1 x ∧ POdd r1 x) ∧
      (∀ (r : Fin 3 → Nat),
          (∀ (i : Fin 3), 1 ≤ r i) →
            ¬∃ x : (i : Fin 3) → Fin (r i) → Rat,
              (∀ (i : Fin 3), POrdQ (x i) ∧ ratFinSum (x i) = zB i) ∧ PEven r x ∧ POdd r x) ∧
        separateParity 1 zB = some (vec3 false true false) ∧
          let rG := vec3 3 3 1;
          let xG : (i : Fin 3) → Fin (rG i) → Rat := fun i =>
            match i with
            | ⟨0, _⟩ => vec3 (2 : Rat)⁻¹ (4 : Rat)⁻¹ (4 : Rat)⁻¹
            | ⟨1, _⟩ => vec3 (2 : Rat)⁻¹ (4 : Rat)⁻¹ (4 : Rat)⁻¹
            | ⟨2, _⟩ => vec1 0;
          (∀ (i : Fin 3), POrdQ (xG i)) ∧ altParityFn (vec3 (2 : Rat)⁻¹ (2 : Rat)⁻¹ 0) = 0 ∧
            PEven rG xG ∧ POdd rG xG
  -- Exact evaluation of the minimal `B_2` parity formula
  fmp82Eval : ∀ (n : Nat),
    (PNP.FMP82FullBasisFormulaCore.parityB2Form n).eval = PNP.FMP82FullBasisFormulaCore.parityFn n
  -- Exact minimum `B_2` formula size `n` for `n`-bit parity
  fmp82MinSize : ∀ (n : Nat),
    PNP.FMP82FullBasisFormulaCore.IsMinB2FormulaSize (PNP.FMP82FullBasisFormulaCore.parityFn n) n
  -- Exact leaf count `n` of `parityB2Form n`
  fmp82LeafSize : ∀ (n : Nat),
    (PNP.FMP82FullBasisFormulaCore.parityB2Form n).leafSize = n

/-- Canonical verified instance of `ErmelWalter18ParityPolytopePackage` assembling all theorems
from the four `ErmelWalter18` modules (`0`-Mathlib, `0`-BB). -/
theorem ermelWalter18_parity_polytope_atlas : ErmelWalter18ParityPolytopePackage where
  abelDecomp := @pOrdQ_abel_decomp
  pOrdInnerOuter := @pOrdQ_iff_inConvHull_xOrd
  altParityPrefix := altParityFn_prefixVecQ
  altParityBounds := @altParityFn_bounds_of_pOrdQ
  altParityB2Bridge := @altParityFn_eq_parityFn
  stFlowPathDecomp := @stFlow_path_decomp_scaled
  stFlowProjSound := @stFlow_proj_in_pEven
  stFlowLifting := @pEven_lifts_to_stFlow
  ckRepairedEquiv := ckRepairedProj_eq_orderedFlowProj
  ew18E1Witness := ew18_e1_ck_k1_and_arc_witness
  prodConvHull := @PNP.ErmelWalter18GluingAndOuterDescTheorem.inConvHull_prod
  gluingLemma := @lemma2_gluing
  jeroslowEven := @jeroslow_even_parity_outer
  jeroslowOdd := @jeroslow_odd_parity_outer
  thm1Outer := @thm1_pEven_outer
  cor3Outer := @cor3_pOdd_outer
  ew18E4Witness := ew18_e4_r_zero_empty_witness
  separateCostLinear := @separateParityCost_linear
  thm4SepEven := @thm4_separate_even_sound_complete
  cor5SepOdd := @cor5_separate_odd_sound_complete
  gtspBlossomEquiv := @gtsp_strengthened_blossom_equiv
  lemma6Upper := @lemma6_upper_bound
  lemma6WitnessSpec := lemma6_witness_spec
  lemma6MinimaxMargin := lemma6_alternating_margin
  ew18E2E3NegControls := ew18_e2_e3_neg_controls
  thm7Obstruction := @thm7_binarization_obstruction
  gtspTwoMiddleCheat := gtsp_two_middle_edges_cheat
  fmp82Eval := PNP.FMP82FullBasisFormulaCore.eval_parityB2Form
  fmp82MinSize := PNP.FMP82FullBasisFormulaCore.parity_exact_b2_size
  fmp82LeafSize := PNP.FMP82FullBasisFormulaCore.leafSize_parityB2Form

/-- Ground executable and structural sanity witnesses evaluated directly across `[EW18-E1..E4]`,
`altParityFn`, `separateParity`, `gamma`, and `FMP82FullBasisFormulaCore.parityB2Form`. -/
theorem ermelWalter18_ground_sanity_checks :
    isValidArc (fun _ => 1) ⟨0, Nat.zero_lt_one⟩ false 1 = false ∧
    isValidArc (fun _ => 2) ⟨0, Nat.zero_lt_one⟩ false 2 = true ∧
    altParityFn (prefixVecQ 4 3) = 1 ∧
    altParityFn (prefixVecQ 4 2) = 0 ∧
    separateParity 1 (vec3 (4 : Rat)⁻¹ (2 : Rat)⁻¹ 0) = some (vec3 false true false) ∧
    altParityFn (cheatWitness 2 1) = (2 : Rat)⁻¹ ∧
    (PNP.FMP82FullBasisFormulaCore.parityB2Form 4).leafSize = 4 ∧
    PNP.FMP82FullBasisFormulaCore.IsMinB2FormulaSize (PNP.FMP82FullBasisFormulaCore.parityFn 4) 4 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using altParityFn_prefixVecQ 4 3 (by decide)
  · simpa using altParityFn_prefixVecQ 4 2 (by decide)
  · exact gtsp_two_middle_edges_cheat.2.2.1
  · exact ew18_e2_e3_neg_controls.2.2.2
  · exact PNP.FMP82FullBasisFormulaCore.leafSize_parityB2Form 4
  · exact PNP.FMP82FullBasisFormulaCore.parity_exact_b2_size 4

/-- Unified cross-module synthesis: for positive block widths `r_i ≥ 1` (`1 ≤ k`), an ordered
point `x` lies in `P_even^r` iff `separateParity 1 (altParityFn ∘ x) = none`, iff all GTSP
strengthened odd-set blossom inequalities hold, iff `x` lifts to a conserved `s`-`t` flow in `D`;
furthermore, if block sums `z_i = ∑_j x_{i,j}` satisfy `∑ γ(r_i, z_i) < 1` and `z_i ∈ [0, r_i]`,
no ordered vector with those sums can cheat both `PEven r` and `POdd r` simultaneously. -/
theorem ermelWalter18_unified_parity_synthesis {k : Nat} (hk : 1 ≤ k) {r : Fin k → Nat}
    (hr : ∀ i, 1 ≤ r i) (x : (i : Fin k) → Fin (r i) → Rat) (hx : ∀ i, POrdQ (x i)) :
    (PEven r x ↔ separateParity 1 (fun i => altParityFn (x i)) = none) ∧
    (PEven r x ↔
      ∀ F : Fin k → Bool,
        PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
        gtspStrengthenedBlossomLHS r x F ≤ (PNP.FMP82FullBasisFormulaCore.finCount F : Rat) - 1) ∧
    (PEven r x → ∃ y, IsSTFlow hk r y ∧ orderedFlowProj r y = x) ∧
    (∀ z : Fin k → Rat,
      (∀ i, 0 ≤ z i ∧ z i ≤ (r i : Rat)) →
      ratFinSum (fun i => gamma (r i) (z i)) < 1 →
      ¬ (∀ i, ratFinSum (x i) = z i) ∨ ¬ (PEven r x ∧ POdd r x)) := by
  refine ⟨((thm4_separate_even_sound_complete hr x hx).1).symm, ?_, ?_, ?_⟩
  · constructor
    · intro hpe F hF
      exact (((gtsp_strengthened_blossom_equiv hr x).2.1.mp hpe).2 F hF)
    · intro hall
      exact (gtsp_strengthened_blossom_equiv hr x).2.1.mpr ⟨hx, hall⟩
  · intro hpe
    exact pEven_lifts_to_stFlow hk r hpe
  · intro z hz hgam
    by_cases hsum : ∀ i, ratFinSum (x i) = z i
    · right
      intro hboth
      have hge := (thm7_binarization_obstruction hr z hz).mp ⟨x, fun i => ⟨hx i, hsum i⟩, hboth.1, hboth.2⟩
      grind
    · left
      exact hsum

end PNP.ErmelWalter18ParityPolytopeAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DRMNPRMonotoneLiftingKRWCore
import PNP.MeirStrongCompositionKRWCore
import PNP.WuMihajlinSofronovaTopANDCore
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.DinurMeirTopDownFormulaDepth
import PNP.Hastad98AndreevCubicFormulaLBTheorem
import PNP.GrandBarrierSynthesis
import PNP.KRWFormulaDepthHorizonAtlas

/-!
# Strong KRW Composition, Lifting, and Top-`AND` Formula-Depth Synthesis Atlas

This module synthesizes three complementary frontiers of Boolean formula depth and
Karchmer–Wigderson (KW) composition complexity, bridging them directly into our existing
monotone/non-monotone KRW barrier, top-down Khrapchenko potential, Håstad–Andreev shrinkage,
and grand complexity-barrier stacks:

1. **Lifting-Based Monotone & Semi-Monotone `KRW` (`DRMNPRMonotoneLiftingKRWCore`):**
   Following de Rezende, Meir, Nordström, Pitassi, & Robere (*FOCS* 2020,
   `doi:10.1109/focs46700.2020.00013`; *Comput. Complex.* 2024,
   `doi:10.1007/s00037-024-00250-7`, `arXiv:2007.02740`), exact multiplicative query composition
   `D^{dt}(f ⋄ g) = D^{dt}(f) · D^{dt}(g)` and exact additive relational direct sum
   `D^{dt}(R₁ × R₂) = D^{dt}(R₁) + D^{dt}(R₂)` lift via Göös–Pitassi–Watson indexing gadgets to
   matching communication upper and lower bounds, monotone `KW^+` lifting composition
   `mKW(f) ⋄ (R ∘ Ind)`, and semi-monotone `mKW(f) ⋄ U_k` bounds instantiated on `PyrGen(h, M^5)`.
2. **Strong Composition Obstacle 2 Paired with Live Obstacle 1 (`MeirStrongCompositionKRWCore`):**
   Following Or Meir (*FOCS* 2023, `doi:10.1109/focs57990.2023.00064`; *SICOMP* 2025,
   `doi:10.1137/23m158615x`, `arXiv:2306.00615`) and Chukhin, Kulikov, & Mihajlin (2024,
   `arXiv:2410.10189`), we establish the five-tier `0`-bit reduction hierarchy
   `KW(f ⋄ g) ≤ KW_f ⊛ KW_g ≤ KW_f ⊛ MUX_s^{shared} ≤ KW_f ⊛ MUX_s^{ind} ≤ KW_f ⋄ U_s`,
   unconditional `MUX_s` upper (`≤ 2s`) and Shannon lower bounds, and pair live **Obstacle 1**
   (`KRWMonotoneVsNonMonotoneBarrier.strong_kw_comp_reduction_blocked`) directly with
   **Obstacle 2A** (`shared_mux_forbids_inconsistent_blocks`) and **Obstacle 2B**
   (`strong_mux_collapses_on_dict_table`) alongside the parity escape and honest conditional bridge
   `StrongKRWConjecture ∧ Obstacle1ReductionHypothesis → KRWConjecture ∧ P ⊄ NC¹` (without
   overclaiming full non-monotone `D(f ⋄ g)`).
3. **Top-`AND` Well-Mixed Formula Depth `(4 - o(1)) log n` (`WuMihajlinSofronovaTopANDCore`):**
   Following Mihajlin & Sofronova (*MFCS* 2022, `ECCC:TR22-033`) and Hao Wu (2024,
   `arXiv:2404.15613`), we prove explicit Walsh–Hadamard / Lindsey bent well-mixed bounds,
   unconditional `E_2` shrinkage dichotomy eliminating the `q · √L` hole for single-literal-free
   conjuncts, and the strict top-`AND` formula-depth tightening
   `(3 - o(1)) log n → (3 + α/2 - o(1)) log n → (4 - o(1)) log n` for `0 < α < 2 - o(1)`
   contrasted against the sharp `α = 2` `2^(2n)`-clause CNF collapse (`≤ 2n + ⌈log₂(2n)⌉`).

## Scope Comparison with `cslib-frontier`

This atlas and its three core modules have zero overlap with
`https://github.com/cslib-community/cslib-frontier`, whose formula modules cover classical
unrestricted formula shrinkage and Andreev/Subbotovskaya bounds
(`Formula/Subbotovskaya.lean`, `Formula/Andreev.lean`, `Formula/PseudorandomShrinkage.lean`)
and one-out-of-many primitives (`OneOut*.lean`). None of the following are present there:
exact query-composition / direct-sum GPW lifting for `KW^+`, Meir's strong composition
`KW_f ⊛ KW_g` / `KW_f ⊛ MUX_s^{shared}` Obstacles 1 + 2 pairing, bent well-mixed matrices,
or the top-`AND` `(4 - o(1)) log n` depth tightening and sharp `α = 2` CNF collapse.
-/

namespace PNP.StrongKRWAndFormulaDepthAtlas

open PNP.FiniteSearch (Assignment Formula)
open PNP.MonotoneKWAndRazborovBarrier (KWProtocol)
open PNP.TreeCPDensityCore (XDom YDom tri tri_pos)
open PNP.MonotoneNCHierarchyCore (pyrGenVars pyrGenEval)
open PNP.SecondOrderBoundedArith (InNC1 InBM_P)
open PNP.ConstructiveKarpLipton (Word InPPoly diagonalHardLang)
open PNP.KRWBlockCompositionCore
  (CommProtocol blockComp blockIdx blockOff NonConstant
    minDeMorganDepth minDeMorganLeafSize SolvesKW relComp)
open PNP.UniversalRelationKRWLowerBound (compUnivPromise SolvesCompUnivRel khrapchenkoEdges)
open PNP.MultiplexorAndKRWToPNotInNC1 (KRWConjecture muxFn muxFormula natToMsbAssign)
open PNP.KRWMonotoneVsNonMonotoneBarrier
  (IsMonotone monoCompDomainA monoCompDomainB kwMonoRel kwProtocolLeafCount
    or2Fn xor2Fn witnessX witnessY strongKWCompRel strongKWComp
    strong_kw_comp_reduction_blocked KRWFrontierAtlas krw_direct_sum_and_nc1_frontier_atlas)
open PNP.DinurMeirTopDownFormulaDepth
  (khrapchenkoPotential khrapchenko_blockComp_leafSize_lb
    khrapchenko_blockComp_depth_lb)
open PNP.SemiMonotoneKRWComposition (minMonoDepth SolvesSemiMonoUniv)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth liftedFn liftedRel HasCCCost HasRelCCCost)
open PNP.Hastad98FormulaShrinkCore
  (DMFormula minLeafSize restrictEval restrExpect parityFn andreevFn andreevFixed)
open PNP.Hastad98AndreevCubicFormulaLBTheorem
  (hastad98_shrinkage_exponent_eq_two hastad98_andreev_near_cubic_formula_lb)
open PNP.KRWFormulaDepthHorizonAtlas
  (KRWGMWWHorizonAtlas krw_gmww_monotone_depth_horizon_atlas)
open PNP.DRMNPRMonotoneLiftingKRWCore
  (minDTDepth minRelDTDepth relDirectSum SolvesKWPlusComp leftSlice rightSlice
    composeQueryDT seqQueryDT and2Fn or2DT and2DT
    dtDepth_blockComp_eq dtDepth_relDirectSum_eq
    drmnpr_lifted_blockComp_cc_lb drmnpr_lifted_blockComp_cc_ub
    drmnpr_lifted_directSum_cc_lb drmnpr_lifted_directSum_cc_ub
    drmnpr_monotone_kw_lifting_composition drmnpr_semi_monotone_lifting_krw
    drmnpr_pyrGen_semi_monotone_depth_lb drmnpr_query_comp_sharpness_decide)
open PNP.MeirStrongCompositionKRWCore
  (evalTable tableOfFn packMuxInput SolvesMuxRel SolvesStrongMuxShared SolvesStrongMuxInd
    strongMuxIndPromise obs2AliceInput obs2BobInput dictFn StrongKRWConjecture
    Obstacle1ReductionHypothesis
    strongKWComp_reduces_to_strongMuxShared strongMuxShared_reduces_to_strongMuxInd
    strongMuxInd_reduces_to_compUnivRel strongKWComp_depth_le_add
    strongMuxShared_outer_projection strongMuxShared_inner_shannon_lb
    strongKWComp_parity_khrapchenko_lb strongKWComp_xor_parity_exact_lb
    krw_obstacle1_and_obstacle2_pairing meir_mux_gadget_sharpness_decide)
open PNP.WuMihajlinSofronovaTopANDCore
  (TopANDFormula topANDCnfCollapse topAND_cnf_collapse innerProdFn zeroRows
    wu_allFns_balanced_wellMixed wu_allFns_bent_wellMixed wu_bent_heavy_rows_le
    NoSingleLitConjunct topAND_e2_shrinkage_dichotomy topAND_near_four_log_depth_lb
    topAND_depth_four_minus_o1 topAND_beats_any_sub4_exponent
    msw_topAND_exponent_comparison wms_sharpness_decide)
open PNP.Hastad98RestrictionShrink2Core (centDepth)

/-! ## Section 1: Pillar 1 — dRMNPR Lifting-Based Monotone & Semi-Monotone KRW Package -/

/-- Pillar 1 package collecting the exact query composition and direct-sum identities,
GPW-lifted communication upper/lower bounds, monotone `KW^+` lifting composition, and
semi-monotone `PyrGen` depth lower bounds from `DRMNPRMonotoneLiftingKRWCore`. -/
structure DRMNPRLiftingKRWPackage : Prop where
  -- Exact multiplicative query composition `D^{dt}(f ⋄ g) = D^{dt}(f) · D^{dt}(g)`.
  query_blockComp_exact :
    ∀ {m k : Nat}, 0 < k → ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
      minDTDepth (blockComp f g) = minDTDepth f * minDTDepth g
  -- Exact additive relational direct sum `D^{dt}(R₁ × R₂) = D^{dt}(R₁) + D^{dt}(R₂)`.
  query_directSum_exact :
    ∀ {m k : Nat} {α β : Type} (R₁ : Assignment m → α → Prop) (hR₁ : ∀ x, ∃ a, R₁ x a)
      (R₂ : Assignment k → β → Prop) (hR₂ : ∀ y, ∃ b, R₂ y b),
      minRelDTDepth (relDirectSum R₁ R₂) (fun xy => ⟨(Classical.choose (hR₁ (leftSlice xy)),
        Classical.choose (hR₂ (rightSlice xy))),
        Classical.choose_spec (hR₁ (leftSlice xy)),
        Classical.choose_spec (hR₂ (rightSlice xy))⟩) =
      minRelDTDepth R₁ hR₁ + minRelDTDepth R₂ hR₂
  -- GPW-lifted multiplicative communication lower bound for `(f ⋄ g) ∘ Ind_{M^5}^{m·k}`.
  lifted_blockComp_lb :
    ∀ {m k M c : Nat}, 1 ≤ m → 1 ≤ k → 256 * (m * k) ≤ M →
      ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
        HasCCCost (liftedFn (blockComp f g) (M ^ 5)) c →
        minDTDepth f * minDTDepth g * Nat.log 2 (M ^ 5) ≤ 12 * c
  -- GPW-lifted multiplicative communication upper bound for `(f ⋄ g) ∘ Ind_{gsz}^{m·k}`.
  lifted_blockComp_ub :
    ∀ {m k gsz : Nat}, 0 < k → 0 < gsz →
      ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
        HasCCCost (liftedFn (blockComp f g) gsz)
          ((minDTDepth f * minDTDepth g) * (Nat.log 2 gsz + 2))
  -- GPW-lifted additive direct-sum communication lower bound for `(R₁ × R₂) ∘ Ind_{M^5}^{m+k}`.
  lifted_directSum_lb :
    ∀ {m k M c : Nat} {α β : Type}, 1 ≤ m + k → 256 * (m + k) ≤ M →
      ∀ (R₁ : Assignment m → α → Prop) (hR₁ : ∀ x, ∃ a, R₁ x a)
        (R₂ : Assignment k → β → Prop) (hR₂ : ∀ y, ∃ b, R₂ y b),
        HasRelCCCost (liftedRel (relDirectSum R₁ R₂) (M ^ 5)) c →
        (minRelDTDepth R₁ hR₁ + minRelDTDepth R₂ hR₂) * Nat.log 2 (M ^ 5) ≤ 12 * c
  -- Monotone `KW^+` lifting composition: `0`-bit monotone reduction + outer/inner projections.
  monotone_kw_plus_lifting :
    ∀ {m k n M : Nat} {α β Out : Type},
      0 < k → 1 ≤ m + k → 256 * (m + k) ≤ M → 1 ≤ n → 256 * n ≤ M →
      ∀ (f : Assignment m → Bool), IsMonotone f → NonConstant f →
      ∀ (g : Assignment k → Bool), IsMonotone g → NonConstant g →
      ∀ (R₁ : Assignment m → α → Prop) (hR₁ : ∀ x, ∃ a, R₁ x a)
        (R₂ : Assignment k → β → Prop) (hR₂ : ∀ y, ∃ b, R₂ y b)
        (R : Assignment n → Out → Prop) (hR : ∀ z, ∃ o, R z o),
        (∀ π : KWProtocol (m * k), π.SolvesMonoKW (blockComp f g) →
          ∃ p : CommProtocol (Assignment m × (Fin m → Assignment k))
              (Assignment m × (Fin m → Assignment k)) (Fin m × Fin k),
            p.depth ≤ π.depth ∧ p.leafCount ≤ kwProtocolLeafCount π ∧
            p.SolvesRel (fun ax by_ => monoCompDomainA f g ax ∧ monoCompDomainB f g by_)
              (relComp (fun a b i => kwMonoRel a b i) (fun u v j => kwMonoRel u v j))) ∧
        (∀ p : CommProtocol (Assignment m × (Fin m → XDom n (M ^ 5)))
            (Assignment m × (Fin m → YDom n (M ^ 5))) (Fin m × Out),
          SolvesKWPlusComp f R p →
          minMonoDepth f ≤ p.depth ∧ minRelDTDepth R hR * Nat.log 2 (M ^ 5) ≤ 12 * p.depth)
  -- Semi-monotone `mKW(f) ⋄ U_k` additive depth lower bound.
  semi_monotone_krw :
    ∀ {m k : Nat}, 0 < m → 0 < k →
      ∀ (f : Assignment m → Bool), IsMonotone f → NonConstant f →
      ∀ p : CommProtocol ((Fin m → Assignment k) × Assignment m)
          ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k)),
        SolvesSemiMonoUniv f k p →
        minMonoDepth f + 4 * k ≤
          4 * p.depth + 4 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 5
  -- Concrete `mKW(PyrGen(h, M^5)) ⋄ U_k` lifted depth lower bound.
  pyrGen_semi_monotone_lb :
    ∀ (h M k : Nat) (hh : 4 ≤ h) (hM : 256 * tri h ≤ M) (_hk : 0 < k)
      (p : CommProtocol ((Fin (pyrGenVars h (M ^ 5)) → Assignment k) ×
          Assignment (pyrGenVars h (M ^ 5)))
        ((Fin (pyrGenVars h (M ^ 5)) → Assignment k) ×
          Assignment (pyrGenVars h (M ^ 5)))
        (Option (Fin (pyrGenVars h (M ^ 5)) × Fin k))),
      SolvesSemiMonoUniv
        (pyrGenEval h (M ^ 5) (by omega)
          (Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega))) k p →
      (h - 1) * Nat.log 2 M + 8 * k ≤
        8 * p.depth +
          8 * ((8 * (pyrGenVars h (M ^ 5) / k) + 8) *
            (Nat.clog 2 (pyrGenVars h (M ^ 5)) + 3)) + 10

/-- Unconditional verification of Pillar 1 (`DRMNPRLiftingKRWPackage`). -/
theorem drmnpr_lifting_krw_package : DRMNPRLiftingKRWPackage where
  query_blockComp_exact hk f g := dtDepth_blockComp_eq hk f g
  query_directSum_exact R₁ hR₁ R₂ hR₂ := by
    simpa using dtDepth_relDirectSum_eq R₁ R₂ hR₁ hR₂
  lifted_blockComp_lb hm hk hM f g hcc := drmnpr_lifted_blockComp_cc_lb hm hk hM f g hcc
  lifted_blockComp_ub hk hgsz f g := drmnpr_lifted_blockComp_cc_ub hk hgsz f g
  lifted_directSum_lb hmk hM R₁ hR₁ R₂ hR₂ hcc :=
    drmnpr_lifted_directSum_cc_lb hmk hM R₁ R₂ hR₁ hR₂ hcc
  monotone_kw_plus_lifting hk hmk hMmk hn hMn f hfM hfN g hgM hgN R₁ hR₁ R₂ hR₂ R hR :=
    let h := drmnpr_monotone_kw_lifting_composition hk hmk hMmk hn hMn f hfM hfN g hgM hgN
      R₁ hR₁ R₂ hR₂ R hR
    ⟨h.1, h.2.2⟩
  semi_monotone_krw hm hk f hfM hfN p hsol :=
    drmnpr_semi_monotone_lifting_krw hm hk f hfM hfN p hsol
  pyrGen_semi_monotone_lb h M k hh hM hk p hsol :=
    drmnpr_pyrGen_semi_monotone_depth_lb h M k hh hM hk p hsol

/-! ## Section 2: Pillar 2 — Meir Strong Composition Obstacles 1 + 2 Pairing Package -/

/-- Pillar 2 package uniting Meir's five-tier `0`-bit strong-composition reduction hierarchy,
outer/inner projections, direct pairing of live Obstacle 1 (`strong_kw_comp_reduction_blocked`)
with Obstacles 2A/2B (`shared_mux_forbids_inconsistent_blocks`, `strong_mux_collapses_on_dict_table`),
the Khrapchenko / parity escape, and the honest conditional bridge to `P ⊄ NC¹`. -/
structure MeirStrongCompositionPackage : Prop where
  -- `0`-bit chain: `KW_f ⊛ KW_g ≤ KW_f ⊛ MUX_s^{shared} ≤ KW_f ⊛ MUX_s^{ind} ≤ KW_f ⋄ U_s`.
  zero_bit_reduction_hierarchy :
    (∀ {m s : Nat} (f : Assignment m → Bool) (g : Assignment s → Bool)
        (p : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
          (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s)),
      SolvesStrongMuxShared f p →
      ∃ π : CommProtocol (Assignment (m * s)) (Assignment (m * s)) (Fin m × Fin s),
        π.depth = p.depth ∧ π.leafCount = p.leafCount ∧ strongKWComp f g π) ∧
    (∀ {m s : Nat} (f : Assignment m → Bool)
        (p : CommProtocol ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s))
          ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s)) (Fin m × Fin s)),
      SolvesStrongMuxInd f p →
      ∃ q : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
          (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s),
        q.depth = p.depth ∧ q.leafCount = p.leafCount ∧ SolvesStrongMuxShared f q) ∧
    (∀ {m s : Nat}, 0 < m → 0 < s → ∀ (f : Assignment m → Bool)
        (p : CommProtocol ((Fin m → Assignment s) × Assignment m)
          ((Fin m → Assignment s) × Assignment m) (Option (Fin m × Fin s))),
      SolvesCompUnivRel f s p →
      ∃ q : CommProtocol ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s))
          ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s)) (Fin m × Fin s),
        q.depth = p.depth ∧ q.leafCount = p.leafCount ∧
        q.SolvesRel (strongMuxIndPromise f)
          (fun ax by_ ans => ax.2 ans.1 ans.2 ≠ by_.2 ans.1 ans.2))
  -- Additive upper bound `D(KW_f ⊛ KW_g) ≤ D(f) + D(g)` and outer/inner projections on `KW_f ⊛ MUX`.
  upper_and_projections :
    (∀ {m k : Nat}, 0 < m → 0 < k → ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
      ∃ π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k),
        π.depth ≤ minDeMorganDepth f + minDeMorganDepth g ∧ strongKWComp f g π) ∧
    (∀ {m s : Nat}, 0 < m → 0 < s → ∀ (f : Assignment m → Bool)
        (p : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
          (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s)),
      SolvesStrongMuxShared f p → minDeMorganDepth f ≤ p.depth) ∧
    (∀ {m s : Nat}, 0 < s → ∀ (f : Assignment m → Bool), NonConstant f →
        ∀ (p : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
          (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s)),
      SolvesStrongMuxShared f p → 2 ^ s ≤ p.leafCount * (Nat.clog 2 (s + 1) + 5))
  -- Direct pairing of Obstacle 1, Obstacle 2A, Obstacle 2B, `MUX_s` bounds, and conditional `P ⊄ NC¹`.
  obstacle1_and_obstacle2_pairing :
    (∃ (π : CommProtocol (Assignment (2 * 2)) (Assignment (2 * 2)) (Fin (2 * 2))),
      SolvesKW π (blockComp or2Fn xor2Fn) ∧
      blockComp or2Fn xor2Fn witnessX = true ∧
      blockComp or2Fn xor2Fn witnessY = false ∧
      let e := π.run witnessX witnessY
      let ans := (blockIdx (by decide : 0 < 2) e, blockOff (by decide : 0 < 2) e)
      witnessX e ≠ witnessY e ∧ ¬ strongKWCompRel xor2Fn witnessX witnessY ans) ∧
    (compUnivPromise or2Fn obs2AliceInput obs2BobInput ∧
      (∀ i : Fin 2, obs2AliceInput.2 i ≠ obs2BobInput.2 i →
        obs2AliceInput.1 i ≠ obs2BobInput.1 i) ∧
      (¬ ∃ T : Assignment (2 ^ 2),
        (∀ i : Fin 2, evalTable T (obs2AliceInput.1 i) = obs2AliceInput.2 i) ∧
        (∀ i : Fin 2, evalTable T (obs2BobInput.1 i) = obs2BobInput.2 i))) ∧
    (∀ {m s : Nat}, 0 < m → ∀ (hs : 0 < s) (f : Assignment m → Bool),
      ∃ π : CommProtocol (Assignment (m * s)) (Assignment (m * s)) (Fin m × Fin s),
        π.depth ≤ minDeMorganDepth f ∧ strongKWComp f (dictFn hs) π) ∧
    (∀ {s : Nat}, 0 < s →
      (∃ p : CommProtocol (Assignment (2 ^ s) × Assignment s)
          (Assignment (2 ^ s) × Assignment s) (Fin s),
        p.depth ≤ 2 * s ∧ p.leafCount ≤ 4 ^ s ∧ SolvesMuxRel s p) ∧
      (∀ p : CommProtocol (Assignment (2 ^ s) × Assignment s)
          (Assignment (2 ^ s) × Assignment s) (Fin s),
        SolvesMuxRel s p → 2 ^ s ≤ p.leafCount * (Nat.clog 2 (s + 1) + 5))) ∧
    (StrongKRWConjecture → Obstacle1ReductionHypothesis →
      KRWConjecture ∧ (∃ L : Word → Bool, InBM_P L ∧ ¬ InNC1 L))
  -- Unconditional Khrapchenko / parity escape for `KW_f ⊛ KW_g` (matching Dinur–Meir).
  parity_khrapchenko_escape :
    (∀ {m k K : Nat}, 0 < m → 0 < k →
      ∀ (f : Assignment m → Bool) (A₀ B₀ : Finset (Assignment m)),
        A₀.Nonempty → B₀.Nonempty →
        (∀ a ∈ A₀, f a = true) → (∀ b ∈ B₀, f b = false) →
        K * A₀.card * B₀.card ≤ (khrapchenkoEdges A₀ B₀).card ^ 2 →
        ∀ π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k),
          strongKWComp f (PNP.MonotoneKWAndRazborovBarrier.parityFn k) π →
          Nat.clog 2 (K * k ^ 2) ≤ π.depth) ∧
    (∀ (k₁ k₂ : Nat)
        (π : CommProtocol (Assignment (2 ^ k₁ * 2 ^ k₂)) (Assignment (2 ^ k₁ * 2 ^ k₂))
          (Fin (2 ^ k₁) × Fin (2 ^ k₂))),
      strongKWComp (PNP.MonotoneKWAndRazborovBarrier.parityFn (2 ^ k₁))
        (PNP.MonotoneKWAndRazborovBarrier.parityFn (2 ^ k₂)) π →
      2 * (k₁ + k₂) ≤ π.depth)

/-- Unconditional verification of Pillar 2 (`MeirStrongCompositionPackage`). -/
theorem meir_strong_composition_package : MeirStrongCompositionPackage where
  zero_bit_reduction_hierarchy :=
    ⟨fun f g p hp => strongKWComp_reduces_to_strongMuxShared f g p hp,
     fun f p hp => strongMuxShared_reduces_to_strongMuxInd f p hp,
     fun hm hs f p hp => strongMuxInd_reduces_to_compUnivRel hm hs f p hp⟩
  upper_and_projections :=
    ⟨fun hm hk f g => strongKWComp_depth_le_add hm hk f g,
     fun hm hs f p hp => strongMuxShared_outer_projection hm hs f p hp,
     fun hs f hf p hp => strongMuxShared_inner_shannon_lb hs f hf p hp⟩
  obstacle1_and_obstacle2_pairing := krw_obstacle1_and_obstacle2_pairing
  parity_khrapchenko_escape :=
    ⟨fun hm hk f A₀ B₀ hAne hBne hA₀ hB₀ hK π hπ =>
      strongKWComp_parity_khrapchenko_lb hm hk f A₀ B₀ hAne hBne hA₀ hB₀ hK π hπ,
     fun k₁ k₂ π hπ => strongKWComp_xor_parity_exact_lb k₁ k₂ π hπ⟩

/-! ## Section 3: Pillar 3 — Mihajlin–Sofronova & Wu Top-`AND` `(4 - o(1)) log n` Package -/

/-- Pillar 3 package collecting the explicit Walsh–Hadamard / Lindsey bent well-mixed bounds,
the `E_2` shrinkage dichotomy for single-literal-free conjuncts, the unconditional
`(4 - o(1)) log n` top-`AND` depth lower bound, the quantitative comparison against Håstad–Andreev
`(3 - o(1)) log n`, and the sharp `α = 2` `2^(2n)`-clause CNF collapse. -/
structure TopANDFormulaDepthPackage : Prop where
  -- Explicit bent inner-product product well-mixed bound (`∏ |zeroRows| ≤ 2 ^ s`).
  bent_well_mixed_bound :
    ∀ {r s : Nat} (Z : Finset (Assignment (2 * r) → Assignment (2 * r))),
      (2 ^ (2 * r)) ^ (2 ^ (2 * r)) ≤ 2 ^ s * Z.card →
      (∏ x ∈ Finset.univ.filter (fun x : Assignment (2 * r) =>
          (zeroRows (innerProdFn r) Z x).Nonempty),
        (zeroRows (innerProdFn r) Z x).card) ≤ 2 ^ s
  -- Heavy-row threshold bound (`|{x : P ≤ |zeroRows x|}| · log₂ P ≤ s`).
  bent_heavy_rows_bound :
    ∀ {r s P : Nat}, 2 ≤ P →
      ∀ (Z : Finset (Assignment (2 * r) → Assignment (2 * r))),
        (2 ^ (2 * r)) ^ (2 ^ (2 * r)) ≤ 2 ^ s * Z.card →
        (Finset.univ.filter fun x : Assignment (2 * r) =>
          P ≤ (zeroRows (innerProdFn r) Z x).card).card * Nat.log 2 P ≤ s
  -- Unconditional `E_2` shrinkage dichotomy eliminating the `q · √L` hole for `TopANDFormula`.
  topAND_e2_dichotomy :
    ∀ {K m dTop dSub : Nat}, 4 ≤ K → 4 * K ≤ m →
      ∀ {f : (Fin K → Bool) → Bool}, NoSingleLitConjunct f →
      ∀ (Φ : TopANDFormula (K * m) dTop dSub),
        (∀ z : Fin (K * m) → Bool, Φ.toDMFormula.eval z = andreevFixed K m f z) →
        let p : ℝ := (Real.log (2 * (K : ℝ)) + 1) / (m : ℝ)
        let q : ℝ := p / (1 - p)
        (1 < 120 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q * Real.sqrt ((2 ^ dSub : Nat) : ℝ)) ∨
        ((minLeafSize f : ℝ) / 2 ≤
          60 * ((centDepth (2 ^ dSub) : ℝ) + 1) * q ^ 2 * ((2 ^ (dTop + dSub) : Nat) : ℝ))
  -- Quantitative `(4 - o(1)) log n` depth bound (`4k ≤ (2k - 1) + dSub + 6 log₂ k + 42`).
  topAND_near_four_log_depth :
    ∀ {k : Nat}, 11 ≤ k →
      let m : Nat := 2 ^ k / (2 * k)
      let n : Nat := (2 * k) * m
      2 ^ k / 2 ≤ n ∧ n ≤ 2 ^ k ∧
      ∃ f : (Fin (2 * k) → Bool) → Bool,
        NoSingleLitConjunct f ∧
        ∀ {dSub : Nat} (Φ : TopANDFormula n (2 * k - 1) dSub),
          (∀ z : Fin n → Bool, Φ.toDMFormula.eval z = andreevFixed (2 * k) m f z) →
          4 * k ≤ (2 * k - 1) + dSub + 6 * Nat.log 2 k + 42
  -- Full three-regime exponent comparison (`3 log n < (3 + α/2) log n < 4 log n`) + `α = 2` collapse.
  exponent_hierarchy_and_alpha2_collapse :
    (∀ (k : Nat), 8 ≤ k →
      let m : Nat := 2 ^ k / k
      let n : Nat := 2 ^ k + k * m
      (n : ℝ) ^ 3 / ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) ≤
        (minLeafSize (andreevFn k m) : ℝ)) ∧
    (∀ α : ℝ, 0 < α → α < 2 → 3 < 3 + α / 2 ∧ 3 + α / 2 < 4) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ (k : Nat), 11 ≤ k ∧
        let m : Nat := 2 ^ k / (2 * k)
        let n : Nat := (2 * k) * m
        ∃ f : (Fin (2 * k) → Bool) → Bool,
          NoSingleLitConjunct f ∧
          ∀ {dSub : Nat} (Φ : TopANDFormula n (2 * k - 1) dSub),
            (∀ z : Fin n → Bool, Φ.toDMFormula.eval z = andreevFixed (2 * k) m f z) →
            (4 - ε) * Real.logb 2 (n : ℝ) < (((2 * k - 1) + dSub : Nat) : ℝ)) ∧
    (∀ {n : Nat} (F : Assignment (2 * n) → Bool),
      (topANDCnfCollapse F).toDMFormula.depth ≤ 2 * n + (Nat.log2 (2 * n) + 1) ∧
      ∀ x : Assignment (2 * n), (topANDCnfCollapse F).toDMFormula.eval x = F x)

/-- Unconditional verification of Pillar 3 (`TopANDFormulaDepthPackage`). -/
theorem topAND_formula_depth_package : TopANDFormulaDepthPackage where
  bent_well_mixed_bound Z hZ := wu_allFns_bent_wellMixed Z hZ
  bent_heavy_rows_bound hP Z hZ := wu_bent_heavy_rows_le hP Z hZ
  topAND_e2_dichotomy hK hm _ hf Φ hcomp :=
    topAND_e2_shrinkage_dichotomy hK hm hf Φ hcomp
  topAND_near_four_log_depth hk := topAND_depth_four_minus_o1 hk
  exponent_hierarchy_and_alpha2_collapse := msw_topAND_exponent_comparison

/-! ## Section 4: Master Synthesis Atlas & Live-Repository Bridge -/

/-- Master synthesis atlas uniting the three new Wave-8 pillars (`DRMNPRLiftingKRWPackage`,
`MeirStrongCompositionPackage`, `TopANDFormulaDepthPackage`) with the existing live repository
horizontals (`KRWGMWWHorizonAtlas`, `KRWFrontierAtlas`, Dinur–Meir compositional Khrapchenko,
Håstad's exact `Γ = 2` shrinkage exponent, and `GrandBarrierSynthesis` constructive separations). -/
structure StrongKRWAndFormulaDepthMasterAtlas : Prop where
  -- Pillar 1: dRMNPR query-to-communication lifting & monotone/semi-monotone KRW.
  drmnpr : DRMNPRLiftingKRWPackage
  -- Pillar 2: Meir strong composition Obstacles 1 + 2 pairing & conditional `P ⊄ NC¹`.
  meir : MeirStrongCompositionPackage
  -- Pillar 3: Mihajlin–Sofronova & Wu top-`AND` `(4 - o(1)) log n` & sharp `α = 2` collapse.
  topAND : TopANDFormulaDepthPackage
  -- Live bridge 1: existing `KRWGMWWHorizonAtlas` & `KRWFrontierAtlas`.
  krw_horizon_bridge : KRWGMWWHorizonAtlas ∧ KRWFrontierAtlas
  -- Live bridge 2: Dinur–Meir arbitrary-`(f, g)` compositional Khrapchenko depth bound.
  dinur_meir_bridge :
    ∀ {m k : Nat}, 0 < m → 0 < k →
      ∀ (f : Assignment m → Bool) (g : Assignment k → Bool)
        (A_f B_f : Finset (Assignment m)) (G₁ G₀ : Finset (Assignment k)),
        (∀ a ∈ A_f, f a = true) → (∀ b ∈ B_f, f b = false) →
        (∀ u ∈ G₁, g u = true) → (∀ v ∈ G₀, g v = false) →
        ∀ (K : Nat), (K : ℚ) ≤ khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ →
        Nat.clog 2 K ≤ minDeMorganDepth (blockComp f g)
  -- Live bridge 3: Håstad 1998 exact shrinkage exponent `Γ = 2` (`Hastad98AndreevCubicFormulaLBTheorem`).
  hastad98_shrinkage_bridge :
    (∀ {n : Nat} (φ : DMFormula n) {p : ℝ}, 0 < p → p ≤ 1 →
      restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ)) ≤
        (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * (φ.leafSize : ℝ) + 2) ∧
    (∀ (k : Nat) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      p ^ 2 * (minLeafSize (parityFn (2 ^ k)) : ℝ) ≤
        restrExpect p (fun ρ => (minLeafSize (restrictEval (parityFn (2 ^ k)) ρ) : ℝ)))
  -- Live bridge 4: `GrandBarrierSynthesis` constructive non-uniform separation (`¬InPPoly diagonalHardLang`).
  grand_barrier_bridge :
    (∀ {n : Nat} (f : Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬InPPoly diagonalHardLang

/-- **Master Synthesis Theorem (`strong_krw_and_formula_depth_master_atlas`):**
Unconditionally constructs `StrongKRWAndFormulaDepthMasterAtlas`, unifying dRMNPR lifting-based
monotone/semi-monotone KRW, Meir's strong composition Obstacle 2 directly paired with live
Obstacle 1, and Mihajlin–Sofronova / Wu's `(4 - o(1)) log n` top-`AND` formula-depth tightening
with all live repository KRW, Dinur–Meir, Håstad–Andreev, and Grand Barrier modules. -/
theorem strong_krw_and_formula_depth_master_atlas : StrongKRWAndFormulaDepthMasterAtlas where
  drmnpr := drmnpr_lifting_krw_package
  meir := meir_strong_composition_package
  topAND := topAND_formula_depth_package
  krw_horizon_bridge := ⟨krw_gmww_monotone_depth_horizon_atlas, krw_direct_sum_and_nc1_frontier_atlas⟩
  dinur_meir_bridge hm hk f g Af Bf G₁ G₀ hAf hBf hG₁ hG₀ K hK :=
    khrapchenko_blockComp_depth_lb hm hk f g Af Bf G₁ G₀ hAf hBf hG₁ hG₀ K hK
  hastad98_shrinkage_bridge :=
    ⟨hastad98_shrinkage_exponent_eq_two.1, hastad98_shrinkage_exponent_eq_two.2.1⟩
  grand_barrier_bridge :=
    ⟨GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
     GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 5: Strictly Choice-Free Sharpness Witness Suite -/

/-- **Strictly Choice-Free Sharpness Suite (`strong_krw_choice_free_sharpness_suite`):**
Conjoins all finite decidable sharpness witnesses across all three pillars together with the
general constructive `α = 2` CNF collapse and `GrandBarrierSynthesis` choice-free constructive
separations, using zero `Classical.choice` axioms:
1. `OR₂ ⋄ AND₂` query-composition (`depth = 4 = 2 * 2`) and direct-sum (`depth = 4 = 2 + 2`) sharpness;
2. `MUX_1`, `MUX_2`, `tableOfFn xor2Fn`, and Obstacle 2A cross-block collision sharpness;
3. `α = 2` CNF collapse at `n = 1, 2`, bent `innerProdFn 1` zero-count (`3/4`), and `parityFn 2` balance (`2/4`);
4. General constructive `α = 2` CNF collapse for every `F : Assignment (2 * n) → Bool`;
5. `GrandBarrierSynthesis` choice-free active-variable SAT equivalence and `¬InPPoly diagonalHardLang`. -/
theorem strong_krw_choice_free_sharpness_suite :
    (dtDepth or2DT = 2 ∧
      dtDepth and2DT = 2 ∧
      dtDepth (composeQueryDT or2DT and2DT) = 4 ∧
      dtDepth (seqQueryDT or2DT and2DT) = 4 ∧
      (∀ x : Assignment 2, or2DT.eval x = or2Fn x) ∧
      (∀ u : Assignment 2, and2DT.eval u = and2Fn u) ∧
      (∀ X : Assignment (2 * 2),
        (composeQueryDT or2DT and2DT).eval X = blockComp or2Fn and2Fn X) ∧
      (∀ xy : Assignment (2 + 2),
        (seqQueryDT or2DT and2DT).eval xy = (or2Fn (leftSlice xy), and2Fn (rightSlice xy)))) ∧
    ((∀ x : Assignment 2, evalTable (tableOfFn xor2Fn) x = xor2Fn x) ∧
      (∀ x : Assignment 2, muxFn 2 (packMuxInput (tableOfFn xor2Fn) x) = xor2Fn x) ∧
      (muxFormula 1).depth ≤ 2 ∧
      (muxFormula 2).depth ≤ 4 ∧
      (∀ j : Fin 2, obs2AliceInput.1 ⟨0, by decide⟩ j = obs2BobInput.1 ⟨1, by decide⟩ j) ∧
      obs2AliceInput.2 ⟨0, by decide⟩ = true ∧
      obs2BobInput.2 ⟨1, by decide⟩ = false) ∧
    ((topANDCnfCollapse (n := 1) xor2Fn).toDMFormula.depth ≤ 4 ∧
      (∀ x : Assignment 2, (topANDCnfCollapse (n := 1) xor2Fn).toDMFormula.eval x = xor2Fn x) ∧
      (topANDCnfCollapse (n := 2) (blockComp or2Fn xor2Fn)).toDMFormula.depth ≤ 7 ∧
      (∀ x : Assignment 4,
        (topANDCnfCollapse (n := 2) (blockComp or2Fn xor2Fn)).toDMFormula.eval x =
          blockComp or2Fn xor2Fn x) ∧
      ((List.finRange 4).filter fun k =>
        innerProdFn 1 (natToMsbAssign 2 k.1) == false).length = 3 ∧
      ((List.finRange 4).filter fun k =>
        PNP.MonotoneKWAndRazborovBarrier.parityFn 2 (natToMsbAssign 2 k.1) == false).length = 2) ∧
    (∀ {n : Nat} (F : Assignment (2 * n) → Bool),
      (topANDCnfCollapse F).toDMFormula.depth ≤ 2 * n + (Nat.log2 (2 * n) + 1) ∧
      ∀ x : Assignment (2 * n), (topANDCnfCollapse F).toDMFormula.eval x = F x) ∧
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬InPPoly diagonalHardLang) :=
  ⟨drmnpr_query_comp_sharpness_decide,
   meir_mux_gadget_sharpness_decide,
   wms_sharpness_decide,
   fun F => topAND_cnf_collapse F,
   ⟨GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

end PNP.StrongKRWAndFormulaDepthAtlas

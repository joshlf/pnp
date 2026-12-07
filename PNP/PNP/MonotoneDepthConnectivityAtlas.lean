/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.STConnMonotoneKWGameCore
import PNP.KWPathCutRoundElimination
import PNP.STConnMonotoneDepthLowerBound
import PNP.MonotoneNCHierarchySeparations
import PNP.KRWFormulaDepthHorizonAtlas
import PNP.MultiplexorAndKRWToPNotInNC1

/-!
# Grand Monotone Depth & `s-t` Connectivity Atlas (`mNC¹ ⊊ mNL ⊆ mNC² ⊊ mNC ⊊ mP`)

This capstone module unites our complete Karchmer–Wigderson (*STOC 1988* / *SIAM J. Discrete
Math.* 3(2):255–265, 1990) monotone connectivity stack with the Raz–McKenzie `mNC` hierarchy
(`PNP.MonotoneNCHierarchySeparations`) and the non-monotone `NC¹` / `KRW` formula-depth horizon
(`PNP.KRWFormulaDepthHorizonAtlas`, `PNP.MultiplexorAndKRWToPNotInNC1`):

1. **Tight `Θ(log² N)` Monotone Formula Depth for Directed & Undirected `s-t` Connectivity
   (`STConnTightDepthPackage` / `stConn_tight_depth_package`):**
   - **Upper bound (`O(log² N)`):** Savitch Boolean matrix squaring (`savitchDirFormula`,
     `savitchUndirFormula`) computes directed and undirected `s-t` connectivity in monotone formula
     depth `≤ Nat.clog 2 N * (Nat.clog 2 N + 1) (+ 1)` (`STConnMonotoneKWGameCore`) and places both
     `stConnFamily` and `undirSTConnFamily` inside `mNL ⊆ mNC²`.
   - **Lower bound (`Ω(log² N)` & `N^{Ω(log N)}` leaf size):** Monotone Karchmer–Wigderson
     Path–Cut duality (`monotone_formula_depth_ge_pathCut_cc`, `stConn_monoFormula_to_dirPathCut`,
     `undirSTConn_monoFormula_to_undirPathCut`) combined with KW round elimination
     (`kw_pathCut_round_elimination`, `kw_pathCut_omega_log_sq`) proves
     `(Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth` (and `circuitDepth C`) for all `N ≥ 2 ^ 47`, and
     Spira balancing yields `N ^ (Nat.log 2 N / 67626) ≤ monoLeafSize φ` for all `N ≥ 2 ^ 52`.

2. **Unconditional `mNC¹ ⊊ mNL ⊆ mNC² ⊊ ... ⊊ mNC ⊊ mP` Hierarchy
   (`MonotoneHierarchyWithSTConnPackage` / `monotone_hierarchy_with_stConn_package`):**
   - Explicit `mNC¹ ⊊ mNL` separation witnessed by both directed `stConnFamily` and undirected
     `undirSTConnFamily` (`stConn_separates_mNC1_from_mNL`, `undirSTConn_separates_mNC1_from_mNL`).
   - Full monotone `NC` strict hierarchy `mNC^i ⊊ mNC^{i+1}` (`i ≥ 1`), `mNC ⊊ mP`, and `mNL ⊊ mP`
     (`MonotoneNCHierarchySeparations`), plus monotone `mNC^i ⊆ mNC^j` (`i ≤ j`) and `mNC ⊆ mP`.

3. **Monotone vs. Non-Monotone `NC¹` / `KRW` Horizon
   (`MonotoneConnectivityVsNonMonotoneHorizon` / `monotone_depth_connectivity_grand_atlas`):**
   - Contrasts why Karchmer–Wigderson round elimination succeeds unconditionally for monotone `STCONN`
     (and why `mNC¹ ⊊ mNL`) against the non-monotone off-promise conflicting-block, `0`-bit
     padding, and negation-cancellation barriers blocking `P ⊄ NC¹` (`KRWConjecture → P ⊄ NC¹`).

## Related Mechanizations

- `cslib-community/cslib-frontier` (`Computability/Circuit/Boolean/KarchmerWigderson.lean`,
  `Computability/Circuit/Monotone/KarchmerWigderson.lean`,
  `Computability/Communication/KarchmerWigderson.lean`, and
  `Computability/Circuit/Monotone/Formula.lean`) independently mechanizes general Boolean and
  monotone Karchmer–Wigderson game duality definitions, alongside standalone `Spira.lean`.
- Built on `PNP.STConnMonotoneKWGameCore`, `PNP.KWPathCutRoundElimination`,
  `PNP.STConnMonotoneDepthLowerBound`, `PNP.MonotoneNCHierarchySeparations`,
  `PNP.KRWFormulaDepthHorizonAtlas`, and `PNP.MultiplexorAndKRWToPNotInNC1`.
-/

namespace PNP.MonotoneDepthConnectivityAtlas

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.SecondOrderBoundedArith (InNC1 InBM_P)
open PNP.ConstructiveKarpLipton (Word wordAssignment)
open PNP.KRWBlockCompositionCore (DeMorganFormula)
open PNP.MonotoneNCHierarchyCore
  (BoolFamily IsMonotoneFamily ComputesMonoFn circuitDepth
    InMonotoneNCLevel InMonotoneNC InMonotoneP InMonotoneNL
    monotoneNCLevel_mono monotoneNCLevel_subset_monotoneP monotoneNC_subset_monotoneP
    inMonotoneNL_subset_mNC2)
open PNP.SemiMonotoneKRWComposition (monoLeafSize)
open PNP.STConnMonotoneKWGameCore
  (stConnFn undirSTConnFn stConnFamily undirSTConnFamily
    isMonotone_stConnFamily isMonotone_undirSTConnFamily
    stConnFamily_in_mNL undirSTConnFamily_in_mNL
    stConnFamily_in_mNC2 undirSTConnFamily_in_mNC2
    savitchDirFormula savitchUndirFormula
    stConn_savitch_monoFormula_ub undirSTConn_savitch_monoFormula_ub
    layeredNumVars layeredSTConn
    SolvesDirPathCut SolvesUndirPathCut
    monotone_formula_depth_ge_pathCut_cc monotone_circuit_depth_ge_pathCut_cc)
open PNP.KWPathCutRoundElimination
  (kw_pathCut_round_elimination kw_dirPathCut_round_elimination kw_pathCut_omega_log_sq)
open PNP.STConnMonotoneDepthLowerBound
  (kwWidth layeredSTConn_monotone_formula_depth_lb layeredSTConn_monotone_circuit_depth_lb
    layeredSTConn_monotone_leafSize_lb
    stConn_monotone_formula_depth_lb undirSTConn_monotone_formula_depth_lb
    stConn_monotone_circuit_depth_lb undirSTConn_monotone_circuit_depth_lb
    stConn_monotone_leafSize_lb undirSTConn_monotone_leafSize_lb
    stConn_not_in_mNC1 undirSTConn_not_in_mNC1
    stConn_separates_mNC1_from_mNL undirSTConn_separates_mNC1_from_mNL)
open PNP.MonotoneNCHierarchySeparations
  (monotone_nc_strict_hierarchy monotone_p_not_subseteq_monotone_nc
    monotone_nl_strict_subset_monotone_p)
open PNP.KRWFormulaDepthHorizonAtlas
  (KRWGMWWHorizonAtlas krw_gmww_monotone_depth_horizon_atlas
    monotone_vs_nonmonotone_composition_dichotomy)
open PNP.MultiplexorAndKRWToPNotInNC1
  (KRWConjecture krwIteratedTarget krw_conjecture_implies_P_not_subseteq_NC1
    krw_conjecture_implies_superpoly_formula_size)
open PNP.PyramidPebblingAndDARTCore (BinCommProtocol)
open PNP.TreeCPDensityCore (XDom YDom)

/-! ## Section 1: Tight `Θ(log² N)` Monotone Depth & `N^{Ω(log N)}` Size Package for `STCONN` -/

/-- **Tight `Θ(log² N)` Monotone Depth & Size Package (`STConnTightDepthPackage`):**
Collects Savitch `O(log² N)` monotone formula upper bounds, exact KW Path–Cut duality and round
elimination, and unconditional `Ω(log² N)` depth and `N^{Ω(log N)}` leaf-size lower bounds for
both directed and undirected `s-t` connectivity. -/
structure STConnTightDepthPackage : Prop where
  -- Savitch `O(log² N)` monotone formula upper bound for directed `stConnFn`.
  savitch_dir_ub : ∀ (n : Nat) (hn : 2 ≤ n),
    (∀ z : Assignment (n * n), (savitchDirFormula n hn).eval z = stConnFn n hn z) ∧
    (savitchDirFormula n hn).depth ≤ Nat.clog 2 n * (Nat.clog 2 n + 1)
  -- Savitch `O(log² N)` monotone formula upper bound for undirected `undirSTConnFn`.
  savitch_undir_ub : ∀ (n : Nat) (hn : 2 ≤ n),
    (∀ z : Assignment (n * n), (savitchUndirFormula n hn).eval z = undirSTConnFn n hn z) ∧
    (savitchUndirFormula n hn).depth ≤ Nat.clog 2 n * (Nat.clog 2 n + 1) + 1
  -- Exact KW Path–Cut duality for layered monotone formulas and circuits.
  kw_layered_formula_duality : ∀ {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (φ : MonoFormula (layeredNumVars L W)),
    (∀ z, φ.eval z = layeredSTConn L W hL hW z) →
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L),
      P.depth ≤ φ.depth ∧ SolvesDirPathCut L W P
  kw_layered_circuit_duality : ∀ {L W : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (C : MonotoneCircuit (layeredNumVars L W)),
    ComputesMonoFn C (layeredSTConn L W hL hW) →
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L),
      P.depth ≤ circuitDepth C ∧ SolvesDirPathCut L W P
  -- KW round elimination for undirected & directed Path–Cut protocols.
  kw_round_elim_undir : ∀ (k M : Nat) (hk : 1 ≤ k), 256 * (2 ^ k - 1) ≤ M →
    ∀ P : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k)),
      SolvesUndirPathCut (2 ^ k) (M ^ 5) P → k * Nat.log 2 M ≤ 2 * P.depth
  kw_round_elim_dir : ∀ (k M : Nat) (hk : 1 ≤ k), 256 * (2 ^ k - 1) ≤ M →
    ∀ P : BinCommProtocol (XDom (2 ^ k - 1) (M ^ 5)) (YDom (2 ^ k - 1) (M ^ 5)) (Fin (2 ^ k)),
      SolvesDirPathCut (2 ^ k) (M ^ 5) P → k * Nat.log 2 M ≤ 2 * P.depth
  -- Unconditional `Ω(log² N)` formula & circuit depth lower bounds for general directed `stConnFn`.
  dir_formula_depth_lb : ∀ (N : Nat) (hN : 2 ^ 47 ≤ N) (φ : MonoFormula (N * N)),
    (∀ z, φ.eval z = stConnFn N (Nat.le_trans (by decide) hN) z) →
    (Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth
  dir_circuit_depth_lb : ∀ (N : Nat) (hN : 2 ^ 47 ≤ N) (C : MonotoneCircuit (N * N)),
    ComputesMonoFn C (stConnFn N (Nat.le_trans (by decide) hN)) →
    (Nat.log 2 N) ^ 2 ≤ 5202 * circuitDepth C
  -- Unconditional `Ω(log² N)` formula & circuit depth lower bounds for general undirected `undirSTConnFn`.
  undir_formula_depth_lb : ∀ (N : Nat) (hN : 2 ^ 47 ≤ N) (φ : MonoFormula (N * N)),
    (∀ z, φ.eval z = undirSTConnFn N (Nat.le_trans (by decide) hN) z) →
    (Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth
  undir_circuit_depth_lb : ∀ (N : Nat) (hN : 2 ^ 47 ≤ N) (C : MonotoneCircuit (N * N)),
    ComputesMonoFn C (undirSTConnFn N (Nat.le_trans (by decide) hN)) →
    (Nat.log 2 N) ^ 2 ≤ 5202 * circuitDepth C
  -- Super-polynomial `N^{Ω(log N)}` monotone formula leaf-size lower bounds (directed & undirected).
  dir_leafSize_lb : ∀ (N : Nat) (hN : 2 ^ 52 ≤ N) (φ : MonoFormula (N * N)),
    (∀ z, φ.eval z = stConnFn N (Nat.le_trans (by decide) hN) z) →
    N ^ (Nat.log 2 N / 67626) ≤ monoLeafSize φ
  undir_leafSize_lb : ∀ (N : Nat) (hN : 2 ^ 52 ≤ N) (φ : MonoFormula (N * N)),
    (∀ z, φ.eval z = undirSTConnFn N (Nat.le_trans (by decide) hN) z) →
    N ^ (Nat.log 2 N / 67626) ≤ monoLeafSize φ

/-- **Tight `Θ(log² N)` Monotone Depth Theorem (`stConn_tight_depth_package`):**
All twelve components of `STConnTightDepthPackage` hold unconditionally. -/
theorem stConn_tight_depth_package : STConnTightDepthPackage where
  savitch_dir_ub := stConn_savitch_monoFormula_ub
  savitch_undir_ub := undirSTConn_savitch_monoFormula_ub
  kw_layered_formula_duality := fun hL hW φ hcomp =>
    monotone_formula_depth_ge_pathCut_cc hL hW φ hcomp
  kw_layered_circuit_duality := fun hL hW C hcomp =>
    monotone_circuit_depth_ge_pathCut_cc hL hW C hcomp
  kw_round_elim_undir := kw_pathCut_round_elimination
  kw_round_elim_dir := kw_dirPathCut_round_elimination
  dir_formula_depth_lb := stConn_monotone_formula_depth_lb
  dir_circuit_depth_lb := stConn_monotone_circuit_depth_lb
  undir_formula_depth_lb := undirSTConn_monotone_formula_depth_lb
  undir_circuit_depth_lb := undirSTConn_monotone_circuit_depth_lb
  dir_leafSize_lb := stConn_monotone_leafSize_lb
  undir_leafSize_lb := undirSTConn_monotone_leafSize_lb

/-! ## Section 2: Unconditional `mNC¹ ⊊ mNL ⊆ mNC² ⊊ ... ⊊ mNC ⊊ mP` Hierarchy -/

/-- **Complete Monotone Complexity Hierarchy Package (`MonotoneHierarchyWithSTConnPackage`):**
Unites the explicit `STCONN` witnesses separating `mNC¹ ⊊ mNL ⊆ mNC²` with the full strict
`mNC^i ⊊ mNC^{i+1}` (`i ≥ 1`), `mNC ⊊ mP`, and `mNL ⊊ mP` separations from
`PNP.MonotoneNCHierarchySeparations`. -/
structure MonotoneHierarchyWithSTConnPackage : Prop where
  -- Inclusion chain `mNC^i ⊆ mNC^j` (`i ≤ j`), `mNL ⊆ mNC²`, `mNC^i ⊆ mP`, and `mNC ⊆ mP`.
  mnc_level_mono : ∀ {i j : Nat} (_hij : i ≤ j) {F : BoolFamily},
    InMonotoneNCLevel i F → InMonotoneNCLevel j F
  mnl_subset_mnc2 : ∀ {F : BoolFamily}, InMonotoneNL F → InMonotoneNCLevel 2 F
  mnc_level_subset_mp : ∀ {i : Nat} {F : BoolFamily}, InMonotoneNCLevel i F → InMonotoneP F
  mnc_subset_mp : ∀ {F : BoolFamily}, InMonotoneNC F → InMonotoneP F
  -- Explicit `mNC¹ ⊊ mNL ⊆ mNC²` separation witnessed by directed `stConnFamily`.
  dir_stConn_separates_mNC1_mNL :
    IsMonotoneFamily stConnFamily ∧
    InMonotoneNL stConnFamily ∧
    InMonotoneNCLevel 2 stConnFamily ∧
    ¬ InMonotoneNCLevel 1 stConnFamily
  -- Explicit `mNC¹ ⊊ mNL ⊆ mNC²` separation witnessed by undirected `undirSTConnFamily`.
  undir_stConn_separates_mNC1_mNL :
    IsMonotoneFamily undirSTConnFamily ∧
    InMonotoneNL undirSTConnFamily ∧
    InMonotoneNCLevel 2 undirSTConnFamily ∧
    ¬ InMonotoneNCLevel 1 undirSTConnFamily
  -- Full strict monotone `NC` hierarchy `mNC^i ⊊ mNC^{i+1}` for all `i ≥ 1`.
  mnc_strict_hierarchy : ∀ i : Nat, 1 ≤ i →
    ∃ F : BoolFamily, IsMonotoneFamily F ∧
      InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F
  -- Strict separations `mNC ⊊ mP` and `mNL ⊊ mP`.
  mnc_strict_subset_mp :
    ∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F
  mnl_strict_subset_mp :
    (∀ F : BoolFamily, InMonotoneNL F → InMonotoneP F) ∧
    (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNL F)

/-- **Complete Monotone Hierarchy Theorem (`monotone_hierarchy_with_stConn_package`):**
All nine components of `MonotoneHierarchyWithSTConnPackage` hold unconditionally. -/
theorem monotone_hierarchy_with_stConn_package : MonotoneHierarchyWithSTConnPackage where
  mnc_level_mono := fun hij _ hF => monotoneNCLevel_mono hij hF
  mnl_subset_mnc2 := fun hF => inMonotoneNL_subset_mNC2 hF
  mnc_level_subset_mp := fun hF => monotoneNCLevel_subset_monotoneP hF
  mnc_subset_mp := fun hF => monotoneNC_subset_monotoneP hF
  dir_stConn_separates_mNC1_mNL :=
    ⟨isMonotone_stConnFamily, stConnFamily_in_mNL, stConnFamily_in_mNC2, stConn_not_in_mNC1⟩
  undir_stConn_separates_mNC1_mNL :=
    ⟨isMonotone_undirSTConnFamily, undirSTConnFamily_in_mNL,
      undirSTConnFamily_in_mNC2, undirSTConn_not_in_mNC1⟩
  mnc_strict_hierarchy := monotone_nc_strict_hierarchy
  mnc_strict_subset_mp := monotone_p_not_subseteq_monotone_nc
  mnl_strict_subset_mp := monotone_nl_strict_subset_monotone_p

/-! ## Section 3: Grand Monotone Connectivity & Non-Monotone `NC¹` / `KRW` Horizon Atlas -/

/-- **Grand Monotone Formula-Depth & `s-t` Connectivity Atlas
(`MonotoneDepthConnectivityGrandAtlas`):**
Synthesizes:
1. Tight `Θ(log² N)` monotone depth and `N^{Ω(log N)}` formula size for directed and undirected
   `s-t` connectivity (`STConnTightDepthPackage`);
2. The complete unconditional hierarchy `mNC¹ ⊊ mNL ⊆ mNC² ⊊ ... ⊊ mNC ⊊ mP` with explicit
   `STCONN` separation of `mNC¹` from `mNL` (`MonotoneHierarchyWithSTConnPackage`);
3. The full monotone vs. non-monotone `KRW` / `GMWW` / Dinur–Meir formula-depth horizon
   (`KRWGMWWHorizonAtlas`), including the conditional `KRWConjecture → P ⊄ NC¹` and
   super-polynomial De Morgan formula size barriers. -/
structure MonotoneDepthConnectivityGrandAtlas : Prop where
  stConn_tight_depth : STConnTightDepthPackage
  monotone_hierarchy : MonotoneHierarchyWithSTConnPackage
  krw_gmww_horizon : KRWGMWWHorizonAtlas
  krw_to_p_not_in_nc1 : KRWConjecture → ∃ L : Word → Bool, InBM_P L ∧ ¬ InNC1 L
  krw_to_superpoly_formula_size : KRWConjecture →
    ∀ (A k : Nat) (Φ : ∀ n : Nat, DeMorganFormula n),
      (∀ n : Nat, ∀ x : Word, x.length = n → (Φ n).eval (wordAssignment x) = krwIteratedTarget x) →
      ∃ n : Nat, A * (n + 2) ^ k < (Φ n).leafSize

/-- **Grand Monotone Depth & Connectivity Atlas Theorem
(`monotone_depth_connectivity_grand_atlas`):**
All five pillars of `MonotoneDepthConnectivityGrandAtlas` hold unconditionally. -/
theorem monotone_depth_connectivity_grand_atlas : MonotoneDepthConnectivityGrandAtlas where
  stConn_tight_depth := stConn_tight_depth_package
  monotone_hierarchy := monotone_hierarchy_with_stConn_package
  krw_gmww_horizon := krw_gmww_monotone_depth_horizon_atlas
  krw_to_p_not_in_nc1 := krw_conjecture_implies_P_not_subseteq_NC1
  krw_to_superpoly_formula_size := krw_conjecture_implies_superpoly_formula_size

/-- **Self-Contained Headline Synthesis (`stConn_theta_log_sq_and_mNC1_lt_mNL_summary`):**
Standalone theorem bundling:
1. Tight `Θ(log² N)` monotone depth for directed & undirected `s-t` connectivity (`O(log² N)`
   Savitch upper bound + `Ω(log² N)` KW lower bound for all `N ≥ 2 ^ 47`),
2. `N^{Ω(log N)}` monotone formula leaf-size lower bound (`N ≥ 2 ^ 52`),
3. Unconditional `mNC¹ ⊊ mNL ⊆ mNC²` witnessed explicitly by both `stConnFamily` and
   `undirSTConnFamily`,
4. Strict `mNC^i ⊊ mNC^{i+1}` (`i ≥ 1`) and `mNC ⊊ mP`, and
5. Conditional `KRWConjecture → P ⊄ NC¹` alongside the non-monotone cancellation barrier. -/
theorem stConn_theta_log_sq_and_mNC1_lt_mNL_summary :
    (∀ (n : Nat) (hn : 2 ≤ n),
      (∀ z : Assignment (n * n), (savitchDirFormula n hn).eval z = stConnFn n hn z) ∧
      (savitchDirFormula n hn).depth ≤ Nat.clog 2 n * (Nat.clog 2 n + 1) ∧
      (∀ z : Assignment (n * n), (savitchUndirFormula n hn).eval z = undirSTConnFn n hn z) ∧
      (savitchUndirFormula n hn).depth ≤ Nat.clog 2 n * (Nat.clog 2 n + 1) + 1) ∧
    (∀ (N : Nat) (hN : 2 ^ 47 ≤ N),
      (∀ φ : MonoFormula (N * N),
        (∀ z, φ.eval z = stConnFn N (Nat.le_trans (by decide) hN) z) →
        (Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth) ∧
      (∀ φ : MonoFormula (N * N),
        (∀ z, φ.eval z = undirSTConnFn N (Nat.le_trans (by decide) hN) z) →
        (Nat.log 2 N) ^ 2 ≤ 5202 * φ.depth)) ∧
    (∀ (N : Nat) (hN : 2 ^ 52 ≤ N),
      (∀ φ : MonoFormula (N * N),
        (∀ z, φ.eval z = stConnFn N (Nat.le_trans (by decide) hN) z) →
        N ^ (Nat.log 2 N / 67626) ≤ monoLeafSize φ) ∧
      (∀ φ : MonoFormula (N * N),
        (∀ z, φ.eval z = undirSTConnFn N (Nat.le_trans (by decide) hN) z) →
        N ^ (Nat.log 2 N / 67626) ≤ monoLeafSize φ)) ∧
    ((∀ F : BoolFamily, InMonotoneNL F → InMonotoneNCLevel 2 F) ∧
      IsMonotoneFamily stConnFamily ∧ InMonotoneNL stConnFamily ∧
      InMonotoneNCLevel 2 stConnFamily ∧ ¬ InMonotoneNCLevel 1 stConnFamily ∧
      IsMonotoneFamily undirSTConnFamily ∧ InMonotoneNL undirSTConnFamily ∧
      InMonotoneNCLevel 2 undirSTConnFamily ∧ ¬ InMonotoneNCLevel 1 undirSTConnFamily) ∧
    ((∀ i : Nat, 1 ≤ i →
        ∃ F : BoolFamily, IsMonotoneFamily F ∧
          InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F) ∧
      (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F)) ∧
    (KRWConjecture → ∃ L : Word → Bool, InBM_P L ∧ ¬ InNC1 L) := by
  have hatlas := monotone_depth_connectivity_grand_atlas
  refine ⟨?_, ?_, ?_, ?_, ?_, hatlas.krw_to_p_not_in_nc1⟩
  · intro n hn
    exact ⟨(hatlas.stConn_tight_depth.savitch_dir_ub n hn).1,
      (hatlas.stConn_tight_depth.savitch_dir_ub n hn).2,
      (hatlas.stConn_tight_depth.savitch_undir_ub n hn).1,
      (hatlas.stConn_tight_depth.savitch_undir_ub n hn).2⟩
  · intro N hN
    exact ⟨fun φ hφ => hatlas.stConn_tight_depth.dir_formula_depth_lb N hN φ hφ,
      fun φ hφ => hatlas.stConn_tight_depth.undir_formula_depth_lb N hN φ hφ⟩
  · intro N hN
    exact ⟨fun φ hφ => hatlas.stConn_tight_depth.dir_leafSize_lb N hN φ hφ,
      fun φ hφ => hatlas.stConn_tight_depth.undir_leafSize_lb N hN φ hφ⟩
  · refine ⟨fun _ hF => hatlas.monotone_hierarchy.mnl_subset_mnc2 hF,
      hatlas.monotone_hierarchy.dir_stConn_separates_mNC1_mNL.1,
      hatlas.monotone_hierarchy.dir_stConn_separates_mNC1_mNL.2.1,
      hatlas.monotone_hierarchy.dir_stConn_separates_mNC1_mNL.2.2.1,
      hatlas.monotone_hierarchy.dir_stConn_separates_mNC1_mNL.2.2.2,
      hatlas.monotone_hierarchy.undir_stConn_separates_mNC1_mNL.1,
      hatlas.monotone_hierarchy.undir_stConn_separates_mNC1_mNL.2.1,
      hatlas.monotone_hierarchy.undir_stConn_separates_mNC1_mNL.2.2.1,
      hatlas.monotone_hierarchy.undir_stConn_separates_mNC1_mNL.2.2.2⟩
  · exact ⟨hatlas.monotone_hierarchy.mnc_strict_hierarchy,
      hatlas.monotone_hierarchy.mnc_strict_subset_mp⟩

end PNP.MonotoneDepthConnectivityAtlas

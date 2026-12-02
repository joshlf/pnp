/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABERes2BottleneckCore
import PNP.RelativizedWPHPDNFAtlas
import PNP.ResCPExponentialLowerBounds
import PNP.TreeResKStrictSizeHierarchy

/-!
# `Res(2)` Lower Bounds for the Pigeonhole and Weak Pigeonhole Principles

This module states the `Res(2)` (`2`-DNF Resolution) consequences of the library's pigeonhole lower
bounds, in the setting of Atserias, Bonet, and Esteban (*Lower Bounds for the Weak Pigeonhole
Principle and Random Formulas Beyond Resolution*, *Information and Computation* 176(2):136–152,
2002, `doi:10.1006/inco.2002.3114`), and adds two new statements: `Res(2)` does not `p`-simulate
Cutting Planes, and a partial-matching bound for `Res(2)` refutations of the relativized weak
pigeonhole principle that combines the `2`-DNF collapse of `PNP.ABERes2BottleneckCore` with the
library's partial-matching adversary.

## Main results

1. **`PHP^{n+1}_n` (`res2_php_exp_lb`, `treeRes2_php_exp_lb`).** Every `Res(2)` refutation of
   `phpCNF n` has size `≥ 2 ^ (⌊n ^ (1 / 125)⌋ / 8)` for `n ≥ (2 ^ 17) ^ 125`; the same bound holds
   for tree-like `Res(2)`.
2. **`Res(2)` versus Cutting Planes (`res2_not_p_simulates_cp`).** Cutting Planes refutes
   `phpCNF n` with `O(n ^ 3)` lines and `O(n ^ 6)` bits, so `Res(2)` does not `p`-simulate Cutting
   Planes.
3. **`WPHP^{2n}_n` (`res2_wphp_exp_lb`, `res2_vs_resPolylog_wphp`).** For all large `n`, every
   `Res(2)` refutation of `wphpSurplusCNF (2 * n) n` has size `> 2 ^ ⌊√n⌋`, while
   `Res((⌈log₂ n⌉ + 2) ^ 2)` refutes the same formula in size `≤ 2 ^ (32 * (⌈log₂ n⌉ + 2) ^ 3)`;
   hence `Res(polylog n)` strictly `p`-dominates `Res(2)` (`res2_strictly_below_resPolylog`).
4. **Relativized `WPHP` (`res2_relWPHP_exp_lb`, `res2_relWPHP_const_lb`, `res2_strict_relWPHP_lb`).**
   The `k = 2` instances of the library's lower bounds for the relativized weak pigeonhole
   principle.
5. **Partial-matching bound (`abe_relWPHP_res2_matching_bound`).** If a partial-matching restriction
   `B` leaves every line of a `Res(2)` refutation of the relativized principle with a packing of
   fewer than `s` disjoint terms and at most `w` literal occurrences outside the cover, then
   `min n r < |B| + 2 * (2 * s + w) + 1`.
6. **Tree-like versus DAG-like `Res(2)` (`treeRes2_vs_res2`).** Tree-like `Res(2)` is strictly
   `p`-dominated by `Res(2)` and does not `p`-simulate `Res(3)`.

**Scope and exponents.** The exponents here come from the library's proofs and are not claimed to
match those of the paper: the `PHP` bound `2 ^ (⌊n ^ (1 / 125)⌋ / 8)` is obtained by compiling
`Res(2)` into depth-`1` bounded-depth Frege and using the library's bounded-depth Frege lower bound,
and the `WPHP^{2n}_n` bound `2 ^ ⌊√n⌋` (with a non-explicit threshold) is the `k = 2` instance of
the library's `Res(k)` lower bound for constant `k`. The paper's own random-restriction argument
for `Res(2)` is not re-derived. The Cutting Planes system is measured by its number of lines; the
refutation used also has polynomial bit size.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABERes2WeakPHPLowerBound

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ParisWilkieAC0FregeIndependence
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.AC0FregePHPLowerBound
open PNP.WeakPigeonholeComposition
open PNP.KrajicekResKWPHPSwitchCore
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.WeakPigeonholeResolutionAtlas
open PNP.RelativizedWPHPResting
open PNP.RelativizedWPHPDNFAtlas
open PNP.ResCPExponentialLowerBounds
open PNP.TreeResKAndSpaceCore
open PNP.TreeResKStrictSizeHierarchy
open PNP.SBISmallRestrictionCore
open PNP.BussPudlakLiarGame
open PNP.DisjunctiveCuttingPlanes
open PNP.AC0FregeTseitinSeparations
open PNP.WeakPigeonholeResArbitraryM
open PNP.ABERes2BottleneckCore

/-! ## Section 1: The Pigeonhole Principle `PHP^{n+1}_n` -/

/-- **Exponential `Res(2)` lower bound on `PHP^{n+1}_n`.** For `n ≥ (2 ^ 17) ^ 125`, every
`Res(2)` refutation of `phpCNF n` has symbol size at least `2 ^ (⌊n ^ (1 / 125)⌋ / 8)`. -/
theorem res2_php_exp_lb (n : Nat) (hn : (2 ^ 17) ^ 125 ≤ n) (π : Res2Proof (phpCNF n)) :
    2 ^ (natRoot 125 n / 8) ≤ π.symbolSize :=
  resK_php_exp_lower_bound 2 n hn π

/-- **Tree-like `Res(2)` on `PHP^{n+1}_n`.** The same lower bound holds for tree-like `Res(2)`
refutations, measured by symbol size. -/
theorem treeRes2_php_exp_lb (n : Nat) (hn : (2 ^ 17) ^ 125 ≤ n)
    (π : TreeResKProof 2 (phpCNF n)) : 2 ^ (natRoot 125 n / 8) ≤ π.size :=
  treeResK_size_ge_of_resK_lb (res2_php_exp_lb n hn) π

/-- **Superpolynomial form.** For every degree `deg` and constant `C` there is `n ≥ 2` such that
every `Res(2)` refutation of `phpCNF n` has size `> C * (n + 2) ^ deg`. -/
theorem res2_php_superpoly (deg C : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ ∀ π : Res2Proof (phpCNF n), C * (n + 2) ^ deg < π.symbolSize :=
  resK_php_superpoly_lower_bound 2 deg C

/-- **Cutting Planes against `Res(2)` on `PHP^{n+1}_n`.** For `n ≥ (2 ^ 17) ^ 125`, Cutting Planes
refutes `phpCNF n` with at most `3 * (n + 1) ^ 3` lines and bit size at most `70 * (n + 1) ^ 6`,
while every `Res(2)` refutation has size `≥ 2 ^ (⌊n ^ (1 / 125)⌋ / 8)`. -/
theorem cp_vs_res2_php (n : Nat) (hn : (2 ^ 17) ^ 125 ≤ n) :
    (∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3 ∧ cpProofBitSize π ≤ 70 * (n + 1) ^ 6) ∧
    ∀ π : Res2Proof (phpCNF n), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize := by
  obtain ⟨π, h1, _, h3⟩ := cp_php_poly_small_weight n
  exact ⟨⟨π, h1, h3⟩, res2_php_exp_lb n hn⟩

/-- The size of the `p`-simulation input for the polynomial Cutting Planes refutation of
`phpCNF n` is at most `8 * (n + 2) ^ 3`. -/
theorem php_cp_input_le (n s : Nat) (hs : s ≤ 3 * (n + 1) ^ 3) :
    s + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 8 * (n + 2) ^ 3 := by
  have hc := cnfSize_phpCNF_le n
  have h1 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (n + 1) * n + 2 ≤ (n + 2) ^ 3 := by
    have : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  omega

/-- **`Res(2)` does not `p`-simulate Cutting Planes.** -/
theorem res2_not_p_simulates_cp : ¬ PSimulates res2System cuttingPlanesSystem := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨n, _, hlb⟩ := res2_php_superpoly (3 * k) (c * 8 ^ k)
  obtain ⟨πcp, hcp, _, _⟩ := cp_php_poly_small_weight n
  obtain ⟨π2, hπ2⟩ := hsim (cnf := phpCNF n) πcp
  change π2.symbolSize ≤ c * (πcp.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k at hπ2
  have hin := php_cp_input_le n πcp.size hcp
  have hpow : (πcp.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k ≤ 8 ^ k * (n + 2) ^ (3 * k) := by
    calc (πcp.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k ≤ (8 * (n + 2) ^ 3) ^ k :=
          Nat.pow_le_pow_left hin k
      _ = 8 ^ k * (n + 2) ^ (3 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have hub : π2.symbolSize ≤ c * 8 ^ k * (n + 2) ^ (3 * k) := by
    calc π2.symbolSize ≤ c * (πcp.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k := hπ2
      _ ≤ c * (8 ^ k * (n + 2) ^ (3 * k)) := Nat.mul_le_mul_left c hpow
      _ = c * 8 ^ k * (n + 2) ^ (3 * k) := (Nat.mul_assoc _ _ _).symm
  exact absurd (hlb π2) (Nat.not_lt_of_le hub)

/-! ## Section 2: The Weak Pigeonhole Principle `WPHP^{2n}_n` -/

/-- **Exponential `Res(2)` lower bound on `WPHP^{2n}_n`.** There is a threshold `N₀ ≥ 2 ^ 20` such
that for every `n ≥ N₀`, every `Res(2)` refutation of `wphpSurplusCNF (2 * n) n` has size
`> 2 ^ ⌊√n⌋`. -/
theorem res2_wphp_exp_lb :
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      ∀ π : Res2Proof (wphpSurplusCNF (2 * n) n), 2 ^ natRoot 2 n < π.symbolSize :=
  krajicek_resK_wphp_lower_bound_core 2

/-- **Tree-like `Res(2)` on `WPHP^{2n}_n`.** The same threshold and bound for tree-like `Res(2)`. -/
theorem treeRes2_wphp_exp_lb :
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      ∀ π : TreeResKProof 2 (wphpSurplusCNF (2 * n) n), 2 ^ natRoot 2 n < π.size := by
  obtain ⟨N₀, hN₀, h⟩ := res2_wphp_exp_lb
  exact ⟨N₀, hN₀, fun n hn π => treeResK_size_ge_of_resK_lb (B := 2 ^ natRoot 2 n + 1)
    (fun π' => h n hn π') π⟩

/-- **`Res(2)` against `Res(polylog n)` on `WPHP^{2n}_n` and `WPHP^{n²}_n`.** For all large `n`,
`Res((⌈log₂ n⌉ + 2) ^ 2)` refutes `wphpSurplusCNF (2 * n) n` in size
`≤ 2 ^ (32 * (⌈log₂ n⌉ + 2) ^ 3)` and `Res(⌈log₂ n⌉ + 2)` refutes `wphpSurplusCNF (n * n) n` in
size `≤ 2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2)`, while every `Res(2)` refutation of
`wphpSurplusCNF (2 * n) n` has size `> 2 ^ ⌊√n⌋`. -/
theorem res2_vs_resPolylog_wphp :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      (∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
      ∀ π : Res2Proof (wphpSurplusCNF (2 * n) n), 2 ^ natRoot 2 n < π.symbolSize := by
  obtain ⟨N₀, hN₀, hlb⟩ := res2_wphp_exp_lb
  refine ⟨N₀, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 20) (Nat.le_trans hN₀ hn)
  obtain ⟨hsq, _, h2n, _⟩ := relativized_wphp_proof_complexity_context_pillar.1 n hn2
  exact ⟨h2n, hsq, hlb n hn⟩

/-- **`Res(polylog n)` strictly `p`-dominates `Res(2)`.** -/
theorem res2_strictly_below_resPolylog : StrictPSimulates resPolylogSystem res2System :=
  relativized_wphp_proof_complexity_context_pillar.2.2.2.1 2

/-- **DAG-like Resolution on `WPHP^m_n` for `n < m ≤ 2 * n`.** For all large `n` and every
`m ≤ 2 * n`, every DAG-like Resolution refutation of `wphpCNF m n` has size `δ` with
`2 ^ ⌊√n⌋ < 55 * (n + 1) ^ 4 * δ.size`. -/
theorem dagRes_wphp_context :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : DAGResProof (wphpCNF m n), 2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * π.size :=
  weak_pigeonhole_resolution_atlas.2.2.2.1

/-! ## Section 3: The Relativized Weak Pigeonhole Principle -/

/-- **`Res(2)` on the relativized `WPHP^{2n}_n`.** For `n ≥ 2 ^ 20`, `r ≥ 2 * n`, and
`256 * ⌈log₂ ⌈log₂ n⌉⌉ ≤ ⌈log₂ n⌉`, every `Res(2)` refutation of `relWPHPCNF (2 * n) r n` has size
`> 2 ^ ⌊n ^ (1 / 4)⌋`. -/
theorem res2_relWPHP_exp_lb (n r : Nat) (hn : 2 ^ 20 ≤ n) (hr : 2 * n ≤ r)
    (hlog : 256 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n)
    (π : Res2Proof (relWPHPCNF (2 * n) r n)) : 2 ^ natRoot 4 n < π.symbolSize := by
  have hk : 64 * (max 2 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n := by
    have : 64 * (max 2 1) ^ 2 = 256 := by norm_num
    rw [this]
    exact hlog
  exact relativized_wphp_refutation_lb_pillar.2.1 n r 2 hn hr hk π

/-- **Constant-surplus relativized `WPHP`.** There is `N₀ ≥ 2 ^ 20` such that for `n ≥ N₀`,
`n + 1 ≤ m ≤ 2 * n`, and `m ≤ r`, every `Res(2)` refutation `π` of `relWPHPCNF m r n` satisfies
`2 ^ ⌊√n⌋ < (2 * max n 2 + 2) * |π|`. -/
theorem res2_relWPHP_const_lb :
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧
      ∀ n m r : Nat, N₀ ≤ n → n + 1 ≤ m → m ≤ 2 * n → m ≤ r →
        ∀ π : Res2Proof (relWPHPCNF m r n),
          2 ^ natRoot 2 n < (2 * max n 2 + 2) * π.symbolSize :=
  relativized_wphp_refutation_lb_pillar.2.2.1 2

/-- **Strict relativized `PHP`.** For `n ≥ (2 ^ 17) ^ 125` and `r ≥ n + 1`, every `Res(2)`
refutation `π` of `relWPHPCNF (n + 1) r n` satisfies
`2 ^ (⌊n ^ (1 / 125)⌋ / 8) ≤ (2 * max n 2 + 2) * |π|`. -/
theorem res2_strict_relWPHP_lb (n r : Nat) (hn : (2 ^ 17) ^ 125 ≤ n) (hr : n + 1 ≤ r)
    (π : Res2Proof (relWPHPCNF (n + 1) r n)) :
    2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize :=
  relativized_wphp_refutation_lb_pillar.2.2.2.2 2 n r hn hr π

/-! ## Section 4: Partial-Matching Bound via the `2`-DNF Collapse -/

/-- Patching by the same restriction twice is the same as patching once. -/
theorem patchAssign_idem {N : Nat} (ρ : PartialRes N) (a : Assignment N) :
    patchAssign ρ (patchAssign ρ a) = patchAssign ρ a := by
  funext v
  dsimp only [patchAssign]
  cases ρ v <;> rfl

/-- A decision tree computing a restricted line also computes it on patched assignments. -/
theorem representable_patched {N : Nat} {φ : ResKDNF N} {ρ : PartialRes N} {h : Nat}
    (hrep : RepresentableBy φ ρ h) :
    ∃ T : ResKDT N, T.height ≤ h ∧
      ∀ a : Assignment N, T.eval (patchAssign ρ a) = (applyResDNF ρ φ).eval a := by
  obtain ⟨T, hT, hTe⟩ := hrep
  refine ⟨T, hT, fun a => ?_⟩
  rw [hTe, applyResDNF_eval, applyResDNF_eval, patchAssign_idem]

/-- **Shallow lines force a nearly complete partial matching.** If a partial-matching restriction
`B` makes every line of a `Res(2)` refutation of `relWPHPCNF m r n` computable by a decision tree of
height at most `h`, then `min n r < |B| + 2 * h + 1`. -/
theorem relWPHP_res2_shallow_bound (m r n h : Nat) (B : AMORestriction m r n)
    (π : Res2Proof (relWPHPCNF m r n))
    (hrep : ∀ s ∈ π.steps, RepresentableBy s.dnf B.1.toRes h) :
    min n r < B.1.size + 2 * h + 1 :=
  relativized_wphp_refutation_lb_pillar.1 m r n 2 h B π fun s hs => representable_patched (hrep s hs)

/-- **ABE partial-matching bound.** If a partial-matching restriction `B` leaves every line of a
`Res(2)` refutation of `relWPHPCNF m r n` with a packing of fewer than `s` disjoint terms and at
most `w` literal occurrences outside the cover (`AbeGood s w`), then
`min n r < |B| + 2 * (2 * s + w) + 1`. -/
theorem abe_relWPHP_res2_matching_bound (m r n s w : Nat) (B : AMORestriction m r n)
    (π : Res2Proof (relWPHPCNF m r n))
    (hgood : ∀ st ∈ π.steps, AbeGood s w st.dnf B.1.toRes) :
    min n r < B.1.size + 2 * (2 * s + w) + 1 :=
  relWPHP_res2_shallow_bound m r n (2 * s + w) B π fun st hst =>
    abeGood_representable (res2_line_isTwoDNF π hst) (hgood st hst)

/-! ## Section 5: Tree-like versus DAG-like `Res(2)` -/

/-- **Tree-like `Res(2)` versus `Res(2)`.** `Res(2)` `p`-simulates tree-like `Res(2)` but not
conversely, and tree-like `Res(2)` does not `p`-simulate `Res(3)`. -/
theorem treeRes2_vs_res2 :
    (PSimulates res2System (treeResKSystem 2) ∧ ¬ PSimulates (treeResKSystem 2) res2System) ∧
      ¬ PSimulates (treeResKSystem 2) (resKSystem 3) :=
  ⟨treeResK_strictly_p_dominated_by_dagResK 2 (by decide), treeResK_not_p_simulates_resK_succ 2⟩

/-! ## Section 6: Summary -/

/-- **Summary of the pigeonhole lower bounds for `Res(2)`.**
1. `PHP^{n+1}_n` needs `Res(2)` size `≥ 2 ^ (⌊n ^ (1 / 125)⌋ / 8)` for `n ≥ (2 ^ 17) ^ 125`;
2. `Res(2)` does not `p`-simulate Cutting Planes;
3. `WPHP^{2n}_n` needs `Res(2)` size `> 2 ^ ⌊√n⌋` for large `n`, and `Res(polylog n)` strictly
   `p`-dominates `Res(2)`;
4. the ABE partial-matching bound on the relativized principle;
5. tree-like `Res(2)` is strictly below `Res(2)`. -/
theorem res2_weak_php_summary :
    (∀ n : Nat, (2 ^ 17) ^ 125 ≤ n → ∀ π : Res2Proof (phpCNF n),
      2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    ¬ PSimulates res2System cuttingPlanesSystem ∧
    (∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      ∀ π : Res2Proof (wphpSurplusCNF (2 * n) n), 2 ^ natRoot 2 n < π.symbolSize) ∧
    StrictPSimulates resPolylogSystem res2System ∧
    (∀ (m r n s w : Nat) (B : AMORestriction m r n) (π : Res2Proof (relWPHPCNF m r n)),
      (∀ st ∈ π.steps, AbeGood s w st.dnf B.1.toRes) →
      min n r < B.1.size + 2 * (2 * s + w) + 1) ∧
    (PSimulates res2System (treeResKSystem 2) ∧ ¬ PSimulates (treeResKSystem 2) res2System) :=
  ⟨res2_php_exp_lb, res2_not_p_simulates_cp, res2_wphp_exp_lb, res2_strictly_below_resPolylog,
    abe_relWPHP_res2_matching_bound, treeRes2_vs_res2.1⟩

end PNP.ABERes2WeakPHPLowerBound

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABERes2BottleneckCore
import PNP.ABERes2RandomAndExpanderLB
import PNP.ABERes2WeakPHPLowerBound
import PNP.SmallRestrictionSwitchingAtlas
import PNP.RelativizedWPHPDNFAtlas
import PNP.WeakPigeonholeResolutionAtlas

/-!
# `Res(2)` Lower Bounds: Atlas

This capstone collects, in single statements, the `2`-DNF Resolution (`Res(2)`) results of the
three modules `PNP.ABERes2BottleneckCore`, `PNP.ABERes2RandomAndExpanderLB`, and
`PNP.ABERes2WeakPHPLowerBound`, written in the setting of Atserias, Bonet, and Esteban (*Lower
Bounds for the Weak Pigeonhole Principle and Random Formulas Beyond Resolution*, *Information and
Computation* 176(2):136–152, 2002, `doi:10.1006/inco.2002.3114`), together with the `k = 2`
instances of the library atlases `PNP.SmallRestrictionSwitchingAtlas`,
`PNP.RelativizedWPHPDNFAtlas`, and `PNP.WeakPigeonholeResolutionAtlas`.

| Statement | Source | Status |
| --- | --- | --- |
| restriction closure and `2`-DNF collapse | `ABERes2BottleneckCore` | proved |
| matching-or-cover dichotomy, ABE bottleneck lower bound | `ABERes2BottleneckCore` | proved |
| narrow-width reduction for independent small restrictions | `ABERes2BottleneckCore` | proved |
| explicit bounded-degree `3`-CNF: `Res(2)` size `≥ 2 ^ (⌊n ^ (1 / 5 ^ 6)⌋ / 8)` | via `AC⁰`-Frege | proved |
| XOR-lifted expander Tseitin: `Res(2)` size `> 2 ^ (R ^ 5 - 2)` | small restrictions, `k = 2` | proved |
| random `3`-CNF: DAG-like Resolution size `2 ^ Ω(n)` | library | proved |
| random `3`-CNF: `Res(2)` size | ABE counting hypothesis | not proved |
| `PHP^{n+1}_n`: `Res(2)` size `≥ 2 ^ (⌊n ^ (1 / 125)⌋ / 8)` | via `AC⁰`-Frege | proved |
| `Res(2)` does not `p`-simulate Cutting Planes | `PHP` | proved |
| `WPHP^{2n}_n`: `Res(2)` size `> 2 ^ ⌊√n⌋` for large `n` | library `Res(k)` bound | proved |
| `Res(polylog n)` strictly `p`-dominates `Res(2)` | `WPHP^{2n}_n` | proved |
| partial-matching bound for relativized `WPHP` | collapse + adversary | proved |
| `Res(1) <_p Res(2) <_p Res(3)`, tree-like `Res(2) <_p Res(2)` | library | proved |

**Scope.** No statement here is the paper's random-restriction lower bound for `Res(2)` on random
`3`-CNFs: that bound is reduced (`abe_res2_bottleneck_lower_bound`) to a counting hypothesis that
is not established for random formulas. The explicit `Res(2)` lower bounds are derived through the
library's bounded-depth Frege lower bounds, its small-restriction switching lemma, and its `Res(k)`
lower bound for `WPHP^{2n}_n`, and their exponents are not claimed to match those of the paper.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Res2BottleneckLowerBoundsAtlas

open scoped Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.WeakPigeonholeComposition
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.WeakPigeonholeResArbitraryM
open PNP.RelativizedWPHPResting
open PNP.SBISmallRestrictionCore
open PNP.SBISmallRestrictionSwitchingLemma
open PNP.SBIKDNFResolutionLowerBounds
open PNP.TreeResKAndSpaceCore
open PNP.ABERes2BottleneckCore
open PNP.ABERes2RandomAndExpanderLB
open PNP.ABERes2WeakPHPLowerBound

/-! ## Section 1: Pillars -/

/-- **Pillar 1 (method).** Restriction closure of `2`-DNFs, the `2`-DNF collapse, the ABE
bottleneck lower bound, and the narrow-width reduction for independent small restrictions. -/
theorem res2_method_pillar :
    (∀ (n : Nat) (ρ : PartialRes n) (F : ResKDNF n), isKDNF 2 F = true →
      isKDNF 2 (applyResDNF ρ F) = true) ∧
    (∀ (n : Nat) (G : ResKDNF n) (C : List (Fin n)), isKDNF 2 G = true →
      (∀ t ∈ G, t ≠ [] → ∃ l ∈ t, l.var ∈ C) →
      ∃ T : ResKDT n, T.height ≤ C.length + offCover C G ∧ ∀ a, T.eval a = G.eval a) ∧
    (∀ (n : Nat) (cnf : CNF n) (π : Res2Proof cnf) (ι : Type) [Fintype ι]
      (R : ι → PartialRes n) (s w t : Nat),
      (∀ φ, isKDNF 2 φ = true → cnt (fun i => ¬ AbeGood s w φ (R i)) * 2 ^ t ≤
        Fintype.card ι) →
      0 < Fintype.card ι →
      (∀ i, ∀ δ : DAGResProof (applyResCNF (R i) cnf),
        max (cnfWidth (applyResCNF (R i) cnf)) (3 * (2 * s + w)) < δ.width) →
      2 ^ t ≤ π.lineCount) ∧
    (∀ (n W b c : Nat), 2 * b ≤ W → 0 < W → (W ^ 2 - b ^ 2) ^ c * 2 ≤ (W ^ 2) ^ c →
      ∀ (cnf : CNF n) (π : Res2Proof cnf) (s : Nat), π.lineCount < 2 ^ s →
      ∃ f : Fin n → Fin W, ∃ δ : DAGResProof (applyResCNF (bernoulliRes n W b f) cnf),
        δ.width ≤ max (cnfWidth (applyResCNF (bernoulliRes n W b f) cnf)) (3 * sbiHeight c 2 s)) :=
  ⟨abe_res2_core_summary.1, abe_res2_core_summary.2.1, abe_res2_core_summary.2.2.2.1,
    fun _ _ _ _ hb hW hc _ π s hs => res2_bernoulli_narrow_reduction hb hW hc π s hs⟩

/-- **Pillar 2 (bounded-degree and expander formulas).** The explicit `3`-CNF lower bound, the
XOR-lifted expander lower bound, and the DAG-like Resolution lower bound on random `3`-CNFs. -/
theorem res2_formula_families_pillar :
    (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
      (benSassonTseitin n).Unsatisfiable ∧ (∀ c ∈ benSassonTseitin n, c.length ≤ 3) ∧
      ∀ π : Res2Proof (benSassonTseitin n), 2 ^ (natRoot bsRootExp n / 8) ≤ π.symbolSize) ∧
    (∀ R : Nat, 14287000 ≤ R →
      ∀ (charge : Fin (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))).numV → Bool),
      totalCharge (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))) charge = true →
      ∀ π : Res2Proof (liftXorCNF (tseitinCNF (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))) charge)
        (2 * (2 ^ 2 + 1) + 8)),
        2 ^ (R ^ 5 - 2) < π.symbolSize) ∧
    (∀ n Δ : Nat, 6 ≤ Δ → PNP.ChvatalSzemerediRandomResLB.randomKCNFDAGThreshold 3 Δ ≤ n →
      ∀ F ∈ PNP.RandomKCNFExpansionConcentrationCore.goodRandomKCNFs n 3 Δ,
        F.toCNF.Unsatisfiable ∧ ∀ π : DAGResProof F.toCNF,
          2 ^ (n / PNP.ChvatalSzemerediRandomResLB.randomKCNFDAGSizeConst 3 Δ) ≤ π.size) := by
  obtain ⟨⟨N₁, h⟩, hlift, hrand, _⟩ := res2_random_and_expander_summary
  exact ⟨⟨N₁, fun n hn => ⟨(h n hn).1, (h n hn).2.1, (h n hn).2.2.1⟩⟩, hlift, hrand⟩

/-- **Pillar 3 (pigeonhole principles).** The `PHP` and `WPHP^{2n}_n` lower bounds, the
non-simulation of Cutting Planes and the strict domination by `Res(polylog n)`, and the ABE
partial-matching bound on the relativized principle. -/
theorem res2_pigeonhole_pillar :
    (∀ n : Nat, (2 ^ 17) ^ 125 ≤ n → ∀ π : Res2Proof (phpCNF n),
      2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    ¬ PSimulates res2System cuttingPlanesSystem ∧
    (∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      ∀ π : Res2Proof (wphpSurplusCNF (2 * n) n), 2 ^ natRoot 2 n < π.symbolSize) ∧
    StrictPSimulates resPolylogSystem res2System ∧
    (∀ (m r n s w : Nat) (B : AMORestriction m r n) (π : Res2Proof (relWPHPCNF m r n)),
      (∀ st ∈ π.steps, AbeGood s w st.dnf B.1.toRes) →
      min n r < B.1.size + 2 * (2 * s + w) + 1) :=
  ⟨res2_weak_php_summary.1, res2_weak_php_summary.2.1, res2_weak_php_summary.2.2.1,
    res2_weak_php_summary.2.2.2.1, res2_weak_php_summary.2.2.2.2.1⟩

/-- **Pillar 4 (library atlases at `k = 2`).** From the small-restriction atlas: the `Res(2)` lower
bound on the XOR-lifted ordering principle and the non-simulation of `Res(4 * (2 ^ 2 + 1) + 5)` by
`Res(2)`. From the relativized atlas: the unsatisfiability criterion and the strict relativized
`PHP` bound. From the weak pigeonhole atlas: tree-like Resolution needs `2 ^ n` on every `WPHP^m_n`,
while for `m ≥ bpPigeons n` DAG-like Resolution refutes it in size `≤ 2 ^ (24 * bpK n)`. -/
theorem res2_library_context_pillar :
    (∀ R : Nat, 18 * (sbiLiftConst 2 + 4 * 2 ^ 2 + 10) ≤ R →
      ∀ π : ResKProof 2 (e3OrdXorCNF (R ^ (2 * (2 ^ 2 + 1))) (4 * (2 ^ 2 + 1) + 4)),
        2 ^ (Nat.sqrt (R ^ (2 * (2 ^ 2 + 1))) - 2) < π.symbolSize) ∧
    ¬ PSimulates res2System (resKSystem (4 * (2 ^ 2 + 1) + 5)) ∧
    (∀ m r n : Nat, m ≤ r → ((relWPHPCNF m r n).Unsatisfiable ↔ n < m)) ∧
    (∀ n r : Nat, (2 ^ 17) ^ 125 ≤ n → n + 1 ≤ r → ∀ π : Res2Proof (relWPHPCNF (n + 1) r n),
      2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize) ∧
    (∀ m n : Nat, ∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.size) ∧
    (∀ m n : Nat, 2 ≤ n → bpPigeons n ≤ m →
      ∃ π : DAGResProof (wphpCNF m n), π.size ≤ 2 ^ (24 * bpK n)) :=
  ⟨PNP.SmallRestrictionSwitchingAtlas.sbi_lower_bound_pillar.1 2,
    PNP.SmallRestrictionSwitchingAtlas.sbi_lower_bound_pillar.2.2.1 2,
    PNP.RelativizedWPHPDNFAtlas.relativized_wphp_dnf_grand_atlas.1,
    fun n r hn hr π => res2_strict_relWPHP_lb n r hn hr π,
    fun m n t => (PNP.WeakPigeonholeResolutionAtlas.weak_pigeonhole_resolution_atlas.1 m n).1 t,
    fun m n hn hm => (PNP.WeakPigeonholeResolutionAtlas.weak_pigeonhole_resolution_atlas.2.1
      m n hn hm).2⟩

/-- **Pillar 5 (position of `Res(2)`).** `Res(2)` `p`-simulates DAG-like Resolution;
`Res(1) <_p Res(2) <_p Res(3)`; tree-like `Res(2)` is strictly below `Res(2)`. -/
theorem res2_position_pillar :
    PSimulates res2System dagResSystem ∧
    (PSimulates res2System (resKSystem 1) ∧ ¬ PSimulates (resKSystem 1) res2System) ∧
    (PSimulates (resKSystem 3) res2System ∧ ¬ PSimulates res2System (resKSystem 3)) ∧
    (PSimulates res2System (treeResKSystem 2) ∧ ¬ PSimulates (treeResKSystem 2) res2System) :=
  ⟨res2_p_simulates_dagRes, res2_strict_position.1, res2_strict_position.2, treeRes2_vs_res2.1⟩

/-! ## Section 2: Grand Atlas -/

/-- **`Res(2)` lower-bound grand atlas.** The conjunction of:
1. the `2`-DNF collapse and the ABE bottleneck lower bound;
2. the explicit `3`-CNF lower bound `2 ^ (⌊n ^ (1 / 5 ^ 6)⌋ / 8)` for `Res(2)`;
3. the `PHP^{n+1}_n` lower bound `2 ^ (⌊n ^ (1 / 125)⌋ / 8)` and the non-simulation of Cutting
   Planes;
4. the `WPHP^{2n}_n` lower bound `2 ^ ⌊√n⌋` and `Res(2) <_p Res(polylog n)`;
5. the ABE partial-matching bound on the relativized principle;
6. `Res(1) <_p Res(2) <_p Res(3)`. -/
theorem res2_bottleneck_lower_bounds_grand_atlas :
    (∀ (n : Nat) (G : ResKDNF n) (C : List (Fin n)), isKDNF 2 G = true →
      (∀ t ∈ G, t ≠ [] → ∃ l ∈ t, l.var ∈ C) →
      ∃ T : ResKDT n, T.height ≤ C.length + offCover C G ∧ ∀ a, T.eval a = G.eval a) ∧
    (∀ (n : Nat) (cnf : CNF n) (π : Res2Proof cnf) (ι : Type) [Fintype ι]
      (R : ι → PartialRes n) (s w t : Nat),
      (∀ φ, isKDNF 2 φ = true → cnt (fun i => ¬ AbeGood s w φ (R i)) * 2 ^ t ≤
        Fintype.card ι) →
      0 < Fintype.card ι →
      (∀ i, ∀ δ : DAGResProof (applyResCNF (R i) cnf),
        max (cnfWidth (applyResCNF (R i) cnf)) (3 * (2 * s + w)) < δ.width) →
      2 ^ t ≤ π.lineCount) ∧
    (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
      ∀ π : Res2Proof (benSassonTseitin n), 2 ^ (natRoot bsRootExp n / 8) ≤ π.symbolSize) ∧
    (∀ n : Nat, (2 ^ 17) ^ 125 ≤ n → ∀ π : Res2Proof (phpCNF n),
      2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    ¬ PSimulates res2System cuttingPlanesSystem ∧
    (∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      ∀ π : Res2Proof (wphpSurplusCNF (2 * n) n), 2 ^ natRoot 2 n < π.symbolSize) ∧
    StrictPSimulates resPolylogSystem res2System ∧
    (∀ (m r n s w : Nat) (B : AMORestriction m r n) (π : Res2Proof (relWPHPCNF m r n)),
      (∀ st ∈ π.steps, AbeGood s w st.dnf B.1.toRes) →
      min n r < B.1.size + 2 * (2 * s + w) + 1) ∧
    (PSimulates res2System (resKSystem 1) ∧ ¬ PSimulates (resKSystem 1) res2System) ∧
    (PSimulates (resKSystem 3) res2System ∧ ¬ PSimulates res2System (resKSystem 3)) := by
  obtain ⟨_, hcol, hbot, _⟩ := res2_method_pillar
  obtain ⟨⟨N₁, hbs⟩, _, _⟩ := res2_formula_families_pillar
  obtain ⟨hphp, hcp, hwphp, hpoly, hmatch⟩ := res2_pigeonhole_pillar
  obtain ⟨_, h12, h23, _⟩ := res2_position_pillar
  exact ⟨hcol, hbot, ⟨N₁, fun n hn => (hbs n hn).2.2⟩, hphp, hcp, hwphp, hpoly, hmatch, h12, h23⟩

end PNP.Res2BottleneckLowerBoundsAtlas

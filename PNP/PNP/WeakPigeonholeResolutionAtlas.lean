/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazRazborovWPHPDAGResLB
import PNP.PigeonholeSurplusPhaseTransitionAtlas

/-!
# Weak Pigeonhole Principles in Resolution: Atlas

This capstone collects, in one statement each, the resolution picture for the weak pigeonhole
formulas `wphpCNF m n` / `fwphpCNF m n` as the number of pigeons `m` grows, and places it next to the
surplus phase transition for bounded-depth Frege and `Res(k)`.

| Statement | Pigeon range | Status |
| --- | --- | --- |
| tree-like size `≥ 2 ^ n` | every `m` | proved |
| Buss–Pitassi `DAGRes` size `≤ 2 ^ (24 * (⌊√(n log₂ n)⌋ + 1))` | `m ≥ bpPigeons n` | proved |
| `TreeRes` vs. `DAGRes` separation | `n ≥ 2 ^ 16`, `m ≥ bpPigeons n` | proved |
| `DAGRes` size `> 2 ^ ⌊√n⌋ / (55 (n + 1) ^ 4)` | `n < m ≤ 2 * n`, large `n` | proved |
| `DAGRes` vs. quasi-polynomial `AC⁰`-Frege / `Res(polylog n)` | `m = 2 * n`, large `n` | proved |
| a clause mentions `≥ (n + 2) / 3` pigeons | every `m`, `n ≥ 4` | proved |
| pruning to `≤ size` relevant pigeons | every `m` | proved |
| `DAGRes` size `≥ 2 ^ r` when `c * r ^ 3 ≤ n` | every `m` | assumes `RazborovCoreBound c` |

The surplus atlas (`PigeonholeSurplusPhaseTransitionAtlas`) contributes the bounded-depth Frege and
`Res(k)` side: exponential lower bounds for strict `PHP`, and the quasi-polynomial collapse of
`WPHP(2n, n)` and `WPHP(n², n)` in `AC⁰`-Frege and `Res(polylog n)` against Krajíček's `Res(k)` bound.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WeakPigeonholeResolutionAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.BussPudlakLiarGame
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPLowerBound
open PNP.ResKCoreAndHierarchy
open PNP.WeakPigeonholeComposition
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.WeakPigeonholeResArbitraryM
open PNP.RazborovPseudoWidthWPHP
open PNP.RazRazborovWPHPDAGResLB

/-! ## Section 1: Unconditional Resolution Picture -/

/-- **Unconditional weak pigeonhole resolution atlas.**
1. Tree-like resolution needs size `≥ 2 ^ n` on `wphpCNF m n` and `fwphpCNF m n` for every `m`.
2. For `n ≥ 2` and `m ≥ bpPigeons n ≤ 2 ^ (6 * bpK n)`, `DAGRes` refutes `wphpCNF m n` in size
   `≤ 2 ^ (24 * bpK n)`, where `bpK n = ⌊√(n log₂ n)⌋ + 1`.
3. For `n ≥ 2 ^ 16` and `m ≥ bpPigeons n`, `DAGRes` is strictly below `2 ^ n ≤` every tree-like size.
4. For large `n` and `n < m ≤ 2 * n`, every `DAGRes` refutation of `wphpCNF m n` satisfies
   `2 ^ ⌊√n⌋ < 55 * (n + 1) ^ 4 * size`.
5. For large `n`, every `DAGRes` refutation of `WPHP(2n, n)` exceeds the quasi-polynomial
   `AC⁰`-Frege and `Res(polylog n)` refutation sizes, which exist.
6. For `n ≥ 4` and every `m`, every `DAGRes` refutation of `fwphpCNF m n` contains a clause mentioning
   `≥ (n + 2) / 3` pigeons, uses the pigeon clauses of between `n + 1` and `size` pigeons, and refutes
   the corresponding relativized formula. -/
theorem weak_pigeonhole_resolution_atlas :
    (∀ (m n : Nat), (∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.size) ∧
      (∀ t : TreeResProof (fwphpCNF m n), 2 ^ n ≤ t.tree.size)) ∧
    (∀ (m n : Nat), 2 ≤ n → bpPigeons n ≤ m →
      bpPigeons n ≤ 2 ^ (6 * bpK n) ∧ ∃ π : DAGResProof (wphpCNF m n), π.size ≤ 2 ^ (24 * bpK n)) ∧
    (∀ (m n : Nat), 2 ^ 16 ≤ n → bpPigeons n ≤ m →
      (∃ π : DAGResProof (wphpCNF m n), π.size < 2 ^ n) ∧
      ∀ t : TreeResProof (wphpCNF m n), 2 ^ (24 * bpK n) < t.tree.size) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : DAGResProof (wphpCNF m n), 2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * π.size) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      (∃ π : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4,
        π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2)) ∧
      (∃ ρ : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        ρ.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∀ δ : DAGResProof (wphpCNF (2 * n) n),
        2 ^ (124 * (ceilLog2 n + 2) ^ 2) < δ.size ∧ 2 ^ (32 * (ceilLog2 n + 2) ^ 3) < δ.size)) ∧
    (∀ (m n : Nat), 4 ≤ n → ∀ π : DAGResProof (fwphpCNF m n),
      (∃ C ∈ π.steps.map DAGResStep.clause, (n + 2) / 3 ≤ pigeonWidth C) ∧
      (∃ U : List (Fin m), U.Nodup ∧ U.length ≤ π.size ∧ n + 1 ≤ U.length ∧
        ∃ π' : DAGResProof (fwphpOn U n), π'.size = π.size)) := by
  refine ⟨fun m n => ⟨fun t => (treeRes_wphp_arbitrary_m_lb m n t).2,
      fun t => (treeRes_fwphp_arbitrary_m_lb m n t).2⟩,
    fun m n hn hm => ⟨bpPigeons_le n hn, buss_pitassi_wphp_subexp_dagRes_ub m n hn hm⟩,
    fun m n hn hm => ?_, wphp_dagRes_subexp_lb_le2n, dagRes_vs_ac0Frege_resPolylog_wphp2n,
    fun m n hn π => ⟨fwphp_dagRes_pigeonWidth_lb m n hn π, fwphp_dagRes_prune π⟩⟩
  obtain ⟨⟨π, _, hπ⟩, ht⟩ := treeRes_vs_dagRes_large_m_separation m n hn hm
  exact ⟨⟨π, hπ⟩, fun t => (ht t).2⟩

/-! ## Section 2: Conditional Arbitrary-`m` Lower Bound -/

/-- **Conditional arbitrary-`m` atlas.** Assuming Razborov's core bound `RazborovCoreBound c`
(`c ≥ 1`, not proved here), for every `m` and every `r` with `c * r ^ 3 ≤ n`, every `DAGRes`
refutation of `wphpCNF m n` or `fwphpCNF m n` has size `≥ 2 ^ r`; combined with the Buss–Pitassi upper
bound this pins the `DAGRes` complexity of `wphpCNF m n` for `m ≥ bpPigeons n` between `2 ^ r` and
`2 ^ (24 * bpK n)`. -/
theorem weak_pigeonhole_resolution_atlas_of_core (c : Nat) (hc : 1 ≤ c)
    (hcore : RazborovCoreBound c) :
    (∀ (m n r : Nat), c * r ^ 3 ≤ n →
      (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size)) ∧
    (∀ (m n r : Nat), 2 ≤ n → bpPigeons n ≤ m → c * r ^ 3 ≤ n →
      ∃ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size ∧ π.size ≤ 2 ^ (24 * bpK n)) := by
  refine ⟨fun m n r hr => raz_razborov_wphp_dagRes_exp_lb c hc hcore m n r hr,
    fun m n r hn hm hr => ?_⟩
  obtain ⟨π, hπ⟩ := buss_pitassi_wphp_subexp_dagRes_ub m n hn hm
  exact ⟨π, (raz_razborov_wphp_dagRes_exp_lb c hc hcore m n r hr).2 π, hπ⟩

/-! ## Section 3: Combination with the Surplus Phase-Transition Atlas -/

/-- **Resolution and bounded-depth Frege on weak pigeonhole principles.** The unconditional
resolution atlas together with the surplus phase-transition facts for `WPHP(2n, n)` and `WPHP(n², n)`:
quasi-polynomial depth-`1` `AC⁰`-Frege and `Res(⌈log₂ n⌉ + 2)` refutations of `WPHP(n², n)`, and
Krajíček's `2 ^ ⌊√n⌋` lower bound for every constant-width `Res(k)` on `WPHP(2n, n)`. -/
theorem weak_pigeonhole_resolution_and_frege_atlas :
    (∀ (m n : Nat), ∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.size) ∧
    (∀ (m n : Nat), 2 ^ 16 ≤ n → bpPigeons n ≤ m →
      ∃ π : DAGResProof (wphpCNF m n), π.size < 2 ^ n) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : DAGResProof (wphpCNF m n), 2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * π.size) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1,
        π.symbolSize ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2)) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∀ k : Nat, ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ (n : Nat), N₀ ≤ n →
      ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)), 2 ^ (natRoot 2 n) < π.symbolSize) := by
  obtain ⟨hTree, _, hSep, hLe2n, _, _⟩ := weak_pigeonhole_resolution_atlas
  obtain ⟨_, ⟨hwSqA, _, hwSqR, _, hResKW, _, _⟩, _⟩ :=
    PNP.PigeonholeSurplusPhaseTransitionAtlas.pigeonhole_surplus_phase_transition_atlas
  exact ⟨fun m n t => (hTree m n).1 t, fun m n hn hm => (hSep m n hn hm).1, hLe2n, hwSqA, hwSqR,
    hResKW⟩

end PNP.WeakPigeonholeResolutionAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussPitassiWPHPBinaryTreeCore
import PNP.BussPitassiSubexpResolutionUB
import PNP.PitassiRazRegularResWPHPLB
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.WeakPigeonholeRLogAtlas
import PNP.TreeVsDAGNearOptimalResolutionAtlas

/-!
# Weak Pigeonhole Subexponential Resolution Atlas (Buss–Pitassi & Pitassi–Raz)

This capstone atlas unites the three-module formalization of Samuel R. Buss & Toniann Pitassi's
(*Computer Science Logic (CSL 1997)*, LNCS 1414:149–156, 1998, `doi:10.1007/bfb0028012`)
subexponential `2^{O(√(n log n))}` Resolution upper bound for the weak pigeonhole principle
`WPHP^m_n` and its companion lower bounds (Buss–Turán 1988, Haken 1985, and Toniann Pitassi &
Ran Raz, *Combinatorica* 24(3):503–524, 2004, `doi:10.1007/s00493-004-0030-y`), together with the
library's published bridges (`PNP.PigeonholeTreeResolution`, `PNP.DAGResolutionWidthSize`,
`PNP.WeakPigeonholeRLogAtlas`, and `PNP.TreeVsDAGNearOptimalResolutionAtlas`).

## Main Pillars

1. **Pillar 1 — Binary-Tree / `b`-Way Hole-Splitting Core (`PNP.BussPitassiWPHPBinaryTreeCore`):**
   - Monotone positive block clauses `bpBlockClause m n P H`, exact width `|P| * |H|`, binary-tree
     hole-splitting step `bp_binary_hole_split_step`, and `b`-way hole-splitting step
     `bp_hole_split_step`.
   - Compositional hole-ordered `SearchROBP` tournament engine `bp_wphp_holeOrdered_searchROBP_param`,
     compiling via `searchROBPToRegularRes` to exact-size `RegularResProof` and `DAGResProof`
     refutations of size `≤ M + 12 * k * 2 ^ k * M ^ 2` for `M = (k + 1) ^ L ≤ m` and `n ≤ k * L`.
2. **Pillar 2 — Subexponential `2^{6 · ⌈√(n · ⌈log₂ n⌉)⌉}` Upper Bound & Unified `(m, n)` Trade-Off
   (`PNP.BussPitassiSubexpResolutionUB`):**
   - Unconditional `buss_pitassi_wphp_subexp_ub` & `buss_pitassi_fwphp_subexp_ub`: for every
     `n ≥ 4` and `m ≥ 2 ^ bpRadius n`, hole-ordered `SearchROBP`, `RegularResProof`, and
     `DAGResProof` refutations of size `≤ 2 ^ (6 * bpRadius n)`.
   - Sharp separation threshold `six_mul_bpRadius_lt` (`6 * bpRadius n < n` for all `n ≥ 512`),
     concrete small-`n` witnesses (`n = 2, 3, 4`), and the unified general `(m, n)` trade-off
     `bp_wphp_tradeoff_ub` recovering `2 ^ O(n)` (`m = n + 1`), `m ^ 2 * 2 ^ O(n / c)`
     (`m ≥ (n + 1) ^ c`), `2 ^ (6 * bpRadius n)` (`m ≥ 2 ^ bpRadius n`), and polynomial-in-`m`
     `≤ 25 * m ^ 2` (`m ≥ 2 ^ n`).
3. **Pillar 3 — `TreeRes`, Buss–Turán / Haken, & Hole-Ordered Regular Resolution Lower Bounds
   (`PNP.PitassiRazRegularResWPHPLB`):**
   - Unconditional `TreeRes` exponential lower bound `≥ 2 ^ n` for ALL `m`, and unconditional
     exponential separation `TreeRes ⊊_p RegularRes` (`n ≥ 512`, `m ≥ 2 ^ bpRadius n`).
   - Unconditional arbitrary-`m` quadratic Haken width lower bound (`((n + 2) / 3)` pigeons ×
     `((n + 2) / 3)` Haken-covered holes) and unconditional Buss–Turán / Haken `2 ^ Ω(n ^ 2 / m)`
     lower bound for ALL `RegularRes` and `DAGRes`, giving `2 ^ Ω(n)` at `m = n + 1` and `m = 2n`
     and `2 ^ Ω(n / log n)` at `m ≤ n * ⌈log₂ n⌉`.
   - Unconditional arbitrary-`m` `2 ^ ⌊√n⌋` lower bound for every hole-ordered `SearchROBP`,
     unconditionally sandwiching hole-ordered regular resolution on `WPHP^m_n` (`m ≥ 2 ^ bpRadius n`)
     between `2 ^ ⌊√n⌋` and `2 ^ (6 * bpRadius n)`.
4. **Pillar 4 — Published Proof-Complexity Context:**
   - Integrates `PHP^{n+1}_n` `TreeRes` lower bounds (`PNP.PigeonholeTreeResolution`), BSW
     width-to-size & `TreeRes ⊆ DAGRes` (`PNP.DAGResolutionWidthSize`), the quasipolynomial
     `R(log)` / `AC⁰`-Frege / `TC⁰`-Frege `WPHP` map (`PNP.WeakPigeonholeRLogAtlas`), and
     the general `TreeRes` vs. `DAGRes` pebbling landscape (`PNP.TreeVsDAGNearOptimalResolutionAtlas`).

## Full `m`-Regime Threshold Chart & Honest Scope Notes

| `m`-Regime | `TreeRes` | `HoleOrdered RegularRes` | `RegularRes` / `DAGRes` | `R(log)` / `TC⁰`-Frege |
| --- | --- | --- | --- | --- |
| `m = n + 1` (`PHP`) | `≥ 2^n` | `2^Θ(n)` (`LB 2^{n/3000}`) | `2^Θ(n)` (`LB 2^{n/3000}`) | `R(log)` exp; `TC⁰` poly |
| `m = 2n` | `≥ 2^n` | `≥ 2^(n/3000)` | `≥ 2^(n/3000)` | `R(log)`/`AC⁰` quasi-poly |
| `m = n·⌈log₂ n⌉` | `≥ 2^n` | `≥ 2^Ω(n/log n)` | `≥ 2^Ω(n/log n)` | `R(log)` quasi-poly |
| `m = n²` | `≥ 2^n` | `≥ 2^⌊√n⌋` | width `≥(n+2)/3`; `2^{Ω(n^{1/3})}`* | `Res(log n)`: `n^{O(log n)}` |
| `m = 2^{bpRadius n}` | `≥ 2^n` | `[2^⌊√n⌋, 2^{6·bpRadius n}]` | UB `2^{6·bpRadius n}`; LB† | `R(log)` sublin. in `m` |
| `m ≥ 2^n` | `≥ 2^n` | `[2^⌊√n⌋, 25·m²]` | UB `≤ 25·m²` (poly in `m`) | `R(log)` sublinear in `m` |

Scope legend: all entries above are proved **unconditionally** except `(*)` (which assumes
`RazborovCoreBound c` for arbitrary-`m` general `DAGRes`) and `(†)` (which assumes
`PitassiRazRegularWPHPBound c n₀` for unrestricted non-hole-ordered `RegularRes` at `m ≥ n²`).

All theorems in this module are proved strictly within Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WeakPigeonholeSubexpResAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.RegularResAndROBP
open PNP.BussPudlakLiarGame (ceilLog2)
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.ResKCoreAndHierarchy (resKSystem)
open PNP.KrajicekRLogAndWPHPCore (RLogVarProof RLogSizeProof rLogVarSystem rLogSizeSystem
  strictPhpCNF doubleWphpCNF squareWphpCNF)
open PNP.KrajicekRLogWPHPUpperBounds (StrictQPSimulates)
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.RazborovPseudoWidthWPHP
open PNP.RazRazborovWPHPDAGResLB
open PNP.BussPitassiWPHPBinaryTreeCore
open PNP.BussPitassiSubexpResolutionUB
open PNP.PitassiRazRegularResWPHPLB
open PNP.WeakPigeonholeRLogAtlas
open PNP.TreeVsDAGNearOptimalResolutionAtlas

/-! ## Section 1: Four Unconditional Pillars -/

/-- **Pillar 1 (`pillar1_bp_binary_tree_and_hole_split_core`):**
Exact block-clause width/semantics, monotone binary-tree and `b`-way hole-splitting derivations,
and the compositional hole-ordered `SearchROBP` / `RegularResProof` / `DAGResProof` engine of
size `≤ M + 12 * k * 2 ^ k * M ^ 2` for `M = (k + 1) ^ L ≤ m` and `n ≤ k * L`. -/
theorem pillar1_bp_binary_tree_and_hole_split_core :
    (∀ (m n : Nat) (P : List (Fin m)) (H : List (Fin n)),
      (bpBlockClause m n P H).length = P.length * H.length ∧
      ∀ a : Assignment (m * n),
        (bpBlockClause m n P H).eval a = true ↔
          ∃ i ∈ P, ∃ j ∈ H, a (wphpVar m n i j) = true) ∧
    (∀ {m n : Nat} (P_L P_R : List (Fin m)), PigeonDisjoint P_L P_R →
      ∀ (H : List (Fin n)) (h : Fin n) (D : ResDeriv (wphpCNF m n)),
        D.Covers (bpBlockClause m n P_L H) → D.Covers (bpBlockClause m n P_R H) →
        ∃ D' : ResDeriv (wphpCNF m n), D.Le D' ∧
          D'.len ≤ D.len + (2 * (P_L.length + P_R.length) ^ 2 + (P_L.length + P_R.length)) ∧
          D'.Covers (bpBlockClause m n (P_L ++ P_R) (H.filter fun j => decide (j ≠ h)))) ∧
    (∀ (k L m n : Nat) (hn : 0 < n), 1 ≤ k → n ≤ k * L → (k + 1) ^ L ≤ m →
      (∃ B : SearchROBP (wphpCNF m n),
        IsStdHoleOrderedROBP hn B.nodes ∧
        B.size ≤ (k + 1) ^ L + 12 * k * 2 ^ k * ((k + 1) ^ L) ^ 2) ∧
      (∃ π : RegularResProof (wphpCNF m n),
        π.size ≤ (k + 1) ^ L + 12 * k * 2 ^ k * ((k + 1) ^ L) ^ 2) ∧
      (∃ δ : DAGResProof (wphpCNF m n),
        δ.size ≤ (k + 1) ^ L + 12 * k * 2 ^ k * ((k + 1) ^ L) ^ 2)) :=
  ⟨fun m n P H => ⟨bpBlockClause_length m n P H, bpBlockClause_eval_iff P H⟩,
   fun P_L P_R hdisj H h D hL hR => bp_binary_hole_split_step P_L P_R hdisj H h D hL hR,
   fun k L m n hn hk hcov hM =>
     ⟨bp_wphp_holeOrdered_searchROBP_param k L m n hn hk hcov hM,
      bp_wphp_regularRes_ub_param k L m n hn hk hcov hM,
      bp_wphp_dagRes_ub_param k L m n hn hk hcov hM⟩⟩

/-- **Pillar 2 (`pillar2_bp_subexp_ub_and_tradeoff`):**
Unconditional Buss–Pitassi `2 ^ (6 * bpRadius n)` upper bound for `n ≥ 4` and `m ≥ 2 ^ bpRadius n`,
sharp separation threshold `6 * bpRadius n < n` (`n ≥ 512`), concrete witnesses for `n = 2, 3, 4`,
and the unified parametric `(m, n)` trade-off recovering `m = n + 1` (`2 ^ O(n)`),
`m ≥ (n + 1) ^ c` (`m ^ 2 * 2 ^ O(n / c)`), and `m ≥ 2 ^ n` (`≤ 25 * m ^ 2`, polynomial in `m`). -/
theorem pillar2_bp_subexp_ub_and_tradeoff :
    (∀ (m n : Nat), 4 ≤ n → 2 ^ bpRadius n ≤ m →
      (∃ π : RegularResProof (wphpCNF m n), π.size ≤ 2 ^ (6 * bpRadius n)) ∧
      (∃ δ : DAGResProof (wphpCNF m n), δ.size ≤ 2 ^ (6 * bpRadius n)) ∧
      (∃ πf : RegularResProof (fwphpCNF m n), πf.size ≤ 2 ^ (6 * bpRadius n))) ∧
    (∀ n : Nat, 512 ≤ n → 6 * bpRadius n < n) ∧
    ((∃ π : RegularResProof (wphpCNF 4 2), π.size ≤ 400) ∧
     (∃ π : RegularResProof (wphpCNF 8 3), π.size ≤ 1600) ∧
     (∃ π : RegularResProof (wphpCNF 8 4), π.size ≤ 20000)) ∧
    (∀ (m n : Nat), 1 ≤ n → n + 1 ≤ m →
      ∃ π : RegularResProof (wphpCNF m n),
        π.size ≤ m + 12 * bpTradeoffK m n * 2 ^ bpTradeoffK m n * m ^ 2) ∧
    (∀ n : Nat, 1 ≤ n →
      ∃ π : RegularResProof (wphpCNF (n + 1) n), π.size ≤ 13 * n * (n + 1) ^ 2 * 2 ^ n) ∧
    (∀ (m n : Nat), 1 ≤ n → 2 ^ n ≤ m →
      ∃ π : RegularResProof (wphpCNF m n), π.size ≤ 25 * m ^ 2) :=
  ⟨fun m n hn hm =>
     ⟨(buss_pitassi_wphp_subexp_ub m n hn hm).2.1,
      (buss_pitassi_wphp_subexp_ub m n hn hm).2.2,
      (buss_pitassi_fwphp_subexp_ub m n hn hm).2.1⟩,
   fun _ hn => six_mul_bpRadius_lt hn,
   ⟨bp_witness_n2.2, bp_witness_n3.2, bp_witness_n4.2⟩,
   fun m n hn hm => (bp_wphp_tradeoff_ub m n hn hm).2.1,
   bp_wphp_strict_php_ub,
   fun m n hn hm =>
     let ⟨π, _, hπ⟩ := (bp_wphp_exp_m_poly_size_ub m n hn hm).2
     ⟨π, hπ⟩⟩

/-- **Pillar 3 (`pillar3_tree_buss_turan_and_hole_ordered_lbs`):**
Unconditional lower bounds across the resolution hierarchy on `WPHP^m_n`:
1. `TreeRes` size `≥ 2 ^ n` for ALL `m` and strict separation `TreeRes ⊊_p RegularRes` (`n ≥ 512`),
2. Arbitrary-`m` quadratic Haken width (`((n + 2) / 3)`-Haken-fat clause in every `DAGRes` refutation),
3. Unconditional Buss–Turán / Haken `2 ^ Ω(n ^ 2 / m)` lower bound for ALL `RegularRes` and `DAGRes`
   (yielding `2 ^ (n / 3000)` at `m = n + 1` and `m = 2n`, and `2 ^ Ω(n / log n)` at `m ≤ n log₂ n`),
4. Unconditional arbitrary-`m` `2 ^ ⌊√n⌋` lower bound for every hole-ordered `SearchROBP`,
   sandwiching hole-ordered regular resolution between `2 ^ ⌊√n⌋` and `2 ^ (6 * bpRadius n)`. -/
theorem pillar3_tree_buss_turan_and_hole_ordered_lbs :
    (∀ (m n : Nat), (∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.size) ∧
      (∀ t : TreeResProof (fwphpCNF m n), 2 ^ n ≤ t.tree.size)) ∧
    (∀ (m n : Nat), 512 ≤ n → 2 ^ bpRadius n ≤ m →
      (∃ π : RegularResProof (wphpCNF m n), π.size < 2 ^ n) ∧
      ∀ t : TreeResProof (wphpCNF m n), 2 ^ (6 * bpRadius n) < t.tree.size) ∧
    (∀ (m n : Nat), 4 ≤ n → ∀ π : DAGResProof (fwphpCNF m n),
      ∃ C ∈ π.steps.map DAGResStep.clause, IsHakenFat ((n + 2) / 3) C) ∧
    (∀ (m n : Nat), 12 ≤ n → n + 1 ≤ m →
      (∀ π : RegularResProof (fwphpCNF m n), 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF m n), 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size)) ∧
    (∀ n : Nat, 24 ≤ n →
      (∀ π : DAGResProof (wphpCNF (n + 1) n), 2 ^ (n / 3000) ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF (2 * n) n), 2 ^ (n / 3000) ≤ π.size)) ∧
    (∀ (m n : Nat) (hn : 4 ≤ n), 2 ^ bpRadius n ≤ m →
      (∃ B : SearchROBP (wphpCNF m n),
        IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes ∧
        2 ^ Nat.sqrt n ≤ B.size ∧ B.size ≤ 2 ^ (6 * bpRadius n)) ∧
      (∀ B : SearchROBP (fwphpCNF m n),
        IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes → 2 ^ Nat.sqrt n ≤ B.size)) :=
  ⟨fun m n => ⟨fun t => (treeRes_wphp_arbitrary_m_exp_lb m n).1 t |>.2,
               fun t => (treeRes_wphp_arbitrary_m_exp_lb m n).2 t |>.2⟩,
   fun m n hn hm =>
     let h := treeRes_vs_regularRes_wphp_separation m n hn hm
     ⟨let ⟨π, _, hlt⟩ := h.1; ⟨π, hlt⟩, fun t => (h.2.2.1 t).1⟩,
   fun m n hn => (wphp_dagRes_quadratic_haken_width_lb m n hn).1,
   fun m n hn hm =>
     ⟨(buss_turan_wphp_regularRes_lb m n hn hm).1, (buss_turan_wphp_dagRes_lb m n hn hm).2⟩,
   fun n hn =>
     ⟨(buss_turan_regime_corollaries n hn).1, (buss_turan_regime_corollaries n hn).2.1⟩,
   fun m n hn hm => holeOrdered_searchROBP_wphp_sandwich m n hn hm⟩

/-- **Pillar 4 (`pillar4_published_resolution_and_rLog_bridges`):**
Bridges our subexponential resolution `WPHP` formalization directly into the library's published
`PHP` tree-resolution lower bound (`PNP.PigeonholeTreeResolution`), `TreeRes ⊆ DAGRes` embedding &
BSW width-to-size (`PNP.DAGResolutionWidthSize`), the quasipolynomial `R(log)` / `TC⁰`-Frege `WPHP`
hierarchy (`PNP.WeakPigeonholeRLogAtlas`), and general `TreeRes` vs. `DAGRes` depth unwinding
(`PNP.TreeVsDAGNearOptimalResolutionAtlas`). -/
theorem pillar4_published_resolution_and_rLog_bridges :
    (∀ (n : Nat) (t : TreeResProof (phpCNF n)), 2 ^ n ≤ t.tree.leaves) ∧
    (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      ∃ π : DAGResProof cnf, π.size ≤ t.tree.size) ∧
    (∀ n : Nat, 2 ≤ n →
      (∃ π : RLogVarProof 1 (squareWphpCNF n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
        π.symbolSize ≤ n ^ (104 * (ceilLog2 n + 2))) ∧
      (∃ π : RLogSizeProof 1 (doubleWphpCNF n),
        π.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3))) ∧
    (StrictQPSimulates (rLogSizeSystem 1) dagResSystem ∧
      (∀ k : Nat, StrictQPSimulates (rLogSizeSystem 1) (resKSystem k)) ∧
      (∀ c d : Nat, 1 ≤ d → StrictQPSimulates (tc0PKFregeSystem d) (rLogSizeSystem c))) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      ∃ t : TreeResProof cnf,
        ResolutionDepthAndSearchTreeCore.treeResProofHeight t ≤
          ResolutionDepthAndSearchTreeCore.dagResDepth π ∧
        t.tree.leaves ≤ 2 ^ ResolutionDepthAndSearchTreeCore.dagResDepth π) :=
  ⟨fun n t => (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).1,
   fun t => let ⟨π, hsz, _⟩ := treeRes_embeds_in_dagRes t; ⟨π, hsz⟩,
   weak_pigeonhole_rLog_grand_atlas.2.2.1,
   ⟨weak_pigeonhole_rLog_grand_atlas.2.2.2.2.1.1,
    weak_pigeonhole_rLog_grand_atlas.2.2.2.2.1.2.1,
    weak_pigeonhole_rLog_grand_atlas.2.2.2.2.1.2.2.2⟩,
   tree_vs_dag_near_optimal_resolution_grand_atlas.1.1⟩

/-! ## Section 2: Scoped Arbitrary-Order `RegularRes` / `DAGRes` Bridge & Grand Atlas -/

/-- **Scoped Unrestricted Regular & DAG Resolution Sandwich
(`weak_pigeonhole_subexp_res_scoped_sandwich`):**
Combines our unconditional Buss–Pitassi `2 ^ (6 * bpRadius n)` upper bound with the explicitly
scoped arbitrary-order `PitassiRazRegularWPHPBound` (`RegularRes`) and `RazborovCoreBound`
(`DAGRes` / `RegularRes`) lower-bound interfaces. -/
theorem weak_pigeonhole_subexp_res_scoped_sandwich :
    (∀ (c n₀ m n : Nat), PitassiRazRegularWPHPBound c n₀ → 4 ≤ n → n₀ ≤ n → 2 ^ bpRadius n ≤ m →
      ∃ π : RegularResProof (wphpCNF m n),
        2 ^ (bpRadius n / c) ≤ π.size ∧ π.size ≤ 2 ^ (6 * bpRadius n)) ∧
    (∀ (c : Nat), 1 ≤ c → RazborovCoreBound c →
      ∀ (m n r : Nat), c * r ^ 3 ≤ n →
        (∀ π : RegularResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
        (∀ δ : DAGResProof (wphpCNF m n), 2 ^ r ≤ δ.size)) :=
  ⟨fun c n₀ m n hPR hn4 hn0 hm =>
     (pitassi_raz_regularRes_tight_sandwich_of_bound c n₀ hPR m n hn4 hn0 hm).1,
   fun c hc hcore m n r hr =>
     ⟨(regularRes_wphp_arbitrary_m_lb_of_razborov_core c hc hcore m n r hr).1,
      (regularRes_wphp_arbitrary_m_lb_of_razborov_core c hc hcore m n r hr).2.2⟩⟩

/-- **Unified Weak Pigeonhole Subexponential Resolution Grand Atlas
(`weak_pigeonhole_subexp_res_grand_atlas`):**
Single-theorem unconditional conjunction uniting Pillars 1–4 across the entire `m`-regime map
(`m = n + 1`, `m = 2n`, `m = n²`, `m = 2 ^ bpRadius n`, `m ≥ 2 ^ n`, and arbitrary `m`) and
across `TreeRes`, hole-ordered `SearchROBP`, `RegularRes`, `DAGRes`, `R(log)`, and `TC⁰`-Frege. -/
theorem weak_pigeonhole_subexp_res_grand_atlas :
    (∀ (k L m n : Nat) (hn : 0 < n), 1 ≤ k → n ≤ k * L → (k + 1) ^ L ≤ m →
      ∃ B : SearchROBP (wphpCNF m n),
        IsStdHoleOrderedROBP hn B.nodes ∧
        B.size ≤ (k + 1) ^ L + 12 * k * 2 ^ k * ((k + 1) ^ L) ^ 2) ∧
    (∀ (m n : Nat), 4 ≤ n → 2 ^ bpRadius n ≤ m →
      (∃ π : RegularResProof (wphpCNF m n), π.size ≤ 2 ^ (6 * bpRadius n)) ∧
      (∃ δ : DAGResProof (wphpCNF m n), δ.size ≤ 2 ^ (6 * bpRadius n))) ∧
    (∀ (m n : Nat), 1 ≤ n → n + 1 ≤ m →
      ∃ π : RegularResProof (wphpCNF m n),
        π.size ≤ m + 12 * bpTradeoffK m n * 2 ^ bpTradeoffK m n * m ^ 2) ∧
    (∀ (m n : Nat), 1 ≤ n → 2 ^ n ≤ m →
      ∃ π : RegularResProof (wphpCNF m n), π.size ≤ 25 * m ^ 2) ∧
    (∀ (m n : Nat), 512 ≤ n → 2 ^ bpRadius n ≤ m →
      (∃ π : RegularResProof (wphpCNF m n), π.size < 2 ^ n) ∧
      ∀ t : TreeResProof (wphpCNF m n), 2 ^ (6 * bpRadius n) < t.tree.size) ∧
    (∀ (m n : Nat), 12 ≤ n → n + 1 ≤ m →
      (∀ π : RegularResProof (fwphpCNF m n), 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF m n), 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size)) ∧
    (∀ n : Nat, 24 ≤ n →
      (∀ π : DAGResProof (wphpCNF (n + 1) n), 2 ^ (n / 3000) ≤ π.size) ∧
      (∀ π : DAGResProof (wphpCNF (2 * n) n), 2 ^ (n / 3000) ≤ π.size)) ∧
    (∀ (m n : Nat) (hn : 4 ≤ n), 2 ^ bpRadius n ≤ m →
      (∃ B : SearchROBP (wphpCNF m n),
        IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes ∧
        2 ^ Nat.sqrt n ≤ B.size ∧ B.size ≤ 2 ^ (6 * bpRadius n)) ∧
      (∀ B : SearchROBP (fwphpCNF m n),
        IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes → 2 ^ Nat.sqrt n ≤ B.size)) ∧
    (∀ n : Nat, 2 ≤ n →
      (∃ π : RLogVarProof 1 (squareWphpCNF n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
        π.symbolSize ≤ n ^ (104 * (ceilLog2 n + 2))) ∧
      (∃ π : RLogSizeProof 1 (doubleWphpCNF n),
        π.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3))) ∧
    (StrictQPSimulates (rLogSizeSystem 1) dagResSystem ∧
      (∀ c d : Nat, 1 ≤ d → StrictQPSimulates (tc0PKFregeSystem d) (rLogSizeSystem c))) :=
  ⟨fun k L m n hn hk hcov hM => (pillar1_bp_binary_tree_and_hole_split_core.2.2 k L m n hn hk hcov hM).1,
   fun m n hn hm =>
     ⟨(pillar2_bp_subexp_ub_and_tradeoff.1 m n hn hm).1,
      (pillar2_bp_subexp_ub_and_tradeoff.1 m n hn hm).2.1⟩,
   pillar2_bp_subexp_ub_and_tradeoff.2.2.2.1,
   pillar2_bp_subexp_ub_and_tradeoff.2.2.2.2.2,
   pillar3_tree_buss_turan_and_hole_ordered_lbs.2.1,
   pillar3_tree_buss_turan_and_hole_ordered_lbs.2.2.2.1,
   pillar3_tree_buss_turan_and_hole_ordered_lbs.2.2.2.2.1,
   pillar3_tree_buss_turan_and_hole_ordered_lbs.2.2.2.2.2,
   pillar4_published_resolution_and_rLog_bridges.2.2.1,
   ⟨pillar4_published_resolution_and_rLog_bridges.2.2.2.1.1,
    pillar4_published_resolution_and_rLog_bridges.2.2.2.1.2.2⟩⟩

end PNP.WeakPigeonholeSubexpResAtlas

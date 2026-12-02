/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekRLogAndWPHPCore
import PNP.ParisWilkieWoodsHalvingCompiler
import PNP.QuasiPolyAC0FregeAndResPolylogWPHP
import PNP.RazRazborovWPHPDAGResLB
import PNP.BussFregePHPPolyProof

/-!
# Quasipolynomial `R(log)` Upper Bounds for Weak Pigeonhole Principles & `DAGRes` Separations

This module develops the binary-tree / tournament-splitting pigeonhole compression bounds and
assembles quasipolynomial `R(log)` upper bounds across all four weak pigeonhole regimes
(`WPHP^{2n}_n`, `WPHP^{n²}_n`, arbitrary `m ≥ n²`, and `WPHP^{2^{⌊n^{1/r}⌋}}_n`) and all four
structural variants (`wphp`, `fwphp`, `ontoWphp`, `bijWphp`), establishing unconditional
quasipolynomial proof-system separations above `TreeRes`, `DAGRes`, and constant-width `Res(k)`.

## Main Components

1. **Section 1 — Binary-Tree / Tournament-Splitting Pigeonhole Compression:**
   - Formalizes `TournamentNode` and `buildTournamentTree m` modeling recursive hole-range halving
     `m ↦ (m / 2, m - m / 2)` down to single-hole collision leaves (`m = 1`), proving exact leaf
     count (`tournament_leafCount_eq`), linear node count (`tournament_nodeCount_le`), and
     logarithmic halving depth (`tournament_depth_le_ceilLog2`).
   - Proves the tournament conjunction-width and DNF-size recurrences
     (`tournament_compression_bounds`) together with the exact `n^{O(log n)}` bound
     `two_pow_26_logSq_le_n_pow` (`2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2) ≤ n ^ (104 * (⌈log₂ n⌉ + 2))`).
2. **Section 2 — Quasipolynomial `R(log)` Upper Bounds Across Regimes & Variants:**
   - **`WPHP^{n²}_n`:** variable-relative `RLogVarProof 1` (`Res(⌈log₂ n⌉ + 2)`) of symbol size
     `≤ 2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2) ≤ n ^ (104 * (⌈log₂ n⌉ + 2))` and size-relative
     `RLogSizeProof 1` of symbol size `≤ 2 ^ (27 * (⌈log₂ n⌉ + 2) ^ 2)`, lifted to all four
     variants (`wphp`, `fwphp`, `ontoWphp`, `bijWphp`).
   - **`WPHP^m_n` (`m ≥ n²`) & `WPHP^{2^{⌊n^{1/r}⌋}}_n`:** monotone `Res(⌈log₂ n⌉ + 2)` upper
     bound for arbitrary `m ≥ n²`, yielding strictly sublinear (in `m`) refutations of
     `expRootWphpCNF r n` (`symbolSize < 2 ^ natRoot r n` for all large `n`).
   - **`WPHP^{2n}_n`:** Krajíček size-relative `RLogSizeProof 1` refutation of symbol size
     `≤ 2 ^ (33 * (⌈log₂ n⌉ + 2) ^ 3)`, variable-relative `RPolylogVarProof 1 2` refutation of
     size `≤ 2 ^ (32 * (⌈log₂ n⌉ + 2) ^ 3)`, and depth-`4` `AC⁰`-Frege refutation of size
     `≤ 2 ^ (124 * (⌈log₂ n⌉ + 2) ^ 2)`, lifted to all four variants.
3. **Section 3 — Quasipolynomial Simulation (`QPSimulates`) & Strict Separations:**
   - Defines `QPSimulates` and `StrictQPSimulates`, proving `qpsimulates_of_psimulates`.
   - Proves **unconditionally** `DAGRes ⊊_{qp} R(log)` (`dagRes_strictly_qp_below_rLogSize`) and
     `Res(k) ⊊_{qp} R(log)` (`resK_strictly_qp_below_rLogSize`) for every constant `k`, witnessed
     by `WPHP^{2n}_n` (exponential `2 ^ ⌊√n⌋` lower bound vs. quasipolynomial `R(log)` upper bound).
   - Proves **unconditionally** `TreeRes ⊊_{qp} Res(⌈log₂ n⌉ + 2)`
     (`treeRes_strictly_qp_below_rLogVar_on_wphpSq`), witnessed directly by `WPHP^{n²}_n`
     (`2 ^ n` vs. `n ^ (104 * (⌈log₂ n⌉ + 2))`).
   - Under Razborov's hypothesis `RazborovCoreBound c` (`c ≥ 1`, from
     `PNP.RazRazborovWPHPDAGResLB`), proves `DAGRes ⊊_{qp} Res(⌈log₂ n⌉ + 2)` witnessed directly
     by `WPHP^{n²}_n` (`dagRes_strictly_qp_below_rLogVar_of_razborovCore`).

## Scope Notes

- On `WPHP^{n²}_n` (and `m ≥ n²`), the constructive refutation sits in variable-relative
  `Res(⌈log₂ n⌉ + 2)` with `O(log n)` conjunction width and `2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2) =
  n ^ O(log n)` symbol size. On `WPHP^{2n}_n`, the flat-DNF refutation sits in size-relative
  `RLogSizeProof 1` and `Res((⌈log₂ n⌉ + 2) ^ 2)` with symbol size
  `≤ 2 ^ (33 * (⌈log₂ n⌉ + 2) ^ 3)`, while depth-`4` `AC⁰`-Frege attains
  `2 ^ (124 * (⌈log₂ n⌉ + 2) ^ 2)`.
- The unconditional `DAGRes ⊊_{qp} R(log)` separation is witnessed by `WPHP^{2n}_n`; the direct
  `DAGRes` size lower bound on `WPHP^{n²}_n` assumes `RazborovCoreBound c` (whereas `TreeRes`
  size `≥ 2 ^ n` and `DAGRes` pigeon-width `≥ (n + 2) / 3` on `WPHP^{n²}_n` are unconditional).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekRLogWPHPUpperBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates treeResSystem)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono
  ceilLog2_two_pow)
open PNP.AC0FregePHPLowerBound (natRoot natRoot_ge_of_pow_le)
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeRefutation ac0PKFregeSystem)
open PNP.ResKCoreAndHierarchy
open PNP.TC0Frege (PSimulates.trans)
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.RazRazborovWPHPDAGResLB
open PNP.KrajicekRLogAndWPHPCore

/-! ## Section 1: Binary-Tree / Tournament-Splitting Pigeonhole Compression -/

/-- Binary tournament tree recording recursive hole-range halving down to single-hole collision
leaves (`m ≤ 1`). -/
inductive TournamentNode where
  -- Base collision leaf on a hole block of size `m ≤ 1`.
  | leaf (holes : Nat)
  -- Internal halving split dividing `holes` into left/right sub-buckets.
  | split (holes : Nat) (left right : TournamentNode)
  deriving Repr

/-- Depth (maximum number of halving rounds) of a `TournamentNode`. -/
def TournamentNode.depth : TournamentNode → Nat
  | .leaf _ => 0
  | .split _ l r => max l.depth r.depth + 1

/-- Number of base collision leaves in a `TournamentNode`. -/
def TournamentNode.leafCount : TournamentNode → Nat
  | .leaf _ => 1
  | .split _ l r => l.leafCount + r.leafCount

/-- Total number of nodes (leaves plus internal splits) in a `TournamentNode`. -/
def TournamentNode.nodeCount : TournamentNode → Nat
  | .leaf _ => 1
  | .split _ l r => l.nodeCount + r.nodeCount + 1

private theorem two_pow_add_self (k : Nat) : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Construct the balanced tournament halving tree for `m` holes (`mid = m / 2`, right = `m - mid`). -/
def buildTournamentTree (m : Nat) : TournamentNode :=
  if m ≤ 1 then
    .leaf m
  else
    let mid := m / 2
    .split m (buildTournamentTree mid) (buildTournamentTree (m - mid))
termination_by m
decreasing_by all_goals omega

/-- Exact leaf count: for every `m ≥ 1`, `buildTournamentTree m` has exactly `m` single-hole leaves. -/
theorem tournament_leafCount_eq : ∀ m : Nat, 1 ≤ m → (buildTournamentTree m).leafCount = m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm
      unfold buildTournamentTree
      by_cases h1 : m ≤ 1
      · simp only [h1, ↓reduceIte, TournamentNode.leafCount]; omega
      · simp only [h1, ↓reduceIte, TournamentNode.leafCount]
        have hL := ih (m / 2) (by omega) (by omega)
        have hR := ih (m - m / 2) (by omega) (by omega)
        omega

/-- Exact node count: for every `m ≥ 1`, `buildTournamentTree m` has exactly `2 * m - 1` nodes. -/
theorem tournament_nodeCount_eq : ∀ m : Nat, 1 ≤ m → (buildTournamentTree m).nodeCount = 2 * m - 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm
      unfold buildTournamentTree
      by_cases h1 : m ≤ 1
      · simp only [h1, ↓reduceIte, TournamentNode.nodeCount]; omega
      · simp only [h1, ↓reduceIte, TournamentNode.nodeCount]
        have hL := ih (m / 2) (by omega) (by omega)
        have hR := ih (m - m / 2) (by omega) (by omega)
        omega

/-- Linear node-count bound: for every `m ≥ 1`, `buildTournamentTree m` has at most `2 * m` nodes. -/
theorem tournament_nodeCount_le (m : Nat) (hm : 1 ≤ m) :
    (buildTournamentTree m).nodeCount ≤ 2 * m := by
  rw [tournament_nodeCount_eq m hm]; omega

private theorem two_pow_depth_le_ceil_aux :
    ∀ m d : Nat, 1 ≤ m → m ≤ 2 ^ d → (buildTournamentTree m).depth ≤ d := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro d hm hle
      unfold buildTournamentTree
      by_cases h1 : m ≤ 1
      · simp only [h1, ↓reduceIte, TournamentNode.depth]; exact Nat.zero_le d
      · simp only [h1, ↓reduceIte, TournamentNode.depth]
        cases d with
        | zero => simp at hle; omega
        | succ d' =>
            have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
            have hLle : m / 2 ≤ 2 ^ d' := by omega
            have hRle : m - m / 2 ≤ 2 ^ d' := by omega
            have hL := ih (m / 2) (by omega) d' (by omega) hLle
            have hR := ih (m - m / 2) (by omega) d' (by omega) hRle
            have hmax : max (buildTournamentTree (m / 2)).depth
                (buildTournamentTree (m - m / 2)).depth ≤ d' := Nat.max_le.mpr ⟨hL, hR⟩
            omega

/-- **Logarithmic Halving Depth (`tournament_depth_le_ceilLog2`):**
For every `m ≥ 1`, recursive tournament halving collapses `m` holes to `1` hole in at most
`⌈log₂ m⌉` rounds. -/
theorem tournament_depth_le_ceilLog2 (m : Nat) (hm : 1 ≤ m) :
    (buildTournamentTree m).depth ≤ ceilLog2 m :=
  two_pow_depth_le_ceil_aux m (ceilLog2 m) hm (le_two_pow_ceilLog2 m hm)

/-- Per-round conjunction width in tournament-splitting pigeonhole halving (`round + 1` literals). -/
def tournamentWidthBound (round : Nat) : Nat :=
  round + 1

/-- Per-round bucket DNF term-count bound (`n ^ (2 * round)` terms after `round` right-collapses). -/
def tournamentDNFSizeBound (n round : Nat) : Nat :=
  n ^ (2 * round)

/-- **Tournament Compression Width & Size Recurrence (`tournament_compression_bounds`):**
After `d = (buildTournamentTree n).depth ≤ ⌈log₂ n⌉` halving rounds on `n ≥ 2` holes:
1. Conjunction width stays within `⌈log₂ n⌉ + 2`, and
2. Bucket DNF term count stays within `n ^ (2 * ⌈log₂ n⌉) ≤ 2 ^ (2 * (⌈log₂ n⌉) ^ 2)`. -/
theorem tournament_compression_bounds (n : Nat) (hn : 2 ≤ n) :
    let d := (buildTournamentTree n).depth
    d ≤ ceilLog2 n ∧
    tournamentWidthBound d + 1 ≤ ceilLog2 n + 2 ∧
    tournamentDNFSizeBound n d ≤ n ^ (2 * ceilLog2 n) ∧
    tournamentDNFSizeBound n d ≤ 2 ^ (2 * (ceilLog2 n) ^ 2) := by
  intro d
  have hd : d ≤ ceilLog2 n := tournament_depth_le_ceilLog2 n (by omega)
  have h1 : tournamentWidthBound d + 1 ≤ ceilLog2 n + 2 := by
    dsimp only [tournamentWidthBound]; omega
  have h2 : tournamentDNFSizeBound n d ≤ n ^ (2 * ceilLog2 n) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hnr : n ≤ 2 ^ ceilLog2 n := le_two_pow_ceilLog2 n (by omega)
  have h3 : n ^ (2 * ceilLog2 n) ≤ 2 ^ (2 * (ceilLog2 n) ^ 2) := by
    calc n ^ (2 * ceilLog2 n)
        ≤ (2 ^ ceilLog2 n) ^ (2 * ceilLog2 n) := Nat.pow_le_pow_left hnr _
      _ = 2 ^ (ceilLog2 n * (2 * ceilLog2 n)) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (2 * (ceilLog2 n) ^ 2) := by congr 1; ring
  exact ⟨hd, h1, h2, Nat.le_trans h2 h3⟩

/-- **Exact `n^{O(log n)}` Conversion (`two_pow_26_logSq_le_n_pow`):**
For every `n ≥ 2`, `2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2) ≤ n ^ (104 * (⌈log₂ n⌉ + 2))`. -/
theorem two_pow_26_logSq_le_n_pow (n : Nat) (hn : 2 ≤ n) :
    2 ^ (26 * (ceilLog2 n + 2) ^ 2) ≤ n ^ (104 * (ceilLog2 n + 2)) := by
  have hle : 2 ^ ceilLog2 n ≤ 2 * n := two_pow_ceilLog2_le n (by omega)
  have h8 : 8 ≤ n ^ 3 := by
    have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    simpa using this
  have hbase : 2 ^ (ceilLog2 n + 2) ≤ n ^ 4 := by
    have hp : 2 ^ (ceilLog2 n + 2) = 4 * 2 ^ ceilLog2 n := by
      rw [Nat.pow_add, Nat.mul_comm]
    have h4 : 8 * n ≤ n ^ 4 := by
      calc 8 * n ≤ n ^ 3 * n := Nat.mul_le_mul_right n h8
        _ = n ^ 4 := by ring
    omega
  calc 2 ^ (26 * (ceilLog2 n + 2) ^ 2)
      = 2 ^ ((ceilLog2 n + 2) * (26 * (ceilLog2 n + 2))) := by congr 1; ring
    _ = (2 ^ (ceilLog2 n + 2)) ^ (26 * (ceilLog2 n + 2)) := Nat.pow_mul 2 _ _
    _ ≤ (n ^ 4) ^ (26 * (ceilLog2 n + 2)) := Nat.pow_le_pow_left hbase _
    _ = n ^ (4 * (26 * (ceilLog2 n + 2))) := (Nat.pow_mul n _ _).symm
    _ = n ^ (104 * (ceilLog2 n + 2)) := by congr 1; ring

/-! ## Section 2: Quasipolynomial `R(log)` Upper Bounds Across Regimes & Variants -/

/-- **Krajíček / Maciel–Pitassi–Woods `R(log)` Upper Bound for `WPHP^{n²}_n`
(`krajicek_wphpSq_rLogVar_ub`, `[propext, Quot.sound]`):**
For every `n ≥ 2`, `squareWphpCNF n` admits a variable-relative `RLogVarProof 1`
(`Res(⌈log₂ (n³)⌉ + 2)` via `Res(⌈log₂ n⌉ + 2)`) refutation of symbol size at most
`2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2) ≤ n ^ (104 * (⌈log₂ n⌉ + 2))`. -/
theorem krajicek_wphpSq_rLogVar_ub (n : Nat) (hn : 2 ≤ n) :
    ∃ π : RLogVarProof 1 (squareWphpCNF n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
      π.symbolSize ≤ n ^ (104 * (ceilLog2 n + 2)) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphpSq_resLogSystem n hn
  refine ⟨resLog_to_rLogVar1 π₀, ?_, ?_⟩
  · change (resK_embed_le _ π₀).symbolSize ≤ _
    rw [(resK_embed_le_size _ π₀).2]
    exact hπ₀
  · change (resK_embed_le _ π₀).symbolSize ≤ _
    rw [(resK_embed_le_size _ π₀).2]
    exact Nat.le_trans hπ₀ (two_pow_26_logSq_le_n_pow n hn)

/-- **Krajíček Size-Relative `R(log)` Upper Bound for `WPHP^{n²}_n`
(`krajicek_wphpSq_rLogSize_ub`):**
For every `n ≥ 2`, `squareWphpCNF n` admits an `RLogSizeProof 1` refutation (with conjunction
width literally bounded by `⌈log₂ symbolSize⌉ + 2`) of symbol size at most
`2 ^ (27 * (⌈log₂ n⌉ + 2) ^ 2)`. -/
theorem krajicek_wphpSq_rLogSize_ub (n : Nat) (hn : 2 ≤ n) :
    ∃ π : RLogSizeProof 1 (squareWphpCNF n),
      π.symbolSize ≤ 2 ^ (27 * (ceilLog2 n + 2) ^ 2) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphpSq_resLog n hn
  let r := resK_to_rLogSize π₀
  refine ⟨r.1, Nat.le_trans r.2 ?_⟩
  have h1 : ceilLog2 n + 2 ≤ (ceilLog2 n + 2) ^ 2 := Nat.le_self_pow (by omega) _
  have h2 : 2 ^ (ceilLog2 n + 2) ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (26 * (ceilLog2 n + 2) ^ 2) + 2 ^ (26 * (ceilLog2 n + 2) ^ 2) =
      2 ^ (26 * (ceilLog2 n + 2) ^ 2 + 1) := two_pow_add_self _
  have h4 : 26 * (ceilLog2 n + 2) ^ 2 + 1 ≤ 27 * (ceilLog2 n + 2) ^ 2 := by
    have : 1 ≤ (ceilLog2 n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have h5 : 2 ^ (26 * (ceilLog2 n + 2) ^ 2 + 1) ≤ 2 ^ (27 * (ceilLog2 n + 2) ^ 2) :=
    Nat.pow_le_pow_right (by decide) h4
  omega

/-- **All-Variant `R(log)` Upper Bound for `WPHP^{n²}_n` (`krajicek_wphpSq_all_variants_rLog_ub`):**
Lifts the `n^{O(log n)}` `Res(⌈log₂ n⌉ + 2)` and `RLogSizeProof 1` refutations of `WPHP^{n²}_n`
with identical symbol size across `wphpCNF`, `fwphpCNF`, `ontoWphpCNF`, and `bijWphpCNF`. -/
theorem krajicek_wphpSq_all_variants_rLog_ub (n : Nat) (hn : 2 ≤ n) :
    (∃ π : ResKProof (ceilLog2 n + 2) (fwphpCNF (n * n) n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∃ π : ResKProof (ceilLog2 n + 2) (ontoWphpCNF (n * n) n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∃ π : ResKProof (ceilLog2 n + 2) (bijWphpCNF (n * n) n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∃ ρ : RLogSizeProof 1 (fwphpCNF (n * n) n),
      ρ.symbolSize ≤ 2 ^ (27 * (ceilLog2 n + 2) ^ 2)) ∧
    (∃ ρ : RLogSizeProof 1 (bijWphpCNF (n * n) n),
      ρ.symbolSize ≤ 2 ^ (27 * (ceilLog2 n + 2) ^ 2)) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphpSq_resLog n hn
  obtain ⟨⟨p1, h₁⟩, ⟨p2, h₂⟩, ⟨p3, h₃⟩⟩ := resK_wphp_variant_diamond π₀
  obtain ⟨ρ₀, hρ₀⟩ := krajicek_wphpSq_rLogSize_ub n hn
  obtain ⟨⟨r1, hr₁⟩, _, ⟨r3, hr₃⟩⟩ := rLogSize_wphp_variant_diamond ρ₀
  exact ⟨⟨p1, h₁ ▸ hπ₀⟩, ⟨p2, h₂ ▸ hπ₀⟩, ⟨p3, h₃ ▸ hπ₀⟩, ⟨r1, hr₁ ▸ hρ₀⟩, ⟨r3, hr₃ ▸ hρ₀⟩⟩

/-- **Arbitrary Large-Surplus `WPHP^m_n` (`m ≥ n²`) `R(log)` Upper Bound
(`krajicek_wphp_ge_sq_rLogVar_ub`):**
For every `n ≥ 2` and every `m ≥ n * n`, `wphpCNF m n` admits a `Res(⌈log₂ n⌉ + 2)` refutation
(hence also an `RLogVarProof 1` and `RLogSizeProof 1` refutation) of symbol size at most
`2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2)` (independent of `m`!). -/
theorem krajicek_wphp_ge_sq_rLogVar_ub (m n : Nat) (hn : 2 ≤ n) (hm : n * n ≤ m) :
    (∃ π : ResKProof (ceilLog2 n + 2) (wphpCNF m n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∃ π : RLogVarProof 1 (wphpCNF m n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∃ ρ : RLogSizeProof 1 (wphpCNF m n),
      ρ.symbolSize ≤ 2 ^ (27 * (ceilLog2 n + 2) ^ 2)) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphpSq_resLog n hn
  obtain ⟨π, hπ⟩ := resKProof_wphp_mono hm π₀
  obtain ⟨ρ₀, hρ₀⟩ := krajicek_wphpSq_rLogSize_ub n hn
  obtain ⟨ρ, hρ⟩ := rLogSize_wphp_mono hm ρ₀
  have hle_vars : n ≤ m * n := by
    have : 1 ≤ m := by nlinarith
    exact Nat.le_mul_of_pos_left n this
  have hlog : ceilLog2 n ≤ ceilLog2 (m * n) := ceilLog2_mono n (m * n) hle_vars
  have hw : ceilLog2 n + 2 ≤ 1 * (ceilLog2 (m * n) + 2) := by rw [Nat.one_mul]; omega
  refine ⟨⟨π, hπ ▸ hπ₀⟩, ⟨resK_embed_le hw π, ?_⟩, ⟨ρ, hρ ▸ hρ₀⟩⟩
  rw [(resK_embed_le_size hw π).2, hπ]
  exact hπ₀

private theorem two_pow_gt_quad_step (q : Nat) (hq : 10 ≤ q) : (q + 1) ^ 2 < 2 * q ^ 2 := by
  have : 2 * q + 1 < q * q := by nlinarith
  nlinarith

private theorem two_pow_ge_mul_quad :
    ∀ (C : Nat), ∃ Q₀ : Nat, 10 ≤ Q₀ ∧ ∀ q : Nat, Q₀ ≤ q → C * q ^ 2 < 2 ^ q := by
  intro C
  let Q₀ : Nat := max 10 (2 * C + 16)
  have hbase : ∀ k : Nat, (k + 10) ^ 2 < 2 ^ (k + 10) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have h1 : ((k + 1) + 10) ^ 2 < 2 * (k + 10) ^ 2 := two_pow_gt_quad_step (k + 10) (by omega)
        have h2 : 2 ^ ((k + 1) + 10) = 2 * 2 ^ (k + 10) := by
          rw [show (k + 1) + 10 = (k + 10) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
  have hlin : ∀ k : Nat, k < 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        rw [Nat.pow_succ]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
  -- For `q ≥ 2 * (C + 10)`, split `2 ^ q = 2 ^ (q - q/2) * 2 ^ (q/2)` with `C < 2^(q/2)` and `q^2 < 2^(q/2)`
  let M : Nat := max 20 (2 * (C + 20))
  refine ⟨M, by dsimp only [M]; omega, fun q hq => ?_⟩
  let h : Nat := q / 2
  have hh10 : 10 ≤ h := by dsimp only [h, M] at *; omega
  have hCh : C < h := by dsimp only [h, M] at *; omega
  have hCpow : C + 1 ≤ 2 ^ h := by
    have := hlin h; omega
  have hqle : q ≤ 2 * h + 1 := by dsimp only [h]; omega
  have hqsq : q ^ 2 ≤ 5 * h ^ 2 := by
    have : (2 * h + 1) ^ 2 = 4 * h ^ 2 + 4 * h + 1 := by ring
    have : 4 * h + 1 ≤ h ^ 2 := by nlinarith
    have : q ^ 2 ≤ (2 * h + 1) ^ 2 := Nat.pow_le_pow_left hqle 2
    omega
  have hh_pow : 5 * h ^ 2 < 2 ^ (h + 3) := by
    have hstep := hbase (h - 10)
    rw [show h - 10 + 10 = h by omega] at hstep
    have : 2 ^ (h + 3) = 8 * 2 ^ h := by
      rw [Nat.pow_add, Nat.mul_comm]
    omega
  -- Split `q = (h - 3) + (h + 3)` when `h ≥ 10`: wait, `C < 2 ^ (h - 3)` since `h - 3 ≥ C`!
  have hC_sub : C + 1 ≤ 2 ^ (h - 3) := by
    have hlt : h - 3 < 2 ^ (h - 3) := hlin (h - 3)
    have : C + 1 ≤ h - 3 := by dsimp only [h, M] at *; omega
    omega
  have hprod : C * q ^ 2 < 2 ^ (h - 3) * 2 ^ (h + 3) := by
    have h1 : C * q ^ 2 ≤ C * (5 * h ^ 2) := Nat.mul_le_mul_left C hqsq
    have h2 : C * (5 * h ^ 2) < (C + 1) * 2 ^ (h + 3) := by
      have : 0 < 2 ^ (h + 3) := Nat.pow_pos (by decide)
      calc C * (5 * h ^ 2) ≤ C * 2 ^ (h + 3) := Nat.mul_le_mul_left C (Nat.le_of_lt hh_pow)
        _ < C * 2 ^ (h + 3) + 2 ^ (h + 3) := by omega
        _ = (C + 1) * 2 ^ (h + 3) := by ring
    have h3 : (C + 1) * 2 ^ (h + 3) ≤ 2 ^ (h - 3) * 2 ^ (h + 3) :=
      Nat.mul_le_mul_right _ hC_sub
    omega
  have hpow_le : 2 ^ (h - 3) * 2 ^ (h + 3) ≤ 2 ^ q := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [h]; omega)
  omega

/-- **Sublinear `R(log)` Upper Bound for Exponential-Pigeon `WPHP^{2^{⌊n^{1/r}⌋}}_n`
(`krajicek_expRootWphp_rLog_sublinear_ub`):**
For every fixed root degree `r ≥ 1`, there exists `N₀` such that for all `n ≥ N₀`:
1. `n * n ≤ 2 ^ natRoot r n`, and
2. `expRootWphpCNF r n` admits a `Res(⌈log₂ n⌉ + 2)` (`RLogVarProof 1`) refutation of symbol size
   at most `2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2) < 2 ^ natRoot r n` (strictly sublinear in the pigeon
   count `m = 2 ^ natRoot r n`). -/
theorem krajicek_expRootWphp_rLog_sublinear_ub (r : Nat) (hr : 1 ≤ r) :
    ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      n * n ≤ 2 ^ natRoot r n ∧
      ∃ π : RLogVarProof 1 (expRootWphpCNF r n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
        π.symbolSize < 2 ^ natRoot r n := by
  let C : Nat := 26 * (r + 4) ^ 2 + 1
  obtain ⟨Q₀, hQ₀, hquad⟩ := two_pow_ge_mul_quad C
  let Q₁ : Nat := max Q₀ r
  let N₀ : Nat := max 4 (2 ^ (r * Q₁ + 1))
  refine ⟨N₀, by dsimp only [N₀]; omega, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnpow : 2 ^ (r * Q₁ + 1) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hcl_ge : r * Q₁ + 1 ≤ ceilLog2 n := by
    have hm := ceilLog2_mono (2 ^ (r * Q₁ + 1)) n hnpow
    rwa [ceilLog2_two_pow] at hm
  let q : Nat := (ceilLog2 n - 1) / r
  have hq_ge1 : Q₁ ≤ q := by
    dsimp only [q]
    exact (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm]; omega)
  have hq_ge : Q₀ ≤ q := Nat.le_trans (Nat.le_max_left _ _) hq_ge1
  have hq_r : r ≤ q := Nat.le_trans (Nat.le_max_right _ _) hq_ge1
  have hq10 : 10 ≤ q := Nat.le_trans hQ₀ hq_ge
  have h2q_root : 2 ^ q ≤ natRoot r n := by
    apply natRoot_ge_of_pow_le hr
    rw [← Nat.pow_mul]
    have hmul : q * r ≤ ceilLog2 n - 1 := Nat.div_mul_le_self (ceilLog2 n - 1) r
    have hlt_n : 2 ^ (ceilLog2 n - 1) ≤ n := by
      have h1 := two_pow_ceilLog2_le n (by omega)
      have h2 : 2 ^ ceilLog2 n = 2 * 2 ^ (ceilLog2 n - 1) := by
        have hpos : 1 ≤ ceilLog2 n := by omega
        have heq : ceilLog2 n = (ceilLog2 n - 1) + 1 := by omega
        calc 2 ^ ceilLog2 n = 2 ^ ((ceilLog2 n - 1) + 1) := congrArg (2 ^ ·) heq
          _ = 2 * 2 ^ (ceilLog2 n - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hmul) hlt_n
  have hcl_le : ceilLog2 n + 2 ≤ (r + 4) * q := by
    have hdiv : ceilLog2 n - 1 < q * r + r := by
      dsimp only [q]
      have hlt := Nat.lt_div_mul_add (a := ceilLog2 n - 1) (b := r) hr
      simpa [Nat.add_mul, Nat.one_mul] using hlt
    have h1 : ceilLog2 n + 2 ≤ q * r + r + 3 := by omega
    have h2 : q * r + r + 3 ≤ (r + 4) * q := by
      have : (r + 4) * q = q * r + 4 * q := by ring
      omega
    exact Nat.le_trans h1 h2
  have hexp_lt : 26 * (ceilLog2 n + 2) ^ 2 < 2 ^ q := by
    have hsq : (ceilLog2 n + 2) ^ 2 ≤ (r + 4) ^ 2 * q ^ 2 := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hcl_le 2
    have hmul : 26 * (ceilLog2 n + 2) ^ 2 ≤ C * q ^ 2 := by
      calc 26 * (ceilLog2 n + 2) ^ 2 ≤ 26 * ((r + 4) ^ 2 * q ^ 2) := Nat.mul_le_mul_left 26 hsq
        _ = (26 * (r + 4) ^ 2) * q ^ 2 := by ring
        _ ≤ C * q ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
    exact Nat.lt_of_le_of_lt hmul (hquad q hq_ge)
  have hexp_lt_root : 26 * (ceilLog2 n + 2) ^ 2 < natRoot r n :=
    Nat.lt_of_lt_of_le hexp_lt h2q_root
  have hnsq_le : n * n ≤ 2 ^ natRoot r n := by
    have hnr : n ≤ 2 ^ ceilLog2 n := le_two_pow_ceilLog2 n (by omega)
    have h1 : n * n ≤ 2 ^ (2 * ceilLog2 n) := by
      calc n * n ≤ 2 ^ ceilLog2 n * 2 ^ ceilLog2 n := Nat.mul_le_mul hnr hnr
        _ = 2 ^ (ceilLog2 n + ceilLog2 n) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (2 * ceilLog2 n) := by congr 1; omega
    have h2 : 2 * ceilLog2 n ≤ 26 * (ceilLog2 n + 2) ^ 2 := by
      have : ceilLog2 n + 2 ≤ (ceilLog2 n + 2) ^ 2 := Nat.le_self_pow (by omega) _
      omega
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨_, ⟨π, hπ⟩, _⟩ := krajicek_wphp_ge_sq_rLogVar_ub (2 ^ natRoot r n) n (by omega) hnsq_le
  refine ⟨hnsq_le, π, hπ, Nat.lt_of_le_of_lt hπ (Nat.pow_lt_pow_right (by decide) hexp_lt_root)⟩

/-- **Krajíček Size-Relative `R(log)` Upper Bound for `WPHP^{2n}_n`
(`krajicek_wphp2n_rLogSize_ub`):**
For every `n ≥ 2`, `doubleWphpCNF n` admits:
1. a Krajíček size-relative `RLogSizeProof 1` refutation of symbol size
   `≤ 2 ^ (33 * (⌈log₂ n⌉ + 2) ^ 3)`,
2. a variable-relative `RPolylogVarProof 1 2` (`Res((⌈log₂ N⌉ + 2) ^ 2)`) refutation of symbol
   size `≤ 2 ^ (32 * (⌈log₂ n⌉ + 2) ^ 3)`, and
3. a depth-`4` `AC⁰`-Frege refutation of symbol size `≤ 2 ^ (124 * (⌈log₂ n⌉ + 2) ^ 2)`. -/
theorem krajicek_wphp2n_rLogSize_ub (n : Nat) (hn : 2 ≤ n) :
    (∃ π : RLogSizeProof 1 (doubleWphpCNF n),
      π.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3)) ∧
    (∃ π : RPolylogVarProof 1 2 (doubleWphpCNF n),
      π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
    (∃ π : AC0FregeRefutation (doubleWphpCNF n) 4,
      π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2)) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphp2n_quasipoly_resPolylog n hn
  let r := resK_to_rLogSize π₀
  have hpow1 : (ceilLog2 n + 2) ^ 2 ≤ 32 * (ceilLog2 n + 2) ^ 3 := by
    have hle : (ceilLog2 n + 2) ^ 2 ≤ (ceilLog2 n + 2) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2le : 2 ^ ((ceilLog2 n + 2) ^ 2) ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3) :=
    Nat.pow_le_pow_right (by decide) hpow1
  have hsum : 2 ^ (32 * (ceilLog2 n + 2) ^ 3) + 2 ^ (32 * (ceilLog2 n + 2) ^ 3) =
      2 ^ (32 * (ceilLog2 n + 2) ^ 3 + 1) := two_pow_add_self _
  have hcube1 : 1 ≤ (ceilLog2 n + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  have hr_sz : r.1.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3) := by
    have h1 := r.2
    have h2 : 2 ^ (32 * (ceilLog2 n + 2) ^ 3 + 1) ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨πP, hπP⟩ := mpw_wphp2n_resPolylogSystem n hn
  refine ⟨⟨r.1, hr_sz⟩, ⟨resPolylog_to_rPolylogVar12 πP, ?_⟩, mpw_wphp2n_quasipoly_ac0Frege n hn⟩
  change (resK_embed_le _ πP).symbolSize ≤ _
  rw [(resK_embed_le_size _ πP).2]
  exact hπP

/-- **All-Variant `R(log)` Upper Bound for `WPHP^{2n}_n` (`krajicek_wphp2n_all_variants_rLog_ub`):**
Lifts the quasipolynomial `RLogSizeProof 1` refutation of `WPHP^{2n}_n` across `fwphpCNF`,
`ontoWphpCNF`, and `bijWphpCNF` with identical symbol size. -/
theorem krajicek_wphp2n_all_variants_rLog_ub (n : Nat) (hn : 2 ≤ n) :
    (∃ ρ : RLogSizeProof 1 (fwphpCNF (2 * n) n),
      ρ.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3)) ∧
    (∃ ρ : RLogSizeProof 1 (ontoWphpCNF (2 * n) n),
      ρ.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3)) ∧
    (∃ ρ : RLogSizeProof 1 (bijWphpCNF (2 * n) n),
      ρ.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3)) := by
  obtain ⟨⟨ρ₀, hρ₀⟩, _, _⟩ := krajicek_wphp2n_rLogSize_ub n hn
  obtain ⟨⟨r1, h₁⟩, ⟨r2, h₂⟩, ⟨r3, h₃⟩⟩ := rLogSize_wphp_variant_diamond ρ₀
  exact ⟨⟨r1, h₁ ▸ hρ₀⟩, ⟨r2, h₂ ▸ hρ₀⟩, ⟨r3, h₃ ▸ hρ₀⟩⟩

/-! ## Section 3: Quasipolynomial Simulation (`QPSimulates`) & Strict Separations -/

/-- Quasipolynomial simulation between propositional CNF proof systems (`S` quasipolynomially
simulates `T`): there exist constants `C, A` and degree `deg ≥ 1` such that every `T`-refutation
`π` maps to an `S`-refutation of size at most
`C * 2 ^ (A * (⌈log₂ (T.size π + cnfSize cnf + n + 2)⌉ + 2) ^ deg)`. -/
def QPSimulates (S T : CNFProofSystem) : Prop :=
  ∃ C A deg : Nat, 1 ≤ deg ∧ ∀ {n : Nat} {cnf : CNF n} (π : T.Proof cnf),
    ∃ π' : S.Proof cnf,
      S.size π' ≤ C * 2 ^ (A * (ceilLog2 (T.size π + cnfSize cnf + n + 2) + 2) ^ deg)

/-- Strict quasipolynomial simulation (`T ⊊_{qp} S`): `S` quasipolynomially simulates `T`, while
`T` cannot quasipolynomially simulate `S`. -/
def StrictQPSimulates (S T : CNFProofSystem) : Prop :=
  QPSimulates S T ∧ ¬ QPSimulates T S

/-- Every polynomial simulation implies a quasipolynomial simulation (`deg = 1`). -/
theorem qpsimulates_of_psimulates {S T : CNFProofSystem} (h : PSimulates S T) :
    QPSimulates S T := by
  obtain ⟨c, k, hsim⟩ := h
  refine ⟨c, k, 1, Nat.le_refl 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := hsim π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  rw [Nat.pow_one]
  let Z := T.size π + cnfSize cnf + n + 2
  have hZ : Z ≤ 2 ^ ceilLog2 Z := le_two_pow_ceilLog2 Z (by dsimp only [Z]; omega)
  have hZk : Z ^ k ≤ 2 ^ (k * (ceilLog2 Z + 2)) := by
    calc Z ^ k ≤ (2 ^ ceilLog2 Z) ^ k := Nat.pow_le_pow_left hZ k
      _ = 2 ^ (ceilLog2 Z * k) := (Nat.pow_mul 2 _ _).symm
      _ ≤ 2 ^ (k * (ceilLog2 Z + 2)) := by
          apply Nat.pow_le_pow_right (by decide)
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k (by omega)
  exact Nat.mul_le_mul_left c hZk

/-- Polynomial simulation of `treeResSystem` by `dagResSystem` (`treeResToDAGRes`). -/
theorem dagRes_p_simulates_treeRes : PSimulates dagResSystem treeResSystem := by
  refine ⟨1, 1, fun {n cnf} t => ⟨treeResToDAGRes t, ?_⟩⟩
  change (treeResToDAGRes t).size ≤ 1 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
  have hsz : (treeResToDAGRes t).size = t.tree.size := treeResToDAGSteps_length t.tree
  rw [hsz, Nat.one_mul, Nat.pow_one]
  omega

/-- Polynomial simulation of `treeResSystem` by `rLogVarSystem c` (`c ≥ 1`). -/
theorem rLogVar_p_simulates_treeRes (c : Nat) (hc : 1 ≤ c) :
    PSimulates (rLogVarSystem c) treeResSystem :=
  PSimulates.trans (rLogVar_p_simulates_dagRes c hc) dagRes_p_simulates_treeRes

private theorem wphp2n_input_bound (n : Nat) (hn : 2 ≤ n) :
    cnfSize (doubleWphpCNF n) + 2 * n * n + 2 ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3) := by
  let r := ceilLog2 n
  have hr1 : 1 ≤ r := by
    have h := ceilLog2_mono 2 n hn
    have h2 : ceilLog2 2 = 1 := ceilLog2_two_pow 1
    omega
  have hnr : n ≤ 2 ^ r := le_two_pow_ceilLog2 n (by omega)
  have hcnf := cnfSize_wphpSurplusCNF_le (2 * n) n
  have hp3 : n * n * n ≤ 2 ^ (3 * r) := by
    calc n * n * n ≤ 2 ^ r * 2 ^ r * 2 ^ r := Nat.mul_le_mul (Nat.mul_le_mul hnr hnr) hnr
      _ = 2 ^ (3 * r) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have h2n_le : 2 * n ≤ 2 ^ (3 * r + 1) := by
    calc 2 * n ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 hnr
      _ = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ (3 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4n3 : 2 * n * (2 * n) * n ≤ 2 ^ (3 * r + 2) := by
    calc 2 * n * (2 * n) * n = 4 * (n * n * n) := by ring
      _ ≤ 2 ^ 2 * 2 ^ (3 * r) := Nat.mul_le_mul_left 4 hp3
      _ = 2 ^ (3 * r + 2) := by rw [← Nat.pow_add]; congr 1; omega
  have hsum1 : 2 * n + 2 * n * (2 * n) * n ≤ 2 ^ (3 * r + 3) := by
    have hle1 : 2 ^ (3 * r + 1) ≤ 2 ^ (3 * r + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (3 * r + 2) + 2 ^ (3 * r + 2) = 2 ^ (3 * r + 3) := two_pow_add_self _
    omega
  have hn3 : n + 3 ≤ 2 ^ (r + 3) := by
    have h1 : 2 ≤ 2 ^ r := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hr1)
    have hp : 2 ^ (r + 3) = 8 * 2 ^ r := by rw [Nat.pow_add, Nat.mul_comm]
    omega
  have hcnf_pow : cnfSize (doubleWphpCNF n) ≤ 2 ^ (4 * r + 6) := by
    calc cnfSize (doubleWphpCNF n)
        ≤ (2 * n + 2 * n * (2 * n) * n) * (n + 3) := hcnf
      _ ≤ 2 ^ (3 * r + 3) * 2 ^ (r + 3) := Nat.mul_le_mul hsum1 hn3
      _ = 2 ^ (4 * r + 6) := by rw [← Nat.pow_add]; congr 1; omega
  have hvars_pow : 2 * n * n + 2 ≤ 2 ^ (4 * r + 6) := by
    have h2nn : 2 * n * n ≤ 2 ^ (2 * r + 1) := by
      calc 2 * n * n ≤ 2 * (2 ^ r * 2 ^ r) := by
            have := Nat.mul_le_mul hnr hnr; nlinarith
        _ = 2 * 2 ^ (2 * r) := by rw [← Nat.pow_add, show r + r = 2 * r by omega]
        _ = 2 ^ (2 * r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 2 ^ (2 * r + 1) ≤ 2 ^ (4 * r + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ (4 * r + 5) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 2 ^ (4 * r + 5) + 2 ^ (4 * r + 5) = 2 ^ (4 * r + 6) := two_pow_add_self _
    omega
  have htot : 2 ^ (4 * r + 6) + 2 ^ (4 * r + 6) = 2 ^ (4 * r + 7) := two_pow_add_self _
  have hexp : 4 * r + 7 ≤ 33 * (r + 2) ^ 3 := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by omega) _
    omega
  have hpow_le : 2 ^ (4 * r + 7) ≤ 2 ^ (33 * (r + 2) ^ 3) :=
    Nat.pow_le_pow_right (by decide) hexp
  change cnfSize (doubleWphpCNF n) + 2 * n * n + 2 ≤ 2 ^ (33 * (r + 2) ^ 3)
  omega

/-- **Unconditional Separation `Res(k) ⊊_{qp} R(log)` (`resK_not_qp_simulates_rLogSize`):**
For every constant `k : Nat`, `Res(k)` cannot quasipolynomially simulate Krajíček's `R(log)`
(`rLogSizeSystem 1`), witnessed unconditionally by `WPHP^{2n}_n`. -/
theorem resK_not_qp_simulates_rLogSize (k : Nat) :
    ¬ QPSimulates (resKSystem k) (rLogSizeSystem 1) := by
  rintro ⟨C, A, deg, hdeg, hsim⟩
  let A' : Nat := A * 36 ^ deg
  obtain ⟨N₀, hN₀, hLB⟩ := krajicek_resK_wphp_beats_exp_polylog k C A' (3 * deg)
  let n : Nat := N₀
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 20) hN₀
  obtain ⟨⟨πR, hπR⟩, _, _⟩ := krajicek_wphp2n_rLogSize_ub n hn2
  obtain ⟨πK, hπK⟩ := hsim πR
  have hinp := wphp2n_input_bound n hn2
  have hZ : πR.symbolSize + cnfSize (doubleWphpCNF n) + 2 * n * n + 2 ≤
      2 ^ (33 * (ceilLog2 n + 2) ^ 3 + 1) := by
    have h2 : 2 ^ (33 * (ceilLog2 n + 2) ^ 3) + 2 ^ (33 * (ceilLog2 n + 2) ^ 3) =
        2 ^ (33 * (ceilLog2 n + 2) ^ 3 + 1) := two_pow_add_self _
    omega
  have hclZ : ceilLog2 (πR.symbolSize + cnfSize (doubleWphpCNF n) + 2 * n * n + 2) + 2 ≤
      36 * (ceilLog2 n + 2) ^ 3 := by
    have hm := ceilLog2_mono _ _ hZ
    rw [ceilLog2_two_pow] at hm
    have hc1 : 1 ≤ (ceilLog2 n + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    omega
  have hpow_deg : (ceilLog2 (πR.symbolSize + cnfSize (doubleWphpCNF n) + 2 * n * n + 2) + 2) ^ deg ≤
      36 ^ deg * (ceilLog2 n + 2) ^ (3 * deg) := by
    calc _ ≤ (36 * (ceilLog2 n + 2) ^ 3) ^ deg := Nat.pow_le_pow_left hclZ deg
      _ = 36 ^ deg * ((ceilLog2 n + 2) ^ 3) ^ deg := Nat.mul_pow 36 _ deg
      _ = 36 ^ deg * (ceilLog2 n + 2) ^ (3 * deg) := by rw [← Nat.pow_mul]
  have hupper : πK.symbolSize ≤ C * 2 ^ (A' * (ceilLog2 n + 2) ^ (3 * deg)) := by
    refine Nat.le_trans hπK (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) ?_))
    calc A * (ceilLog2 (πR.symbolSize + cnfSize (doubleWphpCNF n) + 2 * n * n + 2) + 2) ^ deg
        ≤ A * (36 ^ deg * (ceilLog2 n + 2) ^ (3 * deg)) := Nat.mul_le_mul_left A hpow_deg
      _ = A' * (ceilLog2 n + 2) ^ (3 * deg) := by dsimp only [A']; ring
  have hlower : C * 2 ^ (A' * (ceilLog2 n + 2) ^ (3 * deg)) < πK.symbolSize :=
    hLB n (le_refl n) πK
  exact Nat.not_le_of_lt hlower hupper

/-- **Strict Quasipolynomial Hierarchy `Res(k) ⊊_{qp} R(log)` (`resK_strictly_qp_below_rLogSize`):**
Unconditional strict quasipolynomial separation of Krajíček's `R(log)` above constant-width
`Res(k)` for every `k : Nat`. -/
theorem resK_strictly_qp_below_rLogSize (k : Nat) :
    StrictQPSimulates (rLogSizeSystem 1) (resKSystem k) :=
  ⟨qpsimulates_of_psimulates (rLogSize_p_simulates_resK 1 k (Nat.le_refl 1)),
   resK_not_qp_simulates_rLogSize k⟩

/-- **Unconditional Separation `DAGRes ⊊_{qp} R(log)` (`dagRes_strictly_qp_below_rLogSize`):**
Krajíček's `R(log)` (`rLogSizeSystem 1`) strictly dominates `DAGRes` even under quasipolynomial
simulation, witnessed unconditionally by `WPHP^{2n}_n`. -/
theorem dagRes_strictly_qp_below_rLogSize :
    StrictQPSimulates (rLogSizeSystem 1) dagResSystem := by
  refine ⟨qpsimulates_of_psimulates (rLogSize_p_simulates_dagRes 1 (Nat.le_refl 1)), ?_⟩
  rintro ⟨C, A, deg, hdeg, hsim⟩
  let A' : Nat := A * 36 ^ deg
  obtain ⟨N₀, hLB⟩ := wphp_dagRes_super_quasipoly_le2n C A' (3 * deg) (by omega)
  let n : Nat := max 2 N₀
  have hn2 : 2 ≤ n := Nat.le_max_left 2 N₀
  have hn0 : N₀ ≤ n := Nat.le_max_right 2 N₀
  obtain ⟨⟨πR, hπR⟩, _, _⟩ := krajicek_wphp2n_rLogSize_ub n hn2
  obtain ⟨δ, hδ⟩ := hsim πR
  have hinp := wphp2n_input_bound n hn2
  have hZ : πR.symbolSize + cnfSize (doubleWphpCNF n) + 2 * n * n + 2 ≤
      2 ^ (33 * (ceilLog2 n + 2) ^ 3 + 1) := by
    have h2 : 2 ^ (33 * (ceilLog2 n + 2) ^ 3) + 2 ^ (33 * (ceilLog2 n + 2) ^ 3) =
        2 ^ (33 * (ceilLog2 n + 2) ^ 3 + 1) := two_pow_add_self _
    omega
  have hclZ : ceilLog2 (πR.symbolSize + cnfSize (doubleWphpCNF n) + 2 * n * n + 2) + 2 ≤
      36 * (ceilLog2 n + 2) ^ 3 := by
    have hm := ceilLog2_mono _ _ hZ
    rw [ceilLog2_two_pow] at hm
    have hc1 : 1 ≤ (ceilLog2 n + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    omega
  have hpow_deg : (ceilLog2 (πR.symbolSize + cnfSize (doubleWphpCNF n) + 2 * n * n + 2) + 2) ^ deg ≤
      36 ^ deg * (ceilLog2 n + 2) ^ (3 * deg) := by
    calc _ ≤ (36 * (ceilLog2 n + 2) ^ 3) ^ deg := Nat.pow_le_pow_left hclZ deg
      _ = 36 ^ deg * ((ceilLog2 n + 2) ^ 3) ^ deg := Nat.mul_pow 36 _ deg
      _ = 36 ^ deg * (ceilLog2 n + 2) ^ (3 * deg) := by rw [← Nat.pow_mul]
  have hupper : δ.size ≤ C * 2 ^ (A' * (ceilLog2 n + 2) ^ (3 * deg)) := by
    refine Nat.le_trans hδ (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) ?_))
    calc A * (ceilLog2 (πR.symbolSize + cnfSize (doubleWphpCNF n) + 2 * n * n + 2) + 2) ^ deg
        ≤ A * (36 ^ deg * (ceilLog2 n + 2) ^ (3 * deg)) := Nat.mul_le_mul_left A hpow_deg
      _ = A' * (ceilLog2 n + 2) ^ (3 * deg) := by dsimp only [A']; ring
  have hlower : C * 2 ^ (A' * (ceilLog2 n + 2) ^ (3 * deg)) < δ.size :=
    hLB n hn0 (2 * n) (le_refl _) δ
  exact Nat.not_le_of_lt hlower hupper

private theorem wphpSq_input_bound (n : Nat) (hn : 2 ≤ n) :
    cnfSize (squareWphpCNF n) + n * n * n + 2 ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) := by
  let r := ceilLog2 n
  have hr1 : 1 ≤ r := by
    have h := ceilLog2_mono 2 n hn
    have h2 : ceilLog2 2 = 1 := ceilLog2_two_pow 1
    omega
  have hnr : n ≤ 2 ^ r := le_two_pow_ceilLog2 n (by omega)
  have hcnf := cnfSize_wphpSurplusCNF_le (n * n) n
  have hn5 : n * n * (n * n) * n ≤ 2 ^ (5 * r) := by
    have hp2 : n * n ≤ 2 ^ (2 * r) := by
      calc n * n ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul hnr hnr
        _ = 2 ^ (2 * r) := by rw [← Nat.pow_add]; congr 1; omega
    have hp4 : n * n * (n * n) ≤ 2 ^ (4 * r) := by
      calc n * n * (n * n) ≤ 2 ^ (2 * r) * 2 ^ (2 * r) := Nat.mul_le_mul hp2 hp2
        _ = 2 ^ (4 * r) := by rw [← Nat.pow_add]; congr 1; omega
    calc n * n * (n * n) * n ≤ 2 ^ (4 * r) * 2 ^ r := Nat.mul_le_mul hp4 hnr
      _ = 2 ^ (5 * r) := by rw [← Nat.pow_add]; congr 1; omega
  have hnsq_le : n * n ≤ 2 ^ (5 * r) := by
    have h1 : 1 ≤ n * n * n := by
      have : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos this (by omega)
    have h2 : n * n ≤ n * n * (n * n) * n := by
      calc n * n = n * n * 1 := (Nat.mul_one _).symm
        _ ≤ n * n * (n * n * n) := Nat.mul_le_mul_left _ h1
        _ = n * n * (n * n) * n := by ring
    exact Nat.le_trans h2 hn5
  have hsum1 : n * n + n * n * (n * n) * n ≤ 2 ^ (5 * r + 1) := by
    have h2 : 2 ^ (5 * r) + 2 ^ (5 * r) = 2 ^ (5 * r + 1) := two_pow_add_self _
    omega
  have hn3 : n + 3 ≤ 2 ^ (r + 3) := by
    have h1 : 2 ≤ 2 ^ r := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hr1)
    have hp : 2 ^ (r + 3) = 8 * 2 ^ r := by rw [Nat.pow_add, Nat.mul_comm]
    omega
  have hcnf_pow : cnfSize (squareWphpCNF n) ≤ 2 ^ (6 * r + 4) := by
    calc cnfSize (squareWphpCNF n)
        ≤ (n * n + n * n * (n * n) * n) * (n + 3) := hcnf
      _ ≤ 2 ^ (5 * r + 1) * 2 ^ (r + 3) := Nat.mul_le_mul hsum1 hn3
      _ = 2 ^ (6 * r + 4) := by rw [← Nat.pow_add]; congr 1; omega
  have hvars_pow : n * n * n + 2 ≤ 2 ^ (6 * r + 4) := by
    have hn3p : n * n * n ≤ 2 ^ (3 * r) := by
      calc n * n * n ≤ 2 ^ r * 2 ^ r * 2 ^ r := Nat.mul_le_mul (Nat.mul_le_mul hnr hnr) hnr
        _ = 2 ^ (3 * r) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h1 : 2 ^ (3 * r) ≤ 2 ^ (6 * r + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ (6 * r + 3) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 2 ^ (6 * r + 3) + 2 ^ (6 * r + 3) = 2 ^ (6 * r + 4) := two_pow_add_self _
    omega
  have htot : 2 ^ (6 * r + 4) + 2 ^ (6 * r + 4) = 2 ^ (6 * r + 5) := two_pow_add_self _
  have hexp : 6 * r + 5 ≤ 26 * (r + 2) ^ 2 := by
    have h1 : r + 2 ≤ (r + 2) ^ 2 := Nat.le_self_pow (by omega) _
    omega
  have hpow_le : 2 ^ (6 * r + 5) ≤ 2 ^ (26 * (r + 2) ^ 2) :=
    Nat.pow_le_pow_right (by decide) hexp
  change cnfSize (squareWphpCNF n) + n * n * n + 2 ≤ 2 ^ (26 * (r + 2) ^ 2)
  omega

private theorem exists_polylog_lt_linear (M e : Nat) :
    ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n → M * (ceilLog2 n + 2) ^ e < n := by
  -- Use `two_pow_ge_mul_quad` iteratively? Even simpler: `n ≥ 2 ^ (q)` with `q = ceilLog2 n - 1`
  -- Wait: `PNP.KrajicekResKWPHPExpanderCore.kr_exists_poly_le_two_pow_forall` is already imported!
  obtain ⟨Q₀, hQ₀, hpoly⟩ :=
    PNP.KrajicekResKWPHPExpanderCore.kr_exists_poly_le_two_pow_forall (M * 4 ^ e + 1) e
  let N₀ : Nat := 2 ^ (Q₀ + 2)
  refine ⟨N₀, ?_, fun n hn => ?_⟩
  · have : 2 ^ 2 ≤ N₀ := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hcl : Q₀ + 2 ≤ ceilLog2 n := by
      have hm := ceilLog2_mono N₀ n hn
      rwa [ceilLog2_two_pow] at hm
    let q := ceilLog2 n - 1
    have hq_ge : Q₀ ≤ q := by dsimp only [q]; omega
    have hq20 : 20 ≤ q := Nat.le_trans hQ₀ hq_ge
    have h2q : 2 ^ q < n :=
      PNP.KrajicekResKWPHPExpanderCore.kr_two_pow_ceilLog2_pred_lt n (by
        have : 2 ^ 2 ≤ N₀ := Nat.pow_le_pow_right (by decide) (by omega); omega)
    have hcl_le : ceilLog2 n + 2 ≤ 4 * q := by dsimp only [q]; omega
    have hpow_le : (ceilLog2 n + 2) ^ e ≤ 4 ^ e * q ^ e := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hcl_le e
    have hbound : M * (ceilLog2 n + 2) ^ e < (800 * (M * 4 ^ e + 1) * q ^ e) ^ 2 := by
      have hqpos : 1 ≤ q ^ e := Nat.one_le_pow e q (by omega)
      have h1 : M * (ceilLog2 n + 2) ^ e ≤ M * 4 ^ e * q ^ e := by
        calc M * (ceilLog2 n + 2) ^ e ≤ M * (4 ^ e * q ^ e) := Nat.mul_le_mul_left M hpow_le
          _ = M * 4 ^ e * q ^ e := by ring
      have h2 : M * 4 ^ e * q ^ e < 800 * (M * 4 ^ e + 1) * q ^ e := by
        have hlt : M * 4 ^ e < 800 * (M * 4 ^ e + 1) := by omega
        exact Nat.mul_lt_mul_of_pos_right hlt hqpos
      have h3 : 800 * (M * 4 ^ e + 1) * q ^ e ≤ (800 * (M * 4 ^ e + 1) * q ^ e) ^ 2 :=
        Nat.le_self_pow (by omega) _
      omega
    have h2qm1 : 2 ^ (q - 1) < n :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h2q
    exact Nat.lt_trans (Nat.lt_of_lt_of_le hbound (hpoly q hq_ge)) h2qm1

/-- **Unconditional Separation `TreeRes ⊊_{qp} Res(⌈log₂ n⌉ + 2)` on `WPHP^{n²}_n`
(`treeRes_strictly_qp_below_rLogVar_on_wphpSq`):**
`rLogVarSystem 1` (`Res(⌈log₂ N⌉ + 2)`) polynomially simulates `treeResSystem`, while
`treeResSystem` cannot quasipolynomially simulate `rLogVarSystem 1`, witnessed unconditionally by
`WPHP^{n²}_n` (`2 ^ n` vs. `2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2)`). -/
theorem treeRes_strictly_qp_below_rLogVar_on_wphpSq :
    StrictQPSimulates (rLogVarSystem 1) treeResSystem := by
  refine ⟨qpsimulates_of_psimulates (rLogVar_p_simulates_treeRes 1 (Nat.le_refl 1)), ?_⟩
  rintro ⟨C, A, deg, hdeg, hsim⟩
  let M : Nat := C + A * 29 ^ deg + 1
  obtain ⟨N₀, hN₀, hdom⟩ := exists_polylog_lt_linear M (2 * deg)
  let n : Nat := N₀
  have hn2 : 2 ≤ n := hN₀
  obtain ⟨πR, hπR, _⟩ := krajicek_wphpSq_rLogVar_ub n hn2
  obtain ⟨t, ht⟩ := hsim πR
  have hinp := wphpSq_input_bound n hn2
  have hZ : πR.symbolSize + cnfSize (squareWphpCNF n) + n * n * n + 2 ≤
      2 ^ (26 * (ceilLog2 n + 2) ^ 2 + 1) := by
    have h2 : 2 ^ (26 * (ceilLog2 n + 2) ^ 2) + 2 ^ (26 * (ceilLog2 n + 2) ^ 2) =
        2 ^ (26 * (ceilLog2 n + 2) ^ 2 + 1) := two_pow_add_self _
    omega
  have hclZ : ceilLog2 (πR.symbolSize + cnfSize (squareWphpCNF n) + n * n * n + 2) + 2 ≤
      29 * (ceilLog2 n + 2) ^ 2 := by
    have hm := ceilLog2_mono _ _ hZ
    rw [ceilLog2_two_pow] at hm
    have hsq1 : 1 ≤ (ceilLog2 n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have hpow_deg : (ceilLog2 (πR.symbolSize + cnfSize (squareWphpCNF n) + n * n * n + 2) + 2) ^ deg ≤
      29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg) := by
    calc _ ≤ (29 * (ceilLog2 n + 2) ^ 2) ^ deg := Nat.pow_le_pow_left hclZ deg
      _ = 29 ^ deg * ((ceilLog2 n + 2) ^ 2) ^ deg := Nat.mul_pow 29 _ deg
      _ = 29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg) := by rw [← Nat.pow_mul]
  have hCpow : C ≤ 2 ^ C := by
    have : ∀ k : Nat, k ≤ 2 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    exact this C
  have hexp_lt : C + A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg)) < n := by
    have h1 : 1 ≤ (ceilLog2 n + 2) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
    have h2 : C ≤ C * (ceilLog2 n + 2) ^ (2 * deg) := Nat.le_mul_of_pos_right C h1
    have h3 : C + A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg)) ≤
        M * (ceilLog2 n + 2) ^ (2 * deg) := by
      have : (C + A * 29 ^ deg) * (ceilLog2 n + 2) ^ (2 * deg) =
          C * (ceilLog2 n + 2) ^ (2 * deg) + A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg)) := by
        ring
      have : (C + A * 29 ^ deg) * (ceilLog2 n + 2) ^ (2 * deg) ≤
          M * (ceilLog2 n + 2) ^ (2 * deg) :=
        Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
      omega
    exact Nat.lt_of_le_of_lt h3 (hdom n (le_refl n))
  have hupper : t.tree.size < 2 ^ n := by
    calc t.tree.size
        ≤ C * 2 ^ (A * (ceilLog2 (πR.symbolSize + cnfSize (squareWphpCNF n) + n * n * n + 2) + 2) ^ deg) := ht
      _ ≤ 2 ^ C * 2 ^ (A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg))) :=
            Nat.mul_le_mul hCpow (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A hpow_deg))
      _ = 2 ^ (C + A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg))) := (Nat.pow_add 2 _ _).symm
      _ < 2 ^ n := Nat.pow_lt_pow_right (by decide) hexp_lt
  have hlower : 2 ^ n ≤ t.tree.size := (treeRes_wphp_arbitrary_m_lb (n * n) n t).2
  exact Nat.not_le_of_lt hupper hlower

/-- **Conditional `DAGRes ⊊_{qp} Res(⌈log₂ n⌉ + 2)` Witnessed Directly by `WPHP^{n²}_n`
(`dagRes_strictly_qp_below_rLogVar_of_razborovCore`):**
Assuming `RazborovCoreBound c` (`c ≥ 1`, imported from `PNP.RazRazborovWPHPDAGResLB`), `WPHP^{n²}_n`
separates `DAGRes` (`≥ 2 ^ Ω(n^{1/3})`) super-quasipolynomially from variable-relative
`Res(⌈log₂ n⌉ + 2)` (`≤ 2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2)`). -/
theorem dagRes_strictly_qp_below_rLogVar_of_razborovCore (c : Nat) (hc : 1 ≤ c)
    (hcore : RazborovCoreBound c) :
    StrictQPSimulates (rLogVarSystem 1) dagResSystem := by
  refine ⟨qpsimulates_of_psimulates (rLogVar_p_simulates_dagRes 1 (Nat.le_refl 1)), ?_⟩
  rintro ⟨C, A, deg, hdeg, hsim⟩
  let M : Nat := C + A * 29 ^ deg + 1
  -- We need `c * (M * (ceilLog2 n + 2) ^ (2 * deg) + 1) ^ 3 ≤ n`, i.e., `c * (2 * M)^3 * (cl+2)^(6*deg) ≤ n`
  obtain ⟨N₀, hN₀, hdom⟩ := exists_polylog_lt_linear (c * (2 * M) ^ 3) (6 * deg)
  let n : Nat := N₀
  have hn2 : 2 ≤ n := hN₀
  obtain ⟨πR, hπR, _⟩ := krajicek_wphpSq_rLogVar_ub n hn2
  obtain ⟨δ, hδ⟩ := hsim πR
  have hinp := wphpSq_input_bound n hn2
  have hZ : πR.symbolSize + cnfSize (squareWphpCNF n) + n * n * n + 2 ≤
      2 ^ (26 * (ceilLog2 n + 2) ^ 2 + 1) := by
    have h2 : 2 ^ (26 * (ceilLog2 n + 2) ^ 2) + 2 ^ (26 * (ceilLog2 n + 2) ^ 2) =
        2 ^ (26 * (ceilLog2 n + 2) ^ 2 + 1) := two_pow_add_self _
    omega
  have hclZ : ceilLog2 (πR.symbolSize + cnfSize (squareWphpCNF n) + n * n * n + 2) + 2 ≤
      29 * (ceilLog2 n + 2) ^ 2 := by
    have hm := ceilLog2_mono _ _ hZ
    rw [ceilLog2_two_pow] at hm
    have hsq1 : 1 ≤ (ceilLog2 n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have hpow_deg : (ceilLog2 (πR.symbolSize + cnfSize (squareWphpCNF n) + n * n * n + 2) + 2) ^ deg ≤
      29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg) := by
    calc _ ≤ (29 * (ceilLog2 n + 2) ^ 2) ^ deg := Nat.pow_le_pow_left hclZ deg
      _ = 29 ^ deg * ((ceilLog2 n + 2) ^ 2) ^ deg := Nat.mul_pow 29 _ deg
      _ = 29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg) := by rw [← Nat.pow_mul]
  let r : Nat := C + A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg)) + 1
  have hr_le : r ≤ 2 * M * (ceilLog2 n + 2) ^ (2 * deg) := by
    have h1 : 1 ≤ (ceilLog2 n + 2) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
    have hC1 : C + 1 ≤ (C + 1) * (ceilLog2 n + 2) ^ (2 * deg) := Nat.le_mul_of_pos_right _ h1
    have h2 : (C + 1 + A * 29 ^ deg) * (ceilLog2 n + 2) ^ (2 * deg) =
        (C + 1) * (ceilLog2 n + 2) ^ (2 * deg) + A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg)) := by
      ring
    have h3 : (C + 1 + A * 29 ^ deg) * (ceilLog2 n + 2) ^ (2 * deg) ≤
        2 * M * (ceilLog2 n + 2) ^ (2 * deg) :=
      Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
    dsimp only [r]
    omega
  have hcr3 : c * r ^ 3 ≤ n := by
    have hr3 : r ^ 3 ≤ (2 * M) ^ 3 * (ceilLog2 n + 2) ^ (6 * deg) := by
      calc r ^ 3 ≤ (2 * M * (ceilLog2 n + 2) ^ (2 * deg)) ^ 3 := Nat.pow_le_pow_left hr_le 3
        _ = (2 * M) ^ 3 * ((ceilLog2 n + 2) ^ (2 * deg)) ^ 3 := Nat.mul_pow _ _ 3
        _ = (2 * M) ^ 3 * (ceilLog2 n + 2) ^ (6 * deg) := by rw [← Nat.pow_mul]; congr 2; ring
    have h1 : c * r ^ 3 ≤ c * (2 * M) ^ 3 * (ceilLog2 n + 2) ^ (6 * deg) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c hr3
    exact Nat.le_trans h1 (Nat.le_of_lt (hdom n (le_refl n)))
  have hCpow : C ≤ 2 ^ C := by
    have : ∀ k : Nat, k ≤ 2 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    exact this C
  have hupper : δ.size < 2 ^ r := by
    calc δ.size
        ≤ C * 2 ^ (A * (ceilLog2 (πR.symbolSize + cnfSize (squareWphpCNF n) + n * n * n + 2) + 2) ^ deg) := hδ
      _ ≤ 2 ^ C * 2 ^ (A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg))) :=
            Nat.mul_le_mul hCpow (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A hpow_deg))
      _ = 2 ^ (C + A * (29 ^ deg * (ceilLog2 n + 2) ^ (2 * deg))) := (Nat.pow_add 2 _ _).symm
      _ < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by dsimp only [r]; omega)
  have hlower : 2 ^ r ≤ δ.size := (dagRes_vs_resLog_wphpSq_of_core c hc hcore n r hn2 hcr3).2 δ
  exact Nat.not_le_of_lt hupper hlower

end PNP.KrajicekRLogWPHPUpperBounds

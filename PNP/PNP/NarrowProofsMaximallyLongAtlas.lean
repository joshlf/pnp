/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ALNWidthSizeTightnessAndHierarchy
import PNP.WidthAndDegreeOptimalityAtlas
import PNP.ResolutionWidthGameAndSAAtlas
import PNP.ParameterizedProofComplexityAtlas
import PNP.ProofAutomatabilityAlgorithmsAtlas

/-!
# Atlas: Narrow Proofs May Be Maximally Long

This capstone places the Atserias–Lauria–Nordström theorem next to the neighbouring results
on Resolution width, size, pebble games, parameterized lower bounds, and width-bounded proof
search that are already formalized in this library.

The size–width landscape for general (DAG-like) Resolution has two directions:

* **Short proofs are narrow** (Ben-Sasson–Wigderson): size `S` forces a refutation of width
  `w₀ + O(√(N log S))`. Bonet and Galesi showed this is optimal: the graph ordering formulas
  `mgtCNF` have refutations of size `O(n³)` but every refutation has width `≥ n / 256`
  (`WidthAndDegreeOptimalityAtlas`, `BonetGalesiWidthOptimalityLB`).
* **Narrow proofs are short** (counting): width `w` forces size `N^{O(w)}`. Atserias,
  Lauria, and Nordström showed this is optimal as well: `alnFamily k m` is refutable in width
  `3k + 1` but needs size `≥ m ^ (k - 1) / k` (`ALNWidthSizeTightnessAndHierarchy`).

The pebble-game view (`ResolutionWidthGameAndSAAtlas`) says that the narrow ALN refutation is
the same thing as a Spoiler win in the existential `(3k + 2)`-pebble game. The parameterized
view (`ParameterizedProofComplexityAtlas`) contrasts ALN with the Beyersdorff–Galesi–Lauria
`k`-clique formulas on Turán graphs, which need `n^{Ω(k)}` size in tree-like Resolution but
have DAG-like refutations of size `2^k · poly(n)`: for the ALN formulas the `m^{Ω(k)}` bound
holds for full DAG-like Resolution. The automation view (`ProofAutomatabilityAlgorithmsAtlas`)
says that width-bounded saturation, which finds a refutation in time `N^{O(w)}` whenever one
of width `w` exists, cannot do better on the ALN formulas, because every refutation is that
long.

## Main results

* `aln_spoiler_wins_pebble_game` — Spoiler wins the existential `(3k + 2)`-pebble game on
  `alnFamily k m`, and no `KConsistencyFamily` of that size exists.
* `aln_vs_bonet_galesi` — the two optimality results side by side.
* `aln_vs_turan_clique` — tree-like-only `n^{Ω(k)}` lower bounds for Turán cliques versus the
  DAG-like `m^{Ω(k)}` lower bound for the ALN family.
* `aln_vs_subexp_automation` — Ben-Sasson–Wigderson automation in general and its tightness on
  the ALN family.
* `narrow_proofs_maximally_long_atlas` — the combined statement.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NarrowProofsMaximallyLongAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BSWWidthBoundedResAutomator
open PNP.GraphOrderingPrincipleCore
open PNP.BonetGalesiWidthOptimalityLB
open PNP.ParameterizedProofSystemsCore
open PNP.BeyersdorffGalesiLauriaCliqueDPLLLB
open PNP.ProofAutomatabilityAlgorithmsAtlas
open PNP.ALNRelativizedCliqueCNFCore
open PNP.ALNRandomRestrictionCliqueLB
open PNP.ALNWidthSizeTightnessAndHierarchy

/-! ## Section 1: Pebble games -/

/-- **Spoiler wins on the ALN family (`aln_spoiler_wins_pebble_game`):** for `1 ≤ k` and
`1 ≤ m`, Spoiler wins the existential `(3k + 2)`-pebble game on `alnFamily k m`, and there is
no `KConsistencyFamily (alnFamily k m) (3k + 2)` (Atserias–Dalmau duality applied to the
width-`(3k + 1)` refutation). -/
theorem aln_spoiler_wins_pebble_game {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    SpoilerWinsPebbleGame (alnFamily k m) (3 * k + 1 + 1) ∧
    IsEmpty (KConsistencyFamily (alnFamily k m) (3 * k + 1 + 1)) := by
  obtain ⟨-, hcw, ⟨π, hw, -⟩, -, -, -⟩ := aln_narrow_proofs_maximally_long hk hm
  have hcw' : cnfWidth (alnFamily k m) ≤ 3 * k + 1 :=
    Nat.le_trans hcw (Nat.max_le.mpr ⟨by omega, by omega⟩)
  have hnarrow : HasNarrowWidthRefutation (alnFamily k m) (3 * k + 1) :=
    (hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hcw').mpr ⟨π, hw⟩
  obtain ⟨h1, h2, -⟩ := atserias_dalmau_width_duality (alnFamily k m) (3 * k + 1)
  exact ⟨h1.mp hnarrow, h2.mp hnarrow⟩

/-! ## Section 2: The two optimality results -/

/-- **ALN versus Bonet–Galesi (`aln_vs_bonet_galesi`):** short proofs need not be very narrow
(for `n ≥ 512`, `mgtCNF (explicitMGTGraph n)` has a refutation of size `≤ 3n³ + 3n` but every
refutation has width `≥ n / 256`), and narrow proofs need not be short (for `1 ≤ k` and
`1 ≤ m`, `alnFamily k m` has a refutation of width `≤ 3k + 1` but every refutation has size
`≥ m ^ (k - 1) / k`). -/
theorem aln_vs_bonet_galesi :
    (∀ n : Nat, 512 ≤ n →
      (∃ π : DAGResProof (mgtCNF (explicitMGTGraph n)), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∀ π : DAGResProof (mgtCNF (explicitMGTGraph n)), n / 256 ≤ π.width)) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
      (∃ π : DAGResProof (alnFamily k m), π.width ≤ 3 * k + 1) ∧
      (∀ π : DAGResProof (alnFamily k m), m ^ (k - 1) ≤ k * π.size)) := by
  refine ⟨fun n hn => ?_, fun k m hk hm => ?_⟩
  · obtain ⟨-, -, -, -, hdag, hwidth, -, -⟩ := bsw_size_width_tradeoff_optimal n hn
    exact ⟨hdag, hwidth⟩
  · obtain ⟨-, -, ⟨π, hw, -⟩, -, hlb, -⟩ := aln_narrow_proofs_maximally_long hk hm
    exact ⟨⟨π, hw⟩, hlb⟩

/-! ## Section 3: Tree-like versus DAG-like parameterized lower bounds -/

/-- **Turán cliques versus the ALN family (`aln_vs_turan_clique`):** for `2 ≤ k`, the
Beyersdorff–Galesi–Lauria lower bound `(n / (k - 1)) ^ (k - 1)` for the `k`-clique formula on
the Turán graph holds only for tree-like Resolution, since that formula has DAG-like
refutations of size `2 ^ k * (2k²n² + 2kn + 4k) + 3`; for `1 ≤ k` and `1 ≤ m` the ALN lower
bound `m ^ (k - 1) ≤ k * size` holds for every DAG-like refutation. -/
theorem aln_vs_turan_clique :
    (∀ n k : Nat, 2 ≤ k →
      (∀ t : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        (n / (k - 1)) ^ (k - 1) ≤ t.tree.size) ∧
      (∃ π : DAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3)) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
      ∀ π : DAGResProof (alnFamily k m), m ^ (k - 1) ≤ k * π.size) := by
  refine ⟨fun n k hk => ?_, fun k m hk hm => (aln_narrow_proofs_maximally_long hk hm).2.2.2.2.1⟩
  obtain ⟨-, htree, -, -, hdag, -⟩ :=
    PNP.ParameterizedProofComplexityAtlas.dmr_bgl_quantitative_bounds.2.2.1 n k hk
  exact ⟨htree, hdag⟩

/-! ## Section 4: Width-bounded automation -/

/-- **Automation versus ALN (`aln_vs_subexp_automation`):** Ben-Sasson–Wigderson automation
finds, for every refutable `F` and every refutation `π`, a refutation of width
`w⋆ = min (w₀ + ⌊√(8N(log₂ S + 1))⌋) (2N)` and size `≤ (2N + 1) ^ (w⋆ + 1)`; on the ALN family
width-bounded search at width `3k + 1` succeeds within size `(2N + 1) ^ (3k + 2)`, and no
refutation of size below `m ^ (k - 1) / k` exists. -/
theorem aln_vs_subexp_automation :
    (∀ {n : Nat} (F : CNF n) (π : DAGResProof F),
      let wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
      ∃ π' : DAGResProof F,
        bswWidthAutomate F wStar = some π' ∧ π'.width ≤ wStar ∧
        π'.size ≤ (2 * n + 1) ^ (wStar + 1)) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
      (∃ π : DAGResProof (alnFamily k m),
        widthBoundedResSearch (alnFamily k m) (3 * k + 1) = some π ∧
        π.width ≤ 3 * k + 1 ∧ π.size ≤ (2 * alnVars k m + 1) ^ (3 * k + 2)) ∧
      (∀ π : DAGResProof (alnFamily k m), m ^ (k - 1) ≤ k * π.size)) := by
  refine ⟨fun F π => ?_, fun k m hk hm => ⟨(width_bounded_search_tight hk hm).1,
    (aln_narrow_proofs_maximally_long hk hm).2.2.2.2.1⟩⟩
  obtain ⟨π', h1, h2, h3, -⟩ := dagRes_subexp_automation F π
  exact ⟨π', h1, h2, h3⟩

/-! ## Section 5: Combined atlas -/

/-- **Narrow proofs may be maximally long — atlas (`narrow_proofs_maximally_long_atlas`).**

1. ALN tightness: for `1 ≤ k` and `1 ≤ m`, `alnFamily k m` is unsatisfiable, has a refutation
   of width `≤ 3k + 1` and size `≤ (2N + 1) ^ (3k + 2)`, every refutation has width `≥ k - 1`
   and size `≥ m ^ (k - 1) / k`.
2. Non-reversibility: the Ben-Sasson–Wigderson bound holds for every formula, but no fixed
   polynomial `C * N ^ d` bounds the size of formulas refutable in width `3d + 7`.
3. Pebble games: Spoiler wins the existential `(3k + 2)`-pebble game on `alnFamily k m`.
4. Bonet–Galesi: short proofs need not be narrow.
5. Parameterized: Turán-clique bounds are tree-like only; ALN bounds are DAG-like.
6. Automation: width-bounded search on `alnFamily k m` is tight. -/
theorem narrow_proofs_maximally_long_atlas :
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
      CNF.Unsatisfiable (alnFamily k m) ∧
      (∃ π : DAGResProof (alnFamily k m),
        π.width ≤ 3 * k + 1 ∧ π.size ≤ (2 * alnVars k m + 1) ^ (3 * k + 2)) ∧
      (∀ π : DAGResProof (alnFamily k m), k - 1 ≤ π.width) ∧
      (∀ π : DAGResProof (alnFamily k m), m ^ (k - 1) ≤ k * π.size)) ∧
    (∀ d C : Nat, ¬ ∀ (n : Nat) (F : CNF n), (∃ π : DAGResProof F, π.width ≤ 3 * d + 7) →
      ∃ π : DAGResProof F, π.size ≤ C * n ^ d) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m → SpoilerWinsPebbleGame (alnFamily k m) (3 * k + 1 + 1)) ∧
    (∀ n : Nat, 512 ≤ n →
      (∃ π : DAGResProof (mgtCNF (explicitMGTGraph n)), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∀ π : DAGResProof (mgtCNF (explicitMGTGraph n)), n / 256 ≤ π.width)) ∧
    (∀ n k : Nat, 2 ≤ k →
      (∀ t : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        (n / (k - 1)) ^ (k - 1) ≤ t.tree.size) ∧
      (∃ π : DAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3)) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
      ∃ π : DAGResProof (alnFamily k m),
        widthBoundedResSearch (alnFamily k m) (3 * k + 1) = some π ∧
        π.size ≤ (2 * alnVars k m + 1) ^ (3 * k + 2) ∧ m ^ (k - 1) ≤ k * π.size) := by
  refine ⟨fun k m hk hm => ?_, no_fixed_degree_size_bound,
    fun k m hk hm => (aln_spoiler_wins_pebble_game hk hm).1, aln_vs_bonet_galesi.1,
    aln_vs_turan_clique.1, fun k m hk hm => ?_⟩
  · obtain ⟨hu, -, hub, hwl, hlb, -⟩ := aln_narrow_proofs_maximally_long hk hm
    exact ⟨hu, hub, hwl, hlb⟩
  · obtain ⟨⟨π, hs, -, hsz⟩, hlb⟩ := width_bounded_search_tight hk hm
    exact ⟨π, hs, hsz, hlb π hs⟩

end PNP.NarrowProofsMaximallyLongAtlas

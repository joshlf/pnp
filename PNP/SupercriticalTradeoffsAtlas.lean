/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovSupercriticalSeparations
import PNP.NarrowProofsMaximallyLongAtlas
import PNP.WidthAndDegreeOptimalityAtlas

/-!
# Atlas: Supercritical Width–Depth Trade-Offs

This capstone places the supercritical width–depth trade-off of
`RazborovSupercriticalSeparations` next to the classical width and size results that are already
formalized in this library.

**Critical thresholds.** Every unsatisfiable CNF on `N` variables has a tree-like refutation of
depth `≤ N` with at most `2 ^ N` leaves (`treeRes_critical_upper_bound`). Classical trade-offs
— Ben-Sasson–Wigderson (`bsw_tree_subcritical`), Atserias–Lauria–Nordström
(`NarrowProofsMaximallyLongAtlas`), Bonet–Galesi and the MGT tree/regular separation
(`WidthAndDegreeOptimalityAtlas`), and pebbling time–space trade-offs
(`PebblingSubstitutionTimeSpace`) — all live below these thresholds.

**Supercritical.** In the spirit of Razborov's hardness compression (J. ACM 63(2), 2016), a
parity chain over a Reed–Solomon block design packs `q ^ (c + 1)` virtual chain variables into
`N = (12c + 4) q` real variables. Width `12c + 4` suffices to refute it, but every refutation of
width `≤ 13c + 4` has depth `> N ^ c`: restricting the width pushes the depth far above the
critical value `N` (`razborov_supercritical_width_depth_tradeoff`).

**What is not covered.** The doubly-exponential width–size trade-off of Razborov's paper is
not formalized; the size consequence recorded here (`supercritCNF_width_leaves_lb`) is only
polynomial.
-/

set_option linter.unusedSectionVars false

namespace PNP.SupercriticalTradeoffsAtlas

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.SupercriticalResolutionCore PNP.RazborovHardnessCompressionCore
open PNP.RazborovSupercriticalSeparations

/-- **The critical threshold and the generic parity-chain trade-off.**

1. Every unsatisfiable CNF on `n` variables has a tree-like refutation of depth `≤ n`, width
   `≤ n`, and at most `2 ^ n` leaves.
2. For every parity-chain design whose distinct blocks share `≤ lam` variables and whose block
   size satisfies `5 lam + s + 2 ≤ k`, the parity chain CNF is unsatisfiable, refutable in width
   `2k`, and every refutation of width `≤ 2k + s` has depth `≥ (L - 1) / 2`. -/
theorem critical_and_parity_chain_atlas :
    (∀ {n : Nat} {cnf : CNF n}, CNF.Unsatisfiable cnf →
      ∃ t : TreeResProof cnf, resDepth t.tree ≤ n ∧ resWidth t.tree ≤ n ∧
        t.tree.leaves ≤ 2 ^ n) ∧
    (∀ (P : ParityChainDesign) (lam s : Nat), SparseOverlap P lam s →
      CNF.Unsatisfiable P.cnf ∧ TreeRefutableWD P.cnf (2 * P.k) ((P.L + 1) * P.k) ∧
      ∀ t : TreeResProof P.cnf, resWidth t.tree ≤ 2 * P.k + s →
        (P.L - 1) / 2 ≤ resDepth t.tree) :=
  ⟨fun hu => treeRes_critical_upper_bound hu,
    fun _ _ _ H => parityChain_width_depth_tradeoff H⟩

/-- **Supercritical width–depth trade-off (atlas form).** For every `c ≥ 1`:

1. there are arbitrarily large primes `q` with `(12c + 4) ^ c + 2 ≤ q`;
2. for each such `q`, `supercritCNF c q` (on `N = (12c + 4) q` variables) is unsatisfiable,
   refutable in width `12c + 4`, refutable in depth `≤ N` without width bound, and every
   refutation of width `≤ 13c + 4` has depth `> N ^ c` (so it is `SupercriticalDepth`). -/
theorem supercritical_width_depth_atlas (c : Nat) (hc : 1 ≤ c) :
    (∀ m, ∃ q, m ≤ q ∧ q.Prime ∧ (12 * c + 4) ^ c + 2 ≤ q) ∧
    (∀ q (hq : q.Prime), (12 * c + 4) ^ c + 2 ≤ q →
      CNF.Unsatisfiable (supercritCNF c q hq.pos) ∧
      TreeRefutableWD (supercritCNF c q hq.pos) (12 * c + 4)
        (2 * q ^ (c + 1) * supercritK c) ∧
      TreeRefutableWD (supercritCNF c q hq.pos) (2 * supercritK c * q)
        (2 * supercritK c * q) ∧
      (∀ t : TreeResProof (supercritCNF c q hq.pos), resWidth t.tree ≤ 13 * c + 4 →
        (2 * supercritK c * q) ^ c < resDepth t.tree) ∧
      SupercriticalDepth (supercritCNF c q hq.pos) (13 * c + 4)) :=
  ⟨exists_supercritical_prime c, fun q hq hqc =>
    let h := razborov_supercritical_width_depth_tradeoff c q hq hqc
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, supercritCNF_supercriticalDepth c q hc hq hqc⟩⟩

/-- **Classical trade-offs are sub-critical.**

1. Ben-Sasson–Wigderson: the tree-like bound `2 ^ (w - w₀)` never exceeds `2 ^ n`.
2. Atserias–Lauria–Nordström: `alnFamily k m` is refutable in width `3k + 1` and polynomial
   size, every refutation has size `≥ m ^ (k - 1) / k`, and that bound is itself polynomial.
3. Pebbling: XOR-pebbling formulas on `csTradeoffDAG` have constant-width refutations of linear
   length. -/
theorem classical_subcritical_atlas :
    (∀ {n : Nat} {cnf : CNF n}, CNF.Unsatisfiable cnf → ∀ w,
      (∀ t' : TreeResProof cnf, w ≤ treeResWidth t'.tree) →
      2 ^ (w - cnfWidth cnf) ≤ 2 ^ n) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
      CNF.Unsatisfiable (PNP.ALNWidthSizeTightnessAndHierarchy.alnFamily k m) ∧
      (∃ π : DAGResProof (PNP.ALNWidthSizeTightnessAndHierarchy.alnFamily k m),
        π.width ≤ 3 * k + 1 ∧
        π.size ≤ (2 * PNP.ALNWidthSizeTightnessAndHierarchy.alnVars k m + 1) ^ (3 * k + 2)) ∧
      (∀ π : DAGResProof (PNP.ALNWidthSizeTightnessAndHierarchy.alnFamily k m),
        m ^ (k - 1) ≤ k * π.size) ∧
      m ^ (k - 1) ≤
        k * (2 * PNP.ALNWidthSizeTightnessAndHierarchy.alnVars k m + 1) ^ (3 * k + 2)) ∧
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      ∃ p1 : PNP.ResolutionBlackboardSpaceCore.ResConfigProof
          (PNP.pebXorCNF (PNP.csTradeoffDAG k L m hk hL hm)),
        p1.length ≤ 26 * (PNP.csTradeoffDAG k L m hk hL hm).numVerts + 5 ∧ p1.maxWidth ≤ 6) := by
  refine ⟨fun hu w hmin => bsw_tree_subcritical hu hmin, fun k m hk hm => ?_,
    pebbling_time_space_subcritical⟩
  obtain ⟨hu, hub, -, hlb⟩ :=
    (PNP.NarrowProofsMaximallyLongAtlas.narrow_proofs_maximally_long_atlas).1 k m hk hm
  exact ⟨hu, hub, hlb, aln_subcritical hk hm⟩

/-- **Grand atlas: supercritical versus sub-critical.** For every `c ≥ 1` and every admissible
prime `q`, the supercritical family satisfies all of the following at once:

1. it is refutable in depth `≤ N` with `≤ 2 ^ N` leaves when the width is unconstrained;
2. every BSW tree lower bound for it is `≤ 2 ^ N`;
3. it is refutable in width `12c + 4`;
4. every refutation of width `≤ 13c + 4` has depth `> N ^ c ≥ N` and more than `N ^ c` leaves.

Together with `classical_subcritical_atlas`, this records that restricting the width can push
proof depth above the critical value, while the classical width/size trade-offs never leave the
critical regime. -/
theorem supercritical_tradeoffs_grand_atlas (c q : Nat) (hc : 1 ≤ c) (hq : q.Prime)
    (hqc : (12 * c + 4) ^ c + 2 ≤ q) :
    (∃ t : TreeResProof (supercritCNF c q hq.pos),
      resDepth t.tree ≤ 2 * supercritK c * q ∧ t.tree.leaves ≤ 2 ^ (2 * supercritK c * q)) ∧
    (∀ w, (∀ t' : TreeResProof (supercritCNF c q hq.pos), w ≤ treeResWidth t'.tree) →
      2 ^ (w - cnfWidth (supercritCNF c q hq.pos)) ≤ 2 ^ (2 * supercritK c * q)) ∧
    TreeRefutableWD (supercritCNF c q hq.pos) (12 * c + 4) (2 * q ^ (c + 1) * supercritK c) ∧
    (∀ t : TreeResProof (supercritCNF c q hq.pos), resWidth t.tree ≤ 13 * c + 4 →
      2 * supercritK c * q ≤ (2 * supercritK c * q) ^ c ∧
      (2 * supercritK c * q) ^ c < resDepth t.tree ∧
      (2 * supercritK c * q) ^ c < t.tree.leaves) := by
  obtain ⟨h1, h2, h3⟩ := supercritical_vs_classical c q hc hq hqc
  refine ⟨h1, h2, (razborov_supercritical_width_depth_tradeoff c q hq hqc).2.1, fun t ht => ?_⟩
  obtain ⟨h4, h5⟩ := h3 t ht
  exact ⟨h4, h5, supercritCNF_width_leaves_lb c q hq hqc t ht⟩

end PNP.SupercriticalTradeoffsAtlas

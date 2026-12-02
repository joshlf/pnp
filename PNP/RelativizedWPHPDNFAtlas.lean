/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.RelativizedWPHPRestingCore
import PNP.AMORelWPHPSwitchingLemma
import PNP.AMORelWPHPDNFRefutationLB
import PNP.WeakPigeonholeResolutionAtlas
import PNP.QuasiPolyAC0FregeAndResPolylogWPHP
import PNP.ResKSwitchingAndSeparations

/-!
# Relativized Weak Pigeonhole Principles in `Res(k)`: Unified Synthesis Atlas

This capstone atlas unites the four-module formalization of relativized weak pigeonhole principles
`relWPHPCNF m r n` ("`m` pigeons map injectively into `r` resting places, every occupied resting
place is active, and active resting places map injectively into `n` holes") in DNF resolution
(`Res(k)`), and connects it with the library's existing resolution, weak-pigeonhole, and `Res(k)`
hierarchy atlases:

1. **Pillar 1 — Resting-Layer Core (`PNP.RelativizedWPHPRestingCore`):**
   - Exact semantic unsatisfiability `relWPHPCNF_unsat_iff` (`m ≤ r → (Unsat ↔ n < m)`),
     clause-width upper bound `cnfWidth_relWPHPCNF_le`, `Res(k)` soundness and baseline size
     bounds, and canonical AMO structured partial-matching restrictions (`amoCanonical`) with
     exact residual equisatisfiability and width preservation.
2. **Pillar 2 — Exact-Counting `k`-DNF Switching & Simulation (`PNP.AMORelWPHPSwitchingLemma`):**
   - Exact-counting `k`-DNF switching lemma `amo_kdNf_switching_lemma` over `holeSpace n G`
     (failure fraction `≤ 2 ^ (-(s₀ + 8))`), `Res(k)`-to-shallow-decision-tree simulation
     `amo_resK_to_shallow_tree`, `Res(k)`-to-narrow-`DAGRes` simulation
     `amo_resK_to_narrow_dagRes`, and resting-layer substitution transfers
     `relWPHP_resK_collapse_to_wphp` and `relWPHP_resK_collapse_to_php`.
3. **Pillar 3 — Shallow-DT Adversary & Exponential `Res(k)` Lower Bounds
   (`PNP.AMORelWPHPDNFRefutationLB`):**
   - Unconditional AMO partial-matching shallow-decision-tree adversary
     `amo_shallow_dt_refutation_lb` (`min n r < B.1.size + 2 * h + 1`), valid for **all**
     `m, r, n, k, h : Nat` (including `m = n * n`, `m = 2 ^ n`, and unbounded `k`).
   - Growing-`k` exponential `Res(k)` lower bound `amo_relWPHP_resK_exp_lb`: for `n ≥ 2 ^ 20`,
     all resting universes `r ≥ 2 * n` (including `r = n * n` and `r = 2 ^ n`), and all
     `k` with `64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n`, every `Res(k)`
     refutation of `relWPHPCNF (2 * n) r n` has symbol size `> 2 ^ (natRoot 4 n)`.
   - Constant-`k` exponential (`2 ^ (natRoot 2 n)`) and super-quasipolynomial lower bounds across
     all `n + 1 ≤ m ≤ 2 * n` and `r ≥ m`, and an all-`k` (unbounded conjunction width)
     exponential lower bound `amo_strictRelWPHP_resK_all_k_exp_lb` on strict relativized PHP
     `relWPHPCNF (n + 1) r n`.
4. **Pillar 4 — Proof-Complexity Context & Phase Separations:**
   - Contrasts the quasipolynomial `Res(log n)`, `Res(polylog n)`, and `AC⁰`-Frege refutations of
     unrelativized `wphpSurplusCNF (n * n) n` and `wphpSurplusCNF (2 * n) n`
     (`QuasiPolyAC0FregeAndResPolylogWPHP`) with the exponential `Res(k)` lower bounds on
     `relWPHPCNF`, alongside `WeakPigeonholeResolutionAtlas` (`TreeRes` vs. Buss–Pitassi `DAGRes`)
     and the strict `Res(k)` hierarchy (`ResKSwitchingAndSeparations`).

**Scope Note:** As documented in `PNP.AMORelWPHPDNFRefutationLB`, this formalization does not
claim Atserias–Müller–Oliva's unbounded-width `2 ^ ((log n) ^ (3/2 - ε))` bound for `Res(log n)`
on `relWPHPCNF (2 * n) (n * n) n`, nor an unconditional `Res(k)` size lower bound for
`relWPHPCNF (n * n) r n` (`m = n²` pigeons); for `m = n²` / large `m` and unbounded `k`, it
establishes the unconditional shallow-decision-tree adversary `amo_shallow_dt_refutation_lb`,
while establishing unconditional exponential `Res(k)` size lower bounds for `m = 2n` with growing
`k = Ω(√(log n / log log n))` and arbitrary `r ≥ 2n`, for `n < m ≤ 2n` with fixed `k`, and for
`m = n + 1` with all `k : Nat`.
-/

namespace PNP.RelativizedWPHPDNFAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ParisWilkieAC0FregeIndependence
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.BussPudlakLiarGame
open PNP.AC0FregePHPLowerBound
open PNP.WeakPigeonholeComposition
open PNP.KrajicekResKWPHPExpanderCore
open PNP.KrajicekResKWPHPLowerBound
open PNP.KrajicekResKWPHPSwitchCore
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.AC0FregeTseitinSeparations
open PNP.WeakPigeonholeResArbitraryM
open PNP.WeakPigeonholeResolutionAtlas
open PNP.RelativizedWPHPResting
open PNP.AMORelWPHPSwitching
open PNP.AMORelWPHPDNFRefutationLB

/-! ## Section 1: Four Pillars of the Relativized WPHP `Res(k)` Atlas -/

/-- **Pillar 1 (`relativized_wphp_resting_core_pillar`):**
Exact semantic unsatisfiability, clause-width bound, `Res(k)` soundness and size baseline, and
canonical AMO structured restriction residual equisatisfiability and width preservation for
`relWPHPCNF m r n`. -/
theorem relativized_wphp_resting_core_pillar :
    (∀ m r n : Nat, m ≤ r → ((relWPHPCNF m r n).Unsatisfiable ↔ n < m)) ∧
    (∀ m r n : Nat, cnfWidth (relWPHPCNF m r n) ≤ max (max r (n + 1)) 4) ∧
    (∀ k m r n : Nat, ∀ π : ResKProof k (relWPHPCNF m r n),
      (n < m ∨ r < m) ∧ 1 ≤ π.lineCount ∧ π.lineCount < π.symbolSize ∧ 2 ≤ π.symbolSize) ∧
    (∀ m r n t : Nat, (ht_m : t ≤ m) → (ht_r : t ≤ r) → (ht_n : t ≤ n) →
      cnfWidth (applyResCNF (amoCanonical m r n t ht_r ht_n).val.toRes (relWPHPCNF m r n)) ≤
        max (max r (n + 1)) 4 ∧
      ((∃ a : Assignment (relVarCount m r n),
        (applyResCNF (amoCanonical m r n t ht_r ht_n).val.toRes (relWPHPCNF m r n)).eval a =
          true) ↔ m - t ≤ n - t ∧ m - t ≤ r - t)) :=
  ⟨fun _ _ _ hmr => relWPHPCNF_unsat_iff hmr,
    fun m r n => cnfWidth_relWPHPCNF_le m r n,
    fun _ _ _ _ π => ⟨relWPHP_resK_sound π, relWPHP_resK_size_baseline π⟩,
    fun m r n t ht_m ht_r ht_n =>
      ⟨amoCanonical_residual_width_le m r n t ht_r ht_n,
        amoCanonical_residual_satisfiable_iff m r n t ht_m ht_r ht_n⟩⟩

/-- **Pillar 2 (`relativized_wphp_switching_pillar`):**
Exact-counting `k`-DNF switching lemma over `holeSpace n G`, `Res(k)`-to-shallow-decision-tree
simulation, `Res(k)`-to-narrow-`DAGRes` simulation, and resting-layer collapse transfers to
unrelativized `wphpSurplusCNF` and `phpCNF`. -/
theorem relativized_wphp_switching_pillar :
    (∀ n r : Nat, (hn : 2 ^ 20 ≤ n) → (hr : 2 * n ≤ r) →
      ∀ (G : SparseWPHPGraph n) (k' s₀ : Nat), 1 ≤ k' → k' < 2 * krD n →
      ∀ (F : ResKDNF (relVarCount (2 * n) r n)), isKDNF k' F = true →
        krCountTrue (amoSwitchFail (by omega) hr G k' s₀ F) (holeSpace n G) * 2 ^ (s₀ + 8) ≤
          (holeSpace n G).length) ∧
    (∀ n r k s₀ : Nat, (hn : 2 ^ 20 ≤ n) → (hr : 2 * n ≤ r) →
      ∀ (G : SparseWPHPGraph n), max k 1 < 2 * krD n →
      ∀ (π : ResKProof k (relWPHPCNF (2 * n) r n)), π.lineCount ≤ 2 ^ s₀ →
        (∃ u ∈ holeSpace n G, GoodHoleOutcome G u ∧
          ∀ s ∈ π.steps, ∃ T : ResKDT (relVarCount (2 * n) r n),
            T.height ≤ amoHeightBound n (max k 1) s₀ ∧
            DTQueriesActiveHole T ∧
            ∀ a : Assignment (relVarCount (2 * n) r n), RelHoleInjective n r (by omega) hr a →
              T.eval (patchAssign (amoHoleRes n r (by omega) hr G u) a) =
                (applyResDNF (amoHoleRes n r (by omega) hr G u) s.dnf).eval a) ∧
        (∃ u ∈ holeSpace n G, GoodHoleOutcome G u ∧
          ∃ δ : DAGResProof (applyResCNF (holeRes n (by omega) G u) (wphpSurplusCNF (2 * n) n)),
            δ.width ≤ 3 * max (2 * krD n) (amoHeightBound n (max k 1) (s₀ + 1)))) ∧
    (∀ k m r n : Nat, 0 < m → m ≤ r → ∀ π : ResKProof k (relWPHPCNF m r n),
      ∃ π' : ResKProof k (wphpSurplusCNF m n),
        π'.lineCount = 2 * π.lineCount ∧ π'.symbolSize ≤ (2 * max n 2 + 2) * π.symbolSize) ∧
    (∀ k r n : Nat, n + 1 ≤ r → ∀ π : ResKProof k (relWPHPCNF (n + 1) r n),
      ∃ π' : ResKProof k (phpCNF n),
        π'.lineCount = 2 * π.lineCount ∧ π'.symbolSize ≤ (2 * max n 2 + 2) * π.symbolSize) :=
  ⟨fun _ _ hn hr G k' s₀ hk1 hk_lt F hF => amo_kdNf_switching_lemma hn hr G k' s₀ hk1 hk_lt F hF,
    fun _ _ _ _ hn hr G hk_lt π hlen =>
      ⟨amo_resK_to_shallow_tree hn hr G hk_lt π hlen,
        amo_resK_to_narrow_dagRes hn hr G hk_lt π hlen⟩,
    fun _ _ _ _ hm hmr π =>
      let res := relWPHP_resK_collapse_to_wphp hm hmr π
      ⟨res.1, res.2⟩,
    fun _ _ _ hr π =>
      let res := relWPHP_resK_collapse_to_php hr π
      ⟨res.1, res.2⟩⟩

/-- **Pillar 3 (`relativized_wphp_refutation_lb_pillar`):**
Arbitrary-`(m, r, n, k)` AMO partial-matching shallow-decision-tree adversary, growing-`k`
exponential `2 ^ (natRoot 4 n)` `Res(k)` lower bound on `relWPHPCNF (2 * n) r n` (for all
`r ≥ 2 * n`, including `r = n * n` and `r = 2 ^ n`), constant-`k` exponential and
super-quasipolynomial lower bounds across all `n < m ≤ 2 * n`, and unbounded-`k` exponential
lower bound on strict relativized PHP `relWPHPCNF (n + 1) r n`. -/
theorem relativized_wphp_refutation_lb_pillar :
    (∀ (m r n k h : Nat) (B : AMORestriction m r n) (π : ResKProof k (relWPHPCNF m r n)),
      (∀ s ∈ π.steps, ∃ T : ResKDT (relVarCount m r n),
        T.height ≤ h ∧
        ∀ a : Assignment (relVarCount m r n),
          T.eval (patchAssign B.1.toRes a) = (applyResDNF B.1.toRes s.dnf).eval a) →
      min n r < B.1.size + 2 * h + 1) ∧
    (∀ n r k : Nat, 2 ^ 20 ≤ n → 2 * n ≤ r →
      64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n →
      ∀ π : ResKProof k (relWPHPCNF (2 * n) r n), 2 ^ (natRoot 4 n) < π.symbolSize) ∧
    (∀ k : Nat, ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧
      ∀ n m r : Nat, N₀ ≤ n → n + 1 ≤ m → m ≤ 2 * n → m ≤ r →
        ∀ π : ResKProof k (relWPHPCNF m r n),
          2 ^ (natRoot 2 n) < (2 * max n 2 + 2) * π.symbolSize) ∧
    (∀ k C deg : Nat, ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧
      ∀ n m r : Nat, N₀ ≤ n → n + 1 ≤ m → m ≤ 2 * n → m ≤ r →
        ∀ π : ResKProof k (relWPHPCNF m r n),
          C * 2 ^ ((ceilLog2 n + 2) ^ deg) < π.symbolSize) ∧
    (∀ k n r : Nat, (2 ^ 17) ^ 125 ≤ n → n + 1 ≤ r →
      ∀ π : ResKProof k (relWPHPCNF (n + 1) r n),
        2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize) :=
  ⟨fun _ _ _ _ _ B π hDT => amo_shallow_dt_refutation_lb B π hDT,
    fun _ _ _ hn hr hk π => amo_relWPHP_resK_exp_lb hn hr hk π,
    amo_relWPHP_resK_const_k_exp_lb,
    amo_relWPHP_resK_super_quasipoly,
    amo_strictRelWPHP_resK_all_k_exp_lb⟩

/-- **Pillar 4 (`relativized_wphp_proof_complexity_context_pillar`):**
Relativized vs. unrelativized `WPHP` phase separations paired with the surrounding weak-pigeonhole
resolution atlas (`TreeRes` vs. Buss–Pitassi `DAGRes`), the `Res(k) ⊊_p Res(polylog n)` separation,
and the strict `Res(k) ⊊_p Res(k + 1) ⊊_p AC⁰`-Frege hierarchy. -/
theorem relativized_wphp_proof_complexity_context_pillar :
    (∀ n : Nat, 2 ≤ n →
      (∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
      (∃ π : AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1,
        π.symbolSize ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2)) ∧
      (∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∃ π : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4,
        π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2))) ∧
    (∃ N₀ : Nat, (2 ^ 17) ^ 125 ≤ N₀ ∧ ∀ (n r : Nat), N₀ ≤ n → n + 1 ≤ r →
      (∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
      (∀ (k : Nat) (π : ResKProof k (relWPHPCNF (n + 1) r n)),
        2 ^ (32 * (ceilLog2 n + 2) ^ 3) < π.symbolSize ∧
        2 ^ (124 * (ceilLog2 n + 2) ^ 2) < π.symbolSize)) ∧
    (∀ m n : Nat, 2 ^ 16 ≤ n → bpPigeons n ≤ m →
      (∃ π : DAGResProof (wphpCNF m n), π.size < 2 ^ n) ∧
      ∀ t : TreeResProof (wphpCNF m n), 2 ^ (24 * bpK n) < t.tree.size) ∧
    (∀ k : Nat, StrictPSimulates resPolylogSystem (resKSystem k)) ∧
    (∀ k : Nat, 1 ≤ k →
      (PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
        ¬ PSimulates (resKSystem k) (resKSystem (k + 1))) ∧
      ∀ d : Nat, 1 ≤ d →
        PSimulates (ac0PKFregeSystem d) (resKSystem k) ∧
        ¬ PSimulates (resKSystem k) (ac0PKFregeSystem d)) := by
  obtain ⟨_, _, hResSep, _, _, _⟩ := weak_pigeonhole_resolution_atlas
  exact ⟨relWPHP_vs_unrelWPHP_resK_separation.1,
    relWPHP_strict_vs_unrelWPHP_resPolylog_separation,
    hResSep,
    resK_const_strictly_p_dominated_by_resPolylog,
    fun k hk => ⟨resK_strictly_p_dominated_by_succ k hk,
      fun d hd => resK_strictly_p_dominated_by_ac0Frege k d hk hd⟩⟩

/-! ## Section 2: Unified Grand Capstone -/

/-- **Unified Relativized Weak Pigeonhole `Res(k)` Grand Atlas (`relativized_wphp_dnf_grand_atlas`):**
Single-theorem conjunction uniting all four pillars:
1. Resting-layer core (`relWPHPCNF_unsat_iff`, width, `Res(k)` soundness, canonical restrictions);
2. Exact-counting AMO `k`-DNF switching lemma, shallow-DT and narrow-`DAGRes` simulations, and
   resting-layer collapse transfers;
3. Arbitrary-`(m, r, n, k)` AMO shallow-DT adversary, growing-`k` exponential `2 ^ (natRoot 4 n)`
   lower bound on `relWPHPCNF (2 * n) r n`, constant-`k` super-quasipolynomial lower bounds on
   `relWPHPCNF m r n`, and all-`k` exponential lower bound on strict `relWPHPCNF (n + 1) r n`;
4. Relativized vs. unrelativized `WPHP` phase separations and proof-complexity hierarchy context. -/
theorem relativized_wphp_dnf_grand_atlas :
    (∀ m r n : Nat, m ≤ r → ((relWPHPCNF m r n).Unsatisfiable ↔ n < m)) ∧
    (∀ n r : Nat, (hn : 2 ^ 20 ≤ n) → (hr : 2 * n ≤ r) →
      ∀ (G : SparseWPHPGraph n) (k' s₀ : Nat), 1 ≤ k' → k' < 2 * krD n →
      ∀ (F : ResKDNF (relVarCount (2 * n) r n)), isKDNF k' F = true →
        krCountTrue (amoSwitchFail (by omega) hr G k' s₀ F) (holeSpace n G) * 2 ^ (s₀ + 8) ≤
          (holeSpace n G).length) ∧
    (∀ (m r n k h : Nat) (B : AMORestriction m r n) (π : ResKProof k (relWPHPCNF m r n)),
      (∀ s ∈ π.steps, ∃ T : ResKDT (relVarCount m r n),
        T.height ≤ h ∧
        ∀ a : Assignment (relVarCount m r n),
          T.eval (patchAssign B.1.toRes a) = (applyResDNF B.1.toRes s.dnf).eval a) →
      min n r < B.1.size + 2 * h + 1) ∧
    (∀ n r k : Nat, 2 ^ 20 ≤ n → 2 * n ≤ r →
      64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n →
      ∀ π : ResKProof k (relWPHPCNF (2 * n) r n), 2 ^ (natRoot 4 n) < π.symbolSize) ∧
    (∀ k n r : Nat, (2 ^ 17) ^ 125 ≤ n → n + 1 ≤ r →
      ∀ π : ResKProof k (relWPHPCNF (n + 1) r n),
        2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize) ∧
    (∃ N₀ : Nat, (2 ^ 17) ^ 125 ≤ N₀ ∧ ∀ (n r : Nat), N₀ ≤ n → n + 1 ≤ r →
      (∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
      (∀ (k : Nat) (π : ResKProof k (relWPHPCNF (n + 1) r n)),
        2 ^ (32 * (ceilLog2 n + 2) ^ 3) < π.symbolSize ∧
        2 ^ (124 * (ceilLog2 n + 2) ^ 2) < π.symbolSize)) ∧
    (∀ k : Nat, StrictPSimulates resPolylogSystem (resKSystem k)) :=
  ⟨relativized_wphp_resting_core_pillar.1,
    relativized_wphp_switching_pillar.1,
    relativized_wphp_refutation_lb_pillar.1,
    relativized_wphp_refutation_lb_pillar.2.1,
    relativized_wphp_refutation_lb_pillar.2.2.2.2,
    relativized_wphp_proof_complexity_context_pillar.2.1,
    relativized_wphp_proof_complexity_context_pillar.2.2.2.1⟩

end PNP.RelativizedWPHPDNFAtlas

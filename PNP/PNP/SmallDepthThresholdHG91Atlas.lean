/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HG91Depth3ThresholdSeparation
import PNP.Depth3ThresholdRW93Atlas
import PNP.VariationRankDepth2ThresholdAtlas

/-!
# Atlas: Håstad–Goldmann (1991) Small-Depth Threshold Circuit Lower Bounds

This capstone module packages the complete formalization of Johan Håstad and Mikael Goldmann,
*On the Power of Small-Depth Threshold Circuits* (*Computational Complexity* 1(2):113–129, 1991,
`doi:10.1007/bf01272517`; preliminary *FOCS 1990*, pp. 610–618) into a single closed theorem
`small_depth_threshold_hg91_grand_atlas`, together with live bridges to published modules for
Razborov–Wigderson (1993), depth-2/depth-3 `TC⁰`, variation-rank `THR ∘ SYM`, and the
Razborov–Rudich natural-proofs barrier.

## What Is Proved

1. **Small-Fan-In Cylinder Elimination & Real-Weight Obstructions (`HG91SmallDepthThresholdCore`):**
   - *HG91 Lemma 2:* Every arbitrary Boolean bottom gate `ARB_{k-1}` of fan-in at most `k - 1`
     over a `k`-party input misses at least one party, is blind to that party, and defines a
     `k`-party NOF cylinder (`smallGate_blindTo_and_cylinder`); every `SYM ∘ ARB_{k-1}` gate of
     fan-in `< 2 ^ b` has a `k`-party NOF protocol of cost at most `k * b`
     (`hg91_midGate_nof_protocol`).
   - *Arbitrary-Real-Weight `THR ∘ ARB_{k-1}` Impossibility:* No arbitrary-real-weight threshold
     gate over `ARB_{k-1}` gates of any size computes `GIP_{n, k}` (`1 ≤ k ≤ n`) or `PARITY_n`
     (`d < n`) (`real_thr_arb_small_cannot_compute_gip`, `real_thr_arb_cannot_compute_parity`).
   - *Unbounded-Fan-In `THR ∘ AND` / `MAJ ∘ AND`:* Every unbounded-fan-in `AND` gate over `k ≥ 2`
     parties is a single `k`-party cylinder intersection (`andGate_is_nof_cylinder_intersection`),
     yielding `2 ^ (n / 2 ^ (k - 1)) ≤ C.topWeight ^ (2 ^ (k - 1))` on `GIP_{n, k}` and
     `2 ^ (n / 2) ≤ 4 * C.s + 1` on `IP_2` (`thr_and_unbounded_gip_lb`,
     `thr_and_unbounded_ip2_lb`, `maj_and_unbounded_ip2_lb`).

2. **Strongly Exponential `GIP_{n, k}`, `k`-Clique-Parity, and Fan-In Hierarchy
   (`HG91NOFAndCliqueThresholdLB`):**
   - *Theorem 1:* Every normalized `MAJ ∘ SYM ∘ ARB_{k-1}` (and `MAJ ∘ MAJ ∘ AND_{k-1}`) circuit
     computing `GIP_{n, k}` (`k = m + 1 ≥ 2`, `4 * (m + 2) * 4 ^ m ≤ n`) has size at least
     `2 ^ (n / (k * 4 ^ k))` (`hg91_thm1_gip_exp_lb`), and at growing `k = m + 1` with
     `n = 2 ^ (r * m)` (`r ≥ 3`, `m ≥ 5`), size at least `2 ^ (2 ^ ((r - 3) * m))`
     (`hg91_thm1_growing_k_exp_lb`).
   - *Theorem 2 (HG91 Theorem 3):* Via a zero-fan-in-blowup cyclic block-graph reduction from
     `GIP_{n, k}`, parity of `k`-cliques (`k ≥ 3`) requires size at least `2 ^ (n / (k * 4 ^ k))`
     in `MAJ ∘ SYM ∘ ARB_{k-1}` (`2 ^ (n / 192)` for triangle parity at `n ≥ 256`), while
     possessing an explicit `MAJ ∘ SYM ∘ AND_{C(k, 2)}` circuit of size `N.choose k + 1`; the
     companion `k`-partite hypergraph parity bound holds for every `k ≥ 2`
     (`hg91_thm2_parityKClique_exp_lb`, `hg91_parityTriangles_exp_lb`,
     `parityKClique_upper_bound`, `hg91_thm2_kPartiteHypergraph_exp_lb`).
   - *Theorem 3:* Sharp exponential separation between fan-in `k` (`O(n)` size in
     `MAJ ∘ SYM ∘ AND_k` and `n + n ^ 2` in `THR_{±1} ∘ MAJ ∘ AND_k`) and fan-in `k - 1`
     (`2 ^ (n / (k * 4 ^ k))` in `MAJ ∘ SYM ∘ ARB_{k-1}`), beating every polynomial ceiling and
     extending to superconstant `k = m + 1` (`hg91_thm3_gip_sharp_fanin_separation`,
     `hg91_thm3_bottom_fanin_strict_hierarchy`, `hg91_thm3_superconstant_fanin_separation`).

3. **Depth-2 vs. Depth-3 & Monotone Threshold Separations (`HG91Depth3ThresholdSeparation`):**
   - *Theorem 4:* `IP_2` separates depth-3 `TC⁰` (`O(n)` size, unit weights) from depth-2
     `MAJ ∘ AND` (`2 ^ (n / 2)`), `MAJ ∘ SYM ∘ ARB_1` (`2 ^ (n / 32)`), and polynomial-weight
     `MAJ ∘ LTF` (`hg91_thm4_ip2_depth2_vs_depth3_sep`); `GIP_{n, 3}` separates fan-in `3` from
     fan-in `2` (`hg91_thm4_gip3_sep`); `CMP_n` is computed by a single exponential-weight `THR`
     gate (`weightSum = 2 ^ n - 1`, proved tight for every single `LTFGate`) and by a quadratic
     `MAJ ∘ MAJ ∘ ARB_2` circuit of size `≤ (n + 1) ^ 2`, yet requires `2 ^ (n - 1)` `DNF` terms
     (`cmpFn_single_thr_ub`, `cmpFn_single_ltf_exp_weight_lb`, `cmpFn_dnf_exp_lb`,
     `cmpFn_depth3_maj_maj_arb2_ub`); `PARITY_n` separates depth-1 `THR` from depth-2 `MAJ ∘ MAJ`
     (`hg91_thm4_depth1_vs_depth2_parity`).
   - *Theorem 5 (Monotone Threshold Lower Bounds):*
     - Arbitrary-real-weight monotone depth-2 `THR^+ ∘ AND` (zero weight bound) requires at least
       `n.choose (3 * k) / (n - k).choose (2 * k)` (`≥ (n / (3 * k)) ^ k`; `2 ^ k` at `n = 6 * k`)
       gates for `k`-Clique (`real_mono_thr_and_kclique_lb`, `real_mono_thr_and_kclique_exp_lb`)
       and at least `2 ^ (L - 1)` gates for `layeredSTConn L (2 * L)` in `mNL`
       (`real_mono_thr_and_layeredSTConn_exp_lb`).
     - Verified exact DP compilation (`monoDepth3ToCircuit_spec`) translates every monotone depth-3
       `MonoDepth3Circuit` (`MAJ^+ ∘ MAJ^+ ∘ AND` and `MAJ^+ ∘ OR ∘ AND`) into a negation-free
       binary `MonotoneCircuit` of size `≤ monoDepth3CompiledSize C`, giving unconditional
       `2 ^ Ω(n ^ (1 / 8))` and superpolynomial `k`-Clique lower bounds
       (`hg91_thm5_mono_depth3_clique_exp_lb`, `hg91_thm5_mono_depth3_clique_superpoly`) and
       Rossman's `Ω(n ^ (k / 4))` constant-`k` average-case lower bound contrasted with `O(n ^ k)`
       monotone `mNC¹` circuits (`hg91_thm5_mono_depth3_const_k_clique_lb`).

## Honest Scope Caveats & Open Frontier

- **Explicit Constant in Theorem 1:** Our formalized exponent `n / (k * 4 ^ k)` (valid for
  `4 * (k + 1) * 4 ^ (k - 1) ≤ n`) directly converts the BNS/HMPST log-size inequality into a
  clean closed-form exponential lower bound without asymptotic notation; tightening the constant
  inside `Ω(n / (k * 4 ^ k))` does not change the exponential scaling.
- **Weight Model for Depth-3 Non-Monotone Circuits:** Theorems 1–3 prove strongly exponential size
  bounds for `MAJ ∘ SYM ∘ ARB_{k-1}` (normalized unit-weight top gate, `topWeight ≤ 4 * s + 1`)
  and general integer-weight `THR ∘ SYM ∘ ARB_{k-1}` bounds in terms of `C.topWeight`
  (`hg91_thr_sym_arb_gip_lb`). For depth-2 `THR ∘ ARB_{k-1}`, `real_thr_arb_small_cannot_compute_gip`
  and `real_thr_arb_cannot_compute_parity` apply to completely arbitrary real weights (`ℝ`). For
  unrestricted exponential-weight depth-3 `THR ∘ SYM ∘ AND` or `THR ∘ THR` (`TC⁰_2` / `TC⁰_3`
  without weight bounds on all layers), the discriminator method loses a factor of `topWeight` and
  superpolynomial explicit lower bounds remain a major open frontier.
- **Monotone Threshold Scope:** Section 2 of `HG91Depth3ThresholdSeparation` handles arbitrary
  nonnegative **real** weights (`RealMonoThrAndCircuit`, no weight restriction) for depth-2
  monotone `THR^+ ∘ AND` on both `k`-Clique and `layeredSTConn`. Section 3 bounds polynomial-weight
  monotone depth-3 `MAJ^+ ∘ MAJ^+ ∘ AND` and `MAJ^+ ∘ OR ∘ AND` via `monoDepth3CompiledSize C`;
  unrestricted exponential-weight monotone depth-3 `THR^+ ∘ THR^+ ∘ AND` lies outside the DP
  weight-expansion bound.
- **Natural-Proofs Frontier:** The `IP_2` discrepancy method separates depth-2 bounded-weight
  threshold circuits from depth-3 `TC⁰`, and `discrepancy_razborov_rudich_barrier` confirms that
  high-discrepancy properties themselves break against depth-3 unit-weight `TC⁰` (since `IP_2`
  lies in `O(n)`-size `TC⁰_3` while satisfying `highDiscrepancyProp`).

## References

- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991, `doi:10.1007/bf01272517`.
- Alexander A. Razborov and Avi Wigderson, *`n ^ Ω(log n)` lower bounds on the size of depth-3
  threshold circuits with AND gates at the bottom*, Inform. Process. Lett. 45(6):303–307, 1993.
- András Hajnal, Wolfgang Maass, Pavel Pudlák, Márió Szegedy, and György Turán, *Threshold
  circuits of bounded depth*, J. Comput. System Sci. 46(2):129–154, 1993.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
- Matthias Krause and Stephan Waack, *Variation ranks of communication matrices and lower bounds
  for depth-two circuits having nearly symmetric gates with unbounded fan-in*, Math. Systems
  Theory 28(6):553–564, 1995.
-/

set_option autoImplicit false

namespace PNP.SmallDepthThresholdHG91Atlas

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.Depth3ThresholdCircuitCore
open PNP.NOFThresholdSimulationCore
open PNP.RazborovWigdersonDepth3ThresholdLB
open PNP.Depth3ThresholdRW93Atlas
open PNP.HG91SmallDepthThresholdCore
open PNP.HG91NOFAndCliqueThresholdLB
open PNP.HG91Depth3ThresholdSeparation
open PNP.NaturalProofsBarrier
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Depth3TC0AndPRFFrontier
open PNP.KrauseWaackVariationRankCore
open PNP.KrauseWaackSymBottomGateCore
open PNP.KrauseWaackExpDepth2LowerBounds
open PNP.VariationRankDepth2ThresholdAtlas
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.RossmanThresholdGraphPatternCore
open PNP.RossmanAverageCaseKCliqueMonotoneLB
open PNP.STConnMonotoneKWGameCore

/-! ## Section 1: Published Bridges (HG91 vs. RW93 and `TC⁰` Natural-Proofs Frontier) -/

/-- **Bridge 1 (`hg91_vs_rw93_fanin_tradeoff`):** Explicit side-by-side contrast between
Håstad–Goldmann (1991) and Razborov–Wigderson (1993) on depth-3 `MAJ ∘ SYM ∘ AND` / `ARB` circuits:
1. **HG91 fixed/small bottom fan-in `k - 1`:** strongly exponential `2 ^ (n / (k * 4 ^ k))` on
   `GIP_{n, k}` (`k ≥ 2`) and `parityKClique` (`k ≥ 3`), and `2 ^ (2 ^ m)` at growing `k = m + 1`
   with `n = 2 ^ (4 * m)` (`m ≥ 5`), versus linear `n + 1` size at bottom fan-in `k`.
2. **RW93 unbounded bottom fan-in:** quasipolynomial `2 ^ (4 * m * (m + 1))` and
   `2 ^ (Nat.log 2 (rwInputLen m) ^ 2 / 43)` (`N ^ Ω(log N)`) for every unbounded-fan-in
   `MAJ ∘ SYM ∘ AND` circuit computing `rwFn (m + 1) (2 ^ (4 * m)) (2 ^ (8 * m))` (`m ≥ 5`). -/
theorem hg91_vs_rw93_fanin_tradeoff :
    (∀ {m n : Nat}, 1 ≤ m → 4 * (m + 2) * 4 ^ m ≤ n →
      ∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin n),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
          2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size) ∧
    (∀ {m : Nat}, 5 ≤ m →
      ((gipSymCircuit (m + 1) (2 ^ (4 * m))).size = 2 ^ (4 * m) + 1 ∧
        ∀ y, (gipSymCircuit (m + 1) (2 ^ (4 * m))).eval (nofAssign y) =
          gip (m + 1) (2 ^ (4 * m)) y) ∧
      (∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin (2 ^ (4 * m))),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        (∀ y, C.eval (nofAssign y) = gip (m + 1) (2 ^ (4 * m)) y) →
          2 ^ (2 ^ m) ≤ C.size)) ∧
    (∀ {m n : Nat}, 2 ≤ m → 4 * (m + 2) * 4 ^ m ≤ n →
      ∀ C : HG91Depth3Circuit (UndirEdge ((m + 1) * n)),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        C.Computes (parityKClique ((m + 1) * n) (m + 1)) →
          2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size) ∧
    (∀ m : Nat, 5 ≤ m →
      ∀ C : Depth3Circuit (Fin (m + 1) × Fin (2 ^ (4 * m)) × Fin (2 ^ (8 * m))),
        C.IsMajTop → 0 ≤ C.θ → C.θ ≤ C.s + 1 →
        C.Computes (rwFn (m + 1) (2 ^ (4 * m)) (2 ^ (8 * m))) →
          2 ^ (4 * m * (m + 1)) ≤ C.size ∧ 2 ^ (Nat.log 2 (rwInputLen m) ^ 2 / 43) ≤ C.size) :=
  ⟨fun hm hn C hmaj hfan hC => hg91_thm1_gip_exp_lb hm hn C hmaj hfan hC,
   fun hm =>
     let h := hg91_thm3_superconstant_fanin_separation hm
     ⟨⟨h.1.2.1, h.1.2.2⟩, h.2⟩,
   fun hm hn C hmaj hfan hC => hg91_thm2_parityKClique_exp_lb hm hn C hmaj hfan hC,
   depth3_threshold_rw93_grand_atlas.rwQuasipolyLB⟩

/-- **Bridge 2 (`hg91_tc0_natural_proofs_frontier_bridge`):** Connects HG91's depth-1/2/3 threshold
separations directly to the published `TC⁰` natural-proofs barrier and variation-rank depth-2
frontier:
1. `IP_2` separates unit-weight depth-3 `TC⁰` (`O(n)` gates) from depth-2 unbounded-fan-in
   `MAJ ∘ AND`, `MAJ ∘ SYM ∘ ARB_1`, bounded-weight `MAJ ∘ LTF`, and arbitrary-real-weight
   `THR ∘ SYM` (`hg91_thm4_ip2_depth2_vs_depth3_sep`, `ip2_depth2_arbitrary_vs_bounded_weight_tc0`).
2. `Depth3 TC⁰ ⊄ Depth2 PolyWeight TC⁰` (`depth3_tc0_separates_from_depth2_polyweight_tc0`).
3. `highDiscrepancyProp` is dense, useful against depth-2 `MAJ ∘ LTF` and bit-size `m + m / 4`
   circuits, yet satisfied by the `O(n)`-size depth-3 unit-weight `TC⁰` circuit for `IP_2`
   (`discrepancy_razborov_rudich_barrier`).
4. `PARITY_n` separates depth-1 arbitrary-weight `THR` from depth-2 linear-gate `MAJ ∘ MAJ`
   (`hg91_thm4_depth1_vs_depth2_parity`). -/
theorem hg91_tc0_natural_proofs_frontier_bridge :
    (∀ n : Nat,
      (∀ C : Depth2ThrAndCircuit (Fin 2 × Fin n), C.IsNormalizedMajTop →
        (∀ y, C.eval (nofAssign y) = gip 2 n y) → 2 ^ (n / 2) ≤ 4 * C.s + 1) ∧
      (48 ≤ n → ∀ C : HG91Depth3Circuit (Fin 2 × Fin n), C.IsNormalizedMajTop → C.BottomFaninLe 1 →
        (∀ y, C.eval (nofAssign y) = gip 2 n y) → 2 ^ (n / 32) ≤ C.size) ∧
      ((ip2TC0Depth3Circuit (2 * n)).WellFormed ∧ (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
        (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
        (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
        highDiscrepancyProp (2 * n) (ip2Table n) = true)) ∧
    (∀ {n B : Nat} (C : Depth2THRSymCircuit n n),
      (∀ j, (C.gates j).boundA ≤ B) →
      C.eval = ip2Mat n →
        2 ^ (n / 2) ≤ C.size * (B + 1) + 1) ∧
    (InDepth3TC0 (keyedDepth3TC0Family []) ∧
      ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family [])) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      LargeDensity highDiscrepancyProp (fun _ => 2) ∧
      UsefulAgainstBitSize highDiscrepancyProp (fun m => m + m / 4) ∧
      (∀ (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop),
        (∀ D, IsEasy D → ¬ ∃ n₀, ∀ n ≥ n₀,
          DistinguishesPRFWithInvAdvantage F D (fun _ => 2) n) →
        UsefulAgainstBitSize highDiscrepancyProp S →
          ¬ IsEasy highDiscrepancyProp)) ∧
    (∀ {n : Nat}, 2 ≤ n →
      (∀ C : PNP.ThresholdGateRestrictionCore.Circuit n, C.depth ≤ 1 →
        ¬ ∀ x, C.eval x = PNP.ThresholdGateRestrictionCore.parity x) ∧
      (∃ C : PNP.ThresholdGateRestrictionCore.Circuit n,
        C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
        ∀ x, C.eval x = PNP.ThresholdGateRestrictionCore.parity x)) := by
  have hvar := ip2_depth2_arbitrary_vs_bounded_weight_tc0
  have hd3 := depth3_tc0_separates_from_depth2_polyweight_tc0
  refine ⟨fun n => ?_, fun C hB he => hvar.2.1 C hB he, ⟨hd3.1, hd3.2.2.1⟩, fun S hS => ?_,
    fun hn => hg91_thm4_depth1_vs_depth2_parity hn⟩
  · have h4 := hg91_thm4_ip2_depth2_vs_depth3_sep n
    exact ⟨h4.1, h4.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1,
      h4.2.2.2.2.2.2.2.2.1, ip2_satisfies_highDiscrepancyProp n⟩
  · have hbar := discrepancy_razborov_rudich_barrier S hS
    exact ⟨hbar.1, hbar.2.1, hbar.2.2.2.2.2.1⟩

/-! ## Section 2: Unified Håstad–Goldmann (1991) Grand Atlas -/

/-- The unified theorem package of the Håstad–Goldmann (1991) small-depth threshold-circuit
formalization together with all published bridges (`Depth3ThresholdRW93Atlas`,
`ThresholdGateRestrictionCore`, `ThresholdAndNaturalProofsFrontier`, `Depth3TC0AndPRFFrontier`,
and `VariationRankDepth2ThresholdAtlas`). Every field is a closed theorem. -/
structure SmallDepthThresholdHG91AtlasPackage : Prop where
  -- Pillar 0a: HG91 Lemma 2 (sub-fan-in `ARB_{k-1}` cylinder elimination & `SYM ∘ ARB_{k-1}` NOF).
  coreSmallFaninCylinder :
    (∀ {m n : Nat} (g : SmallGate (Fin (m + 1) × Fin n)), g.fanin ≤ m →
      ∃ j : Fin (m + 1),
        BlindTo (X := fun _ => Fin n → Bool) j (fun y => g.eval (nofAssign y)) ∧
        IsCylinder (m + 1) (fun _ => Fin n → Bool) j (fun y => g.eval (nofAssign y) = true)) ∧
    (∀ {m n b : Nat} (g : HG91MidGate (Fin (m + 1) × Fin n)),
      g.BottomFaninLe m → g.fanin < 2 ^ b →
      ∃ π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool,
        π.cost ≤ (m + 1) * b ∧ ∀ y, π.eval y = g.eval (nofAssign y))
  -- Pillar 0b: Arbitrary-real-weight `THR ∘ ARB_{k-1}` impossibility & unbounded `THR/MAJ ∘ AND` LB.
  coreRealWeightAndUnboundedAnd :
    (∀ {m n : Nat}, m + 1 ≤ n → ∀ C : RealThrSmallCircuit (Fin (m + 1) × Fin n) m,
      ¬ C.toRealThr.Computes (fun a => gip (m + 1) n (fun j r => a (j, r)))) ∧
    (∀ {d n : Nat}, d < n → ∀ C : RealThrSmallCircuit (Fin n) d,
      ¬ C.toRealThr.Computes (fun a => xorFinset Finset.univ a)) ∧
    (∀ {m n : Nat}, 1 ≤ m → ∀ C : Depth2ThrAndCircuit (Fin (m + 1) × Fin n),
      (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
        2 ^ (n / 2 ^ m) ≤ C.topWeight ^ (2 ^ m)) ∧
    (∀ {n : Nat} (C : Depth2ThrAndCircuit (Fin 2 × Fin n)),
      (∀ y, C.eval (nofAssign y) = gip 2 n y) →
        2 ^ n ≤ C.topWeight ^ 2 ∧ 2 ^ (n / 2) ≤ C.topWeight)
  -- Pillar 1 (HG91 Theorem 1): Strongly exponential `GIP_{n, k}` & growing-`k` `MAJ ∘ SYM ∘ ARB_{k-1}` LB.
  thm1GipStronglyExpLB :
    (∀ {m n : Nat}, 1 ≤ m → 4 * (m + 2) * 4 ^ m ≤ n →
      ∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin n),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
          2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size) ∧
    (∀ {r m : Nat}, 3 ≤ r → 5 ≤ m →
      ∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin (2 ^ (r * m))),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        (∀ y, C.eval (nofAssign y) = gip (m + 1) (2 ^ (r * m)) y) →
          2 ^ (2 ^ ((r - 3) * m)) ≤ C.size)
  -- Pillar 2 (HG91 Theorem 3): `k`-Clique-Parity, triangle parity, upper bound, and `k`-partite hypergraph parity.
  thm2ParityCliqueAndHypergraphLB :
    (∀ {m n : Nat}, 2 ≤ m → 4 * (m + 2) * 4 ^ m ≤ n →
      ∀ C : HG91Depth3Circuit (UndirEdge ((m + 1) * n)),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        C.Computes (parityKClique ((m + 1) * n) (m + 1)) →
          2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size) ∧
    (∀ {n : Nat}, 256 ≤ n →
      ∀ C : HG91Depth3Circuit (UndirEdge (3 * n)),
        C.IsNormalizedMajTop → C.BottomFaninLe 2 →
        C.Computes (parityKClique (3 * n) 3) → 2 ^ (n / 192) ≤ C.size) ∧
    (∀ N k : Nat, ∃ C : Depth3Circuit (UndirEdge N),
      C.BottomFaninLe (k.choose 2) ∧ C.IsMajTop ∧ 0 ≤ C.θ ∧ C.θ ≤ C.s + 1 ∧
      C.size = N.choose k + 1 ∧ C.Computes (parityKClique N k)) ∧
    (∀ {m n : Nat}, 1 ≤ m → 4 * (m + 2) * 4 ^ m ≤ n →
      ∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin n),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        C.Computes (parityKPartiteHypergraph (matchingHypergraph (m + 1) n)) →
          2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size)
  -- Pillar 3: Sharp fan-in `k` vs. `k - 1` hierarchy (`MAJ ∘ SYM ∘ ARB_{k-1} ⊊ MAJ ∘ SYM ∘ AND_k`).
  thm3SharpFaninHierarchy :
    (∀ {m : Nat}, 1 ≤ m → ∀ A d : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ((gipSymCircuit (m + 1) n).BottomFaninLe (m + 1) ∧
        (gipSymCircuit (m + 1) n).IsMajTop ∧
        (gipSymCircuit (m + 1) n).size = n + 1 ∧
        ∀ y, (gipSymCircuit (m + 1) n).eval (nofAssign y) = gip (m + 1) n y) ∧
      ∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin n),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
          A * ((m + 1) * n + 2) ^ d < C.size) ∧
    (∀ {m : Nat}, 5 ≤ m →
      ((gipSymCircuit (m + 1) (2 ^ (4 * m))).BottomFaninLe (m + 1) ∧
        (gipSymCircuit (m + 1) (2 ^ (4 * m))).size = 2 ^ (4 * m) + 1 ∧
        ∀ y, (gipSymCircuit (m + 1) (2 ^ (4 * m))).eval (nofAssign y) =
          gip (m + 1) (2 ^ (4 * m)) y) ∧
      (∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin (2 ^ (4 * m))),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        (∀ y, C.eval (nofAssign y) = gip (m + 1) (2 ^ (4 * m)) y) →
          2 ^ (2 ^ m) ≤ C.size))
  -- Pillar 4: Depth-1, depth-2, and depth-3 threshold separations (`IP_2`, `GIP_3`, `CMP_n`, `PARITY_n`).
  thm4DepthSeparations :
    (∀ n : Nat,
      (∀ C : Depth2ThrAndCircuit (Fin 2 × Fin n), C.IsNormalizedMajTop →
        (∀ y, C.eval (nofAssign y) = gip 2 n y) → 2 ^ (n / 2) ≤ 4 * C.s + 1) ∧
      (48 ≤ n → ∀ C : HG91Depth3Circuit (Fin 2 × Fin n), C.IsNormalizedMajTop → C.BottomFaninLe 1 →
        (∀ y, C.eval (nofAssign y) = gip 2 n y) → 2 ^ (n / 32) ≤ C.size) ∧
      (∀ (W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n,
          ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
          2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      ((ip2TC0Depth3Circuit (2 * n)).WellFormed ∧ (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
        (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
        (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
        ∀ z : ThresholdAndNaturalProofsFrontier.Word, z.length = 2 * n →
          (ip2TC0Depth3Circuit (2 * n)).eval z = ip2Word z)) ∧
    (∀ n : Nat,
      (∀ x y : Fin n → Bool, (cmpSingleThrGate n).eval (pairBits x y) = cmpFn n x y) ∧
      (∀ g : LTFGate (2 * n), (∀ x y, g.eval (pairBits x y) = cmpFn n x y) →
        2 ^ n - 1 ≤ g.weightSum) ∧
      (1 ≤ n → ∀ {s : Nat} (ands : Fin s → AndGate (Fin 2 × Fin n)),
        (∀ x y, (∃ j, (ands j).eval (nofAssign fun p => if p.val = 0 then x else y) = true) ↔
          cmpFn n x y = true) → 2 ^ (n - 1) ≤ s) ∧
      ((cmpDepth3Circuit n).IsNormalizedMajTop ∧ (cmpDepth3Circuit n).IsMajMajArb ∧
        (cmpDepth3Circuit n).BottomFaninLe 2 ∧ (cmpDepth3Circuit n).size ≤ (n + 1) ^ 2 ∧
        ∀ x y, (cmpDepth3Circuit n).eval (nofAssign fun p => if p.val = 0 then x else y) =
          cmpFn n x y)) ∧
    (∀ {n : Nat}, 2 ≤ n →
      (∀ C : PNP.ThresholdGateRestrictionCore.Circuit n, C.depth ≤ 1 →
        ¬ ∀ x, C.eval x = PNP.ThresholdGateRestrictionCore.parity x) ∧
      (∃ C : PNP.ThresholdGateRestrictionCore.Circuit n,
        C.depth ≤ 2 ∧ C.size = n + 1 ∧ C.wires = n * n + n ∧
        ∀ x, C.eval x = PNP.ThresholdGateRestrictionCore.parity x))
  -- Pillar 5a/5b: Arbitrary-real-weight monotone `THR^+ ∘ AND` exponential LBs (`k`-Clique & `layeredSTConn`).
  thm5MonotoneRealWeightDepth2LB :
    (∀ {n k : Nat}, 2 ≤ k → 3 * k ≤ n → ∀ C : RealMonoThrAndCircuit (UndirEdge n),
      (∀ S : Finset (Fin n), S.card = k → C.θ ≤ C.linForm (cliqueGraph S)) →
      (∀ col : Fin n → Fin (k - 1), C.linForm (coloringUGraph col) < C.θ) →
        n.choose (3 * k) ≤ C.s * (n - k).choose (2 * k) ∧ (n / (3 * k)) ^ k ≤ C.s) ∧
    (∀ {k : Nat}, 2 ≤ k → ∀ C : RealMonoThrAndCircuit (UndirEdge (6 * k)),
      (∀ S : Finset (Fin (6 * k)), S.card = k → C.θ ≤ C.linForm (cliqueGraph S)) →
      (∀ col : Fin (6 * k) → Fin (k - 1), C.linForm (coloringUGraph col) < C.θ) →
        2 ^ k ≤ C.s) ∧
    (∀ {L : Nat} (hL : 2 ≤ L) (C : RealMonoThrAndCircuit (Fin (layeredNumVars L (2 * L)))),
      (∀ z : Assignment (layeredNumVars L (2 * L)),
        layeredSTConn L (2 * L) hL (by omega) z = true → C.θ ≤ C.linForm z) →
      (∀ z : Assignment (layeredNumVars L (2 * L)),
        layeredSTConn L (2 * L) hL (by omega) z = false → C.linForm z < C.θ) →
        2 ^ (L - 1) ≤ C.s)
  -- Pillar 5c: Monotone depth-3 `MAJ^+ ∘ MAJ^+ ∘ AND` / `MAJ^+ ∘ OR ∘ AND` `k`-Clique LBs.
  thm5MonotoneDepth3CliqueLB :
    (∀ {n : Nat} (C : MonoDepth3Circuit (Fin n)),
      ∃ M : MonotoneCircuit n, M.WellFormed ∧ M.size ≤ monoDepth3CompiledSize C ∧
        ∀ z : Assignment n, M.eval z = C.eval z) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ C : MonoDepth3Circuit (Fin (n * n)),
      (∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → C.eval (cliqueAssign S) = true) →
      (∀ col : Fin n → Fin (t ^ 2), C.eval (coloringAssign col) = false) →
        2 ^ t ≤ monoDepth3CompiledSize C) ∧
    (∀ A d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ k : Nat, k ≤ n ∧
      ∀ C : MonoDepth3Circuit (Fin (n * n)),
        (∀ S : Finset (Fin n), S.card = k → C.eval (cliqueAssign S) = true) →
        (∀ col : Fin n → Fin (k - 1), C.eval (coloringAssign col) = false) →
          A * n ^ d < monoDepth3CompiledSize C) ∧
    (∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      ∀ {c₀ p ε : ℝ}, 0 < c₀ → 0 < p → p ≤ 1 / 2 → 0 < ε →
        p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
        ∀ C : MonoDepth3Circuit (Fin (n * n)),
          ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) →
          (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false) →
            (n : ℝ) ^ ((k : ℝ) / 4) < (monoDepth3CompiledSize C : ℝ) ∧
            ∃ U : MonotoneCircuit (n * n), U.WellFormed ∧
              (∀ G : UGraph n, U.eval (graphToAssign G) = kCliqueBool n k G) ∧
              U.size ≤ (k.choose 2 + 1) * n.choose k)
  -- Published bridge: Razborov–Wigderson (1993) depth-3 unbounded-fan-in atlas.
  rw93AtlasBridge : Depth3ThresholdRW93AtlasPackage
  -- Published bridge: `TC⁰` depth-2 vs. depth-3, variation-rank `THR ∘ SYM`, and natural proofs.
  tc0NaturalProofsBridge :
    (InDepth3TC0 (keyedDepth3TC0Family []) ∧
      ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family [])) ∧
    (∀ {n B : Nat} (C : Depth2THRSymCircuit n n),
      (∀ j, (C.gates j).boundA ≤ B) →
      C.eval = ip2Mat n →
        2 ^ (n / 2) ≤ C.size * (B + 1) + 1) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      LargeDensity highDiscrepancyProp (fun _ => 2) ∧
      UsefulAgainstBitSize highDiscrepancyProp (fun m => m + m / 4) ∧
      (∀ (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop),
        (∀ D, IsEasy D → ¬ ∃ n₀, ∀ n ≥ n₀,
          DistinguishesPRFWithInvAdvantage F D (fun _ => 2) n) →
        UsefulAgainstBitSize highDiscrepancyProp S →
          ¬ IsEasy highDiscrepancyProp))

/-- **Grand Atlas (`small_depth_threshold_hg91_grand_atlas`):** All fields of
`SmallDepthThresholdHG91AtlasPackage` hold unconditionally from the standard Lean axioms. -/
theorem small_depth_threshold_hg91_grand_atlas : SmallDepthThresholdHG91AtlasPackage where
  coreSmallFaninCylinder :=
    ⟨fun g hfan => smallGate_blindTo_and_cylinder g hfan,
     fun g hfan hb => hg91_midGate_nof_protocol g hfan hb⟩
  coreRealWeightAndUnboundedAnd :=
    ⟨fun hkn C hC => real_thr_arb_small_cannot_compute_gip hkn C hC,
     fun hdn C hC => real_thr_arb_cannot_compute_parity hdn C hC,
     fun hm C hC => thr_and_unbounded_gip_lb hm C hC,
     fun C hC => thr_and_unbounded_ip2_lb C hC⟩
  thm1GipStronglyExpLB :=
    ⟨fun hm hn C hmaj hfan hC => hg91_thm1_gip_exp_lb hm hn C hmaj hfan hC,
     fun hr hm C hmaj hfan hC => hg91_thm1_growing_k_exp_lb hr hm C hmaj hfan hC⟩
  thm2ParityCliqueAndHypergraphLB :=
    ⟨fun hm hn C hmaj hfan hC => hg91_thm2_parityKClique_exp_lb hm hn C hmaj hfan hC,
     fun hn C hmaj hfan hC => hg91_parityTriangles_exp_lb hn C hmaj hfan hC,
     fun N k => parityKClique_upper_bound N k,
     fun hm hn C hmaj hfan hC => hg91_thm2_kPartiteHypergraph_exp_lb hm hn C hmaj hfan hC⟩
  thm3SharpFaninHierarchy :=
    ⟨fun hm A d => hg91_thm3_bottom_fanin_strict_hierarchy hm A d,
     fun hm => hg91_thm3_superconstant_fanin_separation hm⟩
  thm4DepthSeparations :=
    ⟨fun n =>
       let h := hg91_thm4_ip2_depth2_vs_depth3_sep n
       ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩,
     fun n =>
       ⟨cmpFn_single_thr_ub n, cmpFn_single_ltf_exp_weight_lb n,
        fun hn {_} ands hcomp => cmpFn_dnf_exp_lb hn ands hcomp, cmpFn_depth3_maj_maj_arb2_ub n⟩,
     fun hn => hg91_thm4_depth1_vs_depth2_parity hn⟩
  thm5MonotoneRealWeightDepth2LB :=
    ⟨fun hk hnk C hpos hneg => real_mono_thr_and_kclique_lb hk hnk C hpos hneg,
     fun hk C hpos hneg => real_mono_thr_and_kclique_exp_lb hk C hpos hneg,
     fun hL C hpos hneg => real_mono_thr_and_layeredSTConn_exp_lb hL C hpos hneg⟩
  thm5MonotoneDepth3CliqueLB :=
    ⟨fun C => monoDepth3ToCircuit_spec C,
     fun ht hn C hpos hneg => hg91_thm5_mono_depth3_clique_exp_lb ht hn C hpos hneg,
     fun A d => hg91_thm5_mono_depth3_clique_superpoly A d,
     fun {_ _} hk hn2k {_ _ _} hc₀ hp0 hp_half hε hpeq hn_thresh C hacc hrej =>
       hg91_thm5_mono_depth3_const_k_clique_lb hk hn2k hc₀ hp0 hp_half hε hpeq hn_thresh C
         hacc hrej⟩
  rw93AtlasBridge := depth3_threshold_rw93_grand_atlas
  tc0NaturalProofsBridge :=
    ⟨hg91_tc0_natural_proofs_frontier_bridge.2.2.1,
     hg91_tc0_natural_proofs_frontier_bridge.2.1,
     hg91_tc0_natural_proofs_frontier_bridge.2.2.2.1⟩

end PNP.SmallDepthThresholdHG91Atlas

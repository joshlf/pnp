/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CFL83BehrendCornerFreeColoringCore
import PNP.CFL83ExactlyNBehrendProtocol
import PNP.ExactlyNRandomizedEqualityCore
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.HG91NOFAndCliqueThresholdLB
import PNP.SherstovDirectionalDerivNOFDisjCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Atlas: `Exactly-N`, Corners, and Non-Discrepancy NOF Lower Bounds

This atlas packages the three-party number-on-the-forehead (NOF) analysis of `Exactly-N`
developed in `PNP.CFL83BehrendCornerFreeColoringCore`, `PNP.CFL83ExactlyNBehrendProtocol`, and
`PNP.ExactlyNRandomizedEqualityCore`, and relates it to the discrepancy-based NOF lower bounds
already in the repository.

1. **Chandra–Furst–Lipton bounds and separation (`cfl83_exactlyN_separation_bridge`).**
   `ω(1) ≤ D(Exactly-N) ≤ 4 * ⌊√(log₂ (N + 1))⌋ + 11` from corner-free colorings (corners
   theorem below, Behrend spheres above), against `R^pub_{1/3}(Exactly-N) ≤ 5`, together with
   the exact corner chromatic numbers `1, 2, 2, 2, 3, 3` of the `m × m` grids, `m ≤ 6`.

2. **Contrast with discrepancy methods (`discrepancy_contrast_bridge`).** The
   Babai–Nisan–Szegedy / Beame–Pitassi–Segerlind discrepancy inequality
   (`nof_comm_lb_of_discrepancy`), the generalized inner product bounds (`gip_nof_comm_lb`,
   `hg91_thm1_gip_exp_lb`), and Sherstov's randomized Disjointness bound
   (`sherstov16_rand_disj_nof_lb_fourthRoot`) all bound randomized or distributional
   complexity. `Exactly-N` has constant randomized complexity, and uniform discrepancy certifies
   at most one bit for it (`uniform_discrepancy_certifies_at_most_one_bit`), so its `ω(1)`
   deterministic lower bound is necessarily non-discrepancy: it comes from the additive
   combinatorics of corners. This is the kind of argument that matters for the NOF approach to
   `ACC⁰`, where discrepancy-style bounds stop at `O(log n)` players.

3. **Natural-proofs compatibility (`exactlyN_natural_proofs_compatibility`).** The
   Razborov–Rudich barrier and the anti-large `firstHardTable` escape route, stated alongside
   the explicit three-player and uniform-discrepancy scope guards.

4. **Synthesis.** `exactlyN_nof_core_synthesis` is the Peano-free core;
   `exactlyN_grand_barrier_bridge` and the capstone `exactlyN_non_discrepancy_nof_atlas` are the
   only declarations that assume `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

**Scope boundary.** All `Exactly-N` results concern exactly three players. The `k ≥ 4` analogue
of the corners lower bound needs the multidimensional Szemerédi theorem, and NOF lower bounds for
`ω(log n)` players, which would give `ACC⁰` lower bounds, remain open. No uniform-measure
discrepancy ceiling for `Exactly-N` is claimed; a genuine discrepancy argument would require a
non-uniform measure and Yao's minimax principle.

## References

- Ashok K. Chandra, Merrick L. Furst, and Richard J. Lipton, *Multi-party protocols*,
  STOC 1983, pp. 94–99, `doi:10.1145/800061.808737`.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. Syst. Sci. 45(2):204–232, 1992,
  `doi:10.1016/0022-0000(92)90047-M`.
- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991, `doi:10.1007/BF01272517`.
- Alexander A. Sherstov, *The multiparty communication complexity of set disjointness*,
  SIAM J. Comput. 45(4):1450–1489, 2016, `doi:10.1137/120891587`.
- Zander Kelley, Shachar Lovett, and Raghu Meka, *Explicit separations between randomized and
  deterministic number-on-forehead communication*, STOC 2024, `doi:10.1145/3618260.3649721`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`Communication/NOF/ExactlyN.lean`), which proves the corners-based lower bound only.
-/

namespace PNP.ExactlyNNonDiscrepancyNOFAtlas

open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.HG91SmallDepthThresholdCore
open PNP.Depth3ThresholdCircuitCore (nofAssign)
open PNP.HG91NOFAndCliqueThresholdLB
open PNP.SherstovDirectionalDerivNOFDisjCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open PNP.CFL83BehrendCornerFreeColoringCore
open PNP.CFL83ExactlyNBehrendProtocol
open PNP.ExactlyNRandomizedEqualityCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Chandra–Furst–Lipton Bounds and the Randomized Separation -/

/-- **Bridge 1 (`cfl83_exactlyN_separation_bridge`).** For three players:
`D(Exactly-N) ≤ 4 * ⌊√(log₂ (N + 1))⌋ + 11`, `D(Exactly-N)` is unbounded, `D` is sandwiched by
the corner chromatic number of the triangle, `R^pub_{1/3}(Exactly-N) ≤ 5`, and the corner
chromatic numbers of the `m × m` grids for `m = 1, …, 6` are `1, 2, 2, 2, 3, 3`. -/
theorem cfl83_exactlyN_separation_bridge :
    (∀ N, detCCExactlyN N ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11) ∧
    (∀ c, ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N) ∧
    (∀ N, Nat.log 2 (triCornerChromatic N) ≤ detCCExactlyN N ∧
      detCCExactlyN N ≤ Nat.clog 2 (triCornerChromatic N) + 3) ∧
    (∀ N, randCCExactlyN N (1 / 3) ≤ 5) ∧
    (∃ N₀, ∀ N ≥ N₀, randCCExactlyN N (1 / 3) < detCCExactlyN N) ∧
    (cornerChromatic 1 = 1 ∧ cornerChromatic 2 = 2 ∧ cornerChromatic 3 = 2 ∧
      cornerChromatic 4 = 2 ∧ cornerChromatic 5 = 3 ∧ cornerChromatic 6 = 3) :=
  ⟨detCCExactlyN_le_behrend, detCCExactlyN_unbounded, detCCExactlyN_chromatic_sandwich,
    randCCExactlyN_le_five, deterministic_vs_randomized_separation.2.2.2,
    cornerChromatic_small_values.1⟩

/-- Any protocol computing `Exactly-N` induces a corner-free coloring of the triangle with at most
`2 ^ cost` colors, and conversely any corner-free coloring with at most `2 ^ B` colors yields a
protocol of cost `B + 3`. -/
theorem cfl83_coloring_protocol_correspondence (N : ℕ) :
    (∀ π : NOFProtocol 3 (ExactlyNX N) Bool, ComputesExactlyN N π →
      triCornerChromatic N ≤ 2 ^ π.cost) ∧
    (∀ (B : ℕ) (col : ℕ × ℕ → ℕ), IsCornerFreeColoring (triangle N) (2 ^ B) col →
      ∃ π : NOFProtocol 3 (ExactlyNX N) Bool, ComputesExactlyN N π ∧ π.cost ≤ B + 3) :=
  ⟨fun _ hπ => triCornerChromatic_le_of_protocol hπ,
    fun B col hcol => ⟨cflProtocol N B col, cflProtocol_correct hcol, cflProtocol_cost_le N B col⟩⟩

/-! ## Section 2: Contrast with Discrepancy-Based NOF Lower Bounds -/

/-- **Bridge 2 (`discrepancy_contrast_bridge`).**
1. The discrepancy inequality `|domain| ≤ 2 ^ cost * D` for any `D`-discrepancy function;
2. the generalized inner product lower bound `n < 4 ^ m * (cost + 1)`;
3. the Håstad–Goldmann depth-3 threshold circuit lower bound for generalized inner product;
4. Sherstov's three-party randomized Disjointness bound `t ≤ R` once `N ≥ 9 * 10 ^ 18 * t ^ 4`;
5. for `Exactly-N` (`N ≥ 3`), every uniform discrepancy bound already satisfies the discrepancy
   inequality at one bit, while a 5-bit public-coin protocol with error `1 / 4` exists.
Items 1–4 bound randomized or distributional complexity, so none of them can certify more than
five bits for `Exactly-N`; its `ω(1)` deterministic bound is non-discrepancy. -/
theorem discrepancy_contrast_bridge :
    (∀ {k : ℕ} {X : Fin k → Type} [∀ j, Fintype (X j)] {f : NOFDomain k X → Bool} {D : ℕ},
      HasCylDiscBound f D → ∀ π : NOFProtocol k X Bool, (∀ x, π.eval x = f x) →
        Fintype.card (NOFDomain k X) ≤ 2 ^ π.cost * D) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ (n : ℕ) (π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool),
      (∀ x, π.eval x = gip (m + 1) n x) → n < 4 ^ m * (π.cost + 1)) ∧
    (∀ {m n : ℕ}, 1 ≤ m → 4 * (m + 2) * 4 ^ m ≤ n →
      ∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin n), C.IsNormalizedMajTop → C.BottomFaninLe m →
        (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
          2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size) ∧
    (∀ {t N : ℕ}, 10 ^ 18 * t ^ 4 * (2 ^ (0 + 1) - 1) ^ 2 ≤ N →
      ∀ R : RandNOFProtocol (0 + 2) (fun _ => Fin N → Bool) Bool,
        (∀ y, R.errProb (disj (0 + 2) N) y ≤ 1 / 3) → t ≤ R.cost) ∧
    (∀ {N D : ℕ}, 3 ≤ N → HasCylDiscBound (exactlyN N) D →
      Fintype.card (NOFDomain 3 (ExactlyNX N)) ≤ 2 ^ 1 * D) ∧
    (∀ N, randCCExactlyN N (1 / 4) ≤ 5) :=
  ⟨fun hdisc π hcomp => nof_comm_lb_of_discrepancy hdisc π hcomp,
    fun hm n π hcomp => gip_nof_comm_lb hm n π hcomp,
    fun hm hn C hmaj hfan hC => hg91_thm1_gip_exp_lb hm hn C hmaj hfan hC,
    fun hN R herr => sherstov16_rand_disj_nof_lb_fourthRoot hN R herr,
    fun hN h => uniform_discrepancy_certifies_at_most_one_bit hN h,
    randCCExactlyN_le_five_quarter⟩

/-- **Randomized lower bounds cannot reach `Exactly-N`.** Any lower-bound statement of the form
"every public-coin protocol with error `≤ 1 / 3` costs at least `L`" for `Exactly-N` forces
`L ≤ 5`, whereas the deterministic complexity exceeds every constant. -/
theorem randomized_lower_bounds_capped (N L : ℕ)
    (hL : ∀ R : RandNOFProtocol 3 (ExactlyNX N) Bool,
      (∀ x, R.errProb (exactlyN N) x ≤ 1 / 3) → L ≤ R.cost) :
    L ≤ 5 := by
  have h := hL (randExactlyN N 2) (fun x => by
    have := randExactlyN_errProb_le N 2 x
    have h4 : ((1 : ℝ) / 2) ^ 2 ≤ 1 / 3 := by norm_num
    linarith)
  simpa [randExactlyN_cost] using h

/-! ## Section 3: Natural-Proofs Compatibility and Scope Guards -/

/-- **Bridge 3 (`exactlyN_natural_proofs_compatibility`).** The Razborov–Rudich barrier and the
anti-large `firstHardTable` escape route, together with the explicit scope guards of this atlas:
three players, and no uniform-discrepancy ceiling (every uniform discrepancy bound for
`Exactly-N` is within `2 * (N + 1) ^ 2` of the trivial bound). -/
theorem exactlyN_natural_proofs_compatibility :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    (exactlyNPlayers = 3) ∧
    (∀ {N D : ℕ}, HasCylDiscBound (exactlyN N) D → (N + 1) ^ 3 ≤ D + 2 * (N + 1) ^ 2) :=
  ⟨razborov_rudich_natural_proofs_barrier,
    fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩,
    exactlyN_three_player_scope.1,
    fun h => hasCylDiscBound_exactlyN_large h⟩

/-! ## Section 4: Synthesis -/

/-- **Peano-free core synthesis (`exactlyN_nof_core_synthesis`).** The Chandra–Furst–Lipton
bounds, the deterministic-versus-randomized separation, the coloring–protocol correspondence,
the uniform-discrepancy guard, and the constructive Karp–Lipton separation of
`PNP.GrandBarrierSynthesis`, with no consistency assumption. -/
theorem exactlyN_nof_core_synthesis :
    (∀ N, detCCExactlyN N ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11) ∧
    (∀ c, ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N) ∧
    (∀ N, randCCExactlyN N (1 / 3) ≤ 5) ∧
    (∀ m, cornerChromatic m ≤ 2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8)) ∧
    (∀ C, ∃ M, ∀ m ≥ M, C < cornerChromatic m) ∧
    (∀ {N D : ℕ}, 3 ≤ N → HasCylDiscBound (exactlyN N) D →
      Fintype.card (NOFDomain 3 (ExactlyNX N)) ≤ 2 ^ 1 * D) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨detCCExactlyN_le_behrend, detCCExactlyN_unbounded, randCCExactlyN_le_five,
    cornerChromatic_le_behrend, cornerChromatic_unbounded,
    fun hN h => uniform_discrepancy_certifies_at_most_one_bit hN h,
    unconditional_constructive_separations_choice_free.2.1⟩

/-- **Bridge 4 (`exactlyN_grand_barrier_bridge`, Peano-isolated).** Connects the `Exactly-N`
separation to `PNP.GrandBarrierSynthesis`: the `satWord` equivalence and the Peano
unprovability conjunct of `four_barrier_and_escape_route_synthesis`. -/
theorem exactlyN_grand_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ N, randCCExactlyN N (1 / 3) ≤ 5) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨randCCExactlyN_le_five, seven_way_not_inP_satWord_equivalence.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

/-- **Unified capstone (`exactlyN_non_discrepancy_nof_atlas`).** The Peano-free core together
with the grand-barrier bridge; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
appears only here and in `exactlyN_grand_barrier_bridge`.

**Scope boundary:** three players only; no uniform-measure discrepancy ceiling is claimed; `k ≥ 4`
players (multidimensional Szemerédi) and `ω(log n)` players (`ACC⁰`) remain open. -/
theorem exactlyN_non_discrepancy_nof_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ N, detCCExactlyN N ≤ 4 * Nat.sqrt (Nat.log 2 (N + 1)) + 11) ∧
      (∀ c, ∃ N₀, ∀ N ≥ N₀, c < detCCExactlyN N) ∧
      (∀ N, randCCExactlyN N (1 / 3) ≤ 5) ∧
      (∀ m, cornerChromatic m ≤ 2 ^ (4 * Nat.sqrt (Nat.log 2 m) + 8)) ∧
      (∀ C, ∃ M, ∀ m ≥ M, C < cornerChromatic m) ∧
      (∀ {N D : ℕ}, 3 ≤ N → HasCylDiscBound (exactlyN N) D →
        Fintype.card (NOFDomain 3 (ExactlyNX N)) ≤ 2 ^ 1 * D) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) ∧
    (((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨exactlyN_nof_core_synthesis, exactlyN_grand_barrier_bridge.2⟩

end PNP.ExactlyNNonDiscrepancyNOFAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.MSS15RealStabilityFoundation
import PNP.MSS15InterlacingRamanujanCore
import PNP.MSS15KS2RealStableBarrierCore
import PNP.Cohen16PolyTimeVsMixedDiscCore
import PNP.GrandBarrierSynthesis

/-!
# Interlacing Families, All-Degree Bipartite Ramanujan Graphs, `KS_2`, & Cohen '16 Atlas

This atlas synthesizes the complete clean-room Lean 4 mechanization of interlacing families,
all-degree bipartite Ramanujan graphs, the Marcus–Spielman–Srivastava resolution of Weaver's `KS_2`
Kadison–Singer conjecture via real-stable differential operators, and Cohen '16's deterministic
`P`-time algorithm contrasted with `#P`-hard exact mixed discriminants.

## Architecture (Zero Direct Mathlib Imports)

All mathematical foundations are imported strictly through the local `PNP.*` module hierarchy:
- `PNP.MSS15RealStabilityFoundation`: multivariate real stability, UHP preservation under
  Borcea–Brändén `(1 - ∂_{z_i})` operators, simplex root selection, and pair-shift mixing.
- `PNP.MSS15InterlacingRamanujanCore`: real-rooted interlacing families (`MSS '15a`,
  `doi:10.4007/annals.2015.182.1.7`, `arXiv:1304.4132`; `MSS '15 IV`, `doi:10.1109/focs.2015.87`,
  `arXiv:1505.08010`), Heilmann–Lieb matching polynomial expectation, all-degree bipartite Ramanujan
  `2`-lift towers, `Nilli '91` Alon–Boppana optimality (`doi:10.1016/0012-365x(91)90112-f`),
  Cheeger edge expansion, quadratic finite free additive convolution `⊞_2`, and the
  Brändén–Huh Lorentzian vs. real-stability bridge.
- `PNP.MSS15KS2RealStableBarrierCore`: Pick/Herglotz univariate barrier theory, mixed
  characteristic polynomial barrier induction, `MSS '15b` rank-1 frame partitioning
  (`doi:10.4007/annals.2015.182.1.8`, `arXiv:1306.3969`), and `Weaver '04` paving equivalence
  (`doi:10.1016/s0012-365x(03)00253-x`).
- `PNP.Cohen16PolyTimeVsMixedDiscCore`: `Cohen '16` deterministic `P`-time conditional-expectation
  algorithm (`doi:10.1109/focs.2016.37`, `arXiv:1604.03544`) with scoped `VNC²`/`NC²` determinant
  subroutine (`Berkowitz '84`), `Anari–Oveis Gharan '15` `#P`-hard exact mixed discriminant
  (`doi:10.1109/focs.2015.11`, `arXiv:1412.1143`) via `Valiant '79`, expander proof-complexity
  (`Urquhart '87`, SoS/SA) and random-walk (`AKLLR '79`) bridges, and the Razborov–Rudich natural
  proofs guardrail.
- `PNP.GrandBarrierSynthesis`: isolated strictly to the final Peano-conditional capstone
  (`interlacing_families_and_ramanujan_peano_capstone`); Bridges 1–5 and the unconditional core
  are completely Peano-free.

## Honest Scope & Guardrails

1. **Deterministic `P`-Time vs. `NC²` Scope:** `Cohen '16` constructs bipartite Ramanujan graphs in
   deterministic **`P`-time** via `|E(G)|` adaptive sequential conditional-expectation steps; only
   the inner trivariate determinant evaluation subroutine belongs to `VNC²`/`NC²` (unconditional
   full construction in `NC²` is not claimed).
2. **Natural Proofs Barrier Scope:** Explicit bipartite Ramanujan expanders and `KS_2` interlacing
   families do not circumvent the Razborov–Rudich natural proofs barrier or establish `B_2` circuit
   lower bounds; unrelativized `P vs NP` remains open.
3. **Clean-Room Attribution:** Independent standalone formalization; does not import or derive from
   `LPS1988Ramanujan-Lean` or `cslib-frontier`, which are acknowledged as separate prior work.
-/

set_option autoImplicit false

namespace PNP.InterlacingFamiliesAndRamanujanAtlas

open scoped BigOperators Matrix
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg)
open PNP.HeilmannLiebMatchingsAndHardcoreFPTAS
open PNP.SlySunPhaseCoexistenceHardnessCore (completeBipartiteGraph)
open PNP.BrandenHuhLorentzianCore
open PNP.BerkowitzNC2Determinant
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.IdealProofSystem (InVP)
open PNP.ValiantPermanentAssembly
open PNP.ValiantPermanentSelfReduce (ThreeCNF satCount3)
open PNP.Urquhart87ExpanderTseitinCore
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.SheraliAdamsCore (SAProof)
open PNP.SumOfSquaresCoreAndDuality (SoSProof)
open PNP.ExpanderSoSLowerBounds
open PNP.AKLLR79GraphRandomWalkCore
open PNP.NaturalProofsBarrier
open PNP.MSS15RealStabilityFoundation
open PNP.MSS15InterlacingRamanujanCore
open PNP.MSS15KS2RealStableBarrierCore
open PNP.Cohen16PolyTimeVsMixedDiscCore

/-! ## Bridge 1 (Peano-Free): Interlacing Families, All-Degree Bipartite Ramanujan Towers, & Nilli '91 -/

/-- **Bridge 1 (`bridge1_interlacing_ramanujan_and_nilli`):**
Unconditionally packages `MSS '15a` bipartite Ramanujan `2`-lift existence (`2 √(Δ - 1)`), exact
`2`-lift characteristic polynomial factorization, `K_{d,d}` base Ramanujan spectrum, `Nilli '91`
Alon–Boppana optimality, and the Brändén–Huh Lorentzian vs. real-stability `C_4` matching bridge. -/
theorem bridge1_interlacing_ramanujan_and_nilli :
    -- (1) Expected signed adjacency charpoly equals Heilmann–Lieb matching polynomial:
    (∀ {n : Nat} (G : SimpleGraphSpec n),
      (1 / (2 : ℝ) ^ Fintype.card (GraphEdge G)) •
        (∑ s : GraphEdge G → Bool, (signedAdjMatrix G s).charpoly) =
        (hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ)) ∧
    -- (2) MSS '15a bipartite Ramanujan signed 2-lift existence:
    (∀ {n Δ : Nat} (_hΔ : 2 ≤ Δ) (G : SimpleGraphSpec n), HasMaxDeg G Δ →
      ∃ s : GraphEdge G → Bool,
        (∀ x : ℝ, 2 * Real.sqrt ((Δ : ℝ) - 1) < x → 0 < (signedAdjMatrix G s).charpoly.eval x) ∧
        (∀ μ : ℝ, (signedAdjMatrix G s).charpoly.eval μ = 0 → μ ≤ 2 * Real.sqrt ((Δ : ℝ) - 1)) ∧
        (∀ isLeft : Fin n → Bool, (∀ u v, G.adj u v = true → isLeft u ≠ isLeft v) →
          ∀ μ : ℝ, (signedAdjMatrix G s).charpoly.eval μ = 0 →
            |μ| ≤ 2 * Real.sqrt ((Δ : ℝ) - 1))) ∧
    -- (3) Signed 2-lift characteristic polynomial factorization:
    (∀ {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool),
      (twoLiftBlockAdj G s).charpoly =
        (signedAdjMatrix G (fun _ => true)).charpoly * (signedAdjMatrix G s).charpoly) ∧
    -- (4) Complete bipartite base `K_{d,d}` spectrum `{0, d, -d}`:
    (∀ {d : Nat} (_hd : 2 ≤ d),
      let G := completeBipartiteGraph d
      let A := signedAdjMatrix G (fun _ => true)
      HasMaxDeg G d ∧
      (∀ u v : Fin (d + d), G.adj u v = true → decide (u.1 < d) ≠ decide (v.1 < d)) ∧
      A * A * A = ((d : ℝ) ^ 2) • A ∧
      (∀ μ : ℝ, A.charpoly.eval μ = 0 → μ = 0 ∨ μ = d ∨ μ = -(d : ℝ))) ∧
    -- (5) Nilli '91 / Alon–Boppana radius-1 Rayleigh lower bound:
    (∀ {n d : Nat} (_hd : 2 ≤ d) (G : SimpleGraphSpec n),
      (∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d) →
      ∀ (u₀ u₁ : Fin n), u₀ ≠ u₁ →
      (∀ a b : Fin n, (a = u₀ ∨ G.adj u₀ a = true) → (b = u₁ ∨ G.adj u₁ b = true) →
        a ≠ b ∧ G.adj a b = false) →
      ∃ f : Fin n → ℝ, (∑ u : Fin n, f u = 0) ∧ (0 < dotProduct f f) ∧
        (2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1) / (2 * (d : ℝ) - 1)) * dotProduct f f ≤
          dotProduct f (signedAdjMatrix G (fun _ => true) *ᵥ f)) ∧
    -- (6) Brändén–Huh Lorentzian vs. real-stability & `C_4` matching bridge:
    ((IsLorentzianSquarefree fanoBases ∧ ¬ IsRealStableOnRatUHP fanoBasesList) ∧
      (matchingCoeffList c4Graph 0 = 1 ∧ matchingCoeffList c4Graph 1 = 4 ∧
        matchingCoeffList c4Graph 2 = 2 ∧
        (matchingCoeffList c4Graph 1) ^ 2 ≥
          4 * matchingCoeffList c4Graph 0 * matchingCoeffList c4Graph 2)) :=
  ⟨fun G => expected_signed_adj_charpoly_eq_hermiteMatching G,
   fun hΔ G hdeg => mss15a_bipartite_ramanujan_twoLift_existence hΔ G hdeg,
   fun G s => twoLift_charpoly_factorization G s,
   fun hd => k_d_d_isBipartiteRamanujan hd,
   fun hd G hreg u₀ u₁ hne hdisj => alon_boppana_nilli91_rayleigh_lb hd G hreg u₀ u₁ hne hdisj,
   brandenHuh_lorentzian_vs_realStable_matching_bridge⟩

/-! ## Bridge 2 (Peano-Free): `KS_2` Resolution via Real-Stable Differential Operators & `Weaver '04` -/

/-- **Bridge 2 (`bridge2_ks2_real_stable_and_weaver`):**
Unconditionally packages `MSS '15b`'s resolution of `KS_2` (`(1 / √r + √ε)²` spectral partition
bound for isotropic rank-1 frames via Borcea–Brändén real-stable differential operators and
univariate Pick/Herglotz barrier shifts), together with `Weaver '04`'s Gram-matrix paving
reduction and quadratic finite free additive convolution `⊞_2` discriminant superadditivity. -/
theorem bridge2_ks2_real_stable_and_weaver :
    -- (1) Mixed characteristic polynomial real-rootedness (`Borcea–Brändén` `(1 - ∂_i)`):
    (∀ {d m : Nat} (H : Matrix (Fin d) (Fin d) ℝ),
      H.IsHermitian → ∀ (vecs : Fin m → Fin d → ℝ),
      (mixedCharPoly H vecs).Splits) ∧
    -- (2) `MSS '15b` `KS_2` isotropic rank-1 frame partition bound `(1 / √r + √ε)²`:
    (∀ {d m r : Nat} (_hr : 1 ≤ r) (u : Fin m → Fin d → ℝ),
      ∑ i : Fin m, rankOneVec (u i) = 1 →
      ∀ {ε : ℝ}, (∀ i : Fin m, dotProduct (u i) (u i) ≤ ε) →
      ∃ c : Fin m → Fin r,
        ∀ (j : Fin r) (w : Fin d → ℝ),
          ∑ i ∈ Finset.univ.filter (fun i => c i = j), (dotProduct (u i) w) ^ 2 ≤
            (1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct w w) ∧
    -- (3) `Weaver '04` `KS_2` -> Gram-matrix paving reduction:
    (∀ {d m r : Nat} (_hr : 1 ≤ r) (u : Fin m → Fin d → ℝ),
      ∑ i : Fin m, rankOneVec (u i) = 1 →
      ∀ {ε : ℝ}, (∀ i : Fin m, dotProduct (u i) (u i) ≤ ε) →
      ∃ c : Fin m → Fin r, ∀ (j : Fin r) (y : Fin m → ℝ),
        (∀ i, c i ≠ j → y i = 0) →
        dotProduct y (frameGramMat u *ᵥ y) ≤
          (1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct y y) ∧
    -- (4) Quadratic finite free additive convolution `⊞_2` real-rootedness:
    (∀ a₁ a₀ b₁ b₀ : ℝ, 0 ≤ a₁ ^ 2 - 4 * a₀ → 0 ≤ b₁ ^ 2 - 4 * b₀ →
      (a₁ + b₁) ^ 2 - 4 * (a₀ + b₀ + a₁ * b₁ / 2) =
        (a₁ ^ 2 - 4 * a₀) + (b₁ ^ 2 - 4 * b₀) ∧
      0 ≤ (a₁ + b₁) ^ 2 - 4 * (a₀ + b₀ + a₁ * b₁ / 2)) :=
  ⟨fun H hH vecs => (mixedCharPoly_real_rooted H hH vecs).2.2,
   fun hr u hiso _ε hnorm => mss15b_ks2_main_theorem hr u hiso hnorm,
   fun hr u hiso _ε hnorm => weaver04_ks2_to_paving_reduction hr u hiso hnorm,
   fun a₁ a₀ b₁ b₀ hp hq => finiteFreeAddConv2_disc_add a₁ a₀ b₁ b₀ hp hq⟩

/-! ## Bridge 3 (Peano-Free): Cohen '16 `P`-Time Algorithm vs. `#P`-Hard Mixed Discriminants -/

/-- **Bridge 3 (`bridge3_cohen16_polytime_vs_mixed_disc`):**
Unconditionally juxtaposes:
1. `Cohen '16`'s deterministic **`P`-time** sequential conditional-expectation construction of
   bipartite Ramanujan signings (`Nonempty (Cohen16LoopReceipt G (2 √(Δ - 1)))`), with its
   single determinant evaluation subroutine scoped strictly to `VNC²`/`NC²` via `Berkowitz '84`;
2. `Anari–Oveis Gharan '15`'s `#P`-hardness of exact mixed discriminant evaluation via
   `mixedDisc (diagMatFamily M) = permMat n M` and `Valiant '79` `#SAT` reductions. -/
theorem bridge3_cohen16_polytime_vs_mixed_disc :
    -- (1) Cohen '16 deterministic `P`-time bipartite Ramanujan construction:
    (∀ {n Δ : Nat} (_hΔ : 2 ≤ Δ) (G : SimpleGraphSpec n), HasMaxDeg G Δ →
      Nonempty (Cohen16LoopReceipt G (2 * Real.sqrt ((Δ : ℝ) - 1)))) ∧
    -- (2) Scoped `VNC²`/`NC²` determinant subroutine ONLY (overall algorithm is `P`-time, not `NC²`):
    (∀ (R : Type) [CommRing R],
      (InVNC2 R (detFamily R) ∧ InVP R (detFamily R)) ∧
      InBoolNC2 (fun n => n * n) detF2Bool) ∧
    -- (3) Exact mixed discriminant of diagonal matrices equals the permanent:
    (∀ {R : Type} [CommRing R] {n : Nat} (M : Fin n → Fin n → R),
      mixedDisc (diagMatFamily M) = PNP.ValiantPermanentSelfReduce.permMat n M) ∧
    -- (4) `#3SAT` reduction to exact mixed discriminant (`Anari–Oveis Gharan '15` / `Valiant '79`):
    (∀ {n : Nat} (Φ : ThreeCNF n),
      mixedDisc (diagMatFamily (valiantMatrix Φ)) =
        4 ^ (3 * Φ.length) * (satCount3 Φ : ℤ)) :=
  ⟨fun hΔ G hdeg => cohen16_det_polytime_ramanujan hΔ G hdeg,
   fun R _ => ⟨(cohen16_trivariate_det_subroutine_vnc2_nc2 R).2.1,
               (cohen16_trivariate_det_subroutine_vnc2_nc2 R).2.2⟩,
   fun M => mixedDisc_diag_eq_permMat M,
   fun Φ => mixedDisc_threeCNF_eq Φ⟩

/-! ## Bridge 4 (Peano-Free): Expander Proof Complexity, Random Walks, & Natural Proofs Guardrail -/

/-- **Bridge 4 (`bridge4_expanders_proof_complexity_and_rr97`):**
Unconditionally connects Cheeger spectral edge expansion, `Urquhart '87` balanced edge separators,
exponential Sum-of-Squares and Sherali–Adams refutation lower bounds (`PNP.ExpanderSoSLowerBounds`),
`AKLLR '79` regular-graph commute times, and the `Razborov–Rudich '97` natural proofs guardrail. -/
theorem bridge4_expanders_proof_complexity_and_rr97 :
    -- (1) Cheeger spectral gap -> edge boundary & Urquhart '87 balanced separator:
    ((∀ {n d : Nat} (G : SimpleGraphSpec n)
        (_hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d)
        {lam₂ : ℝ}
        (_hgap : ∀ w : Fin n → ℝ, (∑ u : Fin n, w u = 0) →
          dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤ lam₂ * dotProduct w w)
        (S : Finset (Fin n)),
        ((d : ℝ) - lam₂) * (S.card : ℝ) * ((n - S.card : Nat) : ℝ) ≤
          (n : ℝ) * ((Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card : ℝ)) ∧
      (∀ {U : UrqGraph} {α : ℝ}, 3 ≤ U.numV → 0 ≤ α → HasEdgeExpansion U α →
        α * ((U.numV / 3 : ℕ) : ℝ) ≤ (urquhartExpansion U : ℝ))) ∧
    -- (2) Exponential SoS & Sherali–Adams lower bounds on explicit expanders:
    ((∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size)) ∧
    -- (3) `AKLLR '79` regular port-graph edge commute time `≤ d * n`:
    (∀ {n d : Nat} (G : PortGraph n d) (hd : 0 < d) (hconn : G.IsConnected)
      {u v : Fin n}, Adj G.toUndirGraph u v →
      commuteTime G.toUndirGraph (fun _ => hd) hconn u v ≤ (d : ℚ) * (n : ℚ)) ∧
    -- (4) Razborov–Rudich natural proofs barrier guardrail:
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) :=
  ⟨ramanujan_spectral_gap_to_urquhart_edge_separator,
   expander_sos_and_sa_lower_bound_bridge,
   fun G hd hconn _u _v hadj => regular_expander_akllr79_commute_time_bridge G hd hconn hadj,
   fun F hSec P => mss15_ramanujan_not_natural_proofs_bypass F hSec P⟩

/-! ## Bridge 5 (Peano-Free): Choice-Free Concrete `decide` Witness Suite -/

/-- **Bridge 5 (`bridge5_concrete_decide_witness_suite`):**
Bundles all six choice-free kernel `decide` witnesses across the interlacing-family stack:
1. Signed `K_{2,2}` 2-lift witness (`A_s² = 2 I_4`, `μ² = 2 ≤ 4`);
2. Signed `K_{3,3}` Ramanujan witness (`A_s⁴ - 5 A_s² + 4 I_6 = 0`, `μ² ≤ 4 ≤ 8`);
3. Rational `ℚ²` 26-vector `KS_2` isotropic frame 2-partition (`91 I_2 < 169 I_2`);
4. Trivariate mixed characteristic polynomial differential-operator witness (`(x - 1)(x - 3)`);
5. Exact `2 × 2` and `3 × 3` mixed-discriminant vs. permanent and `n! * det` identity;
6. Berkowitz `VNC²` size/depth and Cohen '16 sequential query-budget witness on `K_{2,2..4,4}`. -/
theorem bridge5_concrete_decide_witness_suite :
    ((∀ i j : Fin 4, signedK22Mat i j = signedK22Mat j i) ∧
      (∀ i j : Fin 4, ((List.finRange 4).map fun k => signedK22Mat i k * signedK22Mat k j).sum =
        if i = j then 2 else 0) ∧
      (2 ≤ 4 * (2 - 1))) ∧
    ((∀ i j : Fin 6, signedK33Mat i j = signedK33Mat j i) ∧
      (∀ i j : Fin 6,
        let a2 (x y : Fin 6) : Int :=
          ((List.finRange 6).map fun k => signedK33Mat x k * signedK33Mat k y).sum
        let a4 : Int := ((List.finRange 6).map fun k => a2 i k * a2 k j).sum
        a4 - 5 * a2 i j + (if i = j then 4 else 0) = 0) ∧
      (4 ≤ 4 * (3 - 1))) ∧
    ((∀ i : Fin 26, ks2RationalFrame26 i 0 ^ 2 + ks2RationalFrame26 i 1 ^ 2 = 13) ∧
      (((List.finRange 26).map fun i => ks2RationalFrame26 i 0 * ks2RationalFrame26 i 0).sum =
        169) ∧
      (((List.finRange 26).map fun i => ks2RationalFrame26 i 0 * ks2RationalFrame26 i 1).sum = 0) ∧
      (((List.finRange 26).map fun i => ks2RationalFrame26 i 1 * ks2RationalFrame26 i 1).sum =
        169) ∧
      (∀ b : Bool,
        let m00 := ((List.finRange 26).map fun i =>
          if ks2RationalColor26 i = b then ks2RationalFrame26 i 0 * ks2RationalFrame26 i 0 else 0).sum
        let m01 := ((List.finRange 26).map fun i =>
          if ks2RationalColor26 i = b then ks2RationalFrame26 i 0 * ks2RationalFrame26 i 1 else 0).sum
        let m11 := ((List.finRange 26).map fun i =>
          if ks2RationalColor26 i = b then ks2RationalFrame26 i 1 * ks2RationalFrame26 i 1 else 0).sum
        0 ≤ 91 - m00 ∧ 0 ≤ 91 - m11 ∧ 0 ≤ (91 - m00) * (91 - m11) - m01 * m01) ∧
      91 < 169 ∧ 2 * 10 ^ 2 > 14 ^ 2 ∧ 14 ^ 2 < 13 * (14 - 10) ^ 2) ∧
    (∀ x : Fin 5,
      let xi : Int := (x.1 : Int)
      let detS (b0 b1 b2 : Bool) : Int :=
        let a00 := xi + (if b0 then 1 else 0) + (if b2 then 1 else 0)
        let a01 := if b2 then 1 else 0
        let a11 := xi + (if b1 then 1 else 0) + (if b2 then 1 else 0)
        a00 * a11 - a01 * a01
      8 * detS false false false -
        4 * (detS true false false + detS false true false + detS false false true) +
        2 * (detS true true false + detS true false true + detS false true true) -
        detS true true true = (xi - 1) * (xi - 3)) ∧
    (mixedDisc2Z (witnessDiag2 0) (witnessDiag2 1) = 29 ∧
      mixedDisc2Z witnessDense2 witnessDense2 = 2 * (-1) ∧
      mixedDisc3Z (witnessDiag3 0) (witnessDiag3 1) (witnessDiag3 2) = 463 ∧
      mixedDisc3Z witnessDense3 witnessDense3 witnessDense3 = 6 * (-3)) ∧
    ((10 * (Nat.log2 (4 + 2) + 1) ^ 2 = 90 ∧ 18 * (4 + 2) ^ 5 = 139968 ∧ 2 * 4 ≤ 2 * 4) ∧
      (10 * (Nat.log2 (6 + 2) + 1) ^ 2 = 160 ∧ 18 * (6 + 2) ^ 5 = 589824 ∧ 2 * 9 ≤ 3 * 6) ∧
      (10 * (Nat.log2 (8 + 2) + 1) ^ 2 = 160 ∧ 18 * (8 + 2) ^ 5 = 1800000 ∧ 2 * 16 ≤ 4 * 8)) :=
  ⟨k22_twolift_interlacing_decide,
   k33_ramanujan_bound_decide,
   ks2_rational_frame_partition_decide,
   trivariate_mixed_charpoly_coeff_decide,
   mixedDiscSum_2x2_and_3x3_eq_perm_decide,
   trivariate_det_nc2_depth_bound_decide⟩

/-! ## Unconditional Peano-Free Core Synthesis -/

/-- **Unconditional Interlacing Families, Ramanujan, `KS_2`, & Cohen '16 Core
(`interlacing_families_and_ramanujan_unconditional_core`):**
Conjoins Bridges 1–5 with zero Peano or metamathematical hypotheses: every spectral, real-stable,
paving, deterministic `P`-time, `#P`-hardness, expander proof-complexity, random-walk, natural
proofs guardrail, and choice-free `decide` witness stands unconditionally in Lean 4. -/
theorem interlacing_families_and_ramanujan_unconditional_core :
    (∀ {n Δ : Nat} (_hΔ : 2 ≤ Δ) (G : SimpleGraphSpec n), HasMaxDeg G Δ →
      Nonempty (Cohen16LoopReceipt G (2 * Real.sqrt ((Δ : ℝ) - 1)))) ∧
    (∀ {d m r : Nat} (_hr : 1 ≤ r) (u : Fin m → Fin d → ℝ),
      ∑ i : Fin m, rankOneVec (u i) = 1 →
      ∀ {ε : ℝ}, (∀ i : Fin m, dotProduct (u i) (u i) ≤ ε) →
      ∃ c : Fin m → Fin r,
        ∀ (j : Fin r) (w : Fin d → ℝ),
          ∑ i ∈ Finset.univ.filter (fun i => c i = j), (dotProduct (u i) w) ^ 2 ≤
            (1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct w w) ∧
    (∀ {R : Type} [CommRing R] {n : Nat} (M : Fin n → Fin n → R),
      mixedDisc (diagMatFamily M) = PNP.ValiantPermanentSelfReduce.permMat n M) ∧
    (∀ (R : Type) [CommRing R],
      (InVNC2 R (detFamily R) ∧ InVP R (detFamily R)) ∧
      InBoolNC2 (fun n => n * n) detF2Bool) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    ((∀ i j : Fin 4, signedK22Mat i j = signedK22Mat j i) ∧
      mixedDisc3Z (witnessDiag3 0) (witnessDiag3 1) (witnessDiag3 2) = 463) :=
  ⟨bridge3_cohen16_polytime_vs_mixed_disc.1,
   bridge2_ks2_real_stable_and_weaver.2.1,
   bridge3_cohen16_polytime_vs_mixed_disc.2.2.1,
   bridge3_cohen16_polytime_vs_mixed_disc.2.1,
   bridge4_expanders_proof_complexity_and_rr97.2.2.2,
   ⟨bridge5_concrete_decide_witness_suite.1.1,
    bridge5_concrete_decide_witness_suite.2.2.2.2.1.2.2.1⟩⟩

/-! ## Final Peano-Conditional Capstone (Isolated `GrandBarrierSynthesis` Bridge) -/

/-- **Final Peano-Conditional Capstone (`interlacing_families_and_ramanujan_peano_capstone`):**
Isolates the single `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` dependency to
connect the unconditional interlacing-family / Ramanujan / `KS_2` / Cohen '16 core directly with
`PNP.GrandBarrierSynthesis`:
1. Unconditional `interlacing_families_and_ramanujan_unconditional_core`;
2. Active-variable SAT equivalence (`unconditional_constructive_separations_choice_free.1`);
3. Constructive Shannon non-uniform separation (`unconditional_constructive_separations_choice_free.2.1`);
4. Four-barrier synthesis (`four_barrier_and_escape_route_synthesis`: relativization, natural proofs,
   indirect diagonalization, and Williams/meta-complexity frontiers). -/
theorem interlacing_families_and_ramanujan_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional interlacing-family / Ramanujan / `KS_2` / Cohen '16 core:
    ((∀ {n Δ : Nat} (_hΔ : 2 ≤ Δ) (G : SimpleGraphSpec n), HasMaxDeg G Δ →
        Nonempty (Cohen16LoopReceipt G (2 * Real.sqrt ((Δ : ℝ) - 1)))) ∧
      (∀ {d m r : Nat} (_hr : 1 ≤ r) (u : Fin m → Fin d → ℝ),
        ∑ i : Fin m, rankOneVec (u i) = 1 →
        ∀ {ε : ℝ}, (∀ i : Fin m, dotProduct (u i) (u i) ≤ ε) →
        ∃ c : Fin m → Fin r,
          ∀ (j : Fin r) (w : Fin d → ℝ),
            ∑ i ∈ Finset.univ.filter (fun i => c i = j), (dotProduct (u i) w) ^ 2 ≤
              (1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct w w) ∧
      (∀ {R : Type} [CommRing R] {n : Nat} (M : Fin n → Fin n → R),
        mixedDisc (diagMatFamily M) = PNP.ValiantPermanentSelfReduce.permMat n M)) ∧
    -- (2) Active-variable SAT equivalence (`GrandBarrierSynthesis` choice-free core `.1`):
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    -- (3) Constructive Shannon non-uniform lower bound (`GrandBarrierSynthesis` `.2.1`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier & escape-route synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) :=
  ⟨⟨interlacing_families_and_ramanujan_unconditional_core.1,
    interlacing_families_and_ramanujan_unconditional_core.2.1,
    interlacing_families_and_ramanujan_unconditional_core.2.2.1⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end PNP.InterlacingFamiliesAndRamanujanAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PairwiseIndependentSubgroupCodeCore
import PNP.Chan16UnconditionalApproxResistanceCore
import PNP.Tulsiani09LasserreAndBGMT12GapCore
import PNP.ExpanderSoSLowerBounds
import PNP.SumOfSquaresCoreAndDuality
import PNP.SheraliAdamsCore
import PNP.AtseriasOchremiakCSPReductionCore
import PNP.AtseriasOchremiakCSPLowerBounds
import PNP.FS11CoNPPolyCollapseAndPCPTheorem
import PNP.ResXorLinearAlgebraCore
import PNP.GrigorievPositivstellensatzAndCharSep
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Unconditional Approximation Resistance & Lasserre / `SA + SDP` Gaps: Synthesis Atlas

This zero-direct-Mathlib synthesis atlas unifies the three-module pipeline on approximation
resistance from pairwise independence:

1. **Pairwise-independent subgroups and `P_sep` (`PNP.PairwiseIndependentSubgroupCodeCore`):**
   - the `k ≥ 3` guard (`pairwiseIndependent_k2_predicate_trivial`), the dual-distance
     characterization of binary linear codes (`codeEnc_pairwiseIndependent_iff`), Hadamard
     subgroups with `|H| ≤ 2k` for every `k` (`hadamard_pairwiseIndependent`,
     `hadamardSupport_card_le_two_mul`), and the ternary tetracode;
   - the `P_sep` separation: a rational pairwise-independent distribution
     (`psepDist_pairwiseIndependent_decide`) but no pairwise-independent set, subgroup, or coset
     (`psep_no_pairwiseIndependent_set`, `psep_no_pairwiseIndependent_pow_two`).
2. **Chan '16 (`PNP.Chan16UnconditionalApproxResistanceCore`; *J. ACM* 63(3):27,
   `doi:10.1145/2873054`):**
   - the exact random-assignment threshold (`optAtLeast_density`, `gap_soundness_ge_density`),
     the degree-`≤ 2` Fourier layer (`deg2_indistinguishable`), dictator completeness, and the
     `2k / 2^k + ε` instantiation of the external hardness statement (`chan16_hadamard_two_k`),
     built on the Moshkovitz–Raz `PCP` (`doi:10.1145/1754399.1754402`) rather than Unique Games;
   - the `c = 1` sharpness guard: exact satisfiability of linear-predicate instances is decided by
     the live `𝔽₂` RREF engine (`exactSatDecide_iff`, `c1_collapse`).
3. **Tulsiani '09 versus BGMT '12 (`PNP.Tulsiani09LasserreAndBGMT12GapCore`;
   `doi:10.1145/1536414.1536457`, `doi:10.4086/toc.2012.v008a012`, `doi:10.1109/FOCS.2008.74`):**
   - the unconditional basic SDP solution of value `1` (`bgmt_basic_sdp_value_one`), the strict
     scope separation `bgmt_strictly_more_general` witnessed by `P_sep`, Lasserre-to-`SA`
     transfer, and the Gaussian-elimination scope guard (`linear_gap_vs_gaussian_elimination`).
4. **Concrete `decide` witnesses, four Peano-free bridges, and an isolated Peano capstone.**
   - Bridge 1 proves a new collapse: every perfect-completeness succinct `PCP` of
     `PNP.FS11CoNPPolyCollapseAndPCPTheorem` whose tests are linear is decided by Gaussian
     elimination (`linearPCP_collapse`), paired with the Atseriás–Ochremiak `CSP` encoding;
   - Bridge 2 links the gap layer to `PNP.ExpanderSoSLowerBounds`,
     `PNP.SumOfSquaresCoreAndDuality`, `PNP.SheraliAdamsCore`, and
     `PNP.GrigorievPositivstellensatzAndCharSep`;
   - Bridge 3 links the `c = 1` collapse to `PNP.ResXorLinearAlgebraCore`,
     `PNP.NaturalProofsBarrier`, and `PNP.PichVTC0AndVNC1Unprovability` as scope guards;
   - Bridge 4 aligns the linear (Maltsev) tier of `PNP.AtseriasOchremiakCSPLowerBounds` with the
     `c = 1` guard.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/cslib-community/cslib-frontier` (`PCP/Approximation/Hastad/*` for Håstad's
  `3-LIN` / `Max-E3SAT` and `UniqueGames/*`);
- `https://github.com/facebookresearch/atlas-lean` (`Payoff.lean`);
- live `PNP.*` foundations listed in the imports.

## Barrier & Scope Honesty

- `NP`-hardness (Chan) and the `Ω(n)`-round Lasserre / `SA` gaps enter only as the explicit
  hypotheses `Chan16Statement`, `Tulsiani09Statement`, and `BGMT12Statement`; integrality gaps
  are lower bounds for specific proof systems and sit below `𝔽₂` Gaussian elimination on linear
  predicates. Nothing here yields an unconditional `P ≠ NP` separation, evades the
  Razborov–Rudich natural proofs barrier, or bypasses the `VTC⁰` / `VNC¹` witnessing collapses.
- All witnesses and Bridges 1–4 are Peano-free; `[FFL.Entailment.Consistent Peano]` appears solely
  in the final `approx_resistance_lasserre_grand_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.UnconditionalApproxResistanceAndLasserreAtlas

open PNP.ResXorLinearAlgebraCore
open PNP.PairwiseIndependentSubgroupCodeCore
open PNP.Chan16UnconditionalApproxResistanceCore
open PNP.Tulsiani09LasserreAndBGMT12GapCore

/-! ## Section 1: Concrete Choice-Free `decide` Witnesses -/

/-- **Witness 1 (`witness_psep_separation_decide`):** `|P_sep| = 11`, and the `12`-point
multiset with the all-ones vector doubled is a pairwise-independent distribution on `P_sep`. -/
theorem witness_psep_separation_decide :
    ((List.finRange 16).countP fun v => psep (vec16 v)) = 11 ∧
      IsPairwiseIndependent psepDist ∧ SupportedOn psepDist psep := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

/-- **Witness 2 (`witness_hadamard_k3_decide`):** the `k = 3` Hadamard subgroup is the even-weight
code `{000, 101, 011, 110}`, pairwise independent and supported on the even-parity predicate. -/
theorem witness_hadamard_k3_decide :
    (List.finRange 4).map (fun y => List.ofFn (hadEncBits 2 3 y)) =
        [[false, false, false], [true, false, true], [false, true, true], [true, true, false]] ∧
      IsPairwiseIndependent (hadEncBits 2 3) ∧
      SupportedOn (hadEncBits 2 3) (linPred evenParity3) := by
  refine ⟨by decide, by decide +kernel, by decide⟩

/-- **Witness 3 (`witness_contradictory3_rref_decide`):** Gaussian elimination rejects the
contradictory `3-XOR` instance `x₀ ⊕ x₁ ⊕ x₂ = 0`, `x₀ ⊕ x₁ ⊕ x₂ = 1`. -/
theorem witness_contradictory3_rref_decide :
    exactSatDecide evenParity3 contradictory3 = false ∧
      (linSystem evenParity3 contradictory3).length = 2 := by
  refine ⟨by decide, by decide⟩

/-- **Witness 4 (`witness_tetracode_decide`):** the ternary tetracode is a pairwise-independent
subgroup of `𝔽₃^4` with `9` codewords. -/
theorem witness_tetracode_decide :
    IsPairwiseIndependent tetraEnc ∧ Fintype.card (Fin 3 × Fin 3) = 9 := by
  refine ⟨by decide +kernel, by decide⟩

/-! ## Section 2: Four Peano-Free Cross-Trunk Bridges -/

section Bridge1

open PNP.FS11CoNPPolyCollapseAndPCPTheorem

/-- The `Max-CSP` instance read off a succinct `PCP` on input `x`: one zero-shift constraint per
random string. -/
def pcpInstance {L : List Bool → Bool} {wit : List Bool → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : SuccinctPCP L wit q ℓ) (x : List Bool) : BInstance q (ℓ (wit x)) :=
  ⟨(List.finRange (2 ^ P.rand x)).map fun r => ⟨(P.query x r).1, fun _ => false⟩⟩

/-- **Linear `PCP` collapse (`linearPCP_collapse`):** if every test of a perfect-completeness
succinct `PCP` for `L` is the same linear predicate, then `L` is decided by Gaussian elimination on
the induced instance. Perfect completeness is thus incompatible with purely linear tests unless
`L` is decided by `𝔽₂` linear algebra, matching the `c = 1` guard `c1_collapse`. -/
theorem linearPCP_collapse {L : List Bool → Bool} {wit : List Bool → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : SuccinctPCP L wit q ℓ) (rows : List (LinLit q))
    (hlin : ∀ x r, (P.query x r).2 = linPred rows) (x : List Bool) :
    L x = exactSatDecide rows (pcpInstance P x) := by
  have hlv : ∀ (r : Fin (2 ^ P.rand x)) (π : Fin (ℓ (wit x)) → Bool),
      (BConstraint.mk (P.query x r).1 (fun _ => false)).localView π =
        fun i => π ((P.query x r).1 i) := by
    intro r π; funext i; simp [BConstraint.localView]
  have hiff : ∀ π : Fin (ℓ (wit x)) → Bool,
      (∀ C ∈ (pcpInstance P x).cons, C.sat (linPred rows) π = true) ↔
        ∀ r, (P.query x r).holds π = true := by
    intro π
    constructor
    · intro h r
      have hr := h _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
      rw [BConstraint.sat, hlv] at hr
      unfold Constraint.holds
      rw [hlin x r]
      exact hr
    · intro h C hC
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hC
      have hr := h r
      unfold Constraint.holds at hr
      rw [hlin x r] at hr
      rw [BConstraint.sat, hlv]
      exact hr
  rw [Bool.eq_iff_iff, exactSatDecide_iff]
  constructor
  · intro hx
    obtain ⟨π, hπ⟩ := P.complete x hx
    exact ⟨π, (hiff π).mpr hπ⟩
  · rintro ⟨π, hπ⟩
    by_contra hx
    have hxf : L x = false := by simpa using hx
    have hs := P.sound x hxf π
    have hpos : 0 < (Finset.univ.filter fun r => (P.query x r).holds π = false).card := by
      have : 1 ≤ 2 ^ P.rand x := Nat.one_le_two_pow
      omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    have hrf := (Finset.mem_filter.mp hr).2
    rw [(hiff π).mp hπ r] at hrf
    exact Bool.noConfusion hrf

/-- **Bridge 1 (`bridge1_chan16_pcp_and_csp_encoding`):** Chan's `2k / 2^k + ε` instantiation,
optimality of the random threshold, the linear-`PCP` collapse against
`PNP.FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP` (next to its general collapse
`sat_iff_cspSat`), and exact `CSP`-to-`CNF` faithfulness for
both the present encoding and `PNP.AtseriasOchremiakCSPReductionCore.cspCNF`. -/
theorem bridge1_chan16_pcp_and_csp_encoding :
    (∀ {L : List Bool → Bool} (k : ℕ), 3 ≤ k → Chan16Statement L k (hadamardPred k) →
      ∀ ε : ℚ, 0 < ε →
        Nonempty (GapReduction L k (hadamardPred k) (1 - ε) ((2 * k : ℚ) / 2 ^ k + ε))) ∧
    (∀ {L : List Bool → Bool} {k : ℕ} {P : (Fin k → Bool) → Bool} {c s : ℚ}
      (_ : GapReduction L k P c s) {x : List Bool}, L x = false → predDensity P ≤ s) ∧
    (∀ {L : List Bool → Bool} {wit : List Bool → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
      (P : SuccinctPCP L wit q ℓ) (rows : List (LinLit q)),
      (∀ x r, (P.query x r).2 = linPred rows) →
        ∀ x, L x = exactSatDecide rows (pcpInstance P x)) ∧
    (type_of% @sat_iff_cspSat) ∧
    (∀ {k n : ℕ} (P : (Fin k → Bool) → Bool) (I : BInstance k n) (a : F2Vec n),
      PNP.PigeonholeTreeResolution.CNF.eval (cspCNF P I) a = true ↔
        ∀ C ∈ I.cons, C.sat P a = true) ∧
    (type_of% @PNP.AtseriasOchremiakCSPReductionCore.cspCNF_sat_iff_hom) :=
  ⟨fun k hk hC ε hε => chan16_hadamard_two_k k hk hC ε hε,
   fun red _ hx => gap_soundness_ge_density red hx,
   fun P rows hlin x => linearPCP_collapse P rows hlin x,
   @sat_iff_cspSat,
   fun P I a => cspCNF_eval_iff P I a,
   @PNP.AtseriasOchremiakCSPReductionCore.cspCNF_sat_iff_hom⟩

end Bridge1

/-- **Bridge 2 (`bridge2_lasserre_sa_sdp_and_live_sos`):** the strict `Tulsiani '09` / `BGMT '12`
scope separation, the unconditional basic SDP solution, Lasserre-to-`SA` transfer, and the live
unconditional `SoS` / `SA` lower bounds of `PNP.ExpanderSoSLowerBounds` (Grigoriev–Schoenebeck
linear-degree `SoS` on expander `𝔽₂` systems) and the characteristic separation of
`PNP.GrigorievPositivstellensatzAndCharSep` (`NS_{𝔽₂}` degree `≤ 22` versus `SoS` degree
`> n / 200`), which instantiate the linear-predicate case of the Lasserre gap. -/
theorem bridge2_lasserre_sa_sdp_and_live_sos :
    ((∀ {k : ℕ} (P : (Fin k → Bool) → Bool), TulsianiHyp P → BGMTHyp P) ∧
      BGMTHyp psep ∧ ¬ TulsianiHyp psep) ∧
    (∀ {Ω : Type} [Fintype Ω] {k n : ℕ} {enc : Ω → Fin k → Bool} {P : (Fin k → Bool) → Bool},
      IsPairwiseIndependent enc → 2 ≤ k → SupportedOn enc P → ∀ I : BInstance k n,
        (∀ C ∈ I.cons, Function.Injective C.scope) →
        BasicSDPSolution P I Ω (localSampler enc) (n + 1) (sdpVec n) (sdpUnit n)) ∧
    (∀ {k n D d : ℕ} {P : (Fin k → Bool) → Bool} {I : BInstance k n},
      LasserreValueOne D P I → 2 * d ≤ D → SAValueOne d P I) ∧
    (type_of% @PNP.ExpanderSoSLowerBounds.explicitExpander_sos_degree_lb) ∧
    (type_of% @PNP.ExpanderSoSLowerBounds.expander_sa_exp_size_lb) ∧
    (type_of% @PNP.GrigorievPositivstellensatzAndCharSep.ns_f2_not_simulated_by_sos_or_charNe2_pc) :=
  ⟨bgmt_strictly_more_general,
   fun h hk hs I hI => bgmt_basic_sdp_value_one h hk hs I hI,
   fun hL hd => lasserreValueOne_to_saValueOne hL hd,
   @PNP.ExpanderSoSLowerBounds.explicitExpander_sos_degree_lb,
   PNP.ExpanderSoSLowerBounds.expander_sa_exp_size_lb,
   @PNP.GrigorievPositivstellensatzAndCharSep.ns_f2_not_simulated_by_sos_or_charNe2_pc⟩

/-- **Bridge 3 (`bridge3_c1_rref_and_barrier_scope`):** the `c = 1` Gaussian-elimination collapse
on top of the live `rrefBuild` specification, together with the Razborov–Rudich natural proofs
barrier and the unconditional `V⁰` parity unprovability from `PNP.PichVTC0AndVNC1Unprovability`,
recording that none of these exact-satisfiability results crosses those barriers. -/
theorem bridge3_c1_rref_and_barrier_scope :
    (∀ {k n : ℕ} (rows : List (LinLit k)) (I : BInstance k n),
      exactSatDecide rows I = true ↔
        ∃ a : F2Vec n, ∀ C ∈ I.cons, C.sat (linPred rows) a = true) ∧
    (∀ {L : List Bool → Bool} {k : ℕ} {rows : List (LinLit k)} {s : ℚ}
      (red : GapReduction L k (linPred rows) 1 s), s < 1 →
        ∀ x, L x = exactSatDecide rows (red.inst x)) ∧
    (type_of% @PNP.ResXorLinearAlgebraCore.rrefBuild_spec) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨fun rows I => exactSatDecide_iff rows I,
   fun red hs x => c1_collapse red hs x,
   @PNP.ResXorLinearAlgebraCore.rrefBuild_spec,
   fun F hF P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hF P,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Bridge 4 (`bridge4_maltsev_tier_and_c1_guard`):** the Atseriás–Ochremiak polymorphism
trichotomy (whose Maltsev tier `LIN_p` has constant-degree `PC_{𝔽_p}` refutations yet `Ω(n)`
`Res` width and `SA` rank) aligned with the `c = 1` guard: linear predicates are exactly solvable,
while the scope-guard instance `contradictory3` carries a value-`1` basic SDP solution. -/
theorem bridge4_maltsev_tier_and_c1_guard :
    (type_of% @PNP.AtseriasOchremiakCSPLowerBounds.polymorphism_proof_complexity_trichotomy) ∧
    (BasicSDPSolution (linPred evenParity3) contradictory3 (Fin (2 ^ 2))
        (localSampler (hadEncBits 2 3)) 4 (sdpVec 3) (sdpUnit 3) ∧
      exactSatDecide evenParity3 contradictory3 = false) :=
  ⟨PNP.AtseriasOchremiakCSPLowerBounds.polymorphism_proof_complexity_trichotomy,
   contradictory3_sdp_vs_rref⟩

/-! ## Section 3: Unified Peano-Free Synthesis -/

/-- **Unified Peano-free synthesis (`unconditional_approx_resistance_and_lasserre_atlas`):**
1. `k = 2` pairwise-independent predicates are trivial, while Hadamard subgroups give
   pairwise-independent predicates with `|P| = 2^⌈log₂(k + 1)⌉ ≤ 2k` for every `k ≥ 1`;
2. `P_sep` supports a pairwise-independent distribution but no pairwise-independent coset;
3. every instance reaches the random threshold `|P| / 2^k`;
4. pairwise independence fools every degree-`≤ 2` test;
5. linear-predicate gap reductions with completeness `1` collapse to Gaussian elimination;
6. the basic SDP has value `1` on every instance of a pairwise-independent predicate. -/
theorem unconditional_approx_resistance_and_lasserre_atlas :
    (∀ {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Nonempty Ω]
      {enc : Ω → Fin 2 → α}, IsPairwiseIndependent enc →
        ∀ {P : (Fin 2 → α) → Bool}, SupportedOn enc P → ∀ x, P x = true) ∧
    (∀ k : ℕ, 1 ≤ k → IsPairwiseIndependent (hadEnc k) ∧
      (hadamardSupport k).card = 2 ^ hadDim k ∧ 2 ^ hadDim k ≤ 2 * k) ∧
    (BGMTHyp psep ∧ ¬ TulsianiHyp psep) ∧
    (∀ {k n : ℕ} (P : (Fin k → Bool) → Bool) (I : BInstance k n),
      (∀ C ∈ I.cons, Function.Injective C.scope) → OptAtLeast P I (predDensity P)) ∧
    (∀ {Ω : Type} [Fintype Ω] {k : ℕ} {enc : Ω → Fin k → Bool}, IsPairwiseIndependent enc →
      2 ≤ k → ∀ p : Deg2Poly k,
        (∑ ω, p.eval (enc ω)) * 2 ^ k = Fintype.card Ω * ∑ x : F2Vec k, p.eval x) ∧
    (∀ {L : List Bool → Bool} {k : ℕ} {rows : List (LinLit k)} {s : ℚ}
      (red : GapReduction L k (linPred rows) 1 s), s < 1 →
        ∀ x, L x = exactSatDecide rows (red.inst x)) ∧
    (∀ {Ω : Type} [Fintype Ω] {k n : ℕ} {enc : Ω → Fin k → Bool} {P : (Fin k → Bool) → Bool},
      IsPairwiseIndependent enc → 2 ≤ k → SupportedOn enc P → ∀ I : BInstance k n,
        (∀ C ∈ I.cons, Function.Injective C.scope) →
        BasicSDPSolution P I Ω (localSampler enc) (n + 1) (sdpVec n) (sdpUnit n)) :=
  ⟨fun h _ hP x => pairwiseIndependent_k2_predicate_trivial h hP x,
   fun k hk => ⟨hadamard_pairwiseIndependent k, hadamardSupport_card_eq k, two_pow_hadDim_le k hk⟩,
   ⟨psep_bgmtHyp, psep_not_tulsianiHyp⟩,
   fun P I hs => optAtLeast_density P I hs,
   fun h hk p => deg2_indistinguishable h hk p,
   fun red hs x => c1_collapse red hs x,
   bridge2_lasserre_sa_sdp_and_live_sos.2.1⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Capstone (`approx_resistance_lasserre_grand_barrier_capstone`):**
The sole declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the unified synthesis with the constructive active-variable SAT equivalence and
`diagonalHardLang ∉ P/poly` (`GrandBarrierSynthesis`), and the four-barrier landscape
(`OracleCounterexample`, `NaturalProofsBarrier`, `SATTimeSpaceTradeoff`,
`EasyWitnessWilliamsBridge`). Unrelativized `P vs NP` remains open. -/
theorem approx_resistance_lasserre_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    (BGMTHyp psep ∧ ¬ TulsianiHyp psep) ∧
    (∀ {L : List Bool → Bool} {k : ℕ} {rows : List (LinLit k)} {s : ℚ}
      (red : GapReduction L k (linPred rows) 1 s), s < 1 →
        ∀ x, L x = exactSatDecide rows (red.inst x)) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.1.1, hb.2.2.1.2.2, hb.2.2.2.1⟩,
   unconditional_approx_resistance_and_lasserre_atlas.2.2.1,
   unconditional_approx_resistance_and_lasserre_atlas.2.2.2.2.2.1⟩

end PNP.UnconditionalApproxResistanceAndLasserreAtlas

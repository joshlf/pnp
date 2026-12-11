/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gavinsky23PatternedNondetCore
import PNP.Gavinsky23PsiCollapseAndSearchCore
import PNP.Gavinsky23ThreePartyCollapseTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Patterned Nondeterminism & Three-Party Collapse Atlas (`Gavinsky '23`, `arXiv:2311.02659`)

This zero-direct-Mathlib synthesis atlas unifies our complete formalization of Dmytro Gavinsky
(2023), *"Patterned non-determinism in communication complexity"* (`https://arxiv.org/abs/2311.02659`,
`doi:10.48550/arXiv.2311.02659`), spanning three verified core modules:

1. `PNP.Gavinsky23PatternedNondetCore`: patterned nondeterministic communication (`PNP_rect` and
   `PNP`, Definitions 3–6), irredundant disjunct pruning (`|I_keep| ≤ |Γ|`), formalized literal and
   `∅`-filtered protocol `Phi` with kernel-checked `3×3` (`Phi(0, 0) = false`) and `5×5`
   (`Phi(3, 2) = false`) counterexamples to published `Lemma 1`, and pure-`Nat` repaired
   `Claim 1` (`24 + Nat.clog 2 (|Γ| + 1)` with zero `Real.exp`/`Real.log`).
2. `PNP.Gavinsky23PsiCollapseAndSearchCore`: repaired `Psi` (`Lemma 2`) and witness extraction
   (`Corollary 1`) with explicit `Π_j \ {∅}` filtering and corrected complexity bound
   `O((k + 1)^2 (ℓ + 1)^5)` (`O((k + 1)^7)` at `ℓ = k`, `O((k + 1)^5)` for `PNP_rect`), and
   exhaustive witness search `Xi` (`Theorem 1`, `O((k + 1)^2 (ℓ + 1)^6)` for arbitrary `m`).
3. `PNP.Gavinsky23ThreePartyCollapseTheorem`: three-party number-in-hand models (`(X ↔ Y) → Z`,
   `(X, Y) → Z`, `(X, Z) ↔ (Y, Z)`), exact message-passing vs. bit-transcript equivalence,
   quantitative listening-Charlie collapse `Theorem 2` (`O((k + 1)^2 (ℓ + 1)^6)`), qualitative
   class collapses (`P^{cc} = UP^{cc} ∩ coUP^{cc} = NP^{cc} ∩ coNP^{cc} = PNP_{rect}^{cc} =
   PNP^{cc}` and `(X ↔ Y) → Z = ((X, Y) → Z) ∩ ((X, Z) ↔ (Y, Z))`), and a uniform physical
   clocked `BinaryMachine` protocol lookup evaluator (`BMPolyTimeFn evalTranscriptTableUniform`).

## Structure

- **Section 1:** Concrete `Phi` refutations (`3×3` & `5×5`), factorial witnesses, and pruning.
- **Section 2:** Complete repaired `Claim 1`, `Corollary 1`, `Lemma 2`, `Theorem 1`, `Theorem 2`,
  and qualitative two-party/three-party collapses.
- **Section 3:** Cross-domain bridges to `CommunicationComplexityClassesCore`, `RectDAG`,
  monochromatic partitions, and clocked `BinaryMachine` transducers.
- **Section 4:** Peano-free classical complexity barriers and bounded-arithmetic unprovability.
- **Section 5:** Strictly isolated Peano-conditional grand barrier capstone.
-/

set_option autoImplicit false

namespace PNP.Gavinsky23PatternedCommAtlas

open PNP.DeterministicQueryLiftingCore
open PNP.CommunicationComplexityClassesCore
open PNP.Gavinsky23PatternedNondetCore
open PNP.Gavinsky23PsiCollapseAndSearchCore
open PNP.Gavinsky23ThreePartyCollapseTheorem
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word

/-! ## Section 1: Concrete `Lemma 1` (`Phi`) Refutations & Pruning Witnesses -/

/-- **Witnesses & `Lemma 1` Refutations (`gavinsky23_witness_and_errata_showcase`):**
Packages the concrete verified witnesses across Gavinsky (2023):
1. **Formalized `3×3` refutation of published `Lemma 1` (`Phi`):** `phiCounter3x3Rects` forms a
   valid `1`-monochromatic cover of `phiCounter3x3Fn` (`|Γ| = 4`), `phiCounter3x3Fn 0 0 = true`,
   yet literal `phiRun false` outputs `false` on `(0, 0)`.
2. **Formalized `5×5` refutation of literal AND `∅`-filtered `Phi`:** `phiCounter5x5Rects` covers
   `phiCounter5x5Fn`, `phiCounter5x5Fn 3 2 = true`, `|Γ| = 11`, `|Γ \ {∅}| = 10`, yet both
   `phiRun false` and `phiRun true` fail and output `false` on `(3, 2)`, accompanied by the
   direct counterexample to the Step 6/4 implication on `γ₀ = {0}` (`(3, 4) ∈ r₀ ∩ r₅`).
3. **Pure-`Nat` factorial bounds & irredundant pruning (`|I_keep| ≤ |Γ|`):**
   `100 * 8^24 ≤ 24!`, inductive `100 * 2^b * 8^(24 + b) ≤ (24 + b)!`, `Nat.clog 2 (2^ℓ + 1) =
   ℓ + 1`, and lossless pruning `pruneDisjuncts` of arbitrary finite disjunct families down to size
   at most `|(disjPatternFamily fs)|`. -/
theorem gavinsky23_witness_and_errata_showcase :
    -- (1) 3×3 refutation of published Lemma 1 (`Phi`):
    ((∀ r ∈ phiCounter3x3Rects, r.IsMonochromatic phiCounter3x3Fn true) ∧
      (∀ x y, phiCounter3x3Fn x y = true → ∃ r ∈ phiCounter3x3Rects, r.mem x y = true) ∧
      (rectPatternFamily phiCounter3x3Rects).card = 4 ∧
      phiCounter3x3Fn 0 0 = true ∧
      phiRun false phiCounter3x3Rects 0 0 10 Finset.univ Finset.univ = false) ∧
    -- (2) 5×5 refutation of literal AND ∅-filtered `Phi`:
    ((∀ r ∈ phiCounter5x5Rects, r.IsMonochromatic phiCounter5x5Fn true) ∧
      (∀ x y, phiCounter5x5Fn x y = true → ∃ r ∈ phiCounter5x5Rects, r.mem x y = true) ∧
      phiCounter5x5Fn 3 2 = true ∧
      (phiGamma false phiCounter5x5Rects Finset.univ Finset.univ).card = 11 ∧
      (phiGamma true phiCounter5x5Rects Finset.univ Finset.univ).card = 10 ∧
      phiRun false phiCounter5x5Rects 3 2 10 Finset.univ Finset.univ = false ∧
      phiRun true phiCounter5x5Rects 3 2 10 Finset.univ Finset.univ = false ∧
      (let γ₀ : Finset (Fin phiCounter5x5Rects.length) := {⟨0, by decide⟩};
        γ₀ ∈ phiGamma true phiCounter5x5Rects Finset.univ Finset.univ ∧
        (⟨5, by decide⟩ : Fin phiCounter5x5Rects.length) ∉ γ₀ ∧
        (phiCounter5x5Rects[0]'(by decide)).mem 3 4 = true ∧
        (phiCounter5x5Rects[5]'(by decide)).mem 3 4 = true)) ∧
    -- (3) Pure-Nat factorial base/inductive bounds & exact ceiling-log identity:
    (100 * 8 ^ 24 ≤ Nat.factorial 24 ∧
      (∀ b : Nat, 100 * 2 ^ b * 8 ^ (24 + b) ≤ Nat.factorial (24 + b)) ∧
      (∀ ℓ : Nat, Nat.clog 2 (2 ^ ℓ + 1) = ℓ + 1)) ∧
    -- (4) Irredundant pruning `|I_keep| ≤ |Γ|`:
    (∀ {X Y : Type} [Fintype X] [Fintype Y] {m : Nat} (fs : Fin m → X → Y → Bool),
      let keep := pruneDisjuncts fs (List.finRange m) []
      keep.Nodup ∧
      (∀ x y, (∃ i : Fin m, fs i x y = true) ↔ (∃ i ∈ keep, fs i x y = true)) ∧
      keep.length ≤ (disjPatternFamily fs).card) :=
  ⟨gavinsky23_lemma1_phi_counterexample_3x3,
   gavinsky23_lemma1_phi_counterexample_5x5,
   ⟨claim1_base_factorial_bound, claim1_step_factorial_bound, clog2_two_pow_add_one⟩,
   fun fs => pruneDisjuncts_length_le_patternCard fs⟩

/-! ## Section 2: Complete Patterned Nondeterminism & 3-Party Collapse Suite -/

/-- **Complete Gavinsky (2023) Theorem Suite (`gavinsky23_complete_patterned_suite`):**
Unifies all main quantitative and qualitative theorems from `arXiv:2311.02659` (`Lemma 1` excluded):
1. **Repaired `Claim 1` (`gavinsky23_repaired_claim1_hitting_set`):** pure-`Nat` hitting set
   bounded by `24 + Nat.clog 2 (|Γ| + 1)`.
2. **Repaired `Corollary 1` (`gavinsky23_corollary1_witness_search`):** deterministic witness
   extraction protocol in `psiCostBound k ℓ = 19000 * (k + 1)^2 * (ℓ + 1)^5` bits.
3. **Repaired `Lemma 2` (`gavinsky23_lemma2_patterned_collapse`, `PNP_rect`, `PNP`):**
   `HasPatternedDecompCost f k ℓ → HasCCCost f (psiCostBound k ℓ)`, `PNP` in `O((k + 1)^7)` bits,
   and `PNP_{rect}` in `O((k + 1)^5)` bits.
4. **`Theorem 1` (`gavinsky23_theorem1_exhaustive_search`, Protocol `Ξ`):**
   computes `{i : Fin m | fs i x y = true}` for arbitrary `m` (including `m ≫ 2 ^ ℓ`) in
   `xiCostBound k ℓ = 38000 * (k + 1)^2 * (ℓ + 1)^6` bits.
5. **`Theorem 2` (`gavinsky23_theorem2_listening_charlie`):**
   deterministic `(X ↔ Y) → Z` simulation in `xiCostBound k ℓ` bits from `(X, Z) ↔ (Y, Z)` cost
   `k` and `(X, Y) → Z` cost `ℓ`, plus bit-for-bit equivalence with interactive bit transcripts.
6. **Qualitative Class Collapses:**
   - Two-party (`PolylogCost` & `PolyBitCost`): `P^{cc} = PNP_{rect}^{cc} = PNP^{cc} =
     UP^{cc} ∩ coUP^{cc} = NP^{cc} ∩ coNP^{cc}`;
   - Three-party (`PolylogCost` & `PolyBitCost`): `(X ↔ Y) → Z ↔ ((X, Y) → Z) ∧ ((X, Z) ↔ (Y, Z))`.
-/
theorem gavinsky23_complete_patterned_suite :
    -- (1) Repaired Claim 1 (pure Nat hitting-set lemma):
    (∀ {m t : Nat}, 1 ≤ t → ∀ (Γ : Finset (Finset (Fin m))),
      (∀ γ ∈ Γ, γ.card ≤ 2 * t) →
      ∃ σ : Finset (Fin m),
        (∀ γ ∈ Γ, (γ ∩ σ).card ≤ 24 + Nat.clog 2 (Γ.card + 1)) ∧
        (Γ.filter fun γ => t ≤ γ.card).card ≤
          2 * (Γ.filter fun γ => t ≤ γ.card ∧ (γ ∩ σ).Nonempty).card) ∧
    -- (2) Repaired Corollary 1 (`O((k + 1)^2 (ℓ + 1)^5)` witness extraction):
    (∀ {X Y : Type} [Fintype X] [Fintype Y] {m k ℓ : Nat}
      (fs : Fin m → X → Y → Bool),
      (∀ i : Fin m, HasCCCost (fs i) k) →
      (disjPatternFamily fs).card ≤ 2 ^ ℓ →
      HasRelCCCost (fun x y o => match o with
        | some i => fs i x y = true
        | none => ∀ i : Fin m, fs i x y = false) (psiCostBound k ℓ)) ∧
    -- (3) Repaired Lemma 2 (two-parameter, `PNP ⊆ P`, `PNP_rect ⊆ P`):
    ((∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {k ℓ : Nat},
        HasPatternedDecompCost f k ℓ → HasCCCost f (psiCostBound k ℓ)) ∧
      (∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {k : Nat},
        HasPatternedCost f k → HasCCCost f (psiCostBound k k)) ∧
      (∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {k : Nat},
        HasRectPatternedCost f k → HasCCCost f (psiCostBound 2 k))) ∧
    -- (4) Theorem 1 (`Xi`, exhaustive witness search in `O((k + 1)^2 (ℓ + 1)^6)` for arbitrary `m`):
    (∀ {X Y : Type} [Fintype X] [Fintype Y] {m k ℓ : Nat}
      (fs : Fin m → X → Y → Bool),
      (∀ i : Fin m, HasCCCost (fs i) k) →
      (disjPatternFamily fs).card ≤ 2 ^ ℓ →
      HasCCCost (fun x y => disjPatternAt fs x y) (xiCostBound k ℓ)) ∧
    -- (5) Theorem 2 (listening-Charlie collapse & transcript equivalence):
    ((∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
        {g : X → Y → Z → Bool} {k ℓ : Nat},
        HasXZcommYZCost g k → HasXYtoZCost g ℓ →
        HasBroadcast3Cost g (xiCostBound k ℓ) ∧
          HasBroadcastTranscript3Cost g (xiCostBound k ℓ)) ∧
      (∀ {X Y Z α : Type} (g : X → Y → Z → α) (c : Nat),
        HasBroadcast3Cost g c ↔ HasBroadcastTranscript3Cost g c)) ∧
    -- (6) Qualitative 2-party & 3-party class collapses:
    ((∀ F : CommFamily,
        (InPcc F ↔ InRectPNPcc F) ∧
        (InPcc F ↔ InPNPcc F) ∧
        (InRectPNPcc F ↔ InPNPcc F) ∧
        (InPcc F ↔ InUPcc F ∧ InCoUPcc F) ∧
        (InPcc F ↔ InNPcc F ∧ InCoNPcc F)) ∧
      (∀ F : CommFamily,
        (InPccPolyBit F ↔ InRectPNPccPolyBit F) ∧ (InPccPolyBit F ↔ InPNPccPolyBit F)) ∧
      (∀ G : TripartiteFamily,
        (InBroadcast3cc G ↔ InBroadcastTranscript3cc G) ∧
        (InBroadcast3cc G ↔ InXYtoZcc G ∧ InXZcommYZcc G) ∧
        (InBroadcast3PolyBit G ↔ InXYtoZPolyBit G ∧ InXZcommYZPolyBit G))) :=
  ⟨fun ht Γ hle => gavinsky23_repaired_claim1_hitting_set ht Γ hle,
   fun fs hcc hΓ => gavinsky23_corollary1_witness_search fs hcc hΓ,
   ⟨fun h => gavinsky23_lemma2_patterned_collapse h,
    fun h => gavinsky23_pnp_to_pcc h,
    fun h => gavinsky23_rect_patterned_to_pcc h⟩,
   fun fs hcc hΓ => gavinsky23_theorem1_exhaustive_search fs hcc hΓ,
   ⟨fun hk hℓ => gavinsky23_theorem2_listening_charlie hk hℓ,
    hasBroadcast3Cost_iff_hasBroadcastTranscript3Cost⟩,
   ⟨gavinsky23_two_party_polylog_collapse,
    gavinsky23_two_party_polybit_collapse,
    gavinsky23_theorem2_polylog_collapse⟩⟩

/-! ## Section 3: Cross-Domain Communication, `RectDAG`, & `BinaryMachine` Bridges -/

/-- **Cross-Domain Bridges (`gavinsky23_anchors_and_binary_machine_bridge`):**
Connects Gavinsky (2023) seamlessly to existing `PNP.*` complexity infrastructure:
1. Full Babai–Frankl–Simon inclusion hierarchy (`bfs_inclusion_chain`) anchored jointly with
   `PNP_{rect}^{cc} = PNP^{cc} = P^{cc}` for every `F : CommFamily`;
2. Every collapsed deterministic protocol (`HasCCCost F c`) induces both a `RectDAG` of size at
   most `2 ^ (c + 1)` (`DetCommProtocol.toRectDAG`) and a monochromatic rectangle partition of size
   at most `2 ^ c` (`hasCCCost_implies_hasRectPartition`);
3. Physical clocked 3-symbol `BinaryMachine` bridge: single universal polynomial-time transducer
   `BMPolyTimeFn evalTranscriptTableUniform` evaluating encoded Charlie decoder lookup tables for
   every finite `Broadcast3Protocol X Y Z Bool`. -/
theorem gavinsky23_anchors_and_binary_machine_bridge :
    -- (1) Full BFS inclusion hierarchy + Gavinsky '23 patterned equality:
    (∀ F : CommFamily,
      (InPcc F → InZPPcc F) ∧ (InZPPcc F → InRPcc F) ∧ (InZPPcc F → InCoRPcc F) ∧
      (InRPcc F → InBPPcc F) ∧ (InCoRPcc F → InBPPcc F) ∧ (InBPPcc F → InMAcc F) ∧
      (InMAcc F → InAMcc F) ∧ (InAMcc F → InPi2cc F) ∧ (InMAcc F → InSigma2cc F) ∧
      (InPcc F ↔ InRectPNPcc F) ∧ (InPcc F ↔ InPNPcc F) ∧
      (InPcc F ↔ InUPcc F ∧ InCoUPcc F) ∧ (InPcc F ↔ InNPcc F ∧ InCoNPcc F)) ∧
    -- (2) Collapsed protocols yield RectDAGs of size ≤ 2^(ccCost + 1) & partitions ≤ 2^ccCost:
    ((∀ {X Y α : Type} {R : X → Y → α → Prop}
        (π : DetCommProtocol X Y α) (hsol : π.SolvesRel R),
        (π.toRectDAG hsol).size = 2 * π.leafCount - 1 ∧
        (π.toRectDAG hsol).size ≤ 2 ^ (π.ccCost + 1)) ∧
      (∀ {X Y α : Type} {F : X → Y → α} {c : Nat},
        HasCCCost F c → HasRectPartition F (2 ^ c))) ∧
    -- (3) Uniform clocked BinaryMachine protocol decoder evaluator:
    (PNP.HeytingFPBinaryBridge.BMPolyTimeFn evalTranscriptTableUniform ∧
      ∀ {X Y Z : Type} [Fintype Z] (P : Broadcast3Protocol X Y Z Bool) (x : X) (y : Y) (z : Z),
        evalTranscriptTableUniform
          (PNP.HeytingRefutationLattice.pairWord
            (encodeCharlieDecoderTable P) (encodeCharlieQuery P (P.msg.eval x y) z)) =
          [P.eval x y z]) :=
  ⟨fun F =>
      let b := bfs_inclusion_chain F
      let g := gavinsky23_two_party_polylog_collapse F
      ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2.1,
       b.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.1, g.1, g.2.1, g.2.2.2.1, g.2.2.2.2⟩,
   ⟨fun π hsol => π.toRectDAG_size_le hsol, hasCCCost_implies_hasRectPartition⟩,
   gavinsky23_heyting_bm_protocol_polytime⟩

/-! ## Section 4: Classical Complexity Barriers & Bounded-Arithmetic Bridge (Peano-Free) -/

/-- **Classical Barriers & Bounded-Arithmetic Bridge
(`gavinsky23_peano_free_classical_barriers_bridge`):**
Places Gavinsky (2023)'s unconditional communication collapses alongside the classical `P vs NP`
barriers and second-order bounded-arithmetic unprovability results under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`):
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` &
   `algebrization_prevents_p_eq_np_and_p_neq_np`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` plus Pich's `VTC⁰`
   and `VNC¹` conditional circuit lower-bound unprovability theorems. -/
theorem gavinsky23_peano_free_classical_barriers_bridge :
    -- (1) Relativization & Algebrization bidirectional separation:
    ((∀ L : List Bool → Bool,
        OracleComplexityClasses.InNPA CircuitClosureOracle.bstar L →
          OracleComplexityClasses.InPA CircuitClosureOracle.bstar L) ∧
      (OracleComplexityClasses.InNPA sepOracle (CircuitClosureOracle.satBool sepOracle) ∧
        ¬ OracleComplexityClasses.InPA (algExtOracle sepOracle)
          (CircuitClosureOracle.satBool sepOracle)) ∧
      (OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ OracleComplexityClasses.InPA sepOracle
          (CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    -- (2) Razborov–Rudich natural proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    -- (3) Unconditional V⁰ vs VTC⁰ vs VNC¹ witnessing contrast:
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- (4) Pich's VTC⁰ & VNC¹ PRF-conditional unprovability of superpolynomial circuit lower bounds:
    (∀ {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k),
      TC0PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
          ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
            (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
            (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
            ∀ (P : List Bool → Bool), InUniformTC0 P → LargeDensity (fun _ T => P T) invDenom →
            (∀ n ≥ n₀, ∀ T : List Bool, T.length = 2 ^ n → P T = true →
              satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                premForm = true) →
            IsEmpty (SecondOrderKPTProof .vtc0
              [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
               (cVar, circuitEncLenTerm nTerm sTerm)]
              [isPow2TableForm mVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
               premForm,
               circuitWellFormedForm cVar nTerm sTerm
                 (max (max nTerm.maxVar sTerm.maxVar)
                   (ttBitAtWord tVar mVar xVar nTerm pow2Term
                     (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
              [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
    (∀ {c d A k : Nat} {invDenom : Nat → Nat} (F : NC1PRF c d A k),
      NC1PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
          ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
            (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
            (∀ n ≥ n₀, nc1CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
            ∀ (P : List Bool → Bool), InUniformNC1 P → LargeDensity (fun _ T => P T) invDenom →
            (∀ n ≥ n₀, ∀ T : List Bool, T.length = 2 ^ n → P T = true →
              satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                premForm = true) →
            IsEmpty (SecondOrderKPTProof .vnc1
              [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
               (cVar, circuitEncLenTerm nTerm sTerm)]
              [isPow2TableForm mVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
               premForm,
               circuitWellFormedForm cVar nTerm sTerm
                 (max (max nTerm.maxVar sTerm.maxVar)
                   (ttBitAtWord tVar mVar xVar nTerm pow2Term
                     (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
              [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : NumTerm},
      nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
      nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
      nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : List Bool → Bool) (fBit : SigmaB0Form),
        fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : List Bool), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
          NC1RefutationResistant f s →
          IsEmpty (SecondOrderKPTProof .vnc1
            [(cVar, circuitEncLenTerm nTerm sTerm)]
            [circuitWellFormedForm cVar nTerm sTerm
               (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) :=
  ⟨⟨three_barriers_p_vs_np_synthesis.1.1,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.1.2⟩,
   razborov_rudich_natural_proofs_barrier,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant⟩

/-! ## Section 5: Strictly Isolated Peano-Conditional Synthesis Capstone -/

/-- **Isolated Peano-Conditional Grand Barrier Capstone
(`gavinsky23_patterned_comm_peano_capstone`):**
The sole declaration across all four `Gavinsky23` modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing:
1. Unconditional Gavinsky (2023) `Lemma 1` `3×3`/`5×5` refutations, `Corollary 1`
   (`O((k + 1)^2 (ℓ + 1)^5)`), `Theorem 1` (`O((k + 1)^2 (ℓ + 1)^6)`), `Theorem 2`
   listening-Charlie collapse, and `P^{cc} = PNP_{rect}^{cc} = PNP^{cc}`;
2. Constructive separation `¬ InPPoly diagonalHardLang` from
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`;
3. Conservativity separation `Peano ⊢ ClassLevelPolyAdvice` from
   `GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`; and
4. Four-barrier synthesis (`Relativization`, `Natural Proofs`, `Indirect Diagonalization`,
   `Williams / Meta-Complexity`) from `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
while leaving unrelativized `P vs NP` completely neutral and unresolved. -/
theorem gavinsky23_patterned_comm_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Headline Gavinsky '23 results (`Phi` refutations, `Lemma 2`, `Thm 1`, `Thm 2`, collapses):
    (phiRun false phiCounter3x3Rects 0 0 10 Finset.univ Finset.univ = false ∧
      phiRun true phiCounter5x5Rects 3 2 10 Finset.univ Finset.univ = false ∧
      (∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {k : Nat},
        HasRectPatternedCost f k → HasCCCost f (psiCostBound 2 k)) ∧
      (∀ {X Y : Type} [Fintype X] [Fintype Y] {m k ℓ : Nat}
        (fs : Fin m → X → Y → Bool),
        (∀ i : Fin m, HasCCCost (fs i) k) → (disjPatternFamily fs).card ≤ 2 ^ ℓ →
        HasCCCost (fun x y => disjPatternAt fs x y) (xiCostBound k ℓ)) ∧
      (∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
        {g : X → Y → Z → Bool} {k ℓ : Nat},
        HasXZcommYZCost g k → HasXYtoZCost g ℓ →
        HasBroadcast3Cost g (xiCostBound k ℓ)) ∧
      (∀ F : CommFamily, InPcc F ↔ InRectPNPcc F) ∧
      (∀ G : TripartiteFamily, InBroadcast3cc G ↔ InXYtoZcc G ∧ InXZcommYZcc G)) ∧
    -- (2) Repository-wide constructive separations & Peano conservativity:
    (¬ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice)) ∧
    -- (3) Four-barrier synthesis (Relativization, Natural Proofs, Indirect Diag., Williams):
    (OracleComplexityClasses.InPA OracleCounterexample.counterexampleOracle
        (CircuitClosureOracle.satBool OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  let hc := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hp := GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  let hb := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨gavinsky23_lemma1_phi_counterexample_3x3.2.2.2.2,
    gavinsky23_lemma1_phi_counterexample_5x5.2.2.2.2.2.2.1,
    gavinsky23_rect_patterned_to_pcc,
    gavinsky23_theorem1_exhaustive_search,
    fun hk hℓ => (gavinsky23_theorem2_listening_charlie hk hℓ).1,
    fun F => (gavinsky23_two_party_polylog_collapse F).1,
    fun G => (gavinsky23_theorem2_polylog_collapse G).2.1⟩,
   ⟨hc.2.1, hp.2.2.1.2.1⟩,
   ⟨hb.1.1.1, hb.1.1.2.2.2.2.2.2, hb.2.2.1.2.2, hb.2.2.2.1⟩⟩

end PNP.Gavinsky23PatternedCommAtlas

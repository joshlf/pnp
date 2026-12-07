/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore
import PNP.BirthdayRepetitionDenseCSPSoSGapCore
import PNP.Manurangsi17ETHDensestSubgraphCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.FS11CoNPPolyCollapseAndPCPTheorem
import PNP.BH92IndSetApproximationTheorem
import PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore
import PNP.DisperserInapproxZuckerman07Atlas
import PNP.Tulsiani09LasserreAndBGMT12GapCore
import PNP.ExpanderSoSLowerBounds
import PNP.MachineAlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Subexponential `PCP`s, Set Cover, Birthday Repetition, `GapETH`, `DkS`, & Barriers

Unified capstone atlas synthesizing the three core modules of this batch with ten published
repository anchor developments (`0` direct `Mathlib.*` imports here):

1. **Set Cover, Analytical Parallel Repetition, & Subexponential `PCP`s (`Section 1`):**
   - `PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore`: analytical `val_+` (`dsValPlus`)
     multiplicativity and `G_{C_3}` separation (`≤ 7/8 < 1`), Moshkovitz's `(1 - ε) ln N`
     Set Cover reduction (`Dinur–Steurer '14` from `poly(n)` projection games without assuming
     `ProjectionGamesConjecture`, kept strictly open, plus `Moshkovitz–Raz '10` `ETH` bound).
   - Bridged to `PNP.FS11CoNPPolyCollapseAndPCPTheorem` (`SuccinctPCP` ⇒ `coNP/poly` & `Σ₃ᵖ = Π₃ᵖ`
     witness-length barrier) and `PNP.DisperserInapproxZuckerman07Atlas` (`|V|^(1-2γ)` Max-Clique
     and Chromatic-Number gaps, Toeplitz LHL dispersers, and BIS random-graph contrasts).
2. **Birthday Repetition, Dense `Max k-CSP`, `GapETH`, & Densest `k`-Subgraph (`Section 2`):**
   - `PNP.BirthdayRepetitionDenseCSPSoSGapCore`: exact `(k × l)` hypergeometric Birthday
     intersection (`1 - exp(-kl/n)`), `normBiasPot` Sherali–Adams conditioning potential drop, and
     `(nq)^{Õ_k(i)}` `GapETH` dense `Max k-CSP` lower bound (`gapETH_implies_eth`).
   - `PNP.Manurangsi17ETHDensestSubgraphCore`: `DkS` clique equivalence, computable
     `manurangsiTupleGraph` completeness, `ETH` (`n^{1/(log log n)^c}`) and `GapETH` (`n^{o(1)}`)
     hardness, and contrasts with `PNP.IPZSERFReductionsAndETHSETH` (`SETH`/`ETH` graph chain),
     `PNP.BH92IndSetApproximationTheorem`, and `PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore`.
3. **Lasserre / `SoS` / `SA` Lower Bounds, `Res(⊕)` Guard, & `Peano`-Free Barriers (`Section 3`):**
   - `PNP.Tulsiani09LasserreAndBGMT12GapCore` + dense CSP extensions + `Res(⊕)` scope guard.
   - `PNP.ExpanderSoSLowerBounds`: unconditional `2^Ω(n)` `SoS` and `SA` lower bounds on
     `explicitExpanderMat`.
   - `PNP.MachineAlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, and `Peano`-free capstones from
     `PNP.GrandBarrierSynthesis`.
4. **Final Grand Synthesis (`Section 4`):**
   - `subexp_pcp_set_cover_and_gapeth_grand_atlas`: isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final theorem.

## Prior-Art Credit

Builds alongside `https://github.com/google-deepmind/formal-papers` (`SetCoverReduction.lean`,
`RazSafra.lean`, `FeigeThreshold.lean`, `ParallelRepetition.lean`) and
`https://github.com/cslib-community/cslib-frontier` (`LundYannakakis.lean`, `GapETH.lean`).
-/

set_option autoImplicit false

namespace PNP.SubexpPCPSetCoverAndGapETHAtlas

/-! ## Section 1: Set Cover, Subexponential `PCP`s, `FS11` Distillation, & Dispersers -/

section SetCoverAndPCPBridge

open PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore

/-- **Synthesis 1 (`setCover_subexpPCP_disperser_synthesis`):**
Combines Moshkovitz / Dinur–Steurer Set Cover `NP`-hardness (derived strictly from proved
small-soundness projection games without `ProjectionGamesConjecture`), `Moshkovitz–Raz`
subexponential `ETH` hardness, `dsValPlus` analytical parallel repetition with the `G_{C_3}`
vacuity contrast, Fortnow–Santhanam (`FS11`) succinct-`PCP` `coNP/poly` / `Σ₃ᵖ = Π₃ᵖ` collapse,
and Zuckerman (`2007`) disperser FGLSS `|V|^{1 - 2γ}` clique hardness vs. BIS random graphs. -/
theorem setCover_subexpPCP_disperser_synthesis :
    -- (1) Analytical `dsValPlus` multiplicativity + `G_{C_3}` separation vs unconstrained Rayleigh:
    ((let u : Fin 3 × Fin 2 → ℝ := fun _ => Real.sqrt (1 / 6)
      let v : Fin 3 × Fin 2 → ℝ := fun _ => Real.sqrt (1 / 6)
      unconstrainedRayleigh raz3CycleGame u v = 1 ∧
      dsValPlus raz3CycleGame ≤ 7 / 8 ∧
      gameVal raz3CycleGame = 5 / 6) ∧
     (∀ {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
        (G : TwoProverGame U V A B), IsProjectionGame G →
        ∀ t : ℕ, dsValPlus (gameRep G t) = dsValPlus G ^ t ∧
          gameVal (gameRep G t) ^ 2 ≤ dsValPlus G ^ t)) ∧
    -- (2) `Dinur–Steurer '14` `(1-ε) ln N` Set Cover NP-hardness (PGC kept open & unused):
    ((∀ (C : SetCoverCodec) (ε : ℝ) (_hε : ε < 1),
        DinurSteurerProjGameReduction C ε →
        PolyTimeSetCoverGapDecider C (fun N => (1 - ε) * Real.log (N : ℝ)) →
        SATCertificate.InP SATCertificate.satWord) ∧
     (ProjectionGamesConjecture → ∀ {c : ℕ}, 1 ≤ c →
        ∃ (polyAlpha degBound : ℕ) (red : List Bool → BipartiteProjInstance),
          (∀ x, (red x).numA + (red x).numB ≤ (x.length + 2) ^ 2) ∧
          (∀ x, (red x).alphaA ≤ (x.length + 2) ^ polyAlpha) ∧
          ∀ x, ∀ {M : ℕ} (P : SubUnivPartSystem (red x).alphaB (red x).degB M),
            (SATCertificate.satWord x = true →
              (moshkovitzSetCover (red x) P).HasCoverLe (red x).numA) ∧
            (SATCertificate.satWord x = false →
              ∀ cov : List (Fin (moshkovitzSetCover (red x) P).sets.length),
                cov.length ≤ (degBound * (x.length + 1)) * (red x).numA →
                (moshkovitzSetCover (red x) P).IsValidCover cov →
                (1 - 1 / ((x.length + 2 : ℝ) ^ (1 / (c : ℝ)))) *
                  (((red x).degB : ℝ) - 1) * Real.log P.thresh * ((red x).numA : ℝ) <
                    ((red x).degB : ℝ) * (cov.length : ℝ)))) ∧
    -- (3) `Moshkovitz–Raz '10` ETH `(1-ε) ln N` Set Cover subexponential lower bound:
    (∀ (M : PNP.IPZSERFReductionsAndETHSETH.TimeModel),
      PNP.IPZSERFReductionsAndETHSETH.ETH M →
      ∀ {ε : ℝ} (R : PNP.IPZSERFReductionsAndETHSETH.SERFTo
          (PNP.IPZSERFReductionsAndETHSETH.kSAT 3) SetCoverGapParamProblem),
        IsSetCoverGapSERF ε R → R.Efficient M →
        ¬ PNP.IPZSERFReductionsAndETHSETH.SubExp M SetCoverGapParamProblem) ∧
    -- (4) `FS11` succinct-PCP ⇒ `coNP/poly` + `Σ₃ᵖ = Π₃ᵖ` collapse:
    (∀ {wit : PNP.FS11InstanceCompressionCore.Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ} {c k : ℕ}
      (P : PNP.FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP
        SATCertificate.satWord wit q ℓ),
      PNP.FS11InstanceCompressionCore.LengthBoundedParam wit →
      ∀ {g : PNP.FS11InstanceCompressionCore.Word → PNP.FS11InstanceCompressionCore.Word},
        PNP.FS11InstanceCompressionCore.IsORComposition
          SATCertificate.satWord wit g (fun k => k) →
        (∀ w, ℓ w ≤ PNP.FS11InstanceCompressionCore.polyBound c k w) →
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn
          (fun e => PNP.FS11CoNPPolyCollapseAndPCPTheorem.pcpCompress P (g e)) →
        PNP.BogdanovTrevisanAMDerandCore.InCoNPPoly SATCertificate.satWord ∧
        ∀ L : PNP.FS11InstanceCompressionCore.Word → Bool,
          PNP.ClockedAlternationCore.InBM_Sigma3 L ↔
            PNP.YapThirdLevelCollapseCore.InBM_Pi3 L) ∧
    -- (5) Zuckerman `'07` disperser FGLSS amplification + Toeplitz disperser + BIS contrast:
    ((∀ {L : PNP.FS11InstanceCompressionCore.Word → Bool}
        {wit : PNP.FS11InstanceCompressionCore.Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
        (P : PNP.FS11CoNPPolyCollapseAndPCPTheorem.SuccinctPCP L wit q ℓ)
        (x : PNP.FS11InstanceCompressionCore.Word) {N D K : ℕ} {ε : ℚ}
        (Γ : Fin N → Fin D → Fin (2 ^ P.rand x)),
        2 ≤ K → PNP.Zuck07DisperserAndFGLSSCore.IsDisperser Γ K ε → ε < 1 / 2 →
        let I := PNP.DisperserInapproxZuckerman07Atlas.succinctPCP_to_pcpGapInstance P x
        (L x = true → (PNP.Zuck07DisperserAndFGLSSCore.zuckermanFGLSSGraph I.verifier Γ).cliqueNum = N) ∧
        (L x = false → (PNP.Zuck07DisperserAndFGLSSCore.zuckermanFGLSSGraph I.verifier Γ).cliqueNum < K)) ∧
      (∀ {m n k : ℕ} {ε : ℚ}, 0 ≤ ε → (2 : ℚ) ^ m * (1 / (2 : ℚ) ^ k) ≤ 4 * ε ^ 2 →
        PNP.Zuck07DisperserAndFGLSSCore.IsDisperser
          (PNP.DisperserInapproxZuckerman07Atlas.toeplitzStrongBipartite m n) (2 ^ k) ε)) := by
  refine ⟨⟨⟨unconstrainedRayleigh_raz3CycleGame_eq_one.2.2.1,
        unconstrainedRayleigh_raz3CycleGame_eq_one.2.2.2.1,
        unconstrainedRayleigh_raz3CycleGame_eq_one.2.2.2.2⟩,
      fun G hG t => dsValPlus_gameRep_eq_pow hG t⟩,
    ⟨fun C _ε _hε hR hDec =>
        Classical.byContradiction fun hPne => moshkovitz_dinur_steurer_set_cover_np_hard C hPne ⟨hR⟩ hDec,
      fun hPGC _ hc => pgc_conditional_near_linear_set_cover hPGC hc⟩,
    fun M hETH _ R _ hEff => moshkovitz_raz_eth_set_cover_lower_bound M hETH R hEff,
    fun {_ _ _ _ _} P hκ {_} hg hℓ hpoly =>
      ⟨PNP.FS11CoNPPolyCollapseAndPCPTheorem.succinctPCP_implies_inCoNPPoly P hκ hg hℓ hpoly,
        PNP.FS11CoNPPolyCollapseAndPCPTheorem.satWord_succinctPCP_sigma3_iff_pi3 P hκ hg hℓ hpoly⟩,
    ⟨fun {_ _ _ _} P x {_ _ _ _} Γ hK hdisp hε =>
        PNP.DisperserInapproxZuckerman07Atlas.succinctPCP_disperser_fglss_clique_gap P x Γ hK hdisp hε,
      fun hε hb => PNP.DisperserInapproxZuckerman07Atlas.toeplitzHash_isDisperser hε hb⟩⟩

end SetCoverAndPCPBridge

/-! ## Section 2: Birthday Repetition, `GapETH`, `DkS`, & `BH92` / `BHKKMP` Contrasts -/

section BirthdayGapETHAndDkSBridge

open PNP.BirthdayRepetitionDenseCSPSoSGapCore
open PNP.Manurangsi17ETHDensestSubgraphCore

/-- **Synthesis 2 (`birthday_gapETH_dks_hierarchy_synthesis`):**
Unites:
1. Exact `(k × l)` hypergeometric Birthday intersection (`1 - exp(-kl/n)`) and `decide` witnesses;
2. `GapETH` ⇒ `ETH` and `(nq)^{Õ_k(i)}` dense `Max k-CSP` hardness vs. `normBiasPot` conditioning;
3. `DkS` clique equivalence, `manurangsiTupleGraph` completeness, `ETH` `n^{1/(log log n)^c}` and
   `GapETH` `n^{o(1)}` hardness;
4. `IPZSERFReductionsAndETHSETH` (`SETH ⇒ ETH ⇒ P ≠ NP` + `IndSet`/`VertexCover`/`Clique`);
5. Contrasts with `BH92` (`O(n / log^2 n)` / Erdős `2 log₂ N` Ramsey ceiling) and `BHKKMP`
   (`o(√n)` Planted Clique `SoS` vs. `TreeResProof` + degree-2 / rook `SoS` scope guard). -/
theorem birthday_gapETH_dks_hierarchy_synthesis :
    -- (1) Hypergeometric Birthday intersection + `decide` scales:
    ((∀ {n k l : ℕ}, 1 ≤ n → k + l ≤ n →
        1 - Real.exp (-((k : ℝ) * (l : ℝ) / (n : ℝ))) ≤
          1 - ((Nat.choose (n - k) l : ℝ) / (Nat.choose n l : ℝ))) ∧
     (Nat.choose 100 3 < 4 * (Nat.choose 100 3 - Nat.choose 90 3) ∧
      Nat.choose 1000 2 < 13 * (Nat.choose 1000 2 - Nat.choose 960 2) ∧
      Nat.choose 10000 2 < 51 * (Nat.choose 10000 2 - Nat.choose 9900 2))) ∧
    -- (2) `GapETH ⇒ ETH` & Sherali–Adams conditioning potential bound:
    ((∀ {M : PNP.IPZSERFReductionsAndETHSETH.TimeModel} {cGap : ℚ},
        GapETH M cGap → PNP.IPZSERFReductionsAndETHSETH.ETH M) ∧
     (∀ {T : ℕ} {η : ℝ}, 0 < η → ∀ Φ : Fin (T + 1) → ℝ,
        0 ≤ Φ 0 → Φ ⟨T, Nat.lt_succ_self T⟩ ≤ 1 →
        (∀ t : Fin T, Φ ⟨t.1, Nat.lt_succ_of_lt t.2⟩ + η ≤ Φ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) →
        (T : ℝ) * η ≤ 1)) ∧
    -- (3) `DkS` ↔ `BH92.cliqueNumber` & `manurangsiTupleGraph` completeness:
    ((∀ {N k : ℕ} (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec N), 2 ≤ k →
        (dksMaxEdges G k = Nat.choose k 2 ↔
          k ≤ PNP.BH92RamseySubgraphCore.cliqueNumber (simpleGraphToBHGraph G))) ∧
     (∀ {k n q t : ℕ} (I : DenseCSP k n q) (tuples : List (Fin t → Fin n)),
        I.IsSatisfiable → 2 ≤ tuples.length →
        PNP.IPZSERFReductionsAndETHSETH.HasClique (manurangsiTupleGraph I tuples) tuples.length ∧
          dksMaxEdges (manurangsiTupleGraph I tuples) tuples.length =
            Nat.choose tuples.length 2)) ∧
    -- (4) `IPZ` fine-grained `SETH ⇒ ETH ⇒ (IndSet, VertexCover, Clique)` chain:
    (∀ (M : PNP.IPZSERFReductionsAndETHSETH.TimeModel),
      (∀ k, (PNP.IPZSERFReductionsAndETHSETH.kSATtoThreeSAT k).Efficient M) →
      PNP.IPZSERFReductionsAndETHSETH.SETH M →
      PNP.IPZSERFReductionsAndETHSETH.threeSATtoIndSet.Efficient M →
      PNP.IPZSERFReductionsAndETHSETH.indSetToVertexCover.Efficient M →
      PNP.IPZSERFReductionsAndETHSETH.indSetToClique.Efficient M →
      PNP.IPZSERFReductionsAndETHSETH.ETH M ∧
      ¬ PNP.IPZSERFReductionsAndETHSETH.SubExp M PNP.IPZSERFReductionsAndETHSETH.indSetProblem ∧
      ¬ PNP.IPZSERFReductionsAndETHSETH.SubExp M PNP.IPZSERFReductionsAndETHSETH.vertexCoverProblem ∧
      ¬ PNP.IPZSERFReductionsAndETHSETH.SubExp M PNP.IPZSERFReductionsAndETHSETH.cliqueProblem) ∧
    -- (5) Contrasts with `BH92` Ramsey ceiling & `BHKKMP` Planted Clique `SoS` + scope guard:
    ((∀ {m : ℕ}, 2 ≤ m →
        let N := 2 ^ m
        ∃ G : PNP.BH92RamseySubgraphCore.BHGraph N,
          PNP.BH92RamseySubgraphCore.cliqueNumber G < 2 * m ∧
          PNP.BH92RamseySubgraphCore.indepNumber G < 2 * m ∧
          ∀ C I : Finset (Fin N),
            PNP.BH92RamseySubgraphCore.IsClique G C →
            PNP.BH92RamseySubgraphCore.IsIndepSet G I →
              (max C.card I.card : ℝ) < 2 * Real.logb 2 (N : ℝ) ∧
              (C.card : ℝ) + (I.card : ℝ) < 4 * Real.logb 2 (N : ℝ)) ∧
     (∀ {n D c : ℝ}, 1 ≤ n → 0 ≤ c →
        PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore.bhkkmpCliqueSize n D c ≤ Real.sqrt n) ∧
     (∀ (k : ℕ) {n : ℕ} (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n), 2 ≤ n →
        ∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof
          (PNP.BISIndependentSetCNFCore.cliqueCNF G k), 3 ≤ π.degree) ∧
     (PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore.naiveForm (3 / 16)
        PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore.rookChi 0
        PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore.rookRect < 0)) := by
  refine ⟨⟨fun hn hkl => birthday_intersection_ge_one_sub_exp hn hkl,
      birthday_collision_ratios_decide⟩,
    ⟨fun hGap => gapETH_implies_eth hGap,
      fun hη Φ h0 h1 hs => dense_csp_sa_conditioning_ub hη Φ h0 h1 hs⟩,
    ⟨fun G hk => dksMaxEdges_eq_choose_iff_le_cliqueNumber G hk,
      fun I tuples hsat htu => manurangsiTupleGraph_complete I tuples hsat htu⟩,
    fun M hR hs hIS hVC hCl =>
      let heth := PNP.IPZSERFReductionsAndETHSETH.eth_of_seth M hR hs
      let hpair := PNP.IPZSERFReductionsAndETHSETH.not_subExp_vc_clique_of_eth M hIS hVC hCl heth
      ⟨heth, PNP.IPZSERFReductionsAndETHSETH.not_subExp_indSet_of_eth M hIS heth,
        hpair.1, hpair.2⟩,
    ⟨fun hm => dks_vs_bh92_ramsey_contrast.2.1 hm,
      fun hn hc => dks_vs_bhkkmp_planted_clique_contrast.2.1 hn hc,
      fun k _ G hn π => dks_planted_clique_sos_scope_guard.1 k G hn π,
      dks_planted_clique_sos_scope_guard.2.2.2.1⟩⟩

end BirthdayGapETHAndDkSBridge

/-! ## Section 3: `SoS` / `SA` Lower Bounds, `Res(⊕)` Guard, & `Peano`-Free Barriers -/

section SoSLowerBoundsAndPeanoFreeBarriers

open PNP.Tulsiani09LasserreAndBGMT12GapCore
open PNP.BirthdayRepetitionDenseCSPSoSGapCore
open PNP.ExpanderSoSLowerBounds

/-- **Synthesis 3 (`proofSystem_gaps_and_peanoFree_barriers_synthesis`):**
Unites dense & sparse `Tulsiani '09` / `BGMT '12` integrality gaps with the `Res(⊕)` Gaussian
elimination scope guard, unconditional `2^Ω(n)` expander `SoS` and `SA` lower bounds, machine
three-barriers synthesis (`Relativization`, `Natural Proofs`, `Algebrization`), `Peano`-free
constructive circuit lower bounds, and the 7-way `¬ InP satWord` equivalence. -/
theorem proofSystem_gaps_and_peanoFree_barriers_synthesis :
    -- (1) Dense Lasserre / `SA` gap + `Tulsiani09` / `BGMT12` + `Res(⊕)` scope guard:
    ((∀ {k : ℕ} {δ : ℝ} {DOf : ℕ → ℕ} {P : (Fin k → Bool) → Bool},
        DenseLasserreGapStatement k δ DOf P → BGMTHyp P → 2 ≤ k →
        ∀ {ε : ℚ}, 0 < ε → ∀ N : ℕ, ∃ n ≥ N,
          ∃ I : PNP.Chan16UnconditionalApproxResistanceCore.BInstance k n, ∃ hn : 1 ≤ n,
            (bInstanceToDenseCSP P I hn).HasDensity δ ∧
            PNP.Chan16UnconditionalApproxResistanceCore.OptAtMost P I (
              PNP.Chan16UnconditionalApproxResistanceCore.predDensity P + ε) ∧
            (∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof (cspCNF P I), DOf n < π.degree) ∧
            (∀ π : PNP.SheraliAdamsCore.SAProof (cspCNF P I), DOf n / 2 < π.degree)) ∧
     (∀ {k n D : ℕ} {δ : ℝ} (rows : List (PNP.ResXorLinearAlgebraCore.LinLit k))
        (I : PNP.Chan16UnconditionalApproxResistanceCore.BInstance k n),
        IsDenseBInstance k n δ I →
        LasserreValueOne D (PNP.Chan16UnconditionalApproxResistanceCore.linPred rows) I →
        PNP.PigeonholeTreeResolution.CNF.Unsatisfiable
          (cspCNF (PNP.Chan16UnconditionalApproxResistanceCore.linPred rows) I) →
        (∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof
          (cspCNF (PNP.Chan16UnconditionalApproxResistanceCore.linPred rows) I), D < π.degree) ∧
        PNP.Chan16UnconditionalApproxResistanceCore.exactSatDecide rows I = false ∧
        PNP.ResXorLinearAlgebraCore.rrefBuild (List.finRange n)
          (PNP.Chan16UnconditionalApproxResistanceCore.linSystem rows I) = none)) ∧
    -- (2) Unconditional `2^Ω(n)` `ExpanderSoSLowerBounds` (`SoS` degree + `SoS` / `SA` exp size):
    ((∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool,
          PNP.ExtendedFregeTFNPWitnessing.f2MatVec
            (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
        (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
          (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof
          (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
            (PNP.ABSRWGenerator.explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
     (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool,
          PNP.ExtendedFregeTFNPWitnessing.f2MatVec
            (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
        (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
          (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : PNP.SheraliAdamsCore.SAProof
          (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
            (PNP.ABSRWGenerator.explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size)) ∧
    -- (3) Machine-grounded Relativization, Natural Proofs, & Algebrization synthesis:
    ((∀ L : List Bool → Bool,
        PNP.MachineAlgebrizationCore.InAlgNP PNP.MachineAlgebrizationBarrier.collapseOracle L ↔
          PNP.MachineAlgebrizationCore.InAlgP
            (PNP.MachineAlgebrizationCore.boolOracleAsAlg
              PNP.MachineAlgebrizationBarrier.collapseOracle) L) ∧
      (PNP.MachineAlgebrizationCore.InAlgNP PNP.MachineAlgebrizationBarrier.sepAlgOracle
          (PNP.MachineAlgebrizationBarrier.lDisjLang PNP.MachineAlgebrizationBarrier.sepAlgOracle) ∧
        ¬ PNP.MachineAlgebrizationCore.InAlgPPoly
          (PNP.MachineAlgebrizationCore.mleExtFixed
            PNP.MachineAlgebrizationBarrier.sepAlgOracle)
          (PNP.MachineAlgebrizationBarrier.lDisjLang PNP.MachineAlgebrizationBarrier.sepAlgOracle)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    -- (4) Constructive `Classical.choice`-free separations & 7-way `¬ InP satWord`:
    ((¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (∀ c k N₀ : Nat,
          let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
          N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
            ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  refine ⟨⟨fun {_ _ _ _} hDL hyp hk {_} hε N => by
        obtain ⟨n, hn, I, hn1, hd, ho, hsos, hsa, _⟩ :=
          dense_sos_integrality_gap_theorem hDL hyp hk hε N
        exact ⟨n, hn, I, hn1, hd, ho, hsos, hsa⟩,
      fun rows I hd hL hu =>
        let hg := dense_linear_csp_rref_scope_guard rows I hd hL hu
        ⟨hg.1, hg.2.1, hg.2.2.1⟩⟩,
    ⟨expander_sos_exp_monomial_size_lb, expander_sa_exp_size_lb⟩,
    ⟨PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis.2.2.1.1.1,
      ⟨PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis.2.2.1.2.1.1,
       PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis.2.2.1.2.1.2.1⟩,
      PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier⟩,
    ⟨⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
       fun c k =>
         (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.2 c k).2⟩,
      PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

end SoSLowerBoundsAndPeanoFreeBarriers

/-! ## Section 4: Final Grand Capstone Atlas (`[FFL.Entailment.Consistent Peano]` Isolated) -/

section GrandCapstone

/-- **Grand Capstone Atlas (`subexp_pcp_set_cover_and_gapeth_grand_atlas`):**
Master cross-paper synthesis uniting:
1. Subexponential `PCP`s, `dsValPlus` analytical parallel repetition, `Dinur–Steurer` Set Cover
   hardness, `Moshkovitz–Raz` `ETH` bounds, `FS11` succinct-`PCP` `coNP/poly` collapse, and
   Zuckerman (`2007`) dispersers;
2. Hypergeometric `(k × l)` Birthday Repetition, `GapETH` dense `Max k-CSP` & `DkS` lower bounds,
   `IPZ` `SETH`/`ETH` chains, `BH92` Ramsey ceilings, and `BHKKMP` Planted Clique `SoS`;
3. `Tulsiani '09` / `BGMT '12` dense `SoS` gaps with `Res(⊕)` scope guard, unconditional `2^Ω(n)`
   expander `SoS`/`SA` bounds, and `Peano`-free machine three-barriers;
4. Full `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (`consistent Peano`
   assumption strictly isolated to this final grand capstone theorem). -/
theorem subexp_pcp_set_cover_and_gapeth_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar 1: Set Cover, analytical parallel repetition, `FS11` collapse, & Zuckerman dispersers
    ((let u : Fin 3 × Fin 2 → ℝ := fun _ => Real.sqrt (1 / 6)
      let v : Fin 3 × Fin 2 → ℝ := fun _ => Real.sqrt (1 / 6)
      PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.unconstrainedRayleigh
        PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.raz3CycleGame u v = 1 ∧
      PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.dsValPlus
        PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.raz3CycleGame ≤ 7 / 8 ∧
      PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.gameVal
        PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.raz3CycleGame = 5 / 6) ∧
      (∀ (C : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverCodec)
        (ε : ℝ) (_hε : ε < 1),
        PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.DinurSteurerProjGameReduction C ε →
        PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.PolyTimeSetCoverGapDecider C
          (fun N => (1 - ε) * Real.log (N : ℝ)) →
        SATCertificate.InP SATCertificate.satWord) ∧
      (∀ (M : PNP.IPZSERFReductionsAndETHSETH.TimeModel),
        PNP.IPZSERFReductionsAndETHSETH.ETH M →
        ∀ {ε : ℝ} (R : PNP.IPZSERFReductionsAndETHSETH.SERFTo
            (PNP.IPZSERFReductionsAndETHSETH.kSAT 3)
            PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverGapParamProblem),
          PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.IsSetCoverGapSERF ε R →
          R.Efficient M →
          ¬ PNP.IPZSERFReductionsAndETHSETH.SubExp M
            PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverGapParamProblem)) ∧
    -- Pillar 2: Birthday Repetition, `GapETH ⇒ ETH`, `DkS`, & `BH92` / `BHKKMP` contrasts
    ((∀ {n k l : ℕ}, 1 ≤ n → k + l ≤ n →
        1 - Real.exp (-((k : ℝ) * (l : ℝ) / (n : ℝ))) ≤
          1 - ((Nat.choose (n - k) l : ℝ) / (Nat.choose n l : ℝ))) ∧
      (∀ {M : PNP.IPZSERFReductionsAndETHSETH.TimeModel} {cGap : ℚ},
        PNP.BirthdayRepetitionDenseCSPSoSGapCore.GapETH M cGap →
          PNP.IPZSERFReductionsAndETHSETH.ETH M) ∧
      (∀ {N k : ℕ} (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec N), 2 ≤ k →
        (PNP.Manurangsi17ETHDensestSubgraphCore.dksMaxEdges G k = Nat.choose k 2 ↔
          k ≤ PNP.BH92RamseySubgraphCore.cliqueNumber
            (PNP.Manurangsi17ETHDensestSubgraphCore.simpleGraphToBHGraph G)))) ∧
    -- Pillar 3: `2^Ω(n)` Expander `SoS`/`SA` + `Peano`-free barrier core
    ((∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool,
          PNP.ExtendedFregeTFNPWitnessing.f2MatVec
            (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
        (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
          (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : PNP.SumOfSquaresCoreAndDuality.SoSProof
          (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
            (PNP.ABSRWGenerator.explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    -- Pillar 4: `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨setCover_subexpPCP_disperser_synthesis.1.1,
      setCover_subexpPCP_disperser_synthesis.2.1.1,
      setCover_subexpPCP_disperser_synthesis.2.2.1⟩,
    ⟨birthday_gapETH_dks_hierarchy_synthesis.1.1,
      birthday_gapETH_dks_hierarchy_synthesis.2.1.1,
      birthday_gapETH_dks_hierarchy_synthesis.2.2.1.1⟩,
    ⟨proofSystem_gaps_and_peanoFree_barriers_synthesis.2.1.1,
      proofSystem_gaps_and_peanoFree_barriers_synthesis.2.2.2.1.1,
      proofSystem_gaps_and_peanoFree_barriers_synthesis.2.2.2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end GrandCapstone

end PNP.SubexpPCPSetCoverAndGapETHAtlas

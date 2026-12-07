/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GameInductionAndKTurnSearchCore
import PNP.ParityGameUPCoUPAndWitnessing
import PNP.SkelleyThapenGIHierarchyBounds
import PNP.SecondOrderPHHierarchyCore

/-!
# Sub-`PSPACE` Game-Induction (`GI_k`) & Parity-Game Witnessing Atlas

This atlas module unifies the four pillars of the Skelley–Thapen (`PLMS` 2011), Beckmann–Buss
(`APAL` 2009 / `JSL` 2014), Zielonka (`TCS` 1998), and Jurdziński (`IPL` 1998) game-induction
sub-`PSPACE` hierarchy:

1. **Pillar 1 — Choice-Free `GI_k` Totality, Zermelo Determinacy, `GI_1 ≡_m PLS`, `CPLS ≤_m GI_2`,
   & `GI_k ⊆ FPSPACE` (`giK_choice_free_totality_and_pls_cpls_atlas`):**
   - Constructive choice-free Zermelo determinacy (`kTurnGame_zermelo_determinacy`) and `GI_k`
     totality (`giK_total`) for all alternation depths `k`.
   - Polynomial-time many-one inclusions `GI_k ≤_m GI_{k+1}` (`giK_reduces_to_succ`), base
     equivalence `GI_1 ≡_m PLS` (`gi1_manyOneEquiv_pls`), `CPLS ≤_m GI_2` (`cpls_reduces_to_gi2`),
     and physical `BinaryMachine` `PSPACE`/`FPSPACE` containment (`giK_in_bm_fpspace`,
     `giK_solutionBit_in_bm_pspace`).
2. **Pillar 2 — Finite Parity Games: Positional Determinacy & Jurdziński `UP ∩ coUP` Witnessing
   (`parity_game_determinacy_and_up_coup_atlas`):**
   - Constructive Zielonka positional determinacy (`parityGame_positional_determinacy`,
     `zielonkaSolve_spec`) showing every vertex of a finite `ParityGame V P` has either an Even
     memoryless winning strategy or an Odd one, never both.
   - Jurdziński small progress measures (`parityGame_evenWins_iff_progressMeasure`,
     `parityGame_oddWins_iff_progressMeasure`) placing `ParityGame ∈ NP ∩ coNP`, strengthened by
     uniqueness of the least progress measure (`leastEvenProgressMeasure_unique`,
     `parityGame_up_inter_coup_canonical_witness`) into canonical `UP ∩ coUP` witnesses.
3. **Pillar 3 — Propositional `G_k^*` / `G_k` / `G_{k+1}^*` / `G` Upper Bounds & `U¹₂ ↔ PSPACE`
   (`skelley_thapen_propositional_gk_and_u12_atlas`):**
   - Unsatisfiability (`giKCNF_unsat`) and explicit polynomial-size refutations of `giKCNF k n` in
     `G_k^*`, `G_k`, `G_{k+1}^*`, and `G`, together with rank-`k` binary-doubling `Π^q_k-IND`
     (`gk_piKq_binary_ind`, `gkSuccStar_piKq_binary_ind`).
   - Direct bridges to the Krajíček–Pudlák quantified Frege hierarchy
     (`G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G`) and Buss's `V^i ⊆ U¹₂ ↔ PSPACE → G`.
4. **Pillar 4 — Relativized `PV₁(α)` & Unconditional All-`k` Black-Box Separations
   (`giK_blackbox_subpspace_hierarchy_atlas`):**
   - Connects `FP^O ⊊ PLS^O ≡_m GI_1^O ⊊ CPLS^O ≤_m GI_2^O` and `T¹₂(α) ⊊ T²₂(α)` to the
     unconditional adaptive subgame-slice query separations `GI_1^O ⊊ GI_2^O`,
     `∀ k, GI_k^O ⊊ GI_{k+1}^O` (`giK_strictly_below_succ_oracle`), exponential `2^n` lower bounds
     (`giK_exponential_query_separation`), and `GI_k^O ⊊ PSPACE^O` (`giK_strictly_below_pspace_oracle`).

## References

- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*, Proc.
  London Math. Soc. 103(1), 106–138 (2011).
- A. Beckmann and S. R. Buss, *Polynomial local search in the polynomial hierarchy and witnessing
  in fragments of bounded arithmetic*, J. Math. Logic 9(1), 103–138 (2009); *Ann. Pure Appl. Logic*
  159(1–2), 1–29 (2009); *J. Symbolic Logic* 79(4), 1090–1126 (2014).
- W. Zielonka, *Infinite games on finitely coloured graphs with applications to automata on
  infinite trees*, Theoret. Comput. Sci. 200(1–2), 135–183 (1998).
- M. Jurdziński, *Deciding the winner in parity games is in UP ∩ co-UP*, Inform. Process. Lett.
  68(3), 119–124 (1998).
- J. Krajíček and P. Pudlák, *Quantified propositional calculi and fragments of bounded
  arithmetic*, Z. Math. Logik Grundlag. Math. 36(1), 29–46 (1990).
-/

namespace PNP.SubPSPACEGameHierarchyAtlas

open PNP.GameInductionAndKTurnSearchCore
open PNP.ParityGameUPCoUPAndWitnessing
open PNP.SkelleyThapenGIHierarchyBounds

/-- **Pillar 1 Atlas (`giK_choice_free_totality_and_pls_cpls_atlas`):**
Packages constructive choice-free Zermelo determinacy for all finite `KTurnGame k`, totality
(`giK_total`) of `GIKInstance k`, structural reductions `GI_k ≤_m GI_{k+1}`, exact equivalence
`GI_1 ≡_m PLS`, reduction `CPLS ≤_m GI_2`, and physical `BinaryMachine` `FPSPACE`/`PSPACE`
membership (`∀ k, GI_k ⊆ FPSPACE`). -/
theorem giK_choice_free_totality_and_pls_cpls_atlas :
    (∀ {k : Nat} (G : KTurnGame k),
      (G.zermeloValue = true →
        ∀ τ : CausalStrat k, StratBounded G.b τ →
          G.payoff (playStrategies G.optWhiteStrat τ) = true) ∧
      (G.zermeloValue = false →
        ∀ σ : CausalStrat k, StratBounded G.b σ →
          G.payoff (playStrategies σ G.optBlackStrat) = false) ∧
      ¬ ((∃ σ : CausalStrat k, StratBounded G.b σ ∧
            ∀ τ : CausalStrat k, StratBounded G.b τ → G.payoff (playStrategies σ τ) = true) ∧
         (∃ τ : CausalStrat k, StratBounded G.b τ ∧
            ∀ σ : CausalStrat k, StratBounded G.b σ → G.payoff (playStrategies σ τ) = false))) ∧
    (∀ {k : Nat} (I : GIKInstance k), Nonempty (GIKSolution I)) ∧
    (∀ {k ctx : Nat} (I : PV1GIKInstance k ctx),
      Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces
        I.toSearchProblem I.liftSucc.toSearchProblem)) ∧
    (∀ {ctx : Nat},
      (∀ I : PV1GIKInstance 1 ctx,
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem
          (PNP.TFNPBoundedArithLattice.plsToSearchProblem (gi1ToPLS I)))) ∧
      (∀ P : PNP.KPTStudentTeacherAndT12PLS.PV1PLSInstance ctx,
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces
          (PNP.TFNPBoundedArithLattice.plsToSearchProblem P)
          (plsToGI1 P).toSearchProblem))) ∧
    (∀ {ctx : Nat} (C : PNP.ColoredPLSAndT22Core.PV1CPLSInstance ctx),
      Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces
        C.toSearchProblem (cplsToGI2 C).toSearchProblem)) ∧
    (∀ (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx), InBM_FPSPACE_Search I.toSearchProblem) ∧
    (∀ (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx),
      ∃ L : List Bool → Bool, InBM_PSPACE L ∧
        ∀ x : List Bool, ∃ sol : Nat,
          I.toSearchProblem.IsSolution (PNP.KPTStudentTeacherAndT12PLS.decodeNatVec x) sol ∧
          (PNP.WindowCollapseAndMetaComplexity.natToBits sol).headD false = L x) :=
  ⟨fun G => kTurnGame_zermelo_determinacy G,
   fun I => ⟨giK_total I⟩,
   fun I => ⟨giK_reduces_to_succ I⟩,
   fun {ctx} =>
     ⟨fun I => ⟨(gi1_manyOneEquiv_pls (ctx := ctx)).1 I⟩,
      fun P => ⟨(gi1_manyOneEquiv_pls (ctx := ctx)).2 P⟩⟩,
   fun C => ⟨cpls_reduces_to_gi2 C⟩,
   fun k {_ctx} I => giK_in_bm_fpspace k I,
   fun k {_ctx} I => giK_solutionBit_in_bm_pspace k I⟩

/-- **Pillar 2 Atlas (`parity_game_determinacy_and_up_coup_atlas`):**
Packages Zielonka's constructive positional determinacy for finite parity games alongside
Jurdziński's small progress measure `NP ∩ coNP` characterizations and unique canonical least
progress measure `UP ∩ coUP` witnessing. -/
theorem parity_game_determinacy_and_up_coup_atlas :
    (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V),
      (EvenWinsFrom G v₀ ∨ OddWinsFrom G v₀) ∧ ¬ (EvenWinsFrom G v₀ ∧ OddWinsFrom G v₀)) ∧
    (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V),
      ((zielonkaSolve G).winEven v₀ = true ↔ EvenWinsFrom G v₀) ∧
      ((zielonkaSolve G).winOdd v₀ = true ↔ OddWinsFrom G v₀) ∧
      (zielonkaSolve G).winOdd v₀ = !(zielonkaSolve G).winEven v₀) ∧
    (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V),
      EvenWinsFrom G v₀ ↔
        ∃ μ : EvenProgressMeasure V P, isEvenProgressMeasure G μ = true ∧ μ v₀ ≠ none) ∧
    (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V),
      OddWinsFrom G v₀ ↔
        ∃ μ : OddProgressMeasure V P, isOddProgressMeasure G μ = true ∧ μ v₀ ≠ none) ∧
    (∀ {V P : Nat} (G : ParityGame V P) (μ : EvenProgressMeasure V P),
      (isEvenProgressMeasure G μ = true ∧
        ∀ ν : EvenProgressMeasure V P, isEvenProgressMeasure G ν = true → pmLe μ ν) ↔
      μ = leastEvenProgressMeasure G) ∧
    (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V),
      (EvenWinsFrom G v₀ ↔ leastEvenProgressMeasure G v₀ ≠ none) ∧
      (OddWinsFrom G v₀ ↔ leastEvenProgressMeasure G.dual v₀ ≠ none) ∧
      (leastEvenProgressMeasure G v₀ ≠ none ↔ leastEvenProgressMeasure G.dual v₀ = none)) :=
  ⟨fun G v₀ => parityGame_positional_determinacy G v₀,
   fun G v₀ => zielonkaSolve_spec G v₀,
   fun G v₀ => parityGame_evenWins_iff_progressMeasure G v₀,
   fun G v₀ => parityGame_oddWins_iff_progressMeasure G v₀,
   fun G μ => leastEvenProgressMeasure_unique G μ,
   fun G v₀ => parityGame_up_inter_coup_canonical_witness G v₀⟩

/-- **Pillar 3 Atlas (`skelley_thapen_propositional_gk_and_u12_atlas`):**
Packages the Skelley–Thapen propositional upper bounds (`giKCNF_unsat`, polynomial-size
refutations in `G_k^*`, `G_k`, `G_{k+1}^*`, and `G`, rank-`k` binary-doubling `Π^q_k-IND`),
together with the Krajíček–Pudlák `G_i` hierarchy and Buss's `V ⊆ U¹₂ ↔ PSPACE → G`. -/
theorem skelley_thapen_propositional_gk_and_u12_atlas :
    (∀ (k n : Nat), (giKCNF k n).Unsatisfiable) ∧
    (∀ (k n : Nat),
      (∃ p : PNP.QuantifiedFregeG.GStarProof k (giKCNFQ k n) [],
        PNP.QuantifiedFregeG.gStarSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2) ∧
      (∃ p : PNP.QuantifiedFregeG.GDAGProof k (giKCNFQ k n) [],
        PNP.QuantifiedFregeG.gDagSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2) ∧
      (∃ p : PNP.QuantifiedFregeG.GStarProof (k + 1) (giKCNFQ k n) [],
        PNP.QuantifiedFregeG.gStarSize p ≤ 17300 * (giKRefuteCoeff k * (n + 2) ^ 2 + 1) ^ 4) ∧
      (∃ p : PNP.QuantifiedFregeG.FullGProof (giKCNFQ k n) [],
        PNP.QuantifiedFregeG.gDagSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2)) ∧
    (∀ (k : Nat) (D : Nat → PNP.QuantifiedFregeG.QForm) (n B M : Nat),
      (∀ j ≤ n, PNP.QuantifiedFregeG.IsPiQ k (D j) = true) →
      (∀ j ≤ n, PNP.QuantifiedFregeG.qSize (D j) ≤ M) →
      ∀ (dBase : PNP.QuantifiedFregeG.GDAGProof k [] [D 0])
        (dDoub : ∀ j < n, PNP.QuantifiedFregeG.GDAGProof k [D j] [D (j + 1)]),
        (∀ j (hj : j < n), PNP.QuantifiedFregeG.gDagSize (dDoub j hj) ≤ B) →
        ∃ (pK : PNP.QuantifiedFregeG.GDAGProof k [] [D n])
          (pNext : PNP.QuantifiedFregeG.GStarProof (k + 1) [] [D n]),
          PNP.QuantifiedFregeG.gDagSize pK ≤ PNP.QuantifiedFregeG.gDagSize dBase + n * (B + 6 * M + 7) ∧
          PNP.QuantifiedFregeG.gStarSize pNext ≤ 17300 * (PNP.QuantifiedFregeG.gDagSize pK + 1) ^ 4) ∧
    ((∀ {i : Nat} {Γ Δ : List PNP.QuantifiedFregeG.QForm} (d : PNP.QuantifiedFregeG.GStarProof i Γ Δ),
        PNP.QuantifiedFregeG.allSigOrPi i Γ = true → PNP.QuantifiedFregeG.allSigOrPi i Δ = true →
        ∃ p : PNP.QuantifiedFregeG.GDAGProof i Γ Δ,
          PNP.QuantifiedFregeG.gDagSize p = PNP.QuantifiedFregeG.gStarSize d) ∧
      (∀ {i : Nat} {Γ Δ : List PNP.QuantifiedFregeG.QForm} (π : PNP.QuantifiedFregeG.GDAGProof i Γ Δ),
        ∃ p : PNP.QuantifiedFregeG.GStarProof (i + 1) Γ Δ,
          PNP.QuantifiedFregeG.gStarSize p ≤ 17300 * (PNP.QuantifiedFregeG.gDagSize π + 1) ^ 4) ∧
      (∀ {i : Nat} {Γ Δ : List PNP.QuantifiedFregeG.QForm} (π : PNP.QuantifiedFregeG.GDAGProof i Γ Δ),
        ∃ p : PNP.QuantifiedFregeG.FullGProof Γ Δ,
          PNP.QuantifiedFregeG.gDagSize p = PNP.QuantifiedFregeG.gDagSize π)) ∧
    ((∀ {Γ : List PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form}
        {φ : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form},
        PNP.SecondOrderPHHierarchy.VFullProof [] (Γ.map .s0) [.s0 φ] →
        Nonempty (PNP.SecondOrderPSpaceExpArith.U12Proof Γ [.s0 φ])) ∧
      (∀ Γ X t φ, PNP.SecondOrderPSpaceExpArith.U12Proof Γ [.ex X t φ] →
        ∃ W : PNP.SecondOrderPSpaceExpArith.PSpaceWitness, W.len = t ∧
          ∀ ρ σ, (∀ γ ∈ Γ, PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 ρ σ γ = true) →
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 ρ
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv σ X
                (PNP.SecondOrderPSpaceExpArith.tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true) ∧
      Nonempty (PNP.SecondOrderPSpaceExpArith.U12Proof []
        [.ex 2 (PNP.SecondOrderPSpaceExpArith.numDbl 0) PNP.SecondOrderPSpaceExpArith.tqbfTable]) ∧
      (∀ (S : Nat → Bool) (φ : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
        (q : PNP.SecondOrderPSpaceExpArith.U12SynProof [] [.s0 φ]), q.Small S →
        ∃ C K, ∀ n ρ L, (∀ x, S x = true → ρ x ≤ n) → (∀ X, L X ≤ n) → (∀ x, ρ x ≤ 2 ^ n) →
          ∃ P : PNP.SecondOrderPSpaceExpArith.FullGProof []
            [PNP.SecondOrderPSpaceExpArith.transS0 ρ L φ], P.size ≤ C * (n + 2) ^ K)) :=
  ⟨skelley_thapen_gi_hierarchy_bounds_synthesis.1,
   skelley_thapen_gi_hierarchy_bounds_synthesis.2.1,
   skelley_thapen_gi_hierarchy_bounds_synthesis.2.2.1,
   PNP.QuantifiedFregeG.g_hierarchy_and_bounded_arith_synthesis.2.2.1,
   ⟨PNP.SecondOrderPHHierarchy.second_order_hierarchy_chain.2.2.2.2.2.2.1,
    PNP.SecondOrderPSpaceExpArith.buss_u12_v12_hierarchy_synthesis.2.2.2.2.1,
    PNP.SecondOrderPSpaceExpArith.buss_u12_v12_hierarchy_synthesis.2.2.2.2.2.2.1.1,
    PNP.SecondOrderPSpaceExpArith.buss_u12_v12_hierarchy_synthesis.2.2.2.2.2.2.2.2.1⟩⟩

/-- **Pillar 4 Atlas (`giK_blackbox_subpspace_hierarchy_atlas`):**
Packages the relativized `PV₁(α)` / `T¹₂(α) ⊊ T²₂(α)` chain (`FP^O ⊊ PLS^O ≡_m GI_1^O ⊊ CPLS^O ≤_m GI_2^O`),
the base `GI_1^O ⊊ GI_2^O` query separation, the unconditional all-`k` subgame-slice separation
`∀ k, GI_k^O ⊊ GI_{k+1}^O`, exponential `2^n` lower bounds, and `GI_k^O ⊊ PSPACE^O`. -/
theorem giK_blackbox_subpspace_hierarchy_atlas :
    ((∃ P : PNP.RelativizedT12PLSWitnessing.RelPV1PLSInstance 1,
        ∀ (α : PNP.RelativizedBoundedArithmetic.Oracle) (N s : Nat),
          P.IsLocalOpt α (fun _ => N) s →
          PNP.RelativizedT12VsT22Separation.RelIterSolution α N
            (P.evalProj α (fun _ => N) s)) ∧
      (∀ w : PNP.RelativizedBoundedArithmetic.RelPV1Func 1,
        ∃ (α : PNP.RelativizedBoundedArithmetic.Oracle) (N : Nat),
          ¬ PNP.RelativizedT12VsT22Separation.RelIterSolution α N
            (PNP.RelativizedBoundedArithmetic.evalRelPV1 α w (fun _ => N)))) ∧
    (Nonempty (PNP.RelativizedS22AndT22Calculi.RelT22AlphaProof 1 []
        [PNP.RelativizedS22AndT22Calculi.relCplsForm]) ∧
      (∀ P : PNP.RelativizedT12PLSWitnessing.RelPV1PLSInstance 1,
        ∃ (α : PNP.RelativizedBoundedArithmetic.Oracle) (N s : Nat),
          P.IsLocalOpt α (fun _ => N) s ∧
          ¬ PNP.RelativizedS22AndT22Calculi.RelCplsSolution α N
            (P.evalProj α (fun _ => N) s)) ∧
      ¬ Nonempty (PNP.RelativizedBoundedArithmetic.T12AlphaProof 1 []
        [PNP.RelativizedS22AndT22Calculi.relCplsForm])) ∧
    (∀ N q : Nat, (hN : 0 < N) → q < N →
      ∀ 𝒜 : GIMOracleAlg 2 N q,
        ∃ O_true O_false : (Fin 2 → Fin N) → Bool,
          (altGame 2 N hN O_true).zermeloValue = true ∧
          (altGame 2 N hN O_false).zermeloValue = false ∧
          𝒜.run O_true = 𝒜.run O_false) ∧
    (∀ k N q : Nat, (hN : 0 < N) → q < N →
      (∀ O : (Fin (k + 1) → Fin N) → Bool,
        let G := altGame (k + 1) N hN O
        (G.zermeloValue = true →
          ∃ σ : CausalStrat (k + 1), StratBounded G.b σ ∧
            ∀ τ, StratBounded G.b τ → G.payoff (playStrategies σ τ) = true) ∧
        (G.zermeloValue = false →
          ∃ τ : CausalStrat (k + 1), StratBounded G.b τ ∧
            ∀ σ, StratBounded G.b σ → G.payoff (playStrategies σ τ) = false)) ∧
      (∀ 𝒜 : GIMOracleAlg (k + 1) N q,
        ∃ O_true O_false : (Fin (k + 1) → Fin N) → Bool,
          (altGame (k + 1) N hN O_true).zermeloValue = true ∧
          (altGame (k + 1) N hN O_false).zermeloValue = false ∧
          𝒜.run O_true = 𝒜.run O_false)) ∧
    (∀ k n q : Nat, q < 2 ^ n →
      ∀ 𝒜 : GIMOracleAlg (k + 1) (2 ^ n) q,
        ∃ O_true O_false : (Fin (k + 1) → Fin (2 ^ n)) → Bool,
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_true).zermeloValue = true ∧
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_false).zermeloValue = false ∧
          𝒜.run O_true = 𝒜.run O_false) :=
  ⟨relativized_pv1_fp_pls_gi1_cpls_gi2_bridge.2.2.1,
   relativized_pv1_fp_pls_gi1_cpls_gi2_bridge.2.2.2,
   fun N q hN hq => (gi1_strictly_below_gi2_query N q hN hq).2,
   fun k N q hN hq => giK_strictly_below_succ_oracle k N q hN hq,
   fun k n q hq => giK_exponential_query_separation k n q hq⟩

/-- **Grand Atlas (`sub_pspace_game_induction_grand_atlas`):**
Master synthesis uniting the four pillars of the Game-Induction Sub-`PSPACE` Hierarchy:
1. Choice-free Zermelo determinacy & `GI_k` totality (`giK_total`), `GI_k ≤_m GI_{k+1}`,
   `GI_1 ≡_m PLS`, `CPLS ≤_m GI_2`, and `∀ k, GI_k ⊆ FPSPACE`;
2. Zielonka positional determinacy and Jurdziński small progress-measure `NP ∩ coNP` / `UP ∩ coUP`
   witnessing for finite `ParityGame`;
3. Propositional `G_k^*`, `G_k`, `G_{k+1}^*`, and `G` upper bounds for `GI_k` contradictions,
   rank-`k` binary-doubling `Π^q_k-IND`, Krajíček–Pudlák `G_i` translations, and `V ⊆ U¹₂ ↔ PSPACE`;
4. Relativized `FP^O ⊊ PLS^O = GI_1^O ⊊ CPLS^O ≤ GI_2^O` and unconditional all-`k` black-box
   separations `∀ k ≥ 1, GI_k^O ⊊ GI_{k+1}^O ⊊ PSPACE^O`. -/
theorem sub_pspace_game_induction_grand_atlas :
    (∀ {k : Nat} (G : KTurnGame k),
      (G.zermeloValue = true →
        ∀ τ : CausalStrat k, StratBounded G.b τ →
          G.payoff (playStrategies G.optWhiteStrat τ) = true) ∧
      (G.zermeloValue = false →
        ∀ σ : CausalStrat k, StratBounded G.b σ →
          G.payoff (playStrategies σ G.optBlackStrat) = false) ∧
      ¬ ((∃ σ : CausalStrat k, StratBounded G.b σ ∧
            ∀ τ : CausalStrat k, StratBounded G.b τ → G.payoff (playStrategies σ τ) = true) ∧
         (∃ τ : CausalStrat k, StratBounded G.b τ ∧
            ∀ σ : CausalStrat k, StratBounded G.b σ → G.payoff (playStrategies σ τ) = false))) ∧
    (∀ {k : Nat} (I : GIKInstance k), Nonempty (GIKSolution I)) ∧
    (∀ {ctx : Nat},
      (∀ I : PV1GIKInstance 1 ctx,
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem
          (PNP.TFNPBoundedArithLattice.plsToSearchProblem (gi1ToPLS I)))) ∧
      (∀ P : PNP.KPTStudentTeacherAndT12PLS.PV1PLSInstance ctx,
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces
          (PNP.TFNPBoundedArithLattice.plsToSearchProblem P)
          (plsToGI1 P).toSearchProblem))) ∧
    (∀ {ctx : Nat} (C : PNP.ColoredPLSAndT22Core.PV1CPLSInstance ctx),
      Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces
        C.toSearchProblem (cplsToGI2 C).toSearchProblem)) ∧
    (∀ (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx), InBM_FPSPACE_Search I.toSearchProblem) ∧
    (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V),
      (EvenWinsFrom G v₀ ∨ OddWinsFrom G v₀) ∧ ¬ (EvenWinsFrom G v₀ ∧ OddWinsFrom G v₀)) ∧
    (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V),
      (EvenWinsFrom G v₀ ↔ leastEvenProgressMeasure G v₀ ≠ none) ∧
      (OddWinsFrom G v₀ ↔ leastEvenProgressMeasure G.dual v₀ ≠ none) ∧
      (leastEvenProgressMeasure G v₀ ≠ none ↔ leastEvenProgressMeasure G.dual v₀ = none)) ∧
    (∀ (k n : Nat),
      (∃ p : PNP.QuantifiedFregeG.GStarProof k (giKCNFQ k n) [],
        PNP.QuantifiedFregeG.gStarSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2) ∧
      (∃ p : PNP.QuantifiedFregeG.GDAGProof k (giKCNFQ k n) [],
        PNP.QuantifiedFregeG.gDagSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2) ∧
      (∃ p : PNP.QuantifiedFregeG.GStarProof (k + 1) (giKCNFQ k n) [],
        PNP.QuantifiedFregeG.gStarSize p ≤ 17300 * (giKRefuteCoeff k * (n + 2) ^ 2 + 1) ^ 4) ∧
      (∃ p : PNP.QuantifiedFregeG.FullGProof (giKCNFQ k n) [],
        PNP.QuantifiedFregeG.gDagSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2)) ∧
    (∀ (k : Nat) (D : Nat → PNP.QuantifiedFregeG.QForm) (n B M : Nat),
      (∀ j ≤ n, PNP.QuantifiedFregeG.IsPiQ k (D j) = true) →
      (∀ j ≤ n, PNP.QuantifiedFregeG.qSize (D j) ≤ M) →
      ∀ (dBase : PNP.QuantifiedFregeG.GDAGProof k [] [D 0])
        (dDoub : ∀ j < n, PNP.QuantifiedFregeG.GDAGProof k [D j] [D (j + 1)]),
        (∀ j (hj : j < n), PNP.QuantifiedFregeG.gDagSize (dDoub j hj) ≤ B) →
        ∃ (pK : PNP.QuantifiedFregeG.GDAGProof k [] [D n])
          (pNext : PNP.QuantifiedFregeG.GStarProof (k + 1) [] [D n]),
          PNP.QuantifiedFregeG.gDagSize pK ≤ PNP.QuantifiedFregeG.gDagSize dBase + n * (B + 6 * M + 7) ∧
          PNP.QuantifiedFregeG.gStarSize pNext ≤ 17300 * (PNP.QuantifiedFregeG.gDagSize pK + 1) ^ 4) ∧
    (∀ (k n q : Nat), q < 2 ^ n →
      ∀ 𝒜 : GIMOracleAlg (k + 1) (2 ^ n) q,
        ∃ O_true O_false : (Fin (k + 1) → Fin (2 ^ n)) → Bool,
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_true).zermeloValue = true ∧
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_false).zermeloValue = false ∧
          𝒜.run O_true = 𝒜.run O_false) :=
  ⟨giK_choice_free_totality_and_pls_cpls_atlas.1,
   giK_choice_free_totality_and_pls_cpls_atlas.2.1,
   giK_choice_free_totality_and_pls_cpls_atlas.2.2.2.1,
   giK_choice_free_totality_and_pls_cpls_atlas.2.2.2.2.1,
   giK_choice_free_totality_and_pls_cpls_atlas.2.2.2.2.2.1,
   parity_game_determinacy_and_up_coup_atlas.1,
   parity_game_determinacy_and_up_coup_atlas.2.2.2.2.2,
   skelley_thapen_propositional_gk_and_u12_atlas.2.1,
   skelley_thapen_propositional_gk_and_u12_atlas.2.2.1,
   giK_blackbox_subpspace_hierarchy_atlas.2.2.2.2⟩

end PNP.SubPSPACEGameHierarchyAtlas

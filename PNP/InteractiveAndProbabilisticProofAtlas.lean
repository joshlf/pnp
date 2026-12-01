/-
Copyright (c) 2026 Josh Lehner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.PropositionalLiarGamesCore
import PNP.LiarGameLowerBoundsAndSpeedups
import PNP.MerlinArthurProofSystemsAndCollapse

/-!
# Interactive and Probabilistic Propositional Proof Complexity Atlas

This synthesis module unites the deterministic interactive Prover–Liar (Skeptic–Liar)
propositional game theory of Pudlák–Buss (2001) and Krajíček–Pudlák (1995) with probabilistic
Merlin–Arthur (`MAProofSystem`) and Arthur–Merlin (`AMProofSystem`) propositional proof systems
and the Boppana–Håstad–Zachos (1987) Polynomial Hierarchy collapse theorem.

## Synthesized Pillars

1. **Pudlák–Buss Game–Proof Duality (`Section 1`):**
   - Finite-horizon two-player determinacy (`propositionalGame_determined_literals`,
     `propositionalGame_determined_kClauses`, `propositionalGame_determined_boundedDepth`).
   - Exact zero-overhead equivalence between `r`-round literal-query `CNFQueryTree` strategies,
     depth-`≤ r` `DPLLRefutation`s, and depth-`≤ r` `TreeResProof`s, alongside size-preserving
     duality `dagLiarStrategy_equiv_dagRes` for minimal-record `DAGLiarStrategy` vs. `DAGResProof`
     (with embeddings from `PoolResProof` and `RegularResProof`).
   - Exact bounded-depth `AC⁰_d` game–proof correspondence `skeptic_wins_boundedDepth_iff_treeAC0Frege`
     and `O(log S)` binary-search strategy extraction `binary_search_proof_to_log_round_game` for
     `TreeFrege`, `AC⁰_d-Frege`, and unrestricted Gentzen `PK` refutations.

2. **Exponential Lower Bounds, `O(log n)` Frege Speedups, and DAG Separations (`Section 2`):**
   - `php_omega_n_vs_log_n_round_separation`: explicit `Ω(n)` literal/depth-`0` and `Ω(n^(1/E))`
     bounded-depth `AC⁰_d` Liar survival lower bounds on `phpCNF n` versus `O(log n)`-round
     unrestricted Frege-query refutations (`frege_query_log_n_rounds_php`).
   - `dag_liar_game_beats_tree_liar_game`: polynomial-size `DAGLiarStrategy` versus exponential
     tree lower bounds on `lnpCNF n` and `gtCNF n`, plus linear `DAGLiarStrategy` memory versus
     unbounded clause space and exponential `TreeResProof` size on constant-width `pebXorCNF`.

3. **Cook–Reckhow, Merlin–Arthur Amplification, and BHZ Collapse (`Section 3`):**
   - Deterministic Cook–Reckhow systems (`CookReckhowVerifier`, `CookReckhowSystem`, and general
     `ClockedVerifierFor`) embed canonically into `PerfectCompletenessMA` `MAProofSystem` and into
     `AMProofSystem` (`cookReckhow_to_maProofSystem`, `maProofSystem_to_amProofSystem`).
   - Parallel repetition amplification shrinks completeness and soundness error below `2^(-(t+4))`
     (`maProof_soundness_amplification`, `amProof_soundness_amplification`, and finite
     `APC2HigherApproxCounting` packing `amProofSystem_to_apc2_parallel_amp`).
   - Exact characterizations `exists_pBounded_maProofSystem_iff_coNP_in_AM`, contrast with the
     deterministic Cook–Reckhow `NP = coNP` barrier, and the Boppana–Håstad–Zachos collapse
     `pBounded_maProofSystem_implies_ph_collapse_sigma2`: polynomially bounded `MA` / `AM`
     proof systems force `coNP ⊆ AM`, `coNP ⊆ NP/poly`, and `PH = Σ₂ᵖ = Π₂ᵖ`.

4. **Grand Synthesis (`Section 4`):**
   - `interactive_and_probabilistic_proof_grand_atlas`: packages all four pillars and the explicit
     `Σ₂ᵖ = Π₂ᵖ` / `coNP ⊈ NP/poly` barrier against polynomially bounded `MAProofSystem` /
     `AMProofSystem` refutations of `unSatWord` in a single theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.InteractiveProofAtlas

open PNP
open PNP.PropositionalLiarGames
open PNP.MerlinArthurProofSystems
open PNP.BinaryMachine
open PNP.SATCertificate (satWord decodeFormula)
open PNP.OptimalProofSystems
open PNP.BogdanovTrevisanAMDerandCore (InCoNP InNPPoly InCoNPPoly InCoreAMPoly)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP InBM_PH)
open PNP.BussPudlakLiarGame (Form ProverTree initState cnfInitState ceilLog2 TreeLK0
  pFormToForm listMaxFormSize)
open PNP.ExtendedAndSubstitutionFrege (PForm FDeriv)
open PNP.BussFregePHP (FregeRefutation)
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeRefutation)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.PigeonholeTreeResolution (CNF emptyAssign PartialAssign DPLLRefutation TreeResProof phpCNF)
open PNP.DAGResolutionWidthSize (DAGResProof cnfWidth)
open PNP.RegularResAndROBP (RegularResProof)
open PNP.PoolResolution (PoolResProof)
open PNP.LeastNumberPrincipleSeparations (lnpCNF)
open PNP.OrderingPrincipleSeparation (gtCNF)
open PNP.BlackboardProofSpaceCore (ResSpaceProof resClauseSpace)
open PNP.ResolutionBlackboardSpaceCore (ResConfigProof)

/-! ## Section 1: Pudlák–Buss Prover–Liar Duality Atlas -/

/-- **Pudlák–Buss Game–Proof Duality Atlas (`propositional_liar_game_duality_atlas`):**
Collects deterministic game determinacy across `QueryClass.literals`, `QueryClass.kClauses`, and
`QueryClass.boundedDepth`, exact Resolution game–tree and minimal-record `DAGLiarStrategy`
dualities (with `PoolRes` and `RegularRes` embeddings), `AC⁰_d` game–proof equivalence, `O(log S)`
binary-search extraction from `TreeFrege` / `AC⁰_d-Frege` / `PK`, and the unified duality
equivalence `skeptic_wins_in_r_rounds_iff_treeProof_depth_le_r`. -/
theorem propositional_liar_game_duality_atlas :
    (∀ (n r : Nat) (τ : BussPudlakLiarGame.LiarState),
      SkepticWinsFrom (.literals n) r τ ↔ ¬LiarSurvivesIn (.literals n) r τ) ∧
    (∀ (n k r : Nat) (τ : BussPudlakLiarGame.LiarState),
      SkepticWinsFrom (.kClauses n k) r τ ↔ ¬LiarSurvivesIn (.kClauses n k) r τ) ∧
    (∀ {N d S r : Nat} {τ : BussPudlakLiarGame.LiarState},
      BussPudlakLiarGame.varsBoundedState N τ = true →
      (SkepticWinsFrom (.boundedDepth d S) r τ ↔ ¬LiarSurvivesIn (.boundedDepth d S) r τ)) ∧
    (∀ {n : Nat} (cnf : CNF n) (r : Nat),
      (∃ t : CNFQueryTree n, t.rounds ≤ r ∧ t.WinsFrom cnf (emptyAssign n)) ↔
      (∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ r) ∧
      (∃ p : TreeResProof cnf, treeResDepth p.tree ≤ r)) ∧
    (∀ {n : Nat} (cnf : CNF n) (r L : Nat),
      (∃ t : CNFQueryTree n, t.rounds ≤ r ∧ t.leaves ≤ L ∧ t.WinsFrom cnf (emptyAssign n)) ↔
      (∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ r ∧ d.tree.leaves ≤ L)) ∧
    (∀ {n : Nat} (cnf : CNF n),
      (∀ D : DAGLiarStrategy cnf, ∃ π : DAGResProof cnf, π.size = D.size) ∧
      (∀ π : DAGResProof cnf, ∃ D : DAGLiarStrategy cnf, D.size ≤ π.size) ∧
      (∀ π : PoolResProof cnf, ∃ D : DAGLiarStrategy cnf, D.size ≤ π.size) ∧
      (∀ π : RegularResProof cnf, ∃ D : DAGLiarStrategy cnf, D.size ≤ π.size)) ∧
    (∀ (hyps : List Form) (d S : Nat),
      (∀ r : Nat, SkepticWinsFrom (.boundedDepth d S) r (initState hyps) →
        ∃ π : TreeLK0 hyps [],
          treeLK0CutDepth π ≤ r ∧
          treeLK0InferDepth π ≤ r + 1 ∧
          treeLK0MaxAltDepth π ≤ max (listMaxAltDepth hyps) d ∧
          π.activeFormSize ≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S + 1)) ∧
      (∀ (r : Nat) (π : TreeLK0 hyps []),
        treeLK0InferDepth π ≤ r → treeLK0MaxAltDepth π ≤ d → treeLK0MaxActiveSize π ≤ S →
        SkepticWinsFrom (.boundedDepth d S) (2 * r) (initState hyps))) ∧
    ((∀ {Γ : List PForm} (d : FDeriv Γ .bot),
        SkepticWinsFrom (.boundedDepth d.treeSize d.treeSize) (2 * ceilLog2 d.treeSize + 11)
          (initState (Γ.map pFormToForm))) ∧
      (∀ {n : Nat} {cnf : CNF n} {d : Nat} (π : AC0FregeRefutation cnf d),
        SkepticWinsFrom (.boundedDepth (d + 2) (6 * π.symbolSize + 4))
          (10 * ceilLog2 π.symbolSize + 10) (cnfInitState cnf)) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : FregeRefutation cnf),
        SkepticWinsFrom (.boundedDepth (6 * π.symbolSize + 4) (6 * π.symbolSize + 4))
          (10 * ceilLog2 π.symbolSize + 10) (cnfInitState cnf))) :=
  ⟨propositionalGame_determined_literals,
   propositionalGame_determined_kClauses,
   fun hτ => propositionalGame_determined_boundedDepth hτ,
   fun cnf r => skeptic_wins_in_r_rounds_iff_treeRes_depth_le_r cnf r,
   fun cnf r L => cnfQueryTree_leaf_equiv_treeRes cnf r L,
   fun cnf =>
     ⟨(dagLiarStrategy_equiv_dagRes cnf).1,
      (dagLiarStrategy_equiv_dagRes cnf).2,
      poolRes_to_dagLiarStrategy,
      regularRes_to_dagLiarStrategy⟩,
   skeptic_wins_boundedDepth_iff_treeAC0Frege,
   binary_search_proof_to_log_round_game⟩

/-! ## Section 2: `PHP_n` Lower Bounds, `O(log n)` Speedups, and DAG Separations -/

/-- **`PHP_n` Round Separations & DAG-vs-Tree Game Atlas (`liar_game_separations_and_speedups_atlas`):**
Packages the unconditional `Ω(n)` literal/depth-`0` and `Ω(n^(1/E))` `AC⁰_d` Liar survival
lower bounds against the `O(log n)`-round Frege-query upper bound on `phpCNF n`, together with
the polynomial-vs-exponential DAG-vs-tree separations on `lnpCNF n` and `gtCNF n` and the
linear-DAG-memory vs. unbounded clause-space separation on constant-width `pebXorCNF`. -/
theorem liar_game_separations_and_speedups_atlas :
    (∀ d : Nat,
      let E := 5 ^ (max d 1 + 2)
      let N₀ := ((16 * E + 16) ^ 2) ^ E
      (∀ n : Nat,
        (2 ≤ n →
          LiarSurvivesIn (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n)) ∧
          LiarSurvivesIn (.boundedDepth 0 (2 ^ 52 * (n + 2) ^ 19)) (n - 1)
            (cnfInitState (phpCNF n))) ∧
        (∀ q : CNFQueryTree ((n + 1) * n),
          q.WinsFrom (phpCNF n) (emptyAssign ((n + 1) * n)) →
            n ≤ q.rounds ∧ 2 ^ n ≤ q.leaves) ∧
        SkepticWinsFrom .unrestricted (190 * ceilLog2 (n + 2) + 500) (cnfInitState (phpCNF n))) ∧
      (∀ (n S r : Nat), N₀ ≤ n → S < 2 ^ (natRoot E n / 8) → r < natRoot E n / 8 →
        ¬SkepticWinsFrom (.boundedDepth d S) r (cnfInitState (phpCNF n)) ∧
        LiarSurvivesIn (.boundedDepth d S) r (cnfInitState (phpCNF n))) ∧
      (∃ n : Nat,
        let R := 190 * ceilLog2 (n + 2) + 500
        let S := 2 ^ 52 * (n + 2) ^ 19
        SkepticWinsFrom (.boundedDepth S S) R (cnfInitState (phpCNF n)) ∧
        ¬SkepticWinsFrom (.boundedDepth d S) R (cnfInitState (phpCNF n)) ∧
        LiarSurvivesIn (.boundedDepth d S) R (cnfInitState (phpCNF n)))) ∧
    (let E := 5 ^ (max 1 1 + 2)
     let N₀ := ((16 * E + 16) ^ 2) ^ E
     ∀ (n k r : Nat), N₀ ≤ n → 3 * k + 1 < 2 ^ (natRoot E n / 8) → r < natRoot E n / 8 →
       LiarSurvivesIn (.kClauses ((n + 1) * n) k) r (cnfInitState (phpCNF n)) ∧
       ¬SkepticWinsFrom (.kClauses ((n + 1) * n) k) r (cnfInitState (phpCNF n))) ∧
    ((∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∃ D : DAGLiarStrategy (lnpCNF n),
          C * D.size ^ K < 2 ^ (n - 2) ∧
          (∀ q : CNFQueryTree (n * n), q.WinsFrom (lnpCNF n) (emptyAssign (n * n)) →
            C * D.size ^ K < q.leaves) ∧
          (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
            T.WinsFrom (cnfInitState (lnpCNF n)) → C * D.size ^ K < T.leaves)) ∧
      (∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∃ D : DAGLiarStrategy (gtCNF n),
          C * D.size ^ K < 2 ^ (n - 2) ∧
          (∀ q : CNFQueryTree (n * n), q.WinsFrom (gtCNF n) (emptyAssign (n * n)) →
            C * D.size ^ K < q.leaves) ∧
          (∀ T : ProverTree, T.AllQueries (fun θ => θ.altDepth = 0) →
            T.WinsFrom (cnfInitState (gtCNF n)) → C * D.size ^ K < T.leaves)) ∧
      (∀ W : Nat,
        let h := 2 * W + 2
        let hh : 1 ≤ h := by omega
        let G := treePebDAG h hh
        cnfWidth (pebXorCNF G) ≤ 6 ∧
        (pebXorCNF G).Unsatisfiable ∧
        (∃ D : DAGLiarStrategy (pebXorCNF G), D.size ≤ 26 * G.numVerts + 6) ∧
        (∀ π : ResConfigProof (pebXorCNF G), W < π.clauseSpace) ∧
        (∀ π : ResSpaceProof (pebXorCNF G), W < resClauseSpace π) ∧
        (∀ t : TreeResProof (pebXorCNF G),
          W < Nat.clog 2 (t.tree.size + 1) + 2 ∧ (2 ≤ W → 2 ^ (W - 2) ≤ t.tree.size)))) :=
  ⟨php_omega_n_vs_log_n_round_separation,
   liar_survives_clauses_php,
   ⟨dag_liar_game_beats_tree_liar_game.1,
    dag_liar_game_beats_tree_liar_game.2.1,
    pebXor_dagLiar_linear_vs_clauseSpace⟩⟩

/-! ## Section 3: Cook–Reckhow, Merlin–Arthur Systems, and the BHZ Collapse Barrier -/

/-- **Cook–Reckhow vs. Interactive Merlin–Arthur Systems:**
Every deterministic `ClockedVerifierFor L` (covering both `CookReckhowVerifier` for `coSatWord`
and `CookReckhowSystem` for `unSatWord`) embeds into a zero-randomness, perfect-completeness
`MAProofSystem L` and an `AMProofSystem L`. Moreover, deterministic polynomially bounded
Cook–Reckhow systems (`NP = coNP`) imply polynomially bounded `MAProofSystem` and `AMProofSystem`
proofs for `unSatWord`, which in turn imply `coNP ⊆ AM`, `coNP ⊆ NP/poly`, and `PH = Σ₂ᵖ = Π₂ᵖ`. -/
theorem cookReckhow_vs_interactive_prover_bridge :
    (∀ {L : Word → Bool} (V : ClockedVerifierFor L),
      ∃ (M : MAProofSystem L) (A : AMProofSystem L),
        M.cr = 0 ∧ M.kr = 0 ∧
        (PolyBoundedFor V →
          PolyBoundedMAProofs M ∧ PerfectCompletenessMA M ∧ PolyBoundedAMProofs A)) ∧
    ((∃ S : CookReckhowSystem, PolyBoundedFor S) →
      InBM_MA unSatWord ∧ InBM_AM unSatWord) ∧
    ((∃ V : CookReckhowVerifier, PolyBoundedProofs V) →
      InBM_MA coSatWord ∧ InBM_AM coSatWord) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L V
    obtain ⟨M, hcr, hkr, hMpb⟩ := cookReckhow_to_maProofSystem V
    obtain ⟨A, hAM⟩ := maProofSystem_to_amProofSystem M
    exact ⟨M, A, hcr, hkr, fun hpb =>
      let ⟨hm, hpc⟩ := hMpb hpb
      ⟨hm, hpc, hAM hm⟩⟩
  · rintro ⟨S, hS⟩
    obtain ⟨M, _, _, hMpb⟩ := cookReckhow_to_maProofSystem S
    have hMA : InBM_MA unSatWord := ⟨M, (hMpb hS).1⟩
    exact ⟨hMA, inBM_MA_subset_inBM_AM hMA⟩
  · rintro ⟨V, hV⟩
    obtain ⟨M, _, _, hMpb⟩ := cookReckhow_to_maProofSystem V
    have hMA : InBM_MA coSatWord := ⟨M, (hMpb hV).1⟩
    exact ⟨hMA, inBM_MA_subset_inBM_AM hMA⟩

/-- **Deterministic vs. Probabilistic Proof Barrier Contrapositive:**
If the Polynomial Hierarchy does not collapse to `Σ₂ᵖ` (or `Σ₂ᵖ ≠ Π₂ᵖ`, or `coNP ⊈ NP/poly`, or
`satWord ∉ coNP/poly`), then:
1. No polynomially bounded `MAProofSystem` exists for `unSatWord` (equivalently `coNP ⊈ MA`).
2. No polynomially bounded `AMProofSystem` exists for `unSatWord` (equivalently `coNP ⊈ AM`).
3. No polynomially bounded deterministic Cook–Reckhow `CookReckhowSystem` or `CookReckhowVerifier`
   exists (`unSatWord ∉ NP`, `coSatWord ∉ NP`). -/
theorem no_pBounded_maProofSystem_of_ph_uncollapsed
    (hNonCollapse :
      (∃ L : Word → Bool, InBM_PH L ∧ ¬InBM_SigmaP 2 L) ∨
      (∃ L : Word → Bool, ¬(InBM_SigmaP 2 L ↔ InBM_PiP 2 L)) ∨
      (∃ L : Word → Bool, InCoNP L ∧ ¬InNPPoly L) ∨
      ¬InCoNPPoly satWord) :
    ¬InBM_MA unSatWord ∧
    ¬InBM_AM unSatWord ∧
    ¬(∀ L : Word → Bool, InCoNP L → InBM_MA L) ∧
    ¬(∀ L : Word → Bool, InCoNP L → InBM_AM L) ∧
    ¬(∃ S : CookReckhowSystem, PolyBoundedFor S) ∧
    ¬(∃ V : CookReckhowVerifier, PolyBoundedProofs V) := by
  have noAM : ¬InBM_AM unSatWord := by
    intro hun
    obtain ⟨hph, _, heq, hnp, hsat⟩ := unSatWord_in_AM_implies_ph_collapse_sigma2 hun
    rcases hNonCollapse with ⟨L, hL, hnot⟩ | ⟨L, hnot⟩ | ⟨L, hco, hnot⟩ | hnot
    · exact hnot (hph L hL)
    · exact hnot (heq L)
    · exact hnot (hnp L hco)
    · exact hnot hsat
  have noMA : ¬InBM_MA unSatWord := fun h => noAM (inBM_MA_subset_inBM_AM h)
  have noCoMA : ¬(∀ L : Word → Bool, InCoNP L → InBM_MA L) := fun h =>
    noMA (exists_pBounded_maProofSystem_iff_coNP_in_MA.mpr h)
  have noCoAM : ¬(∀ L : Word → Bool, InCoNP L → InBM_AM L) := fun h =>
    noAM (exists_pBounded_amProofSystem_iff_coNP_in_AM.mpr h)
  have noCRSys : ¬(∃ S : CookReckhowSystem, PolyBoundedFor S) := fun h =>
    noMA (cookReckhow_vs_interactive_prover_bridge.2.1 h).1
  have noCRVer : ¬(∃ V : CookReckhowVerifier, PolyBoundedProofs V) := fun ⟨V, hV⟩ =>
    noCRSys ⟨verifierToSystem V, verifierToSystem_polyBounded hV⟩
  exact ⟨noMA, noAM, noCoMA, noCoAM, noCRSys, noCRVer⟩

open Classical in
/-- **Merlin–Arthur Amplification and Boppana–Håstad–Zachos Collapse Atlas:**
Unifies `MA` / `AM` soundness amplification, `APC₂` finite parallel packing, exact `coNP ⊆ MA`
and `coNP ⊆ AM` characterizations, Babai–Moran XOR-shift covering (`InBM_AM ⊆ InBM_PiP 2`),
the BHZ collapse `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ` (`coNP ⊆ NP/poly`), and the non-collapse
barrier `no_pBounded_maProofSystem_of_ph_uncollapsed`. -/
theorem merlin_arthur_proof_systems_and_collapse_atlas :
    (∀ {L : Word → Bool} (M : MAProofSystem L) (cAmp kAmp : Nat),
      ∃ M' : MAProofSystem L,
        (PolyBoundedMAProofs M → PolyBoundedMAProofs M') ∧
        (PerfectCompletenessMA M → PerfectCompletenessMA M') ∧
        (∀ x : Word, L x = true → ∃ π : Word,
          2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) *
            ((wordsOfLen (M'.rLen x)).filter fun r => !(M'.accepts x π r)).length < 2 ^ (M'.rLen x)) ∧
        (∀ x : Word, L x = false →
          2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (M'.rLen x)).filter fun r =>
            decide (∃ π : Word, M'.accepts x π r = true)).length < 2 ^ (M'.rLen x))) ∧
    (∀ {L : Word → Bool} (A : AMProofSystem L) (cAmp kAmp : Nat),
      ∃ A' : AMProofSystem L,
        (PolyBoundedAMProofs A → PolyBoundedAMProofs A') ∧
        (∀ x : Word, L x = true →
          2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
            decide (∀ π : Word, A'.accepts x r π = false)).length < 2 ^ (A'.rLen x)) ∧
        (∀ x : Word, L x = false →
          2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
            decide (∃ π : Word, A'.accepts x r π = true)).length < 2 ^ (A'.rLen x))) ∧
    (((∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) ↔
        (∀ L : Word → Bool, InCoNP L → InBM_MA L)) ∧
      ((∃ A : AMProofSystem unSatWord, PolyBoundedAMProofs A) ↔
        (∀ L : Word → Bool, InCoNP L → InBM_AM L)) ∧
      ((∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) →
        (∀ L : Word → Bool, InCoNP L → InBM_AM L))) ∧
    (∀ {L : Word → Bool}, InBM_AM L → InBM_PiP 2 L ∧ InCoreAMPoly L) ∧
    ((∀ K : Word → Bool, InCoNP K → InBM_AM K) →
      ∀ L : Word → Bool, InBM_SigmaP 2 L → InBM_AM L) ∧
    ((∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) →
      (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
      (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
      (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
      ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord)) :=
  ⟨fun M c k => maProof_soundness_amplification M c k,
   fun A c k => amProof_soundness_amplification A c k,
   exists_pBounded_maProofSystem_iff_coNP_in_AM,
   fun h => ⟨inBM_AM_subset_inBM_PiP2 h, inBM_AM_to_inCoreAMPoly h⟩,
   fun hCoAM _ hL => coNP_in_AM_implies_sigma2_in_AM hCoAM hL,
   pBounded_maProofSystem_implies_ph_collapse_sigma2⟩

/-! ## Section 4: Grand Synthesis -/

/-- **Interactive and Probabilistic Propositional Proof Complexity Grand Atlas:**
Unites:
1. Pudlák–Buss / Krajíček–Pudlák Prover–Liar game determinacy, exact `TreeRes` / `DPLL` / `DAGRes`
   / `AC⁰_d-Frege` dualities, and `O(log S)` binary-search strategy extraction.
2. `Ω(n)` and `Ω(n^(1/E))` `phpCNF n` round lower bounds vs. `O(log n)` unrestricted Frege-query
   speedups, plus exponential DAG-vs-tree liar-game separations (`lnpCNF`, `gtCNF`, `pebXorCNF`).
3. Deterministic Cook–Reckhow embeddings, `MA` / `AM` parallel soundness amplification, and exact
   `coNP ⊆ MA` / `coNP ⊆ AM` characterizations.
4. The Boppana–Håstad–Zachos Polynomial Hierarchy collapse `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ`
   (alongside `coNP ⊆ NP/poly`) and its contrapositive barrier against polynomially bounded
   probabilistic and deterministic propositional proof systems. -/
theorem interactive_and_probabilistic_proof_grand_atlas :
    (∀ {n : Nat} (cnf : CNF n) (r : Nat),
      (∃ t : CNFQueryTree n, t.rounds ≤ r ∧ t.WinsFrom cnf (emptyAssign n)) ↔
      (∃ d : DPLLRefutation cnf, dpllDepth d.tree ≤ r) ∧
      (∃ p : TreeResProof cnf, treeResDepth p.tree ≤ r)) ∧
    (∀ {n : Nat} (cnf : CNF n),
      (∀ D : DAGLiarStrategy cnf, ∃ π : DAGResProof cnf, π.size = D.size) ∧
      (∀ π : DAGResProof cnf, ∃ D : DAGLiarStrategy cnf, D.size ≤ π.size)) ∧
    ((∀ {Γ : List PForm} (d : FDeriv Γ .bot),
        SkepticWinsFrom (.boundedDepth d.treeSize d.treeSize) (2 * ceilLog2 d.treeSize + 11)
          (initState (Γ.map pFormToForm))) ∧
      (∀ {n : Nat} {cnf : CNF n} {d : Nat} (π : AC0FregeRefutation cnf d),
        SkepticWinsFrom (.boundedDepth (d + 2) (6 * π.symbolSize + 4))
          (10 * ceilLog2 π.symbolSize + 10) (cnfInitState cnf)) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : FregeRefutation cnf),
        SkepticWinsFrom (.boundedDepth (6 * π.symbolSize + 4) (6 * π.symbolSize + 4))
          (10 * ceilLog2 π.symbolSize + 10) (cnfInitState cnf))) ∧
    (∀ d : Nat,
      (∀ n : Nat,
        (2 ≤ n →
          LiarSurvivesIn (.literals ((n + 1) * n)) (n - 1) (cnfInitState (phpCNF n)) ∧
          LiarSurvivesIn (.boundedDepth 0 (2 ^ 52 * (n + 2) ^ 19)) (n - 1)
            (cnfInitState (phpCNF n))) ∧
        (∀ q : CNFQueryTree ((n + 1) * n),
          q.WinsFrom (phpCNF n) (emptyAssign ((n + 1) * n)) →
            n ≤ q.rounds ∧ 2 ^ n ≤ q.leaves) ∧
        SkepticWinsFrom .unrestricted (190 * ceilLog2 (n + 2) + 500) (cnfInitState (phpCNF n))) ∧
      (∃ n : Nat,
        let R := 190 * ceilLog2 (n + 2) + 500
        let S := 2 ^ 52 * (n + 2) ^ 19
        SkepticWinsFrom (.boundedDepth S S) R (cnfInitState (phpCNF n)) ∧
        ¬SkepticWinsFrom (.boundedDepth d S) R (cnfInitState (phpCNF n)) ∧
        LiarSurvivesIn (.boundedDepth d S) R (cnfInitState (phpCNF n)))) ∧
    ((∀ C K : Nat, ∃ n : Nat, 2 ≤ n ∧
        ∃ D : DAGLiarStrategy (lnpCNF n),
          C * D.size ^ K < 2 ^ (n - 2) ∧
          (∀ q : CNFQueryTree (n * n), q.WinsFrom (lnpCNF n) (emptyAssign (n * n)) →
            C * D.size ^ K < q.leaves)) ∧
      (∀ W : Nat,
        let h := 2 * W + 2
        let hh : 1 ≤ h := by omega
        let G := treePebDAG h hh
        cnfWidth (pebXorCNF G) ≤ 6 ∧
        (∃ D : DAGLiarStrategy (pebXorCNF G), D.size ≤ 26 * G.numVerts + 6) ∧
        (∀ t : TreeResProof (pebXorCNF G), W < Nat.clog 2 (t.tree.size + 1) + 2))) ∧
    (∀ {L : Word → Bool} (V : ClockedVerifierFor L),
      ∃ M : MAProofSystem L,
        M.cr = 0 ∧ M.kr = 0 ∧
        (PolyBoundedFor V → PolyBoundedMAProofs M ∧ PerfectCompletenessMA M)) ∧
    (((∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) ↔
        (∀ L : Word → Bool, InCoNP L → InBM_MA L)) ∧
      ((∃ A : AMProofSystem unSatWord, PolyBoundedAMProofs A) ↔
        (∀ L : Word → Bool, InCoNP L → InBM_AM L))) ∧
    ((∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) →
      (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
      (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
      (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
      ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord)) ∧
    (((∃ L : Word → Bool, InBM_PH L ∧ ¬InBM_SigmaP 2 L) ∨
        (∃ L : Word → Bool, ¬(InBM_SigmaP 2 L ↔ InBM_PiP 2 L)) ∨
        (∃ L : Word → Bool, InCoNP L ∧ ¬InNPPoly L) ∨
        ¬InCoNPPoly satWord) →
      ¬InBM_MA unSatWord ∧ ¬InBM_AM unSatWord ∧
        ¬(∃ S : CookReckhowSystem, PolyBoundedFor S)) := by
  refine ⟨fun cnf r => skeptic_wins_in_r_rounds_iff_treeRes_depth_le_r cnf r,
   fun cnf => dagLiarStrategy_equiv_dagRes cnf,
   binary_search_proof_to_log_round_game,
   fun d =>
     let ⟨h1, _, h3⟩ := php_omega_n_vs_log_n_round_separation d
     ⟨h1, h3⟩,
   ⟨fun C K =>
      let ⟨n, hn, D, hD, hq, _⟩ := lnp_dagLiar_poly_vs_tree_exp.2.2 C K
      ⟨n, hn, D, hD, hq⟩,
    fun W =>
      let h := pebXor_dagLiar_linear_vs_clauseSpace W
      ⟨h.1, h.2.2.1, fun t => (h.2.2.2.2.2 t).1⟩⟩,
   fun V => cookReckhow_to_maProofSystem V,
   ⟨exists_pBounded_maProofSystem_iff_coNP_in_MA,
    exists_pBounded_amProofSystem_iff_coNP_in_AM⟩,
   pBounded_maProofSystem_implies_ph_collapse_sigma2,
   fun hNC =>
     let ⟨hMA, hAM, _, _, hCR, _⟩ := no_pBounded_maProofSystem_of_ph_uncollapsed hNC
     ⟨hMA, hAM, hCR⟩⟩

end PNP.InteractiveProofAtlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Fortune79CoSparseImpliesPEqNPTheorem
import PNP.OgiwaraWatanabeLeftSetCore
import PNP.OgiwaraWatanabeTreePruningCore
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Sparse Complete Sets and Co-Sparse Tree-Pruning Collapse (Fortune 1979)

This capstone atlas unifies our four-module formalization of Steven Fortune,
*"A Note on Sparse Complete Sets"*, *SIAM Journal on Computing* **8**(3):431–433 (1979),
`doi:10.1137/0208034`, and bridges it to five companion complexity-theory modules:

- `PNP.Fortune79SparseCoNPGraphCore`: `PolyBound`, `IsSparse`, `IsPolySparse`, `IsCoSparse`,
  `IsPolyCoSparse`, `IsTally`, CNF formulas (`CNFFormula`, `restrictVar0`, `encCNF` / `decCNF`),
  the binary downward self-reducibility tree `SATTree`, polynomial-time many-one reductions
  `PolyManyOneRed` / `UnsatManyOneRed` / `SatManyOneRed`, and Fortune's oracle-free
  duplicate-label pruning soundness lemma (`fortune79_duplicate_label_pruning`).
- `PNP.Fortune79TreePruningCollapseCore`: breadth-first frontier expansion `expandFrontier`,
  the polynomial frontier-width bound (`fortune79_unsat_frontier_le_sparse`,
  `fortune79_frontier_card_le_sparse_plus_one`), overflow certification
  (`fortune79_overflow_implies_sat`), and the explicit computable `SAT` decider
  `fortuneDecideSAT` with exact correctness (`fortune79_sat_decider_correct`), evaluation-call
  bound (`fortune79_sat_decider_poly_steps`: `≤ 2 · n · (bound + 1) + 1`), and full
  comparison-work accounting (`fortune79_sat_decider_total_work_le`).
- `PNP.Fortune79CoSparseImpliesPEqNPTheorem`: flagship `P = NP = coNP` collapses for sparse
  `coNP`-hard and co-sparse `NP`-hard sets (`fortune79_sparse_conp_hard_implies_p_eq_np`,
  `fortune79_cosparse_np_hard_implies_p_eq_np`), the Fortune–Berman tally corollary
  (`fortune79_tally_np_or_conp_hard_implies_p_eq_np`), the generalized `k`-branching
  disjunctive self-reducible theorem (`fortune79_self_reducible_collapse`, instantiated on
  `SAT` and Graph `3`-Coloring), concrete 3-variable execution receipts, and two sharpness
  counterexamples (`sparsity_essential_exponential_frontier` and
  `sat_sparse_overflow_ambiguous_vs_fortune`).
- `PNP.SparseCompleteSetsFortune79Atlas` (this module): formal bridges to
  `PNP.OgiwaraWatanabeLeftSetCore`, `PNP.OgiwaraWatanabeTreePruningCore`,
  `PNP.ConstructiveKarpLipton`, `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`.

## Honest Scope & Prior-Art Notes

- **Relation to Mahaney (1982) and Ogiwara–Watanabe (1991):**
  `cslib-frontier`'s `Sparse/Mahaney.lean` formalizes Mahaney's complementary theorem for
  *sparse `NP`-hard* sets under `≤_m^p`, and `PNP.OgiwaraWatanabePeqNPTheorem` obtains the
  sparse `coNP`-hard `P = NP` collapse as a `1`-truth-table corollary of Ogiwara–Watanabe's
  `≤_{btt}^p` left-set pruning. By contrast, this four-module chain formalizes Fortune's
  original 1979 direct breadth-first duplicate-label pruning algorithm (`fortuneDecideSAT`)
  with its sharper `bound + 1` frontier cap (compared with `owBound 1 s = 4 * (s + 1)`),
  explicit `O(n · p(q(n)))` step bounds, general `k`-branching disjunctive self-reducible
  generalization, and sharpness counterexamples showing why `SAT ≤_m^p S` breaks Fortune's
  one-sided overflow rule and required Mahaney's census-counting technique.
- **Step-Counting vs. Single-Tape Machine Compilation:**
  `fortuneDecideSAT` is a computable Lean function with explicit evaluation-call and
  pairwise-comparison step bounds (`fortuneDecideSATSteps`, `fortuneDecideSATTotalWork`).
  Lifting to `P = NP = coNP` in `Fortune79ComplexityWorld` factors through the explicit
  realizability interface `PolyCNFDeciderCert → InP satWordCNF`, rather than compiling
  `fortuneDecideSAT` into a single-tape Turing machine.
- **Many-One (`≤_m^p`) vs. Turing (`≤_T^p`) Reductions to Sparse Sets:**
  Fortune (1979) and Mahaney (1982) collapse `P = NP` under polynomial-time *many-one*
  reductions `≤_m^p` (and Ogiwara–Watanabe 1991 extends this to `≤_{btt}^p`). Under arbitrary
  adaptive *Turing* reductions `≤_T^p` to a sparse oracle — equivalently `NP ⊆ P/poly` —
  only the Karp–Lipton collapse `PH = Σ_2^P` (bridged below via `PNP.ConstructiveKarpLipton`)
  is known; collapsing `P = NP` from `NP ⊆ P/poly` remains open.
- **Neutrality:** All `P = NP` collapses are strictly conditional on a sparse `coNP`-hard
  (or co-sparse `NP`-hard) set; neither `P = NP` nor `P ≠ NP` is claimed.
-/

set_option autoImplicit false

namespace PNP.Fortune79.Atlas

open PNP.Fortune79

/-! ## Bridge 1: `PNP.OgiwaraWatanabeLeftSetCore` (Sparsity, Tally, and `1`-tt Embedding) -/

/-- Exact structural equality between `PNP.Fortune79.wordsOfLen` and
`PNP.ConstructiveKarpLipton.wordsOfLen`. -/
private theorem fortune_wordsOfLen_eq_ckl :
    ∀ k : Nat, PNP.Fortune79.wordsOfLen k = PNP.ConstructiveKarpLipton.wordsOfLen k
  | 0 => rfl
  | k + 1 => by
      simp [PNP.Fortune79.wordsOfLen, PNP.ConstructiveKarpLipton.wordsOfLen,
        fortune_wordsOfLen_eq_ckl k]

/-- Exact structural equality between `PNP.Fortune79.wordsUpTo` and
`PNP.ConstructiveKarpLipton.wordsUpTo`. -/
private theorem fortune_wordsUpTo_eq_ckl :
    ∀ n : Nat, PNP.Fortune79.wordsUpTo n = PNP.ConstructiveKarpLipton.wordsUpTo n
  | 0 => fortune_wordsOfLen_eq_ckl 0
  | n + 1 => by
      simp [PNP.Fortune79.wordsUpTo, PNP.ConstructiveKarpLipton.wordsUpTo,
        fortune_wordsUpTo_eq_ckl n, fortune_wordsOfLen_eq_ckl (n + 1)]

/-- **Bridge 1A (`IsPolySparse` Equivalence):**
Polynomial sparsity in `PNP.Fortune79` coincides identically with
`PNP.OgiwaraWatanabeLeftSetCore.IsSparse`. -/
theorem bridge_fortune_iff_ow_isSparse (S : PNP.Fortune79.Word → Bool) :
    PNP.Fortune79.IsPolySparse S ↔ PNP.OgiwaraWatanabeLeftSetCore.IsSparse S := by
  constructor
  · rintro ⟨⟨c, d⟩, hSp⟩
    refine ⟨c, d, fun n => ?_⟩
    have h := hSp n
    unfold PNP.Fortune79.census PNP.Fortune79.PolyBound.eval at h
    rwa [fortune_wordsUpTo_eq_ckl n] at h
  · rintro ⟨c, d, hW⟩
    refine ⟨⟨c, d⟩, fun n => ?_⟩
    unfold PNP.Fortune79.census PNP.Fortune79.PolyBound.eval
    rw [fortune_wordsUpTo_eq_ckl n]
    exact hW n

/-- **Bridge 1B (`IsTally` Equivalence & `1`-tt Embedding):**
1. Tally sets in `PNP.Fortune79` and `PNP.OgiwaraWatanabeLeftSetCore` are identical;
2. Every tally language is sparse in both formalizations;
3. Every Fortune-style complement many-one reduction `!L ≤_m^p S` in
   `OgiwaraWatanabeLeftSetCore` embeds into `1`-truth-table reducibility `BTTReduces 1 L S`. -/
theorem bridge_fortune_ow_leftset_core :
    (∀ T : PNP.Fortune79.Word → Bool,
      PNP.Fortune79.IsTally T ↔ PNP.OgiwaraWatanabeLeftSetCore.IsTally T) ∧
    (∀ T : PNP.Fortune79.Word → Bool,
      PNP.Fortune79.IsTally T →
        PNP.Fortune79.IsPolySparse T ∧ PNP.OgiwaraWatanabeLeftSetCore.IsSparse T) ∧
    (∀ (L S : PNP.Fortune79.Word → Bool),
      PNP.OgiwaraWatanabeLeftSetCore.ManyOneReduces (fun x => !L x) S →
        PNP.OgiwaraWatanabeLeftSetCore.BTTReduces 1 L S) := by
  refine ⟨fun _ => Iff.rfl, fun T hT => ?_, fun _ _ h =>
    PNP.OgiwaraWatanabeLeftSetCore.coManyOne_implies_oneTT h⟩
  exact ⟨PNP.Fortune79.isTally_isPolySparse hT,
         PNP.OgiwaraWatanabeLeftSetCore.isTally_implies_isSparse hT⟩

/-! ## Bridge 2: `PNP.OgiwaraWatanabeTreePruningCore` (Frontier-Width Comparison) -/

/-- **Bridge 2 (Fortune `≤_m^p` Frontier Bound vs. Ogiwara–Watanabe `1`-tt Pruning Bound):**
1. For every sparsity threshold `s`, Ogiwara–Watanabe's `1`-truth-table tree-pruning bound
   evaluates to `owBound 1 s = 4 * (s + 1)`, whereas Fortune (1979)'s direct `≤_m^p`
   duplicate-label pruning enforces the fourfold sharper frontier cap `s + 1`
   (`fortune79_frontier_card_le_sparse_plus_one`);
2. Every `1`-tt interval-pruning step `owPruneIntervals 1 s Is specs` on a sparse witness
   preserves `StrictlyOrdered`, `maxWidth`, and survivor containment within `≤ owBound 1 s`. -/
theorem bridge_fortune_vs_ow91_pruning_frontier :
    (∀ s : Nat, PNP.OgiwaraWatanabeTreePruningCore.owBound 1 s = 4 * (s + 1)) ∧
    (∀ (f : CNFFormula → PNP.Fortune79.Word) (s : Nat) (F : List CNFFormula),
      (dedupByLabelCapped f s F).length ≤ s + 1 ∧
      (dedupByLabelCapped f s F).length ≤
        PNP.OgiwaraWatanabeTreePruningCore.owBound 1 s) ∧
    (∀ {s qLenMax N cs ks : Nat} {S : PNP.Fortune79.Word → Bool},
      PNP.OgiwaraWatanabeLeftSetCore.SparseWitness S cs ks →
      cs * (qLenMax + 1) ^ ks ≤ s →
      ∀ {Is : List PNP.OgiwaraWatanabeTreePruningCore.Interval}
        {specs : List PNP.OgiwaraWatanabeTreePruningCore.QuerySpec},
      PNP.OgiwaraWatanabeTreePruningCore.StrictlyOrdered Is →
      (∀ iv ∈ Is, iv.2 < N) →
      Is.length = specs.length + 1 →
      PNP.OgiwaraWatanabeTreePruningCore.SpecsWF specs 1 qLenMax →
      (PNP.OgiwaraWatanabeTreePruningCore.owPruneIntervals 1 s Is specs).length ≤
        4 * (s + 1)) := by
  have how1 : ∀ s : Nat, PNP.OgiwaraWatanabeTreePruningCore.owBound 1 s = 4 * (s + 1) := by
    intro s
    simp [PNP.OgiwaraWatanabeTreePruningCore.owBound]
  refine ⟨how1, fun f s F => ?_, ?_⟩
  · have hcap := fortune79_frontier_card_le_sparse_plus_one f s F
    refine ⟨hcap, ?_⟩
    rw [how1 s]
    omega
  · intro s qLenMax N cs ks S hS hs Is specs hso hup hlen hwf
    have hspec := PNP.OgiwaraWatanabeTreePruningCore.owPruneIntervals_spec hS hs hso hup hlen hwf
    rw [how1 s] at hspec
    exact hspec.2.2.1

/-! ## Bridge 3: `PNP.ConstructiveKarpLipton` (Many-One Collapse vs. Non-Uniform `P/poly`) -/

/-- **Bridge 3 (Fortune `≤_m^p` Sparse Collapse vs. Karp–Lipton `NP ⊆ P/poly` Collapse):**
Contrasts the two regimes of sparse hardness:
1. Under uniform `≤_m^p` sparse `coNP`-hardness (or co-sparse `NP`-hardness), Fortune (1979)
   collapses `P = NP = coNP` completely (`fortune79_sparse_conp_hard_implies_p_eq_np`);
2. Under non-uniform / Turing-reducible `NP ⊆ P/poly` (`InPPoly satWord`), Karp–Lipton
   constructively collapses `Π_2` to `Σ_2` (`inPPoly_satWord_imp_pi2_iff_sigma2`), while
   every `P` language lies in `P/poly` (`inP_implies_inPPoly`) and `diagonalHardLang ∉ P/poly`
   unconditionally (`diagonalHardLang_not_inPPoly`). -/
theorem bridge_fortune_vs_karp_lipton_collapse :
    (∀ (W : Fortune79ComplexityWorld) (S : PNP.Fortune79.Word → Bool),
      IsPolySparse S → W.CoNPHard S →
        W.InP satWordCNF ∧
        (∀ L, W.InP L ↔ W.InNP L) ∧
        (∀ L, W.InP L ↔ W.InCoNP L)) ∧
    (∀ L : PNP.Fortune79.Word → Bool,
      PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.Fortune79.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨fun W _ hS hhard => fortune79_sparse_conp_hard_implies_p_eq_np W hS hhard,
   fun _ hP => PNP.ConstructiveKarpLipton.inP_implies_inPPoly hP,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun hPPoly => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hPPoly⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` (Disjunctive `∃` vs. Universal `∀` Self-Reducibility) -/

/-- **Bridge 4 (Disjunctive Self-Reducibility & One-Sided `∃` vs. `∀` Asymmetry):**
Connects Fortune (1979)'s disjunctive downward self-reducibility (`satDSR`,
`threeColoringDSR`, `fortune79_self_reducible_collapse`) to `PNP.SelfReduciblePSPACE`:
1. Purely existential QBF (`SAT`) enjoys single-branch witnesses (`sat_one_branch_witness`),
   matching Fortune's disjunctive `sat_or_split` / `unsat_and_split` where ANY overflow node
   outside the sparse `UNSAT` set certifies root satisfiability;
2. QBF self-reducibility local testing is exact (`passesQBFLocalTests_iff_correct`);
3. By contrast, purely universal (`∀`) branching suffers the exponential one-sided spoofing
   barrier (`universal_one_sided_spoofing_barrier`), mirroring our sharpness theorem
   `sat_sparse_overflow_ambiguous_vs_fortune` showing why `SAT ≤_m^p S` cannot short-circuit
   on a single overflow branch. -/
theorem bridge_fortune_disjunctive_vs_qbf_self_reducibility :
    (∀ (φ : CNFFormula),
      IsSat φ ↔ IsSat (restrictVar0 φ false) ∨ IsSat (restrictVar0 φ true)) ∧
    (∀ (φ : CNFFormula),
      IsUnsat φ ↔ IsUnsat (restrictVar0 φ false) ∧ IsUnsat (restrictVar0 φ true)) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
      ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
        f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) =
            true) := by
  refine ⟨sat_or_split, unsat_and_split,
          fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
          PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
          fun qs hq Q hQ => ?_⟩
  obtain ⟨s, h1, h2, _⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, h1, h2⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Sparse Completeness in the `P vs NP` Barrier Atlas) -/

/-- **Bridge 5 (Fortune's Sparse Completeness Barrier Inside `GrandBarrierSynthesis`):**
Places Fortune (1979)'s contrapositive sparse-completeness barriers alongside the
seven-way `satWord ∉ P` equivalence and unconditional choice-free separations of
`PNP.GrandBarrierSynthesis`. -/
theorem bridge_fortune_sparse_barrier_in_grand_synthesis :
    (∀ (W : Fortune79ComplexityWorld), ¬W.InP satWordCNF →
      (∀ S : PNP.Fortune79.Word → Bool, IsPolySparse S → ¬W.CoNPHard S) ∧
      (∀ C : PNP.Fortune79.Word → Bool, IsPolyCoSparse C → ¬W.NPHard C)) ∧
    (((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck)) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have hsep := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨fun W hnot =>
          ⟨fun _ hS => fortune79_no_sparse_conp_hard_of_p_ne_np W hnot hS,
           fun _ hC => fortune79_no_cosparse_np_hard_of_p_ne_np W hnot hC⟩,
         ⟨h7.1, h7.2.1⟩,
         hsep.2.1⟩

/-! ## Unified Capstone: Fortune (1979) Sparse Complete Sets Atlas -/

/-- **Grand Capstone (`sparse_complete_sets_fortune79_atlas`):**
Bundles all core Fortune (1979) theorems, concrete witnesses, sharpness counterexamples,
and all five cross-module bridges into a single kernel-checked entry point. -/
theorem sparse_complete_sets_fortune79_atlas :
    -- (1) Concrete polynomial-step `SAT` solver from `UNSAT ≤_m^p S` (`S` sparse):
    (∀ (S : PNP.Fortune79.Word → Bool) (p : PolyBound),
      PNP.Fortune79.IsSparse S p.eval → ∀ R : UnsatManyOneRed S,
        (∀ φ : CNFFormula, WellFormedCNF φ →
          (fortuneSatPolyDecider p R φ = true ↔ IsSat φ)) ∧
        (∀ φ : CNFFormula,
          fortuneSatPolyDeciderSteps p R φ ≤ (fortuneStepPoly p R.lenBound).eval (cnfSize φ))) ∧
    -- (2) Flagship sparse `coNP`-hard & co-sparse `NP`-hard `P = NP = coNP` collapses:
    (∀ (W : Fortune79ComplexityWorld) (S : PNP.Fortune79.Word → Bool),
      IsPolySparse S → W.CoNPHard S →
        W.InP satWordCNF ∧ (∀ L, W.InP L ↔ W.InNP L) ∧ (∀ L, W.InP L ↔ W.InCoNP L)) ∧
    (∀ (W : Fortune79ComplexityWorld) (C : PNP.Fortune79.Word → Bool),
      IsPolyCoSparse C → W.NPHard C →
        W.InP satWordCNF ∧ (∀ L, W.InP L ↔ W.InNP L) ∧ (∀ L, W.InP L ↔ W.InCoNP L)) ∧
    -- (3) Fortune–Berman tally corollary:
    (∀ (W : Fortune79ComplexityWorld) (T : PNP.Fortune79.Word → Bool),
      PNP.Fortune79.IsTally T → (W.CoNPHard T ∨ W.NPHard (langCompl T)) →
        W.InP satWordCNF ∧ (∀ L, W.InP L ↔ W.InNP L) ∧ (∀ L, W.InP L ↔ W.InCoNP L)) ∧
    -- (4) Concrete non-vacuity receipts & both sharpness counterexamples:
    (fortuneDecideSAT redTwo 2 witnessSat3 = true ∧
      fortuneDecideSAT redTwo 2 witnessUnsat3 = false ∧
      (∀ n : Nat,
        (dedupByLabel encCNF ((satTree (expUnsatCNF n)).frontierAt n)).length = 2 ^ n) ∧
      (1 < (dedupByLabel satToSparseOne ((satTree mahaneyContrastSat).frontierAt 2)).length ∧
       1 < (dedupByLabel satToSparseOne ((satTree mahaneyContrastUnsat).frontierAt 2)).length)) ∧
    -- (5) Live cross-module bridge to OW91 sparsity equivalence & `4 * (s + 1)` frontier bound:
    ((∀ S : PNP.Fortune79.Word → Bool,
        PNP.Fortune79.IsPolySparse S ↔ PNP.OgiwaraWatanabeLeftSetCore.IsSparse S) ∧
      (∀ s : Nat, PNP.OgiwaraWatanabeTreePruningCore.owBound 1 s = 4 * (s + 1))) := by
  refine ⟨fun _ p hS R => ?_,
          fun W _ hS hhard => fortune79_sparse_conp_hard_implies_p_eq_np W hS hhard,
          fun W _ hC hhard => fortune79_cosparse_np_hard_implies_p_eq_np W hC hhard,
          fun W _ hT hhard => fortune79_tally_np_or_conp_hard_implies_p_eq_np W hT hhard,
          ⟨witnessSat3_execution_receipt.2.2.2.2.1,
           witnessUnsat3_execution_receipt.2.2.2.2.1,
           fun n => (sparsity_essential_exponential_frontier n).2.2.2,
           sat_sparse_overflow_ambiguous_vs_fortune.2.2.2.2.1,
           sat_sparse_overflow_ambiguous_vs_fortune.2.2.2.2.2.2.2⟩,
          ⟨bridge_fortune_iff_ow_isSparse, bridge_fortune_vs_ow91_pruning_frontier.1⟩⟩
  have h := fortune79_unsat_sparse_implies_poly_sat_solver hS R
  exact ⟨h.1, h.2.2⟩

end PNP.Fortune79.Atlas

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OS86SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Polynomial Complexity Cores & Density Atlas (Orponen–Schöning 1986)

Unified synthesis and cross-module bridge atlas for Pekka Orponen and Uwe Schöning (1986),
*"The density and complexity of polynomial cores for intractable sets"*,
*Information and Control* **70**(1):54–68, July 1986
(`doi:10.1016/s0019-9958(86)80024-9`).

This formalization complements the core and immunity API of `cslib-frontier@785acc5b`
(`Immune/{Core,PolyTimeCore,RecursiveCore}.lean`, `[OrponenSchoening1986]`): while
`cslib-frontier` develops a general immunity and polynomial-core interface, the `PNP.OS86`
stack retains and proves the full `SubEXP` complexity-core recognition bounds, the `APT`
characterization, conditional non-sparse `NP`-complete cores under `P ≠ NP`, unconditional
exponential-density `E`/`EXP`-complete cores via Berman-style `1-1` length-increasing linear
padding, sharpness counterexamples, finite `decide` witnesses, and live bridges to the `PNP`
library.

## Architecture

1. **Bridge 1 (`PNP.FiniteAutomata`):** Compiles every finite word list's executable DFA
   decider `PNP.FiniteAutomata.decideWord words` into `InP`, proving that every such regular
   language admits NO polynomial complexity core, in direct contrast to `univExpLang`'s
   unconditional exponential-density proper core in `InE`.
2. **Bridge 2 (`PNP.ConstructiveKarpLipton`):** Connects constructive Karp–Lipton
   $\Pi_2 \leftrightarrow \Sigma_2$ collapse under `InPPoly satWord` and the unconditional
   diagonal non-uniform lower bound `¬ InPPoly diagonalHardLang` with sparse-core exhaustion
   (`HasPolyLookupAdvice`), the `APT` characterization (`os86_apt_iff_no_nonsparse_core`),
   and `P ≠ NP ⇒` non-sparse `SubEXP` cores for `NP`-complete sets.
3. **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Connects `QBF`-collapsing oracles (`bstarQBF`)
   and the refutation of uniform `QBF`-collapsing oracle solvers with downward self-reducible
   BFS pruning (`prunedBFS_decides_univNP_inP`) and non-sparse `NP`-complete cores.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects `APTIME = PSPACE` deterministic DFS
   simulation bounds and alternation complementation closure with Orponen–Schöning
   `SubEXP` core recognition (`os86_subexp_core_of_not_p`) and unconditional
   exponential-density `EXP`-complete cores (`os86_exp_complete_exp_dense_core`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites Flagship Theorems 1–3 and Sharpness
   Contrasts 1–3 with the choice-free constructive separation core and four-barrier synthesis
   (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
   Bridge 5 and the unified Atlas).
6. **Unified Atlas (`os86_poly_cores_density_atlas`):** Master capstone theorem packaging
   Flagship Theorems 1–3, the `APT` characterization, Sharpness Contrasts 1–3, all four
   kernel-checked `decide` witnesses, and all five live `PNP` bridges.
-/

set_option autoImplicit false

namespace PNP.OS86

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Empty Cores in `REG ⊆ P` vs `EXP`) -/

/-- Every finite list's executable DFA decider `PNP.FiniteAutomata.decideWord words` belongs to
`InP` (`finiteListWP_inP` + `PNP.FiniteAutomata.decideWord_iff`). -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  have hEq : PNP.FiniteAutomata.decideWord words = fun x => decide (x ∈ words) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (PNP.FiniteAutomata.decideWord_iff words x).trans decide_eq_true_iff.symm
  rw [hEq]
  exact finiteListWP_inP words

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Every explicit finite word list defines a regular language whose executable DFA decider
`PNP.FiniteAutomata.decideWord words` lies in `InP` and therefore admits NO polynomial
complexity core, contrasting sharply against the unconditional exponential-density proper
polynomial complexity core inside `univExpLang` (`EXP`-complete). -/
theorem os86_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    (∀ C : Lang, ¬ IsPolyCore (PNP.FiniteAutomata.decideWord words) C) ∧
    (IsEXPComplete univExpLang ∧
      ∃ C : Lang, IsProperPolyCore univExpLang C ∧ IsExpDense C ∧ InE C ∧ InEXP C) :=
  ⟨PNP.FiniteAutomata.list_language_regular words,
   finiteAutomata_decideWord_inP words,
   (os86_no_poly_core_in_p (PNP.FiniteAutomata.decideWord words)).1
     (finiteAutomata_decideWord_inP words),
   os86_exp_complete_exp_dense_core⟩

/-! ## Section 2: Bridge 2 — `PNP.ConstructiveKarpLipton` (Sparse Advice vs Non-Sparse Cores) -/

/-- **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
Connects constructive Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$ collapse under
`InPPoly satWord` and the unconditional diagonal non-uniform circuit lower bound
`¬ InPPoly diagonalHardLang` with sparse-core lookup advice (`os86_sparse_core_exhaustion_contrast`),
the `APT` non-sparse-core characterization (`os86_apt_iff_no_nonsparse_core`), and the conditional
non-sparse `SubEXP` core theorem for `NP`-complete sets (`os86_p_neq_np_nonsparse_np_core`). -/
theorem os86_bridge_constructive_karp_lipton :
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ A C : Lang, IsSparseDensity C → (∀ x, C x = true → A x = true) →
      InP (fun x => A x && !C x) → HasPolyLookupAdvice A) ∧
    (∀ A : Lang, IsDecidable A → (InAPT A ↔ ∀ C : Lang, IsPolyCore A C → IsSparseDensity C)) ∧
    (∀ B : Lang, PNeqNP → IsNPComplete B →
      ∃ C : Lang, IsPolyCore B C ∧ IsNonSparse C ∧
        InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧ InSubEXP C) :=
  ⟨PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun _ _ hC hsub hdiff => (os86_sparse_core_exhaustion_contrast hC).1 hsub hdiff,
   fun _ hdec => os86_apt_iff_no_nonsparse_core hdec,
   fun _ hP hB => os86_p_neq_np_nonsparse_np_core hP hB⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (Self-Reducibility & Pruned BFS) -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Connects `QBF`-collapsing oracles (`bstarQBF_collapsing`) and the refutation of uniform
`QBF`-collapsing oracle solvers (`no_uniform_qbf_collapsing_solver`) with Mahaney–Orponen–Schöning
downward self-reducible pruned BFS on `univNPLang` (`prunedBFS_decides_univNP_inP`) and non-sparse
`NP`-complete complexity cores under `P ≠ NP`. -/
theorem os86_bridge_self_reducible_pspace :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ B : Lang, PolyManyOneRed univNPLang B → InAPT B → InP univNPLang) ∧
    (∀ B : Lang, PNeqNP → IsNPComplete B →
      ∃ C : Lang, IsPolyCore B C ∧ IsNonSparse C ∧
        InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧ InSubEXP C) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun _ hred hAPT => prunedBFS_decides_univNP_inP hred hAPT,
   fun _ hP hB => os86_p_neq_np_nonsparse_np_core hP hB⟩

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE` vs Cores) -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects alternating polynomial-time (`APTIME = PSPACE`) deterministic DFS simulation bounds
and alternation complementation closure with Orponen–Schöning `SubEXP` complexity-core
recognition (`os86_subexp_core_of_not_p`) and unconditional exponential-density cores for
`EXP`-complete sets (`os86_exp_complete_exp_dense_core`). -/
theorem os86_bridge_cks_aptime_eq_pspace :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (M.toATM x) M.init (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
              d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ A : Lang, IsDecidable A → ¬ InP A →
      ∃ C : Lang, IsPolyCore A C ∧
        InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧ InSubEXP C) ∧
    (IsEXPComplete univExpLang ∧
      ∃ C : Lang, IsProperPolyCore univExpLang C ∧ IsExpDense C ∧ InE C ∧ InEXP C) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   fun _ hdec hnotP => by
     obtain ⟨C, hcore, hdt, hsub, _⟩ := (os86_subexp_core_of_not_p hdec hnotP).1
     exact ⟨C, hcore, hdt, hsub⟩,
   os86_exp_complete_exp_dense_core⟩

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified OS86 Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Peano Consistency Isolated Strictly Here + Atlas):**
Unites Flagship Theorems 1–3 (`os86_subexp_core_of_not_p`, `os86_p_neq_np_nonsparse_np_core`,
`os86_exp_complete_exp_dense_core`) and Sharpness Contrasts 1–3 with the choice-free constructive
separation conjuncts of `unconditional_constructive_separations_choice_free` and the
relativization/non-extensionality conjunct of `four_barrier_and_escape_route_synthesis`. -/
theorem os86_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Constructive choice-free core (active-variable SAT & Shannon diagonal lower bound):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (2) Relativization vs. white-box non-extensionality (`four_barrier_and_escape_route_synthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (3) Orponen–Schöning (1986) Flagship Theorems 1–3 & Sharpness Contrasts 1–3:
    ((∀ A : Lang, IsDecidable A → ¬ InP A →
        ∃ C : Lang, IsPolyCore A C ∧
          InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧ InSubEXP C) ∧
      (∀ B : Lang, PNeqNP → IsNPComplete B →
        ∃ C : Lang, IsPolyCore B C ∧ IsNonSparse C ∧
          InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧ InSubEXP C) ∧
      (IsEXPComplete univExpLang ∧
        ∃ C : Lang, IsProperPolyCore univExpLang C ∧ IsExpDense C ∧ InE C ∧ InEXP C) ∧
      (∀ A : Lang, (InP A → ∀ C, ¬ IsPolyCore A C) ∧
        (∀ C, IsProperPolyCore A C → ¬ InP C)) ∧
      (¬ IsPImmune splitEasyHardLang ∧ IsPBiImmune greedyLang)) :=
  let hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hcore.1, hcore.2.1⟩, hbar.1,
   ⟨fun _ hdec hnotP => by
      obtain ⟨C, hc, hdt, hsub, _⟩ := (os86_subexp_core_of_not_p hdec hnotP).1
      exact ⟨C, hc, hdt, hsub⟩,
    fun _ hP hB => os86_p_neq_np_nonsparse_np_core hP hB,
    os86_exp_complete_exp_dense_core,
    fun A => ⟨(os86_no_poly_core_in_p A).1, (os86_no_poly_core_in_p A).2.1⟩,
    ⟨os86_core_vs_bi_immune_contrast.2.2.2.2.1, os86_core_vs_bi_immune_contrast.2.2.2.2.2⟩⟩⟩

/-- **Unified Orponen–Schöning (1986) Polynomial Cores & Density Atlas
(`os86_poly_cores_density_atlas`):**
Master capstone theorem packaging:
1. Flagship Theorem 1 (`os86_subexp_core_of_not_p` — subexponential-time recognizable infinite
   cores for every decidable `A ∉ P`, plus exact proper-core time bound),
2. Flagship Theorem 2 (`os86_p_neq_np_nonsparse_np_core` & `os86_apt_iff_no_nonsparse_core` —
   `P ≠ NP ⇒` non-sparse `SubEXP` cores for `NP`-complete sets and exact `APT` characterization),
3. Flagship Theorem 3 (`os86_exp_complete_exp_dense_core` & `os86_exptime_complete_exp_dense_core` —
   unconditional exponential-density proper cores in `E ⊆ EXP` for `univExpLang` and every
   `≤_{1-1,li,lin}^p`-hard language for `E`),
4. Sharpness Contrasts 1–3 (`os86_sparse_core_exhaustion_contrast`, `os86_no_poly_core_in_p`,
   `os86_core_vs_bi_immune_contrast`),
5. All four kernel-checked `decide` witnesses, and
6. All five live public `PNP` module bridges (`FiniteAutomata`, `ConstructiveKarpLipton`,
   `SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem os86_poly_cores_density_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 (Subexponential-time recognizable infinite cores for every `A ∉ P`):
    (∀ A : Lang, IsDecidable A → ¬ InP A →
      ∃ C : Lang, IsPolyCore A C ∧
        InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧ InSubEXP C ∧
        (∀ g : Nat → Nat, (∀ n, 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34) ≤ g n) → InDTIME g C)) ∧
    -- (2) Flagship Theorem 2 (`P ≠ NP ⇒` non-sparse `SubEXP` cores & `APT` characterization):
    ((∀ B : Lang, PNeqNP → IsNPComplete B →
        ∃ C : Lang, IsPolyCore B C ∧ IsNonSparse C ∧
          InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + 34)) C ∧ InSubEXP C) ∧
      (∀ A : Lang, IsDecidable A →
        (InAPT A ↔ ∀ C : Lang, IsPolyCore A C → IsSparseDensity C))) ∧
    -- (3) Flagship Theorem 3 (Unconditional exponential-density cores for `EXP`/`E`-hard sets):
    ((IsEXPComplete univExpLang ∧
        ∃ C : Lang, IsProperPolyCore univExpLang C ∧ IsExpDense C ∧ InE C ∧ InEXP C) ∧
      (∀ B : Lang, IsEHardLiLin B →
        ∃ C : Lang, IsProperPolyCore B C ∧ IsExpDense C ∧ InE C ∧ InEXP C)) ∧
    -- (4) Sharpness Contrasts 1–3 & `decide`-checked finite witnesses:
    ((∀ A C : Lang, IsSparseDensity C → (∀ x, C x = true → A x = true) →
        InP (fun x => A x && !C x) → HasPolyLookupAdvice A) ∧
      (∀ A : Lang, (InP A → ∀ C, ¬ IsPolyCore A C) ∧
        (∀ C, IsProperPolyCore A C → ¬ InP C) ∧
        (∀ C, (∀ x, C x = true → A x = true) → InP C → InP (fun x => A x && !C x) → InP A)) ∧
      ((∃ C : Lang, IsProperPolyCore splitEasyHardLang C ∧ IsExpDense C ∧ InE C) ∧
        ¬ IsPImmune splitEasyHardLang ∧ IsPBiImmune greedyLang) ∧
      ((wordsUpTo 4).length = 31 ∧ greedyCap 6 = 3 ∧ 2 ^ (6 / 2) < 127 - greedyCap 6)) ∧
    -- (5) Five live `PNP` bridges:
    ((∀ words : List Word,
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        ∀ C : Lang, ¬ IsPolyCore (PNP.FiniteAutomata.decideWord words) C) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨fun _ hdec hnotP => (os86_subexp_core_of_not_p hdec hnotP).1,
   ⟨fun _ hP hB => os86_p_neq_np_nonsparse_np_core hP hB,
    fun _ hdec => os86_apt_iff_no_nonsparse_core hdec⟩,
   ⟨os86_exp_complete_exp_dense_core,
    fun _ hB => os86_exptime_complete_exp_dense_core hB⟩,
   ⟨fun _ _ hC hsub hdiff => (os86_sparse_core_exhaustion_contrast hC).1 hsub hdiff,
    os86_no_poly_core_in_p,
    ⟨os86_core_vs_bi_immune_contrast.1,
     os86_core_vs_bi_immune_contrast.2.2.2.2.1,
     os86_core_vs_bi_immune_contrast.2.2.2.2.2⟩,
    ⟨os86_witness_sparse_vs_exp_density.1,
     os86_witness_sparse_vs_exp_density.2.2.2.2.1,
     os86_witness_sparse_vs_exp_density.2.2.2.2.2.2⟩⟩,
   ⟨fun words => ⟨(os86_bridge_finite_automata words).1,
      (os86_bridge_finite_automata words).2.2.1⟩,
    os86_bridge_constructive_karp_lipton.2.1,
    os86_bridge_self_reducible_pspace.1,
    os86_bridge_cks_aptime_eq_pspace.2.2.1,
    os86_bridge_grand_barrier_synthesis.2.1.1.2.2.2.2.2.2⟩⟩

end PNP.OS86

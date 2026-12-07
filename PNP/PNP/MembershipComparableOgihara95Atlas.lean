/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ogihara95MembershipCompCore
import PNP.Ogihara95FrontierPruningCore
import PNP.Ogihara95CLogCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Ogihara (1995) Membership-Comparable Atlas & Public `PNP` Bridges

This atlas unites our formalization of Mitsunori Ogihara,
*"Polynomial-Time Membership Comparable Sets"*, *SIAM Journal on Computing*,
Vol. 24, Issue 5, pp. 1068–1081 (1995), `doi:10.1137/s0097539793258131`
(conference version: *9th IEEE SCT '94*, pp. 2–11, `doi:10.1109/sct.1994.315823`),
with five existing public modules in `PNP`:

1. **`PNP.FiniteAutomata` (`bridge_finiteAutomata_inPMc`):**
   Every finite binary word list language `PNP.FiniteAutomata.decideWord words` is simultaneously
   regular (via the compiled DFA `PNP.FiniteAutomata.compile words`) and decidable by an explicit
   polynomial-time `WordProg`, placing all finite regular languages at the bottom (`InP = P-mc(1)`)
   of Ogihara's membership-comparability lattice (`InPMc g` for every `∀ N, 1 ≤ g N` and
   `InPSelective`).
2. **`PNP.ComputablePeanoProof` (`bridge_computablePeanoProof_constructive_reduction`):**
   Pairs primitive-recursive Peano proof verification (`checkProofPeanoNat_primrec`,
   `primrecPred_proof_peano`, `primrecPred_badCode`) with Ogihara's concrete clocked `WordProg`
   collapses (`ogihara95_sat_pmc_clog_implies_inP` and
   `ogihara95_np_subset_pmc_clog_implies_p_eq_np`).
3. **`PNP.CKSAPTimeEqPSPACETheorem` (`bridge_cks_log_threshold_and_compl`):**
   Connects Chandra–Kozen–Stockmeyer's logarithmic-exponent bound `pow_clog_le`
   (`(b + 1)^{c · ⌊log₂ n⌋} ≤ n^{c · b}`) and `APTIME` complementation (`aptime_compl`) with
   Ogihara's `c < 1` padding threshold (`ogihara95_padding_poly_bound`), `c = 1` sharpness
   (`ogihara95_c_eq_1_padding_fails`), and `P-mc(g)` complement closure (`pmc_closed_compl`).
4. **`PNP.SelfReduciblePSPACE` (`bridge_selfReducibility_sat_vs_qbf`):**
   Contrasts `QBF` local quantifier self-reducibility (`passesQBFLocalTests_iff_correct`,
   `encodeQBF_injective`, `qbfWord_primrec`) with `CNF-SAT` disjunctive self-reducibility
   (`isSat_iff_substVar`, `isSat_disjunctiveOrList`, `ogihara95_sat_decider_correct`).
5. **`PNP.GrandBarrierSynthesis` (`bridge_grandBarrierSynthesis_placement`):**
   Places Ogihara's contrapositive membership-comparability lower bounds
   (`ogihara95_sat_not_pmc_clog_of_not_inP`, `ogihara95_np_not_subset_pmc_clog_of_p_ne_np`)
   alongside the choice-free constructive active-variable `SAT` equivalence, Shannon non-uniform
   lower bound, and relativization barrier results from `PNP.GrandBarrierSynthesis`.

## Honest Scope Notes

- **Concrete Clocked Model:** Deterministic (`InP`), nondeterministic (`InNP`), many-one
  reducibility (`ManyOneReduces`), `P`-selectivity (`InPSelective`), `k`-cheatability
  (`InPCheatable`), and `g`-membership comparability (`InPMc g`) are grounded directly on the
  concrete step-accounted `WordProg` machine model and concrete `CNFFormula` `CNF-SAT` (`satLang`)
  without abstract complexity-class wrappers.
- **Both `SAT`-Level and Direct `NP`-Level Collapses:** `ogihara95_sat_pmc_clog_implies_manyOne_inP`
  proves `satLang ∈ P-mc(c log n) ⇒ satLang ∈ P` (and `L ∈ P` for all `L ≤_m^p satLang`), while
  `ogihara95_np_subset_pmc_clog_implies_p_eq_np` directly proves
  `(∀ L, InNP L → InPMc (c log n) L) → (∀ L, InNP L → InP L)` via witness-prefix disjunctive
  self-reducibility without requiring a separate Cook–Levin compiler for `WordProg`.
- **Subsequent Literature Extensions (Not Formalized Here):** Following Ogihara (1995),
  Beigel–Kummer–Stephan (1995) and Agrawal–Arvind (1996) extended membership comparability beyond
  the `c < 1` threshold to `O(log n)`-membership comparability (yielding `NP ⊆ P/poly` and
  polynomial-hierarchy collapse rather than `P = NP` directly), and studied truth-table reductions
  to `P-mc(g)` sets. Those post-1995 non-uniform / `O(log n)` extensions are outside the scope of
  this Ogihara (1995) formalization.
-/

namespace PNP.MembershipComparableOgihara95Atlas

open PNP.Ogihara95MembershipCompCore
open PNP.Ogihara95FrontierPruningCore
open PNP.Ogihara95CLogCollapseAndSharpnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` & Bottom of the `P-mc(g)` Lattice -/

/-- Explicit `WordProg` deciding membership in a fixed finite list `words : List Word`. -/
def progMemFiniteList : List Word → WordProg
  | [] => .const [false]
  | w :: ws => progOr (.eqWord .id (.const w)) (progMemFiniteList ws)

/-- Exact semantics of `progMemFiniteList` matching `PNP.FiniteAutomata.decideWord`. -/
theorem run_progMemFiniteList (words : List Word) (x : Word) :
    ((progMemFiniteList words).run x).headD false = PNP.FiniteAutomata.decideWord words x := by
  induction words with
  | nil =>
      simp only [progMemFiniteList, run_const, List.headD_cons]
      have hff : PNP.FiniteAutomata.decideWord ([] : List Word) x = false := by
        cases h : PNP.FiniteAutomata.decideWord ([] : List Word) x
        · rfl
        · exact absurd ((PNP.FiniteAutomata.decideWord_iff [] x).mp h) (by simp)
      exact hff.symm
  | cons w ws ih =>
      simp only [progMemFiniteList, progOr, run_cond, run_eqWord, run_id, run_const,
        List.headD_cons]
      by_cases hxw : x = w
      · subst hxw
        simp only [beq_self_eq_true, ↓reduceIte, List.headD_cons]
        exact ((PNP.FiniteAutomata.decideWord_iff (x :: ws) x).mpr List.mem_cons_self).symm
      · have hne : (x == w) = false := beq_eq_false_iff_ne.mpr hxw
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ih]
        apply Bool.eq_iff_iff.mpr
        rw [PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.decideWord_iff, List.mem_cons]
        exact ⟨Or.inr, fun h => h.resolve_left hxw⟩

/-- `progMemFiniteList words` runs in polynomial time for every finite list `words`. -/
theorem hasPolyTime_progMemFiniteList (words : List Word) :
    HasPolyTime (progMemFiniteList words) := by
  induction words with
  | nil => exact hasPolyTime_const [false]
  | cons w ws ih =>
      exact hasPolyTime_progOr (hasPolyTime_eqWord hasPolyTime_id (hasPolyTime_const w)) ih

/-- Every finite binary list language `PNP.FiniteAutomata.decideWord words` belongs to `InP`. -/
theorem decideWord_inP (words : List Word) : InP (PNP.FiniteAutomata.decideWord words) :=
  ⟨progMemFiniteList words, hasPolyTime_progMemFiniteList words, run_progMemFiniteList words⟩

/-- **Bridge 1 (`bridge_finiteAutomata_inPMc`):**
Every finite binary list language from `PNP.FiniteAutomata` is simultaneously DFA-regular and at
the base `InP = P-mc(1)` of Ogihara's membership-comparability lattice (hence `InPSelective` and
`InPMc g` for every `∀ N, 1 ≤ g N`). -/
theorem bridge_finiteAutomata_inPMc (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ input : Word, input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InPSelective (PNP.FiniteAutomata.decideWord words) ∧
    InPMc (fun _ => 1) (PNP.FiniteAutomata.decideWord words) ∧
    (∀ g : Nat → Nat, (∀ N, 1 ≤ g N) → InPMc g (PNP.FiniteAutomata.decideWord words)) := by
  have hP : InP (PNP.FiniteAutomata.decideWord words) := decideWord_inP words
  have h1 : InPMc (fun _ => 1) (PNP.FiniteAutomata.decideWord words) :=
    (p_subset_pmc_one (PNP.FiniteAutomata.decideWord words)).mp hP
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.compile_accepts words,
    hP,
    inP_implies_pSelective hP,
    h1,
    fun g hg => pmc_mono hg h1⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` Constructive Verification -/

/-- **Bridge 2 (`bridge_computablePeanoProof_constructive_reduction`):**
Pairs primitive-recursive Peano proof verification (`PNP.ComputablePeanoProof`) with Ogihara's
concrete clocked `WordProg` collapses (`SAT ∈ P-mc(c log n) ⇒ SAT ∈ P` and
`NP ⊆ P-mc(c log n) ⇒ P = NP`). -/
theorem bridge_computablePeanoProof_constructive_reduction :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ a b : Nat, 0 < a → a < b → InPMc (fun N => a * Nat.log 2 N / b) satLang → InP satLang) ∧
    (∀ a b : Nat, 0 < a → a < b →
      (∀ L : Word → Bool, InNP L → InPMc (fun N => a * Nat.log 2 N / b) L) →
      (∀ L : Word → Bool, InNP L → InP L)) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   fun _ _ ha hab hpmc => ogihara95_sat_pmc_clog_implies_inP ha hab hpmc,
   fun _ _ ha hab hNP => ogihara95_np_subset_pmc_clog_implies_p_eq_np ha hab hNP⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` Log-Threshold & Complementation -/

/-- **Bridge 3 (`bridge_cks_log_threshold_and_compl`):**
Unites Chandra–Kozen–Stockmeyer's `(b + 1)^{c · ⌊log₂ n⌋} ≤ n^{c · b}` logarithmic-exponent
bound, `PSPACE ⊆ NPSPACE`, `QBF` alternating evaluation, and `APTIME` complementation with
Ogihara's `c < 1` padding bound, `c = 1` padding failure, and `P-mc(g)` complement closure. -/
theorem bridge_cks_log_threshold_and_compl :
    (∀ b c n : Nat, 1 ≤ n → (b + 1) ^ (c * Nat.log 2 n) ≤ n ^ (c * b)) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L : Word → Bool, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (g : Nat → Nat) (A : Word → Bool), InPMc g A ↔ InPMc g (fun x => !A x)) ∧
    (∀ a b n : Nat, 0 < a → a < b →
      let N := ogiharaPadN a b n
      let k := a * Nat.log 2 N / b
      1 ≤ k ∧ 2 ^ k ≤ N ∧ 32 * 2 ^ k * (k + 1) * (n + 4) ^ 2 ≤ N) ∧
    (∀ N n : Nat, 1 ≤ N → 4 ≤ n →
      2 ^ Nat.log 2 N > N / 2 ∧ 2 ^ (Nat.log 2 N - 1) * n > N) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.pow_clog_le,
   fun _ h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
   fun _ h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
   fun g A => pmc_closed_compl g A,
   fun _ _ n ha hab => ogihara95_padding_poly_bound ha hab n,
   fun _ _ hN hn => ogihara95_c_eq_1_padding_fails hN hn⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (`QBF` vs. `CNF-SAT` Self-Reducibility) -/

/-- **Bridge 4 (`bridge_selfReducibility_sat_vs_qbf`):**
Contrasts `QBF` quantifier self-reducibility (`PNP.SelfReduciblePSPACE`) with `CNF-SAT`
disjunctive self-reducibility (`substVar`, `disjunctiveOrList`, and `ogihara95_sat_decider_correct`). -/
theorem bridge_selfReducibility_sat_vs_qbf :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (∀ (v : Nat) (φ : CNFFormula),
      isSat φ ↔ isSat (substVar v false φ) ∨ isSat (substVar v true φ)) ∧
    (∀ fs : List CNFFormula, isSat (disjunctiveOrList fs) ↔ ∃ φ ∈ fs, isSat φ) ∧
    (∀ (k : Nat) (φ : CNFFormula) (cmp : (Fin k → CNFFormula) → (Fin k → Bool)),
      φ.WellFormed = true →
      ValidComparator k (fun ψ => ψ.WellFormed = true ∧ (encodeCNF ψ).length ≤ (encodeCNF φ).length) cmp →
      (ogihara95_sat_decider k cmp φ = true ↔ isSat φ)) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   isSat_iff_substVar,
   isSat_disjunctiveOrList,
   fun _ _ _ hwf hcmp => ogihara95_sat_decider_correct hwf hcmp⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` Placement -/

/-- **Bridge 5 (`bridge_grandBarrierSynthesis_placement`):**
Places Ogihara's contrapositive `P-mc(c log n)` lower bounds for `SAT` and `NP` alongside the
choice-free constructive active-variable `SAT` equivalence, Shannon non-uniform lower bound, and
oracle relativization barrier from `PNP.GrandBarrierSynthesis`. -/
theorem bridge_grandBarrierSynthesis_placement
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (¬ InP satLang →
      (∀ a b : Nat, 0 < a → a < b → ¬ InPMc (fun N => a * Nat.log 2 N / b) satLang) ∧
      (∀ k : Nat, 1 ≤ k → ¬ InPMc (fun _ => k) satLang) ∧
      ¬ InPSelective satLang) ∧
    ((∃ L : Word → Bool, InNP L ∧ ¬ InP L) →
      ∀ a b : Nat, 0 < a → a < b →
        ∃ L' : Word → Bool, InNP L' ∧ ¬ InPMc (fun N => a * Nat.log 2 N / b) L') := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hcf.1, hcf.2.1, ⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
    ogihara95_sat_not_pmc_clog_of_not_inP,
    ogihara95_np_not_subset_pmc_clog_of_p_ne_np⟩

/-! ## Section 6: Grand Ogihara (1995) Membership-Comparable Atlas Theorem -/

/-- **Grand Atlas Theorem (`ogihara95_membership_comparable_grand_atlas`):**
Master unification of Mitsunori Ogihara (1995, *SIAM J. Comput.* 24(5):1068–1081):
1. Structural lattice (`InP ↔ P-mc(1)`, `InPSelective ⊆ P-mc(2)`, `InPCheatable k ⊆ P-mc(2^k)`,
   monotonicity, complementation, and many-one reduction closure).
2. Flagship Theorem 1 (`SAT ∈ P-mc(c log n) ⇒ SAT ∈ P` with many-one closure, and unconditional
   `NP ⊆ P-mc(c log n) ⇒ P = NP` directly on concrete clocked `InNP`).
3. Flagship Theorem 2 (constant-`k` collapse, Selman 1979 `P`-selective recovery, Beigel
   cheatable recovery, and contrapositive `P ≠ NP` lower bounds).
4. Flagship Theorem 3 (`c = 1` padding sharpness, all-zero forbidden-vector sharpness, and
   kernel-checked `decide` witnesses for `k = 2`, `k = 3`, and end-to-end 3-variable `SAT`/`UNSAT`).
5. All five live public `PNP` bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, `GrandBarrierSynthesis`). -/
theorem ogihara95_membership_comparable_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Concrete `CNF-SAT ∈ InNP` and structural lattice:
    (InNP satLang ∧
      (∀ A : Word → Bool, InP A ↔ InPMc (fun _ => 1) A) ∧
      (∀ A : Word → Bool, InPSelective A → InPMc (fun _ => 2) A) ∧
      (∀ (k : Nat) (A : Word → Bool), InPCheatable k A → InPMc (fun _ => 2 ^ k) A)) ∧
    -- (2) Flagship Theorem 1 (`c < 1` threshold collapse for `SAT` and unconditional `NP`):
    ((∀ a b : Nat, 0 < a → a < b → InPMc (fun N => a * Nat.log 2 N / b) satLang →
        InP satLang ∧ ∀ L : Word → Bool, ManyOneReduces L satLang → InP L) ∧
      (∀ a b : Nat, 0 < a → a < b →
        (∀ L : Word → Bool, InNP L → InPMc (fun N => a * Nat.log 2 N / b) L) →
        (∀ L : Word → Bool, InNP L → InP L))) ∧
    -- (3) Flagship Theorem 2 (constant-`k`, Selman 1979, Beigel cheatable recoveries):
    ((∀ k : Nat, 1 ≤ k → InPMc (fun _ => k) satLang →
        InP satLang ∧ ∀ L : Word → Bool, ManyOneReduces L satLang → InP L) ∧
      (InPSelective satLang →
        InP satLang ∧ ∀ L : Word → Bool, ManyOneReduces L satLang → InP L) ∧
      (∀ k : Nat, InPCheatable k satLang →
        InP satLang ∧ ∀ L : Word → Bool, ManyOneReduces L satLang → InP L)) ∧
    -- (4) Flagship Theorem 3 (`c = 1` sharpness & kernel-checked `decide` witnesses):
    ((∀ N n : Nat, 1 ≤ N → 4 ≤ n →
        2 ^ Nat.log 2 N > N / 2 ∧ 2 ^ (Nat.log 2 N - 1) * n > N) ∧
      checkAllPruneCases 2 = true ∧
      checkAllPruneCases 3 = true ∧
      ogihara95_sat_decider 2 sampleCmp2 sampleSat3CNF = true ∧
      ogihara95_sat_decider 2 sampleCmp2 sampleUnsat3CNF = false) ∧
    -- (5) Five public `PNP` bridges (finite automata regularity, Peano proof primrec,
    --     CKS log bound, QBF self-reducibility, and GrandBarrierSynthesis placement):
    ((∀ words : List Word,
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        InPMc (fun _ => 1) (PNP.FiniteAutomata.decideWord words)) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ b c n : Nat, 1 ≤ n → (b + 1) ^ (c * Nat.log 2 n) ≤ n ^ (c * b)) ∧
      Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hb2 := bridge_computablePeanoProof_constructive_reduction
  have hb3 := bridge_cks_log_threshold_and_compl
  have hb4 := bridge_selfReducibility_sat_vs_qbf
  have hb5 := bridge_grandBarrierSynthesis_placement
  exact ⟨⟨satLang_inNP, p_subset_pmc_one, fun _ h => pselective_subset_pmc_two h,
      fun _ _ h => pcheatable_subset_pmc h⟩,
    ⟨fun _ _ ha hab h => ogihara95_sat_pmc_clog_implies_manyOne_inP ha hab h,
      fun _ _ ha hab h => ogihara95_np_subset_pmc_clog_implies_p_eq_np ha hab h⟩,
    ⟨fun _ hk h => ogihara95_sat_pmc_const_implies_p_eq_np hk h,
      ogihara95_selman79_recovery,
      fun _ h => ogihara95_cheatable_recovery h⟩,
    ⟨fun _ _ hN hn => ogihara95_c_eq_1_padding_fails hN hn,
      ogihara95_exhaustive_k2_decide,
      ogihara95_exhaustive_k3_decide,
      ogihara95_sat_decider_3var_sat_decide.1,
      ogihara95_sat_decider_3var_unsat_decide.1⟩,
    ⟨fun words => ⟨(bridge_finiteAutomata_inPMc words).1, (bridge_finiteAutomata_inPMc words).2.2.2.2.1⟩,
      hb2.1, hb3.1, hb4.2.1, hb5.2.1⟩⟩

end PNP.MembershipComparableOgihara95Atlas

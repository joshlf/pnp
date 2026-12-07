/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BG94SharpnessAndWitnessTheorem
import PNP.TFNPUniversalQ4
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Bellare–Goldwasser (1994) Atlas: Decision Versus Search and Five Public `PNP` Bridges

This capstone module unifies our formalization of **Mihir Bellare & Shafi Goldwasser (1994)**,
*"The Complexity of Decision Versus Search"*, *SIAM Journal on Computing* **23**(1):97–119
(`doi:10.1137/s0097539792228289`), across all three core modules (`BG94SearchDecisionAndPrefixCore`,
`BG94DecisionVsSearchSeparationCore`, `BG94SharpnessAndWitnessTheorem`), and connects it to five
live public `PNP` modules:

1. **Bridge 1 — `PNP.TFNPUniversalQ4` (`bg94_bridge_tfnp_universal_q4`):**
   Connects Bellare–Goldwasser's total `NP` search relations (`TotalSearchRel R`, where
   `decisionLang R = {0, 1}* ∈ P` yields zero oracle bits and `FPReducesToDecision R ↔ SearchInFP R`,
   and surjective worst-case one-way functions separate search from decision) with the
   unconditional syntactic `TFNP` totality and universal-`Q4` results for the switched `PPP^O`
   search problem (`switched_pa_verifier_clocked`, `switched_pa_search_total`,
   `switched_pa_tfnpExists`, `switched_pa_q4`, `switched_pa_uTFNP_psi`).
2. **Bridge 2 — `PNP.SelfReduciblePSPACE` (`bg94_bridge_self_reducible_pspace`):**
   Contrasts prefix self-reducibility (`cnfSatRel_prefixSelfReducible`,
   `bg94_sat_search_reduces_to_decision`) and the universal `Search(R) ∈ FP^{NP}` upper bound
   against Bellare–Goldwasser's non-self-reducible `NP` relations (`EE ≠ NEE` and relativized
   `bg94Oracle`) alongside `SelfReduciblePSPACE`'s `bstarQBF_collapsing` and unconditional
   refutation of uniform `QBF`-collapsing oracle solvers (`no_uniform_qbf_collapsing_solver`).
3. **Bridge 3 — `PNP.FiniteAutomata` (`bg94_bridge_finite_automata_collapse`):**
   Constructively compiles every finite regular word language from `PNP.FiniteAutomata` into a
   concrete `WordProg` (`finiteListDeciderProg`, proving `InP (decideWord words)`) and proves that
   every finite witness relation `finitePairRel pairs` is an `NP` relation whose decision language
   is regular (`list_language_regular`) and in `P`, while both `SearchInFP` and
   `FPReducesToDecision` collapse unconditionally into `FP`.
4. **Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`bg94_bridge_cks_aptime_pspace_ladder`):**
   Connects Chandra–Kozen–Stockmeyer's alternation-space-time identities (`APTIME = PSPACE`,
   `APSPACE = EXPTIME`, `TQBF ∈ ATIME(n)`) with Bellare–Goldwasser's class inclusions and
   exponential/double-exponential padding ladder (`P ⊆ UP ⊆ NP`, `E ⊆ NE`, `EE ⊆ NEE`, upward
   translations, and conditional `E ≠ NE` / `EE ≠ NEE` search-vs-decision separations).
5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`bg94_bridge_grand_barrier_synthesis`):**
   Unites Bellare–Goldwasser's `EE ≠ NEE`, `P ≠ UP`, one-way-function, and relativized
   `Search ≰_T^p Decision` separations plus `Search(R) ∈ FP^{NP}` with the constructive
   active-variable SAT equivalence, Shannon non-uniform circuit lower bound
   (`diagonalHardLang ∉ P/poly`), and the four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`). The consistency hypothesis
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated to Bridge 5
   and the unified grand atlas `decision_vs_search_bellare_goldwasser_94_atlas`.
-/

set_option autoImplicit false

namespace PNP.BG94

open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Bridge 1: Total Search Relations and Syntactic `TFNP` (`PNP.TFNPUniversalQ4`) -/

/-- **Bridge 1 (`bg94_bridge_tfnp_universal_q4`):**
Unites Bellare–Goldwasser's analysis of total `NP` search relations (`L_R = {0, 1}* ∈ P`, zero-bit
oracle collapse `FPReducesToDecision R ↔ SearchInFP R`, and surjective worst-case one-way function
separations) with the unconditional `Peano`-provable totality and universal-`Q4` theorems of
`PNP.TFNPUniversalQ4` for the switched `PPP^O` search problem. -/
theorem bg94_bridge_tfnp_universal_q4 :
    -- (A) BG94 total search relations: trivial decision language & zero-bit oracle collapse:
    (∀ R : SearchRel, TotalSearchRel R →
      (∀ x : Word, decisionLang R x = true) ∧
      InP (decisionLang R) ∧
      (FPReducesToDecision R ↔ SearchInFP R)) ∧
    -- (B) Surjective worst-case OWF gives a total NP search relation outside FP^{L_R}:
    (∀ f : Word → Word, IsWorstCaseOWF f → Function.Surjective f →
      NPRelation (preimageRel f) ∧
      (∀ y : Word, decisionLang (preimageRel f) y = true) ∧
      InP (decisionLang (preimageRel f)) ∧
      ¬ FPReducesToDecision (preimageRel f)) ∧
    -- (C) Unconditional syntactic TFNP totality & universal Q4 from `PNP.TFNPUniversalQ4`:
    (FFL.FirstOrder.Arithmetic.Peano ⊢
        PNP.TFNPUniversalQ4.tfnpVerifierClocked
          PNP.TFNPUniversalQ4.switchedOracleDef
          PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊢
        PNP.TFNPUniversalQ4.tfnpSearchTotal
          PNP.TFNPUniversalQ4.switchedOracleDef
          PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊢
        PNP.TFNPUniversalQ4.tfnpExists
          PNP.TFNPUniversalQ4.switchedOracleDef
          PNP.TFNPUniversalQ4.vCodePPP 25 1) ∧
    PNP.TFNPUniversalQ4.TFNP_Q4
      PNP.TFNPUniversalQ4.switchedOracleDef
      PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊢
        (PNP.TFNPUniversalQ4.tfnpPsi
          PNP.TFNPUniversalQ4.switchedOracleDef
          PNP.TFNPUniversalQ4.vCodePPP 25 1)/[
            (↑(PNP.TFNPUniversalQ4.uTFNPCode PNP.TFNPUniversalQ4.vCodePPP) :
              FFL.FirstOrder.ClosedTerm ℒₒᵣ)]) := by
  refine ⟨fun R hTot =>
      ⟨(totalSearchRel_decisionLang_eq_constTrue hTot).1,
       (totalSearchRel_decisionLang_eq_constTrue hTot).2,
       (total_decision_oracle_zero_bits hTot).2⟩,
    fun f howf hsurj => bg94_surjective_owf_implies_total_search_not_reducible howf hsurj,
    PNP.TFNPUniversalQ4.switched_pa_verifier_clocked,
    PNP.TFNPUniversalQ4.switched_pa_search_total,
    PNP.TFNPUniversalQ4.switched_pa_tfnpExists,
    PNP.TFNPUniversalQ4.switched_pa_q4,
    PNP.TFNPUniversalQ4.switched_pa_uTFNP_psi⟩

/-! ## Bridge 2: Self-Reducibility vs. Non-Self-Reducibility (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 2 (`bg94_bridge_self_reducible_pspace`):**
Contrasts prefix self-reducibility of `CNF-SAT` (`Search(SAT) ≤_T^p SAT`) and the universal
`Search(R) ∈ FP^{NP}` upper bound against Bellare–Goldwasser's non-self-reducible `NP` relations
(under `EE ≠ NEE` and relative to `bg94Oracle`), paired with `PNP.SelfReduciblePSPACE`'s
`QBF`-collapsing oracle `bstarQBF` and unconditional refutation of uniform `QBF`-collapsing
solvers (`no_uniform_qbf_collapsing_solver`). -/
theorem bg94_bridge_self_reducible_pspace :
    -- (A) Positive self-reducibility side:
    (PrefixSelfReducible cnfSatRel ∧
      FPReducesToDecision cnfSatRel ∧
      (∀ R : SearchRel, NPRelation R → SearchInFPNP R)) ∧
    -- (B) Negative non-self-reducibility side (conditional EE ≠ NEE + unconditional relativized):
    (((∃ A : Lang, InNEE A ∧ ¬ InEE A) →
        ∃ R : SearchRel, NPRelation R ∧ ¬ FPReducesToDecision R) ∧
      (∃ (O : Lang) (R : SearchRel),
        RelNPRelation O R ∧
        InP (decisionLang R) ∧
        InPO O (decisionLang R) ∧
        (∀ x : Word, decisionLang R x = decide (1 ≤ x.length ∧ x = unary x.length)) ∧
        (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval O)) ∧
        (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval (pairOracle O (decisionLang R)))))) ∧
    -- (C) Live `PNP.SelfReduciblePSPACE` QBF-collapsing oracle & non-uniformity refutation:
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨cnfSatRel_prefixSelfReducible,
    bg94_sat_search_reduces_to_decision,
    fun _ hR => bg94_search_always_in_fp_np hR⟩,
   ⟨bg94_ne_neq_eee_implies_search_not_reducible_to_decision,
    bg94_oracle_search_strictly_harder_than_decision⟩,
   ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩⟩

/-! ## Bridge 3: Regular Witness Languages Collapse into `FP` (`PNP.FiniteAutomata`) -/

/-- Concrete `WordProg` deciding membership in an explicit finite list of binary words. -/
def finiteListDeciderProg : List Word → WordProg
  | [] => .const [false]
  | w :: ws => (WordProg.eqW .id (.const w)).orB (finiteListDeciderProg ws)

/-- Exact acceptance of `finiteListDeciderProg words`: matches `PNP.FiniteAutomata.decideWord words`
on every input word. -/
theorem finiteListDeciderProg_accepts (words : List Word) (x : Word) :
    (finiteListDeciderProg words).accepts x = PNP.FiniteAutomata.decideWord words x := by
  induction words with
  | nil =>
    have hfalse : PNP.FiniteAutomata.decideWord ([] : List Word) x = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := (PNP.FiniteAutomata.decideWord_iff [] x).mp h
      simp at this
    rw [hfalse]
    rfl
  | cons w ws ih =>
    unfold finiteListDeciderProg
    rw [WordProg.accepts_orB, ih]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.decideWord_iff]
    simp only [WordProg.accepts, WordProg.eval, wordToBool_singleton, List.mem_cons]
    exact or_congr_left (@decide_eq_true_iff _ _)

/-- Every finite regular language compiled by `PNP.FiniteAutomata` lies in `InP`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) :=
  ⟨finiteListDeciderProg words, finiteListDeciderProg_accepts words⟩

/-- Explicit finite witness search relation specified by a finite list of `(instance, witness)`
pairs. -/
def finitePairRel (pairs : List (Word × Word)) : SearchRel :=
  fun x y => decide ((x, y) ∈ pairs)

/-- Maximum witness length across a finite pair table. -/
def finitePairMaxWitLen : List (Word × Word) → Nat
  | [] => 0
  | p :: ps => max p.2.length (finitePairMaxWitLen ps)

private theorem mem_finitePairMaxWitLen {pairs : List (Word × Word)} {x y : Word}
    (h : (x, y) ∈ pairs) : y.length ≤ finitePairMaxWitLen pairs := by
  induction pairs with
  | nil => simp at h
  | cons p ps ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hps
    · exact le_max_left _ _
    · exact le_trans (ih hps) (le_max_right _ _)

/-- Concrete `WordProg` verifier for `finitePairRel pairs` on `pairWord x y`. -/
def finitePairVerifierProg : List (Word × Word) → WordProg
  | [] => .const [false]
  | p :: ps =>
    ((WordProg.eqW .fst (.const p.1)).andB (WordProg.eqW .snd (.const p.2))).orB
      (finitePairVerifierProg ps)

/-- Exact acceptance of `finitePairVerifierProg pairs` on `pairWord x y`. -/
theorem finitePairVerifierProg_accepts (pairs : List (Word × Word)) (x y : Word) :
    (finitePairVerifierProg pairs).accepts (pairWord x y) = finitePairRel pairs x y := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    unfold finitePairVerifierProg finitePairRel
    rw [WordProg.accepts_orB, WordProg.accepts_andB, ih]
    apply Bool.eq_iff_iff.mpr
    simp only [finitePairRel, WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
      Prod.ext_iff]

/-- Concrete `WordProg` witness lookup solver for `finitePairRel pairs`. -/
def finitePairSearchProg : List (Word × Word) → WordProg
  | [] => .const []
  | p :: ps => .ite (.eqW .id (.const p.1)) (.const p.2) (finitePairSearchProg ps)

/-- `finitePairSearchProg pairs` solves `Search(finitePairRel pairs)` in `FP`. -/
theorem finitePairSearchProg_solves (pairs : List (Word × Word)) :
    SolvesSearch (finitePairRel pairs) (finitePairSearchProg pairs).eval := by
  induction pairs with
  | nil =>
    intro x ⟨y, hy⟩
    simp [finitePairRel] at hy
  | cons p ps ih =>
    intro x hx
    by_cases hxp : x = p.1
    · subst hxp
      have heval : (finitePairSearchProg (p :: ps)).eval p.1 = p.2 := by
        simp [finitePairSearchProg, WordProg.eval]
      rw [heval]
      simp [finitePairRel]
    · have heval : (finitePairSearchProg (p :: ps)).eval x = (finitePairSearchProg ps).eval x := by
        simp [finitePairSearchProg, WordProg.eval, hxp]
      rw [heval]
      obtain ⟨y, hy⟩ := hx
      simp only [finitePairRel, List.mem_cons, decide_eq_true_eq] at hy
      have hyps : ∃ y' : Word, finitePairRel ps x y' = true := by
        rcases hy with heq | hrest
        · exact absurd (congrArg Prod.fst heq) hxp
        · exact ⟨y, by simp [finitePairRel, hrest]⟩
      have hsol := ih x hyps
      simp only [finitePairRel, decide_eq_true_eq] at hsol ⊢
      exact List.mem_cons_of_mem p hsol

/-- **Bridge 3 (`bg94_bridge_finite_automata_collapse`):**
For every finite witness table `pairs : List (Word × Word)`:
1. `finitePairRel pairs` is a concrete `NP` relation (`NPRelation`);
2. Its decision language agrees pointwise with `PNP.FiniteAutomata.decideWord (pairs.map Prod.fst)`,
   is regular (`Language.IsRegular` via `PNP.FiniteAutomata.list_language_regular`), and lies in
   `InP`;
3. Both its search problem (`SearchInFP`) and search-to-decision reduction
   (`FPReducesToDecision`) collapse unconditionally into `FP` (in contrast to general `NP`
   relations under `EE ≠ NEE` or `P ≠ UP`). -/
theorem bg94_bridge_finite_automata_collapse (pairs : List (Word × Word)) :
    NPRelation (finitePairRel pairs) ∧
    (∀ x : Word, decisionLang (finitePairRel pairs) x =
      PNP.FiniteAutomata.decideWord (pairs.map Prod.fst) x) ∧
    Language.IsRegular
      ({x : Word | decisionLang (finitePairRel pairs) x = true} : Language Bool) ∧
    InP (decisionLang (finitePairRel pairs)) ∧
    SearchInFP (finitePairRel pairs) ∧
    FPReducesToDecision (finitePairRel pairs) := by
  have hNP : NPRelation (finitePairRel pairs) :=
    ⟨PolyBound.const (finitePairMaxWitLen pairs), finitePairVerifierProg pairs,
     fun x y h => by
       simp only [finitePairRel, decide_eq_true_eq] at h
       have := mem_finitePairMaxWitLen h
       simp only [PolyBound.eval_const]; omega,
     finitePairVerifierProg_accepts pairs⟩
  have hEq : ∀ x : Word, decisionLang (finitePairRel pairs) x =
      PNP.FiniteAutomata.decideWord (pairs.map Prod.fst) x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [decisionLang_eq_true_iff, PNP.FiniteAutomata.decideWord_iff, List.mem_map]
    constructor
    · rintro ⟨y, hy⟩
      simp only [finitePairRel, decide_eq_true_eq] at hy
      exact ⟨(x, y), hy, rfl⟩
    · rintro ⟨⟨x', y'⟩, hp, rfl⟩
      exact ⟨y', by simp [finitePairRel, hp]⟩
  have hReg : Language.IsRegular
      ({x : Word | decisionLang (finitePairRel pairs) x = true} : Language Bool) := by
    have hset : ({x : Word | decisionLang (finitePairRel pairs) x = true} : Language Bool) =
        {x : Word | x ∈ pairs.map Prod.fst} := by
      ext x
      change decisionLang (finitePairRel pairs) x = true ↔ x ∈ pairs.map Prod.fst
      rw [hEq x, PNP.FiniteAutomata.decideWord_iff]
    rw [hset]
    exact PNP.FiniteAutomata.list_language_regular (pairs.map Prod.fst)
  have hP : InP (decisionLang (finitePairRel pairs)) :=
    ⟨finiteListDeciderProg (pairs.map Prod.fst), fun x =>
      (finiteListDeciderProg_accepts (pairs.map Prod.fst) x).trans (hEq x).symm⟩
  have hFP : SearchInFP (finitePairRel pairs) :=
    ⟨finitePairSearchProg pairs, finitePairSearchProg_solves pairs⟩
  exact ⟨hNP, hEq, hReg, hP, hFP, searchInFP_implies_fpReducesToDecision hFP⟩

/-! ## Bridge 4: Alternation-Space-Time & Exponential Padding Ladder (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 4 (`bg94_bridge_cks_aptime_pspace_ladder`):**
Connects the Chandra–Kozen–Stockmeyer alternation-space-time identities
(`APTIME = PSPACE`, `APSPACE = EXPTIME`, `TQBF ∈ ATIME(n)`) from `PNP.CKSAPTimeEqPSPACETheorem`
with Bellare–Goldwasser's polynomial-to-double-exponential padding ladder (`P ⊆ UP ⊆ NP`,
`E ⊆ NE`, `EE ⊆ NEE`, upward translations, and conditional `E ≠ NE` / `EE ≠ NEE`
search-vs-decision separations). -/
theorem bg94_bridge_cks_aptime_pspace_ladder :
    -- (A) BG94 class inclusions and upward padding translations:
    ((∀ L : Lang, InP L → InUP L) ∧
      (∀ L : Lang, InUP L → InNP L) ∧
      (∀ L : Lang, InE L → InNE L) ∧
      (∀ L : Lang, InEE L → InNEE L) ∧
      ((∀ L : Lang, InNP L → InP L) → ∀ L : Lang, InNE L → InE L) ∧
      ((∀ L : Lang, InNP L → InP L) → ∀ L : Lang, InNEE L → InEE L)) ∧
    -- (B) BG94 exponential & double-exponential padding separations:
    (((∃ L : Lang, InNE L ∧ ¬ InE L) →
        ∃ R : SearchRel, NPRelation R ∧ ¬ InP (decisionLang R) ∧ ¬ SearchInFP R) ∧
      ((∃ A : Lang, InNEE A ∧ ¬ InEE A) →
        ∃ R : SearchRel, NPRelation R ∧ ¬ FPReducesToDecision R)) ∧
    -- (C) CKS alternation-space-time identities (`APTIME = PSPACE`, `APSPACE = EXPTIME`, `TQBF`):
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
              (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (S : ℕ → ℕ) (b : ℕ),
        PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧ ∀ x : List Bool,
        (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (S x.length))
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
          Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
        PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (S x.length)) ≤
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
            (b + 1)) :=
  ⟨⟨fun _ => inP_subset_inUP,
    fun _ => inUP_subset_inNP,
    fun _ => inE_subset_inNE,
    fun _ => inEE_subset_inNEE,
    inP_eq_inNP_implies_inE_eq_inNE,
    inP_eq_inNP_implies_inEE_eq_inNEE⟩,
   ⟨bg94_ne_neq_e_implies_tally_search_fails,
    bg94_ne_neq_eee_implies_search_not_reducible_to_decision⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations.1⟩

/-! ## Bridge 5: Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`bg94_bridge_grand_barrier_synthesis`):**
Unites Bellare–Goldwasser (1994)'s conditional (`EE ≠ NEE`, `P ≠ UP`, one-way function) and
unconditional relativized (`bg94_oracle_search_strictly_harder_than_decision`) separations and
`Search(R) ∈ FP^{NP}` upper bound with the constructive active-variable SAT equivalence and
Shannon non-uniform circuit lower bound from `unconditional_constructive_separations_choice_free`
plus the four-barrier synthesis from `PNP.GrandBarrierSynthesis`.
Note: `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated to this
bridge and the unified grand atlas below. -/
theorem bg94_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Bellare–Goldwasser 1994 separations & FP^{NP} upper bound:
    (((∃ A : Lang, InNEE A ∧ ¬ InEE A) →
        ∃ R : SearchRel, NPRelation R ∧ SearchInFPNP R ∧ ¬ FPReducesToDecision R) ∧
      ((∃ L : Lang, InUP L ∧ ¬ InP L) ↔
        (∃ f : Word → Word, Function.Injective f ∧ IsWorstCaseOWF f)) ∧
      (∀ f : Word → Word, IsWorstCaseOWF f → InP (rangeLang f) →
        NPRelation (preimageRel f) ∧ InP (decisionLang (preimageRel f)) ∧
        ¬ FPReducesToDecision (preimageRel f) ∧ ¬ SearchInFP (preimageRel f)) ∧
      (∃ (O : Lang) (R : SearchRel),
        RelNPRelation O R ∧ InP (decisionLang R) ∧ InPO O (decisionLang R) ∧
        (∀ x : Word, decisionLang R x = decide (1 ≤ x.length ∧ x = unary x.length)) ∧
        (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval O)) ∧
        (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval (pairOracle O (decisionLang R))))) ∧
      (∀ R : SearchRel, NPRelation R → SearchInFPNP R)) ∧
    -- (B) Constructive choice-free SAT & Shannon non-uniform circuit lower bound:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (C) Four-barrier & escape-route synthesis (relativization, natural proofs, time-space, meta-complexity):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : List Bool,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : List Bool) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          FFL.FirstOrder.Semiformula.Evalb (M := Nat) ![]
            PNP.CoNPQuestionsAndKPT.coSatExists))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨bg94_ee_neq_nee_separates_fpLR_from_fpNP,
          bg94_p_neq_up_iff_exists_honest_1to1_owf,
          fun _ howf hr => bg94_owf_implies_search_not_reducible_to_decision howf hr,
          bg94_oracle_search_strictly_harder_than_decision,
          fun _ hR => bg94_search_always_in_fp_np hR⟩,
         ⟨hcf.1, hcf.2.1⟩,
         h4b⟩

/-! ## Unified Bellare–Goldwasser (1994) Atlas Theorems -/

/-- **Unconditional Core Atlas (`decision_vs_search_bellare_goldwasser_94_core_atlas`):**
Zero-`Peano`-consistency capstone uniting all Bellare–Goldwasser (1994) theorems across Files 1–3
(positive prefix self-reduction on `CNF-SAT` and `NP`-complete languages, `P = NP` collapse
equivalence, `E ≠ NE` exponential padding, Flagship Theorem 1 `EE ≠ NEE`, Flagship Theorem 2
unconditional relativized `bg94Oracle` separation, Flagship Theorem 3 OWF & `P ≠ UP` equivalence,
all three sharpness contrasts, and all four `decide`-checked finite witnesses) with Bridges 1–4. -/
theorem decision_vs_search_bellare_goldwasser_94_core_atlas :
    -- (1) Positive side: self-reducible, CNF-SAT, NP-complete, and P = NP collapse equivalence:
    ((∀ R : SearchRel, PrefixSelfReducible R → FPReducesToDecision R) ∧
      FPReducesToDecision cnfSatRel ∧
      (∀ R : SearchRel, NPCompleteSearch R → FPReducesToDecision R) ∧
      ((∀ L : Lang, InNP L → InP L) ↔ (∀ R : SearchRel, NPRelation R → SearchInFP R))) ∧
    -- (2) Flagship Separations 1, 2, 3 (conditional EE ≠ NEE / E ≠ NE / P ≠ UP / OWF + unconditional oracle):
    (((∃ L : Lang, InNE L ∧ ¬ InE L) →
        ∃ R : SearchRel, NPRelation R ∧ ¬ InP (decisionLang R) ∧ ¬ SearchInFP R) ∧
      ((∃ A : Lang, InNEE A ∧ ¬ InEE A) →
        ∃ R : SearchRel, NPRelation R ∧ ¬ FPReducesToDecision R) ∧
      (∃ (O : Lang) (R : SearchRel),
        RelNPRelation O R ∧ InP (decisionLang R) ∧ InPO O (decisionLang R) ∧
        (∀ x : Word, decisionLang R x = decide (1 ≤ x.length ∧ x = unary x.length)) ∧
        (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval O)) ∧
        (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval (pairOracle O (decisionLang R))))) ∧
      (∀ f : Word → Word, IsWorstCaseOWF f → InP (rangeLang f) →
        NPRelation (preimageRel f) ∧ InP (decisionLang (preimageRel f)) ∧
        ¬ FPReducesToDecision (preimageRel f) ∧ ¬ SearchInFP (preimageRel f)) ∧
      ((∃ L : Lang, InUP L ∧ ¬ InP L) ↔
        (∃ f : Word → Word, Function.Injective f ∧ IsWorstCaseOWF f))) ∧
    -- (3) Sharpness contrasts & 4 `decide`-verified finite witnesses:
    (((∀ L : Lang, InNP L → InP L) →
        (∀ L : Lang, InNE L → InE L) ∧
        (∀ L : Lang, InNEE L → InEE L) ∧
        (∀ L : Lang, InUP L → InP L) ∧
        (¬ ∃ f : Word → Word, Function.Injective f ∧ IsWorstCaseOWF f) ∧
        (∀ R : SearchRel, NPRelation R → SearchInFP R ∧ FPReducesToDecision R)) ∧
      (∀ R : SearchRel, NPRelation R → SearchInFPNP R) ∧
      (cnfPrefixSearchTrace witnessFormula3).1 = [true, false, true] ∧
      (∀ y : Fin 8, fin8PermDecision y = true ∧ fin8PermInv y ≠ y) ∧
      (∀ y : Fin 8, (fin8PrefixSearchTrace y).1 = fixedBits 3 (fin8PermInv y).val) ∧
      (boundedSearcherFin8 plantedFin8Oracle = boundedSearcherFin8 emptyFin8Oracle ∧
        plantedFin8Oracle 1 = true ∧
        plantedFin8Oracle (boundedSearcherFin8 plantedFin8Oracle).1 = false)) ∧
    -- (4) Bridges 1–4 (`TFNPUniversalQ4`, `SelfReduciblePSPACE`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`):
    (PNP.TFNPUniversalQ4.TFNP_Q4
        PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ pairs : List (Word × Word),
        NPRelation (finitePairRel pairs) ∧
        InP (decisionLang (finitePairRel pairs)) ∧
        SearchInFP (finitePairRel pairs) ∧
        FPReducesToDecision (finitePairRel pairs)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f)) := by
  have hw1 := witness1_cnf3_prefix_search_recovers_sat
  have hw2 := witness2_fin8_perm_trivial_decision
  have hw3 := witness3_fin8_fp_np_prefix_trace
  have hw4 := witness4_fin8_oracle_stage_diagonalization
  refine ⟨⟨fun _ h => bg94_self_reducible_search_reduces_to_decision h,
           bg94_sat_search_reduces_to_decision,
           fun _ h => bg94_np_complete_search_reduces_to_decision h,
           bg94_p_eq_np_collapse_equiv⟩,
          ⟨bg94_ne_neq_e_implies_tally_search_fails,
           bg94_ne_neq_eee_implies_search_not_reducible_to_decision,
           bg94_oracle_search_strictly_harder_than_decision,
           fun _ howf hr => bg94_owf_implies_search_not_reducible_to_decision howf hr,
           bg94_p_neq_up_iff_exists_honest_1to1_owf⟩,
          ⟨bg94_p_eq_np_collapses_search_to_decision,
           fun _ hR => bg94_search_always_in_fp_np hR,
           hw1.1,
           fun y => ⟨hw2.1 y, hw2.2.2.2.1 y⟩,
           fun y => (hw3 y).1,
           ⟨Prod.ext hw4.2.2.2.2.1 hw4.2.2.2.2.2.1,
            hw4.2.2.2.2.2.2.1, hw4.2.2.2.2.2.2.2.1⟩⟩,
          ⟨PNP.TFNPUniversalQ4.switched_pa_q4,
           PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
           fun pairs =>
             let h := bg94_bridge_finite_automata_collapse pairs
             ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
           PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩⟩

/-- **Unified Bellare–Goldwasser (1994) Grand Atlas
(`decision_vs_search_bellare_goldwasser_94_atlas`):**
Grand capstone uniting `decision_vs_search_bellare_goldwasser_94_core_atlas` with Bridge 5
(`bg94_bridge_grand_barrier_synthesis` under `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`),
linking Bellare–Goldwasser's decision-vs-search framework across all five public `PNP` bridges. -/
theorem decision_vs_search_bellare_goldwasser_94_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Full Bellare–Goldwasser (1994) positive, conditional, relativized, sharpness & witness core:
    ((∀ R : SearchRel, PrefixSelfReducible R → FPReducesToDecision R) ∧
      FPReducesToDecision cnfSatRel ∧
      (∀ R : SearchRel, NPCompleteSearch R → FPReducesToDecision R) ∧
      ((∀ L : Lang, InNP L → InP L) ↔ (∀ R : SearchRel, NPRelation R → SearchInFP R)) ∧
      ((∃ A : Lang, InNEE A ∧ ¬ InEE A) →
        ∃ R : SearchRel, NPRelation R ∧ SearchInFPNP R ∧ ¬ FPReducesToDecision R) ∧
      ((∃ L : Lang, InUP L ∧ ¬ InP L) ↔
        (∃ f : Word → Word, Function.Injective f ∧ IsWorstCaseOWF f)) ∧
      (∃ (O : Lang) (R : SearchRel),
        RelNPRelation O R ∧ InP (decisionLang R) ∧ InPO O (decisionLang R) ∧
        (∀ x : Word, decisionLang R x = decide (1 ≤ x.length ∧ x = unary x.length)) ∧
        (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval O)) ∧
        (∀ M : OracleWordProg, ¬ SolvesSearch R (M.eval (pairOracle O (decisionLang R))))) ∧
      (∀ R : SearchRel, NPRelation R → SearchInFPNP R)) ∧
    -- (2) Bridges 1–4 (`TFNPUniversalQ4`, `SelfReduciblePSPACE`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`):
    (PNP.TFNPUniversalQ4.TFNP_Q4
        PNP.TFNPUniversalQ4.switchedOracleDef
        PNP.TFNPUniversalQ4.vCodePPP 25 1 ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ pairs : List (Word × Word),
        NPRelation (finitePairRel pairs) ∧
        InP (decisionLang (finitePairRel pairs)) ∧
        SearchInFP (finitePairRel pairs) ∧
        FPReducesToDecision (finitePairRel pairs)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    -- (3) Bridge 5 (`GrandBarrierSynthesis` constructive core + four-barrier panorama):
    (((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
        ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
            (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
          ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
          ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
          (∀ q : List Bool,
            PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
          (FFL.FirstOrder.Arithmetic.Peano ⊬
            PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T)))) := by
  have hcore := decision_vs_search_bellare_goldwasser_94_core_atlas
  have hgb := bg94_bridge_grand_barrier_synthesis
  exact ⟨⟨hcore.1.1, hcore.1.2.1, hcore.1.2.2.1, hcore.1.2.2.2,
          hgb.1.1, hgb.1.2.1, hgb.1.2.2.2.1, hgb.1.2.2.2.2⟩,
         hcore.2.2.2,
         ⟨hgb.2.1, hgb.2.2.1⟩⟩

end PNP.BG94

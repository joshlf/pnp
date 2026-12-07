/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.HZ96ImmunityAndStrongSelfRedCore
import PNP.HZ96ProfileCollisionAndPreclusionCore
import PNP.HZ96ExpBiImmuneExistenceAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Strong Self-Reducibility Precludes Strong Immunity Atlas (Hemaspaandra–Zimand 1996)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Lane A.
Hemaspaandra and Marius Zimand, *"Strong Self-Reducibility Precludes Strong Immunity"*,
*Mathematical Systems Theory* **29**(5):535–548 (1996), `doi:10.1007/bf01184814`, together with
five structural bridges to live public automata, computability, alternation, self-reducibility,
and barrier-synthesis modules:

1. **Clocked Complexity, Immunity Hierarchy & Cylinders (`PNP.HZ96ImmunityAndStrongSelfRedCore`):**
   - Concrete step-charged word-machine evaluator `HZProg` (`evalHZ`, `EvalTo`), polynomial and
     exponential classes (`PolyFn`, `InP`, `InEXP`, `inP_sub_inEXP`), immunity predicates
     (`IsPImmune`, `IsPBiImmune`, `HasInfinitePEquivPairs`, `IsStronglyPBiImmune`),
     Balcázar–Schöning finite-to-one characterization (`bs85_p_bi_immune_iff_every_m_red_finite_to_one`)
     and collision obstruction (`bs85_strong_bi_immunity_blocks_m_collisions`), and paddable
     cylinder refutations (`paddableCylinder_not_p_immune`, `paddableCylinder_not_strongly_p_bi_immune`,
     instantiated on binary `CNF-SAT` and `QBF`).
2. **Profile Pigeonhole Extraction & Preclusion (`PNP.HZ96ProfileCollisionAndPreclusionCore`):**
   - **Flagship Theorem 1 (`hz96_adaptive_strong_self_red_gives_p_equiv_pairs`,
     `hz96_adaptive_strong_self_red_not_strongly_bi_immune`):** Every adaptively ultra-short
     strongly self-reducible language (`2^(2^(2^(m n + 1) - 1)) ≤ poly(n)`) admits a uniform `InP`
     profile-table collision finder, a non-almost-1-to-1 `≤_m^p`-self-reduction, and an infinite
     `InP` pair-equivalence relation, refuting `IsStronglyPBiImmune`.
   - **Flagship Theorem 2 (`hz96_btt_log_self_red_gives_p_equiv_pairs`,
     `hz96_btt_log_self_red_not_strongly_bi_immune`):** Every `k-tt` logarithmic-shrinkage
     self-reducible language (`(2^(m n + 1))^k * 2^(2^k) ≤ poly(n)`) admits a uniform `InP`
     canonical-form collision finder, refuting `IsStronglyPBiImmune`.
3. **Constructive `EXP` Existence, Non-Self-Reducibility & Sharpness
   (`PNP.HZ96ExpBiImmuneExistenceAndSharpnessTheorem`):**
   - Exact pair-equivalence characterization (`not_hasInfinitePEquivPairs_iff_isStronglyPBiImmune`).
   - **Flagship Theorem 3 (`hz96_exists_strongly_p_bi_immune_in_exp`,
     `hz96_exp_not_all_strongly_self_reducible`):** Explicit priority stage diagonalization
     constructing `diagLang ∈ InEXP` (`diagProg`) that is strongly `P`-bi-immune and hence admits
     neither adaptive ultra-short strong self-reducibility, nor `k-tt` logarithmic-shrinkage
     self-reducibility for any `k`, nor a paddable cylinder structure.
   - **Sharpness Hierarchy & `decide` Witnesses:**
     Strict `InP ⊊ InEXP` separation (`diagLang_not_inP`), sparse `P`-immune non-bi-immune
     separation (`sparse_p_immune_not_bi_immune_in_exp`), `P`-bi-immune non-strongly-bi-immune
     separation (`p_bi_immune_not_strongly_bi_immune_in_exp`), and kernel-decided pigeonhole
     witnesses (`profile_pigeonhole_five_inputs_decide`, `sampleOneTT_collision_decide`,
     `oneTT_pigeonhole_five_inputs_decide`).
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles `prefix00 = {00} · {0, 1}^*` and `{1^n}` into
     explicit DFAs (`prefix00DFA`, `allTrueDFA`), shows every compiled finite-word DFA from
     `PNP.FiniteAutomata.compile` lies in `InP`, and proves that any infinite regular `InP` subset
     precludes `P`-immunity (`regular_inP_subset_refutes_p_immunity`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_candidate`, `primrecPred_badCode`) with effective
     `EXP` strong bi-immunity diagonalization (`diagLang_inEXP`, `diagLang_not_inP`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Compiles any `BTTLogSelfRedWitness k L` into
     a depth-3 CKS alternating machine `bttATM L` (`bttATM_dfsEval_eq`) whose `dfsEval` output is
     preserved by `k-tt` canonical-form collisions, paired with `aptime_pspace_simulations`,
     `alogspace_p_simulations`, `apspace_exptime_simulations`, and `qbf_in_dspace`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Instantiates the paddable-cylinder obstruction
     directly on `cylinderOf PNP.SelfReduciblePSPACE.qbfWord`
     (`publicQBF_cylinder_not_immune_and_not_strongly_bi_immune`), contrasting `PSPACE` downward
     self-reducibility (`passesQBFLocalTests_iff_correct`, `encodeQBF_restrict_length_lt`) with
     `diagLang ∈ InEXP`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Hemaspaandra–Zimand theory
     and Bridges 1–4 with `unconditional_constructive_separations_choice_free` (unconditionally in
     `strongImmunitySelfRed_hz96_grand_atlas`) and pairs it with the consistency-conditional
     four-barrier synthesis strictly under `[Entailment.Consistent Peano]`
     (`strongImmunitySelfRed_hz96_with_barriers`).

## Prior Art Credit & Honest Scope Notes

- **Foundations:** L. A. Hemaspaandra and M. Zimand, *"Strong Self-Reducibility Precludes Strong
  Immunity"*, *Mathematical Systems Theory* **29**(5):535–548 (1996), `doi:10.1007/bf01184814`;
  J. L. Balcázar and U. Schöning, *"Bi-immune sets for complexity classes"*, *Math. Systems Theory*
  **18**(1):1–10 (1985); A. R. Meyer and M. S. Paterson (1979).
- **Scope Notes:** `InP` and `InEXP` are formalized over the explicit clocked word machine `HZProg`
  (`DTIME(poly(n))` and `E = DTIME(2^{O(n)})`). The strong self-reducibility preclusion theorems
  cover adaptive ultra-short query bounds (`2^(2^(2^(m n + 1) - 1)) ≤ poly(n)`), non-adaptive
  `k-tt` logarithmic-shrinkage bounds (`(2^(m n + 1))^k * 2^(2^k) ≤ poly(n)`), and paddable
  cylinders; open unrelativized questions such as `P ≠ NP` and `P ≠ PSPACE` remain open and are
  not claimed.
-/

namespace PNP.StrongImmunitySelfRedHZ96Atlas

open PNP.HZ96ImmunityAndStrongSelfRedCore
open PNP.HZ96ProfileCollisionAndPreclusionCore
open PNP.HZ96ExpBiImmuneExistenceAndSharpnessTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Section 0: Direct Immunity Corollary (`InP ⊊ InEXP`) -/

/-- No `P`-immune language belongs to `InP` (since it is infinite and would be an infinite `InP`
subset of itself). -/
theorem p_immune_not_inP {L : Lang} (hImm : IsPImmune L) : ¬ InP L :=
  fun hP => hImm.2 L hP hImm.1 (fun _ h => h)

/-- The strongly `P`-bi-immune diagonal language `diagLang` does not belong to `InP`, yielding an
explicit `InP ⊊ InEXP` separation witness. -/
theorem diagLang_not_inP : ¬ InP diagLang :=
  p_immune_not_inP diagLang_strongly_p_bi_immune.1.1

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regular Languages in `InP` vs. `P`-Immunity -/

section FiniteAutomataBridge

/-- Every compiled finite-word DFA from `PNP.FiniteAutomata.compile` decides an `InP` language. -/
theorem inP_dfaDecideWord (words : List Word) : InP (PNP.FiniteAutomata.decideWord words) := by
  have heq : PNP.FiniteAutomata.decideWord words = fun x => words.contains x := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [PNP.FiniteAutomata.decideWord_iff]
    exact ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩
  rw [heq]
  exact inP_mem_list words

/-- Explicit 4-state DFA recognizing `prefix00 = {00} · {0, 1}^*`:
state `0` = start, state `1` = saw leading `false`, state `2` = accepted (`false :: false :: _`),
state `3` = rejecting sink. -/
def prefix00DFA : DFA Bool (Fin 4) where
  step
    | ⟨0, _⟩, false => ⟨1, by decide⟩
    | ⟨0, _⟩, true  => ⟨3, by decide⟩
    | ⟨1, _⟩, false => ⟨2, by decide⟩
    | ⟨1, _⟩, true  => ⟨3, by decide⟩
    | ⟨2, _⟩, _     => ⟨2, by decide⟩
    | ⟨3, _⟩, _     => ⟨3, by decide⟩
  start := ⟨0, by decide⟩
  accept := {⟨2, by decide⟩}

private theorem prefix00DFA_evalFrom_acc (w : Word) :
    prefix00DFA.evalFrom ⟨2, by decide⟩ w = ⟨2, by decide⟩ := by
  induction w with
  | nil => rfl
  | cons _ bs ih =>
      rw [DFA.evalFrom_cons]
      exact ih

private theorem prefix00DFA_evalFrom_rej (w : Word) :
    prefix00DFA.evalFrom ⟨3, by decide⟩ w = ⟨3, by decide⟩ := by
  induction w with
  | nil => rfl
  | cons _ bs ih =>
      rw [DFA.evalFrom_cons]
      exact ih

/-- `prefix00DFA` accepts a binary word `w` iff `prefix00 w = true`. -/
theorem prefix00DFA_accepts (w : Word) : w ∈ prefix00DFA.accepts ↔ prefix00 w = true := by
  change prefix00DFA.evalFrom ⟨0, by decide⟩ w = ⟨2, by decide⟩ ↔ prefix00 w = true
  cases w with
  | nil => simp [prefix00]
  | cons b1 xs =>
      rw [DFA.evalFrom_cons]
      cases b1 with
      | true =>
          change prefix00DFA.evalFrom ⟨3, by decide⟩ xs = ⟨2, by decide⟩ ↔ prefix00 (true :: xs) = true
          rw [prefix00DFA_evalFrom_rej]
          simp [prefix00]
      | false =>
          cases xs with
          | nil =>
              change (⟨1, by decide⟩ : Fin 4) = ⟨2, by decide⟩ ↔ prefix00 [false] = true
              simp [prefix00]
          | cons b2 ys =>
              rw [DFA.evalFrom_cons]
              cases b2 with
              | true =>
                  change prefix00DFA.evalFrom ⟨3, by decide⟩ ys = ⟨2, by decide⟩ ↔
                    prefix00 (false :: true :: ys) = true
                  rw [prefix00DFA_evalFrom_rej]
                  simp [prefix00]
              | false =>
                  change prefix00DFA.evalFrom ⟨2, by decide⟩ ys = ⟨2, by decide⟩ ↔
                    prefix00 (false :: false :: ys) = true
                  rw [prefix00DFA_evalFrom_acc]
                  simp [prefix00]

/-- `prefix00 = {00} · {0, 1}^*` is a regular language. -/
theorem prefix00_regular :
    Language.IsRegular ({ w : List Bool | prefix00 w = true } : Language Bool) := by
  refine ⟨Fin 4, inferInstance, prefix00DFA, ?_⟩
  ext w
  exact prefix00DFA_accepts w

/-- Explicit 2-state DFA recognizing the tally language `{1^n | n ∈ ℕ}`. -/
def allTrueDFA : DFA Bool Bool where
  step s b := s && b
  start := true
  accept := {true}

private theorem allTrueDFA_evalFrom_false (w : Word) :
    allTrueDFA.evalFrom false w = false := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      rw [DFA.evalFrom_cons]
      exact ih

/-- `allTrueDFA` accepts `w` iff `w = List.replicate w.length true`. -/
theorem allTrueDFA_accepts (w : Word) :
    w ∈ allTrueDFA.accepts ↔ (w == List.replicate w.length true) = true := by
  change allTrueDFA.evalFrom true w = true ↔ (w == List.replicate w.length true) = true
  induction w with
  | nil => simp
  | cons b bs ih =>
      rw [DFA.evalFrom_cons]
      cases b with
      | false =>
          change allTrueDFA.evalFrom false bs = true ↔ _
          rw [allTrueDFA_evalFrom_false]
          simp [List.replicate_succ]
      | true =>
          change allTrueDFA.evalFrom true bs = true ↔ _
          rw [ih]
          simp [List.replicate_succ]

/-- The tally language `{1^n | n ∈ ℕ}` is regular. -/
theorem allTrue_regular :
    Language.IsRegular ({ w : List Bool | (w == List.replicate w.length true) = true } :
      Language Bool) := by
  refine ⟨Bool, inferInstance, allTrueDFA, ?_⟩
  ext w
  exact allTrueDFA_accepts w

/-- **Regular-Subset Immunity Obstruction:** any language `L` containing an infinite regular `InP`
language `A` fails `P`-immunity, `P`-bi-immunity, and strong `P`-bi-immunity. -/
theorem regular_inP_subset_refutes_p_immunity {A L : Lang}
    (_hReg : Language.IsRegular ({ w : List Bool | A w = true } : Language Bool))
    (hAP : InP A) (hAinf : IsInfiniteLang A) (hSub : SubsetLang A L) :
    ¬ IsPImmune L ∧ ¬ IsPBiImmune L ∧ ¬ IsStronglyPBiImmune L := by
  have hNotImm : ¬ IsPImmune L := fun hImm => hImm.2 A hAP hAinf hSub
  exact ⟨hNotImm, fun hBi => hNotImm hBi.1, fun hStr => hNotImm hStr.1.1⟩

/-- **Bridge 1 (`PNP.FiniteAutomata` — Regular Languages in `InP` vs. `P`-Immunity & Bi-Immunity):**
Unites the compiled finite-word DFA compiler (`inP_dfaDecideWord`, `list_language_regular`,
`diagonal_language_regular`) with the infinite regular `InP` languages `prefix00` and `{1^n}`:
`prefix00` is a regular `InP` subset of `complLang sparseDiag` refuting `IsPBiImmune sparseDiag`,
while neither `diagLang` nor `complLang diagLang` can contain `prefix00`. -/
theorem hz96_bridge_finite_automata :
    (∀ words : List Word,
      InP (PNP.FiniteAutomata.decideWord words) ∧
      Language.IsRegular ({ w : List Bool | PNP.FiniteAutomata.decideWord words w = true } :
        Language Bool)) ∧
    (Language.IsRegular ({ w : List Bool | prefix00 w = true } : Language Bool) ∧
     Language.IsRegular ({ w : List Bool | (w == List.replicate w.length true) = true } :
       Language Bool) ∧
     InP prefix00 ∧ InP (fun w => w == List.replicate w.length true)) ∧
    (SubsetLang prefix00 (complLang sparseDiag) ∧ ¬ IsPBiImmune sparseDiag) ∧
    (¬ SubsetLang prefix00 diagLang ∧ ¬ SubsetLang prefix00 (complLang diagLang)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) := by
  have hPrefInf : IsInfiniteLang prefix00 := fun N =>
    ⟨false :: false :: List.replicate N false, by simp; omega, rfl⟩
  refine ⟨fun words => ⟨inP_dfaDecideWord words, ?_⟩,
    ⟨prefix00_regular, allTrue_regular, inP_prefix00, inP_allTrue⟩,
    ⟨sparse_p_immune_not_bi_immune_in_exp.2.2.2.1, sparse_p_immune_not_bi_immune_in_exp.2.2.2.2⟩,
    ⟨fun hSub => diagLang_strongly_p_bi_immune.1.1.2 prefix00 inP_prefix00 hPrefInf hSub,
     fun hSub => diagLang_strongly_p_bi_immune.1.2.2 prefix00 inP_prefix00 hPrefInf hSub⟩,
    PNP.FiniteAutomata.diagonal_language_regular⟩
  have heq : ({ w : List Bool | PNP.FiniteAutomata.decideWord words w = true } : Language Bool) =
      ({ w : List Bool | w ∈ words } : Language Bool) := by
    ext w
    exact PNP.FiniteAutomata.decideWord_iff words w
  rw [heq]
  exact PNP.FiniteAutomata.list_language_regular words

end FiniteAutomataBridge

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Bounded Proof Checking vs. `EXP` Diagonalization -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Effective Proof Verification Paired with `EXP` Strong
Bi-Immunity Diagonalization):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_candidate`,
`primrecPred_badCode`, `checkProofPeanoNat_iff`) with the explicit `EXP` stage diagonalization
`diagLang ∈ InEXP \ InP`, its exact pair-equivalence characterization, and the unconditional
non-strong-self-reducibility theorem in `InEXP`. -/
theorem hz96_bridge_peano_proof_and_exp_immunity :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred (fun p : Nat × Nat => PNP.EffectiveWitnessSearch.Candidate p.1 p.2) ∧
     PrimrecPred PNP.FiniteObstruction.badCode ∧
     ∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
    (InEXP diagLang ∧ ¬ InP diagLang ∧ IsStronglyPBiImmune diagLang ∧
     (∀ L : Lang, IsPBiImmune L ↔
       ∀ (B : Lang) (f : Word → Word), PolyManyOneRed L B f → FiniteToOne f) ∧
     (∀ L : Lang, IsStronglyPBiImmune L ↔ ¬ HasInfinitePEquivPairs L)) ∧
    (¬ IsAdaptiveStrongSelfRed diagLang ∧ (∀ k : Nat, ¬ IsBTTLogSelfRed k diagLang)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_candidate,
    PNP.ComputablePeanoProof.primrecPred_badCode,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff⟩,
   ⟨diagLang_inEXP, diagLang_not_inP, diagLang_strongly_p_bi_immune,
    bs85_p_bi_immune_iff_every_m_red_finite_to_one,
    not_hasInfinitePEquivPairs_iff_isStronglyPBiImmune⟩,
   ⟨fun hAd => hz96_adaptive_strong_self_red_not_strongly_bi_immune hAd diagLang_strongly_p_bi_immune,
    fun _ hBTT => hz96_btt_log_self_red_not_strongly_bi_immune hBTT diagLang_strongly_p_bi_immune⟩⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — `BTT` Truth-Table `ATM` & `APTIME = PSPACE` -/

section CKSAlternationBridge

/-- Configuration type of the depth-3 CKS alternating machine evaluating a `k-tt` self-reduction
form `(tt, qs)` against oracle `L`:
- `.evalForm tt qs`: existentially picks an accepting truth-table row `idx < 2 ^ qs.length`,
- `.checkRow qs idx`: universally verifies every query bit `r < qs.length`,
- `.checkQuery q want`: halts accepting iff `L q = want`. -/
inductive BTTCfg where
  -- Existential root node selecting a satisfying truth-table row for `(tt, qs)`.
  | evalForm (tt : Word) (qs : List Word) : BTTCfg
  -- Universal node verifying that `qs.map L` matches `natToFixedBits qs.length idx`.
  | checkRow (qs : List Word) (idx : Nat) : BTTCfg
  -- Leaf oracle check asserting `L q = want`.
  | checkQuery (q : Word) (want : Bool) : BTTCfg
  deriving DecidableEq, Repr

/-- **Direct Compilation of Any Bounded Truth-Table Form into a Depth-3 CKS Alternating Machine
(`bttATM`):** converts DNF evaluation of `evalTruthTable tt (qs.map L)` into a 2-alternation
(`∃` over accepting truth-table rows, `∀` over query positions) CKS `ATM`. -/
def bttATM (L : Lang) : ATM BTTCfg where
  mode
    | .evalForm _ _ => .exist
    | .checkRow _ _ => .univ
    | .checkQuery q want => if L q = want then .acc else .rej
  next
    | .evalForm tt qs =>
        ((List.range (2 ^ qs.length)).filter (fun idx => tt.getD idx false)).map
          (fun idx => .checkRow qs idx)
    | .checkRow qs idx =>
        (List.range qs.length).map
          (fun r => .checkQuery (qs.getD r []) ((natToFixedBits qs.length idx).getD r false))
    | .checkQuery _ _ => []

private theorem bttATM_eval_checkQuery (L : Lang) (q : Word) (want : Bool) (t : Nat) :
    (bttATM L).eval t (.checkQuery q want) = decide (L q = want) := by
  cases t with
  | zero =>
      unfold ATM.eval
      dsimp only [bttATM]
      by_cases h : L q = want <;> simp [h]
  | succ t' =>
      unfold ATM.eval
      dsimp only [bttATM]
      by_cases h : L q = want <;> simp [h]

private theorem bttATM_eval_checkRow (L : Lang) (qs : List Word) (idx : Nat)
    (hidx : idx < 2 ^ qs.length) :
    (bttATM L).eval 1 (.checkRow qs idx) = decide (idx = bitsToNat (qs.map L)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change ((List.range qs.length).map
      (fun r => BTTCfg.checkQuery (qs.getD r []) ((natToFixedBits qs.length idx).getD r false))).all
      ((bttATM L).eval 0) = true ↔ idx = bitsToNat (qs.map L)
  simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
    bttATM_eval_checkQuery, decide_eq_true_eq]
  constructor
  · intro hall
    have hlist : qs.map L = natToFixedBits qs.length idx := by
      apply List.ext_getElem (by simp)
      intro r hr1 hr2
      have hr : r < qs.length := by simpa using hr1
      let l1 := qs.map L
      let l2 := natToFixedBits qs.length idx
      have hget1 : l1[r]'hr1 = L (qs.getD r []) := by
        dsimp only [l1]
        rw [List.getElem_map, list_getD_eq_getElem qs r [] hr]
      have hget2 : l2[r]'hr2 = l2.getD r false :=
        (list_getD_eq_getElem l2 r false hr2).symm
      change l1[r]'hr1 = l2[r]'hr2
      rw [hget1, hget2]
      exact hall r hr
    have hbits := congrArg bitsToNat hlist
    rw [bitsToNat_natToFixedBits, Nat.mod_eq_of_lt hidx] at hbits
    exact hbits.symm
  · intro heq r hr
    subst heq
    have hlen : (qs.map L).length = qs.length := List.length_map _
    have hntf : natToFixedBits qs.length (bitsToNat (qs.map L)) = qs.map L := by
      rw [← hlen, natToFixedBits_bitsToNat]
    rw [hntf, list_getD_eq_getElem (qs.map L) r false (by simpa using hr),
      list_getD_eq_getElem qs r [] hr, List.getElem_map]

/-- Exact depth-2 CKS `ATM` evaluation soundness for `bttATM L`. -/
theorem bttATM_eval_eq (L : Lang) (tt : Word) (qs : List Word) :
    (bttATM L).eval 2 (.evalForm tt qs) = evalTruthTable tt (qs.map L) := by
  apply Bool.eq_iff_iff.mpr
  change (((List.range (2 ^ qs.length)).filter (fun idx => tt.getD idx false)).map
      (fun idx => BTTCfg.checkRow qs idx)).any ((bttATM L).eval 1) = true ↔
    tt.getD (bitsToNat (qs.map L)) false = true
  simp only [List.any_map, List.any_eq_true, List.mem_filter, List.mem_range,
    Function.comp_apply]
  constructor
  · rintro ⟨idx, ⟨hidx, htt⟩, hev⟩
    rw [bttATM_eval_checkRow L qs idx hidx, decide_eq_true_eq] at hev
    rw [← hev]; exact htt
  · intro htt
    have hlt : bitsToNat (qs.map L) < 2 ^ qs.length := by
      have := bitsToNat_lt (qs.map L)
      simpa using this
    refine ⟨bitsToNat (qs.map L), ⟨hlt, htt⟩, ?_⟩
    rw [bttATM_eval_checkRow L qs _ hlt]
    simp

/-- **Direct `BTTLogSelfRedWitness → CKS dfsEval` Soundness:**
for any `k-tt` self-reduction witness `w : BTTLogSelfRedWitness k L`, the CKS path-replay
evaluator `dfsEval (bttATM L)` at depth `2` computes `L x` exactly from the canonical form
`w.gen x` — and whenever `w.gen x = w.gen y`, both instances reduce to the identical alternating
configuration and hence force `L x = L y`. -/
theorem bttATM_dfsEval_eq {k : Nat} {L : Lang} (w : BTTLogSelfRedWitness k L) (x : Word) :
    dfsEval (bttATM L)
      (.evalForm (sndWord (w.gen x)) (decodeWordList (fstWord (w.gen x)))) 2 [] = L x := by
  rw [dfsEval_eq_eval, bttATM_eval_eq]
  rcases w.spec x with ⟨qs, tt, hgx, _, _, hLx, _⟩
  rw [hgx, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList, hLx]

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — `APTIME = PSPACE`, `APSPACE = EXPTIME`, &
Alternating `k-tt` Compilation vs. `EXP` Immunity):**
Unites the direct `bttATM ↔ dfsEval` compilation (`bttATM_dfsEval_eq`) and the CKS class
identities (`aptime_pspace_simulations`, `alogspace_p_simulations`, `apspace_exptime_simulations`,
`qbf_in_dspace`, `sigma_in_dspace`, `cvpATM_eval`) with the unconditional existence of
`diagLang ∈ InEXP` refuting both adaptive and `k-tt` strong self-reducibility. -/
theorem hz96_bridge_cks_alternation :
    (∀ {k : Nat} {L : Lang} (w : BTTLogSelfRedWitness k L) (x : Word),
      dfsEval (bttATM L)
        (.evalForm (sndWord (w.gen x)) (decodeWordList (fstWord (w.gen x)))) 2 [] = L x) ∧
    (∀ L, APTIME L → ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : Nat), ∀ x : List Bool,
      dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
      ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
        q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, PSPACE L → NPSPACE L) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      dfsEval qbfATM ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k ex []) ∧
    (∃ L : Lang, InEXP L ∧ IsStronglyPBiImmune L ∧
      ¬ IsAdaptiveStrongSelfRed L ∧ ∀ k : Nat, ¬ IsBTTLogSelfRed k L) :=
  ⟨fun w x => bttATM_dfsEval_eq w x,
   aptime_pspace_simulations.1,
   aptime_pspace_simulations.2.1,
   fun qs f => (qbf_in_dspace qs f).1,
   fun m V k ex => (sigma_in_dspace m V k ex).1,
   ⟨diagLang, diagLang_inEXP, diagLang_strongly_p_bi_immune,
    fun hAd => hz96_adaptive_strong_self_red_not_strongly_bi_immune hAd diagLang_strongly_p_bi_immune,
    fun _ hBTT => hz96_btt_log_self_red_not_strongly_bi_immune hBTT diagLang_strongly_p_bi_immune⟩⟩

end CKSAlternationBridge

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — `PSPACE` Downward Self-Reducibility vs. `EXP` Immunity -/

section SelfReduciblePSPACEBridge

/-- Paddable cylinder of the public `PSPACE`-complete prenex `QBF` language
`PNP.SelfReduciblePSPACE.qbfWord`. -/
def paddablePublicQBF : Lang :=
  cylinderOf PNP.SelfReduciblePSPACE.qbfWord

/-- `paddablePublicQBF` has an explicit yes-instance (`¬ ⊥` with empty quantifier prefix). -/
theorem paddablePublicQBF_has_yes : ∃ x₀ : Word, paddablePublicQBF x₀ = true := by
  refine ⟨pairWord (PNP.SelfReduciblePSPACE.encodeQBF [] (.neg .falsum)) [], ?_⟩
  simp [paddablePublicQBF, cylinderOf, PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
    PNP.SelfReduciblePSPACE.evalQBF, PNP.FiniteSearch.Formula.eval]

/-- The paddable cylinder of `PNP.SelfReduciblePSPACE.qbfWord` is neither `P`-immune nor strongly
`P`-bi-immune. -/
theorem publicQBF_cylinder_not_immune_and_not_strongly_bi_immune :
    ¬ IsPImmune paddablePublicQBF ∧ ¬ IsStronglyPBiImmune paddablePublicQBF :=
  ⟨paddableCylinder_not_p_immune
      (isPaddableCylinder_cylinderOf PNP.SelfReduciblePSPACE.qbfWord)
      paddablePublicQBF_has_yes,
   paddableCylinder_not_strongly_p_bi_immune
      (isPaddableCylinder_cylinderOf PNP.SelfReduciblePSPACE.qbfWord)⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — Downward Self-Reducibility of `QBF` Contrasted with
Non-Strong-Self-Reducible `diagLang ∈ InEXP`):**
Unites the local Bellman self-reduction characterization (`passesQBFLocalTests_iff_correct`),
strict single-variable encoding shrinkage (`encodeQBF_restrict_length_lt`), primitive-recursive
decidability (`qbfWord_primrec`), and uniform collapsing-oracle impossibility
(`no_uniform_qbf_collapsing_solver`) with `publicQBF_cylinder_not_immune_and_not_strongly_bi_immune`
and `hz96_exp_not_all_strongly_self_reducible`. -/
theorem hz96_bridge_self_reducible_pspace :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (¬ IsPImmune paddablePublicQBF ∧ ¬ IsStronglyPBiImmune paddablePublicQBF) ∧
    (∃ L : Lang, InEXP L ∧ IsStronglyPBiImmune L ∧
      ¬ IsAdaptiveStrongSelfRed L ∧ (∀ k : Nat, ¬ IsBTTLogSelfRed k L) ∧
      IsEmpty (IsPaddableCylinder L)) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   publicQBF_cylinder_not_immune_and_not_strongly_bi_immune,
   hz96_exp_not_all_strongly_self_reducible⟩

end SelfReduciblePSPACEBridge

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unconditional & Consistency-Conditional Atlas -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Synthesizes the full Hemaspaandra–Zimand (1996) dichotomy without any unproved consistency
assumptions:
1. Balcázar–Schöning finite-to-one & pair-equivalence characterizations + paddable cylinder
   refutations (`SAT`, `QBF`, and `paddablePublicQBF`);
2. Adaptive ultra-short and bounded truth-table `k-tt` logarithmic-shrinkage preclusion of strong
   `P`-bi-immunity (`hz96_adaptive_strong_self_red_not_strongly_bi_immune`,
   `hz96_btt_log_self_red_not_strongly_bi_immune`);
3. Constructive `EXP` existence (`diagLang ∈ InEXP \ InP`), unconditional non-strong-self-reducibility
   in `EXP`, strict immunity-hierarchy sharpness (`P`-immune ⊋ `P`-bi-immune ⊋ strongly `P`-bi-immune),
   and kernel-decided finite pigeonhole witnesses;
4. Live cross-module bridges (`prefix00_regular`, `bttATM_dfsEval_eq`,
   `publicQBF_cylinder_not_immune_and_not_strongly_bi_immune`);
5. Live `GrandBarrierSynthesis` unconditional constructive separations (`satActiveVars`,
   `¬ InPPoly diagonalHardLang`, explicit Kannan circuit-size lower bounds). -/
theorem strongImmunitySelfRed_hz96_grand_atlas :
    -- 1. Characterizations & Paddable Cylinder Obstructions
    ((∀ L : Lang, IsPBiImmune L ↔
        ∀ (B : Lang) (f : Word → Word), PolyManyOneRed L B f → FiniteToOne f) ∧
     (∀ L : Lang, IsStronglyPBiImmune L ↔ ¬ HasInfinitePEquivPairs L) ∧
     (¬ IsPImmune paddableSAT ∧ ¬ IsStronglyPBiImmune paddableSAT) ∧
     (¬ IsPImmune paddableQBF ∧ ¬ IsStronglyPBiImmune paddableQBF) ∧
     (¬ IsPImmune paddablePublicQBF ∧ ¬ IsStronglyPBiImmune paddablePublicQBF)) ∧
    -- 2. Flagship Preclusion Theorems (Adaptive Ultra-Short & Bounded Truth-Table `k-tt`)
    ((∀ L : Lang, IsAdaptiveStrongSelfRed L → ¬ IsStronglyPBiImmune L) ∧
     (∀ (k : Nat) (L : Lang), IsBTTLogSelfRed k L → ¬ IsStronglyPBiImmune L)) ∧
    -- 3. Flagship `EXP` Existence, Non-Self-Reducibility, Sharpness & `decide` Witnesses
    ((InEXP diagLang ∧ ¬ InP diagLang ∧ IsStronglyPBiImmune diagLang ∧
      ¬ IsAdaptiveStrongSelfRed diagLang ∧ (∀ k : Nat, ¬ IsBTTLogSelfRed k diagLang) ∧
      IsEmpty (IsPaddableCylinder diagLang)) ∧
     (InEXP sparseDiag ∧ IsAtMostOnePerLength sparseDiag ∧
      IsPImmune sparseDiag ∧ ¬ IsPBiImmune sparseDiag) ∧
     (InEXP doubleDiag ∧ IsPBiImmune doubleDiag ∧ ¬ IsStronglyPBiImmune doubleDiag) ∧
     ((∀ f : Fin 5 → Fin 4, ∃ i j : Fin 5, i < j ∧
        ∀ b : Bool, evalUnaryProfile (f i) b = evalUnaryProfile (f j) b) ∧
      (∃ i j : Fin 16, i < j ∧ sampleOneTTGen i = sampleOneTTGen j ∧
        ∀ O : Fin 3 → Bool,
          evalUnaryProfile (sampleOneTTGen i).2 (O (sampleOneTTGen i).1) =
          evalUnaryProfile (sampleOneTTGen j).2 (O (sampleOneTTGen j).1)))) ∧
    -- 4. Live Automata, Proof-Checking & Alternating `k-tt` Bridges
    (Language.IsRegular ({ w : List Bool | prefix00 w = true } : Language Bool) ∧
     PrimrecRel (Proof (V := Nat) Peano) ∧
     (∀ {k : Nat} {L : Lang} (w : BTTLogSelfRedWitness k L) (x : Word),
       dfsEval (bttATM L)
         (.evalForm (sndWord (w.gen x)) (decodeWordList (fstWord (w.gen x)))) 2 [] = L x) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    -- 5. Live `GrandBarrierSynthesis` Unconditional Constructive Separations
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨bs85_p_bi_immune_iff_every_m_red_finite_to_one,
      not_hasInfinitePEquivPairs_iff_isStronglyPBiImmune,
      sat_not_p_immune_and_not_strongly_bi_immune,
      qbf_not_p_immune_and_not_strongly_bi_immune,
      publicQBF_cylinder_not_immune_and_not_strongly_bi_immune⟩,
    ⟨fun _ hAd => hz96_adaptive_strong_self_red_not_strongly_bi_immune hAd,
     fun _ _ hBTT => hz96_btt_log_self_red_not_strongly_bi_immune hBTT⟩,
    ⟨⟨diagLang_inEXP, diagLang_not_inP, diagLang_strongly_p_bi_immune,
      fun hAd => hz96_adaptive_strong_self_red_not_strongly_bi_immune hAd diagLang_strongly_p_bi_immune,
      fun _ hBTT => hz96_btt_log_self_red_not_strongly_bi_immune hBTT diagLang_strongly_p_bi_immune,
      ⟨fun hCyl => paddableCylinder_not_strongly_p_bi_immune hCyl diagLang_strongly_p_bi_immune⟩⟩,
     ⟨sparse_p_immune_not_bi_immune_in_exp.1,
      sparse_p_immune_not_bi_immune_in_exp.2.1,
      sparse_p_immune_not_bi_immune_in_exp.2.2.1,
      sparse_p_immune_not_bi_immune_in_exp.2.2.2.2⟩,
     p_bi_immune_not_strongly_bi_immune_in_exp,
     ⟨profile_pigeonhole_five_inputs_decide, sampleOneTT_collision_decide⟩⟩,
    ⟨prefix00_regular,
     PNP.ComputablePeanoProof.primrecRel_proof_peano,
     fun w x => bttATM_dfsEval_eq w x,
     PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
    ⟨hbar.1, hbar.2.1, fun c k => (hbar.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Synthesis — `PNP.GrandBarrierSynthesis`):**
Isolated strictly under `[Entailment.Consistent Peano]`, pairs the Hemaspaandra–Zimand strong
self-reducibility preclusion and `EXP` strong bi-immunity existence theorems with the four
formalized complexity barriers (relativization `¬ RelativizedQ1..Q4`, Razborov–Rudich natural
proofs, quartic tableau lower bound, and Williams algorithmic lower-bound barrier). -/
theorem strongImmunitySelfRed_hz96_with_barriers [Entailment.Consistent Peano] :
    ((∀ L : Lang, IsAdaptiveStrongSelfRed L → ¬ IsStronglyPBiImmune L) ∧
     (∀ (k : Nat) (L : Lang), IsBTTLogSelfRed k L → ¬ IsStronglyPBiImmune L) ∧
     (∃ L : Lang, InEXP L ∧ IsStronglyPBiImmune L)) ∧
    ((¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
       PNP.NaturalProofsBarrier.PRFSecure F invDenom →
       ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
         ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
       20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
         (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
       200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
       PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun _ hAd => hz96_adaptive_strong_self_red_not_strongly_bi_immune hAd,
      fun _ _ hBTT => hz96_btt_log_self_red_not_strongly_bi_immune hBTT,
      hz96_exists_strongly_p_bi_immune_in_exp⟩,
    ⟨⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     hbar.2.2.1.1,
     hbar.2.2.2.1⟩⟩

end PNP.StrongImmunitySelfRedHZ96Atlas

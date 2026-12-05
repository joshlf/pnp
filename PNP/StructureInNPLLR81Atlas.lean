/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LLR81SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Landweber–Lipton–Robertson (1981): Unified Structure-in-`NP` Atlas & Cross-Repository Bridges

This module is the fourth and capstone file formalizing:

> Lawrence H. Landweber, Richard J. Lipton, and Edward L. Robertson,
> *"On the structure of sets in NP and other complexity classes"*,
> *Theoretical Computer Science* **15**(2):181–200 (1981),
> `doi:10.1016/0304-3975(81)90069-4`.

It unites the four flagship structural theorems (`P`-splittability and `k`-way non-`P` partitioning,
`NP \ P` splitting, effective low-density gap-thinning with `O(log n)`-sparse checkpoints, and
`P`-paddability / `NP`-completeness / `P`-immunity obstructions), all three structural sharpness
contrasts, and all six executable kernel-checked witnesses with five live public `PNP` modules:

## Five Live Public `PNP` Bridges

1. **Bridge 1 (`llr81_bridge_finite_automata`, `PNP.FiniteAutomata`):**
   - Compiles every finite word list `PNP.FiniteAutomata.decideWord words` and every finite-state
     `DFA Bool (Fin m)` (`m ≥ 1`, start state `0`) directly into `PolyTimeLang` via
     `PolyTimeFn.boundedLoop`, proving every such regular language is non-`P`-splittable
     (`¬ PSplittable`).
   - Exhibits an explicit 2-state `DFA` (`allTrueDFA`) recognizing the sparse tally language `1^*`
     (`Language.IsRegular`, `PolyTimeLang`, `IsTally`, `IsSparse`, `¬ PSplittable`), contrasting
     with LLR81's unconditional recursive tally language `diagNonPLang ∉ PolyTimeLang` and its
     `P`-splittable, `P`-paddable cylinder `cyl diagNonPLang`, and pairing with
     `PNP.FiniteAutomata.list_language_regular` and `PNP.FiniteAutomata.diagonal_language_regular`.
2. **Bridge 2 (`llr81_bridge_constructive_karp_lipton`, `PNP.ConstructiveKarpLipton`):**
   - Connects LLR81's `NP \ P` splitting, `O(log n)`-sparse gap-thinning checkpoints in `NP \ P`,
     and non-sparsity/non-`P`-immunity of paddable `NP`-complete sets with
     `PNP.ConstructiveKarpLipton.inP_implies_inPPoly`, choice-free Shannon non-uniform separation
     (`diagonalHardLang_not_inPPoly`), and witness-circuit Karp–Lipton `Π₂ ↔ Σ₂` collapse
     (`inPPoly_satWord_imp_pi2_iff_sigma2`).
3. **Bridge 3 (`llr81_bridge_self_reducible_pspace`, `PNP.SelfReduciblePSPACE`):**
   - Connects LLR81's concrete paddable `NP`-complete universal cylinder `cyl npUniversalLang`,
     `P`-immunity ⇒ `P ≠ NP` (`llr81_p_immune_in_NP_implies_P_ne_NP`), and `P`-immune splitting
     with `PNP.SelfReduciblePSPACE.bstarQBF_collapsing`, `testOracleQBF_sat`, and the uniform
     oracle-solver refutation `no_uniform_qbf_collapsing_solver`.
4. **Bridge 4 (`llr81_bridge_cks_aptime_pspace`, `PNP.CKSAPTimeEqPSPACETheorem`):**
   - Connects LLR81's arbitrary `k`-way non-`P` partitioning (`llr81_recursive_nonP_k_way_split`),
     unconditional `P`-splittable/paddable cylinder (`cyl_diagNonPLang_paddable_and_psplittable`),
     and `P`-immunity vs. `P`-bi-immunity separation (`llr81_p_immune_not_bi_immune_shift`) with
     Chandra–Kozen–Stockmeyer (1981)'s `PSPACE ⊆ NPSPACE` and `APTIME`/`ALOGSPACE`/`APSPACE`
     complementation theorems (`aptime_pspace_simulations`, `alogspace_compl`, `apspace_compl`).
5. **Bridge 5 (`llr81_bridge_grand_barrier_synthesis`, `PNP.GrandBarrierSynthesis`):**
   - Unites all four LLR81 flagship theorems and sharpness contrasts with the active-variable SAT
     and Shannon non-uniform conjuncts of `unconditional_constructive_separations_choice_free` and
     `four_barrier_and_escape_route_synthesis`.

**Scope & Assumption Boundary.** The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
premise is isolated strictly to Bridge 5 (`llr81_bridge_grand_barrier_synthesis`) and the master
atlas theorem `structure_in_np_llr81_atlas`. All core Landweber–Lipton–Robertson (1981) theorems,
sharpness contrasts, executable kernel witnesses, and Bridges 1–4 are completely independent of
Peano consistency. Open separations (`P ≠ NP`, existence of `P`-immune sets in `NP`) remain open
and are neither claimed nor assumed.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.StructureInNPLLR81Atlas

open PNP.LLR81SplittabilityAndDensityCore
open PNP.LLR81NPCompleteAndImmuneStructureCore
open PNP.LLR81SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — Concrete `FiniteAutomata` Compilation into `PolyTimeLang` -/

/-- Concrete two-state `DFA` recognizing the tally language `1^*` (`fun w => w.all id`):
state `true` means every symbol read so far is `true`; `false` is the rejecting sink. -/
def allTrueDFA : DFA Bool Bool where
  step s b := s && b
  start := true
  accept := {true}

/-- Exact state invariant of `allTrueDFA`: evaluating from state `s` on `w` yields
`s && w.all id`. -/
theorem allTrueDFA_evalFrom (s : Bool) (w : Word) :
    allTrueDFA.evalFrom s w = (s && w.all id) := by
  induction w generalizing s with
  | nil => simp [allTrueDFA, DFA.evalFrom]
  | cons b bs ih =>
      change allTrueDFA.evalFrom (s && b) bs = (s && (b && bs.all id))
      rw [ih (s && b), Bool.and_assoc]

/-- `allTrueDFA` accepts word `w` iff `w.all id = true`. -/
theorem allTrueDFA_accepts (w : Word) :
    w ∈ allTrueDFA.accepts ↔ w.all id = true := by
  change allTrueDFA.evalFrom true w ∈ ({true} : Set Bool) ↔ w.all id = true
  rw [allTrueDFA_evalFrom, Bool.true_and, Set.mem_singleton_iff]

/-- The tally language `1^*` (`fun w => w.all id`) is regular (`Language.IsRegular`). -/
theorem allTrueLang_isRegular :
    Language.IsRegular ({w : Word | w.all id = true} : _root_.Language Bool) := by
  refine ⟨Bool, inferInstance, allTrueDFA, ?_⟩
  ext w
  exact allTrueDFA_accepts w

/-- Every finite word-list language `PNP.FiniteAutomata.decideWord words` lies in `PolyTimeLang`
and is therefore not `P`-splittable. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    PolyTimeLang (PNP.FiniteAutomata.decideWord words) ∧
    ¬ PSplittable (PNP.FiniteAutomata.decideWord words) := by
  have hP : PolyTimeLang (PNP.FiniteAutomata.decideWord words) :=
    (polyTimeLang_mem_list words).congr fun w => by
      exact Bool.eq_iff_iff.mpr (by simpa using (PNP.FiniteAutomata.decideWord_iff words w).symm)
  exact ⟨hP, (llr81_inP_not_psplittable hP).2⟩

/-- Dispatch a finite table `f : Fin m → Word` over unary-encoded state indices `0 .. k - 1`
using `PolyTimeFn.ite` chains. -/
noncomputable def finUnaryLookup {m : ℕ} (f : Fin m → Word) :
    (k : ℕ) → k ≤ m → Word → Word
  | 0, _, _ => []
  | k + 1, hk, st =>
      if st == unary k then f ⟨k, hk⟩
      else finUnaryLookup f k (Nat.le_of_succ_le hk) st

/-- Every finite table lookup `finUnaryLookup f k hk` is `PolyTimeFn`. -/
theorem finUnaryLookup_polyTimeFn {m : ℕ} (f : Fin m → Word) :
    ∀ (k : ℕ) (hk : k ≤ m), PolyTimeFn (finUnaryLookup f k hk) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact PolyTimeFn.const []
  | succ k ih =>
      intro hk
      have hcond : PolyTimeFn (fun st => evalBinOp .eqW st (unary k)) :=
        PolyTimeFn.bin .eqW PolyTimeFn.id (PolyTimeFn.const (unary k))
      have hite := PolyTimeFn.ite hcond
        (PolyTimeFn.const (f ⟨k, hk⟩))
        (ih (Nat.le_of_succ_le hk))
      exact hite.congr fun st => by
        simp [finUnaryLookup, evalBinOp, toBool_singleton]

/-- Exact evaluation of `finUnaryLookup f k hk` on `unary s.val` whenever `s.val < k`. -/
theorem finUnaryLookup_eval {m : ℕ} (f : Fin m → Word) :
    ∀ (k : ℕ) (hk : k ≤ m) (s : Fin m), s.val < k →
      finUnaryLookup f k hk (unary s.val) = f s := by
  intro k
  induction k with
  | zero => intro _ s hs; omega
  | succ k ih =>
      intro hk s hs
      unfold finUnaryLookup
      by_cases hEq : s.val = k
      · have hfin : s = ⟨k, hk⟩ := Fin.ext hEq
        subst hfin
        simp
      · have hne : (unary s.val == unary k) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq
          have hlen := congrArg List.length heq
          simp only [unary_length] at hlen
          exact hEq hlen
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih (Nat.le_of_succ_le hk) s (by omega)

/-- Single DFA transition step over packed loop state `pairWord (unary s.val) rem` inside
`iterWord` input `z = pairWord x (pairWord (unary s.val) rem)`. -/
noncomputable def finDFALoopStep {m : ℕ} (M : DFA Bool (Fin m)) (z : Word) : Word :=
  let acc := sndWord z
  let st := fstWord acc
  let rem := sndWord acc
  if rem.isEmpty then acc
  else
    let nextSt :=
      if LLR81SplittabilityAndDensityCore.toBool (evalUnaryOp .headBit rem) then
        finUnaryLookup (fun s => unary (M.step s true).val) m (le_refl m) st
      else
        finUnaryLookup (fun s => unary (M.step s false).val) m (le_refl m) st
    pairWord nextSt rem.tail

/-- `finDFALoopStep M` is `PolyTimeFn` for every finite-state `DFA Bool (Fin m)`. -/
theorem finDFALoopStep_polyTimeFn {m : ℕ} (M : DFA Bool (Fin m)) :
    PolyTimeFn (finDFALoopStep M) := by
  have hAcc : PolyTimeFn sndWord := PolyTimeFn.unary .sndW PolyTimeFn.id
  have hSt : PolyTimeFn (fun z => fstWord (sndWord z)) := PolyTimeFn.unary .fstW hAcc
  have hRem : PolyTimeFn (fun z => sndWord (sndWord z)) := PolyTimeFn.unary .sndW hAcc
  have hIsNil : PolyTimeFn (fun z => evalUnaryOp .isNil (sndWord (sndWord z))) :=
    PolyTimeFn.unary .isNil hRem
  have hHead : PolyTimeFn (fun z => evalUnaryOp .headBit (sndWord (sndWord z))) :=
    PolyTimeFn.unary .headBit hRem
  have hTail : PolyTimeFn (fun z => evalUnaryOp .tailW (sndWord (sndWord z))) :=
    PolyTimeFn.unary .tailW hRem
  have hStepT : PolyTimeFn (fun z =>
      finUnaryLookup (fun s => unary (M.step s true).val) m (le_refl m) (fstWord (sndWord z))) :=
    (finUnaryLookup_polyTimeFn (fun s => unary (M.step s true).val) m (le_refl m)).comp hSt
  have hStepF : PolyTimeFn (fun z =>
      finUnaryLookup (fun s => unary (M.step s false).val) m (le_refl m) (fstWord (sndWord z))) :=
    (finUnaryLookup_polyTimeFn (fun s => unary (M.step s false).val) m (le_refl m)).comp hSt
  have hNext : PolyTimeFn (fun z =>
      if LLR81SplittabilityAndDensityCore.toBool (evalUnaryOp .headBit (sndWord (sndWord z))) then
        finUnaryLookup (fun s => unary (M.step s true).val) m (le_refl m) (fstWord (sndWord z))
      else
        finUnaryLookup (fun s => unary (M.step s false).val) m (le_refl m) (fstWord (sndWord z))) :=
    PolyTimeFn.ite hHead hStepT hStepF
  have hPair : PolyTimeFn (fun z =>
      pairWord
        (if LLR81SplittabilityAndDensityCore.toBool (evalUnaryOp .headBit (sndWord (sndWord z)))
         then finUnaryLookup (fun s => unary (M.step s true).val) m (le_refl m) (fstWord (sndWord z))
         else finUnaryLookup (fun s => unary (M.step s false).val) m (le_refl m) (fstWord (sndWord z)))
        (evalUnaryOp .tailW (sndWord (sndWord z)))) :=
    PolyTimeFn.bin .pairW hNext hTail
  exact (PolyTimeFn.ite hIsNil hAcc hPair).congr fun z => by
    simp only [finDFALoopStep, evalUnaryOp, toBool_singleton]

/-- Exact simulation invariant for iterating `finDFALoopStep M` across a prefix `u` of `u ++ v`. -/
theorem iterWord_finDFALoopStep {m : ℕ} (M : DFA Bool (Fin m)) (x : Word) :
    ∀ (u v : Word) (s : Fin m),
      iterWord (finDFALoopStep M) x u.length (pairWord (unary s.val) (u ++ v)) =
        pairWord (unary (M.evalFrom s u).val) v := by
  intro u
  induction u with
  | nil =>
      intro v s
      simp [iterWord, DFA.evalFrom]
  | cons b bs ih =>
      intro v s
      simp only [List.length_cons, List.cons_append, iterWord, DFA.evalFrom_cons]
      have hStep :
          finDFALoopStep M (pairWord x (pairWord (unary s.val) (b :: (bs ++ v)))) =
            pairWord (unary (M.step s b).val) (bs ++ v) := by
        unfold finDFALoopStep
        simp only [sndWord_pairWord, fstWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, evalUnaryOp, LLR81SplittabilityAndDensityCore.toBool, List.tail_cons]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [finUnaryLookup_eval _ m (le_refl m) s s.isLt]
        · simp only [↓reduceIte]
          rw [finUnaryLookup_eval _ m (le_refl m) s s.isLt]
      rw [hStep]
      exact ih v (M.step s b)

/-- Every finite-state `DFA Bool (Fin m)` (`m ≥ 1`, start state `0`) defines a `PolyTimeLang`
language that is consequently not `P`-splittable. -/
theorem finDFA_inP {m : ℕ} (hm : 0 < m) (M : DFA Bool (Fin m))
    (hstart : M.start = ⟨0, hm⟩) :
    PolyTimeLang (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) ∧
    ¬ PSplittable (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) := by
  have hInit : PolyTimeFn (fun x => pairWord (unary 0) x) :=
    PolyTimeFn.bin .pairW (PolyTimeFn.const (unary 0)) PolyTimeFn.id
  have hLoop : PolyTimeFn (fun x =>
      iterWord (finDFALoopStep M) x x.length (pairWord (unary 0) x)) := by
    refine PolyTimeFn.boundedLoop PolyTimeFn.id hInit (finDFALoopStep_polyTimeFn M)
      (2 * m + 3) 1 fun x j hj => ?_
    have hEq := iterWord_finDFALoopStep M x (x.take j) (x.drop j) ⟨0, hm⟩
    rw [List.take_append_drop, List.length_take_of_le (Nat.le_of_lt hj)] at hEq
    rw [hEq, pairWord_length, unary_length, List.length_drop]
    have hstLt : (M.evalFrom ⟨0, hm⟩ (x.take j)).val < m :=
      (M.evalFrom ⟨0, hm⟩ (x.take j)).isLt
    have hsub : x.length - j ≤ x.length := Nat.sub_le _ _
    unfold polyBound
    simp only [pow_one]
    nlinarith
  let accLookup := finUnaryLookup
    (fun s => [@decide (s ∈ M.accept) (Classical.propDecidable _)]) m (le_refl m)
  have hAccFn : PolyTimeFn (fun x =>
      accLookup (fstWord (iterWord (finDFALoopStep M) x x.length (pairWord (unary 0) x)))) :=
    (finUnaryLookup_polyTimeFn _ m (le_refl m)).comp (PolyTimeFn.unary .fstW hLoop)
  have hP : PolyTimeLang (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) := by
    refine polyTimeLang_of_polyTimeFn hAccFn fun x => ?_
    have hRun :
        iterWord (finDFALoopStep M) x x.length (pairWord (unary 0) x) =
          pairWord (unary (M.eval x).val) [] := by
      have h0 := iterWord_finDFALoopStep M x x [] ⟨0, hm⟩
      rw [List.append_nil] at h0
      have hev : M.evalFrom ⟨0, hm⟩ x = M.eval x := by rw [← hstart]; rfl
      simpa [hev] using h0
    rw [hRun, fstWord_pairWord]
    dsimp only [accLookup]
    rw [finUnaryLookup_eval _ m (le_refl m) (M.eval x) (M.eval x).isLt, toBool_singleton]
    exact Bool.eq_iff_iff.mpr (by simp [DFA.mem_accepts])
  exact ⟨hP, (llr81_inP_not_psplittable hP).2⟩

/-- **Bridge 1 (`llr81_bridge_finite_automata`, `PNP.FiniteAutomata`):**
Connects `PNP.FiniteAutomata` with Landweber–Lipton–Robertson (1981):
1. Every finite word list (`decideWord words`) and every `Fin m` DFA (`m ≥ 1`, start `0`) compiles
   directly into `PolyTimeLang` and is therefore `¬ PSplittable`.
2. The sparse tally language `1^*` is simultaneously regular (`allTrueDFA`), in `PolyTimeLang`,
   tally, sparse, and `¬ PSplittable`, contrasting with LLR81's unconditional recursive tally
   language `diagNonPLang ∉ PolyTimeLang` (hence escaping every `Fin m` DFA) and its `P`-splittable
   cylinder `cyl diagNonPLang`.
3. Pairs directly with `PNP.FiniteAutomata.list_language_regular` and
   `PNP.FiniteAutomata.diagonal_language_regular`. -/
theorem llr81_bridge_finite_automata :
    (∀ words : List Word,
      PolyTimeLang (PNP.FiniteAutomata.decideWord words) ∧
      ¬ PSplittable (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ {m : ℕ} (hm : 0 < m) (M : DFA Bool (Fin m)), M.start = ⟨0, hm⟩ →
      PolyTimeLang (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) ∧
      ¬ PSplittable (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _))) ∧
    (Language.IsRegular ({w : Word | w.all id = true} : _root_.Language Bool) ∧
      PolyTimeLang (fun w => w.all id) ∧
      IsTally (fun w => w.all id) ∧
      IsSparse (fun w => w.all id) ∧
      ¬ PSplittable (fun w => w.all id)) ∧
    (RecursiveLang diagNonPLang ∧ IsTally diagNonPLang ∧ IsSparse diagNonPLang ∧
      ¬ PolyTimeLang diagNonPLang ∧ PSplittable diagNonPLang) ∧
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : _root_.Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        _root_.Language Bool)) := by
  exact ⟨finiteAutomata_decideWord_inP,
    fun {_} hm M hs => finDFA_inP hm M hs,
    ⟨allTrueLang_isRegular, allTrueLang_inP_and_not_psplittable⟩,
    ⟨diagNonPLang_recursive, diagNonPLang_isTally, diagNonPLang_isSparse, diagNonPLang_not_inP,
      (llr81_recursive_nonP_is_psplittable diagNonPLang_recursive diagNonPLang_not_inP).1⟩,
    fun words => PNP.FiniteAutomata.list_language_regular words,
    fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Section 2: Bridge 2 — Constructive Karp–Lipton & Non-Uniform Circuit Lower Bounds -/

/-- **Bridge 2 (`llr81_bridge_constructive_karp_lipton`, `PNP.ConstructiveKarpLipton`):**
Pairs LLR81's `NP \ P` splitting (`llr81_np_nonP_splits_into_np_nonP`), `O(log n)`-sparse
gap-thinning checkpoints in `NP \ P` (`llr81_log_sparse_interval_np_nonP`), and non-sparsity of
paddable `NP`-complete sets (`llr81_no_p_immune_paddable_np_complete`) with
`PNP.ConstructiveKarpLipton`'s `P ⊆ P/poly` (`inP_implies_inPPoly`), choice-free Shannon
non-uniform lower bound (`diagonalHardLang_not_inPPoly`), and witness-circuit Karp–Lipton
`Π₂ ↔ Σ₂` collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem llr81_bridge_constructive_karp_lipton :
    ((∀ {A : Lang}, NPLang A → ¬ PolyTimeLang A →
        ∃ S : Lang, PolyTimeLang S ∧
          NPLang (langInter A S) ∧ ¬ PolyTimeLang (langInter A S) ∧
          NPLang (langDiff A S) ∧ ¬ PolyTimeLang (langDiff A S)) ∧
      (∀ {A : Lang}, NPLang A → ¬ PolyTimeLang A →
        ∃ G : Lang, PolyTimeLang G ∧
          NPLang (langInter A G) ∧ ¬ PolyTimeLang (langInter A G) ∧
          NPLang (langDiff A G) ∧ ¬ PolyTimeLang (langDiff A G) ∧
          (∀ M : Nat, ∃ a b : Nat, M ≤ a ∧ a < b ∧
            (∀ x : Word, a < x.length → x.length ≤ b → langInter A G x = false) ∧
            census (langInter A G) b ≤ Nat.log 2 (b + 2))) ∧
      (∀ {A : Lang}, IsNPComplete A → IsPPaddable A →
        ¬ IsPImmune A ∧ ¬ IsPBiImmune A ∧ ¬ IsSparse A)) ∧
    ((∀ {L : Word → Bool}, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
        ∃ c k : ℕ, ∀ (n₁ n₂ : ℕ) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
          PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List PNP.OracleCircuit.Circuit,
              Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : ℕ) (hm : m < Cs.length),
                (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : Word) (hu : u.length = n₁),
                (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                  (fun i => PNP.OracleCircuit.lookup
                    (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                      (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) :=
  ⟨⟨fun hNP hNotP =>
        let ⟨S, hS, hNPI, hI, hNPD, hD, _, _⟩ := llr81_np_nonP_splits_into_np_nonP hNP hNotP
        ⟨S, hS, hNPI, hI, hNPD, hD⟩,
      fun hNP hNotP => llr81_log_sparse_interval_np_nonP hNP hNotP,
      fun hC hPad => llr81_no_p_immune_paddable_np_complete hC hPad⟩,
   ⟨fun h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    fun h => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 h⟩⟩

/-! ## Section 3: Bridge 3 — Self-Reducible `PSPACE` & `NP`-Complete / `P`-Immune Structure -/

/-- **Bridge 3 (`llr81_bridge_self_reducible_pspace`, `PNP.SelfReduciblePSPACE`):**
Unites LLR81's concrete paddable `NP`-complete universal cylinder `cyl npUniversalLang`,
`P`-immunity in `NP` implying `P ≠ NP` (`llr81_p_immune_in_NP_implies_P_ne_NP`), and `P`-immune
splitting (`llr81_p_immune_splits_into_p_immune`) with `PNP.SelfReduciblePSPACE`'s
`QBF`-collapsing oracle `bstarQBF` (`bstarQBF_collapsing`), `testOracleQBF_sat`, and the uniform
oracle-solver barrier `no_uniform_qbf_collapsing_solver`. -/
theorem llr81_bridge_self_reducible_pspace :
    ((IsNPComplete (cyl npUniversalLang) ∧
        IsPPaddable (cyl npUniversalLang) ∧
        ¬ IsPImmune (cyl npUniversalLang) ∧
        ¬ IsSparse (cyl npUniversalLang)) ∧
      ((∃ A : Lang, NPLang A ∧ IsPImmune A) → ¬ PEqualsNP) ∧
      (∀ {A : Lang}, RecursiveLang A → IsPImmune A →
        ∃ S : Lang, PolyTimeLang S ∧
          IsPImmune (langInter A S) ∧ IsPImmune (langDiff A S) ∧
          (NPLang A → NPLang (langInter A S) ∧ NPLang (langDiff A S)))) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ (A : Word → Bool) (n : ℕ),
        PNP.SelfReduciblePSPACE.OracleQBF.Sat A
          (PNP.SelfReduciblePSPACE.encodeOracleQBF
            (PNP.SelfReduciblePSPACE.testOracleQBF n)) ↔
          PNP.FreshBlock.BlockTrue A n) ∧
      ¬ ∃ e : ℕ, ∀ A : Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : ℕ, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  have hU := cyl_npUniversalLang_complete_and_paddable
  exact ⟨⟨⟨hU.1, hU.2.1, hU.2.2.2.1, hU.2.2.2.2⟩,
      llr81_p_immune_in_NP_implies_P_ne_NP,
      fun hRec hImm => llr81_p_immune_splits_into_p_immune hRec hImm⟩,
    ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
     PNP.SelfReduciblePSPACE.testOracleQBF_sat,
     PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩⟩

/-! ## Section 4: Bridge 4 — Chandra–Kozen–Stockmeyer `APTIME = PSPACE` & Recursive Splitting -/

/-- **Bridge 4 (`llr81_bridge_cks_aptime_pspace`, `PNP.CKSAPTimeEqPSPACETheorem`):**
Pairs LLR81's arbitrary `k`-way non-`P` partitioning (`llr81_recursive_nonP_k_way_split`),
unconditional `P`-splittable & `P`-paddable cylinder `cyl diagNonPLang`, and `P`-immunity vs.
`P`-bi-immunity separation (`llr81_p_immune_not_bi_immune_shift`) with Chandra–Kozen–Stockmeyer
(1981)'s `PSPACE ⊆ NPSPACE` and `APTIME`/`ALOGSPACE`/`APSPACE` complementation theorems
(`aptime_pspace_simulations`, `alogspace_compl`, `apspace_compl`). -/
theorem llr81_bridge_cks_aptime_pspace :
    ((∀ {A : Lang}, RecursiveLang A → ¬ PolyTimeLang A →
        ∀ k : Nat, ∃ pieces : Fin (k + 1) → Lang,
          (∀ i, RecursiveLang (pieces i) ∧ ¬ PolyTimeLang (pieces i)) ∧
          (∀ i j, i ≠ j → ∀ x, langInter (pieces i) (pieces j) x = false) ∧
          (∀ x, A x = true ↔ ∃ i, pieces i x = true)) ∧
      (RecursiveLang (cyl diagNonPLang) ∧ ¬ PolyTimeLang (cyl diagNonPLang) ∧
        PSplittable (cyl diagNonPLang) ∧ IsPPaddable (cyl diagNonPLang) ∧
        ¬ IsPImmune (cyl diagNonPLang)) ∧
      (∀ {A : Lang}, IsPImmune A → IsPImmune (tagTrue A) ∧ ¬ IsPBiImmune (tagTrue A))) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x))) := by
  have hCyl := cyl_diagNonPLang_paddable_and_psplittable
  exact ⟨⟨fun hRec hNotP => llr81_recursive_nonP_k_way_split hRec hNotP,
      ⟨hCyl.1, hCyl.2.1, hCyl.2.2.1, hCyl.2.2.2.1, hCyl.2.2.2.2.2.1⟩,
      fun hImm => llr81_p_immune_not_bi_immune_shift hImm⟩,
    ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
     fun _ h => PNP.CKSAPTimeEqPSPACETheorem.alogspace_compl h,
     fun _ h => PNP.CKSAPTimeEqPSPACETheorem.apspace_compl h⟩⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Peano Consistency Isolated) -/

/-- **Bridge 5 (`llr81_bridge_grand_barrier_synthesis`, Peano-consistency isolated):**
Unites Landweber–Lipton–Robertson (1981)'s four flagship theorems and sharpness obstructions with:
- Active-variable SAT equivalence and choice-free Shannon non-uniform lower bound (the first two
  conjuncts of `unconditional_constructive_separations_choice_free`), and
- The four-barrier synthesis (`four_barrier_and_escape_route_synthesis`: relativization vs.
  white-box non-extensionality, Razborov–Rudich natural proofs vs. anti-largeness, indirect
  diagonalization quartic ceiling, and Williams/meta-complexity polarity).

The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` premise enters strictly via
`four_barrier_and_escape_route_synthesis`. -/
theorem llr81_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {A : Lang}, RecursiveLang A → ¬ PolyTimeLang A → PSplittable A) ∧
      (∀ {A : Lang} {pF : LLRProg} {f : Nat → Nat},
        RecursiveLang A → ¬ PolyTimeLang A → ComputesNatBits pF f → UnboundedMonotone f →
        ∃ G : Lang, PolyTimeLang G ∧
          ¬ PolyTimeLang (langInter A G) ∧ ¬ PolyTimeLang (langDiff A G) ∧
          (∀ M : Nat, ∃ a b : Nat, M ≤ a ∧ a < b ∧
            (∀ x : Word, a < x.length → x.length ≤ b → langInter A G x = false) ∧
            census (langInter A G) b ≤ census G b ∧ census G b ≤ f b)) ∧
      ((∃ A : Lang, NPLang A ∧ IsPImmune A) → ¬ PEqualsNP) ∧
      (∀ {A : Lang}, PolyTimeLang A → ¬ PSplittable A)) ∧
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : ℕ),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hRec hNotP => (llr81_recursive_nonP_is_psplittable hRec hNotP).1,
      fun hRec hNotP hF hf =>
        let ⟨G, hG, hI, hD, _, hGaps⟩ := llr81_low_density_nonP_gap_split hRec hNotP hF hf
        ⟨G, hG, hI, hD, hGaps⟩,
      llr81_p_immune_in_NP_implies_P_ne_NP,
      fun hP => (llr81_inP_not_psplittable hP).2⟩,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     hbar.2.2.1.1,
     hbar.2.2.2.1⟩⟩

/-! ## Section 6: Unified Landweber–Lipton–Robertson (1981) Structure-in-`NP` Atlas -/

/-- **Unified Landweber–Lipton–Robertson (1981) Structure-in-`NP` Atlas
(`structure_in_np_llr81_atlas`):**
Master capstone combining the complete formalization of Lawrence H. Landweber, Richard J. Lipton,
and Edward L. Robertson, *"On the structure of sets in NP and other complexity classes"*,
*Theoretical Computer Science* **15**(2):181–200 (1981, `doi:10.1016/0304-3975(81)90069-4`):
1. **Flagship Theorems 1 & 2 (`LLR81SplittabilityAndDensityCore`):**
   Every recursive `A ∉ InP` is `P`-splittable (and partitions into `k + 1` disjoint recursive
   non-`P` pieces); every `A ∈ InNP \ InP` splits into disjoint halves `A ∩ S, A \ S ∈ InNP \ InP`.
2. **Flagship Theorem 3 (`LLR81NPCompleteAndImmuneStructureCore`, §1):**
   Effective 3-phase gap-thinning against arbitrary computable monotone unbounded density schedules
   `f`, instantiated with `logDensitySchedule` to produce infinitely many `O(log n)`-sparse
   checkpoints in `NP \ P` whenever `P ≠ NP`.
3. **Flagship Theorem 4 (`LLR81NPCompleteAndImmuneStructureCore`, §2):**
   `P`-paddability forbids `P`-immunity and sparsity, concrete paddable `NP`-complete universal
   cylinder `cyl npUniversalLang`, `P`-immunity in `NP` unconditionally implies `P ≠ NP`, and
   recursive `P`-immune languages split into two disjoint `P`-immune halves.
4. **Three Structural Sharpness Contrasts & Executable Kernel Witnesses
   (`LLR81SharpnessAndWitnessTheorem`):**
   `P`-closure obstruction (`InP → ¬ PSplittable`), finite-variation invariance & obstruction,
   constructive immunity-vs.-splittability and `P`-immunity-vs.-`P`-bi-immunity separations, plus
   four pure `decide` certificates and two operational kernel executions.
5. **Five Live Public `PNP` Bridges:**
   `FiniteAutomata`, `ConstructiveKarpLipton`, `SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`,
   and `GrandBarrierSynthesis` (isolating `[FFL.Entailment.Consistent Peano]` strictly here). -/
theorem structure_in_np_llr81_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorems 1 & 2 — `P`-Splittability, `k`-Way Partition, & `NP \ P` Splitting:
    ((∀ {A : Lang}, RecursiveLang A → ¬ PolyTimeLang A → PSplittable A) ∧
      (∀ {A : Lang}, RecursiveLang A → ¬ PolyTimeLang A →
        ∀ k : Nat, ∃ pieces : Fin (k + 1) → Lang,
          (∀ i, RecursiveLang (pieces i) ∧ ¬ PolyTimeLang (pieces i)) ∧
          (∀ i j, i ≠ j → ∀ x, langInter (pieces i) (pieces j) x = false) ∧
          (∀ x, A x = true ↔ ∃ i, pieces i x = true)) ∧
      (∀ {A : Lang}, NPLang A → ¬ PolyTimeLang A →
        ∃ S : Lang, PolyTimeLang S ∧
          NPLang (langInter A S) ∧ ¬ PolyTimeLang (langInter A S) ∧
          NPLang (langDiff A S) ∧ ¬ PolyTimeLang (langDiff A S))) ∧
    -- (2) Flagship Theorem 3 — Low-Density Gap-Thinning & `O(log n)`-Sparse `NP \ P` Checkpoints:
    ((∀ {A : Lang} {pF : LLRProg} {f : Nat → Nat},
        RecursiveLang A → ¬ PolyTimeLang A → ComputesNatBits pF f → UnboundedMonotone f →
        ∃ G : Lang, PolyTimeLang G ∧
          ¬ PolyTimeLang (langInter A G) ∧ ¬ PolyTimeLang (langDiff A G) ∧
          (NPLang A → NPLang (langInter A G) ∧ NPLang (langDiff A G)) ∧
          (∀ M : Nat, ∃ a b : Nat, M ≤ a ∧ a < b ∧
            (∀ x : Word, a < x.length → x.length ≤ b → langInter A G x = false) ∧
            census (langInter A G) b ≤ census G b ∧ census G b ≤ f b)) ∧
      (∀ {A : Lang}, NPLang A → ¬ PolyTimeLang A →
        ∃ G : Lang, PolyTimeLang G ∧
          NPLang (langInter A G) ∧ ¬ PolyTimeLang (langInter A G) ∧
          NPLang (langDiff A G) ∧ ¬ PolyTimeLang (langDiff A G) ∧
          (∀ M : Nat, ∃ a b : Nat, M ≤ a ∧ a < b ∧
            (∀ x : Word, a < x.length → x.length ≤ b → langInter A G x = false) ∧
            census (langInter A G) b ≤ Nat.log 2 (b + 2)))) ∧
    -- (3) Flagship Theorem 4 — `P`-Paddability, `NP`-Completeness, & `P`-Immunity:
    ((IsNPComplete (cyl npUniversalLang) ∧ IsPPaddable (cyl npUniversalLang) ∧
        ¬ IsPImmune (cyl npUniversalLang) ∧ ¬ IsSparse (cyl npUniversalLang)) ∧
      (∀ {A : Lang}, IsNPComplete A → IsPPaddable A →
        ¬ IsPImmune A ∧ ¬ IsPBiImmune A ∧ ¬ IsSparse A) ∧
      ((∃ A : Lang, NPLang A ∧ IsPImmune A) → ¬ PEqualsNP) ∧
      (∀ {A : Lang}, RecursiveLang A → IsPImmune A →
        ∃ S : Lang, PolyTimeLang S ∧
          IsPImmune (langInter A S) ∧ IsPImmune (langDiff A S) ∧
          (NPLang A → NPLang (langInter A S) ∧ NPLang (langDiff A S)))) ∧
    -- (4) Three Structural Sharpness Contrasts & Executable Kernel Witnesses:
    ((∀ {A : Lang}, PolyTimeLang A → ¬ PSplittable A) ∧
      (∀ A : Lang, (FiniteSymmDiff A emptyLang ∨ FiniteSymmDiff A fullLang) →
        PolyTimeLang A ∧ ¬ PSplittable A) ∧
      (∃ C : Lang, RecursiveLang C ∧ PSplittable C ∧ IsPPaddable C ∧
        (∃ B : Lang, PolyTimeLang B ∧ LangSubset B C ∧ IsInfinite B) ∧ ¬ IsPImmune C) ∧
      (∀ {A : Lang}, IsPImmune A → IsPImmune (tagTrue A) ∧ ¬ IsPBiImmune (tagTrue A)) ∧
      ((unpairWord (pairWord [true, false] [false, true, true]) =
          ([true, false], [false, true, true]) ∧
        evalBinOp .cappedPoly (pairWord (unary 2) (unary 2)) (pairWord (unary 3) (unary 10)) =
          unary 11) ∧
        ((wordsOfLenLE 3).length = 15 ∧
          census (fun w => w.all id) 3 = 4 ∧
          census (cyl fullLang) 3 = 15) ∧
        (decodeUnaryOp (encodeUnaryOp .unrankW) = .unrankW ∧
          decodeBinOp (encodeBinOp .cappedPoly) = .cappedPoly ∧
          bitsToNat [true, true] = 3) ∧
        ((fstWord (packGapState ⟨2, 1, 3, 4⟩)).length = 2 ∧
          (fstWord (sndWord (packThinState ⟨1, 2, 3, 1, 0, 5⟩))).length = 2))) ∧
    -- (5) Five Live Public `PNP` Bridges:
    ((∀ words : List Word,
        PolyTimeLang (PNP.FiniteAutomata.decideWord words) ∧
        ¬ PSplittable (PNP.FiniteAutomata.decideWord words)) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (¬ PNP.OracleCounterexample.RelativizedQ1)) := by
  have hb1 := llr81_bridge_finite_automata
  have hb2 := llr81_bridge_constructive_karp_lipton
  have hb3 := llr81_bridge_self_reducible_pspace
  have hb4 := llr81_bridge_cks_aptime_pspace
  have hb5 := llr81_bridge_grand_barrier_synthesis
  exact ⟨⟨hb5.1.1, hb4.1.1, hb2.1.1⟩,
    ⟨fun hRec hNotP hF hf => llr81_low_density_nonP_gap_split hRec hNotP hF hf,
     hb2.1.2.1⟩,
    ⟨hb3.1.1, hb2.1.2.2, hb3.1.2.1, hb3.1.2.2⟩,
    ⟨hb5.1.2.2.2,
     llr81_finite_variation_obstruction.1,
     llr81_immunity_vs_splittability_contrast.2,
     hb4.1.2.2,
     llr81_all_decide_witnesses⟩,
    ⟨hb1.1, hb2.2.2.1, hb3.2.1, hb4.2.2.1, hb5.2.2.1.2.1⟩⟩

end PNP.StructureInNPLLR81Atlas

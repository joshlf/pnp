/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cook78WhileSemanticsCore
import PNP.Cook78HoareSoundnessAndWPCore
import PNP.Cook78RelativeCompletenessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Hoare Logic Soundness and Cook's Relative Completeness Theorem (Cook 1978 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Stephen A. Cook's
relative completeness theorem for Hoare logic (*Soundness and Completeness of an Axiom System
for Program Verification*, *SIAM Journal on Computing* **7**(1):70–90, February 1978,
`doi:10.1137/0207005`), together with five live cross-module bridges across the repository:

1. **Imperative `While` Operational & Predicate-Transformer Semantics
   (`PNP.Cook78WhileSemanticsCore`):**
   - Concrete `AExpr`, `BExpr`, and `Stmt` syntax over `State := Var → ℕ`, deterministic big-step
     semantics `BigStep` (`bigStep_deterministic`), small-step semantics `SmallStepStar`
     (`bigStep_iff_smallStepStar`), and computable fuel-bounded evaluator `evalFuel`
     (`bigStep_iff_exists_fuel`).
   - Exact semantic partial correctness `ValidTriple` and total correctness `ValidTotal`,
     weakest liberal precondition `wlp`, weakest precondition `wp`, and strongest postcondition
     `sp`, with Galois connection (`validTriple_iff_subset_wlp`, `validTriple_iff_sp_subset`,
     `sp_wlp_galois`), duality (`wp_iff_not_wlp_not`), and greatest/least fixed-point loop
     characterizations (`wlp_while_gfp`, `wp_while_lfp`).
2. **Hoare Logic Soundness & Cook's Relative Completeness
   (`PNP.Cook78HoareSoundnessAndWPCore`):**
   - Assertion-language-parameterized Hoare proof system `HoareProvable ℒ P c Q` and
     total-correctness variant `HoareTotalProvable ℒ P c Q` with Cook's semantic consequence
     oracle `Th(ℕ)`.
   - **Flagship Theorem 1 (Soundness):** `cook78_hoare_sound` and `cook78_hoare_total_sound`.
   - **Flagship Theorem 2 (Cook's Relative Completeness, 1978):**
     `cook78_relative_completeness`, equivalence of `wlp`-expressiveness and `sp`-expressiveness
     (`isExpressive_iff_isSPExpressive`), Gödel $\beta$-function proof that first-order Peano
     arithmetic `ℒ_FO` is expressive for both `wlp` and `sp` (`cook78_fo_arithmetic_isExpressive`,
     `cook78_fo_arithmetic_isSPExpressive`), complete first-order partial correctness
     (`cook78_fo_arithmetic_complete`), and total-correctness relative completeness
     (`cook78_total_relative_completeness`, `cook78_fo_arithmetic_isTotalExpressive`).
3. **Sharpness, Oracle Necessity & Verified Concrete Derivations
   (`PNP.Cook78RelativeCompletenessTheorem`):**
   - **Flagship Theorem 3A (Failure Without Expressiveness):** Quantifier-free arithmetic `ℒ_QF`
     satisfies `IsAssertionLang` yet fails to prove `{True} parityProg {x₁ = 0}`
     (`cook78_incompleteness_without_expressiveness`, `qf_not_expressive`).
   - **Flagship Theorem 3B (Undecidability & Gödel Incompleteness Without Oracle):** Full
     compilation of `Nat.Partrec.Code` into `While` (`compileCode_spec`) proves non-RE-ness of
     valid partial-correctness triples (`cook78_nonhalting_not_partrec_dom`), undecidability
     (`cook78_validTriple_undecidable`), and impossibility of any effective sound-and-complete
     Hoare proof system without the oracle `Th(ℕ)` (`cook78_no_effective_complete_hoare`).
   - **Concrete Verified Derivations:** Explicit partial- and total-correctness Hoare proofs
     and `rfl` `evalFuel` witnesses for repeated-addition multiplication (`mulByAddProg`),
     Euclidean division (`divModProg`), and Euclidean GCD (`gcdProg`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Proves unconditionally that Peano Arithmetic's
     computable proof system `Proof Peano` (`primrecPred_proof_peano` / `checkProofPeanoNat`)
     cannot serve as a complete consequence oracle for `While` Hoare triples under any computable
     encoding `enc : ℕ → ℕ` (`peano_proof_system_cannot_complete_hoare`), sharply contrasting
     effective `Peano` against Cook's true-arithmetic oracle `Th(ℕ)`.
   - **Bridge 2 (`PNP.FiniteAutomata`):** Constructs a 2-state parity DFA `parityDFA` recognizing
     even-length binary strings (`parityDFA_accepts`) and loopless `ℒ_QF`-verified finite-list
     `While` deciders (`memListProg_hoare_total_provable`, paired with `FiniteAutomata.compile`),
     highlighting that even a 2-state regular invariant (`Even x₀`) escapes quantifier-free
     arithmetic `ℒ_QF`.
   - **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Establishes the local-to-global inductive invariant
     characterization of `While` loops in `ℒ_FO` (`while_inductive_invariant_iff`) and contrasts
     it with the 3-call local Bellman game test for `TQBF` (`passesQBFLocalTests_iff_correct`)
     and uniform-oracle refutation (`no_uniform_qbf_collapsing_solver`).
   - **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts decidable bounded-fuel `While`
     verification (`evalFuel_decides_bounded_post`) and `PSPACE`-bounded quantifier alternation
     (`sigma_in_dspace`, `qbfATM_eval`) against unbounded first-order arithmetic expressiveness
     and undecidability (`cook78_fo_arithmetic_isExpressive`, `cook78_validTriple_undecidable`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting all Cook (1978)
     flagship theorems, Peano proof-system incompleteness, concrete verified algorithms, and the
     repository's constructive and four-barrier complexity synthesis, including the
     `Peano ⊬ kInductiveDef` invariant phase transition.

## Prior Art & Honest Scope Disclosure

- **Foundational Literature:** Axiomatic program verification was introduced by C. A. R. Hoare
  (1969), predicate-transformer semantics by E. W. Dijkstra (1975), relative completeness and
  expressiveness by S. A. Cook (1978, `doi:10.1137/0207005`), incompleteness without
  expressiveness by M. Wand (1978), and the comprehensive survey of Hoare logic metatheory by
  K. R. Apt (1981).
- **Mechanized Prior Art:** Hoare logic over `IMP`/`While`, weakest preconditions, soundness,
  and shallow-embedding completeness have celebrated mechanized formalizations in Isabelle/HOL
  (`HOL-IMP` by Tobias Nipkow and Gerwin Klein, *Concrete Semantics*, 2014) and in Coq/Rocq
  (*Software Foundations*, Vol. 2: *Programming Language Foundations*, Benjamin C. Pierce et al.).
  The present four-module Lean 4 development builds on Mathlib's `Nat.Partrec.Code`,
  `Nat.chineseRemainderOfList`, and `DFA` libraries to formalize assertion-language-parameterized
  Hoare logic, syntactic first-order arithmetic expressiveness via Gödel's $\beta$-function,
  quantifier-free incompleteness via polynomial eventual sign dominance, `While` compilation of
  all partial recursive functions, and direct bridges to the repository's Peano proof-checker
  and complexity-barrier infrastructure.
- **Scope Notes:** Cook's 1978 paper also treats non-recursive procedures with parameter passing
  and block scoping (where procedure-call rules require careful aliasing discipline); the present
  formalization focuses on the core `While` imperative fragment over `ℕ` (matching Sections 2–4
  of Cook 1978 and Apt 1981) together with both partial and total correctness, both `wlp` and
  `sp` expressiveness, quantifier-free sharpness, and effective-proof-system incompleteness.

## References

- C. A. R. Hoare, *An axiomatic basis for computer programming*, *Commun. ACM* **12**(10):576–580,
  1969.
- E. W. Dijkstra, *Guarded commands, nondeterminacy and formal derivation of programs*,
  *Commun. ACM* **18**(8):453–457, 1975.
- S. A. Cook, *Soundness and completeness of an axiom system for program verification*,
  *SIAM Journal on Computing* **7**(1):70–90, 1978, `doi:10.1137/0207005`.
- M. Wand, *A new incompleteness result for Hoare's system*, *Journal of the ACM*
  **25**(1):168–175, 1978.
- K. R. Apt, *Ten years of Hoare's logic: A survey—Part I*, *ACM Trans. Program. Lang. Syst.*
  **3**(4):431–483, 1981.
- T. Nipkow and G. Klein, *Concrete Semantics: With Isabelle/HOL*, Springer, 2014.
- B. C. Pierce et al., *Software Foundations, Volume 2: Programming Language Foundations*.
-/

namespace PNP.HoareCompletenessCook78Atlas

open PNP.Cook78WhileSemanticsCore
open PNP.Cook78HoareSoundnessAndWPCore
open PNP.Cook78RelativeCompletenessTheorem
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_iff primrecPred_proof_peano)
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff
  list_language_regular diagonal_language_regular)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF no_uniform_qbf_collapsing_solver)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval sigma_in_dspace)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  unconditional_proved_separations_and_conservativity_panorama
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.ComputablePeanoProof` (Peano Arithmetic vs. Cook's `Th(ℕ)` Oracle) -/

/-- Composing any `PrimrecPred` on `ℕ × ℕ` with a computable function in its second coordinate
yields a `ComputablePred`. -/
private theorem computablePred_of_primrecPred_comp_snd {P : ℕ × ℕ → Prop} (hP : PrimrecPred P)
    (enc : ℕ → ℕ) (hEnc : Computable enc) :
    ComputablePred (fun p : ℕ × ℕ => P (p.1, enc p.2)) := by
  obtain ⟨dec, hPrim⟩ := hP
  refine ⟨fun p => dec (p.1, enc p.2), ?_⟩
  exact hPrim.to_comp.comp (Computable.fst.pair (hEnc.comp Computable.snd))

/-- **Computability of Peano Proof Checking Along Any Computable Encoding:**
For any computable translation `enc : ℕ → ℕ`, the binary relation
`fun p => Proof Peano p.1 (enc p.2)` is a `ComputablePred`. -/
theorem computablePred_peano_proof_comp (enc : ℕ → ℕ) (hEnc : Computable enc) :
    ComputablePred (fun p : ℕ × ℕ => Proof (V := ℕ) Peano p.1 (enc p.2)) :=
  computablePred_of_primrecPred_comp_snd primrecPred_proof_peano enc hEnc

/-- **Bridge 1A (`peano_proof_system_cannot_complete_hoare`):**
Peano Arithmetic's effective proof relation `Proof Peano` cannot be both sound and complete
for `While` partial-correctness Hoare triples under *any* computable encoding `enc : ℕ → ℕ`
of diagonal triples `diagValidTriple k`. -/
theorem peano_proof_system_cannot_complete_hoare (enc : ℕ → ℕ) (hEnc : Computable enc) :
    ¬ (∀ k : ℕ, (∃ d : ℕ, Proof Peano d (enc k)) ↔ diagValidTriple k) :=
  cook78_no_effective_complete_hoare
    (fun d k => Proof Peano d (enc k))
    (computablePred_peano_proof_comp enc hEnc)

/-- **Bridge 1B (`checkProofPeanoNat_cannot_complete_hoare`):**
Executable Boolean checker corollary: `checkProofPeanoNat` from `PNP.ComputablePeanoProof`
cannot soundly and completely enumerate `diagValidTriple` under any computable encoding `enc`. -/
theorem checkProofPeanoNat_cannot_complete_hoare (enc : ℕ → ℕ) (hEnc : Computable enc) :
    ¬ (∀ k : ℕ, (∃ d : ℕ, checkProofPeanoNat d (enc k) = true) ↔ diagValidTriple k) := by
  intro h
  apply peano_proof_system_cannot_complete_hoare enc hEnc
  intro k
  refine (exists_congr fun d => (checkProofPeanoNat_iff d (enc k)).symm).trans (h k)

/-- **Bridge 1C (`cook78_oracle_vs_peano_sharpness`):**
Sharp oracle separation: whereas Cook's semantic `Th(ℕ)` oracle makes `HoareProvable ℒ_FO`
sound and complete on every diagonal triple `diagValidTriple k`, the effective proof system
`Proof Peano` fails completeness under every computable translation `enc : ℕ → ℕ`. -/
theorem cook78_oracle_vs_peano_sharpness :
    (∀ k : ℕ,
      HoareProvable ℒ_FO (initInputAssn k) (compileCode (decodeCode k) 0 1 2) falseAssn ↔
        diagValidTriple k) ∧
    (∀ (enc : ℕ → ℕ), Computable enc →
      ¬ (∀ k : ℕ, (∃ d : ℕ, Proof Peano d (enc k)) ↔ diagValidTriple k)) := by
  refine ⟨fun k => ?_, peano_proof_system_cannot_complete_hoare⟩
  exact cook78_fo_arithmetic_complete (fo_mem_bAssn _) fo_mem_false

/-! ## Section 2: Bridge 2 — `PNP.FiniteAutomata` (2-State Parity DFA vs. `ℒ_QF` Incompleteness) -/

/-- Explicit 2-state deterministic finite automaton over `Bool` recognizing even-length binary
words (`start = true` denotes even length; every symbol flips the state). -/
def parityDFA : DFA Bool Bool where
  step q _ := !q
  start := true
  accept := {true}

/-- Starting from state `q`, `parityDFA.evalFrom q w` equals `q` iff `w.length` is even. -/
theorem parityDFA_evalFrom (q : Bool) (w : List Bool) :
    parityDFA.evalFrom q w = if Even w.length then q else !q := by
  induction w generalizing q with
  | nil => simp [parityDFA]
  | cons a as ih =>
    rw [DFA.evalFrom_cons, ih]
    change (if Even as.length then !q else !(!q)) = if Even (as.length + 1) then q else !q
    by_cases h : Even as.length
    · have hnot : ¬ Even (as.length + 1) := by
        rcases h with ⟨k, hk⟩
        intro ⟨m, hm⟩
        omega
      simp [h, hnot]
    · have hev : Even (as.length + 1) := by
        rw [Nat.not_even_iff_odd] at h
        rcases h with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      simp [h, hev]

/-- `parityDFA` accepts a binary word `w` iff `w.length` is even. -/
theorem parityDFA_accepts (w : List Bool) : w ∈ parityDFA.accepts ↔ Even w.length := by
  change parityDFA.evalFrom true w = true ↔ Even w.length
  rw [parityDFA_evalFrom]
  by_cases h : Even w.length <;> simp [h]

/-- Quantifier-free Boolean expression testing `x₀ ∈ xs` for a concrete finite list `xs : List ℕ`. -/
def memListBExpr : List ℕ → BExpr
  | [] => .ff
  | n :: ns => .or (.eq (.var 0) (.const n)) (memListBExpr ns)

/-- `memListBExpr xs` evaluates to `true` in state `s` iff `s 0 ∈ xs`. -/
theorem memListBExpr_eval (xs : List ℕ) (s : State) :
    bEval (memListBExpr xs) s = true ↔ s 0 ∈ xs := by
  induction xs with
  | nil => simp [memListBExpr, bEval]
  | cons n ns ih =>
    simp only [memListBExpr, bEval, Bool.or_eq_true, aEval, ih, List.mem_cons]
    exact or_congr_left ⟨of_decide_eq_true, decide_eq_true⟩

/-- Loopless `While` decider setting `x₁ := 1` if `x₀ ∈ xs` and `x₁ := 0` otherwise. -/
def memListProg (xs : List ℕ) : Stmt :=
  .ifElse (memListBExpr xs) (.assign 1 (.const 1)) (.assign 1 (.const 0))

/-- Quantifier-free postcondition asserting that `x₁` holds the indicator bit of `x₀ ∈ xs`. -/
def memListPost (xs : List ℕ) : Assertion :=
  bAssn (.or (.and (memListBExpr xs) (.eq (.var 1) (.const 1)))
    (.and (.not (memListBExpr xs)) (.eq (.var 1) (.const 0))))

/-- Every finite list `xs : List ℕ` admits a total-correctness `While` decider verified inside
quantifier-free arithmetic `ℒ_QF`. -/
theorem memListProg_hoare_total_provable (xs : List ℕ) :
    HoareTotalProvable ℒ_QF trueAssn (memListProg xs) (memListPost xs) := by
  have hT : trueAssn ∈ ℒ_QF := qf_isAssertionLang.mem_true
  have hPost : memListPost xs ∈ ℒ_QF := ⟨_, rfl⟩
  have hSub1 := qf_isAssertionLang.mem_subst hPost 1 (.const 1)
  have hSub0 := qf_isAssertionLang.mem_subst hPost 1 (.const 0)
  refine .ifElse hT ?_ ?_
  · refine .conseq (qf_isAssertionLang.mem_and hT ⟨_, rfl⟩) hPost ?_
      (.assign 1 (.const 1) hPost hSub1) (fun _ h => h)
    intro s ⟨_, hMem⟩
    have hIn : s 0 ∈ xs := (memListBExpr_eval xs s).mp hMem
    have hIn' : (s.update 1 1) 0 ∈ xs := by
      rw [State.update_ne _ (by decide : (0 : Var) ≠ 1)]
      exact hIn
    have hB : bEval (memListBExpr xs) (s.update 1 1) = true := (memListBExpr_eval xs _).mpr hIn'
    simp [substAssn, memListPost, bAssn, bEval, aEval, hB]
  · refine .conseq (qf_isAssertionLang.mem_and hT (qf_isAssertionLang.mem_not ⟨_, rfl⟩)) hPost ?_
      (.assign 1 (.const 0) hPost hSub0) (fun _ h => h)
    intro s ⟨_, hNotMem⟩
    have hNotIn : s 0 ∉ xs := fun hin => hNotMem ((memListBExpr_eval xs s).mpr hin)
    have hNotIn' : (s.update 1 0) 0 ∉ xs := by
      rw [State.update_ne _ (by decide : (0 : Var) ≠ 1)]
      exact hNotIn
    have hB : bEval (memListBExpr xs) (s.update 1 0) = false := by
      cases hb : bEval (memListBExpr xs) (s.update 1 0) with
      | false => rfl
      | true => exact absurd ((memListBExpr_eval xs _).mp hb) hNotIn'
    simp [substAssn, memListPost, bAssn, bEval, aEval, hB]

/-- **Bridge 2 (`bridge_finite_automata_hoare_expressiveness`):**
Pairs finite-list DFA compilation (`FiniteAutomata.compile` / `decideWord_iff`), finite-list
`ℒ_QF`-verified `While` deciders (`memListProg_hoare_total_provable`), and the 2-state regular
parity automaton `parityDFA` against Cook–Wand quantifier-free Hoare incompleteness on
`parityProg` (`cook78_incompleteness_without_expressiveness`): even a 2-state regular invariant
(`Even x₀`) already breaks quantifier-free Hoare completeness! -/
theorem bridge_finite_automata_hoare_expressiveness (words : List (List Bool)) (xs : List ℕ) :
    (∀ input : List Bool, decideWord words input = true ↔ input ∈ words) ∧
    Language.IsRegular ({w : List Bool | w ∈ words} : Language Bool) ∧
    HoareTotalProvable ℒ_QF trueAssn (memListProg xs) (memListPost xs) ∧
    (∀ w : List Bool, w ∈ parityDFA.accepts ↔ Even w.length) ∧
    (ValidTriple parityPre parityProg parityPost ∧
      ¬ HoareProvable ℒ_QF parityPre parityProg parityPost ∧
      HoareProvable ℒ_FO parityPre parityProg parityPost) :=
  ⟨decideWord_iff words,
   list_language_regular words,
   memListProg_hoare_total_provable xs,
   parityDFA_accepts,
   ⟨parityProg_valid, cook78_incompleteness_without_expressiveness, parityProg_provable_fo⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` (Local Bellman Tests vs. Loop Invariants) -/

/-- **Local-to-Global Inductive Invariant Characterization (`while_inductive_invariant_iff`):**
For any first-order precondition `P ∈ ℒ_FO` and postcondition `Q ∈ ℒ_FO`, global partial
correctness `ValidTriple P (.whileLoop b c) Q` holds iff there exists a first-order inductive
loop invariant `I ∈ ℒ_FO` satisfying the three local Hoare obligations
(`P ⊆ I`, `{I ∧ b} c {I}`, and `I ∧ ¬b ⊆ Q`). -/
theorem while_inductive_invariant_iff {P Q : Assertion} (hP : P ∈ ℒ_FO) (hQ : Q ∈ ℒ_FO)
    (b : BExpr) (c : Stmt) :
    ValidTriple P (.whileLoop b c) Q ↔
      ∃ I : Assertion, I ∈ ℒ_FO ∧
        ValidImpl P I ∧
        ValidTriple (andAssn I (bAssn b)) c I ∧
        ValidImpl (andAssn I (notAssn (bAssn b))) Q := by
  constructor
  · intro hVal
    refine ⟨wlp (.whileLoop b c) Q, cook78_fo_arithmetic_isExpressive (.whileLoop b c) Q hQ,
      (validTriple_iff_subset_wlp P (.whileLoop b c) Q).mp hVal, ?_, ?_⟩
    · intro s t ⟨hWlp, hb⟩ hStep
      exact ((wlp_while_unfold b c Q s).mp hWlp).1 hb t hStep
    · intro s ⟨hWlp, hnb⟩
      exact ((wlp_while_unfold b c Q s).mp hWlp).2 (Bool.eq_false_iff.mpr hnb)
  · rintro ⟨I, hI, hPI, hStep, hIQ⟩
    have hBodyProv : HoareProvable ℒ_FO (andAssn I (bAssn b)) c I :=
      cook78_relative_completeness fo_isFOClosed.toIsAssertionLang
        cook78_fo_arithmetic_isExpressive (fo_mem_and hI (fo_mem_bAssn b)) hI hStep
    have hInb : andAssn I (notAssn (bAssn b)) ∈ ℒ_FO :=
      fo_mem_and hI (fo_mem_not (fo_mem_bAssn b))
    exact cook78_hoare_sound (.conseq hP hQ hPI (.whileLoop hI hBodyProv hInb) hIQ)

/-- **Bridge 3 (`bridge_self_reducible_pspace_hoare`):**
Contrasts the local-to-global inductive invariant equivalence for `While` loops over `ℒ_FO`
(`while_inductive_invariant_iff`) against the 3-call local Bellman test for `TQBF`
(`passesQBFLocalTests_iff_correct`) and the uniform-oracle refutation for `QBF`-collapsing
oracles (`no_uniform_qbf_collapsing_solver`). -/
theorem bridge_self_reducible_pspace_hoare :
    (∀ {P Q : Assertion}, P ∈ ℒ_FO → Q ∈ ℒ_FO → ∀ b c,
      ValidTriple P (.whileLoop b c) Q ↔
        ∃ I ∈ ℒ_FO, ValidImpl P I ∧ ValidTriple (andAssn I (bAssn b)) c I ∧
          ValidImpl (andAssn I (notAssn (bAssn b))) Q) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) ∧
    (¬ ∃ e : ℕ, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : ℕ, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun hP hQ b c => while_inductive_invariant_iff hP hQ b c,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF,
   no_uniform_qbf_collapsing_solver⟩

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (Bounded Alternation vs. Unbounded `ℒ_FO`) -/

/-- Bounded-fuel Boolean checker: returns `true` iff `evalFuel k c s` terminates within fuel `k`
in a state where `b` evaluates to `true`. -/
def evalFuelChecks (k : ℕ) (c : Stmt) (b : BExpr) (s : State) : Bool :=
  match evalFuel k c s with
  | none => false
  | some t => bEval b t

/-- **Soundness and Completeness of Bounded-Fuel Checking (`evalFuel_decides_bounded_post`):**
`evalFuelChecks k c b s = true` iff `evalFuel k c s` returns a terminating state `t` satisfying
`bAssn b t` (which is therefore a big-step execution `BigStep c s t`). -/
theorem evalFuel_decides_bounded_post (k : ℕ) (c : Stmt) (b : BExpr) (s : State) :
    evalFuelChecks k c b s = true ↔
      ∃ t : State, evalFuel k c s = some t ∧ BigStep c s t ∧ bAssn b t := by
  unfold evalFuelChecks
  cases h : evalFuel k c s with
  | none => simp
  | some t =>
    simp only [bAssn]
    constructor
    · intro hb
      exact ⟨t, rfl, evalFuel_sound h, hb⟩
    · rintro ⟨t', ht', _, hb⟩
      have heq : t = t' := Option.some.inj ht'
      exact heq ▸ hb

/-- **Bridge 4 (`bridge_cks_alternation_vs_cook78`):**
Pairs decidable bounded-fuel `While` checking (`evalFuel_decides_bounded_post`) and the
Chandra–Kozen–Stockmeyer bounded-alternation / `APTIME = PSPACE` simulation hierarchy
(`aptime_pspace_simulations`, `qbfATM_eval`, `sigma_in_dspace`) against the unbounded-quantifier
arithmetic expressiveness and undecidability of `While` partial correctness
(`cook78_fo_arithmetic_isExpressive`, `cook78_validTriple_undecidable`). -/
theorem bridge_cks_alternation_vs_cook78 :
    (∀ k c b s, evalFuelChecks k c b s = true ↔
      ∃ t, evalFuel k c s = some t ∧ BigStep c s t ∧ bAssn b t) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
    (IsExpressive ℒ_FO ∧ ¬ IsExpressive ℒ_QF ∧ ¬ ComputablePred diagValidTriple) :=
  ⟨evalFuel_decides_bounded_post,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval,
   fun m V k ex => (sigma_in_dspace m V k ex).1,
   ⟨cook78_fo_arithmetic_isExpressive, qf_not_expressive, cook78_validTriple_undecidable⟩⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Cook 1978 Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`cook78_hoare_completeness_grand_atlas_synthesis`):**
Unites every flagship theorem of the Cook (1978) Hoare-logic formalization—operational
determinism, `wlp`/`sp` Galois connection, partial & total soundness, Cook relative completeness,
`wlp`↔`sp` expressiveness equivalence, first-order arithmetic expressiveness via Gödel's
$\beta$-function, quantifier-free expressiveness sharpness, undecidability and Peano-oracle
incompleteness, and concrete kernel-verified derivations (`mulByAdd`, `divMod`, `gcd`)—with
the repository's constructive complexity lower-bound core. -/
theorem cook78_hoare_completeness_grand_atlas_synthesis :
    -- (1) Operational Determinism, Small-Step & Fuel Equivalence, and `wlp`/`sp` Galois Connection:
    ((∀ {c s t₁ t₂}, BigStep c s t₁ → BigStep c s t₂ → t₁ = t₂) ∧
      (∀ c s t, BigStep c s t ↔ ∃ k, evalFuel k c s = some t) ∧
      (∀ P c Q, ValidTriple P c Q ↔ ValidImpl P (wlp c Q)) ∧
      (∀ P c Q, ValidImpl (sp P c) Q ↔ ValidImpl P (wlp c Q))) ∧
    -- (2) Flagship Theorems 1 & 2 (Soundness, Cook Relative Completeness & `ℒ_FO` Expressiveness):
    ((∀ {ℒ P c Q}, HoareProvable ℒ P c Q → ValidTriple P c Q) ∧
      (∀ {ℒ}, IsAssertionLang ℒ → IsExpressive ℒ →
        ∀ {P c Q}, P ∈ ℒ → Q ∈ ℒ → ValidTriple P c Q → HoareProvable ℒ P c Q) ∧
      (∀ {ℒ}, IsFOClosed ℒ → (IsExpressive ℒ ↔ IsSPExpressive ℒ)) ∧
      (IsExpressive ℒ_FO ∧ IsSPExpressive ℒ_FO ∧ IsTotalExpressive ℒ_FO) ∧
      (∀ {P c Q}, P ∈ ℒ_FO → Q ∈ ℒ_FO → (HoareProvable ℒ_FO P c Q ↔ ValidTriple P c Q)) ∧
      (∀ {ℒ P c Q}, HoareTotalProvable ℒ P c Q → ValidTotal P c Q) ∧
      (∀ {P c Q}, P ∈ ℒ_FO → Q ∈ ℒ_FO →
        ValidTotal P c Q → HoareTotalProvable ℒ_FO P c Q)) ∧
    -- (3) Flagship Theorems 3A & 3B (Sharpness, Undecidability & Peano Oracle Incompleteness):
    ((ValidTriple parityPre parityProg parityPost ∧
        ¬ HoareProvable ℒ_QF parityPre parityProg parityPost ∧
        ¬ IsExpressive ℒ_QF) ∧
      ¬ ComputablePred diagValidTriple ∧
      (∀ (enc : ℕ → ℕ), Computable enc →
        ¬ (∀ k : ℕ, (∃ d : ℕ, Proof Peano d (enc k)) ↔ diagValidTriple k))) ∧
    -- (4) Concrete Verified Hoare Derivations & `rfl` Execution Witnesses:
    ((HoareTotalProvable ℒ_QF trueAssn mulByAddProg mulByAddPost ∧
        HoareTotalProvable ℒ_QF divModPre divModProg divModPost ∧
        HoareTotalProvable ℒ_FO gcdPre gcdProg gcdPost) ∧
      (((evalFuel 20 mulByAddProg (mkState [(0, 7), (1, 6)])).map (· 3)) = some 42 ∧
        ((evalFuel 20 divModProg (mkState [(0, 17), (1, 5)])).map (fun s => (s 2, s 3))) =
          some (3, 2) ∧
        ((evalFuel 20 gcdProg (mkState [(0, 48), (1, 18)])).map (· 2)) = some 6)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` Constructive Core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun h1 h2 => bigStep_deterministic h1 h2,
    fun _ _ _ => bigStep_iff_exists_fuel,
    validTriple_iff_subset_wlp,
    sp_wlp_galois⟩,
   ⟨fun h => cook78_hoare_sound h,
    fun {_} hLang hExp {_ _ _} hP hQ hVal => cook78_relative_completeness hLang hExp hP hQ hVal,
    fun {_} hFO => isExpressive_iff_isSPExpressive hFO,
    ⟨cook78_fo_arithmetic_isExpressive, cook78_fo_arithmetic_isSPExpressive,
      cook78_fo_arithmetic_isTotalExpressive⟩,
    fun {_ _ _} hP hQ => cook78_fo_arithmetic_complete hP hQ,
    fun h => cook78_hoare_total_sound h,
    fun {_ _ _} hP hQ hVal => cook78_total_relative_completeness fo_isFOClosed.toIsAssertionLang
      cook78_fo_arithmetic_isTotalExpressive hP hQ hVal⟩,
   ⟨⟨parityProg_valid, cook78_incompleteness_without_expressiveness, qf_not_expressive⟩,
    cook78_validTriple_undecidable,
    peano_proof_system_cannot_complete_hoare⟩,
   ⟨⟨mulByAdd_hoare_total_provable, divMod_hoare_total_provable, gcd_hoare_total_provable⟩,
    ⟨mulByAdd_eval_7_6, divMod_eval_17_5, gcd_eval_48_18⟩⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier & Peano Invariant Bridge
(`cook78_four_barrier_and_peano_bridge`):**
Pairs Cook's `Th(ℕ)`-relative completeness and Peano proof-system incompleteness for `While`
Hoare triples with the repository's consistency-conditional Peano $k$-induction unprovability
phase transition (`UnextractableInvariants.kInductiveDef`) and four-barrier complexity synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem cook78_four_barrier_and_peano_bridge [Entailment.Consistent Peano] :
    (∀ {P c Q}, P ∈ ℒ_FO → Q ∈ ℒ_FO → (HoareProvable ℒ_FO P c Q ↔ ValidTriple P c Q)) ∧
    (∀ (enc : ℕ → ℕ), Computable enc →
      ¬ (∀ k : ℕ, (∃ d : ℕ, Proof Peano d (enc k)) ↔ diagValidTriple k)) ∧
    (∀ k : ℕ, Peano ⊬ PNP.UnextractableInvariants.kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)]) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun hP hQ => cook78_fo_arithmetic_complete hP hQ,
   peano_proof_system_cannot_complete_hoare,
   unconditional_proved_separations_and_conservativity_panorama.2.2.2.2.1,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.HoareCompletenessCook78Atlas

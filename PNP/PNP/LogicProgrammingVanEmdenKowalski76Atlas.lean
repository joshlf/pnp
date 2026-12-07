/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VEK76HerbrandAndImmediateCore
import PNP.VEK76FixedPointAndSLDCore
import PNP.VEK76DatalogPolyAndCompletenessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Logic Programming Semantics Atlas: Van Emden & Kowalski (1976)

This capstone atlas assembles the four-module formalization of M. H. Van Emden and
R. A. Kowalski, *"The Semantics of Predicate Logic as a Programming Language"*,
*Journal of the ACM* **23**(4):733–742 (October 1976), `doi:10.1145/321978.321991`,
along the chain
`VEK76HerbrandAndImmediateCore` → `VEK76FixedPointAndSLDCore` →
`VEK76DatalogPolyAndCompletenessTheorem` → `LogicProgrammingVanEmdenKowalski76Atlas`,
and connects it via five verified cross-module bridges to automata theory, Peano
arithmetic computability, alternating time/space complexity, quantified Boolean formulas,
and the `P` vs `NP` barrier synthesis in this repository.

## Pillars

1. **Herbrand Models & `ω`-Continuous `T_P` (`PNP.VEK76HerbrandAndImmediateCore`):**
   - Concrete first-order definite Horn syntax (`Signature`, `FOLTerm`, `GroundTerm`, `Atom`,
     `GroundAtom`, `DefiniteClause`, `LogicProgram`, `groundInstances`), Herbrand universe
     stratification (`iUnion_herbrandUniverseStage`), general first-order structures
     (`FOLStructure`), and Herbrand Model Adequacy (`herbrandEntails_iff_folEntails`).
   - **Model Intersection Property (`vek76_herbrand_model_intersection`)**, unique least
     Herbrand model `leastHerbrandModel P`, and definite-Horn satisfiability (`Set.univ`).
   - **Immediate Consequence Operator `T_P` (`immediateConsequence`, `immediateConsequenceHom`):**
     monotonicity, exact prefixpoint characterization (`isHerbrandModel_iff_prefixpoint`),
     finite-support compactness, Scott directed continuity, and **`ω`-continuity**
     (`immediateConsequence_omega_continuous`).
2. **Fixed-Point Equivalence & SLD-Resolution (`PNP.VEK76FixedPointAndSLDCore`):**
   - **Flagship Theorem 1 (`vek76_three_way_semantics_equiv`):**
     `leastHerbrandModel P = lfpTP P = tpOmega P = { A | HerbrandEntails P A } = { A | FOLEntails P A }`.
   - **Flagship Theorem 2 (`vek76_sld_iff_least_herbrand_model`, `vek76_five_way_equivalence`):**
     exact soundness, completeness, and selection-rule independence of ground SLD-resolution
     (`SLDRefutes P [A] ↔ SLDRefutesAny P [A] ↔ A ∈ leastHerbrandModel P`).
   - **Refutation Completeness & Compactness:** `UnsatWithGoal P G ↔ FOLUnsatWithGoal P G ↔
     SLDRefutes P G`, and finite ground support (`vek76_compactness_ground_support`).
3. **Finite-Domain Datalog, Polynomial-Time Horn-SAT & `P`-Completeness
   (`PNP.VEK76DatalogPolyAndCompletenessTheorem`):**
   - **Convergence in `≤ N` iterations (`datalog_lfp_converges_le_N`):** computable
     `decideHornEntails` and `decideHornSAT` running in `O(|P| · N)` elementary operations
     (`hornIterWithSteps_eq`, `decideHornSAT_iff_satisfiable`).
   - **Flagship Theorem 3 (`mcvp_reduces_to_horn_entails`, `mcvp_reduces_to_horn_unsat`):**
     linear-size (`≤ 2 N` clauses, `≤ 4 N` literals) constructive reduction from Monotone
     Circuit Value (`MCVP`) to propositional Horn entailment and Horn-UNSAT.
   - **Sharpness & Kernel-Checked Witnesses:** non-Horn disjunction counterexample `p ∨ q`
     (`nonHorn_no_least_herbrand_model`), non-monotone negation counterexample `p ← ¬p`
     (`negSelf_tp_not_monotone`, `negSelf_no_fixed_point`), general first-order Peano
     addition (`peanoAdd_mem_leastHerbrandModel_iff`), and `rfl`/kernel witnesses for
     transitive closure `reach(x, y)`, `add(2, 2, 4)`, `decideHornSAT`, and `MCVP`.
4. **Five Cross-Module Bridges (Sections 1–5 of this module):**
   - **Section 1 (`PNP.FiniteAutomata`):** Exact compilation `dfaToHorn` of any finite
     deterministic finite automaton into a linear definite Horn logic program whose least
     Herbrand model and SLD-refutations match `DFA.accepts`, instantiated on `wordDFA` and
     `compile words` (`compile_words_iff_horn_semantics`).
   - **Section 2 (`PNP.ComputablePeanoProof`):** Primitive-recursive witnesses (`PrimrecPred`)
     for the Horn Peano addition relation `addAtom x y z ∈ M_{peanoAddProg}` and finite-domain
     Horn entailment, juxtaposed with `primrecRel_proof_peano` (`Proof Peano d φ`).
   - **Section 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Exact 4-way equivalence between monotone
     `Gate` circuits (`cval`), alternating log-space evaluation (`cvpATM`), propositional Horn
     `decideHornEntails`, and `SLDRefutes`; plus direct compilation `atmToHorn` proving that
     finite alternating game acceptance (`ATM.Accepts` / `labels M Finset.univ N`) coincides
     with Van Emden–Kowalski `T_P` fixed-point semantics.
   - **Section 4 (`PNP.SelfReduciblePSPACE`):** Semantic embedding `hornToFormula` into
     `PNP.FiniteSearch.Formula N`, proving `decideHornSAT H = sat (hornToFormula H) =
     evalQBF (List.replicate N true) (hornToFormula H)`, contrasting all-`∃` Horn-SAT (`P`)
     with alternating-quantifier `TQBF` (`PSPACE`).
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** Structural contrast between polynomial-time
     Horn-SAT (`decideHornSAT`), the non-Horn disjunction threshold (`p ∨ q` breaking the Model
     Intersection Property), and general `SAT` (`seven_way_not_inP_satWord_equivalence`,
     `unconditional_constructive_separations_choice_free`).
5. **Grand Capstone Atlas (Section 6, `vek76_grand_atlas`).**

## Prior Art, Credits & Honest Scope Accounting

* **Historical & Mathematical Lineage:** The model-intersection, fixed-point, and operational
  characterizations originate in Van Emden & Kowalski (1976, `doi:10.1145/321978.321991`), with
  systematic extensions and selection-rule / completeness theory in Apt & van Emden (1982) and
  Lloyd (*Foundations of Logic Programming*, 1984). Linear-time `O(|P|)` propositional Horn-SAT
  algorithms are due to Dowling & Gallier (1984); `P`-completeness of Monotone Circuit Value
  (`MCVP`) is due to Goldschlager (1977).
* **Lean Ecosystem Credit:** This formalization builds directly on Mathlib's Knaster–Tarski
  fixed-point infrastructure (`OrderHom.lfp`) and acknowledges existing Horn-clause and
  logic-programming developments in `leanprover/cslib`.
* **Ground SLD vs. Syntactic Unification:** `SLDRefutes` formalizes ground-instantiated
  SLD-resolution (resolving against `groundInstances P`). Lifting ground SLD-refutations to
  most-general-unifier (MGU) syntactic SLD-resolution via Martelli–Montanari unification is a
  well-known orthogonal layer not duplicated here.
* **Polynomial vs. Linear-Time Horn-SAT:** `decideHornSAT` uses direct `N`-round `T_P`
  iteration (`N * programSize H.prog + ∑ |g|` operations, i.e., `O(|P| · N)`), which is
  cleanly polynomial and mirrors the `T_P` fixed-point proof; Dowling–Gallier (1984) achieves
  `O(|P|)` linear time via unit-propagation occurrence lists.
* **Open Complexity Separations:** Embedding Horn-SAT into `Formula N` and juxtaposing with
  `PNP.GrandBarrierSynthesis` and `PNP.SelfReduciblePSPACE` illustrates the structural boundary
  between Horn-SAT (`P`), general `SAT` (`NP`), and `TQBF` (`PSPACE`); unrelativized `P ≠ NP`
  and `P ≠ PSPACE` remain open and are not claimed.
-/

set_option autoImplicit false

namespace PNP.LogicProgrammingVanEmdenKowalski76Atlas

open PNP.VEK76HerbrandAndImmediateCore
open PNP.VEK76FixedPointAndSLDCore
open PNP.VEK76DatalogPolyAndCompletenessTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (Finite Automata as Definite Horn Programs) -/

/-- First-order signature encoding a deterministic finite automaton over alphabet `α` and state
space `Q`: `none` is the empty word `[]` (arity `0`), `some a` is prepending symbol `a`
(arity `1`), and each state `q : Q` is a unary predicate `q(w)` meaning `w` is accepted from `q`. -/
def dfaSig (α Q : Type) : Signature where
  Func := Option α
  funcArity
    | none => 0
    | some _ => 1
  Pred := Q
  predArity _ := 1

/-- Encodes a word `w : List α` as a ground term in `GroundTerm (dfaSig α Q)`. -/
def dfaWordTerm {α Q : Type} : List α → GroundTerm (dfaSig α Q)
  | [] => .app none Fin.elim0
  | a :: w => .app (some a) (fun _ => dfaWordTerm w)

/-- Every ground term of `dfaSig α Q` encodes a unique word `w : List α`. -/
theorem groundTerm_dfaSig_eq_wordTerm {α Q : Type} (t : GroundTerm (dfaSig α Q)) :
    ∃ w : List α, t = dfaWordTerm w := by
  induction t with
  | app f args ih =>
    cases f with
    | none =>
      refine ⟨[], ?_⟩
      simp only [dfaWordTerm]
      congr 1
      funext i
      exact Fin.elim0 i
    | some a =>
      rcases ih (0 : Fin 1) with ⟨w, hw⟩
      refine ⟨a :: w, ?_⟩
      simp only [dfaWordTerm]
      congr 1
      funext i
      have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.2)
      rw [hi, hw]

/-- `dfaWordTerm` is injective. -/
theorem dfaWordTerm_injective {α Q : Type} : Function.Injective (dfaWordTerm (α := α) (Q := Q)) := by
  intro w₁ w₂
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  | cons a w₁ ih =>
    cases w₂ with
    | nil => intro h; cases h
    | cons b w₂ =>
      intro h
      injection h with hsym hargs
      cases hsym
      have htail : dfaWordTerm (Q := Q) w₁ = dfaWordTerm (Q := Q) w₂ :=
        congrFun hargs (0 : Fin 1)
      exact congrArg (List.cons a) (ih htail)

/-- Ground atom `q(w)` asserting that `w` is accepted from state `q`. -/
def dfaAtom {α Q : Type} (q : Q) (w : List α) : GroundAtom (dfaSig α Q) :=
  ⟨q, fun _ => dfaWordTerm w⟩

/-- Compiles a finite `DFA α Q` (given exhaustive state list `qs`, alphabet list `as`, and
decidable acceptance predicate `isAcc`) into a finite definite Horn logic program:
- `q([]) ←` for every accepting state `q`,
- `q(a :: W) ← (M.step q a)(W)` for every state `q` and symbol `a`. -/
def dfaToHorn {α Q : Type} (M : DFA α Q) (qs : List Q) (as : List α) (isAcc : Q → Bool) :
    LogicProgram (dfaSig α Q) Unit :=
  (qs.filter isAcc).map (fun q => ⟨⟨q, fun _ => .app none Fin.elim0⟩, []⟩) ++
  qs.flatMap fun q =>
    as.map fun a =>
      ⟨⟨q, fun _ => .app (some a) (fun _ => .var ())⟩,
       [⟨M.step q a, fun _ => .var ()⟩]⟩

/-- Completeness direction: every word accepted from `q` enters `T_P^[w.length + 1](∅)`. -/
theorem dfaToHorn_complete {α Q : Type} (M : DFA α Q) (qs : List Q) (as : List α)
    (isAcc : Q → Bool) (hqs : ∀ q, q ∈ qs) (has : ∀ a, a ∈ as)
    (hacc : ∀ q, isAcc q = true ↔ q ∈ M.accept) :
    ∀ (w : List α) (q : Q), M.evalFrom q w ∈ M.accept →
      dfaAtom q w ∈ tpIter (dfaToHorn M qs as isAcc) (w.length + 1)
  | [], q, hmem => by
    rw [List.length_nil, Nat.zero_add, tpIter_succ, mem_immediateConsequence_iff]
    have hqAcc : isAcc q = true := (hacc q).mpr (by simpa [DFA.evalFrom] using hmem)
    refine ⟨⟨dfaAtom q [], []⟩, ?_, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    refine ⟨⟨⟨q, fun _ => .app none Fin.elim0⟩, []⟩, ?_, fun _ => dfaWordTerm [], ?_⟩
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hqs q, hqAcc⟩, rfl⟩
    · simp only [DefiniteClause.subst, dfaAtom, Atom.subst, List.map_nil]
      congr 1
      congr 1
      funext i
      simp only [FOLTerm.subst, dfaWordTerm]
      congr 1
      funext j
      exact Fin.elim0 j
  | a :: w, q, hmem => by
    rw [List.length_cons, tpIter_succ, mem_immediateConsequence_iff]
    have hstepMem : M.evalFrom (M.step q a) w ∈ M.accept := by
      simpa [DFA.evalFrom_cons] using hmem
    have ih := dfaToHorn_complete M qs as isAcc hqs has hacc w (M.step q a) hstepMem
    refine ⟨⟨dfaAtom q (a :: w), [dfaAtom (M.step q a) w]⟩, ?_, rfl, ?_⟩
    · refine ⟨⟨⟨q, fun _ => .app (some a) (fun _ => .var ())⟩,
          [⟨M.step q a, fun _ => .var ()⟩]⟩, ?_, fun _ => dfaWordTerm w, ?_⟩
      · apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨q, hqs q, List.mem_map.mpr ⟨a, has a, rfl⟩⟩
      · simp only [DefiniteClause.subst, dfaAtom, Atom.subst, FOLTerm.subst, dfaWordTerm,
          List.map_cons, List.map_nil]
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact ih

/-- Soundness direction: `{ dfaAtom q w | M.evalFrom q w ∈ M.accept }` is a Herbrand model
of `dfaToHorn M qs as isAcc`. -/
theorem dfaToHorn_sound_model {α Q : Type} (M : DFA α Q) (qs : List Q) (as : List α)
    (isAcc : Q → Bool) (hacc : ∀ q, isAcc q = true ↔ q ∈ M.accept) :
    IsHerbrandModel (dfaToHorn M qs as isAcc)
      { A : GroundAtom (dfaSig α Q) | ∃ w : List α, A = dfaAtom A.pred w ∧
          M.evalFrom A.pred w ∈ M.accept } := by
  intro c hc θ hbody
  simp only [dfaToHorn, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at hc
  rcases hc with ⟨q, ⟨_, hqAcc⟩, rfl⟩ | ⟨q, _, a, _, rfl⟩
  · refine ⟨[], ?_, (hacc q).mp hqAcc⟩
    simp only [DefiniteClause.subst, Atom.subst, dfaAtom]
    congr 1
    funext i
    simp only [FOLTerm.subst, dfaWordTerm]
    congr 1
    funext j
    exact Fin.elim0 j
  · have hprem := hbody
      ((⟨M.step q a, fun _ => .var ()⟩ : Atom (dfaSig α Q) Unit).subst θ)
      (by simp [DefiniteClause.subst])
    rcases hprem with ⟨w, hwEq, hwAcc⟩
    have hθ : θ () = dfaWordTerm w :=
      congrArg (fun A : GroundAtom (dfaSig α Q) => A.args (0 : Fin 1)) hwEq
    refine ⟨a :: w, ?_, ?_⟩
    · simp only [DefiniteClause.subst, Atom.subst, dfaAtom, FOLTerm.subst, dfaWordTerm]
      congr 1
      funext i
      congr 1
      funext j
      exact hθ
    · simpa [DefiniteClause.subst, Atom.subst, DFA.evalFrom_cons] using hwAcc

/-- **Bridge 1A (General DFA–Horn Equivalence):**
For any finite `DFA α Q`, `w ∈ M.accepts` iff `dfaAtom M.start w ∈ leastHerbrandModel`
iff `SLDRefutes` refutes `[dfaAtom M.start w]`. -/
theorem dfa_accepts_iff_horn_semantics {α Q : Type} (M : DFA α Q) (qs : List Q) (as : List α)
    (isAcc : Q → Bool) (hqs : ∀ q, q ∈ qs) (has : ∀ a, a ∈ as)
    (hacc : ∀ q, isAcc q = true ↔ q ∈ M.accept) (w : List α) :
    (w ∈ M.accepts ↔ dfaAtom M.start w ∈ leastHerbrandModel (dfaToHorn M qs as isAcc)) ∧
    (dfaAtom M.start w ∈ leastHerbrandModel (dfaToHorn M qs as isAcc) ↔
      SLDRefutes (dfaToHorn M qs as isAcc) [dfaAtom M.start w]) := by
  have h1 : w ∈ M.accepts ↔ dfaAtom M.start w ∈ leastHerbrandModel (dfaToHorn M qs as isAcc) := by
    constructor
    · intro hw
      exact (mem_leastHerbrandModel_iff_exists_tpIter _ _).mpr
        ⟨w.length + 1, dfaToHorn_complete M qs as isAcc hqs has hacc w M.start hw⟩
    · intro hmem
      have hM := leastHerbrandModel_subset (dfaToHorn_sound_model M qs as isAcc hacc) hmem
      rcases hM with ⟨w', hwEq, hwAcc⟩
      have harg : dfaWordTerm (Q := Q) w = dfaWordTerm (Q := Q) w' :=
        congrArg (fun A : GroundAtom (dfaSig α Q) => A.args (0 : Fin 1)) hwEq
      cases dfaWordTerm_injective harg
      exact hwAcc
  exact ⟨h1, (vek76_sld_iff_least_herbrand_model _ _).symm⟩

/-- **Bridge 1B (`PNP.FiniteAutomata.compile` via Van Emden–Kowalski Horn Semantics):**
The compiled multi-word binary DFA `PNP.FiniteAutomata.compile words` accepts `input` iff
`decideWord words input = true` iff `dfaAtom (compile words).start input` belongs to the least
Herbrand model of its compiled definite Horn program iff SLD-resolution refutes it. -/
theorem compile_words_iff_horn_semantics (words : List (List Bool)) (input : List Bool) :
    let M := PNP.FiniteAutomata.compile words
    let P := dfaToHorn M (Finset.univ : Finset (PNP.FiniteAutomata.ListState words)).toList
      [false, true] (PNP.FiniteAutomata.acceptState words)
    (input ∈ words ↔ PNP.FiniteAutomata.decideWord words input = true) ∧
    (PNP.FiniteAutomata.decideWord words input = true ↔
      dfaAtom M.start input ∈ leastHerbrandModel P) ∧
    (dfaAtom M.start input ∈ leastHerbrandModel P ↔ SLDRefutes P [dfaAtom M.start input]) := by
  intro M P
  have hqs : ∀ q, q ∈ (Finset.univ : Finset (PNP.FiniteAutomata.ListState words)).toList :=
    fun q => Finset.mem_toList.mpr (Finset.mem_univ q)
  have has : ∀ a : Bool, a ∈ ([false, true] : List Bool) := by
    intro a; cases a <;> simp
  have hacc : ∀ q, PNP.FiniteAutomata.acceptState words q = true ↔ q ∈ M.accept :=
    PNP.FiniteAutomata.acceptState_iff words
  obtain ⟨hM, hSLD⟩ := dfa_accepts_iff_horn_semantics M _ _ _ hqs has hacc input
  have hdec : PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words :=
    PNP.FiniteAutomata.decideWord_iff words input
  have hcomp : input ∈ M.accepts ↔ input ∈ words :=
    PNP.FiniteAutomata.compile_accepts words input
  exact ⟨hdec.symm, hdec.trans (hcomp.symm.trans hM), hSLD⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` (Horn Arithmetic & `PrimrecPred`) -/

/-- **Bridge 2A (`PrimrecPred` for First-Order Horn Peano Addition):**
The 3-place ground entailment relation `add(x, y, z) ∈ M_{peanoAddProg}` is primitive recursive
(`PrimrecPred`), paralleling `ComputablePeanoProof.primrecPred_proof_peano`. -/
theorem primrecPred_peanoAdd_horn :
    PrimrecPred (fun p : ℕ × (ℕ × ℕ) => addAtom p.1 p.2.1 p.2.2 ∈ leastHerbrandModel peanoAddProg) := by
  have heq :
      (fun p : ℕ × (ℕ × ℕ) => addAtom p.1 p.2.1 p.2.2 ∈ leastHerbrandModel peanoAddProg) =
      (fun p : ℕ × (ℕ × ℕ) => p.1 + p.2.1 = p.2.2) := by
    funext ⟨x, y, z⟩
    exact propext (peanoAdd_mem_leastHerbrandModel_iff x y z)
  rw [heq]
  exact Primrec.eq.comp (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

/-- Decidable `ℕ`-indexed wrapper for finite-domain Horn entailment `decideHornEntails P`. -/
def hornEntailsNat {N : ℕ} (P : PropHornProg N) (n : ℕ) : Bool :=
  if h : n < N then decideHornEntails P ⟨n, h⟩ else false

/-- Every `Bool`-valued function vanishing above `N` is primitive recursive. -/
theorem primrec_of_eq_false_ge (f : ℕ → Bool) (N : ℕ) (hN : ∀ n ≥ N, f n = false) :
    Primrec f := by
  induction N generalizing f with
  | zero =>
    have hf : f = fun _ => false := by
      funext n
      exact hN n (Nat.zero_le n)
    rw [hf]
    exact Primrec.const false
  | succ k ih =>
    let g : ℕ → Bool := fun n => if n = k then false else f n
    have hg : Primrec g := ih g fun n hn => by
      by_cases hnk : n = k
      · simp [g, hnk]
      · simp only [g, hnk, ↓reduceIte]
        exact hN n (by omega)
    have hEq : f = fun n => if n = k then f k else g n := by
      funext n
      by_cases hnk : n = k
      · simp [hnk]
      · simp [g, hnk]
    rw [hEq]
    exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const k))
      (Primrec.const (f k)) hg

/-- **Bridge 2B (`PrimrecPred` for Finite-Domain Horn Entailment Alongside `Peano` Proofs):**
Every finite-domain propositional Horn program `P : PropHornProg N` defines a primitive-recursive
entailment predicate on `ℕ`, juxtaposed directly with `ComputablePeanoProof.primrecRel_proof_peano`
and `ComputablePeanoProof.primrecPred_badCode`. -/
theorem horn_entails_and_peano_proof_primrec {N : ℕ} (P : PropHornProg N) :
    PrimrecPred (fun n : ℕ => ∃ h : n < N,
      propAtomOf ⟨n, h⟩ ∈ leastHerbrandModel (propToLogicProg P)) ∧
    PrimrecPred (fun p : ℕ × (ℕ × ℕ) =>
      addAtom p.1 p.2.1 p.2.2 ∈ leastHerbrandModel peanoAddProg) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := ℕ)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode := by
  refine ⟨?_, primrecPred_peanoAdd_horn,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩
  have hprim : Primrec (hornEntailsNat P) :=
    primrec_of_eq_false_ge (hornEntailsNat P) N fun n hn => by
      simp [hornEntailsNat, Nat.not_lt.mpr hn]
  have hiff : ∀ n, hornEntailsNat P n = true ↔
      ∃ h : n < N, propAtomOf ⟨n, h⟩ ∈ leastHerbrandModel (propToLogicProg P) := by
    intro n
    unfold hornEntailsNat
    split_ifs with h
    · rw [decideHornEntails_iff_leastHerbrandModel]
      exact ⟨fun hm => ⟨h, hm⟩, fun ⟨_, hm⟩ => hm⟩
    · simp only [false_iff]
      rintro ⟨hlt, _⟩
      exact h hlt
  classical
  refine ⟨inferInstance, hprim.of_eq fun n => ?_⟩
  cases hv : hornEntailsNat P n with
  | true => exact (decide_eq_true ((hiff n).mp hv)).symm
  | false =>
    have hnot : ¬ (∃ h : n < N, propAtomOf ⟨n, h⟩ ∈ leastHerbrandModel (propToLogicProg P)) := by
      intro hp
      have ht := (hiff n).mpr hp
      rw [hv] at ht
      exact Bool.noConfusion ht
    exact (decide_eq_false hnot).symm

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`MCVP`, `cvpATM`, and `ATM` Fixed Points) -/

/-- Predicate asserting that a `CKSAPTimeEqPSPACETheorem.Gate` circuit is monotone (contains no
`.not` gates). -/
def IsMonotoneGateList (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate) : Prop :=
  ∀ g ∈ gs, ∀ i : ℕ, g ≠ .not i

/-- Compiles a `List CKSAPTimeEqPSPACETheorem.Gate` into a `MonotoneCircuit gs.length`
(any `.not` or out-of-range child maps to `.constFalse`, which never occurs for well-formed
monotone gate lists). -/
def cksCircuitToMonotone (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate) :
    MonotoneCircuit gs.length where
  gate g :=
    match gs[g.1] with
    | .input false => .constFalse
    | .input true => .constTrue
    | .not _ => .constFalse
    | .and i j =>
      if hi : i < gs.length then
        if hj : j < gs.length then .andGate ⟨i, hi⟩ ⟨j, hj⟩ else .constFalse
      else .constFalse
    | .or i j =>
      if hi : i < gs.length then
        if hj : j < gs.length then .orGate ⟨i, hi⟩ ⟨j, hj⟩ else .constFalse
      else .constFalse

/-- Well-formedness of a monotone `CKSAPTimeEqPSPACETheorem.Gate` list transfers to
`cksCircuitToMonotone gs`. -/
theorem cksCircuitToMonotone_wellFormed (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate)
    (hwf : PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs) :
    (cksCircuitToMonotone gs).WellFormed := by
  intro g
  have hwg := hwf g.1 g.2
  simp only [cksCircuitToMonotone]
  cases hg : gs[g.1] with
  | input b =>
    cases b <;> simp
  | not i =>
    simp
  | and i j =>
    rw [hg] at hwg
    have hi : i < gs.length := Nat.lt_trans hwg.1 g.2
    have hj : j < gs.length := Nat.lt_trans hwg.2 g.2
    simp [hi, hj, hwg.1, hwg.2]
  | or i j =>
    rw [hg] at hwg
    have hi : i < gs.length := Nat.lt_trans hwg.1 g.2
    have hj : j < gs.length := Nat.lt_trans hwg.2 g.2
    simp [hi, hj, hwg.1, hwg.2]

/-- On every well-formed monotone `Gate` list, `cksCircuitToMonotone gs` evaluates identically
to `PNP.CKSAPTimeEqPSPACETheorem.cval gs`. -/
theorem cksCircuitToMonotone_eval_eq_cval (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate)
    (hwf : PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs) (hmono : IsMonotoneGateList gs) :
    ∀ (g : Fin gs.length),
      (cksCircuitToMonotone gs).eval g = PNP.CKSAPTimeEqPSPACETheorem.cval gs g.1 := by
  intro ⟨g, hg⟩
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    have hwfM := cksCircuitToMonotone_wellFormed gs hwf
    rw [MonotoneCircuit.eval_eq hwfM ⟨g, hg⟩, PNP.CKSAPTimeEqPSPACETheorem.cval]
    have hget : gs[g]? = some gs[g] := List.getElem?_eq_getElem hg
    have hwg := hwf g hg
    have hmg := hmono gs[g] (List.getElem_mem hg)
    rw [hget]
    cases hgate : gs[g] with
    | input b =>
      have hMg : (cksCircuitToMonotone gs).gate ⟨g, hg⟩ =
          if b then .constTrue else .constFalse := by
        simp [cksCircuitToMonotone, hgate]; cases b <;> rfl
      rw [hMg]
      cases b <;> rfl
    | not i =>
      exact False.elim (hmg i hgate)
    | and i j =>
      rw [hgate] at hwg
      have hi : i < gs.length := Nat.lt_trans hwg.1 hg
      have hj : j < gs.length := Nat.lt_trans hwg.2 hg
      have hMg : (cksCircuitToMonotone gs).gate ⟨g, hg⟩ = .andGate ⟨i, hi⟩ ⟨j, hj⟩ := by
        simp [cksCircuitToMonotone, hgate, hi, hj]
      rw [hMg]
      simp only [hwg.1, hwg.2, ↓reduceDIte]
      rw [ih i hwg.1 hi, ih j hwg.2 hj]
    | or i j =>
      rw [hgate] at hwg
      have hi : i < gs.length := Nat.lt_trans hwg.1 hg
      have hj : j < gs.length := Nat.lt_trans hwg.2 hg
      have hMg : (cksCircuitToMonotone gs).gate ⟨g, hg⟩ = .orGate ⟨i, hi⟩ ⟨j, hj⟩ := by
        simp [cksCircuitToMonotone, hgate, hi, hj]
      rw [hMg]
      simp only [hwg.1, hwg.2, ↓reduceDIte]
      rw [ih i hwg.1 hi, ih j hwg.2 hj]

/-- **Bridge 3A (Monotone CVP ↔ `ALOGSPACE` `cvpATM` ↔ Propositional Horn `T_P` ↔ SLD):**
For every well-formed monotone `CKSAPTimeEqPSPACETheorem.Gate` list `gs`, wire `g < gs.length`,
and depth `t ≥ g + 1`, circuit value `cval gs g = true`, alternating log-space acceptance
`(cvpATM gs).eval t (g, true) = true`, Horn fixed-point entailment `decideHornEntails`,
and ground `SLDRefutes` are all equivalent. -/
theorem cks_monotone_cvp_horn_sld_equiv (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate)
    (hwf : PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs) (hmono : IsMonotoneGateList gs)
    (g : ℕ) (hg : g < gs.length) (t : ℕ) (ht : g + 1 ≤ t) :
    let P := mcvpToHorn (cksCircuitToMonotone gs)
    (PNP.CKSAPTimeEqPSPACETheorem.cval gs g = true ↔
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, true) = true) ∧
    ((PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, true) = true ↔
      decideHornEntails P ⟨g, hg⟩ = true) ∧
    (decideHornEntails P ⟨g, hg⟩ = true ↔
      SLDRefutes (propToLogicProg P) [propAtomOf ⟨g, hg⟩]) := by
  intro P
  have hcvp := PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval gs hwf g hg t ht true
  have hval : (cksCircuitToMonotone gs).eval ⟨g, hg⟩ =
      PNP.CKSAPTimeEqPSPACETheorem.cval gs g :=
    cksCircuitToMonotone_eval_eq_cval gs hwf hmono ⟨g, hg⟩
  have hhorn := mcvp_reduces_to_horn_entails (cksCircuitToMonotone gs)
    (cksCircuitToMonotone_wellFormed gs hwf) ⟨g, hg⟩
  refine ⟨?_, ?_, decideHornEntails_iff_sldRefutes P ⟨g, hg⟩⟩
  · rw [hcvp]
    simp
  · rw [hcvp, ← hval, hhorn]
    simp [P]

/-- Horn clauses generated for one configuration `c` of a finite alternating machine
`M : ATM (Fin N)`:
- `.acc` yields unit fact `c ←`,
- `.rej` yields no clauses,
- `.exist` yields one clause `c ← [d]` per successor `d ∈ M.next c`,
- `.univ` yields one conjunctive clause `c ← M.next c`. -/
def atmStateClauses {N : ℕ} (M : PNP.CKSAlternatingTMCore.ATM (Fin N)) (c : Fin N) :
    PropHornProg N :=
  match M.mode c with
  | .acc => [⟨c, []⟩]
  | .rej => []
  | .exist => (M.next c).map fun d => ⟨c, [d]⟩
  | .univ => [⟨c, M.next c⟩]

/-- Compiles any finite configuration-graph alternating machine `M : ATM (Fin N)` directly into
a propositional definite Horn program `PropHornProg N`. -/
def atmToHorn {N : ℕ} (M : PNP.CKSAlternatingTMCore.ATM (Fin N)) : PropHornProg N :=
  (List.finRange N).flatMap (atmStateClauses M)

/-- Membership characterization for clauses in `atmToHorn M`. -/
theorem mem_atmToHorn_iff {N : ℕ} (M : PNP.CKSAlternatingTMCore.ATM (Fin N))
    (cl : PropHornClause N) :
    cl ∈ atmToHorn M ↔ ∃ c : Fin N, cl ∈ atmStateClauses M c := by
  simp [atmToHorn, List.mem_flatMap, List.mem_finRange]

/-- **Bridge 3B (`ALOGSPACE` / Finite Alternating Game Acceptance IS Van Emden–Kowalski `T_P`):**
For every finite alternating machine `M : ATM (Fin N)` and configuration `c : Fin N`,
alternating acceptance `M.Accepts c`, CKS bottom-up game-graph fixed-point membership
`c ∈ labels M Finset.univ N`, propositional Horn `decideHornEntails (atmToHorn M) c = true`,
and ground `SLDRefutes` are all equivalent. -/
theorem atm_accepts_iff_horn_fixpoint {N : ℕ} (M : PNP.CKSAlternatingTMCore.ATM (Fin N))
    (c : Fin N) :
    (M.Accepts c ↔ c ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels M Finset.univ N) ∧
    (c ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels M Finset.univ N ↔
      decideHornEntails (atmToHorn M) c = true) ∧
    (decideHornEntails (atmToHorn M) c = true ↔
      SLDRefutes (propToLogicProg (atmToHorn M)) [propAtomOf c]) := by
  have hrestrict : PNP.CKSAlternatingTimeVsSpaceCore.restrictSet M Finset.univ = M := by
    cases M with
    | mk mode next =>
      simp [PNP.CKSAlternatingTimeVsSpaceCore.restrictSet]
  have hlabels : M.Accepts c ↔ c ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels M Finset.univ N := by
    have h := PNP.CKSAlternatingTimeVsSpaceCore.accepts_iff_mem_fixpoint M Finset.univ c
    rw [hrestrict] at h
    simpa using h
  have hhorn : M.Accepts c ↔ propAtomOf c ∈ leastHerbrandModel (propToLogicProg (atmToHorn M)) := by
    clear hlabels
    constructor
    · intro hacc
      induction hacc with
      | @acc x hmx =>
        have hcl : (⟨x, []⟩ : PropHornClause N) ∈ atmToHorn M :=
          (mem_atmToHorn_iff M _).mpr ⟨x, by simp [atmStateClauses, hmx]⟩
        exact (isHerbrandModel_iff_groundInstances _ _).mp
          (isHerbrandModel_leastHerbrandModel _)
          ⟨propAtomOf x, []⟩
          ((mem_groundInstances_propToLogicProg _ _).mpr ⟨⟨x, []⟩, hcl, rfl⟩)
          (fun _ h => False.elim (List.not_mem_nil h))
      | @exist x d hmx hd _ ih =>
        have hcl : (⟨x, [d]⟩ : PropHornClause N) ∈ atmToHorn M :=
          (mem_atmToHorn_iff M _).mpr ⟨x, by simp [atmStateClauses, hmx, hd]⟩
        refine (isHerbrandModel_iff_groundInstances _ _).mp
          (isHerbrandModel_leastHerbrandModel _)
          ⟨propAtomOf x, [propAtomOf d]⟩
          ((mem_groundInstances_propToLogicProg _ _).mpr ⟨⟨x, [d]⟩, hcl, rfl⟩) ?_
        intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact ih
      | @univ x hmx _ ih =>
        have hcl : (⟨x, M.next x⟩ : PropHornClause N) ∈ atmToHorn M :=
          (mem_atmToHorn_iff M _).mpr ⟨x, by simp [atmStateClauses, hmx]⟩
        refine (isHerbrandModel_iff_groundInstances _ _).mp
          (isHerbrandModel_leastHerbrandModel _)
          ⟨propAtomOf x, (M.next x).map propAtomOf⟩
          ((mem_groundInstances_propToLogicProg _ _).mpr ⟨⟨x, M.next x⟩, hcl, rfl⟩) ?_
        intro b hb
        rcases List.mem_map.mp hb with ⟨d, hd, rfl⟩
        exact ih d hd
    · intro hmem
      have hmodel : IsHerbrandModel (propToLogicProg (atmToHorn M))
          { A : GroundAtom (propSig N) | M.Accepts A.pred } := by
        rw [isHerbrandModel_iff_groundInstances]
        intro gc hgc hbody
        rcases (mem_groundInstances_propToLogicProg (atmToHorn M) gc).mp hgc with ⟨cl, hcl, rfl⟩
        rcases (mem_atmToHorn_iff M cl).mp hcl with ⟨x, hx⟩
        cases hmx : M.mode x with
        | acc =>
          simp only [atmStateClauses, hmx, List.mem_singleton] at hx
          subst hx
          exact .acc hmx
        | rej =>
          simp only [atmStateClauses, hmx, List.not_mem_nil] at hx
        | exist =>
          simp only [atmStateClauses, hmx, List.mem_map] at hx
          rcases hx with ⟨d, hd, rfl⟩
          exact .exist hmx hd (hbody (propAtomOf d) (by simp))
        | univ =>
          simp only [atmStateClauses, hmx, List.mem_singleton] at hx
          subst hx
          exact .univ hmx fun d hd => hbody (propAtomOf d) (List.mem_map_of_mem hd)
      exact leastHerbrandModel_subset hmodel hmem
  refine ⟨hlabels, ?_, decideHornEntails_iff_sldRefutes (atmToHorn M) c⟩
  rw [← hlabels, hhorn, ← decideHornEntails_iff_leastHerbrandModel]

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` (Horn-SAT as All-`∃` QBF vs. `TQBF`) -/

/-- Conjunction of a list of propositional formulas `PNP.FiniteSearch.Formula N` (empty list
evaluates to tautology `¬⊥`). -/
def listConj {N : ℕ} : List (PNP.FiniteSearch.Formula N) → PNP.FiniteSearch.Formula N
  | [] => .neg .falsum
  | f :: fs => .conj f (listConj fs)

/-- Evaluation lemma for `listConj`. -/
theorem eval_listConj {N : ℕ} (fs : List (PNP.FiniteSearch.Formula N))
    (v : PNP.FiniteSearch.Assignment N) :
    (listConj fs).eval v = true ↔ ∀ f ∈ fs, f.eval v = true := by
  induction fs with
  | nil =>
    simp [listConj, PNP.FiniteSearch.Formula.eval]
  | cons f fs ih =>
    simp only [listConj, PNP.FiniteSearch.Formula.eval, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨hf, hfs⟩ g (rfl | hg)
      · exact hf
      · exact hfs g hg
    · intro hall
      exact ⟨hall f (Or.inl rfl), fun g hg => hall g (Or.inr hg)⟩

/-- Encodes a definite Horn clause `head ← body` as the propositional formula
`¬((⋀ b ∈ body, b) ∧ ¬head)`. -/
def hornClauseToFormula {N : ℕ} (c : PropHornClause N) : PNP.FiniteSearch.Formula N :=
  .neg (.conj (listConj (c.body.map .var)) (.neg (.var c.head)))

/-- Encodes a negative goal clause `← g₁, ..., g_m` as `¬(⋀ a ∈ g, a)`. -/
def hornGoalToFormula {N : ℕ} (g : List (Fin N)) : PNP.FiniteSearch.Formula N :=
  .neg (listConj (g.map .var))

/-- Compiles a `PropHornFormula N` into a propositional `PNP.FiniteSearch.Formula N`. -/
def hornToFormula {N : ℕ} (H : PropHornFormula N) : PNP.FiniteSearch.Formula N :=
  .conj (listConj (H.prog.map hornClauseToFormula)) (listConj (H.goals.map hornGoalToFormula))

/-- Exact pointwise semantic agreement between `hornToFormula H` and `HornSatisfies`. -/
theorem eval_hornToFormula_iff {N : ℕ} (H : PropHornFormula N)
    (v : PNP.FiniteSearch.Assignment N) :
    (hornToFormula H).eval v = true ↔ HornSatisfies v H := by
  simp only [hornToFormula, PNP.FiniteSearch.Formula.eval, Bool.and_eq_true, eval_listConj,
    HornSatisfies]
  constructor
  · rintro ⟨hprog, hgoals⟩
    refine ⟨?_, ?_⟩
    · intro c hc hbody
      have hcl := hprog (hornClauseToFormula c) (List.mem_map_of_mem hc)
      simp only [hornClauseToFormula, PNP.FiniteSearch.Formula.eval, Bool.not_eq_true',
        Bool.and_eq_false_iff, Bool.not_eq_false'] at hcl
      rcases hcl with hfalse | hhead
      · have htrue : (listConj (c.body.map .var)).eval v = true := by
          rw [eval_listConj]
          intro f hf
          rcases List.mem_map.mp hf with ⟨b, hb, rfl⟩
          exact hbody b hb
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      · exact hhead
    · intro g hg
      have hgl := hgoals (hornGoalToFormula g) (List.mem_map_of_mem hg)
      simp only [hornGoalToFormula, PNP.FiniteSearch.Formula.eval, Bool.not_eq_true'] at hgl
      by_contra hall
      push Not at hall
      have htrue : (listConj (g.map .var)).eval v = true := by
        rw [eval_listConj]
        intro f hf
        rcases List.mem_map.mp hf with ⟨a, ha, rfl⟩
        cases hva : v a with
        | true => exact hva
        | false => exact False.elim (hall a ha hva)
      rw [htrue] at hgl
      exact Bool.noConfusion hgl
  · rintro ⟨hprog, hgoals⟩
    refine ⟨?_, ?_⟩
    · intro f hf
      rcases List.mem_map.mp hf with ⟨c, hc, rfl⟩
      simp only [hornClauseToFormula, PNP.FiniteSearch.Formula.eval, Bool.not_eq_true',
        Bool.and_eq_false_iff, Bool.not_eq_false']
      by_cases hbody : (listConj (c.body.map .var)).eval v = true
      · right
        apply hprog c hc
        intro b hb
        exact (eval_listConj _ v).mp hbody (.var b) (List.mem_map_of_mem hb)
      · left
        exact Bool.eq_false_iff.mpr hbody
    · intro f hf
      rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
      simp only [hornGoalToFormula, PNP.FiniteSearch.Formula.eval, Bool.not_eq_true']
      rcases hgoals g hg with ⟨a, ha, hva⟩
      apply Bool.eq_false_iff.mpr
      intro htrue
      have hta : v a = true := (eval_listConj _ v).mp htrue (.var a) (List.mem_map_of_mem ha)
      rw [hva] at hta
      exact Bool.noConfusion hta

/-- Evaluating `SelfReduciblePSPACE.evalQBF` with `N` existential quantifiers equals
`PNP.FiniteSearch.sat`. -/
theorem evalQBF_replicate_true_eq_sat :
    ∀ (N : ℕ) (f : PNP.FiniteSearch.Formula (List.replicate N true).length),
      PNP.SelfReduciblePSPACE.evalQBF (List.replicate N true) f = PNP.FiniteSearch.sat f
  | 0, f => rfl
  | N + 1, f => by
    simp only [List.replicate_succ, PNP.SelfReduciblePSPACE.evalQBF, PNP.FiniteSearch.sat,
      evalQBF_replicate_true_eq_sat N]

/-- **Bridge 4 (Horn-SAT as Polynomial-Time All-`∃` QBF vs. `SelfReduciblePSPACE` `TQBF`):**
For every propositional Horn formula `H : PropHornFormula N`, our `O(|P| · N)` decider
`decideHornSAT H` agrees identically with both `PNP.FiniteSearch.sat (hornToFormula H)` and
all-existential `SelfReduciblePSPACE.evalQBF`, contrasted alongside `SelfReduciblePSPACE`'s
QBF Bellman game test and `bstarQBF` collapsing oracle. -/
theorem hornSAT_qbf_bridge {N : ℕ} (H : PropHornFormula N) :
    decideHornSAT H = PNP.FiniteSearch.sat (hornToFormula H) ∧
    decideHornSAT H = PNP.SelfReduciblePSPACE.evalQBF (List.replicate N true)
      (cast (congrArg PNP.FiniteSearch.Formula (List.length_replicate (n := N) (a := true)).symm)
        (hornToFormula H)) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF := by
  have hsat : decideHornSAT H = PNP.FiniteSearch.sat (hornToFormula H) := by
    apply Bool.eq_iff_iff.mpr
    rw [decideHornSAT_iff_satisfiable, PNP.FiniteSearch.sat_iff_satisfiable]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, (eval_hornToFormula_iff H v).mpr hv⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, (eval_hornToFormula_iff H v).mp hv⟩
  have hqbf : PNP.SelfReduciblePSPACE.evalQBF (List.replicate N true)
      (cast (congrArg PNP.FiniteSearch.Formula (List.length_replicate (n := N) (a := true)).symm)
        (hornToFormula H)) = PNP.FiniteSearch.sat (hornToFormula H) := by
    rw [evalQBF_replicate_true_eq_sat N]
    have hcast : ∀ {n m : ℕ} (h : n = m) (g : PNP.FiniteSearch.Formula n),
        PNP.FiniteSearch.sat (cast (congrArg PNP.FiniteSearch.Formula h) g) =
          PNP.FiniteSearch.sat g := by
      rintro n _ rfl g
      rfl
    exact hcast (List.length_replicate (n := N) (a := true)).symm (hornToFormula H)
  exact ⟨hsat, hsat.trans hqbf.symm,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` (Horn-SAT in `P` vs. General `SAT`) -/

/-- **Bridge 5 (Horn-SAT Tractability Boundary vs. General `SAT` & `GrandBarrierSynthesis`):**
Contrasts:
1. Every propositional Horn CNF formula `H` is decided in `hornSATSteps H` polynomial steps by
   `decideHornSAT H = PNP.FiniteSearch.sat (hornToFormula H)` via `T_P` convergence in `≤ N`
   iterations (and `MCVP` reduces linearly to Horn-UNSAT, placing Horn-SAT at the `P`-complete
   boundary);
2. Adding a single non-Horn positive disjunction `p ∨ q` destroys the Model Intersection
   Property (`nonHorn_no_least_herbrand_model`);
3. For general `SAT` (`SATCertificate.satWord`), the 7-way `¬InP satWord` equivalence and
   unconditional constructive separations of `PNP.GrandBarrierSynthesis` hold while unrelativized
   `InP satWord` remains open. -/
theorem horn_vs_general_sat_barrier_bridge :
    (∀ {N : ℕ} (H : PropHornFormula N),
      decideHornSAT H = PNP.FiniteSearch.sat (hornToFormula H) ∧
      (hornIterWithSteps H.prog N).2 = N * programSize H.prog) ∧
    (∀ {N : ℕ} (C : MonotoneCircuit N), C.WellFormed →
      (mcvpToHorn C).length ≤ 2 * N ∧
      ∀ g : Fin N, C.eval g = true ↔ decideHornSAT ⟨mcvpToHorn C, [[g]]⟩ = false) ∧
    (IsDisjModel disjPQ ({(0 : Fin 2)} : Set (Fin 2)) ∧
      IsDisjModel disjPQ ({(1 : Fin 2)} : Set (Fin 2)) ∧
      ¬ IsDisjModel disjPQ (({(0 : Fin 2)} : Set (Fin 2)) ∩ {(1 : Fin 2)}) ∧
      ¬ ∃ M : Set (Fin 2), IsDisjModel disjPQ M ∧ ∀ I, IsDisjModel disjPQ I → M ⊆ I) ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang := by
  refine ⟨?_, ?_, nonHorn_no_least_herbrand_model,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩
  · intro N H
    exact ⟨(hornSAT_qbf_bridge H).1, by rw [hornIterWithSteps_eq]⟩
  · intro N C hwf
    exact ⟨mcvpToHorn_length_le C, fun g => mcvp_reduces_to_horn_unsat C hwf g⟩

/-! ## Section 6: Grand Capstone Atlas (`vek76_grand_atlas`) -/

/-- **Grand Capstone Atlas (`vek76_grand_atlas`, Van Emden & Kowalski 1976):**
Unites all core semantic theorems, finite-domain complexity theorems, sharpness counterexamples,
and five live cross-module bridges in a single kernel-verified statement:
1. Model Intersection Property (`vek76_herbrand_model_intersection`) and `ω`-continuity of `T_P`
   (`immediateConsequence_omega_continuous`);
2. Four-way semantic equivalence (`M_P = lfp(T_P) = T_P ↑ ω = { A | P ⊨_H A } = { A | P ⊨_FOL A }`)
   and exact SLD soundness, completeness, and refutation completeness;
3. Finite-domain Datalog convergence in `≤ N` rounds (`datalog_lfp_converges_le_N`),
   polynomial-time `decideHornSAT`, and `MCVP` linear reduction (`mcvp_reduces_to_horn_entails`);
4. Sharpness witnesses (`p ∨ q` non-Horn disjunction and `p ← ¬p` non-monotone negation) and
   exact first-order Peano addition (`add(x, y, z) ∈ M_P ↔ x + y = z`);
5. All five cross-module bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, `GrandBarrierSynthesis`). -/
theorem vek76_grand_atlas :
    -- (1) Model Intersection Property & ω-continuity of T_P:
    (∀ {σ : Signature} {V : Type} (P : LogicProgram σ V) (ℱ : Set (HerbrandInterp σ)),
      (∀ I ∈ ℱ, IsHerbrandModel P I) → IsHerbrandModel P (⋂₀ ℱ)) ∧
    (∀ {σ : Signature} {V : Type} (P : LogicProgram σ V) {I : ℕ → HerbrandInterp σ},
      Monotone I →
      immediateConsequence P (⋃ n : ℕ, I n) = ⋃ n : ℕ, immediateConsequence P (I n)) ∧
    -- (2) Flagship Theorems 1 & 2: 4-way semantic identity + SLD soundness & completeness:
    (∀ {σ : Signature} {V : Type} (P : LogicProgram σ V),
      leastHerbrandModel P = lfpTP P ∧
      lfpTP P = tpOmega P ∧
      tpOmega P = { A : GroundAtom σ | HerbrandEntails P A } ∧
      { A : GroundAtom σ | HerbrandEntails P A } = { A : GroundAtom σ | FOLEntails P A }) ∧
    (∀ {σ : Signature} {V : Type} (P : LogicProgram σ V) (A : GroundAtom σ),
      SLDRefutes P [A] ↔ A ∈ leastHerbrandModel P) ∧
    (∀ {σ : Signature} {V : Type} (P : LogicProgram σ V) (G : List (GroundAtom σ)),
      FOLUnsatWithGoal P G ↔ SLDRefutes P G) ∧
    -- (3) Flagship Theorem 3: ≤ N Datalog convergence, Horn-SAT, & MCVP P-completeness bridge:
    (∀ {N : ℕ} (P : PropHornProg N), tpStep P (tpStepIter P N) = tpStepIter P N) ∧
    (∀ {N : ℕ} (H : PropHornFormula N), decideHornSAT H = true ↔ HornSatisfiable H) ∧
    (∀ {N : ℕ} (C : MonotoneCircuit N), C.WellFormed →
      ∀ g : Fin N, C.eval g = decideHornEntails (mcvpToHorn C) g) ∧
    -- (4) Sharpness & First-Order Peano Addition:
    (¬ ∃ M : Set (Fin 2), IsDisjModel disjPQ M ∧ ∀ I, IsDisjModel disjPQ I → M ⊆ I) ∧
    (¬ Monotone (normalTP negSelfProg) ∧ ¬ ∃ I : Set (Fin 1), normalTP negSelfProg I = I) ∧
    (∀ x y z : ℕ, addAtom x y z ∈ leastHerbrandModel peanoAddProg ↔ x + y = z) ∧
    -- (5) Five Live Cross-Module Bridges:
    (∀ (words : List (List Bool)) (input : List Bool),
      let M := PNP.FiniteAutomata.compile words
      let P := dfaToHorn M (Finset.univ : Finset (PNP.FiniteAutomata.ListState words)).toList
        [false, true] (PNP.FiniteAutomata.acceptState words)
      input ∈ words ↔ SLDRefutes P [dfaAtom M.start input]) ∧
    PrimrecPred (fun p : ℕ × (ℕ × ℕ) =>
      addAtom p.1 p.2.1 p.2.2 ∈ leastHerbrandModel peanoAddProg) ∧
    (∀ {N : ℕ} (M : PNP.CKSAlternatingTMCore.ATM (Fin N)) (c : Fin N),
      M.Accepts c ↔ decideHornEntails (atmToHorn M) c = true) ∧
    (∀ {N : ℕ} (H : PropHornFormula N),
      decideHornSAT H = PNP.FiniteSearch.sat (hornToFormula H)) ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) := by
  refine ⟨fun P ℱ hℱ => vek76_herbrand_model_intersection P ℱ hℱ,
    fun P _ hI => immediateConsequence_omega_continuous P hI,
    fun P => vek76_three_way_semantics_equiv P,
    fun P A => vek76_sld_iff_least_herbrand_model P A,
    fun P G => folUnsatWithGoal_iff_sldRefutes P G,
    fun P => datalog_lfp_converges_le_N P,
    fun H => decideHornSAT_iff_satisfiable H,
    fun C hwf g => mcvp_reduces_to_horn_entails C hwf g,
    nonHorn_no_least_herbrand_model.2.2.2,
    ⟨negSelf_tp_not_monotone.2.2, negSelf_no_fixed_point⟩,
    peanoAdd_mem_leastHerbrandModel_iff,
    fun words input => ?_,
    primrecPred_peanoAdd_horn,
    fun M c => (atm_accepts_iff_horn_fixpoint M c).1.trans (atm_accepts_iff_horn_fixpoint M c).2.1,
    fun H => (hornSAT_qbf_bridge H).1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩
  obtain ⟨h1, h2, h3⟩ := compile_words_iff_horn_semantics words input
  exact h1.trans (h2.trans h3)

end PNP.LogicProgrammingVanEmdenKowalski76Atlas

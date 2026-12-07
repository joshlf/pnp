/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ko83SelfReducibilityCore
import PNP.Ko83WeakPSelectiveAndAdviceCore
import PNP.Ko83SelfRedCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Self-Reducibility & Weak P-Selectivity Atlas (Ker-I Ko 1983)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Ker-I Ko,
*"On self-reducibility and weak P-selectivity"*, *Journal of Computer and System Sciences*
**26**(2):209–221 (April 1983), `doi:10.1016/0022-0000(83)90013-2`, together with five genuine
structural bridges to live public automata, computability, alternation, self-reducibility, and
barrier-synthesis modules:

1. **Self-Reducibility Taxonomy & Bounded-Depth Evaluation (`PNP.Ko83SelfReducibilityCore`):**
   - Meyer–Paterson / Ko polynomial-depth well-founded orders (`PolyDepthOrder`, `lengthOrder`),
     length-lexicographic word order (`wordLt`, `wordLt_wf`, `wordLt_exp_chain`), concrete adaptive
     query trees (`QueryTree`), full taxonomy (`IsDisjSelfRed`, `IsConjSelfRed`, `IsTuringSelfRed`,
     `IsWordDecSelfRed`), inclusion/duality hierarchy (`disj_compl_iff_conj`, `disj_to_turing`,
     `conj_to_turing`, `turingSelfRed_compl`, `lengthTuring_to_wordDec`), concrete instantiations
     (`sat_isDisjSelfRed`, `unsat_isConjSelfRed`, `taut_isConjSelfRed`, `qbf_isTuringSelfRed`),
     and stack-bounded recursive evaluation (`turingSelfRed_in_boundedDepthEval`).
2. **Tournament Dominating Sets, Weak P-Selectivity & `P-Sel ⊆ P/poly`
   (`PNP.Ko83WeakPSelectiveAndAdviceCore`):**
   - Edge double-counting (`tournament_double_count`), high-out-degree vertex existence
     (`tournament_exists_high_outdegree`), constructive kernel-reducible greedy extraction
     (`extractDom`, `tournament_dominating_set_log_bound`), **Flagship Theorem 1**
     (`ko83_tournament_advice_lemma`, `ko83_pSel_in_Ppoly`, `ko83_pSel_compl_advice`), total
     preorders & binary-search linearization (`ko83_preorder_binary_search_advice`,
     `preorderIntervals_in_Ppoly`), and weak P-selectivity (`IsWeakPSelective`,
     `isPSelective_imp_isWeakPSelective`, `sparse_isWeakPSelective`, `weakPSelective_in_Ppoly`).
3. **Self-Reducible Collapses & Sharpness Witnesses (`PNP.Ko83SelfRedCollapseAndSharpnessTheorem`):**
   - **Flagship Theorem 2a (`ko83_disjSelfRed_pSel_in_P`, `ko83_conjSelfRed_pSel_in_P`):**
     single-survivor polynomial pruning for arbitrary non-transitive P-selectors.
   - **Flagship Theorem 2b (`selfRedAdviceCheck_iff_correct`, `ko83_turingSelfRed_in_Ppoly_sigma2`,
     `ko83_turingSelfRed_in_Ppoly_pi2`):** concrete `Σ₂^P ∩ Π₂^P` self-checkable advice collapses
     for every length-nonincreasing Turing self-reducible language (instantiated on both `SAT` and
     `PSPACE`-complete `TQBF`).
   - **Flagship Theorem 3 (`condorcet_nontransitive_sharpness`, `ko83_tournament_n7_n8_decide`,
     `sat3_pruning_trace_decide`):** Condorcet 3-cycle 1-vs-2 dominator sharpness, Paley `QR₇`
     (`N = 7`, tight domination number `3 = ⌈log₂ 8⌉`) and `N = 8` tournament extractions, and the
     3-variable `SAT` selector-pruning trace.
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles finite-word languages into DFAs that are
     trivially disjunctively self-reducible and P-selective, and compiles the Condorcet 3-cycle
     language `[cw0, cw1, cw2]` and its 2-element dominating advice `[cw0, cw1]` into concrete DFAs
     contrasted with the non-transitive selector `condorcetSel`.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with effective tournament extraction,
     disjunctive selector pruning, and downward advice self-checking.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Direct Turing Self-Reducibility ↔ CKS `ATM` &
     `dfsEval` Compilation):** Compiles ANY length-nonincreasing `TuringSelfRedWitness L` into an
     explicit CKS alternating machine `tsrATM w : ATM TSRConfig` and proves exact evaluation and
     space-bounded path-replay `dfsEval` equivalence (`tsrATM_eval_eq`, `tsrATM_dfsEval_eq`) at
     polynomial depth `2 * (depthBound + 1) * queryDepthBound`, paired with `qbfATM_eval` and
     `qbf_in_dspace`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE` — Exact `qbfLocalTest ↔ Ko83` Unification):** Proves
     exact logical equivalence between passing `PNP.SelfReduciblePSPACE.qbfLocalTest` and passing
     Ko's general Turing self-reduction check on `qbfTuringSelfRed`
     (`qbfLocalTest_iff_ko83_localCheck`), unifying `ko83_qbf_in_Ppoly_sigma2` with
     `passesQBFLocalTests_iff_correct` and `qbfWord_primrec`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Ko (1983) theory and all
     structural bridges with `unconditional_constructive_separations_choice_free` and the
     consistency-conditional `four_barrier_and_escape_route_synthesis`.

## Prior Art Credit & Honest Scope Notes

- **Foundations:** K.-I. Ko, *"On self-reducibility and weak P-selectivity"*, *JCSS* **26**(2):
  209–221 (1983), `doi:10.1016/0022-0000(83)90013-2`; A. L. Selman, *"P-selective sets, tally
  languages, and the behavior of polynomial time reducibilities on NP"*, *Math. Systems Theory*
  **13**:55–65 (1979); A. R. Meyer and M. S. Paterson (1979); R. M. Karp and R. J. Lipton (1980).
- **Scope Notes:** Concrete query trees, selectors, preorders, and bitstring advice tables model
  the combinatorial and algorithmic structure directly without compiling step maps into clocked
  Turing-machine transition tables; unrelativized separations such as `P ≠ NP` and `NP ⊄ P/poly`
  remain open and are not claimed.
-/

namespace PNP.WeakPSelectiveKo83Atlas

open PNP.FiniteSearch (Formula)
open PNP.SATCertificate (satWord encodeFormula)
open PNP.SelfReduciblePSPACE (evalQBF qbfWord encodeQBF decodeQBF BoundedQBFCandidate qbfLocalTest)
open PNP.Ko83SelfReducibilityCore
open PNP.Ko83WeakPSelectiveAndAdviceCore
open PNP.Ko83SelfRedCollapseAndSharpnessTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regular Languages as Self-Reducible & P-Selective Base -/

section FiniteAutomataBridge

/-- Decision language of the compiled DFA for a finite binary word list `words`. -/
def dfaLang (words : List Word) : Word → Bool :=
  PNP.FiniteAutomata.decideWord words

/-- Every compiled finite-word DFA language is P-selective via direct DFA evaluation. -/
def dfaPSelector (words : List Word) : PSelector (dfaLang words) where
  sel x y :=
    if dfaLang words x then x
    else if dfaLang words y then y
    else if wordLt x y then x else y
  choice x y := by
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
  sound x y hor := by
    split
    · next hx => exact hx
    · next hnx =>
      split
      · next hy => exact hy
      · next hny =>
        rcases hor with hx | hy
        · exact False.elim (hnx hx)
        · exact False.elim (hny hy)

/-- Every compiled finite-list DFA language is simultaneously disjunctively self-reducible,
Turing self-reducible, P-selective, and regular. -/
theorem dfaLang_selfRed_and_pSel (words : List Word) :
    IsDisjSelfRed (dfaLang words) ∧
    IsTuringSelfRed (dfaLang words) ∧
    IsPSelective (dfaLang words) ∧
    Language.IsRegular ({ w : Word | dfaLang words w = true } : Language Bool) := by
  refine ⟨⟨trivialDisjSelfRed (dfaLang words)⟩,
    disj_to_turing ⟨trivialDisjSelfRed (dfaLang words)⟩,
    ⟨dfaPSelector words⟩, ?_⟩
  have heq : ({ w : Word | dfaLang words w = true } : Language Bool) =
      ({ w : Word | w ∈ words } : Language Bool) := by
    ext w
    exact PNP.FiniteAutomata.decideWord_iff words w
  rw [heq]
  exact PNP.FiniteAutomata.list_language_regular words

/-- Explicit 3-word list `[cw0, cw1, cw2]` of the Condorcet 3-cycle language. -/
def condorcetWords : List Word := [cw0, cw1, cw2]

/-- Explicit 2-word dominating advice list `[cw0, cw1]` for `condorcetSel`. -/
def condorcetAdviceWords : List Word := [cw0, cw1]

/-- The compiled DFA for `condorcetWords` agrees pointwise with `condorcetLang`. -/
theorem decideWord_condorcetWords_eq (w : Word) :
    PNP.FiniteAutomata.decideWord condorcetWords w = condorcetLang w := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  simp [condorcetWords, condorcetLang]

/-- **Bridge 1 (`PNP.FiniteAutomata` — Regular Base vs. Non-Transitive Condorcet Selectors):**
Every compiled finite-word DFA language is trivially self-reducible and P-selective; on the
3-word regular language `condorcetWords`, the compiled DFA recognizes `condorcetLang` exactly and
its 2-word dominating advice `condorcetAdviceWords` is regular, yet the non-transitive selector
`condorcetSel` admits no 1-element dominator—paired with `diagonal_language_regular`. -/
theorem ko83_bridge_finite_automata :
    (∀ words : List Word,
      IsDisjSelfRed (dfaLang words) ∧ IsPSelective (dfaLang words) ∧
      Language.IsRegular ({ w : Word | dfaLang words w = true } : Language Bool)) ∧
    (Language.IsRegular ({ w : Word | w ∈ condorcetWords } : Language Bool) ∧
     Language.IsRegular ({ w : Word | w ∈ condorcetAdviceWords } : Language Bool) ∧
     (∀ w : Word, PNP.FiniteAutomata.decideWord condorcetWords w = condorcetLang w) ∧
     (PNP.FiniteAutomata.decideWord condorcetWords cw0 = true ∧
      PNP.FiniteAutomata.decideWord condorcetWords cw1 = true ∧
      PNP.FiniteAutomata.decideWord condorcetWords cw2 = true ∧
      PNP.FiniteAutomata.decideWord condorcetWords cw3 = false) ∧
     (∀ d : Word, condorcetLang d = true →
       ∃ x ∈ condorcetWords, evalDomAdvice condorcetSel [d] x = false)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) :=
  ⟨fun words => let h := dfaLang_selfRed_and_pSel words; ⟨h.1, h.2.2.1, h.2.2.2⟩,
   ⟨PNP.FiniteAutomata.list_language_regular condorcetWords,
    PNP.FiniteAutomata.list_language_regular condorcetAdviceWords,
    decideWord_condorcetWords_eq,
    by decide,
    condorcet_no_single_dominator⟩,
   PNP.FiniteAutomata.diagonal_language_regular⟩

end FiniteAutomataBridge

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Effective Proof & Dominating-Set / Advice Checking -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Primitive-Recursive PA Proof Checking Paired with
Effective Dominating-Set Extraction, Selector Pruning & Self-Checkable Advice):**
Pairs `primrecRel_proof_peano` and `primrecPred_badCode` with constructive greedy tournament
dominating-set extraction (`tournament_dominating_set_log_bound`), executable single-survivor
pruning (`ko83_disjSelfRed_pSel_in_P`), and downward advice self-checking
(`selfRedAdviceCheck_iff_correct`). -/
theorem ko83_bridge_peano_effective_selfred :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ {α : Type} [DecidableEq α] (T : Tournament α) (L : List α), L.Nodup →
      (∀ d ∈ extractDom T.edge L, d ∈ L) ∧
      (∀ x ∈ L, x ∈ extractDom T.edge L ∨ ∃ d ∈ extractDom T.edge L, T.edge d x = true) ∧
      (extractDom T.edge L).length ≤ Nat.clog 2 (L.length + 1)) ∧
    (∀ {L : Word → Bool} (w : DisjSelfRedWitness L) (p : PSelector L) (x : Word),
      (disjSelfRedPrune w p.sel x).1 = L x ∧
      (disjSelfRedPrune w p.sel x).2.1 ≤ w.ord.depthBound.eval x.length) ∧
    (∀ {L : Word → Bool} (w : TuringSelfRedWitness L)
      (_hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length)
      (evalAdv : ℕ → List Bool → Word → Bool) (advs : List (List Bool)) (N : ℕ),
      (∀ y : Word, y.length ≤ N → selfRedAdviceCheck w evalAdv advs y = true) ↔
        (∀ y : Word, y.length ≤ N → evalAdviceTable evalAdv advs y = L y)) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun T L hnd => ⟨extractDom_subset T.edge L, extractDom_dominates T.edge L,
     tournament_dominating_set_log_bound T L hnd⟩,
   fun w p x => let h := ko83_disjSelfRed_pSel_in_P w p x; ⟨h.1, h.2.1⟩,
   fun w hlen evalAdv advs N => selfRedAdviceCheck_iff_correct w hlen evalAdv advs N⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Direct `TuringSelfRedWitness → CKS ATM` Compiler -/

section CKSAlternationBridge

/-- Configuration type of the CKS alternating machine evaluating a `TuringSelfRedWitness`:
- `.evalNode t want` checks whether `t.eval L = want` (halting at `.leaf`, existentially guessing
  the oracle reply at `.query`),
- `.checkBranch q guess cont want` universally verifies BOTH that `w.tree q` evaluates to `guess`
  AND that the continuation tree `cont` evaluates to `want`. -/
inductive TSRConfig where
  -- Evaluate query tree `t` with target Boolean outcome `want`.
  | evalNode (t : QueryTree) (want : Bool) : TSRConfig
  -- Universally verify oracle guess `L q = guess` and continuation `cont.eval L = want`.
  | checkBranch (q : Word) (guess : Bool) (cont : QueryTree) (want : Bool) : TSRConfig
  deriving DecidableEq, Repr

/-- **Direct Compilation of ANY Turing Self-Reduction into a CKS Alternating Machine (`tsrATM`):**
At each `.query q t0 t1`, existentially guesses `b ∈ {false, true}` and universally verifies both
the recursive sub-instance `w.tree q` (target `b`) and the chosen continuation (`t0` or `t1`). -/
def tsrATM {L : Word → Bool} (w : TuringSelfRedWitness L) : ATM TSRConfig where
  mode
    | .evalNode (.leaf a) want => if a = want then .acc else .rej
    | .evalNode (.query _ _ _) _ => .exist
    | .checkBranch _ _ _ _ => .univ
  next
    | .evalNode (.leaf _) _ => []
    | .evalNode (.query q t0 t1) want =>
        [.checkBranch q false t0 want, .checkBranch q true t1 want]
    | .checkBranch q guess cont want =>
        [.evalNode (w.tree q) guess, .evalNode cont want]

/-- Every configuration of `tsrATM w` has branching factor at most `2`. -/
theorem tsrATM_next_length_le {L : Word → Bool} (w : TuringSelfRedWitness L) (c : TSRConfig) :
    ((tsrATM w).next c).length ≤ 2 := by
  cases c with
  | evalNode t want =>
    cases t <;> simp [tsrATM]
  | checkBranch _ _ _ _ => simp [tsrATM]

/-- Leaf evaluation of `tsrATM w` at any depth budget `b` agrees with `decide (a = want)`. -/
theorem tsrATM_eval_leaf {L : Word → Bool} (w : TuringSelfRedWitness L) (a want : Bool) (b : ℕ) :
    (tsrATM w).eval b (.evalNode (.leaf a) want) = decide (a = want) := by
  cases b with
  | zero =>
    unfold ATM.eval
    dsimp only [tsrATM]
    by_cases h : a = want <;> simp [h]
  | succ b' =>
    unfold ATM.eval
    dsimp only [tsrATM]
    by_cases h : a = want <;> simp [h]

/-- Two-step expansion of `tsrATM w` at an internal query node `.evalNode (.query q t0 t1) want`. -/
theorem tsrATM_eval_query_step {L : Word → Bool} (w : TuringSelfRedWitness L)
    (q : Word) (t0 t1 : QueryTree) (want : Bool) (b : ℕ) :
    (tsrATM w).eval (b + 2) (.evalNode (.query q t0 t1) want) =
      (((tsrATM w).eval b (.evalNode (w.tree q) false) &&
        (tsrATM w).eval b (.evalNode t0 want)) ||
       ((tsrATM w).eval b (.evalNode (w.tree q) true) &&
        (tsrATM w).eval b (.evalNode t1 want))) := by
  change (((tsrATM w).next (.evalNode (.query q t0 t1) want)).any ((tsrATM w).eval (b + 1))) = _
  simp only [tsrATM, List.any_cons, List.any_nil, Bool.or_false]
  change ((((tsrATM w).next (.checkBranch q false t0 want)).all ((tsrATM w).eval b)) ||
          (((tsrATM w).next (.checkBranch q true t1 want)).all ((tsrATM w).eval b))) = _
  simp only [tsrATM, List.all_cons, List.all_nil, Bool.and_true]

/-- **Core Alternating-Game Soundness of `tsrATM w` (`tsrATM_eval_node`):**
For any length-nonincreasing Turing self-reduction witness `w`, let `M := w.queryDepthBound.eval N`.
For any query tree `t` whose queries all have rank `< r` and length `≤ N`, any depth budget
`b ≥ 2 * (r * M + t.depth)` makes `(tsrATM w).eval b (.evalNode t want)` compute
`decide (t.eval L = want)` exactly. -/
theorem tsrATM_eval_node {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length) (N : ℕ) :
    ∀ (r : ℕ) (t : QueryTree) (want : Bool) (b : ℕ),
      (∀ q ∈ t.queries, w.ord.rank q < r ∧ q.length ≤ N) →
      2 * (r * w.queryDepthBound.eval N + t.depth) ≤ b →
      (tsrATM w).eval b (.evalNode t want) = decide (t.eval L = want) := by
  intro r
  induction r with
  | zero =>
    intro t want b hq hb
    cases t with
    | leaf a => exact tsrATM_eval_leaf w a want b
    | query q t0 t1 =>
      have hlt := (hq q (List.mem_cons_self ..)).1
      omega
  | succ r ihR =>
    intro t
    induction t with
    | leaf a =>
      intro want b _ _
      exact tsrATM_eval_leaf w a want b
    | query q t0 t1 ih0 ih1 =>
      intro want b hq hb
      have hqSelf := hq q (List.mem_cons_self ..)
      have hq0 : ∀ u ∈ t0.queries, w.ord.rank u < r + 1 ∧ u.length ≤ N :=
        fun u hu => hq u (List.mem_cons_of_mem q (List.mem_append_left _ hu))
      have hq1 : ∀ u ∈ t1.queries, w.ord.rank u < r + 1 ∧ u.length ≤ N :=
        fun u hu => hq u (List.mem_cons_of_mem q (List.mem_append_right _ hu))
      have hdepth : (QueryTree.query q t0 t1).depth = 1 + max t0.depth t1.depth := rfl
      have hb2 : 2 ≤ b := by omega
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb2
      rw [Nat.add_comm 2 b', tsrATM_eval_query_step]
      have hqTreeDepth : (w.tree q).depth ≤ w.queryDepthBound.eval N :=
        Nat.le_trans (w.depth_le q) (w.queryDepthBound.eval_mono hqSelf.2)
      have hqTreeQ : ∀ u ∈ (w.tree q).queries, w.ord.rank u < r ∧ u.length ≤ N := by
        intro u hu
        have hru : w.ord.rank u < w.ord.rank q := w.ord.rank_lt (w.queries_lt q u hu)
        exact ⟨by omega, Nat.le_trans (hlen q u hu) hqSelf.2⟩
      have hbudgetQ : 2 * (r * w.queryDepthBound.eval N + (w.tree q).depth) ≤ b' := by
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
      have hbudget0 : 2 * ((r + 1) * w.queryDepthBound.eval N + t0.depth) ≤ b' := by
        have hm : t0.depth ≤ max t0.depth t1.depth := Nat.le_max_left _ _
        omega
      have hbudget1 : 2 * ((r + 1) * w.queryDepthBound.eval N + t1.depth) ≤ b' := by
        have hm : t1.depth ≤ max t0.depth t1.depth := Nat.le_max_right _ _
        omega
      rw [ihR (w.tree q) false b' hqTreeQ hbudgetQ,
        ihR (w.tree q) true b' hqTreeQ hbudgetQ,
        ih0 want b' hq0 hbudget0,
        ih1 want b' hq1 hbudget1,
        w.correct q]
      cases hLq : L q <;> simp [QueryTree.eval, hLq]

/-- **Polynomial-Depth Alternating Evaluation of Any Turing Self-Reducible Language
(`tsrATM_eval_eq`):**
On any input `x`, `(tsrATM w)` evaluates `L x` exactly at explicit polynomial depth
`2 * (w.ord.depthBound.eval x.length + 1) * w.queryDepthBound.eval x.length`. -/
theorem tsrATM_eval_eq {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length) (x : Word) :
    (tsrATM w).eval
      (2 * (w.ord.depthBound.eval x.length + 1) * w.queryDepthBound.eval x.length)
      (.evalNode (w.tree x) true) = L x := by
  set M := w.queryDepthBound.eval x.length
  have hq : ∀ q ∈ (w.tree x).queries, w.ord.rank q < w.ord.rank x ∧ q.length ≤ x.length :=
    fun q hq => ⟨w.ord.rank_lt (w.queries_lt x q hq), hlen x q hq⟩
  have hbudget : 2 * (w.ord.rank x * M + (w.tree x).depth) ≤
      2 * (w.ord.depthBound.eval x.length + 1) * M := by
    have hr := w.ord.rank_le x
    have hd := w.depth_le x
    have hmul : w.ord.rank x * M ≤ w.ord.depthBound.eval x.length * M :=
      Nat.mul_le_mul_right M hr
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    omega
  have hev := tsrATM_eval_node w hlen x.length (w.ord.rank x) (w.tree x) true
    (2 * (w.ord.depthBound.eval x.length + 1) * M) hq hbudget
  rw [hev, w.correct x]
  cases L x <;> rfl

/-- **CKS Space-Bounded Path-Replay `dfsEval` Equivalence (`tsrATM_dfsEval_eq`):**
Via `PNP.CKSAlternatingTimeVsSpaceCore.dfsEval_eq_eval` and `dfs_calls_bound`, the CKS
space-bounded DFS evaluator decides `L x` with binary branch-index stack depth at most
`2 * (w.ord.depthBound.eval x.length + 1) * w.queryDepthBound.eval x.length`. -/
theorem tsrATM_dfsEval_eq {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length) (x : Word) :
    let B := 2 * (w.ord.depthBound.eval x.length + 1) * w.queryDepthBound.eval x.length
    dfsEval (tsrATM w) (.evalNode (w.tree x) true) B [] = L x ∧
    ∀ t' path, Calls (tsrATM w) (.evalNode (w.tree x) true) B [] t' path →
      path.length ≤ B ∧ ∀ i ∈ path, i < 2 := by
  intro B
  refine ⟨by rw [dfsEval_eq_eval]; exact tsrATM_eval_eq w hlen x, fun t' path hc => ?_⟩
  obtain ⟨h1, h2, -⟩ :=
    dfs_calls_bound (tsrATM w) _ (fun _ => 0) 2 _ 0 (tsrATM_next_length_le w)
      (fun _ _ _ => Nat.le_refl 0) hc
  exact ⟨h1, h2⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Turing Self-Reducibility ↔ CKS `APTIME = PSPACE`):**
Unites the direct `tsrATM ↔ dfsEval` compiler for arbitrary length-nonincreasing Turing
self-reducible languages with CKS's `qbfATM_eval`, `qbf_in_dspace`, `pspace_subset_npspace`,
`aptime_compl`, and `sigma_in_dspace`. -/
theorem ko83_bridge_cks_aptime_pspace :
    (∀ {L : Word → Bool} (w : TuringSelfRedWitness L)
      (_hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length) (x : Word),
      let B := 2 * (w.ord.depthBound.eval x.length + 1) * w.queryDepthBound.eval x.length
      dfsEval (tsrATM w) (.evalNode (w.tree x) true) B [] = L x ∧
      ∀ t' path, Calls (tsrATM w) (.evalNode (w.tree x) true) B [] t' path →
        path.length ≤ B ∧ ∀ i ∈ path, i < 2) ∧
    (∀ (qs : List Bool) (f : Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f ∧
      dfsEval qbfATM ⟨qs, f⟩ qs.length [] = evalQBF qs f) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          QPred m V k ex [])) :=
  ⟨fun w hlen x => tsrATM_dfsEval_eq w hlen x,
   fun qs f => ⟨qbfATM_eval qs f, (qbf_in_dspace qs f).1⟩,
   ⟨fun h => pspace_subset_npspace h,
    fun h => aptime_compl h,
    fun m V k ex => (sigma_in_dspace m V k ex).1⟩⟩

end CKSAlternationBridge

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — Exact Unification of `qbfLocalTest` & Ko Self-Checking -/

section SelfReduciblePSPACEBridge

/-- Total `QBF` decision candidate lifted into `PNP.SelfReduciblePSPACE.BoundedQBFCandidate`. -/
def toBoundedQBF (cand : (qs : List Bool) → Formula qs.length → Bool) : BoundedQBFCandidate :=
  fun qs f => some (cand qs f)

/-- Total `QBF` decision candidate lifted to raw binary words via `decodeQBF`. -/
def toWordQBF (cand : (qs : List Bool) → Formula qs.length → Bool) (x : Word) : Bool :=
  match decodeQBF x with
  | none => false
  | some ⟨qs, f⟩ => cand qs f

/-- **Direct Unification (`qbfLocalTest_iff_ko83_localCheck`):**
For any total `QBF` candidate `cand`, passing `PNP.SelfReduciblePSPACE.qbfLocalTest` everywhere is
logically equivalent to passing Ko's general Turing self-reduction local check
`(qbfTuringSelfRed.tree x).eval (toWordQBF cand) = toWordQBF cand x` on all binary words `x`,
and both are equivalent to exact correctness `cand = evalQBF`. -/
theorem qbfLocalTest_iff_ko83_localCheck (cand : (qs : List Bool) → Formula qs.length → Bool) :
    ((∀ qs f, qbfLocalTest (toBoundedQBF cand) qs f = true) ↔
      (∀ x : Word, (qbfTuringSelfRed.tree x).eval (toWordQBF cand) = toWordQBF cand x)) ∧
    ((∀ x : Word, (qbfTuringSelfRed.tree x).eval (toWordQBF cand) = toWordQBF cand x) ↔
      (∀ qs f, cand qs f = evalQBF qs f)) := by
  have h1 : (∀ qs f, qbfLocalTest (toBoundedQBF cand) qs f = true) ↔
      (∀ qs f, cand qs f = evalQBF qs f) := by
    rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
    simp only [toBoundedQBF, Option.some.injEq]
  have h2 : (∀ x : Word, (qbfTuringSelfRed.tree x).eval (toWordQBF cand) = toWordQBF cand x) ↔
      (∀ qs f, cand qs f = evalQBF qs f) := by
    rw [turingSelfRed_localCheck_iff_correct qbfTuringSelfRed (toWordQBF cand)]
    constructor
    · intro hall qs f
      have hx := hall (encodeQBF qs f)
      simpa [toWordQBF, qbfWord] using hx
    · intro hcorr x
      unfold toWordQBF qbfWord
      rcases decodeQBF x with _ | ⟨qs, f⟩
      · rfl
      · exact hcorr qs f
  exact ⟨h1.trans h2.symm, h2⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — Unified `TQBF` Self-Checking & `Σ₂^P ∩ Π₂^P` Collapse):**
Unites `qbfLocalTest_iff_ko83_localCheck`, `qbf_isTuringSelfRed`, `ko83_qbf_in_Ppoly_sigma2`,
`passesQBFLocalTests_iff_correct`, and `qbfWord_primrec`. -/
theorem ko83_bridge_self_reducible_pspace :
    (∀ cand : (qs : List Bool) → Formula qs.length → Bool,
      (∀ qs f, qbfLocalTest (toBoundedQBF cand) qs f = true) ↔
        (∀ x : Word, (qbfTuringSelfRed.tree x).eval (toWordQBF cand) = toWordQBF cand x)) ∧
    (∀ run : BoundedQBFCandidate,
      (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    Primrec qbfWord ∧
    IsTuringSelfRed qbfWord ∧
    (∀ (adv : PolyAdviceWitness qbfWord) (x : Word),
      qbfWord x = true ↔
        ∃ advs : List (List Bool),
          advs.length = x.length + 1 ∧
          (∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m) ∧
          (advs.map List.length).sum ≤ (x.length + 1) * adv.adviceBound.eval x.length ∧
          (∀ y : Word, y.length ≤ x.length →
            selfRedAdviceCheck qbfTuringSelfRed adv.evalAdv advs y = true) ∧
          evalAdviceTable adv.evalAdv advs x = true) :=
  ⟨fun cand => (qbfLocalTest_iff_ko83_localCheck cand).1,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   qbf_isTuringSelfRed,
   fun adv x => (ko83_qbf_in_Ppoly_sigma2 adv x).1⟩

end SelfReduciblePSPACEBridge

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unconditional & Consistency-Conditional Synthesis -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all three Ko (1983) flagship theorems (self-reducibility taxonomy + `PSPACE` bounded-depth
evaluation; `P-Sel ⊆ Weak-P-Sel ⊆ P/poly` via `⌈log₂(N + 1)⌉` tournament dominating sets;
disjunctive selector pruning + Turing self-reducible `Σ₂^P ∩ Π₂^P` advice verification + Condorcet
/ `QR₇` / `N = 8` / 3-var `SAT` witnesses), the live CKS `tsrATM ↔ dfsEval` and
`SelfReduciblePSPACE` `qbfLocalTest ↔ Ko83` bridges, and the repository's unconditional
constructive separations (`satActiveVars`, `¬ InPPoly diagonalHardLang`, explicit circuit-size
lower bounds). -/
theorem weakPSelective_ko83_grand_atlas :
    -- 1. Self-Reducibility Taxonomy & `PSPACE` Bounded-Depth Evaluation
    (IsDisjSelfRed satWord ∧ IsConjSelfRed unsatWord ∧ IsConjSelfRed tautWord ∧
     IsTuringSelfRed qbfWord ∧
     (∀ L : Word → Bool, IsDisjSelfRed L ↔ IsConjSelfRed (fun x => !L x)) ∧
     (∀ {L : Word → Bool} (w : TuringSelfRedWitness L) (x : Word),
       evalTuringSelfRed w (w.ord.depthBound.eval x.length) x = L x)) ∧
    -- 2. Flagship Theorem 1: Tournament Dominating Set (`⌈log₂(N + 1)⌉`) & `P-Sel ⊆ P/poly`
    ((∀ {α : Type} [DecidableEq α] (T : Tournament α) (L : List α), L.Nodup →
        (extractDom T.edge L).length ≤ Nat.clog 2 (L.length + 1)) ∧
     (∀ A : Word → Bool, IsPSelective A → IsWeakPSelective A) ∧
     (∀ A : Word → Bool, IsPSelective A → InConcretePPoly A) ∧
     (∀ A : Word → Bool, IsWeakPSelective A → InConcretePPoly A)) ∧
    -- 3. Flagship Theorem 2: Disjunctive Selector Pruning & Turing `P/poly ⇒ Σ₂^P ∩ Π₂^P`
    ((∀ {L : Word → Bool} (w : DisjSelfRedWitness L) (p : PSelector L) (x : Word),
        (disjSelfRedPrune w p.sel x).1 = L x ∧
        (disjSelfRedPrune w p.sel x).2.1 ≤ w.ord.depthBound.eval x.length) ∧
     (∀ (adv : PolyAdviceWitness qbfWord) (x : Word),
        (qbfWord x = true ↔
          ∃ advs : List (List Bool),
            advs.length = x.length + 1 ∧
            (∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m) ∧
            (advs.map List.length).sum ≤ (x.length + 1) * adv.adviceBound.eval x.length ∧
            (∀ y : Word, y.length ≤ x.length →
              selfRedAdviceCheck qbfTuringSelfRed adv.evalAdv advs y = true) ∧
            evalAdviceTable adv.evalAdv advs x = true))) ∧
    -- 4. Flagship Theorem 3 & Live CKS / `SelfReduciblePSPACE` Unifications
    ((∀ d : Word, condorcetLang d = true →
        ∃ x ∈ [cw0, cw1, cw2], evalDomAdvice condorcetSel [d] x = false) ∧
     (extractDom paley7Edge fin7List).length = 3 ∧
     (extractDom tourney8Edge fin8List).length = 3 ∧
     disjSelfRedPruneLoop satBase satChildren satTraceSel 3 (encodeFormula sat3Formula) =
       (true, 3, 3) ∧
     (∀ {L : Word → Bool} (w : TuringSelfRedWitness L)
       (_hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length) (x : Word),
       let B := 2 * (w.ord.depthBound.eval x.length + 1) * w.queryDepthBound.eval x.length
       dfsEval (tsrATM w) (.evalNode (w.tree x) true) B [] = L x) ∧
     (∀ cand : (qs : List Bool) → Formula qs.length → Bool,
       (∀ qs f, qbfLocalTest (toBoundedQBF cand) qs f = true) ↔
         (∀ x : Word, (qbfTuringSelfRed.tree x).eval (toWordQBF cand) = toWordQBF cand x))) ∧
    -- 5. Live `GrandBarrierSynthesis` Unconditional Constructive Separations
    ((∀ {n : Nat} (f : Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨sat_isDisjSelfRed, unsat_isConjSelfRed, taut_isConjSelfRed, qbf_isTuringSelfRed,
      disj_compl_iff_conj, fun w x => turingSelfRed_in_boundedDepthEval w x⟩,
    ⟨fun T L hnd => tournament_dominating_set_log_bound T L hnd,
      fun _ => isPSelective_imp_isWeakPSelective,
      fun _ => ko83_pSel_in_Ppoly,
      fun _ => weakPSelective_in_Ppoly⟩,
    ⟨fun w p x => let h := ko83_disjSelfRed_pSel_in_P w p x; ⟨h.1, h.2.1⟩,
      fun adv x => (ko83_qbf_in_Ppoly_sigma2 adv x).1⟩,
    ⟨condorcet_no_single_dominator,
      ko83_tournament_n7_n8_decide.1.1,
      ko83_tournament_n7_n8_decide.2.1,
      sat3_pruning_trace_decide.2.2.1,
      fun w hlen x => (tsrATM_dfsEval_eq w hlen x).1,
      fun cand => (qbfLocalTest_iff_ko83_localCheck cand).1⟩,
    ⟨hbar.1, hbar.2.1, fun c k => (hbar.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Ko (1983)'s `P-Sel ⊆ P/poly` theorem and `tsrATM ↔ dfsEval` alternation equivalence with
the consistency-conditional four-barrier synthesis under `[Entailment.Consistent Peano]`. -/
theorem weakPSelective_ko83_with_barriers [Entailment.Consistent Peano] :
    ((∀ A : Word → Bool, IsPSelective A → InConcretePPoly A) ∧
     (∀ {L : Word → Bool} (w : TuringSelfRedWitness L)
       (_hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length) (x : Word),
       let B := 2 * (w.ord.depthBound.eval x.length + 1) * w.queryDepthBound.eval x.length
       dfsEval (tsrATM w) (.evalNode (w.tree x) true) B [] = L x)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun _ => ko83_pSel_in_Ppoly, fun w hlen x => (tsrATM_dfsEval_eq w hlen x).1⟩,
   ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.WeakPSelectiveKo83Atlas

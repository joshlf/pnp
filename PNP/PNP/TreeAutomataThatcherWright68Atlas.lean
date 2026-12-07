/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SelfReduciblePSPACE
import PNP.TW68RankedTreeAutomataCore
import PNP.TW68TreeDecisionAndWS2STheorem
import PNP.TW68TreeMyhillNerodeAndPumpingCore

/-!
# Grand Atlas: Thatcher–Wright (1968) Finite Tree Automata and Finite-Tree MSO

This atlas unites the formalization of J. W. Thatcher and J. B. Wright, *"Generalized finite
automata theory with an application to a decision problem of second-order logic"* (*Mathematical
Systems Theory* 2(1):57–81, March 1968, `doi:10.1007/bf01691346`), across three core modules and
five live cross-module bridges in `PNP`.

## Core Pillars (`TW68RankedTreeAutomataCore`, `TW68TreeMyhillNerodeAndPumpingCore`,
`TW68TreeDecisionAndWS2STheorem`)

1. **Ranked Tree Automata, Determinization & Top-Down Separation
   (`PNP.TW68RankedTreeAutomataCore`):**
   - Concrete ranked alphabets (`RankedAlphabet`), inductive ranked trees (`RankedTree`),
     `height`, `size`, leaf yield (`frontier`), one-hole contexts (`TreeContext`) with exact
     `height_plug` and `size_plug`, and bottom-up deterministic (`DTA`) and nondeterministic
     (`NDTA`) finite tree automata.
   - Constructive subset determinization (`ndtaToDTA`) on `Finset Q` of cardinality `2 ^ |Q|`
     proving `DTA = NDTA`, full Boolean closure (`complementDTA`, `productDTA`, `interDTA`,
     `unionDTA`, `diffDTA`, `symmDiffDTA`, `unionNDTA`), and the strict separation
     `TopDownDTA ⊊ BottomUpDTA = NDTA` witnessed by `{f(a, b), f(b, a)}`.
2. **Myhill–Nerode, Pumping & CFG Parse Trees (`PNP.TW68TreeMyhillNerodeAndPumpingCore`):**
   - Tree Myhill–Nerode theorem (`tw68_tree_myhill_nerode`) yielding the minimal quotient
     `nerodeDTA L` (`Nat.card (NerodeClass L) ≤ Fintype.card Q` for every `DTA` recognizing `L`),
   - Tree pumping lemma (`tw68_tree_pumping_lemma`) for accepted trees of height `≥ |Q|`,
   - Recognizability of context-free grammar parse trees (`tw68_cfg_parse_trees_regular`,
     Thatcher 1967 / Thatcher–Wright 1968), equating big-step derivations and sentential-form
     rewriting with terminal yields of `CFG.parseDTA`.
3. **Decision Procedures, Finite-Tree MSO Compiler & Sharpness
   (`PNP.TW68TreeDecisionAndWS2STheorem`):**
   - Verified executable decision procedures for emptiness (`decideDTAEmpty`, witness height
     `< |Q|`), finiteness (`decideDTAFinite`, witness height in `[|Q|, 2·|Q|)`), containment
     (`decideDTASubset`), and equivalence (`decideDTAEquiv`),
   - Inductive `TreeMSO`-to-`NDTA` compiler (`treeMSOToNDTA`) over tuple-labeled finite binary
     trees (`subDTA`, `singDTA`, `childDTA`, `prefDTA`, `unionNDTA`, `ndtaToDTA` +
     `complementDTA`, and `projectNDTA`), proving `treeMSOToNDTA_accepts_iff` and decidability of
     satisfiability and validity (`tw68_ws2s_finite_tree_decidable`),
   - Non-recognizability of equal-subtree binary trees `{branch(t, t) | t}` (by both tree
     Myhill–Nerode and tree pumping), Boolean expression-tree evaluation (`evalTreeDTA`), and
     concrete kernel-checked witnesses.

## Five Live Cross-Module Bridges

1. **`PNP.FiniteAutomata`:** Unary ranked trees over `Option α` (`none/0`, `some a/1`) are in
   exact bijection with finite words `List α`. Every word `DFA` embeds into a bottom-up `DTA`
   (`dfaToUnaryDTA`), certifying `PNP.FiniteAutomata.compile` with `decideDTAFinite`,
   `decideDTAEmpty ↔ words = []`, and lifting `FiniteDiagonal.language` to recognizable unary
   trees.
2. **`PNP.ComputablePeanoProof`:** Contrasts decidable finite-tree `TreeMSO`
   (`decideTreeMSOSat`, `decideTreeMSOValid`) with Peano arithmetic proof checking
   (`checkProofPeanoNat_iff`, `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`) and
   semi-decidable witness search (`PNP.EffectiveWitnessSearch.search_program`).
3. **`PNP.CKSAPTimeEqPSPACETheorem`:** Tracks exact state-count growth of `treeMSOToNDTA` (one
   exponential `2 ^ |Q|` per negation, additive union, constant projection) and compiles unary
   binary `DTA`s directly into deterministic `TapeATM`s inside `DTIME (n + 1)`, `DSPACE 1`,
   `ALOGSPACE`, `PSPACE`, and `APTIME`, alongside `APTIME = PSPACE`, `ALOGSPACE = P`, and
   `sigma_in_dspace`.
4. **`PNP.SelfReduciblePSPACE`:** Contrasts short-witness `DTA` decision problems (`< |Q|`,
   `[|Q|, 2·|Q|)`, `PSPACE` membership of unary `DTA` languages) with self-reducible `TQBF`
   (`passesQBFLocalTests_iff_correct`, `inP_qbfWord_iff_qbfExists`,
   `universal_one_sided_spoofing_barrier`, `bstarQBF_collapsing`).
5. **`PNP.GrandBarrierSynthesis`:** Integrates the unconditional tree-automata separations
   (`TopDownDTA ⊊ BottomUpDTA`, equal-subtree non-recognizability) with the repository's formal
   complexity barrier synthesis.

## Prior Art & Honest Scope Notes

This formalization sits alongside a rich ecosystem of mechanized automata and logic libraries:
- `cslib-frontier`'s `Logics/SecondOrder/WordMSO/` formalizes monadic second-order logic on
  finite words (the Büchi–Elgot–Trakhtenbrot theorem) in Lean 4.
- `Mathlib.Computability.DFA`, `NFA`, `MyhillNerode`, and `ContextFreeGrammar` formalize
  classical word automata and context-free grammars in Lean 4, and `PNP.FiniteAutomata` provides
  the concrete finite-list-to-DFA compiler bridged below.
- Beyond Lean 4, mature mechanizations of finite tree automata exist in Isabelle/HOL's Archive
  of Formal Proofs (`Tree-Automata` and `Tree_Automata` entries) and in Coq.

**Scope boundary:** The logic `TreeMSO` formalized here is monadic second-order logic over
*finite* binary trees (finite-tree `WS2S`, where set variables range over subsets of nodes of a
finite binary tree). Infinite-tree `S2S` (Rabin 1969, requiring parity or Rabin acceptance
conditions on infinite binary trees) and the infinite-tree padding-closure presentation of `WS2S`
are distinct companion results beyond the finite-tree fragment formalized here. Likewise, while
we record exact single-step exponential blow-up per negation in `treeMSOToNDTA`, the non-elementary
lower bound on `WS2S` decision complexity (Meyer 1975) is not proved here.
-/

namespace PNP.TreeAutomataThatcherWright68Atlas

open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.ComputablePeanoProof
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis
open PNP.SelfReduciblePSPACE
open PNP.TW68RankedTreeAutomataCore
open PNP.TW68TreeDecisionAndWS2STheorem
open PNP.TW68TreeMyhillNerodeAndPumpingCore

/-! ## Bridge 1: `PNP.FiniteAutomata` (Unary Ranked Trees = Finite Words) -/

/-- Ranked alphabet encoding words over `α` as unary trees: `none` has arity `0` (empty word)
and `some a` has arity `1` (right-appending symbol `a`). -/
@[reducible] def unaryAlpha (α : Type) [Fintype α] [DecidableEq α] : RankedAlphabet where
  Sym := Option α
  arity
    | none => 0
    | some _ => 1

/-- Encodes a reversed word as a unary ranked tree (head symbol at the root). -/
def revWordToUnaryTree {α : Type} [Fintype α] [DecidableEq α] :
    List α → RankedTree (unaryAlpha α)
  | [] => RankedTree.node none Fin.elim0
  | a :: w => RankedTree.node (some a) ![revWordToUnaryTree w]

/-- Encodes a finite word `w : List α` as a unary ranked tree whose root carries the last symbol
of `w` and whose unique leaf is `none`. -/
def wordToUnaryTree {α : Type} [Fintype α] [DecidableEq α] (w : List α) :
    RankedTree (unaryAlpha α) :=
  revWordToUnaryTree w.reverse

/-- Decodes a unary ranked tree back into the finite word it represents (in reverse root-to-leaf
order). -/
def unaryTreeToRevWord {α : Type} [Fintype α] [DecidableEq α] :
    RankedTree (unaryAlpha α) → List α
  | RankedTree.node none _ => []
  | RankedTree.node (some a) cs => a :: unaryTreeToRevWord (cs 0)

/-- Decodes a unary ranked tree back into its finite word `List α`. -/
def unaryTreeToWord {α : Type} [Fintype α] [DecidableEq α] (t : RankedTree (unaryAlpha α)) :
    List α :=
  (unaryTreeToRevWord t).reverse

/-- Left inverse on reversed words. -/
theorem unaryTreeToRevWord_revWordToUnaryTree {α : Type} [Fintype α] [DecidableEq α]
    (w : List α) : unaryTreeToRevWord (revWordToUnaryTree w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change a :: unaryTreeToRevWord (revWordToUnaryTree w) = a :: w
      rw [ih]

/-- Right inverse on unary trees. -/
theorem revWordToUnaryTree_unaryTreeToRevWord {α : Type} [Fintype α] [DecidableEq α]
    (t : RankedTree (unaryAlpha α)) : revWordToUnaryTree (unaryTreeToRevWord t) = t := by
  induction t with
  | node f cs ih =>
      cases f with
      | none =>
          simp only [unaryTreeToRevWord, revWordToUnaryTree]
          congr 1
          funext i
          exact i.elim0
      | some a =>
          simp only [unaryTreeToRevWord, revWordToUnaryTree, ih 0]
          congr 1
          funext i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          rfl

/-- `unaryTreeToWord` is a left inverse to `wordToUnaryTree`. -/
theorem unaryTreeToWord_wordToUnaryTree {α : Type} [Fintype α] [DecidableEq α] (w : List α) :
    unaryTreeToWord (wordToUnaryTree w) = w := by
  unfold unaryTreeToWord wordToUnaryTree
  rw [unaryTreeToRevWord_revWordToUnaryTree, List.reverse_reverse]

/-- `wordToUnaryTree` is a left inverse to `unaryTreeToWord`. -/
theorem wordToUnaryTree_unaryTreeToWord {α : Type} [Fintype α] [DecidableEq α]
    (t : RankedTree (unaryAlpha α)) : wordToUnaryTree (unaryTreeToWord t) = t := by
  unfold wordToUnaryTree unaryTreeToWord
  rw [List.reverse_reverse, revWordToUnaryTree_unaryTreeToRevWord]

/-- Embeds any `Mathlib.Computability.DFA α Q` (with executable acceptance predicate `acc`) as a
deterministic bottom-up tree automaton over `unaryAlpha α`. -/
def dfaToUnaryDTA {α Q : Type} [Fintype α] [DecidableEq α] (M : DFA α Q) (acc : Q → Bool) :
    DTA (unaryAlpha α) Q where
  step
    | none, _ => M.start
    | some a, qs => M.step (qs 0) a
  accept := acc

/-- Bottom-up evaluation of `dfaToUnaryDTA M acc` on `revWordToUnaryTree w` matches `M.eval` on
`w.reverse`. -/
theorem dfaToUnaryDTA_eval_rev {α Q : Type} [Fintype α] [DecidableEq α] (M : DFA α Q)
    (acc : Q → Bool) (w : List α) :
    (dfaToUnaryDTA M acc).eval (revWordToUnaryTree w) = M.eval w.reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [List.reverse_cons]
      change M.step ((dfaToUnaryDTA M acc).eval (revWordToUnaryTree w)) a =
        M.eval (w.reverse ++ [a])
      rw [ih]
      unfold DFA.eval
      rw [DFA.evalFrom_append_singleton]

/-- Bottom-up evaluation of `dfaToUnaryDTA M acc` on `wordToUnaryTree w` coincides with
`M.eval w`. -/
theorem dfaToUnaryDTA_eval {α Q : Type} [Fintype α] [DecidableEq α] (M : DFA α Q)
    (acc : Q → Bool) (w : List α) :
    (dfaToUnaryDTA M acc).eval (wordToUnaryTree w) = M.eval w := by
  unfold wordToUnaryTree
  rw [dfaToUnaryDTA_eval_rev, List.reverse_reverse]

/-- `dfaToUnaryDTA M acc` accepts `wordToUnaryTree w` iff `acc (M.eval w) = true`. -/
theorem dfaToUnaryDTA_accepts {α Q : Type} [Fintype α] [DecidableEq α] (M : DFA α Q)
    (acc : Q → Bool) (w : List α) :
    (dfaToUnaryDTA M acc).accepts (wordToUnaryTree w) ↔ acc (M.eval w) = true := by
  unfold DTA.accepts
  rw [dfaToUnaryDTA_eval]
  rfl

/-- Decidable equality on `PNP.FiniteAutomata.ListState words`. -/
instance listStateDecidableEq {α : Type} [DecidableEq α] :
    (words : List (List α)) → DecidableEq (ListState words)
  | [] => inferInstanceAs (DecidableEq Unit)
  | word :: words => by
      let _ : DecidableEq (ListState words) := listStateDecidableEq words
      exact inferInstanceAs (DecidableEq (WordState word × ListState words))

/-- Compiles a finite word list via `PNP.FiniteAutomata.compile` directly into a bottom-up unary
tree automaton. -/
def compiledListToUnaryDTA {α : Type} [Fintype α] [DecidableEq α] (words : List (List α)) :
    DTA (unaryAlpha α) (ListState words) :=
  dfaToUnaryDTA (compile words) (acceptState words)

/-- `compiledListToUnaryDTA words` accepts a unary tree `t` iff its decoded word lies in
`words`. -/
theorem compiledListToUnaryDTA_accepts {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) (t : RankedTree (unaryAlpha α)) :
    (compiledListToUnaryDTA words).accepts t ↔ unaryTreeToWord t ∈ words := by
  rw [← wordToUnaryTree_unaryTreeToWord t, compiledListToUnaryDTA, dfaToUnaryDTA_accepts,
    acceptState_iff, unaryTreeToWord_wordToUnaryTree]
  exact compile_accepts words (unaryTreeToWord t)

/-- **Live Bridge 1 (`bridge_finiteAutomata_unary_tree`):**
Every finite word list compiled by `PNP.FiniteAutomata.compile` embeds into a bottom-up `DTA`
over `unaryAlpha α` that:
1. recognizes exact membership `w ∈ words` on `wordToUnaryTree w` (agreeing with `decideWord`),
2. is certified finite by Thatcher–Wright's `decideDTAFinite`,
3. is certified empty by `decideDTAEmpty` iff `words = []`, and
4. lifts `PNP.FiniteDiagonal.language run p` to a recognizable unary tree language. -/
theorem bridge_finiteAutomata_unary_tree {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) :
    (∀ w, (compiledListToUnaryDTA words).accepts (wordToUnaryTree w) ↔ w ∈ words) ∧
    decideDTAFinite (compiledListToUnaryDTA words) = true ∧
    (decideDTAEmpty (compiledListToUnaryDTA words) = true ↔ words = []) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      IsRecognizable (fun t : RankedTree (unaryAlpha Bool) =>
        PNP.FiniteDiagonal.language run p (unaryTreeToWord t) = true)) := by
  refine ⟨fun w => by rw [compiledListToUnaryDTA_accepts, unaryTreeToWord_wordToUnaryTree],
    ?_, ?_, ?_⟩
  · rw [decideDTAFinite_iff]
    have hsub : {t | (compiledListToUnaryDTA words).accepts t} ⊆
        wordToUnaryTree '' {w | w ∈ words} := by
      intro t ht
      refine ⟨unaryTreeToWord t, (compiledListToUnaryDTA_accepts words t).mp ht,
        wordToUnaryTree_unaryTreeToWord t⟩
    exact (words.finite_toSet.image wordToUnaryTree).subset hsub
  · rw [decideDTAEmpty_iff]
    constructor
    · intro hempty
      cases words with
      | nil => rfl
      | cons w rest =>
          exfalso
          exact hempty (wordToUnaryTree w)
            ((compiledListToUnaryDTA_accepts (w :: rest) _).mpr
              (by rw [unaryTreeToWord_wordToUnaryTree]; exact List.mem_cons_self))
    · rintro rfl t ht
      have hmem := (compiledListToUnaryDTA_accepts [] t).mp ht
      cases hmem
  · intro run p
    let ws := (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
    refine ⟨ListState ws, inferInstance, inferInstance, compiledListToUnaryDTA ws, fun t => ?_⟩
    rw [compiledListToUnaryDTA_accepts]
    exact (PNP.FiniteDiagonal.language_support run p (unaryTreeToWord t)).symm

/-! ## Bridge 2: `PNP.ComputablePeanoProof` (Decidable `TreeMSO` vs. Peano Arithmetic) -/

/-- **Live Bridge 2 (`bridge_computablePeanoProof_vs_ws2s`):**
Contrasts the total decision procedures for finite-tree `TreeMSO` (`decideTreeMSOSat` and
`decideTreeMSOValid`, certified unconditionally by `tw68_ws2s_finite_tree_decidable`) against
Peano arithmetic in `PNP.ComputablePeanoProof`, where proof *verification* is primitive
recursive (`checkProofPeanoNat_iff`, `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`)
and theorem discovery relies on partial-recursive witness search (`search_program`). -/
theorem bridge_computablePeanoProof_vs_ws2s :
    (∀ (φ : TreeMSO 0),
      (decideTreeMSOSat φ = true ↔ φ.Sat) ∧
      (decideTreeMSOValid φ = true ↔ φ.Valid) ∧
      Nonempty (Decidable φ.Sat) ∧ Nonempty (Decidable φ.Valid)) ∧
    type_of% @checkProofPeanoNat_iff ∧
    type_of% @primrecRel_proof_peano ∧
    type_of% @checkProofBlueprint_eval_nat ∧
    type_of% @PNP.EffectiveWitnessSearch.search_program := by
  obtain ⟨_, _, hsat, hval, hdec⟩ := tw68_ws2s_finite_tree_decidable
  exact ⟨fun φ => ⟨hsat φ, hval φ, (hdec φ).1, (hdec φ).2⟩,
    @checkProofPeanoNat_iff, @primrecRel_proof_peano, @checkProofBlueprint_eval_nat,
    @PNP.EffectiveWitnessSearch.search_program⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` (Tower Growth & `DTA` Inside `DSPACE 1`) -/

/-- Exact state-count recurrences for `treeMSOToNDTA`: each negation applies the subset
construction (`2 ^ |Q|`), each disjunction sums the state counts, each existential quantifier
preserves the state count, and atomic formulas use `2`, `3`, or `4` states. -/
theorem treeMSOToNDTA_card_recurrences :
    (∀ {n : ℕ} (i j : Fin n), Fintype.card (treeMSOToNDTA (TreeMSO.sub i j)).Q = 2) ∧
    (∀ {n : ℕ} (i : Fin n), Fintype.card (treeMSOToNDTA (TreeMSO.sing i)).Q = 3) ∧
    (∀ {n : ℕ} (d : Bool) (i j : Fin n),
      Fintype.card (treeMSOToNDTA (TreeMSO.child d i j)).Q = 4) ∧
    (∀ {n : ℕ} (i j : Fin n), Fintype.card (treeMSOToNDTA (TreeMSO.pref i j)).Q = 4) ∧
    (∀ {n : ℕ} (φ : TreeMSO n),
      Fintype.card (treeMSOToNDTA (TreeMSO.not φ)).Q = 2 ^ Fintype.card (treeMSOToNDTA φ).Q) ∧
    (∀ {n : ℕ} (φ ψ : TreeMSO n),
      Fintype.card (treeMSOToNDTA (TreeMSO.or φ ψ)).Q =
        Fintype.card (treeMSOToNDTA φ).Q + Fintype.card (treeMSOToNDTA ψ).Q) ∧
    (∀ {n : ℕ} (φ : TreeMSO (n + 1)),
      Fintype.card (treeMSOToNDTA (TreeMSO.ex φ)).Q = Fintype.card (treeMSOToNDTA φ).Q) := by
  refine ⟨fun _ _ => Fintype.card_bool, fun _ => by change Fintype.card Count012 = 3; decide,
    fun _ _ _ => by change Fintype.card (Bool × Bool) = 4; decide,
    fun _ _ => by change Fintype.card (Bool × Bool) = 4; decide,
    fun _ => Fintype.card_finset, fun _ _ => Fintype.card_sum, fun _ => rfl⟩

/-- Compiles any unary binary `DTA (unaryAlpha Bool) Q` into a deterministic `TapeATM` that
evaluates `wordToUnaryTree x` in a single left-to-right pass (`|x| + 1` steps, `1` work cell). -/
def unaryDTAToTapeATM {Q : Type} (A : DTA (unaryAlpha Bool) Q) : TapeATM (Q ⊕ Bool) Unit where
  mode
    | Sum.inl _ => Mode.exist
    | Sum.inr true => Mode.acc
    | Sum.inr false => Mode.rej
  start := Sum.inl (A.step none Fin.elim0)
  blank := ()
  delta
    | Sum.inl q, some b, () => [(Sum.inl (A.step (some b) ![q]), (), Dir.right, Dir.stay)]
    | Sum.inl q, none, () => [(Sum.inr (A.accept q), (), Dir.stay, Dir.stay)]
    | Sum.inr _, _, _ => []

/-- `unaryDTAToTapeATM A` is deterministic. -/
theorem unaryDTAToTapeATM_isDet {Q : Type} (A : DTA (unaryAlpha Bool) Q) :
    (unaryDTAToTapeATM A).IsDet := by
  refine ⟨fun q => ?_, fun q a b => ?_⟩
  · cases q with
    | inl _ => simp [unaryDTAToTapeATM]
    | inr b => cases b <;> simp [unaryDTAToTapeATM]
  · cases q with
    | inl _ => cases a <;> simp [unaryDTAToTapeATM]
    | inr _ => simp [unaryDTAToTapeATM]

private theorem unaryDTAToTapeATM_space_reach {Q : Type} (A : DTA (unaryAlpha Bool) Q)
    (x : List Bool) :
    ∀ {n : ℕ} {c d : TCfg (Q ⊕ Bool) Unit},
      c.whead = 0 → c.tape.length ≤ 1 →
      ((unaryDTAToTapeATM A).toATM x).Reach n c d →
      d.whead = 0 ∧ d.tape.length ≤ 1 := by
  intro n c d hw ht hreach
  induction hreach with
  | refl _ => exact ⟨hw, ht⟩
  | @step c e _ _ _ hd _ ih =>
      simp only [TapeATM.toATM, List.mem_map] at hd
      obtain ⟨tr, htr, rfl⟩ := hd
      have htr' : tr.2.2.2 = Dir.stay := by
        cases hq : c.state with
        | inl q =>
            cases ha : x[c.ihead]? <;> simp [unaryDTAToTapeATM, hq, ha] at htr
            · rcases htr with rfl; rfl
            · rcases htr with rfl; rfl
        | inr b => simp [unaryDTAToTapeATM, hq] at htr
      have hw' : ((unaryDTAToTapeATM A).applyTr x.length c tr).whead = 0 := by
        simp [TapeATM.applyTr, htr', Dir.move, hw]
      have ht' : ((unaryDTAToTapeATM A).applyTr x.length c tr).tape.length ≤ 1 := by
        simp only [TapeATM.applyTr, writeAt_length, hw]
        omega
      exact ih hw' ht'

/-- `unaryDTAToTapeATM A` uses strictly `1` work cell (`O(1)` space) on every input. -/
theorem unaryDTAToTapeATM_spaceBound {Q : Type} (A : DTA (unaryAlpha Bool) Q) (x : List Bool) :
    ((unaryDTAToTapeATM A).toATM x).SpaceBound TCfg.size 1 (unaryDTAToTapeATM A).init := by
  intro n d hreach
  have h0 : (unaryDTAToTapeATM A).init.whead = 0 := rfl
  have h1 : (unaryDTAToTapeATM A).init.tape.length ≤ 1 := by simp [TapeATM.init]
  obtain ⟨hw, ht⟩ := unaryDTAToTapeATM_space_reach A x h0 h1 hreach
  simp only [TCfg.size, hw]
  omega

/-- State fold of a unary `DTA` along a word from an arbitrary starting state. -/
private def unaryFold {Q : Type} (A : DTA (unaryAlpha Bool) Q) : Q → List Bool → Q
  | q, [] => q
  | q, b :: bs => unaryFold A (A.step (some b) ![q]) bs

private theorem unaryFold_append_singleton {Q : Type} (A : DTA (unaryAlpha Bool) Q) (q : Q)
    (w : List Bool) (b : Bool) :
    unaryFold A q (w ++ [b]) = A.step (some b) ![unaryFold A q w] := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (A.step (some a) ![q])

private theorem unaryDTA_eval_eq_fold {Q : Type} (A : DTA (unaryAlpha Bool) Q) (w : List Bool) :
    A.eval (wordToUnaryTree w) = unaryFold A (A.step none Fin.elim0) w := by
  have hrev : ∀ u : List Bool,
      A.eval (revWordToUnaryTree u) = unaryFold A (A.step none Fin.elim0) u.reverse := by
    intro u
    induction u with
    | nil =>
        rw [revWordToUnaryTree, DTA.eval_node]
        simp only [List.reverse_nil, unaryFold]
        congr 1
        funext i
        exact i.elim0
    | cons a u ih =>
        rw [List.reverse_cons, unaryFold_append_singleton, ← ih, revWordToUnaryTree, DTA.eval_node]
        congr 1
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        rfl
  simpa [wordToUnaryTree] using hrev w.reverse

private theorem unaryDTAToTapeATM_eval_suffix {Q : Type} (A : DTA (unaryAlpha Bool) Q) :
    ∀ (v u : List Bool) (q : Q) (tape : List Unit),
      let c : TCfg (Q ⊕ Bool) Unit := ⟨Sum.inl q, u.length, 0, tape⟩
      ((unaryDTAToTapeATM A).toATM (u ++ v)).HaltsIn (v.length + 1) c ∧
      ((unaryDTAToTapeATM A).toATM (u ++ v)).eval (v.length + 1) c = A.accept (unaryFold A q v)
  | [], u, q, tape => by
      dsimp only
      have hnext : ((unaryDTAToTapeATM A).toATM (u ++ [])).next ⟨Sum.inl q, u.length, 0, tape⟩ =
          [⟨Sum.inr (A.accept q), min (u ++ []).length u.length, 0, writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, unaryDTAToTapeATM, TapeATM.applyTr, Dir.move]
      have hmode : ((unaryDTAToTapeATM A).toATM (u ++ [])).mode
          ⟨Sum.inl q, u.length, 0, tape⟩ = Mode.exist := rfl
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        cases A.accept q
        · exact Or.inr (by simp [TapeATM.toATM, unaryDTAToTapeATM])
        · exact Or.inl (by simp [TapeATM.toATM, unaryDTAToTapeATM])
      · simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          List.length_nil, unaryFold]
        cases A.accept q <;> simp [TapeATM.toATM, unaryDTAToTapeATM]
  | b :: v, u, q, tape => by
      dsimp only
      have hnext :
          ((unaryDTAToTapeATM A).toATM (u ++ b :: v)).next ⟨Sum.inl q, u.length, 0, tape⟩ =
          [⟨Sum.inl (A.step (some b) ![q]), u.length + 1, 0, writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, unaryDTAToTapeATM, TapeATM.applyTr, Dir.move]
      have hmode : ((unaryDTAToTapeATM A).toATM (u ++ b :: v)).mode
          ⟨Sum.inl q, u.length, 0, tape⟩ = Mode.exist := rfl
      have hrew : u ++ b :: v = (u ++ [b]) ++ v := by simp [List.append_assoc]
      have hlen : (u ++ [b]).length = u.length + 1 := by simp
      have ih := unaryDTAToTapeATM_eval_suffix A v (u ++ [b]) (A.step (some b) ![q])
        (writeAt () tape 0 ())
      dsimp only at ih
      rw [← hrew, hlen] at ih
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        exact ih.1
      · change ((unaryDTAToTapeATM A).toATM (u ++ b :: v)).eval ((v.length + 1) + 1)
            ⟨Sum.inl q, u.length, 0, tape⟩ = _
        simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false, unaryFold]
        exact ih.2

/-- Executable Boolean language of a unary binary `DTA` on bitstrings. -/
def unaryDTABool {Q : Type} (A : DTA (unaryAlpha Bool) Q) (x : List Bool) : Bool :=
  A.accept (A.eval (wordToUnaryTree x))

/-- `unaryDTAToTapeATM A` decides `unaryDTABool A` in linear time `|x| + 1`. -/
theorem unaryDTAToTapeATM_decidesInTime {Q : Type} (A : DTA (unaryAlpha Bool) Q) :
    (unaryDTAToTapeATM A).DecidesInTime (fun n => n + 1) (unaryDTABool A) := by
  intro x
  have h := unaryDTAToTapeATM_eval_suffix A x [] (A.step none Fin.elim0) []
  dsimp only at h
  rw [← unaryDTA_eval_eq_fold A x] at h
  simpa [TapeATM.init, unaryDTAToTapeATM, unaryDTABool] using h

/-- `unaryDTAToTapeATM A` decides `unaryDTABool A` in constant work space `1`. -/
theorem unaryDTAToTapeATM_decidesInSpace {Q : Type} (A : DTA (unaryAlpha Bool) Q) :
    (unaryDTAToTapeATM A).DecidesInSpace (fun _ => 1) (unaryDTABool A) := by
  intro x
  have hT := unaryDTAToTapeATM_decidesInTime A x
  exact ⟨⟨x.length + 1, hT.1⟩, unaryDTAToTapeATM_spaceBound A x,
    (unaryDTAToTapeATM_decidesInTime A).accepts_iff x⟩

/-- **Live Bridge 3 (`bridge_cks_dta_vs_alternation`):**
Every unary binary `DTA (unaryAlpha Bool) Q` compiles into `DTIME (n + 1)`, `DSPACE 1`,
`ALOGSPACE`, `PSPACE`, and `APTIME`, paired with the exact exponential negation recurrence of
`treeMSOToNDTA` and CKS's `APTIME = PSPACE`, `ALOGSPACE = P`, and `sigma_in_dspace`. -/
theorem bridge_cks_dta_vs_alternation {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : DTA (unaryAlpha Bool) Q) :
    DTIME (fun n => n + 1) (unaryDTABool A) ∧
    DSPACE (fun _ => 1) (unaryDTABool A) ∧
    ALOGSPACE (unaryDTABool A) ∧
    PSPACE (unaryDTABool A) ∧
    APTIME (unaryDTABool A) ∧
    type_of% @treeMSOToNDTA_card_recurrences ∧
    type_of% @aptime_pspace_simulations ∧
    type_of% @alogspace_p_simulations ∧
    type_of% @sigma_in_dspace := by
  have hDTIME : DTIME (fun n => n + 1) (unaryDTABool A) :=
    ⟨Q ⊕ Bool, Unit, inferInstance, inferInstance,
      unaryDTAToTapeATM A, unaryDTAToTapeATM_isDet A, unaryDTAToTapeATM_decidesInTime A⟩
  have hDSPACE : DSPACE (fun _ => 1) (unaryDTABool A) :=
    ⟨Q ⊕ Bool, Unit, inferInstance, inferInstance,
      unaryDTAToTapeATM A, unaryDTAToTapeATM_isDet A, unaryDTAToTapeATM_decidesInSpace A⟩
  have hALOG : ALOGSPACE (unaryDTABool A) := by
    refine ⟨1, Q ⊕ Bool, Unit, inferInstance, inferInstance, unaryDTAToTapeATM A, fun x => ?_⟩
    obtain ⟨hH, hS, hA⟩ := unaryDTAToTapeATM_decidesInSpace A x
    refine ⟨hH, spaceBound_mono (by dsimp only; omega) hS, hA⟩
  have hPSPACE : PSPACE (unaryDTABool A) :=
    ⟨fun _ => 1, ⟨1, fun _ => by dsimp only; omega⟩, hDSPACE⟩
  have hAPTIME : APTIME (unaryDTABool A) :=
    ⟨fun n => n + 1, ⟨1, fun n => by simp⟩, dtime_subset_atime hDTIME⟩
  exact ⟨hDTIME, hDSPACE, hALOG, hPSPACE, hAPTIME, @treeMSOToNDTA_card_recurrences,
    @aptime_pspace_simulations, @alogspace_p_simulations, @sigma_in_dspace⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` (Short-Witness `DTA` Decidability vs. `TQBF`) -/

/-- **Live Bridge 4 (`bridge_selfReduciblePSPACE`):**
Contrasts the short-witness decidability of finite tree automata (`decideDTAEmpty` `< |Q|`,
`decideDTAFinite` `[|Q|, 2·|Q|)`, `decideDTASubset`, `decideDTAEquiv`, and `PSPACE` membership
of unary `DTA` languages via Bridge 3) against self-reducible `PSPACE` (`qbfWord`,
`passesQBFLocalTests_iff_correct`, `inP_qbfWord_iff_qbfExists`,
`universal_one_sided_spoofing_barrier`, and `bstarQBF_collapsing`). -/
theorem bridge_selfReduciblePSPACE :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (A : DTA (unaryAlpha Bool) Q),
      PSPACE (unaryDTABool A) ∧
      (decideDTAEmpty A = true ↔ ∀ t, ¬ A.accepts t) ∧
      (decideDTAFinite A = true ↔ {t | A.accepts t}.Finite)) ∧
    type_of% @passesQBFLocalTests_iff_correct ∧
    type_of% @inP_qbfWord_iff_qbfExists ∧
    type_of% @universal_one_sided_spoofing_barrier ∧
    type_of% @bstarQBF_collapsing := by
  refine ⟨fun A => ?_, @passesQBFLocalTests_iff_correct, @inP_qbfWord_iff_qbfExists,
    @universal_one_sided_spoofing_barrier, @bstarQBF_collapsing⟩
  exact ⟨(bridge_cks_dta_vs_alternation A).2.2.2.1, decideDTAEmpty_iff A, decideDTAFinite_iff A⟩

/-! ## Bridge 5 & Master Atlas Capstone (`PNP.GrandBarrierSynthesis`) -/

/-- Master theorem bundle uniting all three Thatcher–Wright (1968) core modules with all five
live cross-module bridges across `PNP`. -/
structure TreeAutomataThatcherWright68AtlasPackage : Prop where
  -- Pillar 1: Ranked tree automata, subset determinization, Boolean closure, top-down gap.
  subset_accepts : type_of% @ndtaToDTA_accepts
  subset_card : type_of% @ndtaToDTA_card
  dta_complement : type_of% @complementDTA_accepts
  dta_inter : type_of% @interDTA_accepts
  dta_union : type_of% @unionDTA_accepts
  dta_diff : type_of% @diffDTA_accepts
  dta_symmDiff : type_of% @symmDiffDTA_accepts
  ndta_union : type_of% @unionNDTA_accepts
  topdown_strict_sep : type_of% @topDown_strict_subset_bottomUp
  -- Pillar 2: Tree Myhill–Nerode, tree pumping, and CFG parse trees.
  myhill_nerode : type_of% @tw68_tree_myhill_nerode
  pumping_lemma : type_of% @tw68_tree_pumping_lemma
  cfg_parse_trees : type_of% @tw68_cfg_parse_trees_regular
  -- Pillar 3: Three flagship theorems, equal-subtree sharpness, and concrete witnesses.
  flagship_boolean_equiv : type_of% @tw68_tree_automata_boolean_and_equiv
  flagship_decision_procs : type_of% @tw68_tree_decision_procedures
  flagship_ws2s_compiler : type_of% @tw68_ws2s_tree_automaton_compiler
  flagship_ws2s_decidable : type_of% @tw68_ws2s_finite_tree_decidable
  sharpness_equal_subtrees_mn : type_of% @equalSubtrees_not_recognizable
  sharpness_equal_subtrees_pump : type_of% @equalSubtrees_not_recognizable_by_pumping
  eval_bool_trees : type_of% @evalTreeDTA_accepts
  concrete_witnesses : type_of% @tw68_concrete_witnesses
  -- Pillar 4: Five live cross-module bridges in `PNP`.
  bridge_finite_automata : type_of% @bridge_finiteAutomata_unary_tree
  bridge_peano_vs_ws2s : type_of% @bridge_computablePeanoProof_vs_ws2s
  bridge_cks_alternation : type_of% @bridge_cks_dta_vs_alternation
  bridge_self_reducible_qbf : type_of% @bridge_selfReduciblePSPACE
  bridge_grand_barriers_constructive :
    type_of% @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way : type_of% @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way : type_of% @four_barrier_and_escape_route_synthesis

/-- **Grand Atlas Capstone (`tree_automata_thatcher_wright68_atlas`):**
Every field of `TreeAutomataThatcherWright68AtlasPackage` holds unconditionally. -/
theorem tree_automata_thatcher_wright68_atlas : TreeAutomataThatcherWright68AtlasPackage where
  subset_accepts := @ndtaToDTA_accepts
  subset_card := @ndtaToDTA_card
  dta_complement := @complementDTA_accepts
  dta_inter := @interDTA_accepts
  dta_union := @unionDTA_accepts
  dta_diff := @diffDTA_accepts
  dta_symmDiff := @symmDiffDTA_accepts
  ndta_union := @unionNDTA_accepts
  topdown_strict_sep := @topDown_strict_subset_bottomUp
  myhill_nerode := @tw68_tree_myhill_nerode
  pumping_lemma := @tw68_tree_pumping_lemma
  cfg_parse_trees := @tw68_cfg_parse_trees_regular
  flagship_boolean_equiv := @tw68_tree_automata_boolean_and_equiv
  flagship_decision_procs := @tw68_tree_decision_procedures
  flagship_ws2s_compiler := @tw68_ws2s_tree_automaton_compiler
  flagship_ws2s_decidable := @tw68_ws2s_finite_tree_decidable
  sharpness_equal_subtrees_mn := @equalSubtrees_not_recognizable
  sharpness_equal_subtrees_pump := @equalSubtrees_not_recognizable_by_pumping
  eval_bool_trees := @evalTreeDTA_accepts
  concrete_witnesses := @tw68_concrete_witnesses
  bridge_finite_automata := @bridge_finiteAutomata_unary_tree
  bridge_peano_vs_ws2s := @bridge_computablePeanoProof_vs_ws2s
  bridge_cks_alternation := @bridge_cks_dta_vs_alternation
  bridge_self_reducible_qbf := @bridge_selfReduciblePSPACE
  bridge_grand_barriers_constructive := @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way := @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way := @four_barrier_and_escape_route_synthesis

/-- Concrete instantiation of the `PNP.FiniteAutomata` unary-tree bridge on
`[[true], [true, false]]`: certified finite and nonempty by Thatcher–Wright's tree-automaton
decision procedures. -/
theorem tw68_finiteAutomata_concrete_bridge :
    decideDTAFinite (compiledListToUnaryDTA [[true], [true, false]]) = true ∧
    decideDTAEmpty (compiledListToUnaryDTA [[true], [true, false]]) = false ∧
    decideDTAEmpty (compiledListToUnaryDTA ([] : List (List Bool))) = true := by
  refine ⟨(bridge_finiteAutomata_unary_tree [[true], [true, false]]).2.1, ?_, ?_⟩
  · cases h : decideDTAEmpty (compiledListToUnaryDTA [[true], [true, false]])
    · rfl
    · exfalso
      have hnil := (bridge_finiteAutomata_unary_tree [[true], [true, false]]).2.2.1.mp h
      cases hnil
  · exact (bridge_finiteAutomata_unary_tree ([] : List (List Bool))).2.2.1.mpr rfl

end PNP.TreeAutomataThatcherWright68Atlas

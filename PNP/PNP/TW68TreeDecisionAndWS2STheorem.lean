/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TW68RankedTreeAutomataCore
import PNP.TW68TreeMyhillNerodeAndPumpingCore
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic

/-!
# Decision procedures for tree automata and the decidability of finite-tree MSO

This module proves the three headline results of J. W. Thatcher and J. B. Wright, *"Generalized
finite automata theory with an application to a decision problem of second-order logic"*
(*Mathematical Systems Theory* 2(1):57–81, 1968), on top of `PNP.TW68RankedTreeAutomataCore`
and `PNP.TW68TreeMyhillNerodeAndPumpingCore`.

## Contents

1. **`tw68_tree_automata_boolean_and_equiv`.** Nondeterministic and deterministic bottom-up
   automata recognize the same tree languages, deterministic top-down automata recognize
   strictly fewer, recognizable languages are closed under all Boolean operations, and the tree
   Myhill–Nerode theorem characterizes them.
2. **`tw68_tree_decision_procedures`.** Executable decision procedures, with correctness proofs,
   for emptiness (`decideDTAEmpty`), finiteness (`decideDTAFinite`), containment
   (`decideDTASubset`) and equivalence (`decideDTAEquiv`) of deterministic bottom-up automata.
   Emptiness iterates the reachable-state operator `|Q|` times; the proofs use the small-witness
   bounds "non-empty iff some accepted tree has height `< |Q|`" and "infinite iff some accepted
   tree has height in `[|Q|, 2·|Q|)`", both obtained from the tree pumping lemma.
3. **`tw68_ws2s_tree_automaton_compiler` and `tw68_ws2s_finite_tree_decidable`.** Monadic
   second-order logic over finite binary trees (`TreeMSO`) is compiled, formula by formula, into
   nondeterministic tree automata over trees whose nodes are labelled by bit vectors
   (`treeMSOToNDTA`): disjunction by automaton union, negation by the subset construction and
   complementation, and set quantification by projecting away one bit of the labels. The
   automaton accepts exactly the encodings of satisfying assignments
   (`treeMSOToNDTA_accepts_iff`), so satisfiability and validity are decidable by an emptiness
   test.

The module ends with sharpness results and concrete examples: the language of trees `f(t, t)`
with two equal subtrees is not recognizable, a two-state automaton evaluates Boolean expression
trees, and the decision procedures are run on explicit automata.

## The logic

Formulas of `TreeMSO n` have `n` free *set* variables, written as de Bruijn-style indices
`Fin n`. A model is a finite binary tree shape `s : BTree`; its nodes are the positions
`p : List Bool` (`false` = left child, `true` = right child) with `s.inDom p = true`, and an
assignment gives each variable a set of positions. The atomic formulas are

* `sub i j`: every node in `Xᵢ` is in `Xⱼ`;
* `sing i`: exactly one node is in `Xᵢ`;
* `child d i j`: some node in `Xᵢ` has its left (`d = false`) or right (`d = true`) child in `Xⱼ`;
* `pref i j`: some node in `Xᵢ` is a prefix of (an ancestor of, or equal to) some node in `Xⱼ`;

and formulas are closed under `not`, `or` and the set quantifier `ex`. First-order variables are
represented in the usual way by singleton sets: `x ∈ X` is `sub`, the child and prefix relations
between nodes are `child` and `pref` on singletons, and `TreeMSO.exNode` quantifies over nodes.

## Scope

The models are *finite* binary trees and set variables range over sets of nodes of the model.
This is the monadic second-order theory of finite binary trees, which is what Thatcher and
Wright's automata decide directly. The weak theory of the full infinite binary tree (`WS2S`
proper, where the finite sets may reach arbitrarily deep) needs one further padding-closure step
on the automata, and the theory `S2S` of the infinite binary tree with arbitrary sets (Rabin
1969) needs automata on infinite trees; neither is formalized here. The compiler's state count
grows by one exponential per negation; no lower bound on this blow-up is proved.
-/

namespace PNP.TW68TreeDecisionAndWS2STheorem

open PNP.TW68RankedTreeAutomataCore
open PNP.TW68TreeMyhillNerodeAndPumpingCore

/-! ## Flagship theorem 1: equivalences and Boolean closure -/

/-- **Flagship theorem 1 (Thatcher–Wright 1968).** For finite tree automata:

1. nondeterministic and deterministic bottom-up automata recognize the same languages, and the
   subset construction uses exactly `2 ^ |Q|` states;
2. every deterministic top-down language is bottom-up recognizable, but `{f(a, b), f(b, a)}` is
   bottom-up recognizable and not top-down recognizable;
3. recognizable languages are closed under complement, intersection, union, difference and
   symmetric difference;
4. a language is recognizable iff its contextual equivalence has finitely many classes, and the
   automaton of classes is minimal. -/
theorem tw68_tree_automata_boolean_and_equiv :
    (∀ (S : RankedAlphabet) (L : RankedTree S → Prop), IsNDRecognizable L ↔ IsRecognizable L) ∧
    (∀ (S : RankedAlphabet) (Q : Type) [Fintype Q] [DecidableEq Q] (A : NDTA S Q),
      (∀ t, (ndtaToDTA A).accepts t ↔ A.accepts t) ∧
      Fintype.card (Finset Q) = 2 ^ Fintype.card Q) ∧
    (∀ (S : RankedAlphabet) (L : RankedTree S → Prop),
      IsTopDownRecognizable L → IsRecognizable L) ∧
    (IsRecognizable abLang ∧ ¬ IsTopDownRecognizable abLang) ∧
    (∀ (S : RankedAlphabet) (L₁ L₂ : RankedTree S → Prop),
      IsRecognizable L₁ → IsRecognizable L₂ →
        IsRecognizable (fun t => ¬ L₁ t) ∧ IsRecognizable (fun t => L₁ t ∧ L₂ t) ∧
        IsRecognizable (fun t => L₁ t ∨ L₂ t) ∧ IsRecognizable (fun t => L₁ t ∧ ¬ L₂ t) ∧
        IsRecognizable (fun t => ¬ (L₁ t ↔ L₂ t))) ∧
    (∀ (S : RankedAlphabet) (L : RankedTree S → Prop),
      (IsRecognizable L ↔ Finite (NerodeClass L)) ∧
      (∀ t, (nerodeDTA L).accepts t ↔ L t) ∧
      (∀ (Q : Type) [Fintype Q] (A : DTA S Q), (∀ t, A.accepts t ↔ L t) →
        Nat.card (NerodeClass L) ≤ Fintype.card Q)) := by
  refine ⟨fun S L => isNDRecognizable_iff_isRecognizable L,
    fun S Q _ _ A => ⟨ndtaToDTA_accepts A, ndtaToDTA_card Q⟩,
    fun S L h => h.isRecognizable,
    ⟨topDown_strict_subset_bottomUp.2.2.1, topDown_strict_subset_bottomUp.2.2.2⟩,
    fun S L₁ L₂ h₁ h₂ => ⟨h₁.compl, h₁.inter h₂, h₁.union h₂, h₁.diff h₂, h₁.symmDiff h₂⟩,
    fun S L => ?_⟩
  obtain ⟨h1, h2, _, h4⟩ := tw68_tree_myhill_nerode L
  exact ⟨h1, h2, fun Q _ A hA => (h4 Q A hA).1⟩

/-! ## Emptiness -/

section Decision

variable {S : RankedAlphabet} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- `reachStates A n` is the set of states that `A` assigns to trees of height below `n`,
computed by `n` rounds of the bottom-up reachability operator starting from the empty set. -/
def reachStates (A : DTA S Q) : ℕ → Finset Q
  | 0 => ∅
  | n + 1 =>
      Finset.univ.filter fun q =>
        ∃ f : S.Sym, ∃ qs : Fin (S.arity f) → Q, (∀ i, qs i ∈ reachStates A n) ∧ A.step f qs = q

/-- `reachStates A n` contains exactly the states of trees of height below `n`. -/
theorem mem_reachStates (A : DTA S Q) (n : ℕ) (q : Q) :
    q ∈ reachStates A n ↔ ∃ t : RankedTree S, t.height < n ∧ A.eval t = q := by
  induction n generalizing q with
  | zero => simp [reachStates]
  | succ n ih =>
      simp only [reachStates, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, qs, hqs, rfl⟩
        have hex : ∀ i, ∃ t : RankedTree S, t.height < n ∧ A.eval t = qs i :=
          fun i => (ih (qs i)).mp (hqs i)
        choose ts hts using hex
        refine ⟨RankedTree.node f ts,
          (RankedTree.height_node_lt_succ_iff f ts n).mpr fun i => (hts i).1, ?_⟩
        rw [DTA.eval_node]
        congr 1
        funext i
        exact (hts i).2
      · rintro ⟨t, ht, rfl⟩
        cases t with
        | node f cs =>
            exact ⟨f, fun i => A.eval (cs i), fun i => (ih _).mpr
              ⟨cs i, (RankedTree.height_node_lt_succ_iff f cs n).mp ht i, rfl⟩, rfl⟩

/-- **Small witnesses.** Every state reached by some tree is reached by a tree of height below
`|Q|`: a higher tree can be shrunk by removing a pumpable context. -/
theorem exists_small_tree (A : DTA S Q) (t : RankedTree S) :
    ∃ t' : RankedTree S, t'.height < Fintype.card Q ∧ A.eval t' = A.eval t := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
      by_cases hlt : t.height < Fintype.card Q
      · exact ⟨t, hlt, rfl⟩
      · obtain ⟨C₁, C₂, u, ht, hC₂, _, hk⟩ := exists_pump_eval A t (by omega)
        have h0 := hk 0
        rw [TreeContext.plug_iter_zero] at h0
        have hsize : (C₁.plug u).size < n := by
          rw [← hn, ht, TreeContext.size_plug, TreeContext.size_plug, TreeContext.size_plug]
          have := TreeContext.height_le_extraSize C₂
          omega
        obtain ⟨t', ht', he⟩ := ih _ hsize (C₁.plug u) rfl
        exact ⟨t', ht', he.trans h0⟩

/-- After `|Q|` rounds the reachable-state computation has found every reachable state. -/
theorem mem_reachStates_card (A : DTA S Q) (q : Q) :
    q ∈ reachStates A (Fintype.card Q) ↔ ∃ t : RankedTree S, A.eval t = q := by
  rw [mem_reachStates]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact exists_small_tree A t

/-- **Fixed point within `|Q|` rounds.** Further rounds of the reachable-state computation add
nothing. -/
theorem reachStates_stable (A : DTA S Q) (k : ℕ) :
    reachStates A (Fintype.card Q + k) = reachStates A (Fintype.card Q) := by
  ext q
  rw [mem_reachStates, mem_reachStates_card]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t', ht', he⟩ := exists_small_tree A t
    exact ⟨t', by omega, he⟩

/-- **Emptiness test.** Computes the reachable states in `|Q|` rounds and checks that none of
them is accepting. -/
def decideDTAEmpty (A : DTA S Q) : Bool :=
  decide (∀ q ∈ reachStates A (Fintype.card Q), A.accept q = false)

/-- `decideDTAEmpty` is correct: it returns `true` exactly when no tree is accepted. -/
theorem decideDTAEmpty_iff (A : DTA S Q) : decideDTAEmpty A = true ↔ ∀ t, ¬ A.accepts t := by
  unfold decideDTAEmpty DTA.accepts
  rw [decide_eq_true_eq]
  constructor
  · intro h t
    rw [h _ ((mem_reachStates_card A _).mpr ⟨t, rfl⟩)]
    simp
  · intro h q hq
    obtain ⟨t, rfl⟩ := (mem_reachStates_card A q).mp hq
    simpa using h t

/-- `decideDTAEmpty` returns `false` exactly when some tree is accepted. -/
theorem decideDTAEmpty_eq_false_iff (A : DTA S Q) :
    decideDTAEmpty A = false ↔ ∃ t, A.accepts t := by
  rw [← Bool.not_eq_true, decideDTAEmpty_iff]
  simp

/-- **Non-emptiness has small witnesses:** `L(A) ≠ ∅` iff `A` accepts a tree of height below
`|Q|`. -/
theorem dta_nonempty_iff_small (A : DTA S Q) :
    (∃ t, A.accepts t) ↔ ∃ t : RankedTree S, t.height < Fintype.card Q ∧ A.accepts t := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨t', ht', he⟩ := exists_small_tree A t
    refine ⟨t', ht', ?_⟩
    unfold DTA.accepts at ht ⊢
    rw [he]
    exact ht
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

/-! ## Finiteness -/

/-- Over a finite ranked alphabet there are finitely many trees of bounded height. -/
theorem finite_height_lt (S : RankedAlphabet) (n : ℕ) :
    {t : RankedTree S | t.height < n}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
      have : Finite {t : RankedTree S | t.height < n} := ih.to_subtype
      let g : (Σ f : S.Sym, Fin (S.arity f) → {t : RankedTree S | t.height < n}) →
          RankedTree S := fun x => RankedTree.node x.1 fun i => (x.2 i).1
      refine (Set.finite_range g).subset ?_
      rintro ⟨f, cs⟩ ht
      rw [Set.mem_ofPred_eq, RankedTree.height_node_lt_succ_iff] at ht
      exact ⟨⟨f, fun i => ⟨cs i, ht i⟩⟩, rfl⟩

/-- An accepted tree of height at least `|Q|` can be shrunk to an accepted tree whose height
lies in the window `[|Q|, 2·|Q|)`. -/
theorem exists_window_tree (A : DTA S Q) (t : RankedTree S) (hacc : A.accepts t)
    (hh : Fintype.card Q ≤ t.height) :
    ∃ t' : RankedTree S, A.accepts t' ∧ Fintype.card Q ≤ t'.height ∧
      t'.height < 2 * Fintype.card Q := by
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
      by_cases hlt : t.height < 2 * Fintype.card Q
      · exact ⟨t, hacc, hh, hlt⟩
      · obtain ⟨C₁, C₂, u, ht, hC₂, hheight, hk⟩ := exists_pump_eval A t hh
        have h0 := hk 0
        rw [TreeContext.plug_iter_zero] at h0
        have hsize : (C₁.plug u).size < n := by
          rw [← hn, ht, TreeContext.size_plug, TreeContext.size_plug, TreeContext.size_plug]
          have := TreeContext.height_le_extraSize C₂
          omega
        have hH : Fintype.card Q ≤ (C₁.plug u).height := by
          have e1 := TreeContext.height_plug C₁ (C₂.plug u)
          have e2 := TreeContext.height_plug C₁ u
          rw [← ht] at e1
          omega
        have hacc' : A.accepts (C₁.plug u) := by
          unfold DTA.accepts at hacc ⊢
          rw [h0]
          exact hacc
        exact ih _ hsize (C₁.plug u) hacc' hH rfl

/-- An automaton that accepts a tree of height at least `|Q|` accepts infinitely many trees,
obtained by pumping. -/
theorem infinite_of_tall (A : DTA S Q) (t : RankedTree S) (hacc : A.accepts t)
    (hh : Fintype.card Q ≤ t.height) : {t | A.accepts t}.Infinite := by
  obtain ⟨C₁, C₂, u, _, hC₂, _, hk⟩ := tw68_tree_pumping_lemma A t hacc hh
  have hsize : ∀ k, (C₁.plug ((C₂.iter k).plug u)).size =
      C₁.extraSize + (k * C₂.extraSize + u.size) := by
    intro k
    rw [TreeContext.size_plug, TreeContext.size_plug, TreeContext.extraSize_iter]
  have hpos : 0 < C₂.extraSize := by
    have := TreeContext.height_le_extraSize C₂
    omega
  refine Set.infinite_of_injective_forall_mem (f := fun k => C₁.plug ((C₂.iter k).plug u)) ?_ hk
  intro k k' hkk
  have h := congrArg RankedTree.size hkk
  simp only [hsize] at h
  exact Nat.eq_of_mul_eq_mul_right hpos (by omega)

/-- **Finiteness has bounded witnesses:** `L(A)` is infinite iff `A` accepts a tree whose height
lies in `[|Q|, 2·|Q|)`. -/
theorem dta_infinite_iff (A : DTA S Q) :
    {t | A.accepts t}.Infinite ↔
      ∃ t : RankedTree S, Fintype.card Q ≤ t.height ∧ t.height < 2 * Fintype.card Q ∧
        A.accepts t := by
  constructor
  · intro hinf
    have htall : ∃ t, A.accepts t ∧ Fintype.card Q ≤ t.height := by
      by_contra hno
      refine hinf ((finite_height_lt S (Fintype.card Q)).subset fun t ht => ?_)
      by_contra hge
      exact hno ⟨t, ht, Nat.le_of_not_lt hge⟩
    obtain ⟨t, hacc, hh⟩ := htall
    obtain ⟨t', h1, h2, h3⟩ := exists_window_tree A t hacc hh
    exact ⟨t', h2, h3, h1⟩
  · rintro ⟨t, hh, _, hacc⟩
    exact infinite_of_tall A t hacc hh

/-- The automaton that tracks the height of a tree, capped at `hi`, and accepts the trees whose
height lies in the window `[lo, hi)`. -/
def heightWindowDTA (S : RankedAlphabet) (lo hi : ℕ) : DTA S (Fin (hi + 1)) where
  step _ hs :=
    ⟨min hi (Finset.univ.sup fun i => (hs i : ℕ) + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  accept h := decide (lo ≤ (h : ℕ) ∧ (h : ℕ) < hi)

/-- The state of `heightWindowDTA` is the height of the tree, capped at `hi`. -/
theorem heightWindowDTA_eval (lo hi : ℕ) (t : RankedTree S) :
    ((heightWindowDTA S lo hi).eval t : ℕ) = min hi t.height := by
  induction t with
  | node f cs ih =>
      rw [DTA.eval_node]
      change min hi (Finset.univ.sup fun i => ((heightWindowDTA S lo hi).eval (cs i) : ℕ) + 1) =
        min hi (RankedTree.node f cs).height
      simp only [ih]
      rw [RankedTree.height_node]
      refine eq_of_forall_ge_iff fun c => ?_
      rw [min_le_iff, min_le_iff, Finset.sup_le_iff, Finset.sup_le_iff]
      by_cases hc : hi ≤ c
      · simp [hc]
      · refine or_congr Iff.rfl (forall_congr' fun i => forall_congr' fun _ => ?_)
        omega

/-- `heightWindowDTA` accepts exactly the trees with height in `[lo, hi)`. -/
theorem heightWindowDTA_accepts (lo hi : ℕ) (t : RankedTree S) :
    (heightWindowDTA S lo hi).accepts t ↔ lo ≤ t.height ∧ t.height < hi := by
  change decide (lo ≤ ((heightWindowDTA S lo hi).eval t : ℕ) ∧
    ((heightWindowDTA S lo hi).eval t : ℕ) < hi) = true ↔ _
  rw [decide_eq_true_eq, heightWindowDTA_eval]
  omega

/-- **Finiteness test.** Intersects `A` with the automaton for the height window `[|Q|, 2·|Q|)`
and tests the result for emptiness. -/
def decideDTAFinite (A : DTA S Q) : Bool :=
  decideDTAEmpty (interDTA A (heightWindowDTA S (Fintype.card Q) (2 * Fintype.card Q)))

/-- `decideDTAFinite` is correct: it returns `true` exactly when finitely many trees are
accepted. -/
theorem decideDTAFinite_iff (A : DTA S Q) :
    decideDTAFinite A = true ↔ {t | A.accepts t}.Finite := by
  unfold decideDTAFinite
  rw [decideDTAEmpty_iff, ← Set.not_infinite, dta_infinite_iff]
  constructor
  · rintro h ⟨t, h1, h2, h3⟩
    exact h t ((interDTA_accepts _ _ t).mpr ⟨h3, (heightWindowDTA_accepts _ _ t).mpr ⟨h1, h2⟩⟩)
  · intro h t ht
    obtain ⟨h3, hw⟩ := (interDTA_accepts _ _ t).mp ht
    obtain ⟨h1, h2⟩ := (heightWindowDTA_accepts _ _ t).mp hw
    exact h ⟨t, h1, h2, h3⟩

/-- `decideDTAFinite` returns `false` exactly when some accepted tree has height in
`[|Q|, 2·|Q|)`. -/
theorem decideDTAFinite_eq_false_iff (A : DTA S Q) :
    decideDTAFinite A = false ↔
      ∃ t : RankedTree S, Fintype.card Q ≤ t.height ∧ t.height < 2 * Fintype.card Q ∧
        A.accepts t := by
  rw [← Bool.not_eq_true, decideDTAFinite_iff, Set.not_finite, dta_infinite_iff]

end Decision

/-! ## Containment and equivalence -/

section Compare

variable {S : RankedAlphabet} {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
  [DecidableEq Q₂]

/-- **Containment test:** is every tree accepted by `A` also accepted by `B`? Tests the
difference automaton for emptiness. -/
def decideDTASubset (A : DTA S Q₁) (B : DTA S Q₂) : Bool := decideDTAEmpty (diffDTA A B)

/-- **Equivalence test:** do `A` and `B` accept the same trees? Tests the symmetric-difference
automaton for emptiness. -/
def decideDTAEquiv (A : DTA S Q₁) (B : DTA S Q₂) : Bool := decideDTAEmpty (symmDiffDTA A B)

/-- `decideDTASubset` is correct. -/
theorem decideDTASubset_iff (A : DTA S Q₁) (B : DTA S Q₂) :
    decideDTASubset A B = true ↔ ∀ t, A.accepts t → B.accepts t := by
  unfold decideDTASubset
  rw [decideDTAEmpty_iff]
  refine forall_congr' fun t => ?_
  rw [diffDTA_accepts]
  constructor
  · intro h ha
    by_contra hb
    exact h ⟨ha, hb⟩
  · rintro h ⟨ha, hb⟩
    exact hb (h ha)

/-- `decideDTAEquiv` is correct. -/
theorem decideDTAEquiv_iff (A : DTA S Q₁) (B : DTA S Q₂) :
    decideDTAEquiv A B = true ↔ ∀ t, A.accepts t ↔ B.accepts t := by
  unfold decideDTAEquiv
  rw [decideDTAEmpty_iff]
  refine forall_congr' fun t => ?_
  rw [symmDiffDTA_accepts, not_not]

/-- **Flagship theorem 2 (decision procedures).** For deterministic bottom-up tree automata
`A` and `B` with finitely many states, each of the four classical problems is decided by an
executable procedure:

1. *emptiness*: `decideDTAEmpty A` holds iff `A` accepts no tree, and `A` accepts some tree iff
   it accepts one of height below `|Q|`;
2. *finiteness*: `decideDTAFinite A` holds iff `A` accepts finitely many trees, and `A` accepts
   infinitely many trees iff it accepts one whose height lies in `[|Q|, 2·|Q|)`;
3. *containment*: `decideDTASubset A B` holds iff every tree accepted by `A` is accepted by `B`;
4. *equivalence*: `decideDTAEquiv A B` holds iff `A` and `B` accept the same trees. -/
theorem tw68_tree_decision_procedures (A : DTA S Q₁) (B : DTA S Q₂) :
    (decideDTAEmpty A = true ↔ ∀ t, ¬ A.accepts t) ∧
    ((∃ t, A.accepts t) ↔ ∃ t : RankedTree S, t.height < Fintype.card Q₁ ∧ A.accepts t) ∧
    (decideDTAFinite A = true ↔ {t | A.accepts t}.Finite) ∧
    ({t | A.accepts t}.Infinite ↔
      ∃ t : RankedTree S, Fintype.card Q₁ ≤ t.height ∧ t.height < 2 * Fintype.card Q₁ ∧
        A.accepts t) ∧
    (decideDTASubset A B = true ↔ ∀ t, A.accepts t → B.accepts t) ∧
    (decideDTAEquiv A B = true ↔ ∀ t, A.accepts t ↔ B.accepts t) :=
  ⟨decideDTAEmpty_iff A, dta_nonempty_iff_small A, decideDTAFinite_iff A, dta_infinite_iff A,
    decideDTASubset_iff A B, decideDTAEquiv_iff A B⟩

end Compare

/-! ## Finite-tree Monadic Second-Order Logic (`TreeMSO`) -/

/-- Unlabeled finite full binary trees: each node is either a leaf or has a left and a right
child. -/
inductive BTree : Type
  | leaf : BTree
  | node (l r : BTree) : BTree
  deriving DecidableEq

namespace BTree

/-- Executable domain membership: `s.inDom p = true` iff the bit path `p` (`false` = left,
`true` = right) addresses a node of `s`. -/
def inDom : BTree → List Bool → Bool
  | leaf, [] => true
  | leaf, _ :: _ => false
  | node _ _, [] => true
  | node l _, false :: p => l.inDom p
  | node _ r, true :: p => r.inDom p

/-- The root `[]` belongs to every tree. -/
@[simp] theorem inDom_nil (s : BTree) : s.inDom [] = true := by
  cases s <;> rfl

/-- A leaf has no proper child paths. -/
@[simp] theorem inDom_leaf_cons (b : Bool) (p : List Bool) :
    BTree.leaf.inDom (b :: p) = false := rfl

/-- Left-child path in a binary node. -/
@[simp] theorem inDom_node_false (l r : BTree) (p : List Bool) :
    (BTree.node l r).inDom (false :: p) = l.inDom p := rfl

/-- Right-child path in a binary node. -/
@[simp] theorem inDom_node_true (l r : BTree) (p : List Bool) :
    (BTree.node l r).inDom (true :: p) = r.inDom p := rfl

end BTree

/-- Arity of a binary-tree node kind: `0` for leaves (`false`), `2` for binary nodes (`true`). -/
@[reducible] def binArity : Bool → ℕ
  | false => 0
  | true => 2

/-- The ranked alphabet of finite binary trees whose nodes are annotated by `n` Boolean
variables (`false` = leaf of arity `0`, `true` = internal binary node of arity `2`). -/
@[reducible] def binTreeAlpha (n : ℕ) : RankedAlphabet where
  Sym := Bool × (Fin n → Bool)
  arity f := binArity f.1

/-- Extracts the underlying unlabeled binary tree shape from a tuple-labeled tree. -/
def decodeShape {n : ℕ} : RankedTree (binTreeAlpha n) → BTree
  | RankedTree.node ⟨false, _⟩ _ => BTree.leaf
  | RankedTree.node ⟨true, _⟩ cs => BTree.node (decodeShape (cs 0)) (decodeShape (cs 1))

/-- Reads the `i`-th variable bit at position `p` of a tuple-labeled tree (returning `false`
outside the domain). -/
def decodeBit {n : ℕ} : RankedTree (binTreeAlpha n) → Fin n → List Bool → Bool
  | RankedTree.node ⟨false, v⟩ _, i, [] => v i
  | RankedTree.node ⟨false, _⟩ _, _, _ :: _ => false
  | RankedTree.node ⟨true, v⟩ _, i, [] => v i
  | RankedTree.node ⟨true, _⟩ cs, i, false :: p => decodeBit (cs 0) i p
  | RankedTree.node ⟨true, _⟩ cs, i, true :: p => decodeBit (cs 1) i p

/-- Decodes the set assignment of all `n` free variables from a tuple-labeled tree. -/
def decodeEnv {n : ℕ} (t : RankedTree (binTreeAlpha n)) (i : Fin n) : Set (List Bool) :=
  {p | decodeBit t i p = true}

/-- Any position where `decodeBit` is `true` lies inside the tree's domain. -/
theorem decodeBit_imp_inDom {n : ℕ} (t : RankedTree (binTreeAlpha n)) (i : Fin n)
    (p : List Bool) (h : decodeBit t i p = true) : (decodeShape t).inDom p = true := by
  induction t generalizing p with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false =>
          cases p with
          | nil => rfl
          | cons d p' => simp [decodeBit] at h
      | true =>
          cases p with
          | nil => rfl
          | cons d p' =>
              cases d with
              | false => exact ih 0 p' h
              | true => exact ih 1 p' h

/-- Encodes a finite binary tree shape and an assignment of `n` sets as a tuple-labeled ranked
tree. -/
noncomputable def encodeTree {n : ℕ} (s : BTree) (env : Fin n → Set (List Bool)) :
    RankedTree (binTreeAlpha n) :=
  match s with
  | BTree.leaf =>
      RankedTree.node ⟨false, fun i => @decide ([] ∈ env i) (Classical.propDecidable _)⟩ Fin.elim0
  | BTree.node l r =>
      RankedTree.node ⟨true, fun i => @decide ([] ∈ env i) (Classical.propDecidable _)⟩
        ![encodeTree l (fun i => {p | false :: p ∈ env i}),
          encodeTree r (fun i => {p | true :: p ∈ env i})]

/-- `encodeTree` preserves the tree shape. -/
theorem decodeShape_encodeTree {n : ℕ} (s : BTree) (env : Fin n → Set (List Bool)) :
    decodeShape (encodeTree s env) = s := by
  induction s generalizing env with
  | leaf => rfl
  | node l r ihl ihr =>
      simp only [encodeTree, decodeShape, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [ihl, ihr]

/-- `encodeTree` faithfully records set membership at every domain position. -/
theorem decodeBit_encodeTree {n : ℕ} (s : BTree) (env : Fin n → Set (List Bool))
    (i : Fin n) (p : List Bool) :
    decodeBit (encodeTree s env) i p = true ↔ s.inDom p = true ∧ p ∈ env i := by
  induction s generalizing env p with
  | leaf =>
      cases p with
      | nil => simp [encodeTree, decodeBit]
      | cons d p' => simp [encodeTree, decodeBit]
  | node l r ihl ihr =>
      cases p with
      | nil => simp [encodeTree, decodeBit]
      | cons d p' =>
          cases d with
          | false =>
              simp only [encodeTree, decodeBit, Matrix.cons_val_zero, BTree.inDom_node_false]
              simpa using ihl (fun j => {q | false :: q ∈ env j}) p'
          | true =>
              simp only [encodeTree, decodeBit, Matrix.cons_val_one, BTree.inDom_node_true]
              simpa using ihr (fun j => {q | true :: q ∈ env j}) p'

/-- Drops variable `0` from every node label of a tuple-labeled tree. -/
def dropHeadTree {n : ℕ} : RankedTree (binTreeAlpha (n + 1)) → RankedTree (binTreeAlpha n)
  | RankedTree.node ⟨b, v⟩ cs => RankedTree.node ⟨b, Fin.tail v⟩ fun i => dropHeadTree (cs i)

/-- Dropping variable `0` preserves the tree shape. -/
theorem decodeShape_dropHeadTree {n : ℕ} (t : RankedTree (binTreeAlpha (n + 1))) :
    decodeShape (dropHeadTree t) = decodeShape t := by
  induction t with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false => rfl
      | true => simp only [dropHeadTree, decodeShape, ih 0, ih 1]

/-- Dropping variable `0` shifts all remaining variable indices down by one. -/
theorem decodeBit_dropHeadTree {n : ℕ} (t : RankedTree (binTreeAlpha (n + 1)))
    (i : Fin n) (p : List Bool) :
    decodeBit (dropHeadTree t) i p = decodeBit t i.succ p := by
  induction t generalizing p with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false =>
          cases p with
          | nil => rfl
          | cons d p' => rfl
      | true =>
          cases p with
          | nil => rfl
          | cons d p' =>
              cases d with
              | false => exact ih 0 p'
              | true => exact ih 1 p'

/-- Prepends a new variable `X` (as index `0`) onto every node label of a tuple-labeled tree. -/
noncomputable def addBit {n : ℕ} (X : Set (List Bool)) :
    RankedTree (binTreeAlpha n) → RankedTree (binTreeAlpha (n + 1))
  | RankedTree.node ⟨false, v⟩ _ =>
      RankedTree.node ⟨false, Fin.cons (@decide ([] ∈ X) (Classical.propDecidable _)) v⟩ Fin.elim0
  | RankedTree.node ⟨true, v⟩ cs =>
      RankedTree.node ⟨true, Fin.cons (@decide ([] ∈ X) (Classical.propDecidable _)) v⟩
        ![addBit {p | false :: p ∈ X} (cs 0), addBit {p | true :: p ∈ X} (cs 1)]

/-- Prepending a bit and then dropping it recovers the original tree verbatim. -/
theorem dropHeadTree_addBit {n : ℕ} (X : Set (List Bool)) (t : RankedTree (binTreeAlpha n)) :
    dropHeadTree (addBit X t) = t := by
  induction t generalizing X with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false =>
          simp only [addBit, dropHeadTree]
          congr 1
          funext i
          exact i.elim0
      | true =>
          simp only [addBit, dropHeadTree]
          congr 1
          funext i
          revert i
          refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
          · simpa using ih 0 {p | false :: p ∈ X}
          · simpa using ih 1 {p | true :: p ∈ X}

/-- Bit `0` of `addBit X t` matches membership in `X` on the domain of `t`. -/
theorem decodeBit_addBit_zero {n : ℕ} (X : Set (List Bool)) (t : RankedTree (binTreeAlpha n))
    (p : List Bool) :
    decodeBit (addBit X t) 0 p = true ↔ (decodeShape t).inDom p = true ∧ p ∈ X := by
  induction t generalizing X p with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false =>
          cases p with
          | nil => simp [addBit, decodeBit, decodeShape]
          | cons d p' => simp [addBit, decodeBit, decodeShape]
      | true =>
          cases p with
          | nil => simp [addBit, decodeBit, decodeShape]
          | cons d p' =>
              cases d with
              | false =>
                  simp only [addBit, decodeBit, decodeShape, Matrix.cons_val_zero,
                    BTree.inDom_node_false]
                  simpa using ih 0 {q | false :: q ∈ X} p'
              | true =>
                  simp only [addBit, decodeBit, decodeShape, Matrix.cons_val_one,
                    BTree.inDom_node_true]
                  simpa using ih 1 {q | true :: q ∈ X} p'

/-! ### Syntax and semantics of `TreeMSO` -/

/-- Formulas of monadic second-order logic over finite binary trees, with `n` free set
variables (`Fin n`). First-order variables are encoded as singleton sets via `sing`. -/
inductive TreeMSO : ℕ → Type
  | sub {n : ℕ} (i j : Fin n) : TreeMSO n
  | sing {n : ℕ} (i : Fin n) : TreeMSO n
  | child {n : ℕ} (d : Bool) (i j : Fin n) : TreeMSO n
  | pref {n : ℕ} (i j : Fin n) : TreeMSO n
  | not {n : ℕ} (φ : TreeMSO n) : TreeMSO n
  | or {n : ℕ} (φ ψ : TreeMSO n) : TreeMSO n
  | ex {n : ℕ} (φ : TreeMSO (n + 1)) : TreeMSO n

namespace TreeMSO

/-- Derived conjunction. -/
def and {n : ℕ} (φ ψ : TreeMSO n) : TreeMSO n := not (or (not φ) (not ψ))

/-- Derived implication. -/
def imp {n : ℕ} (φ ψ : TreeMSO n) : TreeMSO n := or (not φ) ψ

/-- Derived universal second-order quantifier. -/
def all {n : ℕ} (φ : TreeMSO (n + 1)) : TreeMSO n := not (ex (not φ))

/-- Derived element-of-set predicate `x ∈ X` (for singleton variable `x`). -/
def mem {n : ℕ} (x X : Fin n) : TreeMSO n := sub x X

/-- Derived first-order existential quantifier over nodes of the binary tree. -/
def exNode {n : ℕ} (φ : TreeMSO (n + 1)) : TreeMSO n := ex (and (sing 0) φ)

/-- Derived first-order universal quantifier over nodes of the binary tree. -/
def allNode {n : ℕ} (φ : TreeMSO (n + 1)) : TreeMSO n := all (imp (sing 0) φ)

/-- Satisfaction of a `TreeMSO` formula on a finite binary tree `s` under set assignment `env`. -/
def holds : {n : ℕ} → BTree → (Fin n → Set (List Bool)) → TreeMSO n → Prop
  | _, s, env, sub i j => ∀ p, s.inDom p = true → p ∈ env i → p ∈ env j
  | _, s, env, sing i => ∃! p, s.inDom p = true ∧ p ∈ env i
  | _, s, env, child d i j =>
      ∃ p, s.inDom p = true ∧ s.inDom (p ++ [d]) = true ∧ p ∈ env i ∧ (p ++ [d]) ∈ env j
  | _, s, env, pref i j =>
      ∃ p q, s.inDom p = true ∧ s.inDom q = true ∧ p <+: q ∧ p ∈ env i ∧ q ∈ env j
  | _, s, env, not φ => ¬ holds s env φ
  | _, s, env, or φ ψ => holds s env φ ∨ holds s env ψ
  | _, s, env, ex φ => ∃ X : Set (List Bool), holds s (Fin.cons X env) φ

/-- Satisfaction depends on the set assignment only on positions inside the tree's domain. -/
theorem holds_congr {n : ℕ} {s : BTree} {env₁ env₂ : Fin n → Set (List Bool)}
    (h : ∀ i p, s.inDom p = true → (p ∈ env₁ i ↔ p ∈ env₂ i)) (φ : TreeMSO n) :
    φ.holds s env₁ ↔ φ.holds s env₂ := by
  induction φ with
  | sub i j =>
      exact forall_congr' fun p => imp_congr_right fun hp => imp_congr (h i p hp) (h j p hp)
  | sing i =>
      exact existsUnique_congr fun p => and_congr_right fun hp => h i p hp
  | child d i j =>
      exact exists_congr fun p => and_congr_right fun hp => and_congr_right fun hpd =>
        and_congr (h i p hp) (h j (p ++ [d]) hpd)
  | pref i j =>
      exact exists_congr fun p => exists_congr fun q => and_congr_right fun hp =>
        and_congr_right fun hq => and_congr_right fun _ => and_congr (h i p hp) (h j q hq)
  | not φ ih => exact not_congr (ih h)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ h) (ih₂ h)
  | ex φ ih =>
      refine exists_congr fun X => ih fun k p hp => ?_
      refine Fin.cases Iff.rfl (fun i => h i p hp) k

/-- A closed `TreeMSO` sentence is satisfiable if it holds on some finite binary tree. -/
def Sat (φ : TreeMSO 0) : Prop := ∃ s : BTree, φ.holds s Fin.elim0

/-- A closed `TreeMSO` sentence is valid if it holds on every finite binary tree. -/
def Valid (φ : TreeMSO 0) : Prop := ∀ s : BTree, φ.holds s Fin.elim0

end TreeMSO

/-! ### Projection and atomic automata for `TreeMSO` -/

/-- Projection of a nondeterministic tree automaton over `n + 1` Boolean annotations to `n`
annotations by existentially guessing variable `0` at every node. -/
def projectNDTA {n : ℕ} {Q : Type} (A : NDTA (binTreeAlpha (n + 1)) Q) :
    NDTA (binTreeAlpha n) Q where
  step := fun ⟨b, v⟩ qs q =>
    A.step ⟨b, Fin.cons false v⟩ qs q || A.step ⟨b, Fin.cons true v⟩ qs q
  accept := A.accept

/-- A projected automaton reaches state `q` on `t` iff the original automaton reaches `q` on some
lift `t'` whose projection is `t`. -/
theorem projectNDTA_reaches {n : ℕ} {Q : Type} (A : NDTA (binTreeAlpha (n + 1)) Q)
    (t : RankedTree (binTreeAlpha n)) (q : Q) :
    (projectNDTA A).Reaches t q ↔
      ∃ t' : RankedTree (binTreeAlpha (n + 1)), dropHeadTree t' = t ∧ A.Reaches t' q := by
  induction t generalizing q with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      rw [NDTA.reaches_node]
      constructor
      · rintro ⟨qs, hqs, hstep⟩
        have hex : ∀ i, ∃ t', dropHeadTree t' = cs i ∧ A.Reaches t' (qs i) :=
          fun i => (ih i (qs i)).mp (hqs i)
        choose cs' hcs' using hex
        simp only [projectNDTA, Bool.or_eq_true] at hstep
        rcases hstep with h0 | h1
        · refine ⟨RankedTree.node ⟨b, Fin.cons false v⟩ cs', ?_,
            ⟨qs, fun i => (hcs' i).2, h0⟩⟩
          simp only [dropHeadTree]
          congr 1
          funext i
          exact (hcs' i).1
        · refine ⟨RankedTree.node ⟨b, Fin.cons true v⟩ cs', ?_,
            ⟨qs, fun i => (hcs' i).2, h1⟩⟩
          simp only [dropHeadTree]
          congr 1
          funext i
          exact (hcs' i).1
      · rintro ⟨t', hdrop, hreach⟩
        cases t' with
        | node f' cs' =>
            rcases f' with ⟨b', v'⟩
            simp only [dropHeadTree] at hdrop
            injection hdrop with hf' hcs'
            have hb : b' = b := congrArg Prod.fst hf'
            have hv : Fin.tail v' = v := congrArg Prod.snd hf'
            subst hb
            have hcsEq : ∀ i, dropHeadTree (cs' i) = cs i :=
              fun i => congrFun (eq_of_heq hcs') i
            rw [NDTA.reaches_node] at hreach
            obtain ⟨qs, hqs, hstep⟩ := hreach
            have hv' : v' = Fin.cons (v' 0) v := by
              rw [← hv]
              exact (Fin.cons_self_tail v').symm
            refine ⟨qs, fun i => (ih i (qs i)).mpr ⟨cs' i, hcsEq i, hqs i⟩, ?_⟩
            simp only [projectNDTA, Bool.or_eq_true]
            cases hbit : v' 0 with
            | false =>
                left
                rw [hv', hbit] at hstep
                exact hstep
            | true =>
                right
                rw [hv', hbit] at hstep
                exact hstep

/-- A projected automaton accepts `t` iff the original automaton accepts some lift `t'`. -/
theorem projectNDTA_accepts {n : ℕ} {Q : Type} (A : NDTA (binTreeAlpha (n + 1)) Q)
    (t : RankedTree (binTreeAlpha n)) :
    (projectNDTA A).accepts t ↔
      ∃ t' : RankedTree (binTreeAlpha (n + 1)), dropHeadTree t' = t ∧ A.accepts t' := by
  unfold NDTA.accepts
  constructor
  · rintro ⟨q, hq, hacc⟩
    obtain ⟨t', hdrop, hq'⟩ := (projectNDTA_reaches A t q).mp hq
    exact ⟨t', hdrop, q, hq', hacc⟩
  · rintro ⟨t', hdrop, q, hq', hacc⟩
    exact ⟨q, (projectNDTA_reaches A t q).mpr ⟨t', hdrop, hq'⟩, hacc⟩

/-- Two-state `DTA` checking `Xᵢ ⊆ Xⱼ` at every node of a binary tree. -/
def subDTA {n : ℕ} (i j : Fin n) : DTA (binTreeAlpha n) Bool where
  step
    | ⟨false, v⟩, _ => !v i || v j
    | ⟨true, v⟩, qs => qs 0 && qs 1 && (!v i || v j)
  accept b := b

/-- `subDTA i j` accepts `t` iff every node in `Xᵢ` is in `Xⱼ`. -/
theorem subDTA_accepts {n : ℕ} (i j : Fin n) (t : RankedTree (binTreeAlpha n)) :
    (subDTA i j).accepts t ↔
      (TreeMSO.sub i j).holds (decodeShape t) (decodeEnv t) := by
  unfold DTA.accepts TreeMSO.holds decodeEnv
  change (subDTA i j).eval t = true ↔ _
  induction t with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false =>
          rw [DTA.eval_node]
          simp only [subDTA, decodeShape, Bool.or_eq_true, Bool.not_eq_true']
          constructor
          · intro h p hp hpi
            cases p with
            | nil =>
                simp only [Set.mem_ofPred_eq, decodeBit] at hpi ⊢
                rcases h with h0 | h1
                · rw [h0] at hpi; cases hpi
                · exact h1
            | cons d p' => simp [BTree.inDom] at hp
          · intro h
            cases hvi : v i with
            | false => left; rfl
            | true =>
                right
                have := h [] rfl (by simpa [decodeBit] using hvi)
                simpa [decodeBit] using this
      | true =>
          rw [DTA.eval_node]
          simp only [subDTA, decodeShape, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          constructor
          · rintro ⟨⟨hl, hr⟩, hroot⟩ p hp hpi
            cases p with
            | nil =>
                simp only [Set.mem_ofPred_eq, decodeBit] at hpi ⊢
                rcases hroot with h0 | h1
                · rw [h0] at hpi; cases hpi
                · exact h1
            | cons d p' =>
                cases d with
                | false => exact (ih 0).mp hl p' hp hpi
                | true => exact (ih 1).mp hr p' hp hpi
          · intro h
            refine ⟨⟨(ih 0).mpr fun p hp hpi => h (false :: p) hp hpi,
              (ih 1).mpr fun p hp hpi => h (true :: p) hp hpi⟩, ?_⟩
            cases hvi : v i with
            | false => left; rfl
            | true =>
                right
                have := h [] rfl (by simpa [decodeBit] using hvi)
                simpa [decodeBit] using this

/-- Three-element cardinality counter: `0`, `1`, or `≥ 2`. -/
inductive Count012 : Type
  | zero
  | one
  | many
  deriving DecidableEq

instance : Fintype Count012 where
  elems := {Count012.zero, Count012.one, Count012.many}
  complete x := by cases x <;> simp

/-- Saturating addition on `Count012`. -/
def Count012.add : Count012 → Count012 → Count012
  | zero, c => c
  | c, zero => c
  | _, _ => many

/-- Three-state `DTA` checking that `Xᵢ` contains exactly one node. -/
def singDTA {n : ℕ} (i : Fin n) : DTA (binTreeAlpha n) Count012 where
  step
    | ⟨false, v⟩, _ => if v i then Count012.one else Count012.zero
    | ⟨true, v⟩, qs =>
        Count012.add (if v i then Count012.one else Count012.zero) (Count012.add (qs 0) (qs 1))
  accept c := decide (c = Count012.one)

/-- Exact characterization of all three states of `singDTA`. -/
private theorem singDTA_eval_spec {n : ℕ} (i : Fin n) (t : RankedTree (binTreeAlpha n)) :
    ((singDTA i).eval t = Count012.zero ↔ ∀ p, decodeBit t i p = false) ∧
    ((singDTA i).eval t = Count012.one ↔ ∃! p, decodeBit t i p = true) ∧
    ((singDTA i).eval t = Count012.many ↔
      ∃ p q, p ≠ q ∧ decodeBit t i p = true ∧ decodeBit t i q = true) := by
  induction t with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false =>
          have heval : (singDTA i).eval (RankedTree.node ⟨false, v⟩ cs) =
              if v i then Count012.one else Count012.zero := rfl
          rw [heval]
          cases hvi : v i with
          | false =>
              have h0 : ∀ p, decodeBit (RankedTree.node ⟨false, v⟩ cs) i p = false := by
                intro p; cases p <;> simp [decodeBit, hvi]
              simp only [Bool.false_eq_true, ↓reduceIte, true_iff, reduceCtorEq, false_iff]
              refine ⟨h0, ?_, ?_⟩
              · rintro ⟨p, hp, _⟩; rw [h0 p] at hp; cases hp
              · rintro ⟨p, _, _, hp, _⟩; rw [h0 p] at hp; cases hp
          | true =>
              have hnil : decodeBit (RankedTree.node ⟨false, v⟩ cs) i [] = true := by
                simp [decodeBit, hvi]
              have hcons : ∀ d p, decodeBit (RankedTree.node ⟨false, v⟩ cs) i (d :: p) = false :=
                fun _ _ => rfl
              simp only [↓reduceIte, true_iff, reduceCtorEq, false_iff]
              refine ⟨?_, ?_, ?_⟩
              · intro h; have := h []; rw [hnil] at this; cases this
              · refine ⟨[], hnil, fun p hp => ?_⟩
                cases p with
                | nil => rfl
                | cons d p' => rw [hcons] at hp; cases hp
              · rintro ⟨p, q, hne, hp, hq⟩
                cases p with
                | nil =>
                    cases q with
                    | nil => exact hne rfl
                    | cons d q' => rw [hcons] at hq; cases hq
                | cons d p' => rw [hcons] at hp; cases hp
      | true =>
          obtain ⟨hl0, hl1, hl2⟩ := ih 0
          obtain ⟨hr0, hr1, hr2⟩ := ih 1
          have hstep : (singDTA i).eval (RankedTree.node ⟨true, v⟩ cs) =
              Count012.add (if v i then Count012.one else Count012.zero)
                (Count012.add ((singDTA i).eval (cs 0)) ((singDTA i).eval (cs 1))) := rfl
          have hbit_nil : decodeBit (RankedTree.node ⟨true, v⟩ cs) i [] = v i := rfl
          have hbit_l : ∀ p, decodeBit (RankedTree.node ⟨true, v⟩ cs) i (false :: p) =
              decodeBit (cs 0) i p := fun _ => rfl
          have hbit_r : ∀ p, decodeBit (RankedTree.node ⟨true, v⟩ cs) i (true :: p) =
              decodeBit (cs 1) i p := fun _ => rfl
          have hdisj : ∀ (c : Count012),
              (c = Count012.zero → ∀ p, decodeBit (RankedTree.node ⟨true, v⟩ cs) i p = false) ∧
              (c = Count012.one → ∃! p, decodeBit (RankedTree.node ⟨true, v⟩ cs) i p = true) ∧
              (c = Count012.many →
                ∃ p q, p ≠ q ∧ decodeBit (RankedTree.node ⟨true, v⟩ cs) i p = true ∧
                  decodeBit (RankedTree.node ⟨true, v⟩ cs) i q = true) →
              (c = Count012.zero ↔ ∀ p, decodeBit (RankedTree.node ⟨true, v⟩ cs) i p = false) ∧
              (c = Count012.one ↔ ∃! p, decodeBit (RankedTree.node ⟨true, v⟩ cs) i p = true) ∧
              (c = Count012.many ↔
                ∃ p q, p ≠ q ∧ decodeBit (RankedTree.node ⟨true, v⟩ cs) i p = true ∧
                  decodeBit (RankedTree.node ⟨true, v⟩ cs) i q = true) := by
            intro c ⟨f0, f1, f2⟩
            refine ⟨⟨f0, fun h => ?_⟩, ⟨f1, fun h => ?_⟩, ⟨f2, fun h => ?_⟩⟩
            · cases hc : c with
              | zero => rfl
              | one =>
                  obtain ⟨p, hp, _⟩ := f1 hc
                  rw [h p] at hp; cases hp
              | many =>
                  obtain ⟨p, _, _, hp, _⟩ := f2 hc
                  rw [h p] at hp; cases hp
            · cases hc : c with
              | zero =>
                  obtain ⟨p, hp, _⟩ := h
                  rw [f0 hc p] at hp; cases hp
              | one => rfl
              | many =>
                  obtain ⟨p, q, hne, hp, hq⟩ := f2 hc
                  obtain ⟨r, _, hr⟩ := h
                  exact absurd ((hr p hp).trans (hr q hq).symm) hne
            · cases hc : c with
              | zero =>
                  obtain ⟨p, _, _, hp, _⟩ := h
                  rw [f0 hc p] at hp; cases hp
              | one =>
                  obtain ⟨p, q, hne, hp, hq⟩ := h
                  obtain ⟨r, _, hr⟩ := f1 hc
                  exact absurd ((hr p hp).trans (hr q hq).symm) hne
              | many => rfl
          apply hdisj
          rw [hstep]
          cases hvi : v i <;> cases hcl : (singDTA i).eval (cs 0) <;>
            cases hcr : (singDTA i).eval (cs 1) <;> simp only [Count012.add, Bool.false_eq_true,
              ↓reduceIte, reduceCtorEq, IsEmpty.forall_iff, true_and, and_true, forall_true_left]
          · intro p
            cases p with
            | nil => exact hvi
            | cons d p' =>
                cases d with
                | false => exact hl0.mp hcl p'
                | true => exact hr0.mp hcr p'
          · obtain ⟨q, hq, hqu⟩ := hr1.mp hcr
            refine ⟨true :: q, hq, fun p hp => ?_⟩
            cases p with
            | nil => rw [hbit_nil, hvi] at hp; cases hp
            | cons d p' =>
                cases d with
                | false => rw [hbit_l, hl0.mp hcl] at hp; cases hp
                | true => rw [hqu p' hp]
          · obtain ⟨p, q, hne, hp, hq⟩ := hr2.mp hcr
            exact ⟨true :: p, true :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩
          · obtain ⟨p, hp, hpu⟩ := hl1.mp hcl
            refine ⟨false :: p, hp, fun q hq => ?_⟩
            cases q with
            | nil => rw [hbit_nil, hvi] at hq; cases hq
            | cons d q' =>
                cases d with
                | false => rw [hpu q' hq]
                | true => rw [hbit_r, hr0.mp hcr] at hq; cases hq
          · obtain ⟨p, hp, _⟩ := hl1.mp hcl
            obtain ⟨q, hq, _⟩ := hr1.mp hcr
            exact ⟨false :: p, true :: q, by simp, hp, hq⟩
          · obtain ⟨p, q, hne, hp, hq⟩ := hr2.mp hcr
            exact ⟨true :: p, true :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩
          · obtain ⟨p, q, hne, hp, hq⟩ := hl2.mp hcl
            exact ⟨false :: p, false :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩
          · obtain ⟨p, q, hne, hp, hq⟩ := hl2.mp hcl
            exact ⟨false :: p, false :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩
          · obtain ⟨p, q, hne, hp, hq⟩ := hl2.mp hcl
            exact ⟨false :: p, false :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩
          · refine ⟨[], hvi, fun p hp => ?_⟩
            cases p with
            | nil => rfl
            | cons d p' =>
                cases d with
                | false => rw [hbit_l, hl0.mp hcl] at hp; cases hp
                | true => rw [hbit_r, hr0.mp hcr] at hp; cases hp
          · obtain ⟨q, hq, _⟩ := hr1.mp hcr
            exact ⟨[], true :: q, by simp, hvi, hq⟩
          · obtain ⟨p, q, hne, hp, hq⟩ := hr2.mp hcr
            exact ⟨true :: p, true :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩
          · obtain ⟨p, hp, _⟩ := hl1.mp hcl
            exact ⟨[], false :: p, by simp, hvi, hp⟩
          · obtain ⟨p, hp, _⟩ := hl1.mp hcl
            exact ⟨[], false :: p, by simp, hvi, hp⟩
          · obtain ⟨p, hp, _⟩ := hl1.mp hcl
            exact ⟨[], false :: p, by simp, hvi, hp⟩
          · obtain ⟨p, q, hne, hp, hq⟩ := hl2.mp hcl
            exact ⟨false :: p, false :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩
          · obtain ⟨p, q, hne, hp, hq⟩ := hl2.mp hcl
            exact ⟨false :: p, false :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩
          · obtain ⟨p, q, hne, hp, hq⟩ := hl2.mp hcl
            exact ⟨false :: p, false :: q, fun h => hne (List.cons.inj h).2, hp, hq⟩

/-- `singDTA i` accepts `t` iff `Xᵢ` is a singleton node set in `t`. -/
theorem singDTA_accepts {n : ℕ} (i : Fin n) (t : RankedTree (binTreeAlpha n)) :
    (singDTA i).accepts t ↔ (TreeMSO.sing i).holds (decodeShape t) (decodeEnv t) := by
  unfold DTA.accepts TreeMSO.holds decodeEnv
  change decide ((singDTA i).eval t = Count012.one) = true ↔ _
  rw [decide_eq_true_eq, (singDTA_eval_spec i t).2.1]
  refine existsUnique_congr fun p => ?_
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨decodeBit_imp_inDom t i p h, h⟩, fun h => h.2⟩

/-- Four-state `DTA` checking that some node in `Xᵢ` has its `d`-child (`false` = left,
`true` = right) in `Xⱼ`. Its state is `(found, rootInJ)`. -/
def childDTA {n : ℕ} (d : Bool) (i j : Fin n) : DTA (binTreeAlpha n) (Bool × Bool) where
  step
    | ⟨false, v⟩, _ => (false, v j)
    | ⟨true, v⟩, qs =>
        ((qs 0).1 || (qs 1).1 || (v i && if d then (qs 1).2 else (qs 0).2), v j)
  accept q := q.1

/-- Exact characterization of both state bits of `childDTA`. -/
private theorem childDTA_eval_spec {n : ℕ} (d : Bool) (i j : Fin n)
    (t : RankedTree (binTreeAlpha n)) :
    (((childDTA d i j).eval t).1 = true ↔
      ∃ p, decodeBit t i p = true ∧ decodeBit t j (p ++ [d]) = true) ∧
    (((childDTA d i j).eval t).2 = decodeBit t j []) := by
  induction t with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false =>
          rw [DTA.eval_node]
          refine ⟨?_, rfl⟩
          simp only [childDTA, Bool.false_eq_true, false_iff]
          rintro ⟨p, _, hpd⟩
          cases p with
          | nil => simp [decodeBit] at hpd
          | cons _ _ => simp [decodeBit] at hpd
      | true =>
          obtain ⟨hl1, hl2⟩ := ih 0
          obtain ⟨hr1, hr2⟩ := ih 1
          refine ⟨?_, rfl⟩
          change (((childDTA d i j).eval (cs 0)).1 || ((childDTA d i j).eval (cs 1)).1 ||
            (v i && if d then ((childDTA d i j).eval (cs 1)).2 else
              ((childDTA d i j).eval (cs 0)).2)) = true ↔ _
          simp only [Bool.or_eq_true, Bool.and_eq_true]
          constructor
          · rintro ((hl | hr) | ⟨hvi, hchild⟩)
            · obtain ⟨p, hp, hpd⟩ := hl1.mp hl
              exact ⟨false :: p, hp, hpd⟩
            · obtain ⟨p, hp, hpd⟩ := hr1.mp hr
              exact ⟨true :: p, hp, hpd⟩
            · refine ⟨[], hvi, ?_⟩
              cases d with
              | false => simpa [decodeBit, hl2] using hchild
              | true => simpa [decodeBit, hr2] using hchild
          · rintro ⟨p, hp, hpd⟩
            cases p with
            | nil =>
                right
                refine ⟨hp, ?_⟩
                cases d with
                | false => simpa [decodeBit, hl2] using hpd
                | true => simpa [decodeBit, hr2] using hpd
            | cons e p' =>
                cases e with
                | false => exact Or.inl (Or.inl (hl1.mpr ⟨p', hp, hpd⟩))
                | true => exact Or.inl (Or.inr (hr1.mpr ⟨p', hp, hpd⟩))

/-- `childDTA d i j` accepts `t` iff some node in `Xᵢ` has its `d`-child in `Xⱼ`. -/
theorem childDTA_accepts {n : ℕ} (d : Bool) (i j : Fin n) (t : RankedTree (binTreeAlpha n)) :
    (childDTA d i j).accepts t ↔
      (TreeMSO.child d i j).holds (decodeShape t) (decodeEnv t) := by
  unfold DTA.accepts TreeMSO.holds decodeEnv
  change ((childDTA d i j).eval t).1 = true ↔ _
  rw [(childDTA_eval_spec d i j t).1]
  refine exists_congr fun p => ?_
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨decodeBit_imp_inDom t i p h1,
      decodeBit_imp_inDom t j (p ++ [d]) h2, h1, h2⟩,
    fun ⟨_, _, h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Four-state `DTA` checking that some node in `Xᵢ` is a prefix of (ancestor of, or equal to)
some node in `Xⱼ`. Its state is `(found, hasJ)`. -/
def prefDTA {n : ℕ} (i j : Fin n) : DTA (binTreeAlpha n) (Bool × Bool) where
  step
    | ⟨false, v⟩, _ => (v i && v j, v j)
    | ⟨true, v⟩, qs =>
        let hasJ := v j || (qs 0).2 || (qs 1).2
        ((qs 0).1 || (qs 1).1 || (v i && hasJ), hasJ)
  accept q := q.1

/-- Exact characterization of both state bits of `prefDTA`. -/
private theorem prefDTA_eval_spec {n : ℕ} (i j : Fin n) (t : RankedTree (binTreeAlpha n)) :
    (((prefDTA i j).eval t).1 = true ↔
      ∃ p q, p <+: q ∧ decodeBit t i p = true ∧ decodeBit t j q = true) ∧
    (((prefDTA i j).eval t).2 = true ↔ ∃ q, decodeBit t j q = true) := by
  induction t with
  | node f cs ih =>
      rcases f with ⟨b, v⟩
      cases b with
      | false =>
          rw [DTA.eval_node]
          simp only [prefDTA, Bool.and_eq_true]
          constructor
          · constructor
            · rintro ⟨hi, hj⟩
              exact ⟨[], [], List.nil_prefix, hi, hj⟩
            · rintro ⟨p, q, _, hp, hq⟩
              cases p with
              | nil =>
                  cases q with
                  | nil => exact ⟨hp, hq⟩
                  | cons _ _ => simp [decodeBit] at hq
              | cons _ _ => simp [decodeBit] at hp
          · constructor
            · intro hj; exact ⟨[], hj⟩
            · rintro ⟨q, hq⟩
              cases q with
              | nil => exact hq
              | cons _ _ => simp [decodeBit] at hq
      | true =>
          obtain ⟨hl1, hl2⟩ := ih 0
          obtain ⟨hr1, hr2⟩ := ih 1
          have hhasJ : (v j || ((prefDTA i j).eval (cs 0)).2 || ((prefDTA i j).eval (cs 1)).2) =
              true ↔ ∃ q, decodeBit (RankedTree.node ⟨true, v⟩ cs) j q = true := by
            simp only [Bool.or_eq_true]
            constructor
            · rintro ((hj | hl) | hr)
              · exact ⟨[], hj⟩
              · obtain ⟨q, hq⟩ := hl2.mp hl
                exact ⟨false :: q, hq⟩
              · obtain ⟨q, hq⟩ := hr2.mp hr
                exact ⟨true :: q, hq⟩
            · rintro ⟨q, hq⟩
              cases q with
              | nil => exact Or.inl (Or.inl hq)
              | cons d q' =>
                  cases d with
                  | false => exact Or.inl (Or.inr (hl2.mpr ⟨q', hq⟩))
                  | true => exact Or.inr (hr2.mpr ⟨q', hq⟩)
          refine ⟨?_, hhasJ⟩
          change (((prefDTA i j).eval (cs 0)).1 || ((prefDTA i j).eval (cs 1)).1 ||
            (v i && (v j || ((prefDTA i j).eval (cs 0)).2 ||
              ((prefDTA i j).eval (cs 1)).2))) = true ↔ _
          simp only [Bool.or_eq_true, Bool.and_eq_true]
          constructor
          · rintro ((hl | hr) | ⟨hvi, hj⟩)
            · obtain ⟨p, q, hpq, hp, hq⟩ := hl1.mp hl
              exact ⟨false :: p, false :: q, List.cons_prefix_cons.mpr ⟨rfl, hpq⟩, hp, hq⟩
            · obtain ⟨p, q, hpq, hp, hq⟩ := hr1.mp hr
              exact ⟨true :: p, true :: q, List.cons_prefix_cons.mpr ⟨rfl, hpq⟩, hp, hq⟩
            · obtain ⟨q, hq⟩ := hhasJ.mp (by simpa [Bool.or_eq_true] using hj)
              exact ⟨[], q, List.nil_prefix, hvi, hq⟩
          · rintro ⟨p, q, hpq, hp, hq⟩
            cases p with
            | nil =>
                right
                exact ⟨hp, by simpa [Bool.or_eq_true] using hhasJ.mpr ⟨q, hq⟩⟩
            | cons d p' =>
                cases q with
                | nil =>
                    obtain ⟨r, hr⟩ := hpq
                    cases hr
                | cons e q' =>
                    obtain ⟨rfl, hpq'⟩ := List.cons_prefix_cons.mp hpq
                    cases d with
                    | false => exact Or.inl (Or.inl (hl1.mpr ⟨p', q', hpq', hp, hq⟩))
                    | true => exact Or.inl (Or.inr (hr1.mpr ⟨p', q', hpq', hp, hq⟩))

/-- `prefDTA i j` accepts `t` iff some node in `Xᵢ` is a prefix of some node in `Xⱼ`. -/
theorem prefDTA_accepts {n : ℕ} (i j : Fin n) (t : RankedTree (binTreeAlpha n)) :
    (prefDTA i j).accepts t ↔
      (TreeMSO.pref i j).holds (decodeShape t) (decodeEnv t) := by
  unfold DTA.accepts TreeMSO.holds decodeEnv
  change ((prefDTA i j).eval t).1 = true ↔ _
  rw [(prefDTA_eval_spec i j t).1]
  refine exists_congr fun p => exists_congr fun q => ?_
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hpq, h1, h2⟩ => ⟨decodeBit_imp_inDom t i p h1,
      decodeBit_imp_inDom t j q h2, hpq, h1, h2⟩,
    fun ⟨_, _, hpq, h1, h2⟩ => ⟨hpq, h1, h2⟩⟩

/-! ### The `TreeMSO`-to-`NDTA` compiler and decidability -/

/-- A bundled finite-state nondeterministic bottom-up tree automaton, carrying its state space
and `Fintype`/`DecidableEq` instances. -/
structure FiniteNDTA (S : RankedAlphabet) : Type 1 where
  -- State space.
  Q : Type
  -- Finiteness of states.
  [fintypeQ : Fintype Q]
  -- Decidable equality on states.
  [decEqQ : DecidableEq Q]
  -- Underlying automaton.
  aut : NDTA S Q

attribute [instance] FiniteNDTA.fintypeQ FiniteNDTA.decEqQ

/-- **Thatcher–Wright compiler (`treeMSOToNDTA`).** Compiles every `TreeMSO` formula into an
executable finite-state nondeterministic tree automaton over tuple-labeled binary trees:

* atomic formulas compile to explicit `2`-, `3`-, or `4`-state automata;
* negation compiles via subset determinization `ndtaToDTA` followed by `complementDTA`;
* disjunction compiles via `unionNDTA`;
* second-order existential quantification compiles via projection `projectNDTA`. -/
def treeMSOToNDTA : {n : ℕ} → TreeMSO n → FiniteNDTA (binTreeAlpha n)
  | _, TreeMSO.sub i j => ⟨Bool, (subDTA i j).toNDTA⟩
  | _, TreeMSO.sing i => ⟨Count012, (singDTA i).toNDTA⟩
  | _, TreeMSO.child d i j => ⟨Bool × Bool, (childDTA d i j).toNDTA⟩
  | _, TreeMSO.pref i j => ⟨Bool × Bool, (prefDTA i j).toNDTA⟩
  | _, TreeMSO.not φ =>
      let M := treeMSOToNDTA φ
      ⟨Finset M.Q, (complementDTA (ndtaToDTA M.aut)).toNDTA⟩
  | _, TreeMSO.or φ ψ =>
      let M₁ := treeMSOToNDTA φ
      let M₂ := treeMSOToNDTA ψ
      ⟨M₁.Q ⊕ M₂.Q, unionNDTA M₁.aut M₂.aut⟩
  | _, TreeMSO.ex φ =>
      let M := treeMSOToNDTA φ
      ⟨M.Q, projectNDTA M.aut⟩

/-- **Compiler correctness.** For every formula `φ` and tuple-labeled tree `t`, the compiled
automaton accepts `t` iff `φ` holds on the decoded tree shape and set assignment. -/
theorem treeMSOToNDTA_accepts_iff :
    ∀ {n : ℕ} (φ : TreeMSO n) (t : RankedTree (binTreeAlpha n)),
      (treeMSOToNDTA φ).aut.accepts t ↔ φ.holds (decodeShape t) (decodeEnv t)
  | _, TreeMSO.sub i j, t => (DTA.toNDTA_accepts _ t).trans (subDTA_accepts i j t)
  | _, TreeMSO.sing i, t => (DTA.toNDTA_accepts _ t).trans (singDTA_accepts i t)
  | _, TreeMSO.child d i j, t => (DTA.toNDTA_accepts _ t).trans (childDTA_accepts d i j t)
  | _, TreeMSO.pref i j, t => (DTA.toNDTA_accepts _ t).trans (prefDTA_accepts i j t)
  | _, TreeMSO.not φ, t => by
      simp only [treeMSOToNDTA, TreeMSO.holds]
      rw [DTA.toNDTA_accepts, complementDTA_accepts, ndtaToDTA_accepts,
        treeMSOToNDTA_accepts_iff φ t]
  | _, TreeMSO.or φ ψ, t => by
      simp only [treeMSOToNDTA, TreeMSO.holds]
      rw [unionNDTA_accepts, treeMSOToNDTA_accepts_iff φ t, treeMSOToNDTA_accepts_iff ψ t]
  | _, TreeMSO.ex φ, t => by
      simp only [treeMSOToNDTA, TreeMSO.holds]
      rw [projectNDTA_accepts]
      constructor
      · rintro ⟨t', rfl, ht'⟩
        refine ⟨decodeEnv t' 0, ?_⟩
        have hsat := (treeMSOToNDTA_accepts_iff φ t').mp ht'
        rw [decodeShape_dropHeadTree]
        refine (TreeMSO.holds_congr (fun k p _ => ?_) φ).mp hsat
        refine Fin.cases Iff.rfl (fun i => ?_) k
        simp only [decodeEnv, Set.mem_ofPred_eq, Fin.cons_succ, decodeBit_dropHeadTree]
      · rintro ⟨X, hX⟩
        refine ⟨addBit X t, dropHeadTree_addBit X t, (treeMSOToNDTA_accepts_iff φ _).mpr ?_⟩
        have hsh : decodeShape (addBit X t) = decodeShape t := by
          rw [← decodeShape_dropHeadTree (addBit X t), dropHeadTree_addBit]
        rw [hsh]
        refine (TreeMSO.holds_congr (fun k p hp => ?_) φ).mpr hX
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [decodeEnv, Set.mem_ofPred_eq, Fin.cons_zero]
          exact (decodeBit_addBit_zero X t p).trans ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
        · simp only [decodeEnv, Set.mem_ofPred_eq, Fin.cons_succ]
          rw [← decodeBit_dropHeadTree (addBit X t) i p, dropHeadTree_addBit]

/-- **Flagship theorem 3a (Thatcher–Wright `TreeMSO` compiler).** Every formula `φ : TreeMSO n`
compiles to a finite-state `NDTA` (and by subset determinization to a `DTA`) that accepts a
tuple-labeled binary tree iff `φ` holds on its decoded shape and assignment; in particular, a
shape and assignment satisfy `φ` iff the automaton accepts `encodeTree s env`. -/
theorem tw68_ws2s_tree_automaton_compiler {n : ℕ} (φ : TreeMSO n) :
    (∀ t : RankedTree (binTreeAlpha n),
      (treeMSOToNDTA φ).aut.accepts t ↔ φ.holds (decodeShape t) (decodeEnv t)) ∧
    (∀ t : RankedTree (binTreeAlpha n),
      (ndtaToDTA (treeMSOToNDTA φ).aut).accepts t ↔ φ.holds (decodeShape t) (decodeEnv t)) ∧
    (∀ (s : BTree) (env : Fin n → Set (List Bool)),
      (ndtaToDTA (treeMSOToNDTA φ).aut).accepts (encodeTree s env) ↔ φ.holds s env) := by
  refine ⟨treeMSOToNDTA_accepts_iff φ,
    fun t => (ndtaToDTA_accepts _ t).trans (treeMSOToNDTA_accepts_iff φ t), fun s env => ?_⟩
  rw [ndtaToDTA_accepts, treeMSOToNDTA_accepts_iff, decodeShape_encodeTree]
  refine TreeMSO.holds_congr (fun i p hp => ?_) φ
  simp only [decodeEnv, Set.mem_ofPred_eq]
  exact (decodeBit_encodeTree s env i p).trans ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

/-- Executable satisfiability procedure for `TreeMSO`: determinize the compiled automaton and
test whether its language is non-empty. -/
def decideTreeMSOSat {n : ℕ} (φ : TreeMSO n) : Bool :=
  !decideDTAEmpty (ndtaToDTA (treeMSOToNDTA φ).aut)

/-- Executable validity procedure for `TreeMSO`: test whether the negated formula is
unsatisfiable. -/
def decideTreeMSOValid {n : ℕ} (φ : TreeMSO n) : Bool :=
  decideDTAEmpty (complementDTA (ndtaToDTA (treeMSOToNDTA φ).aut))

/-- `decideTreeMSOSat` decides satisfiability over finite binary trees and set assignments. -/
theorem decideTreeMSOSat_iff {n : ℕ} (φ : TreeMSO n) :
    decideTreeMSOSat φ = true ↔ ∃ (s : BTree) (env : Fin n → Set (List Bool)), φ.holds s env := by
  unfold decideTreeMSOSat
  rw [Bool.not_eq_true', decideDTAEmpty_eq_false_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨decodeShape t, decodeEnv t, ((tw68_ws2s_tree_automaton_compiler φ).2.1 t).mp ht⟩
  · rintro ⟨s, env, h⟩
    exact ⟨encodeTree s env, ((tw68_ws2s_tree_automaton_compiler φ).2.2 s env).mpr h⟩

/-- `decideTreeMSOValid` decides validity over all finite binary trees and set assignments. -/
theorem decideTreeMSOValid_iff {n : ℕ} (φ : TreeMSO n) :
    decideTreeMSOValid φ = true ↔ ∀ (s : BTree) (env : Fin n → Set (List Bool)), φ.holds s env := by
  unfold decideTreeMSOValid
  rw [decideDTAEmpty_iff]
  constructor
  · intro h s env
    have hnot := h (encodeTree s env)
    rw [complementDTA_accepts, not_not] at hnot
    exact ((tw68_ws2s_tree_automaton_compiler φ).2.2 s env).mp hnot
  · intro h t ht
    rw [complementDTA_accepts] at ht
    exact ht (((tw68_ws2s_tree_automaton_compiler φ).2.1 t).mpr (h (decodeShape t) (decodeEnv t)))

/-- Closed sentences: `decideTreeMSOSat` decides `TreeMSO.Sat`. -/
theorem decideTreeMSOSat_closed_iff (φ : TreeMSO 0) :
    decideTreeMSOSat φ = true ↔ φ.Sat := by
  rw [decideTreeMSOSat_iff]
  unfold TreeMSO.Sat
  constructor
  · rintro ⟨s, env, h⟩
    exact ⟨s, (TreeMSO.holds_congr (fun i => i.elim0) φ).mp h⟩
  · rintro ⟨s, h⟩
    exact ⟨s, Fin.elim0, h⟩

/-- Closed sentences: `decideTreeMSOValid` decides `TreeMSO.Valid`. -/
theorem decideTreeMSOValid_closed_iff (φ : TreeMSO 0) :
    decideTreeMSOValid φ = true ↔ φ.Valid := by
  rw [decideTreeMSOValid_iff]
  unfold TreeMSO.Valid
  constructor
  · intro h s
    exact h s Fin.elim0
  · intro h s env
    exact (TreeMSO.holds_congr (fun i => i.elim0) φ).mpr (h s)

/-- Executable `Decidable` instance for closed-sentence satisfiability of `TreeMSO`. -/
instance decidableTreeMSOSat (φ : TreeMSO 0) : Decidable φ.Sat :=
  decidable_of_iff (decideTreeMSOSat φ = true) (decideTreeMSOSat_closed_iff φ)

/-- Executable `Decidable` instance for closed-sentence validity of `TreeMSO`. -/
instance decidableTreeMSOValid (φ : TreeMSO 0) : Decidable φ.Valid :=
  decidable_of_iff (decideTreeMSOValid φ = true) (decideTreeMSOValid_closed_iff φ)

/-- **Flagship theorem 3b (Thatcher–Wright 1968: decidability of finite-tree MSO).** Both
satisfiability and validity of finite-tree monadic second-order logic are decidable by the
automaton compiler and emptiness test, for open formulas and for closed sentences. -/
theorem tw68_ws2s_finite_tree_decidable :
    (∀ {n : ℕ} (φ : TreeMSO n),
      decideTreeMSOSat φ = true ↔
        ∃ (s : BTree) (env : Fin n → Set (List Bool)), φ.holds s env) ∧
    (∀ {n : ℕ} (φ : TreeMSO n),
      decideTreeMSOValid φ = true ↔
        ∀ (s : BTree) (env : Fin n → Set (List Bool)), φ.holds s env) ∧
    (∀ (φ : TreeMSO 0), decideTreeMSOSat φ = true ↔ φ.Sat) ∧
    (∀ (φ : TreeMSO 0), decideTreeMSOValid φ = true ↔ φ.Valid) ∧
    (∀ (φ : TreeMSO 0), Nonempty (Decidable φ.Sat) ∧ Nonempty (Decidable φ.Valid)) :=
  ⟨fun φ => decideTreeMSOSat_iff φ, fun φ => decideTreeMSOValid_iff φ,
    decideTreeMSOSat_closed_iff, decideTreeMSOValid_closed_iff,
    fun φ => ⟨⟨decidableTreeMSOSat φ⟩, ⟨decidableTreeMSOValid φ⟩⟩⟩

/-! ## Sharpness: equal-subtree trees are not recognizable -/

/-- Symbols of the unlabeled binary tree alphabet: a leaf and a binary branch. -/
inductive BinSym : Type
  | leaf
  | branch
  deriving DecidableEq

instance : Fintype BinSym where
  elems := {BinSym.leaf, BinSym.branch}
  complete x := by cases x <;> simp

/-- Ranked alphabet `{leaf/0, branch/2}`. -/
@[reducible] def binSigma : RankedAlphabet where
  Sym := BinSym
  arity
    | BinSym.leaf => 0
    | BinSym.branch => 2

/-- Leaf tree over `binSigma`. -/
def binLeaf : RankedTree binSigma := RankedTree.node BinSym.leaf Fin.elim0

/-- Binary branch tree `branch(l, r)` over `binSigma`. -/
def binBranch (l r : RankedTree binSigma) : RankedTree binSigma :=
  RankedTree.node BinSym.branch ![l, r]

/-- `binBranch` is injective in both children. -/
theorem binBranch_injective {l r l' r' : RankedTree binSigma}
    (h : binBranch l r = binBranch l' r') : l = l' ∧ r = r' := by
  unfold binBranch at h
  injection h with _ h2
  exact ⟨congrFun h2 0, congrFun h2 1⟩

/-- The equal-subtree tree language `{branch(t, t) | t}`. -/
def equalSubtreesLang (t : RankedTree binSigma) : Prop :=
  ∃ u : RankedTree binSigma, t = binBranch u u

/-- Left-leaning spine of height `k`. -/
def leftSpine : ℕ → RankedTree binSigma
  | 0 => binLeaf
  | k + 1 => binBranch (leftSpine k) binLeaf

/-- `leftSpine k` has exact height `k`. -/
theorem leftSpine_height (k : ℕ) : (leftSpine k).height = k := by
  induction k with
  | zero =>
      change Finset.univ.sup (fun i : Fin 0 => ((Fin.elim0 i : RankedTree binSigma).height + 1)) = 0
      simp
  | succ k ih =>
      unfold leftSpine binBranch
      rw [RankedTree.height_node]
      have h0 : Finset.univ = ({0, 1} : Finset (Fin 2)) := by decide
      rw [h0, Finset.sup_insert, Finset.sup_singleton]
      have hleaf : binLeaf.height = 0 := by
        change Finset.univ.sup
          (fun i : Fin 0 => ((Fin.elim0 i : RankedTree binSigma).height + 1)) = 0
        simp
      simp [ih, hleaf]

/-- **Sharpness via tree Myhill–Nerode.** The equal-subtree language `{branch(t, t) | t}` is
not recognizable: the left spines `leftSpine k` are pairwise contextually inequivalent. -/
theorem equalSubtrees_not_recognizable : ¬ IsRecognizable equalSubtreesLang := by
  refine not_isRecognizable_of_infinite_family leftSpine fun i j hij => ?_
  let C : TreeContext binSigma :=
    TreeContext.node BinSym.branch 0 ![binLeaf, leftSpine i] TreeContext.hole
  have hi : equalSubtreesLang (C.plug (leftSpine i)) := by
    refine ⟨leftSpine i, ?_⟩
    unfold C binBranch
    rw [TreeContext.plug_node, TreeContext.plug_hole]
    congr 1
    funext k
    revert k
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  have hj := (hij C).mp hi
  obtain ⟨u, hu⟩ := hj
  have hplug : C.plug (leftSpine j) = binBranch (leftSpine j) (leftSpine i) := by
    unfold C binBranch
    rw [TreeContext.plug_node, TreeContext.plug_hole]
    congr 1
    funext k
    revert k
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [hplug] at hu
  obtain ⟨h1, h2⟩ := binBranch_injective hu
  have heq : leftSpine j = leftSpine i := h1.trans h2.symm
  have hh := congrArg RankedTree.height heq
  rw [leftSpine_height, leftSpine_height] at hh
  exact hh.symm

/-- **Sharpness via the tree pumping lemma.** No deterministic automaton recognizes
`equalSubtreesLang`: pumping `branch(leftSpine |Q|, leftSpine |Q|)` down to `k = 0` strictly
shrinks one child while leaving the other intact. -/
theorem equalSubtrees_not_recognizable_by_pumping {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : DTA binSigma Q) : ¬ ∀ t, A.accepts t ↔ equalSubtreesLang t := by
  intro hA
  let n := Fintype.card Q
  let t := binBranch (leftSpine n) (leftSpine n)
  have htHeight : t.height = n + 1 := by
    unfold t binBranch
    rw [RankedTree.height_node]
    have h0 : Finset.univ = ({0, 1} : Finset (Fin 2)) := by decide
    rw [h0, Finset.sup_insert, Finset.sup_singleton]
    simp [leftSpine_height]
  have htAcc : A.accepts t := (hA t).mpr ⟨leftSpine n, rfl⟩
  obtain ⟨C₁, C₂, u, htEq, hC₂, hbound, hk⟩ := tw68_tree_pumping_lemma A t htAcc (by omega)
  cases C₁ with
  | hole =>
      rw [TreeContext.plug_hole] at htEq
      rw [← htEq, htHeight] at hbound
      omega
  | node f idx sibs C₁' =>
      have h0 : A.accepts ((TreeContext.node f idx sibs C₁').plug u) := by
        simpa [TreeContext.plug_iter_zero] using hk 0
      obtain ⟨w, hw⟩ := (hA _).mp h0
      cases f with
      | leaf => exact idx.elim0
      | branch =>
          have hplug1 : t = RankedTree.node BinSym.branch
              (Function.update sibs idx (C₁'.plug (C₂.plug u))) := htEq
          have hplug0 : RankedTree.node BinSym.branch (Function.update sibs idx (C₁'.plug u)) =
              binBranch w w := hw
          have hlt : (C₁'.plug u).size < (C₁'.plug (C₂.plug u)).size := by
            rw [TreeContext.size_plug, TreeContext.size_plug, TreeContext.size_plug]
            have := TreeContext.height_le_extraSize C₂
            omega
          have hfn1 : ∀ k : Fin 2,
              Function.update sibs idx (C₁'.plug (C₂.plug u)) k = leftSpine n := by
            unfold t binBranch at hplug1
            injection hplug1 with _ heq
            exact Fin.forall_fin_two.mpr ⟨by simp [← congrFun heq 0],
              by simp [← congrFun heq 1]⟩
          have hfn0 : ∀ k : Fin 2, Function.update sibs idx (C₁'.plug u) k = w := by
            unfold binBranch at hplug0
            injection hplug0 with _ heq
            exact Fin.forall_fin_two.mpr ⟨by simp [congrFun heq 0],
              by simp [congrFun heq 1]⟩
          have hidx : idx = (0 : Fin 2) ∨ idx = (1 : Fin 2) := by
            rcases idx with ⟨m, hm⟩
            match m with
            | 0 => left; rfl
            | 1 => right; rfl
            | _ + 2 => exact absurd hm (Nat.not_lt.mpr (Nat.le_add_left 2 _))
          rcases hidx with rfl | rfl
          · have h1 := hfn1 0
            have h2 := hfn1 1
            have g1 := hfn0 0
            have g2 := hfn0 1
            simp only [Function.update_self] at h1 g1
            simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h2 g2
            have heq : C₁'.plug u = C₁'.plug (C₂.plug u) :=
              (g1.trans (g2.symm.trans h2)).trans h1.symm
            rw [heq] at hlt
            exact Nat.lt_irrefl _ hlt
          · have h1 := hfn1 1
            have h2 := hfn1 0
            have g1 := hfn0 1
            have g2 := hfn0 0
            simp only [Function.update_self] at h1 g1
            simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h2 g2
            have heq : C₁'.plug u = C₁'.plug (C₂.plug u) :=
              (g1.trans (g2.symm.trans h2)).trans h1.symm
            rw [heq] at hlt
            exact Nat.lt_irrefl _ hlt

/-! ## Concrete witnesses: Boolean formula evaluation & decision traces -/

/-- Symbols of propositional Boolean expression trees. -/
inductive BoolExprSym : Type
  | litFalse
  | litTrue
  | neg
  | conj
  | disj
  deriving DecidableEq

instance : Fintype BoolExprSym where
  elems := {BoolExprSym.litFalse, BoolExprSym.litTrue, BoolExprSym.neg,
    BoolExprSym.conj, BoolExprSym.disj}
  complete x := by cases x <;> simp

/-- Ranked alphabet of Boolean expression trees (`false/0`, `true/0`, `¬/1`, `∧/2`, `∨/2`). -/
@[reducible] def boolExprSigma : RankedAlphabet where
  Sym := BoolExprSym
  arity
    | BoolExprSym.litFalse => 0
    | BoolExprSym.litTrue => 0
    | BoolExprSym.neg => 1
    | BoolExprSym.conj => 2
    | BoolExprSym.disj => 2

/-- Constant-`false` Boolean expression tree. -/
def bFalse : RankedTree boolExprSigma := RankedTree.node BoolExprSym.litFalse Fin.elim0

/-- Constant-`true` Boolean expression tree. -/
def bTrue : RankedTree boolExprSigma := RankedTree.node BoolExprSym.litTrue Fin.elim0

/-- Negation expression tree. -/
def bNeg (t : RankedTree boolExprSigma) : RankedTree boolExprSigma :=
  RankedTree.node BoolExprSym.neg ![t]

/-- Conjunction expression tree. -/
def bConj (l r : RankedTree boolExprSigma) : RankedTree boolExprSigma :=
  RankedTree.node BoolExprSym.conj ![l, r]

/-- Disjunction expression tree. -/
def bDisj (l r : RankedTree boolExprSigma) : RankedTree boolExprSigma :=
  RankedTree.node BoolExprSym.disj ![l, r]

/-- Two-state bottom-up tree automaton evaluating Boolean expression trees and accepting
exactly those that evaluate to `true`. -/
def evalTreeDTA : DTA boolExprSigma Bool where
  step
    | BoolExprSym.litFalse, _ => false
    | BoolExprSym.litTrue, _ => true
    | BoolExprSym.neg, qs => !(qs 0)
    | BoolExprSym.conj, qs => qs 0 && qs 1
    | BoolExprSym.disj, qs => qs 0 || qs 1
  accept b := b

/-- Recursive truth value of a Boolean expression tree. -/
def evalBoolTree : RankedTree boolExprSigma → Bool
  | RankedTree.node BoolExprSym.litFalse _ => false
  | RankedTree.node BoolExprSym.litTrue _ => true
  | RankedTree.node BoolExprSym.neg cs => !evalBoolTree (cs 0)
  | RankedTree.node BoolExprSym.conj cs => evalBoolTree (cs 0) && evalBoolTree (cs 1)
  | RankedTree.node BoolExprSym.disj cs => evalBoolTree (cs 0) || evalBoolTree (cs 1)

/-- `evalTreeDTA` computes the exact truth value of every Boolean expression tree. -/
theorem evalTreeDTA_eval (t : RankedTree boolExprSigma) :
    evalTreeDTA.eval t = evalBoolTree t := by
  induction t with
  | node f cs ih =>
      cases f with
      | litFalse => rfl
      | litTrue => rfl
      | neg =>
          change (!(evalTreeDTA.eval (cs 0))) = !(evalBoolTree (cs 0))
          rw [ih 0]
      | conj =>
          change (evalTreeDTA.eval (cs 0) && evalTreeDTA.eval (cs 1)) =
            (evalBoolTree (cs 0) && evalBoolTree (cs 1))
          rw [ih 0, ih 1]
      | disj =>
          change (evalTreeDTA.eval (cs 0) || evalTreeDTA.eval (cs 1)) =
            (evalBoolTree (cs 0) || evalBoolTree (cs 1))
          rw [ih 0, ih 1]

/-- `evalTreeDTA` accepts a Boolean expression tree iff it evaluates to `true`. -/
theorem evalTreeDTA_accepts (t : RankedTree boolExprSigma) :
    evalTreeDTA.accepts t ↔ evalBoolTree t = true := by
  unfold DTA.accepts
  rw [evalTreeDTA_eval]
  rfl

/-- Concrete kernel-checked witnesses:

1. `{f(a, b), f(b, a)}` membership, non-membership of `f(a, a)`, and top-down impossibility;
2. `evalTreeDTA` on true and false Boolean expression trees, plus `decideDTAEmpty` (`false`)
   and `decideDTAFinite` (`false`, infinitely many true formulas);
3. `decideDTAEmpty` (`false`), `decideDTAFinite` (`true`), `decideDTASubset`, and
   `decideDTAEquiv` on `abDTA` and its determinized copy;
4. `decideTreeMSOValid` (`true`) on the closed sentence `∃ x, x ∈ x` ("every finite binary tree
   has at least one node") and `decideTreeMSOSat` (`false`) on its negation. -/
theorem tw68_concrete_witnesses :
    abDTA.accepts (nodeF leafA leafB) ∧
    abDTA.accepts (nodeF leafB leafA) ∧
    ¬ abDTA.accepts (nodeF leafA leafA) ∧
    ¬ IsTopDownRecognizable abLang ∧
    evalTreeDTA.accepts (bConj (bNeg bFalse) (bDisj bFalse bTrue)) ∧
    ¬ evalTreeDTA.accepts (bConj bTrue (bNeg bTrue)) ∧
    decideDTAEmpty evalTreeDTA = false ∧
    decideDTAFinite evalTreeDTA = false ∧
    decideDTAEmpty abDTA = false ∧
    decideDTAFinite abDTA = true ∧
    decideDTAEquiv abDTA (ndtaToDTA abDTA.toNDTA) = true ∧
    decideDTAEmpty (diffDTA abDTA abDTA) = true ∧
    decideTreeMSOValid (TreeMSO.exNode (n := 0) (TreeMSO.mem 0 0)) = true ∧
    decideTreeMSOSat (TreeMSO.not (TreeMSO.exNode (n := 0) (TreeMSO.mem 0 0))) = false := by
  have habEmpty : decideDTAEmpty abDTA = false :=
    (decideDTAEmpty_eq_false_iff abDTA).mpr ⟨nodeF leafA leafB, rfl⟩
  have habFinite : decideDTAFinite abDTA = true := by
    rw [decideDTAFinite_iff]
    have hsub : {t | abDTA.accepts t} ⊆ {nodeF leafA leafB, nodeF leafB leafA} := by
      intro t ht
      exact (abDTA_accepts_iff t).mp ht
    exact (Set.toFinite ({nodeF leafA leafB, nodeF leafB leafA} : Set _)).subset hsub
  have habEquiv : decideDTAEquiv abDTA (ndtaToDTA abDTA.toNDTA) = true := by
    rw [decideDTAEquiv_iff]
    intro t
    rw [ndtaToDTA_accepts, DTA.toNDTA_accepts]
  have habDiffEmpty : decideDTAEmpty (diffDTA abDTA abDTA) = true := by
    rw [decideDTAEmpty_iff]
    intro t ht
    obtain ⟨h1, h2⟩ := (diffDTA_accepts abDTA abDTA t).mp ht
    exact h2 h1
  have hevalEmpty : decideDTAEmpty evalTreeDTA = false :=
    (decideDTAEmpty_eq_false_iff evalTreeDTA).mpr ⟨bTrue, rfl⟩
  have hevalFinite : decideDTAFinite evalTreeDTA = false := by
    rw [decideDTAFinite_eq_false_iff]
    have htrue : bTrue.height = 0 := by
      change Finset.univ.sup
        (fun i : Fin 0 => ((Fin.elim0 i : RankedTree boolExprSigma).height + 1)) = 0
      simp
    have hneg : ∀ t : RankedTree boolExprSigma, (bNeg t).height = t.height + 1 := by
      intro t
      unfold bNeg
      rw [RankedTree.height_node]
      have hu : Finset.univ = ({0} : Finset (Fin 1)) := by decide
      rw [hu, Finset.sup_singleton]
      rfl
    have hh2 : (bNeg (bNeg bTrue)).height = 2 := by rw [hneg, hneg, htrue]
    exact ⟨bNeg (bNeg bTrue), by rw [hh2]; decide, by rw [hh2]; decide, rfl⟩
  have hmsoValid : decideTreeMSOValid (TreeMSO.exNode (n := 0) (TreeMSO.mem 0 0)) = true := by
    rw [decideTreeMSOValid_closed_iff]
    intro s
    refine ⟨{[]}, ?_⟩
    simp only [TreeMSO.and, TreeMSO.mem, TreeMSO.holds, not_or, not_not]
    refine ⟨⟨[], ⟨BTree.inDom_nil s, rfl⟩, fun p hp => hp.2⟩, fun p _ hp => hp⟩
  have hmsoUnsat :
      decideTreeMSOSat (TreeMSO.not (TreeMSO.exNode (n := 0) (TreeMSO.mem 0 0))) = false := by
    rw [← Bool.not_eq_true, decideTreeMSOSat_closed_iff]
    rintro ⟨s, hs⟩
    exact hs ((decideTreeMSOValid_closed_iff _).mp hmsoValid s)
  exact ⟨rfl, rfl, by decide, topDown_strict_subset_bottomUp.2.2.2, rfl, by decide,
    hevalEmpty, hevalFinite, habEmpty, habFinite, habEquiv, habDiffEmpty, hmsoValid, hmsoUnsat⟩

end PNP.TW68TreeDecisionAndWS2STheorem

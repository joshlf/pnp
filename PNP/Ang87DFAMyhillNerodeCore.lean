/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Concrete Deterministic Finite Automata & Exact Myhill–Nerode Minimality (`PNP.Ang87DFAMyhillNerodeCore`)

This module builds the finite-state automaton and Myhill–Nerode minimality foundations
used throughout Dana Angluin's `L*` exact learning theorem (*Learning regular sets from
queries and counterexamples*, *Inf. Comput.* 75(2):87–106, 1987,
`doi:10.1016/0890-5401(87)90052-6`):

1. **Concrete Deterministic Finite Automata (`AngDFA α Q`):**
   Total transition function `step : Q → α → Q`, initial state `start : Q`, Boolean
   acceptance predicate `accept : Q → Bool`, extended transition `runFrom` / `run`,
   accepted language `lang : List α → Bool`, reachability (`Reachable`, `IsConnected`),
   isomorphism/re-indexing to `Fin (Fintype.card Q)` (`equivFin`), and product
   automata.
2. **Myhill–Nerode Congruence (`NerodeEquiv`, `NerodeState`, `nerodeIndex`):**
   Defines right-invariant suffix equivalence `NerodeEquiv L u v` (`∀ z, L (u ++ z) = L (v ++ z)`),
   quotient state space `NerodeState L`, and Myhill–Nerode index
   `nerodeIndex L = Nat.card (NerodeState L)`.
3. **Distinguishing-Suffix Witness Lemma & Exact Minimality (`dfa_card_ge_nerodeIndex`,
   `minDFA_lang_eq`, `minDFA_minimal`):**
   - Any `k` pairwise-distinguishable access prefixes force `≥ k` states in EVERY DFA
     accepting `L` (`pairwiseDistinguishable_card_le`, `pairwiseDistinguishableList_length_le`).
   - Every finite DFA `M` accepting `L` has `Fintype.card Q ≥ nerodeIndex L`
     (`dfa_card_ge_nerodeIndex`).
   - Canonical minimal DFA `minDFA L` accepts `L` (`minDFA_lang_eq`), is connected
     (`minDFA_connected`), has `nerodeIndex L` states (`minDFA_minimal`), and is unique
     up to state bijection (`minimalDFA_iso`).
4. **Product-Automaton Equivalence Checking (`dfaEquivCheck`):**
   Proves by pigeonhole that any two `n₁`- and `n₂`-state DFAs agreeing on all strings of
   length `< n₁ * n₂` agree on all strings (`shortest_reach_lt_prod`), giving a
   kernel-computable equivalence oracle `dfaEquivCheck` (`dfaEquivCheck_none_iff`,
   `dfaEquivCheck_some_spec`).
-/

set_option autoImplicit false

namespace PNP.Ang87DFAMyhillNerodeCore

/-! ## Section 1: Concrete Deterministic Finite Automata (`AngDFA`) -/

/-- A concrete deterministic finite automaton over alphabet `α` and state type `Q`. -/
structure AngDFA (α Q : Type) where
  -- Initial state.
  start : Q
  -- Total deterministic transition function.
  step : Q → α → Q
  -- Boolean acceptance predicate on states.
  accept : Q → Bool

namespace AngDFA

/-- Extended transition function from an arbitrary starting state `q : Q`. -/
def runFrom {α Q : Type} (M : AngDFA α Q) : Q → List α → Q
  | q, [] => q
  | q, a :: w => M.runFrom (M.step q a) w

/-- State reached from `M.start` after reading `w : List α`. -/
def run {α Q : Type} (M : AngDFA α Q) (w : List α) : Q :=
  M.runFrom M.start w

/-- Boolean decision of `M` on input `w : List α`. -/
def eval {α Q : Type} (M : AngDFA α Q) (w : List α) : Bool :=
  M.accept (M.run w)

/-- Language accepted by `M` as a Boolean predicate `List α → Bool`. -/
def lang {α Q : Type} (M : AngDFA α Q) : List α → Bool :=
  M.eval

/-- `runFrom` on the empty word returns the starting state `q`. -/
@[simp] theorem runFrom_nil {α Q : Type} (M : AngDFA α Q) (q : Q) :
    M.runFrom q [] = q := rfl

/-- `runFrom` on `a :: w` steps once on `a` and continues on `w`. -/
@[simp] theorem runFrom_cons {α Q : Type} (M : AngDFA α Q) (q : Q) (a : α) (w : List α) :
    M.runFrom q (a :: w) = M.runFrom (M.step q a) w := rfl

/-- `runFrom` distributes over list concatenation `u ++ v`. -/
theorem runFrom_append {α Q : Type} (M : AngDFA α Q) (q : Q) (u v : List α) :
    M.runFrom q (u ++ v) = M.runFrom (M.runFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp [runFrom_cons, ih]

/-- `run` on the empty word returns `M.start`. -/
@[simp] theorem run_nil {α Q : Type} (M : AngDFA α Q) :
    M.run [] = M.start := rfl

/-- `run` on `a :: w` starts from `M.step M.start a`. -/
@[simp] theorem run_cons {α Q : Type} (M : AngDFA α Q) (a : α) (w : List α) :
    M.run (a :: w) = M.runFrom (M.step M.start a) w := rfl

/-- `run` distributes over concatenation `u ++ v`. -/
theorem run_append {α Q : Type} (M : AngDFA α Q) (u v : List α) :
    M.run (u ++ v) = M.runFrom (M.run u) v :=
  M.runFrom_append M.start u v

/-- `run` on a single-letter extension `u ++ [a]` equals `M.step (M.run u) a`. -/
@[simp] theorem run_snoc {α Q : Type} (M : AngDFA α Q) (u : List α) (a : α) :
    M.run (u ++ [a]) = M.step (M.run u) a := by
  rw [run_append]; rfl

/-- Acceptance on `u ++ v` depends on `u` only through `M.run u`. -/
theorem eval_append {α Q : Type} (M : AngDFA α Q) (u v : List α) :
    M.eval (u ++ v) = M.accept (M.runFrom (M.run u) v) := by
  simp [eval, run_append]

/-- A state `q : Q` is reachable if some word `w` drives `M.start` to `q`. -/
def Reachable {α Q : Type} (M : AngDFA α Q) (q : Q) : Prop :=
  ∃ w : List α, M.run w = q

/-- A DFA is connected if every state is reachable from `M.start`. -/
def IsConnected {α Q : Type} (M : AngDFA α Q) : Prop :=
  ∀ q : Q, M.Reachable q

/-- A finite-state DFA `M` is minimal for language `L` iff it accepts `L` and no
finite-state DFA accepting `L` has strictly fewer states. -/
def IsMinimal {α Q : Type} [Fintype Q] (M : AngDFA α Q) (L : List α → Bool) : Prop :=
  M.lang = L ∧ ∀ (Q' : Type) [Fintype Q'] (M' : AngDFA α Q'), M'.lang = L →
    Fintype.card Q ≤ Fintype.card Q'

/-- `L` is regular iff some finite-state `AngDFA` accepts `L`. -/
def IsRegularLang {α : Type} (L : List α → Bool) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : AngDFA α Q), M.lang = L

/-- Re-index a DFA along an equivalence `e : Q ≃ Q'` on its state type. -/
def mapEquiv {α Q Q' : Type} (e : Q ≃ Q') (M : AngDFA α Q) : AngDFA α Q' where
  start := e M.start
  step q' a := e (M.step (e.symm q') a)
  accept q' := M.accept (e.symm q')

/-- `mapEquiv` preserves `runFrom` along `e`. -/
theorem mapEquiv_runFrom {α Q Q' : Type} (e : Q ≃ Q') (M : AngDFA α Q) (q : Q) (w : List α) :
    (M.mapEquiv e).runFrom (e q) w = e (M.runFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      simp only [runFrom_cons, mapEquiv, Equiv.symm_apply_apply]
      exact ih (M.step q a)

/-- `mapEquiv` preserves `eval` and `lang` identically. -/
theorem mapEquiv_lang {α Q Q' : Type} (e : Q ≃ Q') (M : AngDFA α Q) :
    (M.mapEquiv e).lang = M.lang := by
  funext w
  dsimp only [lang, eval, run]
  change (M.mapEquiv e).accept ((M.mapEquiv e).runFrom (e M.start) w) = M.accept (M.runFrom M.start w)
  rw [mapEquiv_runFrom]
  simp only [mapEquiv, Equiv.symm_apply_apply]

/-- Canonical finite-type normalization of any `[Fintype Q]` DFA onto `Fin (Fintype.card Q)`. -/
noncomputable def equivFinDFA {α Q : Type} [Fintype Q] (M : AngDFA α Q) :
    AngDFA α (Fin (Fintype.card Q)) :=
  M.mapEquiv (Fintype.equivFin Q)

/-- `equivFinDFA` accepts the exact same language as `M`. -/
theorem equivFinDFA_lang {α Q : Type} [Fintype Q] (M : AngDFA α Q) :
    M.equivFinDFA.lang = M.lang :=
  M.mapEquiv_lang (Fintype.equivFin Q)

end AngDFA

/-! ## Section 2: Myhill–Nerode Congruence & Index -/

/-- Myhill–Nerode suffix equivalence for a Boolean language `L`: two prefixes `u` and `v`
are equivalent iff appending every suffix `z` yields the same membership outcome. -/
def NerodeEquiv {α : Type} (L : List α → Bool) (u v : List α) : Prop :=
  ∀ z : List α, L (u ++ z) = L (v ++ z)

/-- `NerodeEquiv L` is an equivalence relation on `List α`. -/
theorem nerodeEquiv_equivalence {α : Type} (L : List α → Bool) :
    Equivalence (NerodeEquiv L) where
  refl _ _ := rfl
  symm h z := (h z).symm
  trans h₁ h₂ z := (h₁ z).trans (h₂ z)

/-- Setoid induced by `NerodeEquiv L`. -/
def nerodeSetoid {α : Type} (L : List α → Bool) : Setoid (List α) where
  r := NerodeEquiv L
  iseqv := nerodeEquiv_equivalence L

/-- Quotient type of Myhill–Nerode equivalence classes for `L`. -/
abbrev NerodeState {α : Type} (L : List α → Bool) : Type :=
  Quotient (nerodeSetoid L)

/-- `NerodeEquiv L` is right-invariant under suffix concatenation. -/
theorem nerodeEquiv_append_right {α : Type} {L : List α → Bool} {u v : List α}
    (h : NerodeEquiv L u v) (w : List α) :
    NerodeEquiv L (u ++ w) (v ++ w) := fun z => by
  simpa only [List.append_assoc] using h (w ++ z)

/-- `NerodeEquiv L` is preserved by appending a single symbol `a`. -/
theorem nerodeEquiv_snoc {α : Type} {L : List α → Bool} {u v : List α}
    (h : NerodeEquiv L u v) (a : α) :
    NerodeEquiv L (u ++ [a]) (v ++ [a]) :=
  nerodeEquiv_append_right h [a]

/-- Equivalent prefixes have identical membership in `L`. -/
theorem nerodeEquiv_eval_nil {α : Type} {L : List α → Bool} {u v : List α}
    (h : NerodeEquiv L u v) : L u = L v := by
  simpa only [List.append_nil] using h []

/-- Myhill–Nerode index of `L`: the number of equivalence classes in `NerodeState L`
(equal to `0` iff infinitely many classes exist). -/
noncomputable def nerodeIndex {α : Type} (L : List α → Bool) : Nat :=
  Nat.card (NerodeState L)

/-! ## Section 3: Distinguishing-Suffix Witness Lemma & Exact Minimality -/

/-- A family of `k` prefixes `p : Fin k → List α` is pairwise distinguishable for `L`
iff every distinct pair `i ≠ j` is separated by some distinguishing suffix `z`. -/
def PairwiseDistinguishable {α : Type} (L : List α → Bool) {k : Nat}
    (p : Fin k → List α) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∃ z : List α, L (p i ++ z) ≠ L (p j ++ z)

/-- List-based variant of `PairwiseDistinguishable`: every pair of distinct list positions
has a distinguishing suffix `z` separating `ps[i]` and `ps[j]`. -/
def PairwiseDistinguishableList {α : Type} (L : List α → Bool) (ps : List (List α)) : Prop :=
  PairwiseDistinguishable L (fun i : Fin ps.length => ps[i])

/-- If two prefixes reach the same state of a DFA `M` accepting `L`, then they are
Myhill–Nerode equivalent for `L`. -/
theorem dfa_run_eq_imp_nerodeEquiv {α Q : Type} (M : AngDFA α Q) {L : List α → Bool}
    (hL : M.lang = L) {u v : List α} (hrun : M.run u = M.run v) :
    NerodeEquiv L u v := by
  intro z
  rw [← hL]
  change M.eval (u ++ z) = M.eval (v ++ z)
  rw [AngDFA.eval_append, AngDFA.eval_append, hrun]

/-- **Distinguishing-Suffix Witness Lemma (Indexed Form):**
Any `k` pairwise-distinguishable access prefixes for `L` force at least `k` states in
EVERY finite-state DFA `M` accepting `L`. -/
theorem pairwiseDistinguishable_card_le {α Q : Type} [Fintype Q] (M : AngDFA α Q)
    {L : List α → Bool} (hL : M.lang = L) {k : Nat} (p : Fin k → List α)
    (hp : PairwiseDistinguishable L p) :
    k ≤ Fintype.card Q := by
  have hinj : Function.Injective (fun i : Fin k => M.run (p i)) := by
    intro i j hij
    by_contra hne
    obtain ⟨z, hz⟩ := hp i j hne
    exact hz (dfa_run_eq_imp_nerodeEquiv M hL hij z)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- **Distinguishing-Suffix Witness Lemma (List Form):**
A list `ps` of pairwise-distinguishable prefixes for `L` forces `ps.length ≤ Fintype.card Q`
in every finite-state DFA accepting `L`. -/
theorem pairwiseDistinguishableList_length_le {α Q : Type} [Fintype Q] (M : AngDFA α Q)
    {L : List α → Bool} (hL : M.lang = L) (ps : List (List α))
    (hps : PairwiseDistinguishableList L ps) :
    ps.length ≤ Fintype.card Q :=
  pairwiseDistinguishable_card_le M hL (fun i : Fin ps.length => ps[i]) hps

/-- Any `k` pairwise-distinguishable prefixes for `L` map injectively into `NerodeState L`,
so `k ≤ nerodeIndex L` whenever `NerodeState L` is finite. -/
theorem pairwiseDistinguishable_le_nerodeIndex {α : Type} {L : List α → Bool}
    [Finite (NerodeState L)] {k : Nat} (p : Fin k → List α)
    (hp : PairwiseDistinguishable L p) :
    k ≤ nerodeIndex L := by
  have hinj : Function.Injective (fun i : Fin k => (⟦p i⟧ : NerodeState L)) := by
    intro i j hij
    by_contra hne
    obtain ⟨z, hz⟩ := hp i j hne
    exact hz (Quotient.exact hij z)
  calc
    k = Nat.card (Fin k) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ Nat.card (NerodeState L) := Nat.card_le_card_of_injective _ hinj

/-- **Exact Myhill–Nerode State Lower Bound (`dfa_card_ge_nerodeIndex`):**
Every finite-state DFA `M` accepting `L` witnesses that `NerodeState L` is finite,
`1 ≤ nerodeIndex L`, and `nerodeIndex L ≤ Fintype.card Q`. -/
theorem dfa_card_ge_nerodeIndex {α Q : Type} [Fintype Q] (M : AngDFA α Q)
    {L : List α → Bool} (hL : M.lang = L) :
    Finite (NerodeState L) ∧ 1 ≤ nerodeIndex L ∧ nerodeIndex L ≤ Fintype.card Q := by
  let f : NerodeState L → Q := fun c => M.run (Quotient.out c)
  have hinj : Function.Injective f := by
    intro c₁ c₂ hEq
    have hner : NerodeEquiv L (Quotient.out c₁) (Quotient.out c₂) :=
      dfa_run_eq_imp_nerodeEquiv M hL hEq
    calc
      c₁ = ⟦Quotient.out c₁⟧ := (Quotient.out_eq c₁).symm
      _ = ⟦Quotient.out c₂⟧ := Quotient.sound hner
      _ = c₂ := Quotient.out_eq c₂
  have hfin : Finite (NerodeState L) := Finite.of_injective f hinj
  have hne : Nonempty (NerodeState L) := ⟨⟦[]⟧⟩
  have hpos : 0 < nerodeIndex L := Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨hne, hfin⟩)
  have hle : nerodeIndex L ≤ Fintype.card Q := by
    unfold nerodeIndex
    rw [← Nat.card_eq_fintype_card (α := Q)]
    exact Nat.card_le_card_of_injective f hinj
  exact ⟨hfin, hpos, hle⟩

/-- Regularity implies `NerodeState L` is finite and `1 ≤ nerodeIndex L`. -/
theorem regular_nerodeState_finite {α : Type} {L : List α → Bool} (hReg : AngDFA.IsRegularLang L) :
    Finite (NerodeState L) ∧ 1 ≤ nerodeIndex L := by
  obtain ⟨Q, hF, M, hM⟩ := hReg
  have h := dfa_card_ge_nerodeIndex M hM
  exact ⟨h.1, h.2.1⟩

/-- Constructive quotient state transition for the canonical minimal DFA `minDFA L`. -/
def minDFA {α : Type} (L : List α → Bool) : AngDFA α (NerodeState L) where
  start := ⟦[]⟧
  step c a := Quotient.lift (s := nerodeSetoid L) (fun u => (⟦u ++ [a]⟧ : NerodeState L))
    (fun _ _ h => Quotient.sound (nerodeEquiv_snoc h a)) c
  accept := Quotient.lift L (fun _ _ (h : NerodeEquiv L _ _) => nerodeEquiv_eval_nil h)

/-- `minDFA L` runs from `⟦u⟧` on `w` to `⟦u ++ w⟧`. -/
theorem minDFA_runFrom {α : Type} (L : List α → Bool) (u w : List α) :
    (minDFA L).runFrom (⟦u⟧ : NerodeState L) w = ⟦u ++ w⟧ := by
  induction w generalizing u with
  | nil => simp [AngDFA.runFrom_nil]
  | cons a w ih =>
      simp only [AngDFA.runFrom_cons]
      change (minDFA L).runFrom ⟦u ++ [a]⟧ w = ⟦u ++ a :: w⟧
      rw [ih (u ++ [a]), List.append_assoc, List.singleton_append]

/-- `minDFA L` maps every word `w` directly to its Myhill–Nerode class `⟦w⟧`. -/
theorem minDFA_run {α : Type} (L : List α → Bool) (w : List α) :
    (minDFA L).run w = (⟦w⟧ : NerodeState L) := by
  change (minDFA L).runFrom (⟦[]⟧ : NerodeState L) w = ⟦w⟧
  simpa only [List.nil_append] using minDFA_runFrom L [] w

/-- **Canonical Minimal DFA Correctness (`minDFA_lang_eq`):**
`minDFA L` recognizes `L` identically (`(minDFA L).lang = L`). -/
theorem minDFA_lang_eq {α : Type} (L : List α → Bool) :
    (minDFA L).lang = L := by
  funext w
  change (minDFA L).accept ((minDFA L).run w) = L w
  rw [minDFA_run]
  rfl

/-- Every state of `minDFA L` is reachable from `start`. -/
theorem minDFA_connected {α : Type} (L : List α → Bool) :
    (minDFA L).IsConnected := by
  intro c
  refine ⟨Quotient.out c, ?_⟩
  rw [minDFA_run, Quotient.out_eq]

/-- **Exact Myhill–Nerode Minimality Theorem (`minDFA_minimal`):**
Given any `Fintype (NerodeState L)` instance, `minDFA L` has exactly `nerodeIndex L` states
and is minimal among all finite-state DFAs accepting `L`. -/
theorem minDFA_minimal {α : Type} (L : List α → Bool) [Fintype (NerodeState L)] :
    (minDFA L).IsMinimal L ∧ Fintype.card (NerodeState L) = nerodeIndex L := by
  have hcard : Fintype.card (NerodeState L) = nerodeIndex L := by
    simp only [nerodeIndex, Nat.card_eq_fintype_card]
  refine ⟨⟨minDFA_lang_eq L, fun Q' _ M' hM' => ?_⟩, hcard⟩
  rw [hcard]
  exact (dfa_card_ge_nerodeIndex M' hM').2.2

/-- **Myhill–Nerode Uniqueness Theorem (`minimalDFA_iso`):**
Any DFA `M : AngDFA α Q` accepting `L` with `Fintype.card Q = nerodeIndex L` is
isomorphic to `minDFA L` via a state bijection preserving `start`, `step`, and `accept`. -/
theorem minimalDFA_iso {α Q : Type} [Fintype Q] (M : AngDFA α Q) {L : List α → Bool}
    (hL : M.lang = L) (hCard : Fintype.card Q = nerodeIndex L) :
    ∃ e : NerodeState L ≃ Q,
      e (minDFA L).start = M.start ∧
      (∀ c a, e ((minDFA L).step c a) = M.step (e c) a) ∧
      (∀ c, M.accept (e c) = (minDFA L).accept c) := by
  have _hfin : Finite (NerodeState L) := (dfa_card_ge_nerodeIndex M hL).1
  let _inst : Fintype (NerodeState L) := Fintype.ofFinite (NerodeState L)
  let f : NerodeState L → Q := fun c => M.run (Quotient.out c)
  have hinj : Function.Injective f := by
    intro c₁ c₂ hEq
    calc
      c₁ = ⟦Quotient.out c₁⟧ := (Quotient.out_eq c₁).symm
      _ = ⟦Quotient.out c₂⟧ := Quotient.sound (dfa_run_eq_imp_nerodeEquiv M hL hEq)
      _ = c₂ := Quotient.out_eq c₂
  have hcard_eq : Fintype.card (NerodeState L) = Fintype.card Q := by
    rw [hCard]; unfold nerodeIndex; rw [Nat.card_eq_fintype_card]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
  let e : NerodeState L ≃ Q := Equiv.ofBijective f hbij
  have he_eq : ∀ u : List α, e ⟦u⟧ = M.run u := by
    intro u
    by_contra hne_run
    obtain ⟨c, hc⟩ := hbij.2 (M.run u)
    have hc_ner : NerodeEquiv L (Quotient.out c) u :=
      dfa_run_eq_imp_nerodeEquiv M hL hc
    have hce : c = ⟦u⟧ := by
      rw [← Quotient.out_eq c]
      exact Quotient.sound hc_ner
    rw [hce] at hc
    exact hne_run hc
  refine ⟨e, ?_, ?_, ?_⟩
  · exact (he_eq []).trans M.run_nil
  · intro c a
    induction c using Quotient.ind with
    | _ u =>
        calc
          e ((minDFA L).step ⟦u⟧ a) = e ⟦u ++ [a]⟧ := rfl
          _ = M.run (u ++ [a]) := he_eq (u ++ [a])
          _ = M.step (M.run u) a := M.run_snoc u a
          _ = M.step (e ⟦u⟧) a := by rw [he_eq u]
  · intro c
    induction c using Quotient.ind with
    | _ u =>
        rw [he_eq u]
        calc
          M.accept (M.run u) = M.eval u := rfl
          _ = L u := congrFun hL u
          _ = (minDFA L).accept ⟦u⟧ := rfl

/-! ## Section 4: Product Automaton & Kernel-Computable Equivalence Checking -/

/-- Product-automaton pigeonhole theorem: for any `M₁ : AngDFA α Q₁` and `M₂ : AngDFA α Q₂`
and any input word `w`, there exists a word `w'` of length strictly less than
`Fintype.card Q₁ * Fintype.card Q₂` reaching the exact same pair of states `(M₁.run w, M₂.run w)`. -/
theorem shortest_reach_lt_prod {α Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂]
    (M₁ : AngDFA α Q₁) (M₂ : AngDFA α Q₂) (w : List α) :
    ∃ w' : List α, w'.length < Fintype.card Q₁ * Fintype.card Q₂ ∧
      M₁.run w' = M₁.run w ∧ M₂.run w' = M₂.run w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h len ih =>
      by_cases hlt : len < Fintype.card Q₁ * Fintype.card Q₂
      · exact ⟨w, hn ▸ hlt, rfl, rfl⟩
      · have hcard_lt : Fintype.card (Q₁ × Q₂) < Fintype.card (Fin (w.length + 1)) := by
          rw [Fintype.card_prod, Fintype.card_fin]
          omega
        let g : Fin (w.length + 1) → Q₁ × Q₂ := fun i =>
          (M₁.run (w.take i.val), M₂.run (w.take i.val))
        obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
        have hij_lt_or : i.val < j.val ∨ j.val < i.val :=
          Nat.lt_or_gt.mp (Fin.val_ne_iff.mpr hij)
        suffices hcut : ∀ a b : Fin (w.length + 1), a.val < b.val →
            g a = g b →
            ∃ w' : List α, w'.length < Fintype.card Q₁ * Fintype.card Q₂ ∧
              M₁.run w' = M₁.run w ∧ M₂.run w' = M₂.run w by
          rcases hij_lt_or with h1 | h2
          · exact hcut i j h1 heq
          · exact hcut j i h2 heq.symm
        intro a b hab heq_ab
        have h1 : M₁.run (w.take a.val) = M₁.run (w.take b.val) := congrArg Prod.fst heq_ab
        have h2 : M₂.run (w.take a.val) = M₂.run (w.take b.val) := congrArg Prod.snd heq_ab
        let wCut := w.take a.val ++ w.drop b.val
        have ha_le : a.val ≤ w.length := by omega
        have hb_le : b.val ≤ w.length := by omega
        have hcut_len : wCut.length < w.length := by
          simp only [wCut, List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left ha_le]
          omega
        have hrun1 : M₁.run wCut = M₁.run w := by
          calc
            M₁.run (w.take a.val ++ w.drop b.val)
                = M₁.runFrom (M₁.run (w.take a.val)) (w.drop b.val) := M₁.run_append _ _
            _ = M₁.runFrom (M₁.run (w.take b.val)) (w.drop b.val) := by rw [h1]
            _ = M₁.run (w.take b.val ++ w.drop b.val) := (M₁.run_append _ _).symm
            _ = M₁.run w := by rw [List.take_append_drop]
        have hrun2 : M₂.run wCut = M₂.run w := by
          calc
            M₂.run (w.take a.val ++ w.drop b.val)
                = M₂.runFrom (M₂.run (w.take a.val)) (w.drop b.val) := M₂.run_append _ _
            _ = M₂.runFrom (M₂.run (w.take b.val)) (w.drop b.val) := by rw [h2]
            _ = M₂.run (w.take b.val ++ w.drop b.val) := (M₂.run_append _ _).symm
            _ = M₂.run w := by rw [List.take_append_drop]
        obtain ⟨w', hw'_len, hw'_r1, hw'_r2⟩ :=
          ih wCut.length (hn ▸ hcut_len) wCut rfl
        exact ⟨w', hw'_len, hw'_r1.trans hrun1, hw'_r2.trans hrun2⟩

/-- Shortest counterexample bound: two inequivalent DFAs `M₁` and `M₂` must disagree on
some word of length strictly less than `Fintype.card Q₁ * Fintype.card Q₂`. -/
theorem dfa_ne_imp_short_counterexample {α Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂]
    (M₁ : AngDFA α Q₁) (M₂ : AngDFA α Q₂) (hne : M₁.lang ≠ M₂.lang) :
    ∃ w : List α, w.length < Fintype.card Q₁ * Fintype.card Q₂ ∧ M₁.eval w ≠ M₂.eval w := by
  have hdiff : ∃ u : List α, M₁.eval u ≠ M₂.eval u := by
    by_contra hall
    apply hne
    funext u
    by_contra hne_u
    exact hall ⟨u, hne_u⟩
  obtain ⟨u, hu⟩ := hdiff
  obtain ⟨w, hw_len, hr1, hr2⟩ := shortest_reach_lt_prod M₁ M₂ u
  refine ⟨w, hw_len, ?_⟩
  simpa only [AngDFA.eval, hr1, hr2] using hu

/-- One breadth-first expansion step over discovered `(q₁, q₂, witness)` entries of the
product automaton `(M₁, M₂)` using alphabet list `alpha`. -/
def productReachStep {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (visited : List ((Fin n₁ × Fin n₂) × List α)) :
    List ((Fin n₁ × Fin n₂) × List α) :=
  visited.foldl (fun acc entry =>
    alpha.foldl (fun acc' a =>
      let p' := (M₁.step entry.1.1 a, M₂.step entry.1.2 a)
      if acc'.any (fun e => e.1 == p') then acc'
      else (p', entry.2 ++ [a]) :: acc') acc) visited

private theorem mem_foldl_alpha_mono {α : Type} {n₁ n₂ : Nat}
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (entry : (Fin n₁ × Fin n₂) × List α) (xs : List α)
    (acc : List ((Fin n₁ × Fin n₂) × List α))
    {e : (Fin n₁ × Fin n₂) × List α} (he : e ∈ acc) :
    e ∈ xs.foldl (fun acc' a =>
      let p' := (M₁.step entry.1.1 a, M₂.step entry.1.2 a)
      if acc'.any (fun x => x.1 == p') then acc'
      else (p', entry.2 ++ [a]) :: acc') acc := by
  induction xs generalizing acc with
  | nil => exact he
  | cons a xs ih =>
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact he
      · exact List.mem_cons_of_mem _ he

private theorem mem_productReachStep_mono {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (visited : List ((Fin n₁ × Fin n₂) × List α))
    {e : (Fin n₁ × Fin n₂) × List α} (he : e ∈ visited) :
    e ∈ productReachStep alpha M₁ M₂ visited := by
  unfold productReachStep
  suffices h : ∀ (entries : List ((Fin n₁ × Fin n₂) × List α))
      (acc : List ((Fin n₁ × Fin n₂) × List α)),
      e ∈ acc →
      e ∈ entries.foldl (fun acc0 entry =>
        alpha.foldl (fun acc' a =>
          let p' := (M₁.step entry.1.1 a, M₂.step entry.1.2 a)
          if acc'.any (fun x => x.1 == p') then acc'
          else (p', entry.2 ++ [a]) :: acc') acc0) acc by
    exact h visited visited he
  intro entries
  induction entries with
  | nil => intro acc he'; exact he'
  | cons x entries ih =>
      intro acc he'
      simp only [List.foldl_cons]
      exact ih _ (mem_foldl_alpha_mono M₁ M₂ x alpha acc he')

private theorem foldl_alpha_covers {α : Type} {n₁ n₂ : Nat}
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (entry : (Fin n₁ × Fin n₂) × List α) (xs : List α)
    (acc : List ((Fin n₁ × Fin n₂) × List α))
    {a : α} (ha : a ∈ xs) :
    ∃ w' : List α, ((M₁.step entry.1.1 a, M₂.step entry.1.2 a), w') ∈
      xs.foldl (fun acc' b =>
        let p' := (M₁.step entry.1.1 b, M₂.step entry.1.2 b)
        if acc'.any (fun x => x.1 == p') then acc'
        else (p', entry.2 ++ [b]) :: acc') acc := by
  induction xs generalizing acc with
  | nil => cases ha
  | cons b xs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · split_ifs with hAny
        · obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hAny
          have hp : e.1 = (M₁.step entry.1.1 a, M₂.step entry.1.2 a) := eq_of_beq he_eq
          refine ⟨e.2, mem_foldl_alpha_mono M₁ M₂ entry xs acc ?_⟩
          simpa only [← hp, Prod.eta] using he_mem
        · refine ⟨entry.2 ++ [a], mem_foldl_alpha_mono M₁ M₂ entry xs _ ?_⟩
          exact List.mem_cons_self
      · exact ih _ ha'

private theorem productReachStep_sound {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (visited : List ((Fin n₁ × Fin n₂) × List α))
    (hsound : ∀ e ∈ visited, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2) :
    ∀ e ∈ productReachStep alpha M₁ M₂ visited, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2 := by
  unfold productReachStep
  suffices h : ∀ (entries : List ((Fin n₁ × Fin n₂) × List α))
      (acc : List ((Fin n₁ × Fin n₂) × List α)),
      (∀ e ∈ entries, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2) →
      (∀ e ∈ acc, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2) →
      ∀ e ∈ entries.foldl (fun acc0 entry =>
        alpha.foldl (fun acc' a =>
          let p' := (M₁.step entry.1.1 a, M₂.step entry.1.2 a)
          if acc'.any (fun x => x.1 == p') then acc'
          else (p', entry.2 ++ [a]) :: acc') acc0) acc,
        M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2 by
    exact h visited visited hsound hsound
  intro entries
  induction entries with
  | nil => intro acc _ hacc e he; exact hacc e he
  | cons x entries ih =>
      intro acc hent hacc
      simp only [List.foldl_cons]
      refine ih _ (fun e he => hent e (List.mem_cons_of_mem x he)) ?_
      have hx := hent x List.mem_cons_self
      suffices hα : ∀ (xs : List α) (acc0 : List ((Fin n₁ × Fin n₂) × List α)),
          (∀ e ∈ acc0, M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2) →
          ∀ e ∈ xs.foldl (fun acc' a =>
            let p' := (M₁.step x.1.1 a, M₂.step x.1.2 a)
            if acc'.any (fun z => z.1 == p') then acc'
            else (p', x.2 ++ [a]) :: acc') acc0,
            M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2 from hα alpha acc hacc
      intro xs
      induction xs with
      | nil => intro acc0 h0 e he; exact h0 e he
      | cons a xs ihα =>
          intro acc0 h0
          simp only [List.foldl_cons]
          apply ihα
          split_ifs
          · exact h0
          · intro e he
            rcases List.mem_cons.mp he with rfl | he0
            · exact ⟨by simp [M₁.run_snoc, hx.1], by simp [M₂.run_snoc, hx.2]⟩
            · exact h0 e he0

private theorem productReachStep_extends {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂))
    (visited : List ((Fin n₁ × Fin n₂) × List α))
    {p : Fin n₁ × Fin n₂} {w0 : List α} (hp : (p, w0) ∈ visited)
    {a : α} (ha : a ∈ alpha) :
    ∃ w' : List α, ((M₁.step p.1 a, M₂.step p.2 a), w') ∈ productReachStep alpha M₁ M₂ visited := by
  unfold productReachStep
  suffices h : ∀ (entries : List ((Fin n₁ × Fin n₂) × List α))
      (acc : List ((Fin n₁ × Fin n₂) × List α)),
      (p, w0) ∈ entries →
      ∃ w' : List α, ((M₁.step p.1 a, M₂.step p.2 a), w') ∈
        entries.foldl (fun acc0 entry =>
          alpha.foldl (fun acc' b =>
            let p' := (M₁.step entry.1.1 b, M₂.step entry.1.2 b)
            if acc'.any (fun x => x.1 == p') then acc'
            else (p', entry.2 ++ [b]) :: acc') acc0) acc by
    exact h visited visited hp
  intro entries
  induction entries with
  | nil => intro _ hmem; cases hmem
  | cons x entries ih =>
      intro acc hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · obtain ⟨w', hw'⟩ := foldl_alpha_covers M₁ M₂ (p, w0) alpha acc ha
        refine ⟨w', ?_⟩
        suffices hmono : ∀ (es : List ((Fin n₁ × Fin n₂) × List α))
            (acc0 : List ((Fin n₁ × Fin n₂) × List α))
            {e : (Fin n₁ × Fin n₂) × List α}, e ∈ acc0 →
            e ∈ es.foldl (fun acc1 entry =>
              alpha.foldl (fun acc' b =>
                let p' := (M₁.step entry.1.1 b, M₂.step entry.1.2 b)
                if acc'.any (fun z => z.1 == p') then acc'
                else (p', entry.2 ++ [b]) :: acc') acc1) acc0 from
          hmono entries _ hw'
        intro es
        induction es with
        | nil => intro _ _ he; exact he
        | cons y es ihes =>
            intro acc0 e he
            simp only [List.foldl_cons]
            exact ihes _ (mem_foldl_alpha_mono M₁ M₂ y alpha acc0 he)
      · exact ih _ hmem'

/-- Breadth-first reachable state table of the product automaton `(M₁, M₂)` over `alpha`,
iterated `n₁ * n₂` times from the start state `(M₁.start, M₂.start)`. -/
def productReachTable {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) :
    List ((Fin n₁ × Fin n₂) × List α) :=
  (productReachStep alpha M₁ M₂)^[n₁ * n₂] [((M₁.start, M₂.start), [])]

private theorem productReachIter_sound {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) (k : Nat) :
    ∀ e ∈ (productReachStep alpha M₁ M₂)^[k] [((M₁.start, M₂.start), [])],
      M₁.run e.2 = e.1.1 ∧ M₂.run e.2 = e.1.2 := by
  induction k with
  | zero =>
      intro e he
      rcases List.mem_singleton.mp he with rfl
      exact ⟨rfl, rfl⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact productReachStep_sound alpha M₁ M₂ _ ih

private theorem productReachIter_covers_len {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) :
    ∀ (k : Nat) (w : List α), w.length ≤ k →
      ∃ w' : List α, ((M₁.run w, M₂.run w), w') ∈
        (productReachStep alpha M₁ M₂)^[k] [((M₁.start, M₂.start), [])] := by
  intro k
  induction k with
  | zero =>
      intro w hw
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst hnil
      exact ⟨[], List.mem_singleton.mpr rfl⟩
  | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply']
      cases hw_eq : w using List.reverseRecOn with
      | nil =>
          obtain ⟨w', hw'⟩ := ih [] (Nat.zero_le k)
          exact ⟨w', mem_productReachStep_mono alpha M₁ M₂ _ hw'⟩
      | append_singleton u a =>
          have hu_len : u.length ≤ k := by
            rw [hw_eq, List.length_append, List.length_singleton] at hw
            omega
          obtain ⟨w0, hw0⟩ := ih u hu_len
          obtain ⟨w', hw'⟩ := productReachStep_extends alpha M₁ M₂ _ hw0 (halpha a)
          refine ⟨w', ?_⟩
          simpa only [AngDFA.run_snoc] using hw'

/-- Kernel-computable equivalence oracle between two finite-state DFAs `M₁` (`n₁` states)
and `M₂` (`n₂` states) over alphabet list `alpha`: returns `none` iff `M₁.lang = M₂.lang`,
and `some γ` with `M₁.eval γ ≠ M₂.eval γ` otherwise. -/
def dfaEquivCheck {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) : Option (List α) :=
  ((productReachTable alpha M₁ M₂).find? fun e => M₁.accept e.1.1 != M₂.accept e.1.2).map Prod.snd

/-- Whenever `dfaEquivCheck` returns `some γ`, `γ` is a genuine distinguishing witness. -/
theorem dfaEquivCheck_some_spec {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) {γ : List α}
    (h : dfaEquivCheck alpha M₁ M₂ = some γ) :
    M₁.eval γ ≠ M₂.eval γ := by
  unfold dfaEquivCheck at h
  obtain ⟨e, he_find, he_snd⟩ := Option.map_eq_some_iff.mp h
  have he_mem := List.mem_of_find?_eq_some he_find
  have he_pred : (M₁.accept e.1.1 != M₂.accept e.1.2) = true :=
    List.find?_some (p := fun x : ((Fin n₁ × Fin n₂) × List α) => M₁.accept x.1.1 != M₂.accept x.1.2) he_find
  have hsound := productReachIter_sound alpha M₁ M₂ (n₁ * n₂) e he_mem
  have hne : M₁.accept e.1.1 ≠ M₂.accept e.1.2 := bne_iff_ne.mp he_pred
  rw [← he_snd]
  simpa only [AngDFA.eval, hsound.1, hsound.2] using hne

/-- `dfaEquivCheck` returns `none` iff `M₁` and `M₂` recognize the exact same language. -/
theorem dfaEquivCheck_none_iff {α : Type} {n₁ n₂ : Nat} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha)
    (M₁ : AngDFA α (Fin n₁)) (M₂ : AngDFA α (Fin n₂)) :
    dfaEquivCheck alpha M₁ M₂ = none ↔ M₁.lang = M₂.lang := by
  constructor
  · intro hnone
    funext w
    obtain ⟨w', hw'_len, hr1, hr2⟩ := shortest_reach_lt_prod M₁ M₂ w
    have hw'_le : w'.length ≤ n₁ * n₂ := by
      rw [Fintype.card_fin, Fintype.card_fin] at hw'_len
      exact Nat.le_of_lt hw'_len
    obtain ⟨w'', hw''_mem⟩ := productReachIter_covers_len alpha halpha M₁ M₂ (n₁ * n₂) w' hw'_le
    unfold dfaEquivCheck at hnone
    have hfind_none : ((productReachTable alpha M₁ M₂).find?
        fun e => M₁.accept e.1.1 != M₂.accept e.1.2) = none := by
      cases hf : (productReachTable alpha M₁ M₂).find?
          (fun e => M₁.accept e.1.1 != M₂.accept e.1.2) with
      | none => rfl
      | some e => rw [hf] at hnone; cases hnone
    have hall := List.find?_eq_none.mp hfind_none
    have hb := hall ((M₁.run w', M₂.run w'), w'') hw''_mem
    have heq_acc : M₁.accept (M₁.run w') = M₂.accept (M₂.run w') := by
      by_contra hne
      have htrue : (M₁.accept (M₁.run w') != M₂.accept (M₂.run w')) = true := bne_iff_ne.mpr hne
      exact hb htrue
    change M₁.accept (M₁.run w) = M₂.accept (M₂.run w)
    rw [← hr1, ← hr2]
    exact heq_acc
  · intro hlang
    unfold dfaEquivCheck
    cases hf : (productReachTable alpha M₁ M₂).find?
        (fun e => M₁.accept e.1.1 != M₂.accept e.1.2) with
    | none => rfl
    | some e =>
        exfalso
        have hsome : dfaEquivCheck alpha M₁ M₂ = some e.2 := by
          unfold dfaEquivCheck; rw [hf]; rfl
        have hne := dfaEquivCheck_some_spec alpha M₁ M₂ hsome
        exact hne (congrFun hlang e.2)

end PNP.Ang87DFAMyhillNerodeCore

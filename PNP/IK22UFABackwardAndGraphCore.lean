/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import PNP.RS59FiniteAutomataCore

/-!
# Unambiguous Finite Automata, Forward/Backward Determinization, and Graph Reduction (IK22 Core)

Foundational automata and graph-reduction machinery for Emil Indzhev and Stefan Kiefer,
*"On Complementing Unambiguous Automata and Graphs With Many Cliques and Cocliques"*
(*Information Processing Letters* 177, 106270, 2022, `https://doi.org/10.1016/j.ipl.2022.106270`,
`https://arxiv.org/abs/2105.07470`), built directly on `PNP.RS59FiniteAutomataCore`:

1. **Unambiguous Finite Automata (`AcceptingRun`, `IsUFA`):**
   An `RS59NFA` is unambiguous iff every word admits at most one accepting run (`Subsingleton`).
   Every embedded `RS59DFA` (`RS59NFA.dfaToNFA`) and every reversed `RS59DFA`
   (`RS59NFA.reverseNFA`) is shown to be unambiguous.
2. **Forward and Backward Determinizations (`Lemma 4`):**
   Defines reachable forward subset determinization (`forwardReachDFA`, `fwdStateSet`,
   `fwdCount`), general NFA reversal (`reverseGenNFA`), and backward subset determinization
   (`bwdStateSet`, `bwdCount`), constructing both complement UFAs (`fwdComplementUFA`,
   `bwdComplementUFA`) and proving `ik22_lemma4_min_fwd_bwd_complement` with state count
   at most `min (fwdCount N) (bwdCount N)` (including the `0`-state edge case `|Q_f| = |Q_b| = 1`).
3. **Graph Reduction and Converse (`Lemmas 5–6`):**
   Introduces finite simple undirected graphs `IKGraph V` with decidable `IsClique` /
   `IsCoclique`, proves `ik22_lemma5_ufa_to_graph` (`reachGraph N` has at least `fwdCount N`
   cliques and `bwdCount N` cocliques), and constructs the `|V|`-state converse UFA
   `converseUFA G` (`ik22_lemma6_graph_to_ufa`) realizing every clique in `Q_f` and every
   coclique in `Q_b`.
-/

namespace PNP.IK22UFABackwardAndGraphCore

open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Accepting Runs and Unambiguous Finite Automata (UFA) -/

section UFA

/-- An accepting computation of an `RS59NFA` `N` on input word `w` is a sequence of `|w| + 1`
states starting in `N.start`, following `N.step` along each symbol of `w`, and ending in
`N.accept`. -/
@[ext]
structure AcceptingRun {Q α : Type} (N : RS59NFA Q α) (w : List α) where
  -- State sequence visited across positions `0 .. w.length`.
  state : Fin (w.length + 1) → Q
  -- Initial state belongs to the start-state predicate.
  start_mem : N.start (state 0) = true
  -- Each symbol `w[i]` induces a valid transition from position `i` to `i + 1`.
  step_mem : ∀ i : Fin w.length, N.step (state i.castSucc) (w[i.val]'i.isLt) (state i.succ) = true
  -- Final state satisfies the accepting-state predicate.
  accept_mem : N.accept (state (Fin.last w.length)) = true

/-- An `RS59NFA` is an unambiguous finite automaton (`UFA`) iff every word has at most one
accepting run. -/
def IsUFA {Q α : Type} (N : RS59NFA Q α) : Prop :=
  ∀ w : List α, Subsingleton (AcceptingRun N w)

private def consRunPath {Q : Type} {m : ℕ} (q : Q) (fv : Fin (m + 1) → Q) :
    Fin (m + 2) → Q := fun i =>
  if _h : i.val = 0 then q else fv ⟨i.val - 1, by omega⟩

private theorem consRunPath_zero {Q : Type} {m : ℕ} (q : Q) (fv : Fin (m + 1) → Q) :
    consRunPath q fv 0 = q := by
  simp [consRunPath]

private theorem consRunPath_succ {Q : Type} {m : ℕ} (q : Q) (fv : Fin (m + 1) → Q)
    (i : Fin (m + 1)) :
    consRunPath q fv i.succ = fv i := by
  simp [consRunPath]

private theorem consRunPath_last {Q : Type} {m : ℕ} (q : Q) (fv : Fin (m + 1) → Q) :
    consRunPath q fv (Fin.last (m + 1)) = fv (Fin.last m) :=
  consRunPath_succ q fv (Fin.last m)

/-- Reachability `N.reaches q w q'` is equivalent to the existence of a valid `|w| + 1`-state
path from `q` to `q'`. -/
theorem reaches_iff_exists_runPath {Q α : Type} (N : RS59NFA Q α) :
    ∀ (w : List α) (q q' : Q),
      N.reaches q w q' ↔
        ∃ f : Fin (w.length + 1) → Q,
          f 0 = q ∧ f (Fin.last w.length) = q' ∧
          ∀ i : Fin w.length, N.step (f i.castSucc) (w[i.val]'i.isLt) (f i.succ) = true
  | [], q, q' => by
      simp only [RS59NFA.reaches_nil, List.length_nil]
      constructor
      · intro h; subst h
        exact ⟨fun _ => q, rfl, rfl, fun i => Fin.elim0 i⟩
      · rintro ⟨f, h0, h1, _⟩
        exact h0.symm.trans h1
  | a :: v, q, q' => by
      rw [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨q₁, hstep, hreach⟩
        obtain ⟨fv, hf0, hf1, hfv⟩ := (reaches_iff_exists_runPath N v q₁ q').mp hreach
        refine ⟨consRunPath q fv, consRunPath_zero q fv, ?_, ?_⟩
        · simpa [List.length_cons, consRunPath_last] using hf1
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · change N.step (consRunPath q fv 0) a (consRunPath q fv (0 : Fin (v.length + 1)).succ) =
              true
            rw [consRunPath_zero, consRunPath_succ, hf0]
            exact hstep
          · change N.step (consRunPath q fv j.succ.castSucc) (v[j.val]'j.isLt)
                (consRunPath q fv j.succ.succ) = true
            have hcs : j.succ.castSucc = j.castSucc.succ := by ext; rfl
            rw [hcs, consRunPath_succ, consRunPath_succ]
            exact hfv j
      · rintro ⟨f, h0, h1, hf⟩
        let q₁ : Q := f (0 : Fin (v.length + 1)).succ
        have hstep : N.step q a q₁ = true := by
          have := hf 0
          simpa [q₁, ← h0] using this
        let fv : Fin (v.length + 1) → Q := fun j => f j.succ
        refine ⟨q₁, hstep, (reaches_iff_exists_runPath N v q₁ q').mpr ⟨fv, rfl, ?_, ?_⟩⟩
        · simpa [fv, List.length_cons, Fin.succ_last] using h1
        · intro j
          have hj := hf j.succ
          have hcs : j.succ.castSucc = j.castSucc.succ := by ext; rfl
          simpa [fv, hcs] using hj

/-- `N.accepts w` holds iff `AcceptingRun N w` is nonempty. -/
theorem accepts_iff_nonempty_acceptingRun {Q α : Type} (N : RS59NFA Q α) (w : List α) :
    N.accepts w ↔ Nonempty (AcceptingRun N w) := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨q₀, q₁, hstart, hreach, hacc⟩
    obtain ⟨f, hf0, hf1, hstep⟩ := (reaches_iff_exists_runPath N w q₀ q₁).mp hreach
    exact ⟨⟨f, by simpa [hf0] using hstart, hstep, by simpa [hf1] using hacc⟩⟩
  · rintro ⟨r⟩
    refine ⟨r.state 0, r.state (Fin.last w.length), r.start_mem, ?_, r.accept_mem⟩
    exact (reaches_iff_exists_runPath N w _ _).mpr ⟨r.state, rfl, rfl, r.step_mem⟩

private theorem take_succ_eq_append {α : Type} :
    ∀ (w : List α) (i : ℕ) (hi : i < w.length),
      w.take (i + 1) = w.take i ++ [w[i]'hi]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: v, i + 1, hi => by
      have hi' : i < v.length := by simp only [List.length_cons] at hi; omega
      rw [List.take_succ_cons, take_succ_eq_append v i hi']
      rfl

private theorem dfaToNFA_run_state {Q α : Type} [DecidableEq Q] (A : RS59DFA Q α)
    (w : List α) (r : AcceptingRun (RS59NFA.dfaToNFA A) w) :
    ∀ (i : ℕ) (hi : i < w.length + 1), r.state ⟨i, hi⟩ = A.eval (w.take i)
  | 0, _ => by
      have h0 := r.start_mem
      have h0' : r.state 0 = A.start := by simpa [RS59NFA.dfaToNFA] using h0
      simpa [RS59DFA.eval] using h0'
  | i + 1, hi => by
      have hi0 : i < w.length := by omega
      have ih := dfaToNFA_run_state A w r i (Nat.lt_succ_of_lt hi0)
      have hst := r.step_mem ⟨i, hi0⟩
      simp only [RS59NFA.dfaToNFA, decide_eq_true_eq] at hst
      change A.step (r.state ⟨i, Nat.lt_succ_of_lt hi0⟩) (w[i]'hi0) = r.state ⟨i + 1, hi⟩ at hst
      rw [← hst, ih, take_succ_eq_append w i hi0, RS59DFA.eval_append]
      rfl

/-- Every deterministic automaton embedded via `RS59NFA.dfaToNFA` is unambiguous. -/
theorem dfaToNFA_isUFA {Q α : Type} [DecidableEq Q] (A : RS59DFA Q α) :
    IsUFA (RS59NFA.dfaToNFA A) := by
  intro w
  refine ⟨fun r₁ r₂ => ?_⟩
  ext i
  rw [dfaToNFA_run_state A w r₁ i.val i.isLt, dfaToNFA_run_state A w r₂ i.val i.isLt]

private theorem reverseNFA_run_state {Q α : Type} [DecidableEq Q] (A : RS59DFA Q α)
    (w : List α) (r : AcceptingRun (RS59NFA.reverseNFA A) w) :
    ∀ (d : ℕ) (i : Fin (w.length + 1)), i.val + d = w.length →
      r.state i = A.eval (w.drop i.val).reverse
  | 0, i, hd => by
      have hi : i = Fin.last w.length := Fin.ext (by simpa [Fin.val_last] using hd)
      subst hi
      have hacc : r.state (Fin.last w.length) = A.start := by
        simpa [RS59NFA.reverseNFA] using r.accept_mem
      simp [hacc, RS59DFA.eval]
  | d + 1, i, hd => by
      have hilt : i.val < w.length := by omega
      let j : Fin w.length := ⟨i.val, hilt⟩
      have hjc : j.castSucc = i := Fin.ext rfl
      have hjd : j.succ.val + d = w.length := by dsimp [j]; omega
      have ih := reverseNFA_run_state A w r d j.succ hjd
      have hst := r.step_mem j
      simp only [RS59NFA.reverseNFA, decide_eq_true_eq, hjc] at hst
      have hdrop : w.drop i.val = w[i.val]'hilt :: w.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hilt
      have hrev : (w.drop i.val).reverse = (w.drop (i.val + 1)).reverse ++ [w[i.val]'hilt] := by
        rw [hdrop, List.reverse_cons]
      rw [hrev, RS59DFA.eval_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
      change r.state i = A.step (A.eval (w.drop j.succ.val).reverse) (w[j.val]'j.isLt)
      rw [← ih]
      exact hst.symm

/-- Every backward-deterministic reversed DFA `RS59NFA.reverseNFA A` is unambiguous. -/
theorem reverseNFA_isUFA {Q α : Type} [DecidableEq Q] (A : RS59DFA Q α) :
    IsUFA (RS59NFA.reverseNFA A) := by
  intro w
  refine ⟨fun r₁ r₂ => ?_⟩
  ext i
  have hd : i.val + (w.length - i.val) = w.length := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
  rw [reverseNFA_run_state A w r₁ (w.length - i.val) i hd,
    reverseNFA_run_state A w r₂ (w.length - i.val) i hd]

private def glueState {Q : Type} (m n : ℕ) (fa : Fin (m + 1) → Q) (fb : Fin (n + 1) → Q)
    (k : ℕ) (hk : k < m + n + 1) : Q :=
  if _h : k ≤ m then fa ⟨k, Nat.lt_succ_of_le _h⟩ else fb ⟨k - m, by omega⟩

private theorem glueState_le {Q : Type} {m n : ℕ} {fa : Fin (m + 1) → Q} {fb : Fin (n + 1) → Q}
    {k : ℕ} (hk : k < m + n + 1) (hle : k ≤ m) :
    glueState m n fa fb k hk = fa ⟨k, Nat.lt_succ_of_le hle⟩ := by
  simp [glueState, hle]

private theorem glueState_gt {Q : Type} {m n : ℕ} {fa : Fin (m + 1) → Q} {fb : Fin (n + 1) → Q}
    {k : ℕ} (hk : k < m + n + 1) (hgt : m < k) :
    glueState m n fa fb k hk = fb ⟨k - m, by omega⟩ := by
  have hnot : ¬ (k ≤ m) := by omega
  simp [glueState, hnot]

private def glueAcceptingRun {Q α : Type} {N : RS59NFA Q α} {u v : List α} (a : Q)
    (fa : Fin (u.length + 1) → Q) (ha0 : N.start (fa 0) = true)
    (ha1 : fa (Fin.last u.length) = a)
    (hsa : ∀ t : Fin u.length, N.step (fa t.castSucc) (u[t.val]'t.isLt) (fa t.succ) = true)
    (fb : Fin (v.length + 1) → Q) (hb0 : fb 0 = a) (hb1 : N.accept (fb (Fin.last v.length)) = true)
    (hsb : ∀ t : Fin v.length, N.step (fb t.castSucc) (v[t.val]'t.isLt) (fb t.succ) = true) :
    AcceptingRun N (u ++ v) where
  state t := glueState u.length v.length fa fb t.val
    (by have := t.isLt; simp only [List.length_append] at this; exact this)
  start_mem := by
    simp only [glueState, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact ha0
  step_mem t := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases htl : t.val < u.length
    · rw [glueState_le _ (Nat.le_of_lt htl), glueState_le _ htl, List.getElem_append_left htl]
      exact hsa ⟨t.val, htl⟩
    · have hge : u.length ≤ t.val := Nat.le_of_not_lt htl
      have hv_lt : t.val - u.length < v.length := by
        have ht := t.isLt; simp only [List.length_append] at ht; omega
      have hgt1 : u.length < t.val + 1 := by omega
      rw [glueState_gt (k := t.val + 1) _ hgt1, List.getElem_append_right hge]
      by_cases heq : t.val = u.length
      · rw [glueState_le _ (Nat.le_of_eq heq)]
        have hfa : (⟨t.val, Nat.lt_succ_of_le (Nat.le_of_eq heq)⟩ : Fin (u.length + 1)) =
            Fin.last u.length := by ext; exact heq
        have hfb0 : (0 : Fin (v.length + 1)) =
            ⟨t.val - u.length, Nat.lt_succ_of_lt hv_lt⟩ := by ext; simp [heq]
        have hfb1 : (⟨t.val + 1 - u.length, by
              have ht := t.isLt; simp only [List.length_append] at ht; omega⟩ :
            Fin (v.length + 1)) = (⟨t.val - u.length, hv_lt⟩ : Fin v.length).succ := by
          ext; dsimp; omega
        rw [hfa, ha1, ← hb0, hfb0, hfb1]
        exact hsb ⟨t.val - u.length, hv_lt⟩
      · rw [glueState_gt _ (by omega)]
        have hfb0 : (⟨t.val - u.length, by
              have ht := t.isLt; simp only [List.length_append] at ht; omega⟩ :
            Fin (v.length + 1)) = (⟨t.val - u.length, hv_lt⟩ : Fin v.length).castSucc := by
          ext; rfl
        have hfb1 : (⟨t.val + 1 - u.length, by
              have ht := t.isLt; simp only [List.length_append] at ht; omega⟩ :
            Fin (v.length + 1)) = (⟨t.val - u.length, hv_lt⟩ : Fin v.length).succ := by
          ext; dsimp; omega
        rw [hfb0, hfb1]
        exact hsb ⟨t.val - u.length, hv_lt⟩
  accept_mem := by
    simp only [Fin.val_last]
    by_cases hv0 : v.length = 0
    · have hle : (u ++ v).length ≤ u.length := by simp [hv0]
      rw [glueState_le _ hle]
      have hflast : (⟨(u ++ v).length, Nat.lt_succ_of_le hle⟩ : Fin (u.length + 1)) =
          Fin.last u.length := by ext; simp [hv0]
      have hvlast : (0 : Fin (v.length + 1)) = Fin.last v.length := by ext; simp [hv0]
      rw [hflast, ha1, ← hb0, hvlast]
      exact hb1
    · have hgt : u.length < (u ++ v).length := by simp; omega
      rw [glueState_gt _ hgt]
      have hvlast : (⟨(u ++ v).length - u.length, by
            have : (u ++ v).length < u.length + v.length + 1 := by simp
            omega⟩ : Fin (v.length + 1)) = Fin.last v.length := by
        ext; simp
      rw [hvlast]
      exact hb1

/-- Gluing a run from `q₀` to `qm` along `u` with a run from `qm` to `q₁` along `v` yields an
`AcceptingRun` on `u ++ v` whose intermediate state at `u.length` is `qm`. -/
theorem exists_acceptingRun_split {Q α : Type} {N : RS59NFA Q α} {u v : List α}
    {q₀ qm q₁ : Q} (h0 : N.start q₀ = true) (hu : N.reaches q₀ u qm)
    (hv : N.reaches qm v q₁) (h1 : N.accept q₁ = true) :
    ∃ r : AcceptingRun N (u ++ v),
      r.state ⟨u.length, Nat.lt_succ_of_le (by rw [List.length_append]; exact Nat.le_add_right _ _)⟩ =
        qm := by
  obtain ⟨fa, hfa0, hfa1, hsa⟩ := (reaches_iff_exists_runPath N u q₀ qm).mp hu
  obtain ⟨fb, hfb0, hfb1, hsb⟩ := (reaches_iff_exists_runPath N v qm q₁).mp hv
  refine ⟨glueAcceptingRun qm fa (by simpa [hfa0] using h0) hfa1 hsa fb hfb0
    (by simpa [hfb1] using h1) hsb, ?_⟩
  dsimp only [glueAcceptingRun]
  rw [glueState_le _ (le_refl u.length)]
  exact hfa1

end UFA

/-! ## Section 2: General NFA Reversal, Forward/Backward Determinization, and Lemma 4 -/

section Determinization

/-- Reversal of an arbitrary `RS59NFA Q α`, swapping initial and accepting predicates and
reversing transition edges. -/
def reverseGenNFA {Q α : Type} (N : RS59NFA Q α) : RS59NFA Q α where
  start := N.accept
  step := fun q a q' => N.step q' a q
  accept := N.start

/-- Reachability in `reverseGenNFA N` along `w` corresponds to reachability in `N` along
`w.reverse`. -/
theorem reverseGenNFA_reaches {Q α : Type} (N : RS59NFA Q α) (q : Q) (w : List α) (q' : Q) :
    (reverseGenNFA N).reaches q w q' ↔ N.reaches q' w.reverse q := by
  induction w generalizing q with
  | nil => simp [eq_comm]
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons, reverseGenNFA, List.reverse_cons, RS59NFA.reaches_snoc]
      constructor
      · rintro ⟨q₁, hstep, hreach⟩
        exact ⟨q₁, (ih q₁).mp hreach, hstep⟩
      · rintro ⟨q₁, hreach, hstep⟩
        exact ⟨q₁, hstep, (ih q₁).mpr hreach⟩

/-- `reverseGenNFA N` accepts `w` iff `N` accepts `w.reverse`. -/
theorem reverseGenNFA_accepts {Q α : Type} (N : RS59NFA Q α) (w : List α) :
    (reverseGenNFA N).accepts w ↔ N.accepts w.reverse := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, h1⟩
    exact ⟨q₁, q₀, h1, (reverseGenNFA_reaches N q₀ w q₁).mp hreach, h0⟩
  · rintro ⟨q₀, q₁, h0, hreach, h1⟩
    exact ⟨q₁, q₀, h1, (reverseGenNFA_reaches N q₁ w q₀).mpr hreach, h0⟩

/-- A subset `S ⊆ Q` belongs to the reachable forward determinization `Q_f` of `N` iff some
input word `w` drives `RS59NFA.subsetDFA N` to `S`. -/
def IsForwardReachable {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (S : Finset Q) : Prop :=
  ∃ w : List α, (RS59NFA.subsetDFA N).eval w = S

/-- A subset `S ⊆ Q` belongs to the reachable backward determinization `Q_b` of `N` iff `S` is
forward-reachable in `reverseGenNFA N`. -/
abbrev IsBackwardReachable {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (S : Finset Q) : Prop :=
  IsForwardReachable (reverseGenNFA N) S

/-- Characterization of `IsBackwardReachable N S` as `δ⁻¹(w, F)`. -/
theorem isBackwardReachable_iff {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (S : Finset Q) :
    IsBackwardReachable N S ↔
      ∃ w : List α, ∀ r : Q, r ∈ S ↔ ∃ f : Q, N.accept f = true ∧ N.reaches r w f := by
  unfold IsBackwardReachable IsForwardReachable
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.reverse, fun r => ?_⟩
    change r ∈ (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom
      (RS59NFA.subsetDFA (reverseGenNFA N)).start u ↔ _
    rw [RS59NFA.subsetDFA_evalFrom_mem]
    constructor
    · rintro ⟨q, hq, hreach⟩
      have hq' := (Finset.mem_filter.mp hq).2
      exact ⟨q, hq', (reverseGenNFA_reaches N q u r).mp hreach⟩
    · rintro ⟨f, hf, hrf⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, ?_⟩
      exact (reverseGenNFA_reaches N f u r).mpr hrf
  · rintro ⟨w, hw⟩
    refine ⟨w.reverse, ?_⟩
    ext r
    change r ∈ (RS59NFA.subsetDFA (reverseGenNFA N)).evalFrom
      (RS59NFA.subsetDFA (reverseGenNFA N)).start w.reverse ↔ r ∈ S
    rw [RS59NFA.subsetDFA_evalFrom_mem, hw r]
    constructor
    · rintro ⟨q, hq, hreach⟩
      have hq' := (Finset.mem_filter.mp hq).2
      refine ⟨q, hq', ?_⟩
      simpa [reverseGenNFA_reaches] using hreach
    · rintro ⟨f, hf, hrf⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, ?_⟩
      simpa [reverseGenNFA_reaches] using hrf

/-- The subtype of forward-reachable subsets `Q_f` of `N`. -/
abbrev FwdReachState {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) : Type :=
  { S : Finset Q // IsForwardReachable N S }

/-- The subtype of backward-reachable subsets `Q_b` of `N`. -/
abbrev BwdReachState {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) : Type :=
  { S : Finset Q // IsBackwardReachable N S }

noncomputable instance instFintypeFwdReachState {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) : Fintype (FwdReachState N) := by
  classical exact inferInstanceAs (Fintype { S : Finset Q // IsForwardReachable N S })

instance instDecidableEqFwdReachState {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) : DecidableEq (FwdReachState N) :=
  inferInstanceAs (DecidableEq { S : Finset Q // IsForwardReachable N S })

noncomputable instance instFintypeBwdReachState {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) : Fintype (BwdReachState N) := by
  classical exact inferInstanceAs (Fintype { S : Finset Q // IsBackwardReachable N S })

instance instDecidableEqBwdReachState {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) : DecidableEq (BwdReachState N) :=
  inferInstanceAs (DecidableEq { S : Finset Q // IsBackwardReachable N S })

/-- Finite set of all forward-reachable subsets `Q_f` of `N`. -/
noncomputable def fwdStateSet {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) : Finset (Finset Q) := by
  classical exact Finset.univ.filter (IsForwardReachable N)

/-- Finite set of all backward-reachable subsets `Q_b` of `N`. -/
noncomputable def bwdStateSet {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) : Finset (Finset Q) :=
  fwdStateSet (reverseGenNFA N)

/-- Number of states `|Q_f|` in the forward determinization of `N`. -/
noncomputable def fwdCount {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) : ℕ :=
  (fwdStateSet N).card

/-- Number of states `|Q_b|` in the backward determinization of `N`. -/
noncomputable def bwdCount {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) : ℕ :=
  (bwdStateSet N).card

/-- Membership in `fwdStateSet N` coincides with `IsForwardReachable N`. -/
theorem mem_fwdStateSet_iff {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (S : Finset Q) :
    S ∈ fwdStateSet N ↔ IsForwardReachable N S := by
  classical
  simp [fwdStateSet]

/-- Membership in `bwdStateSet N` coincides with `IsBackwardReachable N`. -/
theorem mem_bwdStateSet_iff {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (S : Finset Q) :
    S ∈ bwdStateSet N ↔ IsBackwardReachable N S :=
  mem_fwdStateSet_iff (reverseGenNFA N) S

/-- `Fintype.card (FwdReachState N) = fwdCount N`. -/
theorem card_fwdReachState {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    Fintype.card (FwdReachState N) = fwdCount N := by
  classical
  rw [fwdCount, fwdStateSet]
  convert Fintype.card_subtype (IsForwardReachable N)

/-- `Fintype.card (BwdReachState N) = bwdCount N`. -/
theorem card_bwdReachState {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    Fintype.card (BwdReachState N) = bwdCount N :=
  card_fwdReachState (reverseGenNFA N)

/-- On an empty state space (`n = 0`), the forward determinization has exactly `1` state (`{∅}`). -/
theorem fwdCount_eq_one_of_isEmpty {Q α : Type} [Fintype Q] [DecidableEq Q] [IsEmpty Q]
    (N : RS59NFA Q α) :
    fwdCount N = 1 := by
  have hset : fwdStateSet N = {∅} := by
    ext S
    rw [mem_fwdStateSet_iff, Finset.mem_singleton]
    have hSe : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hSe
    exact ⟨fun _ => rfl, fun _ => ⟨[], Finset.eq_empty_of_isEmpty _⟩⟩
  simp [fwdCount, hset]

/-- On an empty state space (`n = 0`), the backward determinization has exactly `1` state (`{∅}`). -/
theorem bwdCount_eq_one_of_isEmpty {Q α : Type} [Fintype Q] [DecidableEq Q] [IsEmpty Q]
    (N : RS59NFA Q α) :
    bwdCount N = 1 :=
  fwdCount_eq_one_of_isEmpty (reverseGenNFA N)

private theorem isForwardReachable_step {Q α : Type} [Fintype Q] [DecidableEq Q]
    {N : RS59NFA Q α} {S : Finset Q} (hS : IsForwardReachable N S) (a : α) :
    IsForwardReachable N ((RS59NFA.subsetDFA N).step S a) := by
  obtain ⟨w, rfl⟩ := hS
  refine ⟨w ++ [a], ?_⟩
  rw [RS59DFA.eval_append]
  rfl

/-- The forward subset determinization restricted strictly to reachable states `Q_f`. -/
def forwardReachDFA {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59DFA (FwdReachState N) α where
  start := ⟨(RS59NFA.subsetDFA N).start, ⟨[], rfl⟩⟩
  step := fun S a => ⟨(RS59NFA.subsetDFA N).step S.1 a, isForwardReachable_step S.2 a⟩
  accept := fun S => (RS59NFA.subsetDFA N).accept S.1

private theorem forwardReachDFA_evalFrom_val {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (S : FwdReachState N) (w : List α) :
    ((forwardReachDFA N).evalFrom S w).1 = (RS59NFA.subsetDFA N).evalFrom S.1 w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih => exact ih ⟨(RS59NFA.subsetDFA N).step S.1 a, isForwardReachable_step S.2 a⟩

/-- `forwardReachDFA N` accepts the exact same language as `N`. -/
theorem forwardReachDFA_accepts {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (w : List α) :
    (forwardReachDFA N).accepts w ↔ N.accepts w := by
  rw [← RS59NFA.subsetDFA_accepts N w]
  unfold RS59DFA.accepts RS59DFA.eval
  change (RS59NFA.subsetDFA N).accept ((forwardReachDFA N).evalFrom (forwardReachDFA N).start w).1 =
      true ↔ _
  rw [forwardReachDFA_evalFrom_val]
  rfl

/-- Forward complement UFA on `FwdReachState N` recognizing `{ w | ¬ N.accepts w }`. -/
def fwdComplementUFA {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59NFA (FwdReachState N) α :=
  RS59NFA.dfaToNFA (RS59DFA.complementDFA (forwardReachDFA N))

/-- `fwdComplementUFA N` is unambiguous. -/
theorem fwdComplementUFA_isUFA {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    IsUFA (fwdComplementUFA N) :=
  dfaToNFA_isUFA (RS59DFA.complementDFA (forwardReachDFA N))

/-- `fwdComplementUFA N` recognizes the complement language of `N`. -/
theorem fwdComplementUFA_accepts {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (w : List α) :
    (fwdComplementUFA N).accepts w ↔ ¬ N.accepts w := by
  rw [fwdComplementUFA, RS59NFA.dfaToNFA_accepts, RS59DFA.complementDFA_accepts,
    forwardReachDFA_accepts]

/-- Backward complement UFA on `BwdReachState N` recognizing `{ w | ¬ N.accepts w }`. -/
def bwdComplementUFA {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59NFA (BwdReachState N) α :=
  RS59NFA.reverseNFA (RS59DFA.complementDFA (forwardReachDFA (reverseGenNFA N)))

/-- `bwdComplementUFA N` is unambiguous. -/
theorem bwdComplementUFA_isUFA {Q α : Type} [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    IsUFA (bwdComplementUFA N) :=
  reverseNFA_isUFA (RS59DFA.complementDFA (forwardReachDFA (reverseGenNFA N)))

/-- `bwdComplementUFA N` recognizes the complement language of `N`. -/
theorem bwdComplementUFA_accepts {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (w : List α) :
    (bwdComplementUFA N).accepts w ↔ ¬ N.accepts w := by
  rw [bwdComplementUFA, RS59NFA.reverseNFA_accepts, RS59DFA.complementDFA_accepts,
    forwardReachDFA_accepts, reverseGenNFA_accepts, List.reverse_reverse]

/-- **Indzhev–Kiefer Lemma 4 (`lem:NFA-compl`):** for every finite NFA `N`, there exists a UFA
recognizing the complement language `{ w | ¬ N.accepts w }` with at most
`min (fwdCount N) (bwdCount N)` states. -/
theorem ik22_lemma4_min_fwd_bwd_complement {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) :
    ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (U : RS59NFA Q' α),
      IsUFA U ∧ (∀ w, U.accepts w ↔ ¬ N.accepts w) ∧
      Fintype.card Q' ≤ min (fwdCount N) (bwdCount N) := by
  by_cases hle : fwdCount N ≤ bwdCount N
  · refine ⟨FwdReachState N, inferInstance, inferInstance, fwdComplementUFA N,
      fwdComplementUFA_isUFA N, fwdComplementUFA_accepts N, ?_⟩
    rw [card_fwdReachState, min_eq_left hle]
  · have hlt : bwdCount N ≤ fwdCount N := Nat.le_of_not_le hle
    refine ⟨BwdReachState N, inferInstance, inferInstance, bwdComplementUFA N,
      bwdComplementUFA_isUFA N, bwdComplementUFA_accepts N, ?_⟩
    rw [card_bwdReachState, min_eq_right hlt]

end Determinization

/-! ## Section 3: Finite Simple Graphs, Cliques, Cocliques, and Lemmas 5–6 -/

section GraphReduction

/-- A finite simple undirected graph on vertex type `V` represented by a symmetric, irreflexive
Boolean adjacency predicate. -/
structure IKGraph (V : Type) where
  -- Symmetric irreflexive adjacency relation.
  adj : V → V → Bool
  -- No self-loops.
  loopless : ∀ v : V, adj v v = false
  -- Undirectedness (symmetry).
  symm : ∀ u v : V, adj u v = adj v u

/-- A vertex subset `X` is a clique in `G` iff every pair of distinct vertices in `X` is
adjacent. -/
def IKGraph.IsClique {V : Type} (G : IKGraph V) (X : Finset V) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.adj u v = true

/-- A vertex subset `Y` is a coclique (independent set) in `G` iff no pair of distinct vertices in
`Y` is adjacent. -/
def IKGraph.IsCoclique {V : Type} (G : IKGraph V) (Y : Finset V) : Prop :=
  ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → G.adj u v = false

instance instDecidableIsClique {V : Type} [DecidableEq V] (G : IKGraph V) (X : Finset V) :
    Decidable (G.IsClique X) :=
  inferInstanceAs (Decidable (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.adj u v = true))

instance instDecidableIsCoclique {V : Type} [DecidableEq V] (G : IKGraph V) (Y : Finset V) :
    Decidable (G.IsCoclique Y) :=
  inferInstanceAs (Decidable (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → G.adj u v = false))

/-- Finite set of all cliques of `G`. -/
def IKGraph.cliques {V : Type} [Fintype V] [DecidableEq V] (G : IKGraph V) : Finset (Finset V) :=
  Finset.univ.filter G.IsClique

/-- Finite set of all cocliques (independent sets) of `G`. -/
def IKGraph.cocliques {V : Type} [Fintype V] [DecidableEq V] (G : IKGraph V) :
    Finset (Finset V) :=
  Finset.univ.filter G.IsCoclique

/-- Membership in `G.cliques` iff `G.IsClique X`. -/
@[simp] theorem IKGraph.mem_cliques {V : Type} [Fintype V] [DecidableEq V]
    (G : IKGraph V) (X : Finset V) :
    X ∈ G.cliques ↔ G.IsClique X := by
  simp [IKGraph.cliques]

/-- Membership in `G.cocliques` iff `G.IsCoclique Y`. -/
@[simp] theorem IKGraph.mem_cocliques {V : Type} [Fintype V] [DecidableEq V]
    (G : IKGraph V) (Y : Finset V) :
    Y ∈ G.cocliques ↔ G.IsCoclique Y := by
  simp [IKGraph.cocliques]

/-- The empty set is a clique in every graph. -/
theorem IKGraph.empty_isClique {V : Type} (G : IKGraph V) : G.IsClique ∅ :=
  fun _ hu => False.elim (Finset.notMem_empty _ hu)

/-- The empty set is a coclique in every graph. -/
theorem IKGraph.empty_isCoclique {V : Type} (G : IKGraph V) : G.IsCoclique ∅ :=
  fun _ hu => False.elim (Finset.notMem_empty _ hu)

/-- Every subset of a clique is a clique. -/
theorem IKGraph.isClique_subset {V : Type} {G : IKGraph V} {X₁ X₂ : Finset V}
    (hsub : X₁ ⊆ X₂) (hX₂ : G.IsClique X₂) : G.IsClique X₁ :=
  fun u hu v hv huv => hX₂ u (hsub hu) v (hsub hv) huv

/-- Every subset of a coclique is a coclique. -/
theorem IKGraph.isCoclique_subset {V : Type} {G : IKGraph V} {Y₁ Y₂ : Finset V}
    (hsub : Y₁ ⊆ Y₂) (hY₂ : G.IsCoclique Y₂) : G.IsCoclique Y₁ :=
  fun u hu v hv huv => hY₂ u (hsub hu) v (hsub hv) huv

/-- Any intersection of a clique and a coclique contains at most one vertex. -/
theorem IKGraph.clique_inter_coclique_eq {V : Type} {G : IKGraph V} {X Y : Finset V}
    (hX : G.IsClique X) (hY : G.IsCoclique Y) {u v : V}
    (huX : u ∈ X) (hvX : v ∈ X) (huY : u ∈ Y) (hvY : v ∈ Y) :
    u = v := by
  by_contra hne
  have h1 := hX u huX v hvX hne
  have h2 := hY u huY v hvY hne
  rw [h1] at h2
  cases h2

/-- Common-word reachability graph of `N` on state set `Q`: distinct states `q ≠ q'` are
adjacent iff some word `w` reaches both `q` and `q'` from start states of `N`. -/
noncomputable def reachGraph {Q α : Type} (N : RS59NFA Q α) : IKGraph Q where
  adj q q' := by
    classical
    exact decide (q ≠ q' ∧ ∃ q₀ q₀', N.start q₀ = true ∧ N.start q₀' = true ∧
      ∃ w : List α, N.reaches q₀ w q ∧ N.reaches q₀' w q')
  loopless q := by
    classical
    simp
  symm q q' := by
    classical
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨hne, q₀, q₀', h0, h0', w, hr, hr'⟩
      exact ⟨hne.symm, q₀', q₀, h0', h0, w, hr', hr⟩
    · rintro ⟨hne, q₀, q₀', h0, h0', w, hr, hr'⟩
      exact ⟨hne.symm, q₀', q₀, h0', h0, w, hr', hr⟩

private theorem reachGraph_adj_iff {Q α : Type} (N : RS59NFA Q α) (q q' : Q) :
    (reachGraph N).adj q q' = true ↔
      q ≠ q' ∧ ∃ q₀ q₀', N.start q₀ = true ∧ N.start q₀' = true ∧
        ∃ w : List α, N.reaches q₀ w q ∧ N.reaches q₀' w q' := by
  classical
  simp [reachGraph]

/-- Every forward-reachable subset of `N` is a clique in `reachGraph N`. -/
theorem forwardReachable_isClique {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) {S : Finset Q} (hS : IsForwardReachable N S) :
    (reachGraph N).IsClique S := by
  obtain ⟨w, rfl⟩ := hS
  intro q hq q' hq' hne
  rw [reachGraph_adj_iff]
  change q ∈ (RS59NFA.subsetDFA N).evalFrom (RS59NFA.subsetDFA N).start w at hq
  change q' ∈ (RS59NFA.subsetDFA N).evalFrom (RS59NFA.subsetDFA N).start w at hq'
  rw [RS59NFA.subsetDFA_evalFrom_mem] at hq hq'
  obtain ⟨q₀, h0, hr⟩ := hq
  obtain ⟨q₀', h0', hr'⟩ := hq'
  simp only [RS59NFA.subsetDFA, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h0'
  exact ⟨hne, q₀, q₀', h0, h0', w, hr, hr'⟩

/-- Every backward-reachable subset of a UFA `N` is a coclique in `reachGraph N`. -/
theorem backwardReachable_isCoclique {Q α : Type} [Fintype Q] [DecidableEq Q]
    {N : RS59NFA Q α} (hU : IsUFA N) {S : Finset Q} (hS : IsBackwardReachable N S) :
    (reachGraph N).IsCoclique S := by
  rw [isBackwardReachable_iff] at hS
  obtain ⟨w₂, hw₂⟩ := hS
  intro q hq q' hq' hne
  cases hadj : (reachGraph N).adj q q' with
  | false => rfl
  | true =>
      exfalso
      rw [reachGraph_adj_iff] at hadj
      obtain ⟨_, q₀, q₀', h0, h0', w₁, hr₁, hr₁'⟩ := hadj
      obtain ⟨f, hf, hrf⟩ := (hw₂ q).mp hq
      obtain ⟨f', hf', hrf'⟩ := (hw₂ q').mp hq'
      obtain ⟨run₁, hrun₁⟩ := exists_acceptingRun_split h0 hr₁ hrf hf
      obtain ⟨run₂, hrun₂⟩ := exists_acceptingRun_split h0' hr₁' hrf' hf'
      have heq : run₁ = run₂ := (hU (w₁ ++ w₂)).elim run₁ run₂
      have hmid := congrArg
        (fun r : AcceptingRun N (w₁ ++ w₂) => r.state ⟨w₁.length, by rw [List.length_append]; omega⟩)
        heq
      exact hne (hrun₁.symm.trans (hmid.trans hrun₂))

/-- **Indzhev–Kiefer Lemma 5 (`lem:key-reduction`):** for every finite UFA `N`, `reachGraph N`
has at least `fwdCount N` cliques and at least `bwdCount N` cocliques. -/
theorem ik22_lemma5_ufa_to_graph {Q α : Type} [Fintype Q] [DecidableEq Q]
    {N : RS59NFA Q α} (hU : IsUFA N) :
    fwdCount N ≤ (reachGraph N).cliques.card ∧ bwdCount N ≤ (reachGraph N).cocliques.card := by
  constructor
  · refine Finset.card_le_card (fun S hS => ?_)
    rw [IKGraph.mem_cliques]
    rw [mem_fwdStateSet_iff] at hS
    exact forwardReachable_isClique N hS
  · refine Finset.card_le_card (fun S hS => ?_)
    rw [IKGraph.mem_cocliques]
    rw [mem_bwdStateSet_iff] at hS
    exact backwardReachable_isCoclique hU hS

/-- Finite alphabet for the converse automaton of `IKGraph V`: tagged candidate vertex subsets
`(false, X)` (clique transitions) and `(true, Y)` (coclique transitions). -/
abbrev IKConverseSym (V : Type) : Type := Bool × Finset V

/-- The `|V|`-state converse UFA `converseUFA G` associated with a finite graph `G`
(Indzhev–Kiefer Lemma 6). When `V` is empty, returns the unique `0`-state empty UFA; when `V` is
nonempty with chosen vertex `v₀`, `(false, X)` steps from `v₀` into `X` (for cliques `X`) and
`(true, Y)` steps from `Y` into `v₀` (for cocliques `Y`). -/
noncomputable def converseUFA {V : Type} [Fintype V] [DecidableEq V] (G : IKGraph V) :
    RS59NFA V (IKConverseSym V) := by
  classical
  exact if hV : Nonempty V then
    let v₀ : V := Classical.choice hV
    { start := fun q => decide (q = v₀)
      step := fun q a q' =>
        match a with
        | (false, X) => decide (q = v₀ ∧ G.IsClique X ∧ q' ∈ X)
        | (true, Y) => decide (q ∈ Y ∧ G.IsCoclique Y ∧ q' = v₀)
      accept := fun q => decide (q = v₀) }
  else
    { start := fun _ => false
      step := fun _ _ _ => false
      accept := fun _ => false }

private theorem converseUFA_isUFA_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (G : IKGraph V) (v₀ : V) :
    let A : RS59NFA V (IKConverseSym V) :=
      { start := fun q => decide (q = v₀)
        step := fun q a q' =>
          match a with
          | (false, X) => decide (q = v₀ ∧ G.IsClique X ∧ q' ∈ X)
          | (true, Y) => decide (q ∈ Y ∧ G.IsCoclique Y ∧ q' = v₀)
        accept := fun q => decide (q = v₀) }
    IsUFA A := by
  intro A w
  refine ⟨fun r₁ r₂ => ?_⟩
  ext i
  by_cases hi0 : i.val = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    have h1 : r₁.state 0 = v₀ := by simpa [A] using r₁.start_mem
    have h2 : r₂.state 0 = v₀ := by simpa [A] using r₂.start_mem
    exact h1.trans h2.symm
  · by_cases hilast : i.val = w.length
    · have hi : i = Fin.last w.length := Fin.ext hilast
      subst hi
      have h1 : r₁.state (Fin.last w.length) = v₀ := by simpa [A] using r₁.accept_mem
      have h2 : r₂.state (Fin.last w.length) = v₀ := by simpa [A] using r₂.accept_mem
      exact h1.trans h2.symm
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hilt : i.val < w.length := by have := i.isLt; omega
      let iprev : Fin w.length := ⟨i.val - 1, by omega⟩
      let icurr : Fin w.length := ⟨i.val, hilt⟩
      have hprev_succ : iprev.succ = i := Fin.ext (by dsimp [iprev]; omega)
      have hcurr_cast : icurr.castSucc = i := Fin.ext rfl
      have hs1_prev := r₁.step_mem iprev
      have hs2_prev := r₂.step_mem iprev
      have hs1_curr := r₁.step_mem icurr
      have hs2_curr := r₂.step_mem icurr
      rw [hprev_succ] at hs1_prev hs2_prev
      rw [hcurr_cast] at hs1_curr hs2_curr
      cases hwp : w[iprev.val]'iprev.isLt with
      | mk bp Xp =>
          cases bp
          · cases hwc : w[icurr.val]'icurr.isLt with
            | mk bc Yc =>
                cases bc
                · simp only [A, hwc, decide_eq_true_eq] at hs1_curr hs2_curr
                  exact hs1_curr.1.trans hs2_curr.1.symm
                · simp only [A, hwp, decide_eq_true_eq] at hs1_prev hs2_prev
                  simp only [A, hwc, decide_eq_true_eq] at hs1_curr hs2_curr
                  exact G.clique_inter_coclique_eq hs1_prev.2.1 hs1_curr.2.1
                    hs1_prev.2.2 hs2_prev.2.2 hs1_curr.1 hs2_curr.1
          · simp only [A, hwp, decide_eq_true_eq] at hs1_prev hs2_prev
            exact hs1_prev.2.2.trans hs2_prev.2.2.symm

/-- **Indzhev–Kiefer Lemma 6 (`lem:converse`):** for every finite graph `G` on `V`, `converseUFA G`
is a `|V|`-state UFA whose forward determinization has at least `G.cliques.card` states and whose
backward determinization has at least `G.cocliques.card` states. -/
theorem ik22_lemma6_graph_to_ufa {V : Type} [Fintype V] [DecidableEq V] (G : IKGraph V) :
    IsUFA (converseUFA G) ∧
      G.cliques.card ≤ fwdCount (converseUFA G) ∧
      G.cocliques.card ≤ bwdCount (converseUFA G) := by
  classical
  by_cases hV : Nonempty V
  · have hdef : converseUFA G =
        { start := fun q => decide (q = Classical.choice hV)
          step := fun q a q' =>
            match a with
            | (false, X) => decide (q = Classical.choice hV ∧ G.IsClique X ∧ q' ∈ X)
            | (true, Y) => decide (q ∈ Y ∧ G.IsCoclique Y ∧ q' = Classical.choice hV)
          accept := fun q => decide (q = Classical.choice hV) } := by
      simp [converseUFA, hV]
    rw [hdef]
    set v₀ : V := Classical.choice hV
    set A : RS59NFA V (IKConverseSym V) :=
      { start := fun q => decide (q = v₀)
        step := fun q a q' =>
          match a with
          | (false, X) => decide (q = v₀ ∧ G.IsClique X ∧ q' ∈ X)
          | (true, Y) => decide (q ∈ Y ∧ G.IsCoclique Y ∧ q' = v₀)
        accept := fun q => decide (q = v₀) }
    refine ⟨converseUFA_isUFA_nonempty G v₀, ?_, ?_⟩
    · refine Finset.card_le_card (fun X hX => ?_)
      rw [IKGraph.mem_cliques] at hX
      rw [mem_fwdStateSet_iff]
      refine ⟨[(false, X)], ?_⟩
      ext q'
      change q' ∈ (RS59NFA.subsetDFA A).evalFrom (RS59NFA.subsetDFA A).start [(false, X)] ↔ _
      rw [RS59NFA.subsetDFA_evalFrom_mem]
      simp only [RS59NFA.subsetDFA, RS59NFA.reaches_cons, RS59NFA.reaches_nil, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, hq, q₁, hstep, rfl⟩
        simp only [A, decide_eq_true_eq] at hq hstep
        exact hstep.2.2
      · intro hq'
        exact ⟨v₀, by simp [A], q', by simp [A, hX, hq'], rfl⟩
    · refine Finset.card_le_card (fun Y hY => ?_)
      rw [IKGraph.mem_cocliques] at hY
      rw [mem_bwdStateSet_iff]
      refine ⟨[(true, Y)], ?_⟩
      ext q'
      change q' ∈ (RS59NFA.subsetDFA (reverseGenNFA A)).evalFrom
        (RS59NFA.subsetDFA (reverseGenNFA A)).start [(true, Y)] ↔ _
      rw [RS59NFA.subsetDFA_evalFrom_mem]
      constructor
      · rintro ⟨q, hq, hreach⟩
        have hq' := (Finset.mem_filter.mp hq).2
        rw [RS59NFA.reaches_cons] at hreach
        obtain ⟨q₁, hstep, hnil⟩ := hreach
        rw [RS59NFA.reaches_nil] at hnil
        subst hnil
        simp only [reverseGenNFA, A, decide_eq_true_eq] at hq' hstep
        exact hstep.1
      · intro hq'
        refine ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [reverseGenNFA, A]⟩, ?_⟩
        rw [RS59NFA.reaches_cons]
        exact ⟨q', by simp [reverseGenNFA, A, hY, hq'], rfl⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hU : IsUFA (converseUFA G) := by
      intro w
      refine ⟨fun r₁ => False.elim ((IsEmpty.false (r₁.state 0)))⟩
    refine ⟨hU, ?_, ?_⟩
    · have hcl : G.cliques = {∅} := by
        ext X
        rw [IKGraph.mem_cliques, Finset.mem_singleton]
        have hXe : X = ∅ := Finset.eq_empty_of_isEmpty X
        subst hXe
        exact ⟨fun _ => rfl, fun _ => G.empty_isClique⟩
      rw [hcl, Finset.card_singleton, fwdCount_eq_one_of_isEmpty]
    · have hco : G.cocliques = {∅} := by
        ext Y
        rw [IKGraph.mem_cocliques, Finset.mem_singleton]
        have hYe : Y = ∅ := Finset.eq_empty_of_isEmpty Y
        subst hYe
        exact ⟨fun _ => rfl, fun _ => G.empty_isCoclique⟩
      rw [hco, Finset.card_singleton, bwdCount_eq_one_of_isEmpty]

end GraphReduction

end PNP.IK22UFABackwardAndGraphCore

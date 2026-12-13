/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import PNP.RS59FiniteAutomataCore
import PNP.RS59TwoWayCrossingTableCore

/-!
# Petrov–Okhotin (2024) Core: Two-Way NFAs, UFAs, Schmidt's Rank Bound, and Universal Language

Foundational definitions and initial theorems for Semyon Petrov and Alexander Okhotin,
*"A Lower Bound on the State Complexity of Transforming Two-Way Nondeterministic Finite
Automata to Unambiguous Finite Automata"* (`https://arxiv.org/abs/2412.06283`, 2024;
DLT 2025, `doi:10.1007/978-3-032-01475-7_8`), anchored on `PNP.RS59FiniteAutomataCore`:

1. **Unambiguous Finite Automata (`IsUnambiguousNFA`) & Schmidt's Theorem (`Theorem A`):**
   - `AcceptingRun` captures complete state sequences of length `|w| + 1` accepting `w`.
   - `IsUnambiguousNFA` asserts at most one `AcceptingRun` per word (`Subsingleton`),
     verified directly for embedded deterministic automata (`dfaToNFA_isUnambiguous`).
   - `schmidt_rank_lower_bound` proves `rank_ℚ M ≤ |Q_U|` for any UFA `U` recognizing `L` and
     characteristic matrix `M_{i,j} = 1[X i ++ Y j ∈ L]`, via explicit outer-product factorization
     `M = R_U * N_U` over `ℚ`.
2. **Two-Way Nondeterministic Finite Automata (`TwoWayNFA`):**
   - Models two-way NFAs scanning endmarked tapes `⊢ w ⊣` (`TapeSym α`, `Dir`) via exact
     step-indexed interior reachability (`TwoWayNFA.TapeReach`) and acceptance at `⊣`.
3. **Prefix Tables, Suffix Tables, Bipartite Path Semantics, & Universal 2NFA (`Lemma 1`):**
   - `PrefixTable n` and `SuffixTable n` over `[n] = Fin n`, with computable minimal starting
     state `PrefixTable.startState` and bipartite graph union `G(f) ∪ H(g)`.
   - `universal2NFA n hn` (`n` states over `UniversalSym n`) and `universal2NFA_accepts_iff_hasPath`
     (`Lemma 1`), proving equivalence between `A_n` accepting `(l, s(f))(l, f)(r, g)` and
     bipartite path existence in `G(f) ∪ H(g)` (correcting the printed `δ(q, (r, q))` typo to
     `δ(q, (r, g))`).
-/

namespace PNP.PetrovOkhotin2NFAtoUFACore

open PNP.RS59FiniteAutomataCore
open PNP.RS59TwoWayCrossingTableCore

/-! ## Section 1: Unambiguous Finite Automata (UFA) and Schmidt's Theorem (Theorem A) -/

section UnambiguousFiniteAutomata

/-- An accepting computation of an `RS59NFA` `N` on input word `w` is a sequence of `|w| + 1`
states starting in `N.start`, following `N.step` along each symbol of `w`, and ending in
`N.accept`. -/
@[ext]
structure AcceptingRun {Q α : Type} (N : RS59NFA Q α) (w : List α) where
  -- State sequence visited across positions `0 .. w.length`.
  state : Fin (w.length + 1) → Q
  -- Initial state belongs to the start-state set.
  start_mem : N.start (state 0) = true
  -- Each symbol `w[i]` induces a valid transition from step `i` to `i + 1`.
  step_mem : ∀ i : Fin w.length, N.step (state i.castSucc) (w[i.val]'i.isLt) (state i.succ) = true
  -- Final state belongs to the accepting-state set.
  accept_mem : N.accept (state (Fin.last w.length)) = true

/-- An `RS59NFA` is unambiguous (`UFA`) iff every word admits at most one accepting run. -/
def IsUnambiguousNFA {Q α : Type} (N : RS59NFA Q α) : Prop :=
  ∀ w : List α, Subsingleton (AcceptingRun N w)

private def consRunPath {Q : Type} {m : ℕ} (q : Q) (fv : Fin (m + 1) → Q) :
    Fin (m + 2) → Q := fun i =>
  if h : i.val = 0 then q else fv ⟨i.val - 1, by omega⟩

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

/-- Reachability `N.reaches q w q'` is equivalent to the existence of a valid `|w| + 1`-step
state path from `q` to `q'`. -/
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
          · change N.step (consRunPath q fv 0) a (consRunPath q fv (0 : Fin (v.length + 1)).succ) = true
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
  | a :: _, 0, _ => rfl
  | a :: v, i + 1, hi => by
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
theorem dfaToNFA_isUnambiguous {Q α : Type} [DecidableEq Q] (A : RS59DFA Q α) :
    IsUnambiguousNFA (RS59NFA.dfaToNFA A) := by
  intro w
  refine ⟨fun r₁ r₂ => ?_⟩
  ext i
  rw [dfaToNFA_run_state A w r₁ i.val i.isLt, dfaToNFA_run_state A w r₂ i.val i.isLt]

/-- The `ℚ`-valued language characteristic matrix `M_{i,j} = 1` if `X i ++ Y j ∈ L` else `0`. -/
noncomputable def schmidtMatrix {α ι κ : Type} (L : List α → Prop)
    (X : ι → List α) (Y : κ → List α) : Matrix ι κ ℚ :=
  Matrix.of (fun i j => by classical exact if L (X i ++ Y j) then 1 else 0)

/-- Entry characterization of `schmidtMatrix`. -/
theorem schmidtMatrix_apply {α ι κ : Type} (L : List α → Prop)
    (X : ι → List α) (Y : κ → List α) (i : ι) (j : κ) [Decidable (L (X i ++ Y j))] :
    schmidtMatrix L X Y i j = if L (X i ++ Y j) then 1 else 0 := by
  unfold schmidtMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> simp_all

private def glueState {Q : Type} (m n : ℕ) (fa : Fin (m + 1) → Q) (fb : Fin (n + 1) → Q)
    (k : ℕ) (hk : k < m + n + 1) : Q :=
  if h : k ≤ m then fa ⟨k, Nat.lt_succ_of_le h⟩ else fb ⟨k - m, by omega⟩

private theorem glueState_le {Q : Type} {m n : ℕ} {fa : Fin (m + 1) → Q} {fb : Fin (n + 1) → Q}
    {k : ℕ} (hk : k < m + n + 1) (hle : k ≤ m) :
    glueState m n fa fb k hk = fa ⟨k, Nat.lt_succ_of_le hle⟩ := by
  simp [glueState, hle]

private theorem glueState_gt {Q : Type} {m n : ℕ} {fa : Fin (m + 1) → Q} {fb : Fin (n + 1) → Q}
    {k : ℕ} (hk : k < m + n + 1) (hgt : m < k) :
    glueState m n fa fb k hk = fb ⟨k - m, by omega⟩ := by
  have hnot : ¬ (k ≤ m) := by omega
  simp [glueState, hnot]

private def glueAcceptingRun {Q α : Type} {U : RS59NFA Q α} {u v : List α} (a : Q)
    (fa : Fin (u.length + 1) → Q) (ha0 : U.start (fa 0) = true)
    (ha1 : fa (Fin.last u.length) = a)
    (hsa : ∀ t : Fin u.length, U.step (fa t.castSucc) (u[t.val]'t.isLt) (fa t.succ) = true)
    (fb : Fin (v.length + 1) → Q) (hb0 : fb 0 = a) (hb1 : U.accept (fb (Fin.last v.length)) = true)
    (hsb : ∀ t : Fin v.length, U.step (fb t.castSucc) (v[t.val]'t.isLt) (fb t.succ) = true) :
    AcceptingRun U (u ++ v) where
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
      have hfa : (⟨(u ++ v).length, Nat.lt_succ_of_le hle⟩ : Fin (u.length + 1)) =
          Fin.last u.length := by ext; simp [hv0]
      have hfb : Fin.last v.length = (0 : Fin (v.length + 1)) := by ext; simp [hv0]
      rw [hfa, ha1, ← hb0, ← hfb]
      exact hb1
    · have hgt : u.length < (u ++ v).length := by simp; omega
      rw [glueState_gt _ hgt]
      have hfb : (⟨(u ++ v).length - u.length, by
          simp only [List.length_append]; omega⟩ : Fin (v.length + 1)) =
          Fin.last v.length := by ext; simp
      rw [hfb]
      exact hb1

/-- **Theorem A (Schmidt's Rank Lower Bound):** if an unambiguous finite automaton `U` with state
set `Q` recognizes `L`, then every finite `(X, Y)` slice matrix `schmidtMatrix L X Y` has rank
over `ℚ` at most `|Q|`. -/
theorem schmidt_rank_lower_bound {Q α ι κ : Type} [Fintype Q] [Fintype κ]
    (U : RS59NFA Q α) (hU : IsUnambiguousNFA U) (L : List α → Prop)
    (hL : ∀ w, U.accepts w ↔ L w) (X : ι → List α) (Y : κ → List α) :
    (schmidtMatrix L X Y).rank ≤ Fintype.card Q := by
  classical
  let R : Matrix ι Q ℚ := Matrix.of fun i q =>
    if ∃ q₀, U.start q₀ = true ∧ U.reaches q₀ (X i) q then 1 else 0
  let N : Matrix Q κ ℚ := Matrix.of fun q j =>
    if ∃ qf, U.reaches q (Y j) qf ∧ U.accept qf = true then 1 else 0
  have hfactor : schmidtMatrix L X Y = R * N := by
    ext i j
    simp only [schmidtMatrix, Matrix.of_apply, Matrix.mul_apply, R, N]
    by_cases hmem : L (X i ++ Y j)
    · simp only [hmem, ↓reduceIte]
      obtain ⟨q₀, qf, hs0, hreach, hacc⟩ := (hL (X i ++ Y j)).mpr hmem
      obtain ⟨qm, hrx, hry⟩ := (U.reaches_append q₀ (X i) (Y j) qf).mp hreach
      have hqmx : ∃ q₀, U.start q₀ = true ∧ U.reaches q₀ (X i) qm := ⟨q₀, hs0, hrx⟩
      have hqmy : ∃ qf, U.reaches qm (Y j) qf ∧ U.accept qf = true := ⟨qf, hry, hacc⟩
      have huniq : ∀ q : Q, q ≠ qm →
          (if ∃ q₀, U.start q₀ = true ∧ U.reaches q₀ (X i) q then (1 : ℚ) else 0) *
          (if ∃ qf, U.reaches q (Y j) qf ∧ U.accept qf = true then (1 : ℚ) else 0) = 0 := by
        intro q hne
        by_cases hx : ∃ q₀, U.start q₀ = true ∧ U.reaches q₀ (X i) q
        · by_cases hy : ∃ qf, U.reaches q (Y j) qf ∧ U.accept qf = true
          · exfalso
            obtain ⟨q₀', hs0', hrx'⟩ := hx
            obtain ⟨qf', hry', hacc'⟩ := hy
            obtain ⟨fx, hfx0, hfx1, hfx_st⟩ := (reaches_iff_exists_runPath U (X i) q₀ qm).mp hrx
            obtain ⟨fy, hfy0, hfy1, hfy_st⟩ := (reaches_iff_exists_runPath U (Y j) qm qf).mp hry
            obtain ⟨fx', hfx0', hfx1', hfx_st'⟩ :=
              (reaches_iff_exists_runPath U (X i) q₀' q).mp hrx'
            obtain ⟨fy', hfy0', hfy1', hfy_st'⟩ :=
              (reaches_iff_exists_runPath U (Y j) q qf').mp hry'
            let r₁ := glueAcceptingRun qm fx (by simpa [hfx0] using hs0) hfx1 hfx_st
              fy hfy0 (by simpa [hfy1] using hacc) hfy_st
            let r₂ := glueAcceptingRun q fx' (by simpa [hfx0'] using hs0') hfx1' hfx_st'
              fy' hfy0' (by simpa [hfy1'] using hacc') hfy_st'
            have hreq : r₁ = r₂ := (hU (X i ++ Y j)).elim r₁ r₂
            have hmid := congrArg (fun r : AcceptingRun U (X i ++ Y j) =>
              r.state ⟨(X i).length, by simp⟩) hreq
            dsimp only [r₁, r₂, glueAcceptingRun] at hmid
            rw [glueState_le _ (le_refl _), glueState_le _ (le_refl _)] at hmid
            change fx (Fin.last (X i).length) = fx' (Fin.last (X i).length) at hmid
            rw [hfx1, hfx1'] at hmid
            exact hne hmid.symm
          · simp [hy]
        · simp [hx]
      rw [Finset.sum_eq_single qm (fun q _ hne => huniq q hne)
        (fun h => absurd (Finset.mem_univ qm) h)]
      simp [hqmx, hqmy]
    · simp only [hmem, ↓reduceIte]
      refine (Finset.sum_eq_zero (fun q _ => ?_)).symm
      by_cases hx : ∃ q₀, U.start q₀ = true ∧ U.reaches q₀ (X i) q
      · by_cases hy : ∃ qf, U.reaches q (Y j) qf ∧ U.accept qf = true
        · exfalso
          obtain ⟨q₀, hs0, hrx⟩ := hx
          obtain ⟨qf, hry, hacc⟩ := hy
          have haccU : U.accepts (X i ++ Y j) :=
            ⟨q₀, qf, hs0, (U.reaches_append q₀ (X i) (Y j) qf).mpr ⟨q, hrx, hry⟩, hacc⟩
          exact hmem ((hL (X i ++ Y j)).mp haccU)
        · simp [hy]
      · simp [hx]
  rw [hfactor]
  exact (Matrix.rank_mul_le_right R N).trans (Matrix.rank_le_card_height N)

end UnambiguousFiniteAutomata

/-! ## Section 2: Two-Way Nondeterministic Finite Automata (`TwoWayNFA`) -/

/-- A two-way nondeterministic finite automaton (2NFA) scanning endmarked tapes `⊢ w ⊣`
with left/right head movements (`Dir.L` / `Dir.R`). Acceptance occurs upon reaching the right
endmarker `⊣` (`pos = |w| + 1`) in an accepting state (`accept q = true`). -/
structure TwoWayNFA (Q α : Type) where
  -- Initial-state predicate (started at cell `0`, scanning `⊢`).
  start : Q → Bool
  -- Nondeterministic transition relation `q --s--> (q', d)`.
  step : Q → TapeSym α → Q → Dir → Bool
  -- Accepting-state predicate (effective at `⊣`).
  accept : Q → Bool

namespace TwoWayNFA

variable {Q Q' α : Type}

/-- One valid interior transition of `M` on tape `tape` from `(q, pos)` to `(q', pos')`. -/
def stepConfig (M : TwoWayNFA Q α) (tape : List (TapeSym α))
    (q : Q) (pos : ℕ) (q' : Q) (pos' : ℕ) : Prop :=
  ∃ h : pos < tape.length,
    pos' < tape.length ∧
    ((M.step q (tape[pos]'h) q' .R = true ∧ pos' = pos + 1) ∨
     (M.step q (tape[pos]'h) q' .L = true ∧ 0 < pos ∧ pos' = pos - 1))

/-- Exact `t`-step interior reachability relation on `tape`. -/
inductive TapeReach (M : TwoWayNFA Q α) (tape : List (TapeSym α)) :
    ℕ → Q → ℕ → Q → ℕ → Prop where
  -- Zero steps stay at `(q, pos)` (valid inside `tape`).
  | zero {q : Q} {pos : ℕ} (hpos : pos < tape.length) :
      TapeReach M tape 0 q pos q pos
  -- One valid step followed by `t` steps gives `t + 1` steps.
  | step {t : ℕ} {q q₁ q₂ : Q} {pos pos₁ pos₂ : ℕ} :
      M.stepConfig tape q pos q₁ pos₁ →
      TapeReach M tape t q₁ pos₁ q₂ pos₂ →
      TapeReach M tape (t + 1) q pos q₂ pos₂

/-- Transitivity of `TapeReach`, adding step counts. -/
theorem TapeReach.trans {M : TwoWayNFA Q α} {tape : List (TapeSym α)}
    {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q} {p₁ p₂ p₃ : ℕ}
    (h1 : M.TapeReach tape t₁ q₁ p₁ q₂ p₂)
    (h2 : M.TapeReach tape t₂ q₂ p₂ q₃ p₃) :
    M.TapeReach tape (t₁ + t₂) q₁ p₁ q₃ p₃ := by
  induction h1 with
  | zero _ => simpa using h2
  | step hst _ ih =>
      rw [Nat.add_right_comm]
      exact TapeReach.step hst (ih h2)

/-- Every intermediate configuration reached by `TapeReach` stays strictly within `tape.length`. -/
theorem TapeReach.end_lt {M : TwoWayNFA Q α} {tape : List (TapeSym α)}
    {t : ℕ} {q₁ q₂ : Q} {p₁ p₂ : ℕ}
    (h : M.TapeReach tape t q₁ p₁ q₂ p₂) : p₂ < tape.length := by
  induction h with
  | zero hp => exact hp
  | step _ _ ih => exact ih

/-- Starting position of `TapeReach` is strictly within `tape.length`. -/
theorem TapeReach.start_lt {M : TwoWayNFA Q α} {tape : List (TapeSym α)}
    {t : ℕ} {q₁ q₂ : Q} {p₁ p₂ : ℕ}
    (h : M.TapeReach tape t q₁ p₁ q₂ p₂) : p₁ < tape.length := by
  cases h with
  | zero hp => exact hp
  | step hst _ => exact hst.1

/-- `M` accepts word `w` iff some computation starting from an initial state at cell `0` (`⊢`)
reaches an accepting state at cell `|w| + 1` (`⊣`) on `fullTape w`. -/
def accepts (M : TwoWayNFA Q α) (w : List α) : Prop :=
  ∃ t q₀ qf, M.start q₀ = true ∧
    M.TapeReach (TwoWayDFA.fullTape w) t q₀ 0 qf (w.length + 1) ∧
    M.accept qf = true

/-- Transports a `TwoWayNFA` along a state equivalence `e : Q ≃ Q'`. -/
def mapEquiv (M : TwoWayNFA Q α) (e : Q ≃ Q') : TwoWayNFA Q' α where
  start := fun q' => M.start (e.symm q')
  step := fun q' s q'' d => M.step (e.symm q') s (e.symm q'') d
  accept := fun q' => M.accept (e.symm q')

private theorem mapEquiv_tapeReach_symm (M : TwoWayNFA Q α) (e : Q ≃ Q')
    (tape : List (TapeSym α)) :
    ∀ {t : ℕ} {a b : Q'} {p₁ p₂ : ℕ},
      (M.mapEquiv e).TapeReach tape t a p₁ b p₂ →
      M.TapeReach tape t (e.symm a) p₁ (e.symm b) p₂ := by
  intro t a b p₁ p₂ h
  induction h with
  | zero hp => exact TapeReach.zero hp
  | step hst _ ih =>
      obtain ⟨h, hp', hdir⟩ := hst
      exact TapeReach.step ⟨h, hp', hdir⟩ ih

/-- `mapEquiv` preserves `TapeReach`. -/
theorem mapEquiv_tapeReach (M : TwoWayNFA Q α) (e : Q ≃ Q') (tape : List (TapeSym α))
    {t : ℕ} {q₁ q₂ : Q} {p₁ p₂ : ℕ} :
    (M.mapEquiv e).TapeReach tape t (e q₁) p₁ (e q₂) p₂ ↔ M.TapeReach tape t q₁ p₁ q₂ p₂ := by
  constructor
  · intro h
    simpa using mapEquiv_tapeReach_symm M e tape h
  · intro h
    induction h with
    | zero hp => exact TapeReach.zero hp
    | step hst _ ih =>
        obtain ⟨h, hp', hdir⟩ := hst
        refine TapeReach.step ⟨h, hp', ?_⟩ ih
        simpa [mapEquiv] using hdir

/-- `mapEquiv` preserves accepted languages verbatim. -/
theorem mapEquiv_accepts (M : TwoWayNFA Q α) (e : Q ≃ Q') (w : List α) :
    (M.mapEquiv e).accepts w ↔ M.accepts w := by
  constructor
  · rintro ⟨t, q₀', qf', h0, hr, ha⟩
    refine ⟨t, e.symm q₀', e.symm qf', h0, ?_, ha⟩
    exact mapEquiv_tapeReach_symm M e _ hr
  · rintro ⟨t, q₀, qf, h0, hr, ha⟩
    refine ⟨t, e q₀, e qf, by simpa [mapEquiv] using h0, ?_, by simpa [mapEquiv] using ha⟩
    exact (M.mapEquiv_tapeReach e _).mpr hr

/-- Embeds a one-way `RS59DFA` into a `TwoWayNFA` over the same state type `Q`. -/
def dfaToTwoWayNFA [DecidableEq Q] (A : RS59DFA Q α) : TwoWayNFA Q α where
  start := fun q => decide (q = A.start)
  step := fun q s q' d =>
    match s with
    | .leftEnd => decide (q' = q ∧ d = .R)
    | .sym a => decide (q' = A.step q a ∧ d = .R)
    | .rightEnd => false
  accept := A.accept

private theorem drop_eq_getElem_cons {α : Type} :
    ∀ (w : List α) (i : ℕ) (hi : i < w.length),
      w.drop i = (w[i]'hi) :: w.drop (i + 1)
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: v, i + 1, hi =>
      drop_eq_getElem_cons v i (by simp only [List.length_cons] at hi; omega)

private theorem fullTape_getElem_sym {α : Type} (w : List α) (i : ℕ) (hi : i < w.length) :
    (TwoWayDFA.fullTape w)[i + 1]'(by simp; omega) = .sym (w[i]'hi) := by
  simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, List.cons_append,
    List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp; omega), List.getElem_map]

private theorem dfaToTwoWayNFA_reach_prefix [DecidableEq Q] (A : RS59DFA Q α) (w : List α) :
    ∀ {t : ℕ} {q₁ q₂ : Q} {p₁ p₂ : ℕ},
      (dfaToTwoWayNFA A).TapeReach (TwoWayDFA.fullTape w) t q₁ p₁ q₂ p₂ →
      1 ≤ p₁ → p₁ ≤ w.length + 1 →
      q₂ = A.evalFrom q₁ ((w.drop (p₁ - 1)).take t) ∧ p₂ = p₁ + t := by
  intro t q₁ q₂ p₁ p₂ hr hp1 hple
  induction hr with
  | zero _ => simp
  | @step t' q a q₂ pos pos₁ p₂ hst hrest ih =>
      obtain ⟨hpos, _, (⟨hstep, rfl⟩ | ⟨hstep, _, _⟩)⟩ := hst
      · have hne0 : pos ≠ 0 := by omega
        have hpos_le : pos ≤ w.length := by
          by_contra hgt
          have hlen := TwoWayDFA.fullTape_length w
          have heq : pos = w.length + 1 := by omega
          have hget : (TwoWayDFA.fullTape w)[pos]'hpos = .rightEnd := by
            simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, heq]
          simp [dfaToTwoWayNFA, hget] at hstep
        have hlt : pos - 1 < w.length := by omega
        have hpos_eq : pos = (pos - 1) + 1 := by omega
        have hget : (TwoWayDFA.fullTape w)[pos]'hpos = .sym (w[pos - 1]'hlt) := by
          have := fullTape_getElem_sym w (pos - 1) hlt
          simpa [← hpos_eq] using this
        have ha_eq : a = A.step q (w[pos - 1]'hlt) := by
          simp only [dfaToTwoWayNFA, hget, decide_eq_true_eq] at hstep
          exact hstep.1
        obtain ⟨hq2, hp2⟩ := ih (by omega) (by omega)
        refine ⟨?_, by omega⟩
        rw [hq2, ha_eq, drop_eq_getElem_cons w (pos - 1) hlt]
        have hsub : pos + 1 - 1 = (pos - 1) + 1 := by omega
        rw [hsub]
        rfl
      · cases hsym : (TwoWayDFA.fullTape w)[pos]'hpos with
        | leftEnd => simp [dfaToTwoWayNFA, hsym] at hstep
        | sym _ => simp [dfaToTwoWayNFA, hsym] at hstep
        | rightEnd => simp [dfaToTwoWayNFA, hsym] at hstep

private theorem dfaToTwoWayNFA_reach_exact [DecidableEq Q] (A : RS59DFA Q α) (w : List α) :
    (dfaToTwoWayNFA A).TapeReach (TwoWayDFA.fullTape w) (w.length + 1) A.start 0
      (A.eval w) (w.length + 1) := by
  have h0 : 0 < (TwoWayDFA.fullTape w).length := by simp
  have h1 : 1 < (TwoWayDFA.fullTape w).length := by simp
  have hstep0 : (dfaToTwoWayNFA A).stepConfig (TwoWayDFA.fullTape w) A.start 0 A.start 1 := by
    refine ⟨h0, h1, Or.inl ⟨?_, rfl⟩⟩
    simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, dfaToTwoWayNFA]
  suffices ∀ (v u : List α) (q : Q),
      u ++ v = w →
      (dfaToTwoWayNFA A).TapeReach (TwoWayDFA.fullTape w) v.length q (u.length + 1)
        (A.evalFrom q v) (w.length + 1) by
    have hrest := this w [] A.start rfl
    simpa [RS59DFA.eval] using TapeReach.step hstep0 hrest
  intro v
  induction v with
  | nil =>
      intro u q huv
      have hu : u = w := by simpa using huv
      subst hu
      exact TapeReach.zero (by simp)
  | cons a v ih =>
      intro u q huv
      have hlen_lt : u.length < w.length := by
        have := congrArg List.length huv
        simp only [List.length_append, List.length_cons] at this
        omega
      have hpos : u.length + 1 < (TwoWayDFA.fullTape w).length := by simp; omega
      have hpos' : u.length + 2 < (TwoWayDFA.fullTape w).length := by simp; omega
      have hget : (TwoWayDFA.fullTape w)[u.length + 1]'hpos = .sym a := by
        have hw_get : w[u.length]'hlen_lt = a := by
          have := congrArg (fun l => l[u.length]?) huv
          rw [List.getElem?_eq_getElem hlen_lt] at this
          simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at this
          exact Option.some.inj this.symm
        simpa [hw_get] using fullTape_getElem_sym w u.length hlen_lt
      have hstep : (dfaToTwoWayNFA A).stepConfig (TwoWayDFA.fullTape w) q (u.length + 1)
          (A.step q a) (u.length + 2) :=
        ⟨hpos, hpos', Or.inl ⟨by simp [dfaToTwoWayNFA, hget], rfl⟩⟩
      have ih' := ih (u ++ [a]) (A.step q a) (by simpa [List.append_assoc] using huv)
      simp only [List.length_append, List.length_singleton] at ih'
      exact TapeReach.step hstep ih'

/-- `dfaToTwoWayNFA A` accepts the exact same language as `A`. -/
theorem dfaToTwoWayNFA_accepts [DecidableEq Q] (A : RS59DFA Q α) (w : List α) :
    (dfaToTwoWayNFA A).accepts w ↔ A.accepts w := by
  constructor
  · rintro ⟨t, q₀, qf, hs0, hr, hacc⟩
    have hq0 : q₀ = A.start := by simpa [dfaToTwoWayNFA] using hs0
    subst hq0
    cases hr with
    | @step t' _ q₁ _ _ p₁ _ hst hrest =>
        have hp1 : q₁ = A.start ∧ p₁ = 1 := by
          obtain ⟨h, _, (⟨hs, rfl⟩ | ⟨hs, hp0, _⟩)⟩ := hst
          · have hget : (TwoWayDFA.fullTape w)[0]'h = .leftEnd := by
              simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
            simp only [dfaToTwoWayNFA, hget, decide_eq_true_eq] at hs
            exact ⟨hs.1, rfl⟩
          · omega
        rcases hp1 with ⟨rfl, rfl⟩
        obtain ⟨hqf, hpf⟩ := dfaToTwoWayNFA_reach_prefix A w hrest (le_refl 1) (by omega)
        have ht' : t' = w.length := by omega
        subst ht'
        simp only [Nat.sub_self, List.drop_zero, List.take_length] at hqf
        unfold RS59DFA.accepts RS59DFA.eval
        rw [← hqf]
        exact hacc
  · intro hacc
    exact ⟨w.length + 1, A.start, A.eval w, by simp [dfaToTwoWayNFA],
      dfaToTwoWayNFA_reach_exact A w, hacc⟩

end TwoWayNFA

/-! ## Section 3: Prefix Tables, Suffix Tables, and the Universal 2NFA (Lemma 1) -/

/-- A prefix table on `[n]` (`Fin n`) maps each state `u` to a nonempty subset `f(u) ⊆ [n]` such
that some starting state `s` satisfies `f(s) ⊆ f(j)` for all `j`. -/
@[ext]
structure PrefixTable (n : ℕ) where
  -- Right-exit state set `f(u) ⊆ [n]` when re-entering at `u`.
  toFun : Fin n → Finset (Fin n)
  -- Every row `f(u)` is nonempty.
  nonempty' : ∀ u : Fin n, (toFun u).Nonempty
  -- At least one starting state has minimal row under subset inclusion.
  has_start' : ∃ s : Fin n, ∀ j : Fin n, toFun s ⊆ toFun j

instance (n : ℕ) : CoeFun (PrefixTable n) (fun _ => Fin n → Finset (Fin n)) where
  coe := PrefixTable.toFun

namespace PrefixTable

/-- Decidable equality on `PrefixTable n`. -/
instance decidableEq (n : ℕ) : DecidableEq (PrefixTable n) := fun f g =>
  if h : f.toFun = g.toFun then isTrue (PrefixTable.ext h)
  else isFalse (fun heq => h (congrArg toFun heq))

/-- Equivalence between `PrefixTable n` and the corresponding decidable subtype of
`Fin n → Finset (Fin n)`. -/
def equivSubtype (n : ℕ) :
    PrefixTable n ≃
      { f : Fin n → Finset (Fin n) //
        (∀ u, (f u).Nonempty) ∧ (∃ s, ∀ j, f s ⊆ f j) } where
  toFun f := ⟨f.toFun, f.nonempty', f.has_start'⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance fintype (n : ℕ) : Fintype (PrefixTable n) :=
  Fintype.ofEquiv _ (equivSubtype n).symm

/-- Number of edges `|f| = ∑ u, |f(u)|` in a prefix table. -/
def edgeCount {n : ℕ} (f : PrefixTable n) : ℕ :=
  ∑ u : Fin n, (f u).card

/-- Predicate characterizing starting states of `f`: `∀ j, f s ⊆ f j`. -/
def IsStart {n : ℕ} (f : PrefixTable n) (s : Fin n) : Prop :=
  ∀ j : Fin n, f s ⊆ f j

instance decidableIsStart {n : ℕ} (f : PrefixTable n) : DecidablePred f.IsStart :=
  fun s => inferInstanceAs (Decidable (∀ j : Fin n, f s ⊆ f j))

/-- The set of all starting states of `f` (always nonempty). -/
def startFinset {n : ℕ} (f : PrefixTable n) : Finset (Fin n) :=
  Finset.univ.filter f.IsStart

/-- `startFinset f` is always nonempty. -/
theorem startFinset_nonempty {n : ℕ} (f : PrefixTable n) : f.startFinset.Nonempty := by
  obtain ⟨s, hs⟩ := f.has_start'
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩

/-- Minimal starting state `s(f)` of a prefix table `f`. -/
def startState {n : ℕ} (f : PrefixTable n) : Fin n :=
  f.startFinset.min' f.startFinset_nonempty

/-- `startState f` is a starting state of `f`. -/
theorem startState_isStart {n : ℕ} (f : PrefixTable n) : f.IsStart f.startState :=
  (Finset.mem_filter.mp (f.startFinset.min'_mem f.startFinset_nonempty)).2

/-- `f (startState f) ⊆ f j` for every `j`. -/
theorem startState_subset {n : ℕ} (f : PrefixTable n) (j : Fin n) :
    f f.startState ⊆ f j :=
  f.startState_isStart j

/-- `startState f ≤ s` for every starting state `s` of `f`. -/
theorem startState_le {n : ℕ} (f : PrefixTable n) {s : Fin n} (hs : f.IsStart s) :
    f.startState ≤ s :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

/-- All starting states of `f` map to the exact same subset `f (startState f)`. -/
theorem eq_startState_of_isStart {n : ℕ} (f : PrefixTable n) {s : Fin n} (hs : f.IsStart s) :
    f s = f f.startState :=
  Finset.Subset.antisymm (hs f.startState) (f.startState_subset s)

end PrefixTable

/-- A suffix table on `[n]` maps each `i : Fin n` either to `[n] ∪ {Accept}` (encoded as `none`,
indicating acceptance is reachable from `i`) or to a subset `some S` of `[n]` (left-crossing
states from `i` without direct acceptance), with at least one accepting index `none`. -/
@[ext]
structure SuffixTable (n : ℕ) where
  -- Outcome at each suffix entry state: `none` for `[n] ∪ {Accept}`, `some S` for `S ⊆ [n]`.
  toFun : Fin n → Option (Finset (Fin n))
  -- At least one state leads directly to acceptance.
  has_accept' : ∃ i : Fin n, (toFun i).isNone = true

namespace SuffixTable

/-- Decidable equality on `SuffixTable n`. -/
instance decidableEq (n : ℕ) : DecidableEq (SuffixTable n) := fun g h =>
  if heq : g.toFun = h.toFun then isTrue (SuffixTable.ext heq)
  else isFalse (fun hgh => heq (congrArg toFun hgh))

/-- Equivalence between `SuffixTable n` and the corresponding decidable subtype of
`Fin n → Option (Finset (Fin n))`. -/
def equivSubtype (n : ℕ) :
    SuffixTable n ≃
      { g : Fin n → Option (Finset (Fin n)) // ∃ i : Fin n, (g i).isNone = true } where
  toFun g := ⟨g.toFun, g.has_accept'⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance fintype (n : ℕ) : Fintype (SuffixTable n) :=
  Fintype.ofEquiv _ (equivSubtype n).symm

/-- Acceptance set `A(g) = { i | Accept ∈ g(i) }`. -/
def acceptSet {n : ℕ} (g : SuffixTable n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (g.toFun i).isNone)

/-- `A(g)` is always nonempty. -/
theorem acceptSet_nonempty {n : ℕ} (g : SuffixTable n) : g.acceptSet.Nonempty := by
  obtain ⟨i, hi⟩ := g.has_accept'
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Left-crossing neighborhood `g(i) ∩ [n]` in `H(g)`: equals `Finset.univ` when `i ∈ A(g)`. -/
def targets {n : ℕ} (g : SuffixTable n) (i : Fin n) : Finset (Fin n) :=
  match g.toFun i with
  | none => Finset.univ
  | some S => S

/-- `i ∈ A(g)` iff `g.toFun i = none`. -/
theorem mem_acceptSet_iff {n : ℕ} (g : SuffixTable n) (i : Fin n) :
    i ∈ g.acceptSet ↔ g.toFun i = none := by
  simp [acceptSet]

/-- If `i ∈ g.acceptSet`, then `g.targets i = Finset.univ`. -/
theorem targets_of_mem_acceptSet {n : ℕ} (g : SuffixTable n) {i : Fin n} (hi : i ∈ g.acceptSet) :
    g.targets i = Finset.univ := by
  rw [mem_acceptSet_iff] at hi
  simp [targets, hi]

end SuffixTable

/-- Directed bipartite graph on left vertices `U` and right vertices `V`. -/
structure BipGraph (U V : Type) where
  -- Forward arcs `U → V`.
  lr : U → Finset V
  -- Backward arcs `V → U`.
  rl : V → Finset U

namespace BipGraph

/-- Exact `k`-cycle (`2k`-edge) alternating reachability `u ⇝ u'` on the left part `U`. -/
inductive ReachLSteps {U V : Type} (G : BipGraph U V) : ℕ → U → U → Prop where
  -- Zero alternating cycles stay at `u`.
  | zero (u : U) : ReachLSteps G 0 u u
  -- One forward step `(u, v)` followed by one backward step `(v, u₁)` and `k` cycles.
  | step {k : ℕ} {u u₁ u₂ : U} {v : V} :
      v ∈ G.lr u → u₁ ∈ G.rl v → ReachLSteps G k u₁ u₂ → ReachLSteps G (k + 1) u u₂

/-- Appending one `(L→R, R→L)` pair to a `ReachLSteps` derivation. -/
theorem ReachLSteps.snoc {U V : Type} {G : BipGraph U V} {k : ℕ} {s u u' : U} {v : V}
    (h : ReachLSteps G k s u) (h1 : v ∈ G.lr u) (h2 : u' ∈ G.rl v) :
    ReachLSteps G (k + 1) s u' := by
  induction h with
  | zero _ => exact ReachLSteps.step h1 h2 (ReachLSteps.zero _)
  | step ha hb _ ih => exact ReachLSteps.step ha hb (ih h1)

/-- Transitivity of `ReachLSteps`, summing cycle counts. -/
theorem ReachLSteps.trans {U V : Type} {G : BipGraph U V} {k₁ k₂ : ℕ} {u₁ u₂ u₃ : U}
    (h1 : ReachLSteps G k₁ u₁ u₂) (h2 : ReachLSteps G k₂ u₂ u₃) :
    ReachLSteps G (k₁ + k₂) u₁ u₃ := by
  induction h1 with
  | zero _ => simpa using h2
  | step ha hb _ ih =>
      rw [Nat.add_right_comm]
      exact ReachLSteps.step ha hb (ih h2)

/-- `HasPathSteps G k s A` holds iff there is a `k`-cycle alternating path in `G` from
`s ∈ U` to some vertex `v ∈ A ⊆ V`. -/
def HasPathSteps {U V : Type} (G : BipGraph U V) (k : ℕ) (s : U) (A : Finset V) : Prop :=
  ∃ u v, ReachLSteps G k s u ∧ v ∈ G.lr u ∧ v ∈ A

/-- `HasPath G s A` holds iff `G` contains a directed path from `s ∈ U` to `A ⊆ V`. -/
def HasPath {U V : Type} (G : BipGraph U V) (s : U) (A : Finset V) : Prop :=
  ∃ k, HasPathSteps G k s A

end BipGraph

/-- Bipartite graph `G(f) ∪ H(g)` induced by a prefix table `f` and a suffix table `g`. -/
def tableGraph {n : ℕ} (f : PrefixTable n) (g : SuffixTable n) : BipGraph (Fin n) (Fin n) where
  lr := f.toFun
  rl := g.targets

/-- Bipartite path predicate for `(f, g)`: existence of a path in `G(f) ∪ H(g)` from
`(L, s(f))` to `(R, q)` for some `q ∈ A(g)`. -/
def tableAccepts {n : ℕ} (f : PrefixTable n) (g : SuffixTable n) : Prop :=
  (tableGraph f g).HasPath f.startState g.acceptSet

/-- The Petrov–Okhotin acceptance matrix `M^{(n)}_{f, g}` over `ℚ`. -/
noncomputable def universalMatrix (n : ℕ) : Matrix (PrefixTable n) (SuffixTable n) ℚ :=
  Matrix.of (fun f g => by classical exact if tableAccepts f g then 1 else 0)

/-- Alphabet `Γ_n` of the universal `n`-state 2NFA language `L_n`. -/
inductive UniversalSym (n : ℕ) where
  -- Initial state selector `(l, i)` for `i ∈ [n]`.
  | startMark (i : Fin n)
  -- Prefix-table symbol `(l, f)`.
  | prefixSym (f : PrefixTable n)
  -- Suffix-table symbol `(r, g)`.
  | suffixSym (g : SuffixTable n)
  deriving DecidableEq

/-- Finiteness of `UniversalSym n`. -/
instance (n : ℕ) : Fintype (UniversalSym n) :=
  Fintype.ofEquiv (Fin n ⊕ PrefixTable n ⊕ SuffixTable n)
    { toFun := fun
        | .inl i => .startMark i
        | .inr (.inl f) => .prefixSym f
        | .inr (.inr g) => .suffixSym g
      invFun := fun
        | .startMark i => .inl i
        | .prefixSym f => .inr (.inl f)
        | .suffixSym g => .inr (.inr g)
      left_inv := fun x => by rcases x with _ | _ | _ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- The fixed `n`-state universal 2NFA `A_n` (`hn : 0 < n`) recognizing `L_n` over `UniversalSym n`.
Fixes the paper's `δ(q, (r, q))` typo to `δ(q, (r, g))`: on `.suffixSym g`, if `Accept ∈ g(q)`
(`g.toFun q = none`) it moves `(q, +1)` onto `⊣`; otherwise it moves to `S × {-1}`. -/
def universal2NFA (n : ℕ) (_hn : 0 < n) : TwoWayNFA (Fin n) (UniversalSym n) where
  start := fun q => decide (q.val = 0)
  step := fun q s q' d =>
    match s with
    | .leftEnd => decide (q' = q ∧ d = .R)
    | .sym (.startMark i) => decide (q' = i ∧ d = .R)
    | .sym (.prefixSym f) => decide (q' ∈ f q ∧ d = .R)
    | .sym (.suffixSym g) =>
        match g.toFun q with
        | none => decide (q' = q ∧ d = .R)
        | some S => decide (q' ∈ S ∧ d = .L)
    | .rightEnd => false
  accept := fun _ => true

/-- Prefix string `(l, s(f)) (l, f)` corresponding to `f`. -/
def universalPrefix {n : ℕ} (f : PrefixTable n) : List (UniversalSym n) :=
  [.startMark f.startState, .prefixSym f]

/-- Suffix string `(r, g)` corresponding to `g`. -/
def universalSuffix {n : ℕ} (g : SuffixTable n) : List (UniversalSym n) :=
  [.suffixSym g]

/-- Full 3-symbol probe string `(l, s(f)) (l, f) (r, g)` for `(f, g)`. -/
def universalWord {n : ℕ} (f : PrefixTable n) (g : SuffixTable n) : List (UniversalSym n) :=
  universalPrefix f ++ universalSuffix g

private theorem universalWord_tape_len {n : ℕ} (f : PrefixTable n) (g : SuffixTable n) :
    (TwoWayDFA.fullTape (universalWord f g)).length = 5 := by
  simp [universalWord, universalPrefix, universalSuffix]

private theorem universalWord_tape_0 {n : ℕ} (f : PrefixTable n) (g : SuffixTable n) :
    (TwoWayDFA.fullTape (universalWord f g))[0]'(by rw [universalWord_tape_len]; omega) =
      .leftEnd := by
  simp [universalWord, universalPrefix, universalSuffix, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

private theorem universalWord_tape_1 {n : ℕ} (f : PrefixTable n) (g : SuffixTable n) :
    (TwoWayDFA.fullTape (universalWord f g))[1]'(by rw [universalWord_tape_len]; omega) =
      .sym (.startMark f.startState) := by
  simp [universalWord, universalPrefix, universalSuffix, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

private theorem universalWord_tape_2 {n : ℕ} (f : PrefixTable n) (g : SuffixTable n) :
    (TwoWayDFA.fullTape (universalWord f g))[2]'(by rw [universalWord_tape_len]; omega) =
      .sym (.prefixSym f) := by
  simp [universalWord, universalPrefix, universalSuffix, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

private theorem universalWord_tape_3 {n : ℕ} (f : PrefixTable n) (g : SuffixTable n) :
    (TwoWayDFA.fullTape (universalWord f g))[3]'(by rw [universalWord_tape_len]; omega) =
      .sym (.suffixSym g) := by
  simp [universalWord, universalPrefix, universalSuffix, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

private theorem universal2NFA_reach_of_hasPath {n : ℕ} (hn : 0 < n)
    (f : PrefixTable n) (g : SuffixTable n) {k : ℕ} {a u v : Fin n}
    (hreach : (tableGraph f g).ReachLSteps k a u)
    (hv : v ∈ f u) (hacc : v ∈ g.acceptSet) :
    ∃ t qf, (universal2NFA n hn).TapeReach (TwoWayDFA.fullTape (universalWord f g)) t a 2 qf 4 := by
  have hlen := universalWord_tape_len f g
  have hc2 := universalWord_tape_2 f g
  have hc3 := universalWord_tape_3 f g
  induction hreach with
  | zero a₀ =>
      have hstep1 : (universal2NFA n hn).stepConfig
          (TwoWayDFA.fullTape (universalWord f g)) a₀ 2 v 3 :=
        ⟨by omega, by omega, Or.inl ⟨by simp [universal2NFA, hc2, hv], rfl⟩⟩
      rw [SuffixTable.mem_acceptSet_iff] at hacc
      have hstep2 : (universal2NFA n hn).stepConfig
          (TwoWayDFA.fullTape (universalWord f g)) v 3 v 4 :=
        ⟨by omega, by omega, Or.inl ⟨by simp [universal2NFA, hc3, hacc], rfl⟩⟩
      exact ⟨2, v, TwoWayNFA.TapeReach.step hstep1
        (TwoWayNFA.TapeReach.step hstep2 (TwoWayNFA.TapeReach.zero (by omega)))⟩
  | @step k' a₀ a₁ u' b hab hba hrest ih =>
      have hab' : b ∈ f a₀ := hab
      have hstep1 : (universal2NFA n hn).stepConfig
          (TwoWayDFA.fullTape (universalWord f g)) a₀ 2 b 3 :=
        ⟨by omega, by omega, Or.inl ⟨by simp [universal2NFA, hc2, hab'], rfl⟩⟩
      cases hgb : g.toFun b with
      | none =>
          have hstep2 : (universal2NFA n hn).stepConfig
              (TwoWayDFA.fullTape (universalWord f g)) b 3 b 4 :=
            ⟨by omega, by omega, Or.inl ⟨by simp [universal2NFA, hc3, hgb], rfl⟩⟩
          exact ⟨2, b, TwoWayNFA.TapeReach.step hstep1
            (TwoWayNFA.TapeReach.step hstep2 (TwoWayNFA.TapeReach.zero (by omega)))⟩
      | some S =>
          have ha₁ : a₁ ∈ S := by
            simpa [tableGraph, SuffixTable.targets, hgb] using hba
          have hstep2 : (universal2NFA n hn).stepConfig
              (TwoWayDFA.fullTape (universalWord f g)) b 3 a₁ 2 :=
            ⟨by omega, by omega, Or.inr ⟨by simp [universal2NFA, hc3, hgb, ha₁], by omega, rfl⟩⟩
          obtain ⟨t', qf, ht'⟩ := ih hv
          exact ⟨t' + 2, qf, TwoWayNFA.TapeReach.step hstep1 (TwoWayNFA.TapeReach.step hstep2 ht')⟩

private theorem hasPath_of_universal2NFA_reach_pos2 {n : ℕ} (hn : 0 < n)
    (f : PrefixTable n) (g : SuffixTable n) :
    ∀ (t : ℕ) (u qf : Fin n),
      (universal2NFA n hn).TapeReach (TwoWayDFA.fullTape (universalWord f g)) t u 2 qf 4 →
      (tableGraph f g).HasPath u g.acceptSet := by
  have hc2 := universalWord_tape_2 f g
  have hc3 := universalWord_tape_3 f g
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro u qf hr
      cases hr with
      | @step t₁ _ v _ _ p₁ _ hst1 hr1 =>
          have hv : v ∈ f u ∧ p₁ = 3 := by
            obtain ⟨h, _, (⟨hs, rfl⟩ | ⟨hs, _, _⟩)⟩ := hst1
            · rw [hc2] at hs
              simp only [universal2NFA, decide_eq_true_eq] at hs
              exact ⟨hs.1, rfl⟩
            · rw [hc2] at hs
              simp [universal2NFA] at hs
          rcases hv with ⟨hvu, rfl⟩
          cases hr1 with
          | @step t₂ _ u₁ _ _ p₂ _ hst2 hr2 =>
              cases hgv : g.toFun v with
              | none =>
                  have hacc : v ∈ g.acceptSet := (SuffixTable.mem_acceptSet_iff g v).mpr hgv
                  exact ⟨0, u, v, BipGraph.ReachLSteps.zero u, hvu, hacc⟩
              | some S =>
                  have hu₁ : u₁ ∈ S ∧ p₂ = 2 := by
                    obtain ⟨h, _, (⟨hs, rfl⟩ | ⟨hs, _, rfl⟩)⟩ := hst2
                    · rw [hc3] at hs
                      simp [universal2NFA, hgv] at hs
                    · rw [hc3] at hs
                      simp only [universal2NFA, hgv, decide_eq_true_eq] at hs
                      exact ⟨hs.1, rfl⟩
                  rcases hu₁ with ⟨hu₁S, rfl⟩
                  have hu₁_rl : u₁ ∈ (tableGraph f g).rl v := by
                    simpa [tableGraph, SuffixTable.targets, hgv] using hu₁S
                  obtain ⟨k, u₂, v₂, hreach, hvu₂, hv₂⟩ := ih t₂ (by omega) u₁ qf hr2
                  exact ⟨k + 1, u₂, v₂, BipGraph.ReachLSteps.step hvu hu₁_rl hreach, hvu₂, hv₂⟩

/-- **Lemma 1 (`graph_acceptance_lemma`):** the universal `n`-state 2NFA `universal2NFA n hn`
accepts `(l, s(f))(l, f)(r, g)` iff `G(f) ∪ H(g)` contains a path from `(L, s(f))` to `(R, q)`
for some `q ∈ A(g)`. -/
theorem universal2NFA_accepts_iff_hasPath {n : ℕ} (hn : 0 < n)
    (f : PrefixTable n) (g : SuffixTable n) :
    (universal2NFA n hn).accepts (universalWord f g) ↔ tableAccepts f g := by
  have hlen := universalWord_tape_len f g
  have hc0 := universalWord_tape_0 f g
  have hc1 := universalWord_tape_1 f g
  have hwlen : (universalWord f g).length + 1 = 4 := by
    simp [universalWord, universalPrefix, universalSuffix]
  constructor
  · rintro ⟨t, q₀, qf, _, hr, _⟩
    rw [hwlen] at hr
    cases hr with
    | @step t₁ _ q₁ _ _ p₁ _ hst0 hr0 =>
        have hq₁ : q₁ = q₀ ∧ p₁ = 1 := by
          obtain ⟨h, _, (⟨hs, rfl⟩ | ⟨hs, hp0, _⟩)⟩ := hst0
          · rw [hc0] at hs
            simp only [universal2NFA, decide_eq_true_eq] at hs
            exact ⟨hs.1, rfl⟩
          · omega
        rcases hq₁ with ⟨rfl, rfl⟩
        cases hr0 with
        | @step t₂ _ q₂ _ _ p₂ _ hst1 hr1 =>
            have hq₂ : q₂ = f.startState ∧ p₂ = 2 := by
              obtain ⟨h, _, (⟨hs, rfl⟩ | ⟨hs, _, _⟩)⟩ := hst1
              · rw [hc1] at hs
                simp only [universal2NFA, decide_eq_true_eq] at hs
                exact ⟨hs.1, rfl⟩
              · rw [hc1] at hs
                simp [universal2NFA] at hs
            rcases hq₂ with ⟨rfl, rfl⟩
            exact hasPath_of_universal2NFA_reach_pos2 hn f g t₂ f.startState qf hr1
  · rintro ⟨k, u, v, hreach, hvu, hacc⟩
    obtain ⟨t, qf, ht⟩ := universal2NFA_reach_of_hasPath hn f g hreach hvu hacc
    let q₀ : Fin n := ⟨0, hn⟩
    have hstep0 : (universal2NFA n hn).stepConfig
        (TwoWayDFA.fullTape (universalWord f g)) q₀ 0 q₀ 1 :=
      ⟨by omega, by omega, Or.inl ⟨by simp [universal2NFA, hc0], rfl⟩⟩
    have hstep1 : (universal2NFA n hn).stepConfig
        (TwoWayDFA.fullTape (universalWord f g)) q₀ 1 f.startState 2 :=
      ⟨by omega, by omega, Or.inl ⟨by simp [universal2NFA, hc1], rfl⟩⟩
    refine ⟨t + 2, q₀, qf, by simp [universal2NFA, q₀], ?_, rfl⟩
    rw [hwlen]
    exact TwoWayNFA.TapeReach.step hstep0 (TwoWayNFA.TapeReach.step hstep1 ht)

/-- Any UFA recognizing `L(universal2NFA n hn)` requires at least `(universalMatrix n).rank`
states. -/
theorem universal2NFA_ufa_rank_lower_bound {n : ℕ} (hn : 0 < n) {Q : Type} [Fintype Q]
    (U : RS59NFA Q (UniversalSym n)) (hU : IsUnambiguousNFA U)
    (hL : ∀ w, U.accepts w ↔ (universal2NFA n hn).accepts w) :
    (universalMatrix n).rank ≤ Fintype.card Q := by
  have hmat : universalMatrix n =
      schmidtMatrix (universal2NFA n hn).accepts universalPrefix universalSuffix := by
    ext f g
    simp only [universalMatrix, schmidtMatrix, Matrix.of_apply]
    have heq : tableAccepts f g ↔
        (universal2NFA n hn).accepts (universalPrefix f ++ universalSuffix g) :=
      (universal2NFA_accepts_iff_hasPath hn f g).symm
    by_cases h : tableAccepts f g
    · simp [h, heq.mp h]
    · have h' : ¬ (universal2NFA n hn).accepts (universalPrefix f ++ universalSuffix g) :=
        fun h1 => h (heq.mpr h1)
      simp [h, h']
  rw [hmat]
  exact schmidt_rank_lower_bound U hU (universal2NFA n hn).accepts hL universalPrefix universalSuffix

end PNP.PetrovOkhotin2NFAtoUFACore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import PNP.JJ25KPlusOneAndKWitnessesCore

/-!
# Tight `k`-Letter Witnesses (Reachability) and Binary Impossibility (`k = 3`)

This module formalizes the foundational Section 4.4 results of Jozef Jirásek and Galina Jirásková,
*State Complexity of Multiple Concatenation* (`https://arxiv.org/abs/2511.03814v2` / DCFS '20):

## Main Results

1. **Section 1 — Valid-Tuple Quotient Helpers:** Generic reachability and distinguishability
   reductions from optimal `DFA` witnesses (`rs59_drop_unreachable_lt`, `rs59_merge_equiv_lt`,
   `concat_optimal_valid_reach_and_dist`, and `valid_tuple_lower_bound_of_reach_dist`).
2. **Section 2 — `thm17WitnessDFA` Reachability (`3 ≤ k`):** Definition of the `k`-letter witness
   family `thm17WitnessDFA` and proof that every valid tuple is reachable (`thm17_all_valid_reachable`).
3. **Section 3 — `Theorem 19` (`k = 3` binary impossibility):** No binary triple `(A₀, A₁, A₂)`
   over `Bool` with `2 ≤ nᵢ` reaches `#τ₃(n₀, n₁, n₂)`.

Distinguishability and exact optimality for `Theorem 17` and `Corollary 18`, together with
`Claim 20`, guarded `Proposition 21` (`4 ≤ k`, plus `k = 2, 3, 4` counterexamples),
`Example 22`, `Theorem 23` (`1 / 2^{2k-2}` + `Figure 15` typo witness), `Theorem 24`,
and `JJ25MultipleConcatAtlas`, are formalized in `PNP.JJ25MultipleConcatAtlas`.
-/

namespace PNP.JJ25TernaryOptimalityAndBinaryLBTheorem

open PNP.MF71AutomataSuccinctnessCore
open PNP.RS59FiniteAutomataCore
open PNP.JJ25MultipleConcatUpperBoundCore
open PNP.JJ25KPlusOneAndKWitnessesCore

/-! ## Section 1: Generic Optimal-Witness Reachability & Distinguishability Helpers -/

/-- Evaluating `M` on `u ++ v` from `q` equals evaluating `v` from `M.evalFrom q u`. -/
theorem rs59_evalFrom_append {Q α : Type} (M : RS59DFA Q α) (q : Q) (u v : List α) :
    M.evalFrom q (u ++ v) = M.evalFrom (M.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

/-- Evaluating `M` on `w ++ [a]` steps `M.eval w` by `a`. -/
theorem rs59_eval_append_single {Q α : Type} (M : RS59DFA Q α) (w : List α) (a : α) :
    M.eval (w ++ [a]) = M.step (M.eval w) a := by
  unfold RS59DFA.eval
  rw [rs59_evalFrom_append]
  rfl

/-- Restricting a finite `RS59DFA` to its reachable states preserves its language and strictly
reduces state count whenever an unreachable state exists. -/
theorem rs59_drop_unreachable_lt {Q α : Type} [Fintype Q] (M : RS59DFA Q α)
    (hunreach : ∃ x : Q, ∀ w : List α, M.eval w ≠ x) :
    ∃ (Q' : Type) (_ : Fintype Q') (D : DFA α Q'),
      D.accepts = rs59Lang M ∧ dfaSize D < Fintype.card Q := by
  classical
  let Reach := { q : Q // ∃ w : List α, M.eval w = q }
  let R : RS59DFA Reach α :=
    { start := ⟨M.start, [], rfl⟩
      step := fun r a =>
        ⟨M.step r.1 a, let ⟨w, hw⟩ := r.2; ⟨w ++ [a], by rw [rs59_eval_append_single, hw]⟩⟩
      accept := fun r => M.accept r.1 }
  have hevalFrom : ∀ (r : Reach) (w : List α), (R.evalFrom r w).1 = M.evalFrom r.1 w := by
    intro r w
    induction w generalizing r with
    | nil => rfl
    | cons a w ih => exact ih (R.step r a)
  have hacc : (rs59ToMathlibDFA R).accepts = rs59Lang M := by
    ext w
    rw [rs59ToMathlibDFA_accepts, mem_rs59Lang]
    exact iff_of_eq (congrArg (· = true) (congrArg M.accept (hevalFrom R.start w)))
  refine ⟨Reach, inferInstance, rs59ToMathlibDFA R, hacc, ?_⟩
  · obtain ⟨x, hx⟩ := hunreach
    change Fintype.card Reach < Fintype.card Q
    exact Fintype.card_subtype_lt (x := x) (by rintro ⟨w, hw⟩; exact hx w hw)

/-- Merging two distinct Myhill–Nerode equivalent states `x ≠ y` in a finite `RS59DFA` preserves
its language and strictly reduces the state count. -/
theorem rs59_merge_equiv_lt {Q α : Type} [Fintype Q] [DecidableEq Q] (M : RS59DFA Q α)
    {x y : Q} (hxy : x ≠ y)
    (heq : ∀ z : List α, M.accept (M.evalFrom x z) = M.accept (M.evalFrom y z)) :
    ∃ (Q' : Type) (_ : Fintype Q') (D : DFA α Q'),
      D.accepts = rs59Lang M ∧ dfaSize D < Fintype.card Q := by
  let Q' := { r : Q // r ≠ y }
  let proj : Q → Q' := fun q =>
    ⟨if q = y then x else q, by
      intro h
      split_ifs at h with hq
      · exact hxy h
      · exact hq h⟩
  let M' : RS59DFA Q' α :=
    { start := proj M.start
      step := fun r a => proj (M.step r.1 a)
      accept := fun r => M.accept r.1 }
  have hproj_accept : ∀ (q : Q) (w : List α),
      M'.accept (M'.evalFrom (proj q) w) = M.accept (M.evalFrom q w) := by
    intro q w
    induction w generalizing q with
    | nil =>
      change M.accept (proj q).1 = M.accept q
      by_cases hq : q = y
      · simp only [proj, hq, ↓reduceIte]
        simpa [RS59DFA.evalFrom] using heq []
      · simp only [proj, hq, ↓reduceIte]
    | cons a w ih =>
      have ih1 := ih (M.step (proj q).1 a)
      have hstep : M'.step (proj q) a = proj (M.step (proj q).1 a) := rfl
      change M'.accept (M'.evalFrom (M'.step (proj q) a) w) = _
      rw [hstep, ih1]
      change M.accept (M.evalFrom (proj q).1 (a :: w)) = M.accept (M.evalFrom q (a :: w))
      by_cases hq : q = y
      · simp only [proj, hq, ↓reduceIte]
        exact heq (a :: w)
      · simp only [proj, hq, ↓reduceIte]
  have hacc : (rs59ToMathlibDFA M').accepts = rs59Lang M := by
    ext w
    rw [rs59ToMathlibDFA_accepts, mem_rs59Lang]
    exact iff_of_eq (congrArg (· = true) (hproj_accept M.start w))
  refine ⟨Q', inferInstance, rs59ToMathlibDFA M', hacc, ?_⟩
  · change Fintype.card Q' < Fintype.card Q
    exact Fintype.card_subtype_lt (x := y) (by intro hy; exact hy rfl)

/-- If a `k`-tuple of DFAs attains the full `#τ_k` bound (every `DFA` accepting `kConcat` has at
least `#τ_k` states) and each component accepts or satisfies `validTupleDFA`, then every valid
tuple is reachable and every pair of distinct valid tuples is Myhill–Nerode distinguishable in
`concatSubsetDFA`. -/
theorem concat_optimal_valid_reach_and_dist {k : ℕ} (hk : 2 ≤ k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (_hacc_start : ∀ i : Fin k, i.val + 1 < k → (A i).accept (A i).start = false)
    (_hcard : Fintype.card { S : ConcatTuple Q // IsValidTuple (Nat.lt_of_lt_of_le (by omega) hk) A S } =
      tauBound hk (fun i => Fintype.card (Q i)))
    (hopt : ∀ (Q' : Type) [Fintype Q'] (D : DFA α Q'),
      D.accepts = kConcat (fun i => rs59Lang (A i)) →
      tauBound hk (fun i => Fintype.card (Q i)) ≤ dfaSize D) :
    (∀ T : ConcatTuple Q, IsValidTuple (Nat.lt_of_lt_of_le (by omega) hk) A T →
      ∃ w : List α, (concatSubsetDFA (Nat.lt_of_lt_of_le (by omega) hk) A).eval w = T) ∧
    (∀ T₁ T₂ : ConcatTuple Q,
      IsValidTuple (Nat.lt_of_lt_of_le (by omega) hk) A T₁ →
      IsValidTuple (Nat.lt_of_lt_of_le (by omega) hk) A T₂ →
      T₁ ≠ T₂ → ∃ z : List α,
        (concatSubsetDFA (Nat.lt_of_lt_of_le (by omega) hk) A).accept
          ((concatSubsetDFA (Nat.lt_of_lt_of_le (by omega) hk) A).evalFrom T₁ z) ≠
        (concatSubsetDFA (Nat.lt_of_lt_of_le (by omega) hk) A).accept
          ((concatSubsetDFA (Nat.lt_of_lt_of_le (by omega) hk) A).evalFrom T₂ z)) := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (by omega) hk
  let V := validTupleDFA hk0 A
  have hVlang : rs59Lang V = kConcat (fun i => rs59Lang (A i)) := by
    ext w
    rw [mem_rs59Lang]
    have h1 : V.accepts w ↔ (concatSubsetDFA hk0 A).accepts w := by
      have hev := validTupleDFA_evalFrom hk0 A V.start w
      exact iff_of_eq (congrArg (· = true) (congrArg (concatSubsetDFA hk0 A).accept hev))
    exact h1.trans (concatSubsetDFA_accepts hk0 A w)
  constructor
  · intro T hT
    by_contra hmiss
    have hunreach : ∃ x : { S : ConcatTuple Q // IsValidTuple hk0 A S },
        ∀ w : List α, V.eval w ≠ x := by
      refine ⟨⟨T, hT⟩, fun w hw => hmiss ⟨w, ?_⟩⟩
      have h1 : (V.evalFrom V.start w).1 = T := congrArg Subtype.val hw
      rwa [validTupleDFA_evalFrom hk0 A V.start w] at h1
    obtain ⟨Q', _, D, hD, hlt⟩ := rs59_drop_unreachable_lt V hunreach
    have hlb := hopt Q' D (hD.trans hVlang)
    omega
  · intro T₁ T₂ hT₁ hT₂ hne
    by_contra hnodist
    have heq : ∀ z : List α, V.accept (V.evalFrom ⟨T₁, hT₁⟩ z) = V.accept (V.evalFrom ⟨T₂, hT₂⟩ z) := by
      intro z
      by_contra hdiff
      have hdiff' : (concatSubsetDFA hk0 A).accept ((V.evalFrom ⟨T₁, hT₁⟩ z).1) ≠
          (concatSubsetDFA hk0 A).accept ((V.evalFrom ⟨T₂, hT₂⟩ z).1) := hdiff
      rw [validTupleDFA_evalFrom hk0 A ⟨T₁, hT₁⟩ z,
        validTupleDFA_evalFrom hk0 A ⟨T₂, hT₂⟩ z] at hdiff'
      exact hnodist ⟨z, hdiff'⟩
    obtain ⟨Q', _, D, hD, hlt⟩ := rs59_merge_equiv_lt V (fun h => hne (congrArg Subtype.val h)) heq
    have hlb := hopt Q' D (hD.trans hVlang)
    omega

/-- Any `k`-tuple of DFAs for which all valid tuples are reachable and pairwise distinguishable in
`concatSubsetDFA` has every recognizing Mathlib `DFA` of size at least the valid-tuple count. -/
theorem valid_tuple_lower_bound_of_reach_dist {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (hreach : ∀ T : ConcatTuple Q, IsValidTuple hk A T →
      ∃ w : List α, (concatSubsetDFA hk A).eval w = T)
    (hdist : ∀ T₁ T₂ : ConcatTuple Q, IsValidTuple hk A T₁ → IsValidTuple hk A T₂ → T₁ ≠ T₂ →
      ∃ z : List α,
        (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom T₁ z) ≠
        (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom T₂ z))
    {Q' : Type} [Fintype Q'] (D : DFA α Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (A i))) :
    Fintype.card { S : ConcatTuple Q // IsValidTuple hk A S } ≤ dfaSize D := by
  classical
  choose w hw using fun S : { S : ConcatTuple Q // IsValidTuple hk A S } => hreach S.1 S.2
  refine myhill_nerode_dfa_card_lower_bound (kConcat (fun i => rs59Lang (A i))) D hD w ?_
  intro S T hne
  obtain ⟨z, hz⟩ := hdist S.1 T.1 S.2 T.2 (fun h => hne (Subtype.ext h))
  refine ⟨z, ?_⟩
  have hS : w S ++ z ∈ kConcat (fun i => rs59Lang (A i)) ↔
      (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom S.1 z) = true := by
    rw [← concatSubsetDFA_accepts hk A (w S ++ z)]
    change (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom
        (concatSubsetDFA hk A).start (w S ++ z)) = true ↔ _
    rw [rs59_evalFrom_append]
    change (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom
        ((concatSubsetDFA hk A).eval (w S)) z) = true ↔ _
    rw [hw S]
  have hT : w T ++ z ∈ kConcat (fun i => rs59Lang (A i)) ↔
      (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom T.1 z) = true := by
    rw [← concatSubsetDFA_accepts hk A (w T ++ z)]
    change (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom
        (concatSubsetDFA hk A).start (w T ++ z)) = true ↔ _
    rw [rs59_evalFrom_append]
    change (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom
        ((concatSubsetDFA hk A).eval (w T)) z) = true ↔ _
    rw [hw T]
  rw [hS, hT]
  cases ha : (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom S.1 z) <;>
    cases hb : (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom T.1 z) <;>
    simp_all

/-! ## Section 2: `k`-Letter Tight Witnesses (`Theorem 17` & `Corollary 18`, `k ≥ 3`) -/

/-- Positivity of every state count `n i` in `thm17WitnessDFA`. -/
lemma thm17_pos {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) : 0 < n i := by
  by_cases h0 : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    have := hi0 ▸ hn0; omega
  · by_cases hlast : i.val + 1 = k
    · have hil : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have := hil ▸ hnLast; omega
    · have := hnMid i (by omega) (by omega); omega

/-- Self-loop step on state `0` and cyclic increment elsewhere for the last witness DFA. -/
def thm17LastSelfStep (m : ℕ) (hm : 0 < m) (q : Fin m) : Fin m :=
  if q.val = 0 then q else finCycleStep m hm q

/-- State `0` is fixed by `thm17LastSelfStep`. -/
lemma thm17LastSelfStep_zero (m : ℕ) (hm : 0 < m) :
    thm17LastSelfStep m hm ⟨0, hm⟩ = ⟨0, hm⟩ := rfl

/-- Positive states follow `finCycleStep` under `thm17LastSelfStep`. -/
lemma thm17LastSelfStep_pos {m : ℕ} (hm : 0 < m) (q : Fin m) (hq : 0 < q.val) :
    thm17LastSelfStep m hm q = finCycleStep m hm q := by
  simp [thm17LastSelfStep, show q.val ≠ 0 by omega]

/-- Any iterate of `thm17LastSelfStep` fixes state `0`. -/
lemma iterate_thm17LastSelfStep_zero (m : ℕ) (hm : 0 < m) (t : ℕ) :
    (thm17LastSelfStep m hm)^[t] ⟨0, hm⟩ = ⟨0, hm⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, thm17LastSelfStep_zero]

/-- Iterating `thm17LastSelfStep` `t` times from `0 < q` without reaching `m` yields `q + t`. -/
lemma iterate_thm17LastSelfStep_add {m : ℕ} (hm : 0 < m) (t q : ℕ)
    (hq : 0 < q) (hqt : q + t < m) :
    (thm17LastSelfStep m hm)^[t] ⟨q, by omega⟩ = ⟨q + t, hqt⟩ := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hst : thm17LastSelfStep m hm ⟨q, by omega⟩ = ⟨q + 1, by omega⟩ := by
      rw [thm17LastSelfStep_pos hm _ hq]
      ext; simp [finCycleStep, Nat.mod_eq_of_lt (show q + 1 < m by omega)]
    rw [hst]
    simpa [Nat.add_assoc, Nat.add_comm 1 t] using ih (q + 1) (by omega) (by omega)

/-- Once `m ≤ q + t`, iterating `thm17LastSelfStep` reaches and stays at state `0`. -/
lemma iterate_thm17LastSelfStep_to_zero {m : ℕ} (hm : 0 < m) (t q : ℕ)
    (hq : 0 < q) (hqm : q < m) (hqt : m ≤ q + t) :
    (thm17LastSelfStep m hm)^[t] ⟨q, hqm⟩ = ⟨0, hm⟩ := by
  have hlt : m - q ≤ t := by omega
  have h1 : t = (t - (m - q)) + 1 + (m - q - 1) := by omega
  rw [h1, Nat.add_assoc, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [iterate_thm17LastSelfStep_add hm (m - q - 1) q hq (by omega)]
  have hwrap : thm17LastSelfStep m hm ⟨q + (m - q - 1), by omega⟩ = ⟨0, hm⟩ := by
    rw [thm17LastSelfStep_pos hm _ (by dsimp; omega)]
    ext; simp [finCycleStep, show q + (m - q - 1) + 1 = m by omega]
  change (thm17LastSelfStep m hm)^[t - (m - q)] (thm17LastSelfStep m hm ⟨q + (m - q - 1), by omega⟩) = _
  rw [hwrap, iterate_thm17LastSelfStep_zero]

/-- Middle witness components (`0 < i < k - 1`) satisfy `1 < n i`. -/
lemma thm17_next_pos {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (_hn0 : 2 ≤ n ⟨0, by omega⟩) (_hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (i : Fin k) (hi0 : i.val ≠ 0) (hil : i.val + 1 ≠ k) : 1 < n i := by
  have := hnMid i (by omega) (by omega); omega

/-- The `k`-letter tight witness DFA family `Aᵢ` of Theorem 17 (`3 ≤ k`, `n₀ ≥ 2`, `n_{k-1} ≥ 2`,
and `nᵢ ≥ 3` for `0 < i < k - 1`) over alphabet `Fin k`. -/
def thm17WitnessDFA (k : ℕ) (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (i : Fin k) : RS59DFA (Fin (n i)) (Fin k) where
  start := ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩
  step := fun q a =>
    let hni := thm17_pos hk n hn0 hnLast hnMid i
    if hi0 : i.val = 0 then
      if a.val = 0 then finCycleStep (n i) hni q else q
    else if hil : i.val + 1 = k then
      if a.val + 2 = k then finCycleStep (n i) hni q
      else if a.val + 1 = k then thm17LastSelfStep (n i) hni q
      else q
    else
      if a = i then finCycleStep (n i) hni q
      else if a.val = i.val + 1 then
        if q.val = 0 then ⟨0, hni⟩ else ⟨1, thm17_next_pos hk n hn0 hnLast hnMid i hi0 hil⟩
      else q
  accept q := decide (q.val = n i - 1)

/-- Accepting state characterization for `thm17WitnessDFA`: `q.val = n i - 1`. -/
lemma thm17_accept_iff {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (i : Fin k) (q : Fin (n i)) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid i).accept q = true ↔ q.val = n i - 1 := by
  simp [thm17WitnessDFA]

/-- The start state of `thm17WitnessDFA` is never accepting. -/
lemma thm17_accept_start_false {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid i).accept
      (thm17WitnessDFA k hk n hn0 hnLast hnMid i).start = false := by
  have h2 : 2 ≤ n i := by
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hi0 ▸ hn0
    · by_cases hl : i.val + 1 = k
      · have hil : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hil ▸ hnLast
      · have := hnMid i (by omega) (by omega); omega
  simp [thm17WitnessDFA, decide_eq_false_iff_not]; omega

/-- State `0` of every component of `thm17WitnessDFA` is non-accepting. -/
lemma thm17_accept_zero_false {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (i : Fin k)
    (h0 : 0 < n i) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid i).accept ⟨0, h0⟩ = false :=
  thm17_accept_start_false hk n hn0 hnLast hnMid i

/-- Component `j` of `thm17WitnessDFA` acts as identity on inactive letters `a`. -/
lemma thm17_step_eq_self_of_ne {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (j a : Fin k) (q : Fin (n j))
    (h1 : j.val = 0 → a.val ≠ 0)
    (h2 : j.val + 1 = k → a.val + 2 ≠ k ∧ a.val + 1 ≠ k)
    (h3 : 0 < j.val → j.val + 1 < k → a ≠ j ∧ a.val ≠ j.val + 1) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid j).step q a = q := by
  dsimp only [thm17WitnessDFA]
  by_cases h0 : j.val = 0
  · simp [h0, h1 h0]
  · by_cases hl : j.val + 1 = k
    · have h2' := h2 hl; simp [h0, hl, h2'.1, h2'.2]
    · have h3' := h3 (by omega) (by omega); simp [h0, hl, h3'.1, h3'.2]

/-- Component `0` cycles on letter `0`. -/
lemma thm17_step_zero_self {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i) (q : Fin (n ⟨0, by omega⟩)) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨0, by omega⟩).step q ⟨0, by omega⟩ =
      finCycleStep (n ⟨0, by omega⟩) (by omega) q := by
  simp [thm17WitnessDFA]

/-- Middle component `i` cycles on its own letter `i`. -/
lemma thm17_step_mid_self {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k) (q : Fin (n i)) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step q i =
      finCycleStep (n i) (thm17_pos hk n hn0 hnLast hnMid i) q := by
  have h0' : i.val ≠ 0 := by omega
  have hl' : i.val + 1 ≠ k := by omega
  simp [thm17WitnessDFA, h0', hl']

/-- Middle component `i` collapses `q = 0 ↦ 0` and `q > 0 ↦ 1` on letter `i + 1`. -/
lemma thm17_step_mid_succ {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (i : Fin k) (hi0 : 0 < i.val) (hil : i.val + 1 < k) (q : Fin (n i)) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid i).step q ⟨i.val + 1, hil⟩ =
      if q.val = 0 then ⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩
      else ⟨1, thm17_next_pos hk n hn0 hnLast hnMid i (by omega) (by omega)⟩ := by
  have h0' : i.val ≠ 0 := by omega
  have hl' : i.val + 1 ≠ k := by omega
  have hne : (⟨i.val + 1, hil⟩ : Fin k) ≠ i := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [thm17WitnessDFA, h0', hl', hne]

/-- Last component `k - 1` cycles on letter `k - 2`. -/
lemma thm17_step_last_prev {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (q : Fin (n ⟨k - 1, by omega⟩)) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 1, by omega⟩).step q ⟨k - 2, by omega⟩ =
      finCycleStep (n ⟨k - 1, by omega⟩) (by omega) q := by
  have h0' : (⟨k - 1, by omega⟩ : Fin k).val ≠ 0 := by dsimp; omega
  have hl' : (⟨k - 1, by omega⟩ : Fin k).val + 1 = k := by dsimp; omega
  have hprev : (⟨k - 2, by omega⟩ : Fin k).val + 2 = k := by dsimp; omega
  simp [thm17WitnessDFA, h0', hl', hprev]

/-- Last component `k - 1` executes `thm17LastSelfStep` on letter `k - 1`. -/
lemma thm17_step_last_self {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (q : Fin (n ⟨k - 1, by omega⟩)) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 1, by omega⟩).step q ⟨k - 1, by omega⟩ =
      thm17LastSelfStep (n ⟨k - 1, by omega⟩) (by omega) q := by
  have h0' : (⟨k - 1, by omega⟩ : Fin k).val ≠ 0 := by dsimp; omega
  have hl' : (⟨k - 1, by omega⟩ : Fin k).val + 1 = k := by dsimp; omega
  have h2' : (⟨k - 1, by omega⟩ : Fin k).val + 2 ≠ k := by dsimp; omega
  simp [thm17WitnessDFA, h0', hl', h2']

/-- Start state `0` is preserved whenever `a ≠ j` (and not `j = k - 1 ∧ a = k - 2`). -/
lemma thm17_step_fixes_start {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (j a : Fin k) (hja : j ≠ a) (hlast : ¬ (j.val + 1 = k ∧ a.val + 2 = k)) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid j).step
      ⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩ a = ⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩ := by
  dsimp only [thm17WitnessDFA]
  by_cases hj0 : j.val = 0
  · have ha0 : a.val ≠ 0 := fun h => hja (Fin.ext (hj0.trans h.symm))
    simp [hj0, ha0]
  · by_cases hjl : j.val + 1 = k
    · have ha2 : a.val + 2 ≠ k := fun h => hlast ⟨hjl, h⟩
      by_cases ha1 : a.val + 1 = k
      · simp [hj0, hjl, ha2, ha1, thm17LastSelfStep_zero]
      · simp [hj0, hjl, ha2, ha1]
    · have haj : a ≠ j := hja.symm
      by_cases hsucc : a.val = j.val + 1
      · simp [hj0, hjl, haj, hsucc]
      · simp [hj0, hjl, haj, hsucc]

/-- Component `j` acts as identity on all non-active letters `a`. -/
lemma thm17_step_other {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (j a : Fin k) (hja : j ≠ a)
    (h1 : ¬ (0 < j.val ∧ j.val + 1 < k ∧ a.val = j.val + 1))
    (h2 : ¬ (j.val + 1 = k ∧ (a.val + 2 = k ∨ a.val + 1 = k))) (q : Fin (n j)) :
    (thm17WitnessDFA k hk n hn0 hnLast hnMid j).step q a = q := by
  refine thm17_step_eq_self_of_ne hk n hn0 hnLast hnMid j a q ?_ ?_ ?_
  · intro hj0 ha0; apply hja; ext; exact hj0.trans ha0.symm
  · intro hjl; exact ⟨fun ha2 => h2 ⟨hjl, Or.inl ha2⟩, fun ha1 => h2 ⟨hjl, Or.inr ha1⟩⟩
  · intro hj0 hjl; exact ⟨hja.symm, fun ha1 => h1 ⟨hj0, hjl, ha1⟩⟩

/-- Component `0` of `concatSubsetDFA` steps via direct image. -/
lemma thm17_concatStep_zero {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i))) (a : Fin k) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a
        ⟨0, by omega⟩ =
      (T ⟨0, by omega⟩).image
        (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨0, by omega⟩).step q a) := by
  rw [concatSubsetDFA_step_apply, epsPropagate_apply_zero]

/-- Successor component `m + 1` of `concatSubsetDFA` inserts `0` iff previous post-step accepts. -/
lemma thm17_concatStep_succ {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i))) (a : Fin k) {m : ℕ} (hm : m + 1 < k) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a
        ⟨m + 1, hm⟩ =
      if ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a ⟨m, Nat.lt_of_succ_lt hm⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true then
        insert ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨m + 1, hm⟩⟩
          ((T ⟨m + 1, hm⟩).image
            (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨m + 1, hm⟩).step q a))
      else
        (T ⟨m + 1, hm⟩).image
          (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨m + 1, hm⟩).step q a) := by
  change concatStepTuple (thm17WitnessDFA k hk n hn0 hnLast hnMid) T a ⟨m + 1, hm⟩ =
    if ∃ q ∈ concatStepTuple (thm17WitnessDFA k hk n hn0 hnLast hnMid) T a ⟨m, Nat.lt_of_succ_lt hm⟩,
        (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true then
      insert (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨m + 1, hm⟩).start
        ((T ⟨m + 1, hm⟩).image
          (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨m + 1, hm⟩).step q a))
    else
      (T ⟨m + 1, hm⟩).image
        (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨m + 1, hm⟩).step q a)
  rw [concatStepTuple_succ_apply]
  split_ifs <;> rfl

/-- Positive component `j` of `concatSubsetDFA` steps via `j - 1` acceptance check. -/
lemma thm17_concatStep_of_pos {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i))) (a : Fin k)
    {j : Fin k} (hj : 0 < j.val) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a j =
      if ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T a
            ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid
            ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).accept q = true then
        insert ⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩
          ((T j).image (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid j).step q a))
      else
        (T j).image (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid j).step q a) := by
  rcases j with ⟨jv, hjv⟩
  have hj_pos : 0 < jv := hj
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj_pos)
  subst hm_eq
  exact thm17_concatStep_succ hk n hn0 hnLast hnMid T a hjv

private lemma thm17_valid_accept_zero_mem {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    {T : ConcatTuple (fun i => Fin (n i))}
    (hV : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T)
    {m : ℕ} (hm : m + 1 < k)
    (hf : ⟨n ⟨m, Nat.lt_of_succ_lt hm⟩ - 1,
      Nat.sub_lt (thm17_pos hk n hn0 hnLast hnMid ⟨m, Nat.lt_of_succ_lt hm⟩)
        Nat.zero_lt_one⟩ ∈ T ⟨m, Nat.lt_of_succ_lt hm⟩) :
    ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨m + 1, hm⟩⟩ ∈ T ⟨m + 1, hm⟩ := by
  apply hV.accept_next hm
  refine ⟨_, hf, ?_⟩
  rw [thm17_accept_iff]

private lemma thm17_prefix_zeros_valid {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (m : ℕ) (_hm : m + 1 < k) :
    IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
      (fun j : Fin k => if j.val ≤ m then {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} else ∅) := by
  refine ⟨by simp, fun {i} hi => ?_, fun {i} hi h => ?_⟩
  · by_cases him : i ≤ m
    · simp only [him, ↓reduceIte]; exact fun h => absurd h (Finset.singleton_ne_empty _)
    · have him1 : ¬ (i + 1 ≤ m) := by omega
      simp [him1]
  · rcases h with ⟨q, hq, ha⟩
    have him : i ≤ m := by
      by_contra hn
      simp only [hn, ↓reduceIte] at hq
      exact Finset.notMem_empty _ hq
    simp only [him, ↓reduceIte, Finset.mem_singleton] at hq
    rw [hq] at ha
    exact absurd ha (by simp [thm17_accept_zero_false])

/-- Action of letter `r` (`r + 2 < k`) on valid tuples whose prefix `< r` is `{0}`. -/
lemma thm17_step_letter_mid {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (r : ℕ) (hr2 : r + 2 < k) (T : ConcatTuple (fun i => Fin (n i)))
    (hV : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T)
    (hpref : ∀ j : Fin k, j.val < r → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) :
    (∀ j : Fin k, j.val < r →
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ j =
        {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) ∧
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ =
      (T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩).image
        (fun q => finCycleStep (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩)
          (thm17_pos hk n hn0 hnLast hnMid ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩) q)) ∧
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩
        ⟨r + 1, Nat.lt_of_succ_lt hr2⟩ =
      if ∃ q ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
          T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩
          ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid
            ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩).accept q = true then
        insert ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨r + 1, Nat.lt_of_succ_lt hr2⟩⟩
          (T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩)
      else T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩) ∧
    (∀ j : Fin k, r + 1 < j.val →
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ j = T j) := by
  have hpref_nat : ∀ jv : ℕ, (hjv : jv < k) → jv < r →
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ ⟨jv, hjv⟩ =
        {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨jv, hjv⟩⟩} := by
    intro jv hjv hjr
    induction jv with
    | zero =>
      rw [thm17_concatStep_zero, hpref ⟨0, hjv⟩ hjr, Finset.image_singleton]
      rw [thm17_step_fixes_start hk n hn0 hnLast hnMid ⟨0, hjv⟩
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by dsimp at h; omega)]
    | succ s ihs =>
      have hs_lt : s < k := Nat.lt_of_succ_lt hjv
      rw [thm17_concatStep_succ]
      have hs_eq := ihs hs_lt (by omega)
      have hno : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
          T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ ⟨s, hs_lt⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨s, hs_lt⟩).accept q = true := by
        rw [hs_eq]
        simp [thm17_accept_zero_false]
      simp only [hno, ↓reduceIte, hpref ⟨s + 1, hjv⟩ hjr, Finset.image_singleton]
      rw [thm17_step_fixes_start hk n hn0 hnLast hnMid ⟨s + 1, hjv⟩
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by dsimp at h; omega)]
  have hstep_r : (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
      T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩
      ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ =
      (T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩).image
        (fun q => finCycleStep (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩)
          (thm17_pos hk n hn0 hnLast hnMid ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩) q) := by
    by_cases hr0 : r = 0
    · clear hpref_nat hpref
      subst hr0
      rw [thm17_concatStep_zero]
      congr 1
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hr'_lt : r' < k := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2))
      have hpr := hpref_nat r' hr'_lt (Nat.lt_succ_self r')
      rw [thm17_concatStep_succ]
      have hno : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
          T ⟨r' + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ ⟨r', hr'_lt⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨r', hr'_lt⟩).accept q = true := by
        rw [hpr]
        simp [thm17_accept_zero_false]
      simp only [hno, ↓reduceIte]
      congr 1
      funext q
      exact thm17_step_mid_self hk n hn0 hnLast hnMid
        ⟨r' + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ (by dsimp; omega) (by dsimp; omega) q
  have hstep_r1 : (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
      T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ ⟨r + 1, Nat.lt_of_succ_lt hr2⟩ =
      if ∃ q ∈ (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
          T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩
          ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid
            ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩).accept q = true then
        insert ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨r + 1, Nat.lt_of_succ_lt hr2⟩⟩
          (T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩)
      else T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩ := by
    rw [thm17_concatStep_succ]
    have hfix : ∀ x : Fin (n ⟨r + 1, Nat.lt_of_succ_lt hr2⟩),
        (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨r + 1, Nat.lt_of_succ_lt hr2⟩).step x
          ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ = x :=
      fun x => thm17_step_other hk n hn0 hnLast hnMid _ _
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega) x
    have himg : (T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩).image
        (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨r + 1, Nat.lt_of_succ_lt hr2⟩).step q
          ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩) =
        T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩ := by ext q; simp [hfix]
    rw [himg]
  have hstep_gt : ∀ jv : ℕ, (hjv : jv < k) → r + 1 < jv →
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ ⟨jv, hjv⟩ = T ⟨jv, hjv⟩ := by
    intro jv hjv hgt
    induction jv with
    | zero => omega
    | succ s ihs =>
      have hs_lt : s < k := Nat.lt_of_succ_lt hjv
      rw [thm17_concatStep_succ]
      have hfix : ∀ x : Fin (n ⟨s + 1, hjv⟩),
          (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨s + 1, hjv⟩).step x
            ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ = x :=
        fun x => thm17_step_other hk n hn0 hnLast hnMid _ _
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega) x
      have himg : (T ⟨s + 1, hjv⟩).image
          (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨s + 1, hjv⟩).step q
            ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩) =
          T ⟨s + 1, hjv⟩ := by ext q; simp [hfix]
      rw [himg]
      split_ifs with hacc
      · by_cases hsr1 : s = r + 1
        · subst hsr1
          rw [hstep_r1] at hacc
          have hqT : ∃ q ∈ T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩,
              (thm17WitnessDFA k hk n hn0 hnLast hnMid
                ⟨r + 1, Nat.lt_of_succ_lt hr2⟩).accept q = true := by
            split_ifs at hacc with hacc_r
            · rcases hacc with ⟨q, hq, ha⟩
              rcases Finset.mem_insert.mp hq with rfl | hqT
              · rw [thm17_accept_zero_false] at ha; exact absurd ha Bool.false_ne_true
              · exact ⟨q, hqT, ha⟩
            · exact hacc
          rcases hqT with ⟨q, hq, ha⟩
          exact Finset.insert_eq_of_mem (hV.accept_next hjv ⟨q, hq, ha⟩)
        · have hs_eq := ihs hs_lt (by omega)
          rw [hs_eq] at hacc
          rcases hacc with ⟨q, hq, ha⟩
          exact Finset.insert_eq_of_mem (hV.accept_next hjv ⟨q, hq, ha⟩)
      · rfl
  exact ⟨fun j hj => by rcases j with ⟨jv, hjv⟩; exact hpref_nat jv hjv hj,
    hstep_r, hstep_r1, fun j hj => by rcases j with ⟨jv, hjv⟩; exact hstep_gt jv hjv hj⟩

private lemma list_replicate_append_one {α : Type} (x : α) (t : ℕ) :
    List.replicate (t + 1) x = List.replicate t x ++ [x] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    conv_rhs => rw [List.replicate_succ, List.cons_append]
    conv_lhs => rw [List.replicate_succ, ih]

private lemma thm17_step_cycle_lt_sub {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (r : ℕ) (hr2 : r + 2 < k) (T : ConcatTuple (fun i => Fin (n i)))
    (hV : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T)
    (hpref : ∀ j : Fin k, j.val < r → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩})
    (hT0 : T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ =
      {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩⟩})
    (t : ℕ) (ht : t + 1 ≤ n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩) :
    let evalT := (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T
        (List.replicate t ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩)
    (∀ j : Fin k, j.val < r → evalT j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) ∧
    evalT ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ = {⟨t, by omega⟩} ∧
    (∀ j : Fin k, r + 1 < j.val → evalT j = T j) ∧
    ((t + 1 < n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ ∨
      ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨r + 1, Nat.lt_of_succ_lt hr2⟩⟩ ∈
        T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩) →
      evalT ⟨r + 1, Nat.lt_of_succ_lt hr2⟩ = T ⟨r + 1, Nat.lt_of_succ_lt hr2⟩) := by
  induction t with
  | zero =>
    refine ⟨hpref, ?_, fun _ _ => rfl, fun _ => rfl⟩
    simpa [RS59DFA.evalFrom_nil] using hT0
  | succ t ih =>
    obtain ⟨ih_pref, ih_r, ih_gt, ih_r1⟩ := ih (by omega)
    have ht_lt : t + 1 < n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ := by omega
    have hrep : List.replicate (t + 1) (⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ : Fin k) =
        List.replicate t ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ ++
          [⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩] :=
      list_replicate_append_one _ t
    dsimp only
    rw [hrep, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
    set U := (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T
        (List.replicate t ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩)
    have hVU : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U :=
      concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ T hV
    obtain ⟨hs_pref, hs_r, hs_r1, hs_gt⟩ :=
      thm17_step_letter_mid hk n hn0 hnLast hnMid r hr2 U hVU ih_pref
    have hs_r' : (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U
          ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩
          ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ =
        {⟨t + 1, by omega⟩} := by
      rw [hs_r, ih_r, Finset.image_singleton]
      ext x
      simp [finCycleStep, Fin.ext_iff,
        Nat.mod_eq_of_lt (show t + 1 < n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ by omega)]
    refine ⟨hs_pref, hs_r', fun j hj => (hs_gt j hj).trans (ih_gt j hj), fun hcond => ?_⟩
    rw [hs_r1, hs_r', ih_r1 (Or.inl ht_lt)]
    rcases hcond with hlt | hmem
    · have hne : t + 1 ≠ n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr2)⟩ - 1 := by dsimp; omega
      simp [thm17_accept_iff, hne]
    · split_ifs
      · exact Finset.insert_eq_of_mem hmem
      · rfl

private lemma thm17_eval_replicate_cycle_mid {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (r : ℕ) (hr : r + 2 < k) (T : ConcatTuple (fun i => Fin (n i)))
    (hV : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T)
    (hpref : ∀ j : Fin k, j.val < r → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩})
    (hT0 : T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ =
      {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩⟩}) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
      T (List.replicate (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩)
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩) =
      fun j : Fin k =>
        if j.val = r + 1 then
          insert ⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩ (T j)
        else T j := by
  have hnr2 : 2 ≤ n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ := by
    by_cases hr0 : r = 0
    · have : (⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hr0
      exact this ▸ hn0
    · exact le_trans (by omega)
        (hnMid ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ (by dsimp; omega) (by dsimp; omega))
  obtain ⟨hsub_pref, hsub_r, hsub_gt, hsub_r1⟩ :=
    thm17_step_cycle_lt_sub hk n hn0 hnLast hnMid r hr T hV hpref hT0
      (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 2) (by omega)
  have hsub_r1' := hsub_r1 (Or.inl (by omega))
  have hrep : List.replicate (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩)
        (⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ : Fin k) =
      List.replicate (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 2)
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ ++
        [⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩,
          ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩] := by
    have hsplit : n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ =
        (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 2) + 2 := by omega
    conv_lhs => rw [hsplit]
    clear hsub_pref hsub_r hsub_gt hsub_r1 hsub_r1'
    induction (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 2) with
    | zero => rfl
    | succ u ihu =>
      have hadd : (u + 1) + 2 = (u + 2) + 1 := by omega
      rw [hadd, List.replicate_succ, ihu]; rfl
  rw [hrep, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_cons,
    RS59DFA.evalFrom_nil]
  set U := (concatSubsetDFA (by omega : 0 < k)
    (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T
      (List.replicate (n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 2)
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩)
  have hVU : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U :=
    concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ T hV
  obtain ⟨hs1_pref, hs1_r, hs1_r1, hs1_gt⟩ := thm17_step_letter_mid hk n hn0 hnLast hnMid r hr U hVU hsub_pref
  have hs1_r' : (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ =
      {⟨n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 1, by omega⟩} := by
    rw [hs1_r, hsub_r, Finset.image_singleton]
    ext x
    simp [finCycleStep, Fin.ext_iff,
      show n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 2 + 1 =
        n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 1 by omega,
      Nat.mod_eq_of_lt (show n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ - 1 <
        n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ by omega)]
  have hs1_r1' : (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩
        ⟨r + 1, Nat.lt_of_succ_lt hr⟩ =
      insert ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨r + 1, Nat.lt_of_succ_lt hr⟩⟩
        (T ⟨r + 1, Nat.lt_of_succ_lt hr⟩) := by
    rw [hs1_r1, hs1_r', hsub_r1']
    simp [thm17_accept_iff]
  set V := (concatSubsetDFA (by omega : 0 < k)
    (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U
      ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩
  have hVV : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) V :=
    concatStepTuple_valid (by omega : 0 < k) _ hVU ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩
  obtain ⟨hs2_pref, hs2_r, hs2_r1, hs2_gt⟩ := thm17_step_letter_mid hk n hn0 hnLast hnMid r hr V hVV hs1_pref
  have hs2_r' : (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step V
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ =
      T ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ := by
    rw [hs2_r, hs1_r', Finset.image_singleton, hT0]
    ext x
    simp [finCycleStep, Fin.ext_iff,
      Nat.sub_add_cancel (show 1 ≤ n ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩ by omega)]
  have hs2_r1' : (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step V
        ⟨r, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)⟩
        ⟨r + 1, Nat.lt_of_succ_lt hr⟩ =
      insert ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨r + 1, Nat.lt_of_succ_lt hr⟩⟩
        (T ⟨r + 1, Nat.lt_of_succ_lt hr⟩) := by
    rw [hs2_r1, hs2_r', hs1_r1', hT0]
    simp [thm17_accept_zero_false]
  funext ⟨jv, hjv⟩
  by_cases hjr1 : jv = r + 1
  · subst hjr1
    simp only [↓reduceIte]
    exact hs2_r1'
  · simp only [hjr1, ↓reduceIte]
    by_cases hjlt : jv < r
    · exact (hs2_pref ⟨jv, hjv⟩ hjlt).trans (hpref ⟨jv, hjv⟩ hjlt).symm
    · by_cases hjr : jv = r
      · subst hjr
        exact hs2_r'
      · exact (hs2_gt ⟨jv, hjv⟩ (by dsimp; omega)).trans
          ((hs1_gt ⟨jv, hjv⟩ (by dsimp; omega)).trans (hsub_gt ⟨jv, hjv⟩ (by dsimp; omega)))

private lemma thm17_reach_prefix_zeros {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (m : ℕ) (hm : m + 1 < k) :
    ∃ w : List (Fin k),
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w =
        fun j : Fin k => if j.val ≤ m then {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} else ∅ := by
  induction m with
  | zero =>
    refine ⟨[], ?_⟩
    funext j
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      change (concatInitTuple (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)) ⟨0, hjv⟩ = _
      rw [concatInitTuple, epsPropagate_apply_zero]
      simp [thm17WitnessDFA]
    | succ r =>
      change (concatInitTuple (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)) ⟨r + 1, hjv⟩ = _
      have hr0 : ¬ (r + 1 ≤ 0) := by omega
      simp only [hr0, ↓reduceIte]
      have hne_rec : ∀ t : ℕ, (ht : t < k) → t ≠ 0 →
          (concatInitTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)) ⟨t, ht⟩ = ∅ := by
        intro t ht ht0
        cases t with
        | zero => exact absurd rfl ht0
        | succ s =>
          induction s with
          | zero =>
            unfold concatInitTuple
            rw [epsPropagate_apply_succ _ _ ht, epsPropagate_apply_zero]
            have h0_eq : (⟨0, Nat.lt_of_succ_lt ht⟩ : Fin k) = ⟨0, by omega⟩ := rfl
            have h1_ne : (⟨0 + 1, ht⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true h0_eq), dite_eq_right_of_eq_false (eq_false h1_ne)]
            simp [thm17_accept_start_false]
          | succ s ihs =>
            have ih0 := ihs (by omega) (by omega)
            unfold concatInitTuple at ih0 ⊢
            rw [epsPropagate_apply_succ _ _ ht]
            have hne : (⟨s + 1 + 1, ht⟩ : Fin k) ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have h0' : epsPropagate (thm17WitnessDFA k hk n hn0 hnLast hnMid) _
                ⟨s + 1, Nat.lt_of_succ_lt ht⟩ = ∅ := ih0
            dsimp only
            rw [h0', dite_eq_right_of_eq_false (eq_false hne)]
            simp only [Finset.notMem_empty, false_and, exists_false, ↓reduceIte]
      exact hne_rec (r + 1) hjv (by omega)
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    refine ⟨w ++ List.replicate (n ⟨m, by omega⟩) ⟨m, by omega⟩, ?_⟩
    rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw]
    have hV := thm17_prefix_zeros_valid hk n hn0 hnLast hnMid m (by omega)
    rw [thm17_eval_replicate_cycle_mid hk n hn0 hnLast hnMid m hm _ hV
      (fun j hj => by simp only [show j.val ≤ m by omega, ↓reduceIte])
      (by simp)]
    funext j
    by_cases hjm1 : j.val = m + 1
    · simp [hjm1, show ¬ (m + 1 ≤ m) by omega]
    · by_cases hjle : j.val ≤ m
      · simp only [hjm1, ↓reduceIte, hjle, show j.val ≤ m + 1 by omega]
      · simp only [hjm1, ↓reduceIte, hjle, show ¬ (j.val ≤ m + 1) by omega]

private lemma thm17_finCycleStep_pred_iter {m : ℕ} (hm : 0 < m) (t : ℕ) (q : Fin m) :
    (finCycleStep m hm)^[t] ((finCyclePred m hm)^[t] q) = q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      ih, finCycleStep_finCyclePred]

private lemma thm17_step_letter_last_self_component {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i))) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
      T ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩ =
      (T ⟨k - 1, by omega⟩).image
        (thm17LastSelfStep (n ⟨k - 1, by omega⟩) (by omega)) := by
  rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T ⟨k - 1, by omega⟩ (by dsimp; omega)]
  split_ifs with hacc
  · exfalso
    rcases hacc with ⟨q, hq, ha⟩
    let prev : Fin k := ⟨(⟨k - 1, by omega⟩ : Fin k).val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (by omega) Nat.zero_lt_one)⟩
    have hprev_val : prev.val = k - 2 := by dsimp [prev]; omega
    have hprev_pos : 0 < prev.val := by omega
    change q ∈ (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step T ⟨k - 1, by omega⟩ prev at hq
    change (thm17WitnessDFA k hk n hn0 hnLast hnMid prev).accept q = true at ha
    rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T ⟨k - 1, by omega⟩ hprev_pos] at hq
    have hstep_sub : ∀ x : Fin (n prev),
        ((thm17WitnessDFA k hk n hn0 hnLast hnMid prev).step x ⟨k - 1, by omega⟩).val ≤ 1 := by
      intro x
      have hs := thm17_step_mid_succ hk n hn0 hnLast hnMid prev hprev_pos (by omega) x
      have hsucc : (⟨prev.val + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsucc] at hs
      rw [hs]; split_ifs <;> simp
    have hn3 : 3 ≤ n prev := hnMid prev hprev_pos (by omega)
    rw [thm17_accept_iff] at ha
    split_ifs at hq with hacc_k3
    · rcases Finset.mem_insert.mp hq with rfl | hq_img
      · dsimp at ha; omega
      · rw [Finset.mem_image] at hq_img
        rcases hq_img with ⟨x, _, rfl⟩
        have := hstep_sub x; omega
    · rw [Finset.mem_image] at hq
      rcases hq with ⟨x, _, rfl⟩
      have := hstep_sub x; omega
  · congr 1; funext q; exact thm17_step_last_self hk n hn0 hnLast hnMid q

private lemma k_sub_two_lt {k : ℕ} (hk : 3 ≤ k) : k - 2 < k := by omega

/-- Bound `k - 1 < k` for `3 ≤ k`. -/
lemma k_sub_one_lt {k : ℕ} (hk : 3 ≤ k) : k - 1 < k := by omega

private lemma exists_mem_accept_congr {k : ℕ} {n : Fin k → ℕ}
    (A : (i : Fin k) → RS59DFA (Fin (n i)) (Fin k)) (F : (i : Fin k) → Finset (Fin (n i)))
    {i j : Fin k} (hij : i = j) :
    (∃ q ∈ F i, (A i).accept q = true) ↔ (∃ q ∈ F j, (A j).accept q = true) := by
  cases hij; rfl

private def thm17LastTuple {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (S : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) : ConcatTuple (fun i => Fin (n i)) :=
  fun j =>
    if h : j.val + 1 < k then {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}
    else
      have hjk : (⟨k - 1, k_sub_one_lt hk⟩ : Fin k) = j := Fin.ext (by have := j.isLt; dsimp; omega)
      hjk ▸ S

@[simp]
private lemma thm17LastTuple_lt {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (S : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) {j : Fin k} (hj : j.val + 1 < k) :
    thm17LastTuple hk n hn0 hnLast hnMid S j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} := by
  simp [thm17LastTuple, hj]

@[simp]
private lemma thm17LastTuple_last {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (S : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) :
    thm17LastTuple hk n hn0 hnLast hnMid S ⟨k - 1, k_sub_one_lt hk⟩ = S := by
  have hnot : ¬ ((⟨k - 1, k_sub_one_lt hk⟩ : Fin k).val + 1 < k) := by dsimp; omega
  simp [thm17LastTuple, hnot]

private def thm17K2Tuple {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (Sk2 : Finset (Fin (n ⟨k - 2, k_sub_two_lt hk⟩)))
    (Sk1 : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) : ConcatTuple (fun i => Fin (n i)) :=
  fun j =>
    if h2 : j.val + 2 < k then {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}
    else if h1 : j.val + 1 < k then
      have hjk : (⟨k - 2, k_sub_two_lt hk⟩ : Fin k) = j := Fin.ext (by have := j.isLt; dsimp; omega)
      hjk ▸ Sk2
    else
      have hjk : (⟨k - 1, k_sub_one_lt hk⟩ : Fin k) = j := Fin.ext (by have := j.isLt; dsimp; omega)
      hjk ▸ Sk1

@[simp]
private lemma thm17K2Tuple_lt {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (Sk2 : Finset (Fin (n ⟨k - 2, k_sub_two_lt hk⟩)))
    (Sk1 : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) {j : Fin k} (hj : j.val + 2 < k) :
    thm17K2Tuple hk n hn0 hnLast hnMid Sk2 Sk1 j =
      {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} := by
  simp [thm17K2Tuple, hj]

@[simp]
private lemma thm17K2Tuple_k2 {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (Sk2 : Finset (Fin (n ⟨k - 2, k_sub_two_lt hk⟩)))
    (Sk1 : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) :
    thm17K2Tuple hk n hn0 hnLast hnMid Sk2 Sk1 ⟨k - 2, k_sub_two_lt hk⟩ = Sk2 := by
  have h2 : ¬ ((⟨k - 2, k_sub_two_lt hk⟩ : Fin k).val + 2 < k) := by dsimp; omega
  have h1 : (⟨k - 2, k_sub_two_lt hk⟩ : Fin k).val + 1 < k := by dsimp; omega
  simp [thm17K2Tuple, h2, h1]

@[simp]
private lemma thm17K2Tuple_last {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (Sk2 : Finset (Fin (n ⟨k - 2, k_sub_two_lt hk⟩)))
    (Sk1 : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) :
    thm17K2Tuple hk n hn0 hnLast hnMid Sk2 Sk1 ⟨k - 1, k_sub_one_lt hk⟩ = Sk1 := by
  have h2 : ¬ ((⟨k - 1, k_sub_one_lt hk⟩ : Fin k).val + 2 < k) := by dsimp; omega
  have h1 : ¬ ((⟨k - 1, k_sub_one_lt hk⟩ : Fin k).val + 1 < k) := by dsimp; omega
  simp [thm17K2Tuple, h2, h1]

/-- Iterating letter `k - 1` `t` times evolves component `k - 1` via `thm17LastSelfStep^[t]`. -/
lemma thm17_eval_replicate_last_self_component {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i))) (t : ℕ) :
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
        T (List.replicate t ⟨k - 1, k_sub_one_lt hk⟩)) ⟨k - 1, k_sub_one_lt hk⟩ =
      (T ⟨k - 1, k_sub_one_lt hk⟩).image
        ((thm17LastSelfStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t]) := by
  induction t with
  | zero => simp [RS59DFA.evalFrom_nil]
  | succ t ih =>
    rw [list_replicate_append_one, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
      RS59DFA.evalFrom_nil, thm17_step_letter_last_self_component, ih, Finset.image_image]
    congr 1; funext q; simp only [Function.comp_apply, Function.iterate_succ_apply']

private lemma thm17_eval_replicate_last_self {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i)))
    (hpref : ∀ j : Fin k, j.val + 1 < k → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩})
    (t : ℕ) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
        T (List.replicate t ⟨k - 1, k_sub_one_lt hk⟩) =
      thm17LastTuple hk n hn0 hnLast hnMid
        ((T ⟨k - 1, k_sub_one_lt hk⟩).image
          ((thm17LastSelfStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t])) := by
  induction t with
  | zero =>
    rw [List.replicate_zero, RS59DFA.evalFrom_nil]
    funext ⟨jv, hjv⟩
    by_cases hj : jv + 1 < k
    · rw [thm17LastTuple_lt _ _ _ _ _ _ hj]
      exact hpref ⟨jv, hjv⟩ hj
    · have hjv' : jv = k - 1 := by omega
      subst hjv'
      rw [thm17LastTuple_last]
      simp
  | succ t ih =>
    rw [list_replicate_append_one, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
      RS59DFA.evalFrom_nil, ih]
    set U : ConcatTuple (fun i => Fin (n i)) := thm17LastTuple hk n hn0 hnLast hnMid
      ((T ⟨k - 1, k_sub_one_lt hk⟩).image
        ((thm17LastSelfStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t]))
    have hstep_pref : ∀ jv : ℕ, (hjv : jv < k) → jv + 1 < k →
        (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
          U ⟨k - 1, k_sub_one_lt hk⟩ ⟨jv, hjv⟩ =
          {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨jv, hjv⟩⟩} := by
      intro jv hjv hj1
      induction jv with
      | zero =>
        rw [thm17_concatStep_zero]
        have hU0 : U ⟨0, hjv⟩ = {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨0, hjv⟩⟩} :=
          thm17LastTuple_lt _ _ _ _ _ _ (by dsimp; omega)
        rw [hU0, Finset.image_singleton]
        congr 1
        exact thm17_step_fixes_start hk n hn0 hnLast hnMid ⟨0, hjv⟩ ⟨k - 1, k_sub_one_lt hk⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by dsimp at h; omega)
      | succ s ihs =>
        have hs_lt : s < k := Nat.lt_of_succ_lt hjv
        rw [thm17_concatStep_succ]
        have hs_eq := ihs hs_lt (by omega)
        have hno : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
            (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U ⟨k - 1, k_sub_one_lt hk⟩ ⟨s, hs_lt⟩,
            (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨s, hs_lt⟩).accept q = true := by
          rw [hs_eq]; simp [thm17_accept_zero_false]
        have hUs : U ⟨s + 1, hjv⟩ = {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨s + 1, hjv⟩⟩} :=
          thm17LastTuple_lt _ _ _ _ _ _ (by dsimp; exact hj1)
        simp only [hno, ↓reduceIte, hUs, Finset.image_singleton]
        congr 1
        exact thm17_step_fixes_start hk n hn0 hnLast hnMid ⟨s + 1, hjv⟩ ⟨k - 1, k_sub_one_lt hk⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by dsimp at h; omega)
    funext ⟨jv, hjv⟩
    by_cases hj1 : jv + 1 < k
    · rw [thm17LastTuple_lt _ _ _ _ _ _ hj1]
      exact hstep_pref jv hjv hj1
    · have hjl' : jv = k - 1 := by omega
      subst hjl'
      rw [thm17LastTuple_last, thm17_step_letter_last_self_component]
      have hUk : U ⟨k - 1, k_sub_one_lt hk⟩ = (T ⟨k - 1, k_sub_one_lt hk⟩).image
          ((thm17LastSelfStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t]) :=
        thm17LastTuple_last _ _ _ _ _ _
      rw [hUk, Finset.image_image]
      congr 1; funext q; simp only [Function.comp_apply, Function.iterate_succ_apply']

private lemma thm17_step_letter_k2 {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i)))
    (hpref : ∀ j : Fin k, j.val + 2 < k → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) :
    (∀ j : Fin k, j.val + 2 < k →
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨k - 2, k_sub_two_lt hk⟩ j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) ∧
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 2, k_sub_two_lt hk⟩ =
      (T ⟨k - 2, k_sub_two_lt hk⟩).image
        (finCycleStep (n ⟨k - 2, k_sub_two_lt hk⟩)
          (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩))) ∧
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 1, k_sub_one_lt hk⟩ =
      if ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
            T ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 2, k_sub_two_lt hk⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩).accept q = true then
        insert ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩⟩
          ((T ⟨k - 1, k_sub_one_lt hk⟩).image
            (finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega)))
      else
        (T ⟨k - 1, k_sub_one_lt hk⟩).image
          (finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))) := by
  have hpref_nat : ∀ jv : ℕ, (hjv : jv < k) → jv + 2 < k →
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨k - 2, k_sub_two_lt hk⟩ ⟨jv, hjv⟩ =
        {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨jv, hjv⟩⟩} := by
    intro jv hjv hj2
    induction jv with
    | zero =>
      rw [thm17_concatStep_zero, hpref ⟨0, hjv⟩ hj2, Finset.image_singleton]
      congr 1
      exact thm17_step_fixes_start hk n hn0 hnLast hnMid ⟨0, hjv⟩ ⟨k - 2, k_sub_two_lt hk⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by dsimp at h; omega)
    | succ s ihs =>
      have hs_lt : s < k := Nat.lt_of_succ_lt hjv
      rw [thm17_concatStep_succ]
      have hs_eq := ihs hs_lt (by omega)
      have hno : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
          (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
            T ⟨k - 2, k_sub_two_lt hk⟩ ⟨s, hs_lt⟩,
          (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨s, hs_lt⟩).accept q = true := by
        rw [hs_eq]; simp [thm17_accept_zero_false]
      simp only [hno, ↓reduceIte, hpref ⟨s + 1, hjv⟩ hj2, Finset.image_singleton]
      congr 1
      exact thm17_step_fixes_start hk n hn0 hnLast hnMid ⟨s + 1, hjv⟩ ⟨k - 2, k_sub_two_lt hk⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by dsimp at h; omega)
  have hk2_eq : (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
      T ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 2, k_sub_two_lt hk⟩ =
      (T ⟨k - 2, k_sub_two_lt hk⟩).image
        (finCycleStep (n ⟨k - 2, k_sub_two_lt hk⟩)
          (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩)) := by
    rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T ⟨k - 2, k_sub_two_lt hk⟩ (by dsimp; omega)]
    have hk3_eq : (⟨(⟨k - 2, k_sub_two_lt hk⟩ : Fin k).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (k_sub_two_lt hk)⟩ : Fin k) = ⟨k - 3, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have heq_cond := exists_mem_accept_congr (thm17WitnessDFA k hk n hn0 hnLast hnMid)
      ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        T ⟨k - 2, k_sub_two_lt hk⟩) hk3_eq
    have hpr := hpref_nat (k - 3) (by omega) (by omega)
    simp only [heq_cond, hpr, Finset.mem_singleton, exists_eq_left, thm17_accept_zero_false,
      Bool.false_eq_true, ↓reduceIte]
    congr 1; funext q
    exact thm17_step_mid_self hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩
      (by dsimp; omega) (by dsimp; omega) q
  refine ⟨fun j hj => by rcases j with ⟨jv, hjv⟩; exact hpref_nat jv hjv hj, hk2_eq, ?_⟩
  rw [thm17_concatStep_of_pos hk n hn0 hnLast hnMid T ⟨k - 2, k_sub_two_lt hk⟩ (by dsimp; omega)]
  have hprev_eq : (⟨(⟨k - 1, k_sub_one_lt hk⟩ : Fin k).val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (k_sub_one_lt hk)⟩ : Fin k) = ⟨k - 2, k_sub_two_lt hk⟩ :=
    Fin.ext (by dsimp; omega)
  have hcond := exists_mem_accept_congr (thm17WitnessDFA k hk n hn0 hnLast hnMid)
    ((concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
      T ⟨k - 2, k_sub_two_lt hk⟩) hprev_eq
  have himg : (T ⟨k - 1, k_sub_one_lt hk⟩).image
      (fun q => (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩).step q
        ⟨k - 2, k_sub_two_lt hk⟩) =
      (T ⟨k - 1, k_sub_one_lt hk⟩).image (finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega)) := by
    congr 1; funext q; exact thm17_step_last_prev hk n hn0 hnLast hnMid q
  simp only [hcond, himg]

private lemma thm17_eval_replicate_k2_shift {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i)))
    (hpref : ∀ j : Fin k, j.val + 2 < k → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩})
    (t : ℕ) (ht : ∀ q ∈ T ⟨k - 2, k_sub_two_lt hk⟩, q.val + t < n ⟨k - 2, k_sub_two_lt hk⟩)
    (hsafe : t = 0 ∨ (∀ q ∈ T ⟨k - 2, k_sub_two_lt hk⟩, q.val + t < n ⟨k - 2, k_sub_two_lt hk⟩ - 1) ∨
      ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩⟩ ∈
        (T ⟨k - 1, k_sub_one_lt hk⟩).image
          ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t])) :
    let evalT := (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
        T (List.replicate t ⟨k - 2, k_sub_two_lt hk⟩)
    (∀ j : Fin k, j.val + 2 < k → evalT j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) ∧
    evalT ⟨k - 2, k_sub_two_lt hk⟩ =
      (T ⟨k - 2, k_sub_two_lt hk⟩).image
        ((finCycleStep (n ⟨k - 2, k_sub_two_lt hk⟩)
          (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩))^[t]) ∧
    evalT ⟨k - 1, k_sub_one_lt hk⟩ =
      (T ⟨k - 1, k_sub_one_lt hk⟩).image
        ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t]) := by
  induction t with
  | zero =>
    dsimp only
    rw [List.replicate_zero, RS59DFA.evalFrom_nil]
    exact ⟨hpref, by simp, by simp⟩
  | succ t ih =>
    have ht0 : ∀ q ∈ T ⟨k - 2, k_sub_two_lt hk⟩, q.val + t < n ⟨k - 2, k_sub_two_lt hk⟩ :=
      fun q hq => by have := ht q hq; omega
    have hsafe0 : t = 0 ∨
        (∀ q ∈ T ⟨k - 2, k_sub_two_lt hk⟩, q.val + t < n ⟨k - 2, k_sub_two_lt hk⟩ - 1) ∨
        ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩⟩ ∈
          (T ⟨k - 1, k_sub_one_lt hk⟩).image
            ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t]) :=
      Or.inr (Or.inl fun q hq => by have := ht q hq; omega)
    obtain ⟨ih_pref, ih_k2, ih_k1⟩ := ih ht0 hsafe0
    rw [list_replicate_append_one, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
      RS59DFA.evalFrom_nil]
    set U := (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
        T (List.replicate t ⟨k - 2, k_sub_two_lt hk⟩)
    obtain ⟨hs_pref, hs_k2, hs_k1⟩ := thm17_step_letter_k2 hk n hn0 hnLast hnMid U ih_pref
    have hs_k2' : (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
          U ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 2, k_sub_two_lt hk⟩ =
        (T ⟨k - 2, k_sub_two_lt hk⟩).image
          ((finCycleStep (n ⟨k - 2, k_sub_two_lt hk⟩)
            (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩))^[t + 1]) := by
      rw [hs_k2, ih_k2, Finset.image_image]
      congr 1; funext q; simp only [Function.comp_apply, Function.iterate_succ_apply']
    have hs_k1' : (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
          U ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 1, k_sub_one_lt hk⟩ =
        (T ⟨k - 1, k_sub_one_lt hk⟩).image
          ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t + 1]) := by
      rw [hs_k1, hs_k2', ih_k1, Finset.image_image]
      have hfn : ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega)) ∘
          (finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t]) =
          (finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[t + 1] := by
        funext q; simp only [Function.comp_apply, Function.iterate_succ_apply']
      rw [hfn]
      rcases hsafe with h0 | hlt1 | hmem
      · omega
      · have hno : ¬ ∃ q ∈ (T ⟨k - 2, k_sub_two_lt hk⟩).image
            ((finCycleStep (n ⟨k - 2, k_sub_two_lt hk⟩)
              (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩))^[t + 1]),
            (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩).accept q = true := by
          rintro ⟨x, hx, ha⟩
          rw [Finset.mem_image] at hx
          rcases hx with ⟨q, hq, rfl⟩
          rw [thm17_accept_iff] at ha
          have hval := iterate_finCycleStep
            (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩) q (t + 1)
          have hlt_n := ht q hq
          have hlt_n1 := hlt1 q hq
          rw [hval, Nat.mod_eq_of_lt hlt_n] at ha
          omega
        simp only [hno, ↓reduceIte]
      · split_ifs
        · exact Finset.insert_eq_of_mem hmem
        · rfl
    exact ⟨hs_pref, hs_k2', hs_k1'⟩

private lemma thm17_eval_replicate_k2_cycle {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i)))
    (hpref : ∀ j : Fin k, j.val + 2 < k → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩})
    (hTk2 : T ⟨k - 2, k_sub_two_lt hk⟩ = {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩}) :
    (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
        T (List.replicate (n ⟨k - 2, k_sub_two_lt hk⟩) ⟨k - 2, k_sub_two_lt hk⟩) =
      thm17LastTuple hk n hn0 hnLast hnMid
        (insert ⟨1, hnLast⟩
          ((T ⟨k - 1, k_sub_one_lt hk⟩).image
            ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[n ⟨k - 2, k_sub_two_lt hk⟩]))) := by
  have hk2_3 : 3 ≤ n ⟨k - 2, k_sub_two_lt hk⟩ :=
    hnMid ⟨k - 2, k_sub_two_lt hk⟩ (by dsimp; omega) (by dsimp; omega)
  have ht_sub : ∀ q ∈ T ⟨k - 2, k_sub_two_lt hk⟩,
      q.val + (n ⟨k - 2, k_sub_two_lt hk⟩ - 2) < n ⟨k - 2, k_sub_two_lt hk⟩ := by
    intro q hq; rw [hTk2, Finset.mem_singleton] at hq; rw [hq]; dsimp; omega
  have hsafe_sub : (n ⟨k - 2, k_sub_two_lt hk⟩ - 2) = 0 ∨
      (∀ q ∈ T ⟨k - 2, k_sub_two_lt hk⟩,
        q.val + (n ⟨k - 2, k_sub_two_lt hk⟩ - 2) < n ⟨k - 2, k_sub_two_lt hk⟩ - 1) ∨
      ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩⟩ ∈
        (T ⟨k - 1, k_sub_one_lt hk⟩).image
          ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[n ⟨k - 2, k_sub_two_lt hk⟩ - 2]) :=
    Or.inr (Or.inl fun q hq => by rw [hTk2, Finset.mem_singleton] at hq; rw [hq]; dsimp; omega)
  obtain ⟨hsub_pref, hsub_k2, hsub_k1⟩ :=
    thm17_eval_replicate_k2_shift hk n hn0 hnLast hnMid T hpref
      (n ⟨k - 2, k_sub_two_lt hk⟩ - 2) ht_sub hsafe_sub
  have hrep : List.replicate (n ⟨k - 2, k_sub_two_lt hk⟩) (⟨k - 2, k_sub_two_lt hk⟩ : Fin k) =
      List.replicate (n ⟨k - 2, k_sub_two_lt hk⟩ - 2) ⟨k - 2, k_sub_two_lt hk⟩ ++
        [⟨k - 2, k_sub_two_lt hk⟩, ⟨k - 2, k_sub_two_lt hk⟩] := by
    have hs : n ⟨k - 2, k_sub_two_lt hk⟩ = (n ⟨k - 2, k_sub_two_lt hk⟩ - 2) + 2 := by omega
    rw [hs, list_replicate_append_one, list_replicate_append_one, List.append_assoc]; rfl
  rw [hrep, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_cons,
    RS59DFA.evalFrom_nil]
  set U := (concatSubsetDFA (by omega : 0 < k)
    (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom T
      (List.replicate (n ⟨k - 2, k_sub_two_lt hk⟩ - 2) ⟨k - 2, k_sub_two_lt hk⟩)
  obtain ⟨hs1_pref, hs1_k2, hs1_k1⟩ := thm17_step_letter_k2 hk n hn0 hnLast hnMid U hsub_pref
  have hsub_k2' : U ⟨k - 2, k_sub_two_lt hk⟩ = {⟨n ⟨k - 2, k_sub_two_lt hk⟩ - 2, by omega⟩} := by
    rw [hsub_k2, hTk2, Finset.image_singleton]
    ext x
    simp only [Finset.mem_singleton, Fin.ext_iff]
    rw [iterate_finCycleStep]; dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n ⟨k - 2, k_sub_two_lt hk⟩ - 2 < n ⟨k - 2, k_sub_two_lt hk⟩)]
  have hs1_k2' : (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        U ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 2, k_sub_two_lt hk⟩ =
      {⟨n ⟨k - 2, k_sub_two_lt hk⟩ - 1, by omega⟩} := by
    rw [hs1_k2, hsub_k2', Finset.image_singleton]
    ext x; simp [finCycleStep, Fin.ext_iff,
      show n ⟨k - 2, k_sub_two_lt hk⟩ - 2 + 1 = n ⟨k - 2, k_sub_two_lt hk⟩ - 1 by omega,
      Nat.mod_eq_of_lt (show n ⟨k - 2, k_sub_two_lt hk⟩ - 1 < n ⟨k - 2, k_sub_two_lt hk⟩ by omega)]
  have hs1_k1' : (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        U ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 1, k_sub_one_lt hk⟩ =
      insert ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩⟩
        ((T ⟨k - 1, k_sub_one_lt hk⟩).image
          ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[n ⟨k - 2, k_sub_two_lt hk⟩ - 1])) := by
    rw [hs1_k1, hs1_k2', hsub_k1, Finset.image_image]
    have hyes : ∃ q ∈ ({⟨n ⟨k - 2, k_sub_two_lt hk⟩ - 1, by omega⟩} :
          Finset (Fin (n ⟨k - 2, k_sub_two_lt hk⟩))),
        (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩).accept q = true := by
      simp [thm17_accept_iff]
    simp only [hyes, ↓reduceIte]
    have hm : n ⟨k - 2, k_sub_two_lt hk⟩ - 1 = (n ⟨k - 2, k_sub_two_lt hk⟩ - 2) + 1 := by omega
    conv_rhs => rw [hm]
    congr 2; funext q; simp only [Function.comp_apply, Function.iterate_succ_apply']
  set V := (concatSubsetDFA (by omega : 0 < k)
    (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U ⟨k - 2, k_sub_two_lt hk⟩
  obtain ⟨hs2_pref, hs2_k2, hs2_k1⟩ := thm17_step_letter_k2 hk n hn0 hnLast hnMid V hs1_pref
  have hs2_k2' : (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        V ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 2, k_sub_two_lt hk⟩ =
      {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩} := by
    rw [hs2_k2, hs1_k2', Finset.image_singleton]
    ext x; simp [finCycleStep, Fin.ext_iff,
      Nat.sub_add_cancel (by omega : 1 ≤ n ⟨k - 2, k_sub_two_lt hk⟩)]
  have hs2_k1' : (concatSubsetDFA (by omega : 0 < k)
      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
        V ⟨k - 2, k_sub_two_lt hk⟩ ⟨k - 1, k_sub_one_lt hk⟩ =
      insert ⟨1, hnLast⟩
        ((T ⟨k - 1, k_sub_one_lt hk⟩).image
          ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[n ⟨k - 2, k_sub_two_lt hk⟩])) := by
    rw [hs2_k1, hs2_k2', hs1_k1']
    simp only [Finset.mem_singleton, exists_eq_left, thm17_accept_zero_false,
      Bool.false_eq_true, ↓reduceIte, Finset.image_insert, Finset.image_image]
    have hf0 : finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega)
        ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩⟩ = ⟨1, hnLast⟩ := by
      ext; simp [finCycleStep, Nat.mod_eq_of_lt hnLast]
    rw [hf0]
    have hm : n ⟨k - 2, k_sub_two_lt hk⟩ = (n ⟨k - 2, k_sub_two_lt hk⟩ - 1) + 1 := by omega
    conv_rhs => rw [hm]
    congr 2; funext q; simp only [Function.comp_apply, Function.iterate_succ_apply']
  funext ⟨jv, hjv⟩
  by_cases hj2 : jv + 2 < k
  · rw [thm17LastTuple_lt _ _ _ _ _ _ (by dsimp; omega)]
    exact hs2_pref ⟨jv, hjv⟩ hj2
  · by_cases hj1 : jv + 1 < k
    · have hjvk2 : jv = k - 2 := by omega
      subst hjvk2
      rw [thm17LastTuple_lt _ _ _ _ _ _ hj1]
      exact hs2_k2'
    · have hjl : jv = k - 1 := by omega
      subst hjl
      rw [thm17LastTuple_last]
      exact hs2_k1'

private lemma thm17_reach_last {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (S : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) :
    ∃ w : List (Fin k),
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w =
        thm17LastTuple hk n hn0 hnLast hnMid S := by
  have reach_one : ∀ (S1 : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩)))
      (ih : ∀ S' : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩)), S'.card < S1.card →
        ∃ w : List (Fin k),
          (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w =
            thm17LastTuple hk n hn0 hnLast hnMid S'),
      ⟨1, hnLast⟩ ∈ S1 →
      ∃ w : List (Fin k),
        (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w =
          thm17LastTuple hk n hn0 hnLast hnMid S1 := by
    intro S1 ih h1
    let S' : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩)) :=
      (S1.erase ⟨1, hnLast⟩).image
        (fun q => (finCyclePred (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[n ⟨k - 2, k_sub_two_lt hk⟩] q)
    have hcard : S'.card < S1.card :=
      lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem h1)
    obtain ⟨w, hw⟩ := ih S' hcard
    refine ⟨w ++ List.replicate (n ⟨k - 2, k_sub_two_lt hk⟩) ⟨k - 2, k_sub_two_lt hk⟩, ?_⟩
    rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw]
    rw [thm17_eval_replicate_k2_cycle hk n hn0 hnLast hnMid
      (thm17LastTuple hk n hn0 hnLast hnMid S')
      (fun j hj => thm17LastTuple_lt _ _ _ _ _ _ (by omega))
      (thm17LastTuple_lt _ _ _ _ _ _ (by dsimp; omega))]
    congr 1
    rw [thm17LastTuple_last]
    have himg : S'.image
        ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[n ⟨k - 2, k_sub_two_lt hk⟩]) =
        S1.erase ⟨1, hnLast⟩ := by
      ext q
      simp only [S', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rwa [thm17_finCycleStep_pred_iter]
      · intro hq
        exact ⟨_, ⟨q, hq, rfl⟩, thm17_finCycleStep_pred_iter (by omega) _ q⟩
    rw [himg, Finset.insert_erase h1]
  induction hm_card : S.card using Nat.strongRecOn generalizing S with
  | ind m ih =>
    subst hm_card
    by_cases h0_card : S.card = 0
    · rw [Finset.card_eq_zero.mp h0_card]
      obtain ⟨w, hw⟩ := thm17_reach_prefix_zeros hk n hn0 hnLast hnMid (k - 2) (by omega)
      refine ⟨w, hw.trans ?_⟩
      funext j
      by_cases hj : j.val + 1 < k
      · rw [thm17LastTuple_lt _ _ _ _ _ _ hj]
        simp only [show j.val ≤ k - 2 by omega, ↓reduceIte]
      · have hj_eq : j = ⟨k - 1, k_sub_one_lt hk⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        subst hj_eq
        rw [thm17LastTuple_last]
        simp only [show ¬ (k - 1 ≤ k - 2) by omega, ↓reduceIte]
    · by_cases hcard1 : S.card = 1
      · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard1
        have h1mem : (⟨1, hnLast⟩ : Fin (n ⟨k - 1, k_sub_one_lt hk⟩)) ∈
            ({⟨1, hnLast⟩} : Finset _) :=
          Finset.mem_singleton_self _
        obtain ⟨w1, hw1⟩ := reach_one {⟨1, hnLast⟩}
          (fun S' hlt => ih S'.card (by simpa using hlt) S' rfl) h1mem
        let t : ℕ := if q.val = 0 then n ⟨k - 1, k_sub_one_lt hk⟩ - 1 else q.val - 1
        refine ⟨w1 ++ List.replicate t ⟨k - 1, k_sub_one_lt hk⟩, ?_⟩
        rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw1]
        rw [thm17_eval_replicate_last_self hk n hn0 hnLast hnMid _
          (fun j hj => thm17LastTuple_lt _ _ _ _ _ _ hj)]
        congr 1
        rw [thm17LastTuple_last, Finset.image_singleton]
        congr 1
        by_cases hq0 : q.val = 0
        · have hqt : t = n ⟨k - 1, k_sub_one_lt hk⟩ - 1 := by simp [t, hq0]
          rw [hqt]
          have hwrap := iterate_thm17LastSelfStep_to_zero (by omega : 0 < n ⟨k - 1, k_sub_one_lt hk⟩)
            (n ⟨k - 1, k_sub_one_lt hk⟩ - 1) 1 (by omega) hnLast (by omega)
          rw [hwrap]
          exact Fin.ext hq0.symm
        · have hqt : t = q.val - 1 := by simp [t, hq0]
          rw [hqt]
          have hadd := iterate_thm17LastSelfStep_add (by omega : 0 < n ⟨k - 1, k_sub_one_lt hk⟩)
            (q.val - 1) 1 (by omega) (by omega)
          rw [hadd]
          ext; dsimp; omega
      · by_cases h1 : ⟨1, hnLast⟩ ∈ S
        · exact reach_one S (fun S' hlt => ih S'.card hlt S' rfl) h1
        · let Spos : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩)) := S.erase ⟨0, by omega⟩
          have hSpos_ne : Spos.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hem
            have hsub : S.card ≤ 1 := by
              by_cases h0 : ⟨0, by omega⟩ ∈ S
              · have : S = {⟨0, by omega⟩} := by
                  rw [← Finset.insert_erase h0]; simp [Spos] at hem; simp [hem]
                rw [this]; simp
              · have : S = ∅ := by simpa [Spos, Finset.erase_eq_of_notMem h0] using hem
                rw [this]; simp
            omega
          let m0 := Spos.min' hSpos_ne
          have hm0_mem : m0 ∈ Spos := Finset.min'_mem Spos hSpos_ne
          have hm0_le : ∀ q ∈ Spos, m0.val ≤ q.val := fun q hq => Finset.min'_le Spos q hq
          have hm0_ge2 : 2 ≤ m0.val := by
            have hmemS : m0 ∈ S := Finset.mem_of_mem_erase hm0_mem
            have hne0 : m0 ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hm0_mem
            have hne1 : m0 ≠ ⟨1, hnLast⟩ := fun h => h1 (h ▸ hmemS)
            have : m0.val ≠ 0 := fun h => hne0 (Fin.ext h)
            have : m0.val ≠ 1 := fun h => hne1 (Fin.ext h)
            omega
          let Simg : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩)) :=
            Spos.image (fun q => ⟨q.val - (m0.val - 1), by omega⟩)
          have h0_notin : ⟨0, by omega⟩ ∉ Simg := by
            rw [Finset.mem_image]
            rintro ⟨q, hq, hEq⟩
            have hle := hm0_le q hq
            have hval := congrArg Fin.val hEq
            dsimp at hval; omega
          have hinj : Set.InjOn (fun q : Fin (n ⟨k - 1, k_sub_one_lt hk⟩) =>
              (⟨q.val - (m0.val - 1), by omega⟩ : Fin (n ⟨k - 1, k_sub_one_lt hk⟩))) Spos := by
            intro a ha b hb hab
            have hla := hm0_le a ha
            have hlb := hm0_le b hb
            have hval := congrArg Fin.val hab
            dsimp at hval
            ext; omega
          let Sshift : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩)) :=
            if ⟨0, by omega⟩ ∈ S then insert ⟨0, by omega⟩ Simg else Simg
          have hcard_eq : Sshift.card = S.card := by
            by_cases h0 : ⟨0, by omega⟩ ∈ S
            · simp only [Sshift, h0, ↓reduceIte, Finset.card_insert_of_notMem h0_notin, Simg,
                Finset.card_image_of_injOn hinj, Spos]
              exact Finset.card_erase_add_one h0
            · simp only [Sshift, h0, ↓reduceIte, Simg]
              rw [Finset.card_image_of_injOn hinj]
              dsimp only [Spos]
              rw [Finset.erase_eq_of_notMem h0]
          have h1_shift : ⟨1, hnLast⟩ ∈ Sshift := by
            have hm_img : ⟨1, hnLast⟩ ∈ Simg := by
              rw [Finset.mem_image]
              refine ⟨m0, hm0_mem, Fin.ext ?_⟩
              dsimp; omega
            by_cases h0 : ⟨0, by omega⟩ ∈ S
            · simp only [Sshift, h0, ↓reduceIte]; exact Finset.mem_insert_of_mem hm_img
            · simp only [Sshift, h0, ↓reduceIte]; exact hm_img
          obtain ⟨w0, hw0⟩ := reach_one Sshift
            (fun S' hlt => ih S'.card (hlt.trans_eq hcard_eq) S' rfl) h1_shift
          refine ⟨w0 ++ List.replicate (m0.val - 1) ⟨k - 1, k_sub_one_lt hk⟩, ?_⟩
          rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw0]
          rw [thm17_eval_replicate_last_self hk n hn0 hnLast hnMid _
            (fun j hj => thm17LastTuple_lt _ _ _ _ _ _ hj)]
          congr 1
          rw [thm17LastTuple_last]
          ext x
          rw [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            by_cases h0 : ⟨0, by omega⟩ ∈ S
            · simp only [Sshift, h0, ↓reduceIte, Finset.mem_insert] at hy
              rcases hy with rfl | hy_img
              · rwa [iterate_thm17LastSelfStep_zero]
              · rw [Finset.mem_image] at hy_img
                rcases hy_img with ⟨q, hq, rfl⟩
                have hle := hm0_le q hq
                rw [iterate_thm17LastSelfStep_add (by omega) (m0.val - 1) _ (by omega) (by omega)]
                convert Finset.mem_of_mem_erase hq using 1
                ext; dsimp; omega
            · simp only [Sshift, h0, ↓reduceIte, Simg, Finset.mem_image] at hy
              rcases hy with ⟨q, hq, rfl⟩
              have hle := hm0_le q hq
              rw [iterate_thm17LastSelfStep_add (by omega) (m0.val - 1) _ (by omega) (by omega)]
              convert Finset.mem_of_mem_erase hq using 1
              ext; dsimp; omega
          · intro hx
            by_cases hx0 : x = ⟨0, by omega⟩
            · subst hx0
              refine ⟨⟨0, by omega⟩, ?_, iterate_thm17LastSelfStep_zero _ _ _⟩
              simp [Sshift, hx]
            · have hx_pos : x ∈ Spos := Finset.mem_erase.mpr ⟨hx0, hx⟩
              have hle := hm0_le x hx_pos
              refine ⟨⟨x.val - (m0.val - 1), by omega⟩, ?_, ?_⟩
              · have hmem_img : (⟨x.val - (m0.val - 1), by omega⟩ : Fin (n ⟨k - 1, k_sub_one_lt hk⟩)) ∈ Simg :=
                  Finset.mem_image.mpr ⟨x, hx_pos, rfl⟩
                by_cases h0 : ⟨0, by omega⟩ ∈ S
                · simp only [Sshift, h0, ↓reduceIte]; exact Finset.mem_insert_of_mem hmem_img
                · simp only [Sshift, h0, ↓reduceIte]; exact hmem_img
              · rw [iterate_thm17LastSelfStep_add (by omega) (m0.val - 1) _ (by omega) (by omega)]
                ext; dsimp; omega

private lemma thm17_reach_from_k2 {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i)))
    (hV : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T)
    (hpref : ∀ j : Fin k, j.val + 2 < k → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) :
    ∃ w : List (Fin k),
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w = T := by
  have hk2_3 : 3 ≤ n ⟨k - 2, k_sub_two_lt hk⟩ :=
    hnMid ⟨k - 2, k_sub_two_lt hk⟩ (by dsimp; omega) (by dsimp; omega)
  have reach_zero : ∀ (U : ConcatTuple (fun i => Fin (n i)))
      (hVU : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U)
      (hUpref : ∀ j : Fin k, j.val + 2 < k → U j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩})
      (ih : ∀ U' : ConcatTuple (fun i => Fin (n i)),
        IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U' →
        (∀ j : Fin k, j.val + 2 < k → U' j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) →
        (U' ⟨k - 2, k_sub_two_lt hk⟩).card < (U ⟨k - 2, k_sub_two_lt hk⟩).card →
        ∃ w : List (Fin k),
          (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w = U')
      (h0 : ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩ ∈ U ⟨k - 2, k_sub_two_lt hk⟩),
      ∃ w : List (Fin k),
        (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w = U := by
    intro U hVU hUpref ih h0
    by_cases hcard1 : (U ⟨k - 2, k_sub_two_lt hk⟩).card = 1
    · have hsing : U ⟨k - 2, k_sub_two_lt hk⟩ =
          {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun q hq =>
          (Finset.card_le_one.mp hcard1.le) q hq _ h0⟩
      obtain ⟨w, hw⟩ := thm17_reach_last hk n hn0 hnLast hnMid (U ⟨k - 1, k_sub_one_lt hk⟩)
      refine ⟨w, hw.trans ?_⟩
      funext ⟨jv, hjv⟩
      by_cases hj2 : jv + 2 < k
      · rw [thm17LastTuple_lt _ _ _ _ _ _ (by dsimp; omega)]
        exact (hUpref ⟨jv, hjv⟩ hj2).symm
      · by_cases hj1 : jv + 1 < k
        · have hjvk2 : jv = k - 2 := by omega
          subst hjvk2
          rw [thm17LastTuple_lt _ _ _ _ _ _ hj1]
          exact hsing.symm
        · have hjvl : jv = k - 1 := by omega
          subst hjvl
          rw [thm17LastTuple_last]
    · let S' := (U ⟨k - 2, k_sub_two_lt hk⟩).erase
        ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩
      have hS'_ne : S'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hem
        have hsing : U ⟨k - 2, k_sub_two_lt hk⟩ =
            {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩} := by
          rw [← Finset.insert_erase h0]; simp [S'] at hem; simp [hem]
        exact hcard1 (by rw [hsing]; simp)
      let m := S'.min' hS'_ne
      have hm_mem : m ∈ S' := Finset.min'_mem S' hS'_ne
      have hm_le : ∀ q ∈ S', m.val ≤ q.val := fun q hq => Finset.min'_le S' q hq
      have hm_pos : 0 < m.val := by
        have hne : m ≠ ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩ :=
          Finset.ne_of_mem_erase hm_mem
        have : m.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      let S'' : Finset (Fin (n ⟨k - 2, k_sub_two_lt hk⟩)) := S'.image (fun q => ⟨q.val - m.val, by omega⟩)
      let Slast' : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩)) :=
        (U ⟨k - 1, k_sub_one_lt hk⟩).image
          (fun q => (finCyclePred (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[m.val] q)
      let U' : ConcatTuple (fun i => Fin (n i)) := thm17K2Tuple hk n hn0 hnLast hnMid S'' Slast'
      have hU'pref : ∀ j : Fin k, j.val + 2 < k → U' j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} :=
        fun j hj => thm17K2Tuple_lt _ _ _ _ _ _ _ hj
      have hU'k2 : U' ⟨k - 2, k_sub_two_lt hk⟩ = S'' := thm17K2Tuple_k2 _ _ _ _ _ _ _
      have hU'k1 : U' ⟨k - 1, k_sub_one_lt hk⟩ = Slast' := thm17K2Tuple_last _ _ _ _ _ _ _
      have hU'valid : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U' := by
        refine ⟨?_, fun {i} hi => ?_, fun {i} hi h => ?_⟩
        · have hk3 : 0 + 2 < k := by omega
          simp [hU'pref ⟨0, by omega⟩ hk3]
        · intro hem
          exfalso
          by_cases hi2 : i + 2 < k
          · have h0' := hU'pref ⟨i, Nat.lt_of_succ_lt hi⟩ hi2
            rw [h0'] at hem; exact Finset.singleton_ne_empty _ hem
          · have hik2 : i = k - 2 := by omega
            subst hik2
            rw [hU'k2] at hem
            have h0'' : (⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩ :
                Fin (n ⟨k - 2, k_sub_two_lt hk⟩)) ∈ S'' := by
              rw [Finset.mem_image]; refine ⟨m, hm_mem, Fin.ext ?_⟩; dsimp; omega
            rw [hem] at h0''; exact Finset.notMem_empty _ h0''
        · rcases h with ⟨q, hq, ha⟩
          by_cases hi2 : i + 2 < k
          · rw [hU'pref ⟨i, Nat.lt_of_succ_lt hi⟩ hi2, Finset.mem_singleton] at hq
            rw [hq, thm17_accept_zero_false] at ha; exact absurd ha Bool.false_ne_true
          · have hik2 : i = k - 2 := by omega
            subst hik2
            rw [hU'k2, Finset.mem_image] at hq
            rcases hq with ⟨y, _, rfl⟩
            rw [thm17_accept_iff] at ha
            dsimp at ha; omega
      have hU'card : (U' ⟨k - 2, k_sub_two_lt hk⟩).card < (U ⟨k - 2, k_sub_two_lt hk⟩).card := by
        rw [hU'k2]
        exact lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem h0)
      obtain ⟨w0, hw0⟩ := ih U' hU'valid hU'pref hU'card
      refine ⟨w0 ++ List.replicate m.val ⟨k - 2, k_sub_two_lt hk⟩ ++
        List.replicate (n ⟨k - 3, by omega⟩) ⟨k - 3, by omega⟩, ?_⟩
      rw [RS59DFA.eval, List.append_assoc, rs59_evalFrom_append, rs59_evalFrom_append,
        ← RS59DFA.eval, hw0]
      have ht_bound : ∀ q ∈ U' ⟨k - 2, k_sub_two_lt hk⟩, q.val + m.val < n ⟨k - 2, k_sub_two_lt hk⟩ := by
        intro q hq
        rw [hU'k2, Finset.mem_image] at hq
        rcases hq with ⟨y, hy, rfl⟩
        have hle := hm_le y hy; dsimp; omega
      have himg_k1 : Slast'.image
          ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[m.val]) =
          U ⟨k - 1, k_sub_one_lt hk⟩ := by
        ext x
        simp only [Slast', Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [thm17_finCycleStep_pred_iter]
        · intro hx
          exact ⟨_, ⟨x, hx, rfl⟩, thm17_finCycleStep_pred_iter (by omega) _ x⟩
      have hsafe : m.val = 0 ∨
          (∀ q ∈ U' ⟨k - 2, k_sub_two_lt hk⟩, q.val + m.val < n ⟨k - 2, k_sub_two_lt hk⟩ - 1) ∨
          ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩⟩ ∈
            (U' ⟨k - 1, k_sub_one_lt hk⟩).image
              ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[m.val]) := by
        by_cases hf : ⟨n ⟨k - 2, k_sub_two_lt hk⟩ - 1, by omega⟩ ∈ U ⟨k - 2, k_sub_two_lt hk⟩
        · refine Or.inr (Or.inr ?_)
          rw [hU'k1, himg_k1]
          have hk21 : k - 2 + 1 < k := by omega
          have hmem := thm17_valid_accept_zero_mem hk n hn0 hnLast hnMid hVU hk21 hf
          have hidx : (⟨k - 2 + 1, hk21⟩ : Fin k) = ⟨k - 1, k_sub_one_lt hk⟩ := Fin.ext (by dsimp; omega)
          exact hidx ▸ hmem
        · refine Or.inr (Or.inl ?_)
          intro q hq
          rw [hU'k2, Finset.mem_image] at hq
          rcases hq with ⟨y, hy, rfl⟩
          have hle := hm_le y hy
          have hne : y ≠ ⟨n ⟨k - 2, k_sub_two_lt hk⟩ - 1, by omega⟩ :=
            fun h => hf (h ▸ Finset.mem_of_mem_erase hy)
          have : y.val ≠ n ⟨k - 2, k_sub_two_lt hk⟩ - 1 := fun h => hne (Fin.ext h)
          dsimp; omega
      obtain ⟨hsh_pref, hsh_k2, hsh_k1⟩ :=
        thm17_eval_replicate_k2_shift hk n hn0 hnLast hnMid U' hU'pref m.val ht_bound hsafe
      set W := (concatSubsetDFA (by omega : 0 < k)
        (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
          U' (List.replicate m.val ⟨k - 2, k_sub_two_lt hk⟩)
      have hVW : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) W :=
        concatSubsetDFA_evalFrom_valid (by omega : 0 < k) _ _ U' hU'valid
      have hk3_0 : W ⟨k - 3, by omega⟩ =
          {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 3, by omega⟩⟩} :=
        hsh_pref ⟨k - 3, by omega⟩ (by dsimp; omega)
      rw [thm17_eval_replicate_cycle_mid hk n hn0 hnLast hnMid (k - 3) (by omega) W hVW
        (fun j hj => hsh_pref j (by omega)) hk3_0]
      funext ⟨jv, hjv⟩
      by_cases hjk2 : jv = k - 2
      · subst hjk2
        have hif : k - 2 = (k - 3) + 1 := by omega
        simp only [hif, ↓reduceIte, hsh_k2, hU'k2]
        have himg_k2 : S''.image
            ((finCycleStep (n ⟨k - 2, k_sub_two_lt hk⟩)
              (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩))^[m.val]) = S' := by
          ext x
          simp only [S'', Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            have hle := hm_le y hy
            have hlt_n : (⟨y.val - m.val, by omega⟩ :
                Fin (n ⟨k - 2, k_sub_two_lt hk⟩)).val + m.val < n ⟨k - 2, k_sub_two_lt hk⟩ := by
              dsimp; omega
            have heq_x : (finCycleStep (n ⟨k - 2, k_sub_two_lt hk⟩)
                (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩))^[m.val]
                  ⟨y.val - m.val, by omega⟩ = y := by
              ext; rw [iterate_finCycleStep, Nat.mod_eq_of_lt hlt_n]; dsimp; omega
            rwa [heq_x]
          · intro hx
            have hle := hm_le x hx
            have hlt_n : x.val - m.val + m.val < n ⟨k - 2, k_sub_two_lt hk⟩ := by omega
            refine ⟨⟨x.val - m.val, by omega⟩, ⟨x, hx, rfl⟩, ?_⟩
            ext; rw [iterate_finCycleStep]; dsimp; rw [Nat.mod_eq_of_lt hlt_n]; omega
        rw [himg_k2]
        exact Finset.insert_erase h0
      · have hne_if : jv ≠ (k - 3) + 1 := by omega
        simp only [hne_if, ↓reduceIte]
        by_cases hj2 : jv + 2 < k
        · exact (hsh_pref ⟨jv, hjv⟩ hj2).trans (hUpref ⟨jv, hjv⟩ hj2).symm
        · have hjl : jv = k - 1 := by omega
          subst hjl
          rw [hsh_k1, hU'k1, himg_k1]
  induction hm_card : (T ⟨k - 2, k_sub_two_lt hk⟩).card using Nat.strongRecOn generalizing T with
  | ind m ih =>
    subst hm_card
    by_cases hem : T ⟨k - 2, k_sub_two_lt hk⟩ = ∅
    · obtain ⟨w, hw⟩ := thm17_reach_prefix_zeros hk n hn0 hnLast hnMid (k - 3) (by omega)
      refine ⟨w, hw.trans ?_⟩
      funext ⟨jv, hjv⟩
      by_cases hj2 : jv + 2 < k
      · simp only [show jv ≤ k - 3 by omega, ↓reduceIte]; exact (hpref ⟨jv, hjv⟩ hj2).symm
      · simp only [show ¬ (jv ≤ k - 3) by omega, ↓reduceIte]
        by_cases hj1 : jv + 1 < k
        · have : jv = k - 2 := by omega
          subst this; exact hem.symm
        · have : jv = k - 1 := by omega
          subst this
          have hk2_lt : k - 2 + 1 < k := by omega
          have hidx : (⟨k - 2 + 1, hk2_lt⟩ : Fin k) = ⟨k - 1, hjv⟩ := Fin.ext (by dsimp; omega)
          have hem' := hV.empty_next hk2_lt hem
          exact (hidx ▸ hem').symm
    · by_cases h0 : ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩ ∈
          T ⟨k - 2, k_sub_two_lt hk⟩
      · exact reach_zero T hV hpref (fun U' hU' hU'p hc => ih _ hc U' hU' hU'p rfl) h0
      · have hTne : (T ⟨k - 2, k_sub_two_lt hk⟩).Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
        let m := (T ⟨k - 2, k_sub_two_lt hk⟩).min' hTne
        have hm_mem : m ∈ T ⟨k - 2, k_sub_two_lt hk⟩ := Finset.min'_mem _ hTne
        have hm_le : ∀ q ∈ T ⟨k - 2, k_sub_two_lt hk⟩, m.val ≤ q.val :=
          fun q hq => Finset.min'_le _ q hq
        have hm_pos : 0 < m.val := by
          have hne : m ≠ ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩ :=
            fun h => h0 (h ▸ hm_mem)
          have : m.val ≠ 0 := fun h => hne (Fin.ext h)
          omega
        let S'' : Finset (Fin (n ⟨k - 2, k_sub_two_lt hk⟩)) :=
          (T ⟨k - 2, k_sub_two_lt hk⟩).image (fun q => ⟨q.val - m.val, by omega⟩)
        let Slast' : Finset (Fin (n ⟨k - 1, k_sub_one_lt hk⟩)) :=
          (T ⟨k - 1, k_sub_one_lt hk⟩).image
            (fun q => (finCyclePred (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[m.val] q)
        let T' : ConcatTuple (fun i => Fin (n i)) := thm17K2Tuple hk n hn0 hnLast hnMid S'' Slast'
        have hT'pref : ∀ j : Fin k, j.val + 2 < k → T' j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} :=
          fun j hj => thm17K2Tuple_lt _ _ _ _ _ _ _ hj
        have hT'k2 : T' ⟨k - 2, k_sub_two_lt hk⟩ = S'' := thm17K2Tuple_k2 _ _ _ _ _ _ _
        have hT'k1 : T' ⟨k - 1, k_sub_one_lt hk⟩ = Slast' := thm17K2Tuple_last _ _ _ _ _ _ _
        have hT'valid : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T' := by
          refine ⟨?_, fun {i} hi => ?_, fun {i} hi h => ?_⟩
          · have hk3 : 0 + 2 < k := by omega
            simp [hT'pref ⟨0, by omega⟩ hk3]
          · intro hem'
            exfalso
            by_cases hi2 : i + 2 < k
            · rw [hT'pref ⟨i, Nat.lt_of_succ_lt hi⟩ hi2] at hem'
              exact Finset.singleton_ne_empty _ hem'
            · have : i = k - 2 := by omega
              subst this
              rw [hT'k2] at hem'
              have : ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩ ∈ S'' := by
                rw [Finset.mem_image]; refine ⟨m, hm_mem, Fin.ext ?_⟩; dsimp; omega
              rw [hem'] at this; exact Finset.notMem_empty _ this
          · rcases h with ⟨q, hq, ha⟩
            by_cases hi2 : i + 2 < k
            · rw [hT'pref ⟨i, Nat.lt_of_succ_lt hi⟩ hi2, Finset.mem_singleton] at hq
              rw [hq, thm17_accept_zero_false] at ha; exact absurd ha Bool.false_ne_true
            · have : i = k - 2 := by omega
              subst this
              rw [hT'k2, Finset.mem_image] at hq
              rcases hq with ⟨y, _, rfl⟩
              rw [thm17_accept_iff] at ha; dsimp at ha; omega
        have hinj : Set.InjOn (fun q : Fin (n ⟨k - 2, k_sub_two_lt hk⟩) =>
            (⟨q.val - m.val, by omega⟩ : Fin (n ⟨k - 2, k_sub_two_lt hk⟩)))
            (T ⟨k - 2, k_sub_two_lt hk⟩) := by
          intro a ha b hb hab
          have hla := hm_le a ha
          have hlb := hm_le b hb
          have hval := congrArg Fin.val hab; dsimp at hval; ext; omega
        have hcard_eq : (T' ⟨k - 2, k_sub_two_lt hk⟩).card = (T ⟨k - 2, k_sub_two_lt hk⟩).card := by
          rw [hT'k2]; exact Finset.card_image_of_injOn hinj
        have h0' : ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩⟩ ∈
            T' ⟨k - 2, k_sub_two_lt hk⟩ := by
          rw [hT'k2, Finset.mem_image]; refine ⟨m, hm_mem, Fin.ext ?_⟩; dsimp; omega
        obtain ⟨w0, hw0⟩ := reach_zero T' hT'valid hT'pref
          (fun U' hU' hU'p hc => ih _ (hc.trans_eq hcard_eq) U' hU' hU'p rfl) h0'
        refine ⟨w0 ++ List.replicate m.val ⟨k - 2, k_sub_two_lt hk⟩, ?_⟩
        rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw0]
        have ht_bound : ∀ q ∈ T' ⟨k - 2, k_sub_two_lt hk⟩, q.val + m.val < n ⟨k - 2, k_sub_two_lt hk⟩ := by
          intro q hq
          rw [hT'k2, Finset.mem_image] at hq
          rcases hq with ⟨y, hy, rfl⟩
          have hle := hm_le y hy; dsimp; omega
        have himg_k1 : Slast'.image
            ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[m.val]) =
            T ⟨k - 1, k_sub_one_lt hk⟩ := by
          ext x
          simp only [Slast', Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            rwa [thm17_finCycleStep_pred_iter]
          · intro hx
            exact ⟨_, ⟨x, hx, rfl⟩, thm17_finCycleStep_pred_iter (by omega) _ x⟩
        have hsafe : m.val = 0 ∨
            (∀ q ∈ T' ⟨k - 2, k_sub_two_lt hk⟩, q.val + m.val < n ⟨k - 2, k_sub_two_lt hk⟩ - 1) ∨
            ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨k - 1, k_sub_one_lt hk⟩⟩ ∈
              (T' ⟨k - 1, k_sub_one_lt hk⟩).image
                ((finCycleStep (n ⟨k - 1, k_sub_one_lt hk⟩) (by omega))^[m.val]) := by
          by_cases hf : ⟨n ⟨k - 2, k_sub_two_lt hk⟩ - 1, by omega⟩ ∈ T ⟨k - 2, k_sub_two_lt hk⟩
          · refine Or.inr (Or.inr ?_)
            rw [hT'k1, himg_k1]
            have hk21 : k - 2 + 1 < k := by omega
            have hmem := thm17_valid_accept_zero_mem hk n hn0 hnLast hnMid hV hk21 hf
            have hidx : (⟨k - 2 + 1, hk21⟩ : Fin k) = ⟨k - 1, k_sub_one_lt hk⟩ :=
              Fin.ext (by dsimp; omega)
            exact hidx ▸ hmem
          · refine Or.inr (Or.inl ?_)
            intro q hq
            rw [hT'k2, Finset.mem_image] at hq
            rcases hq with ⟨y, hy, rfl⟩
            have hle := hm_le y hy
            have hne : y ≠ ⟨n ⟨k - 2, k_sub_two_lt hk⟩ - 1, by omega⟩ := fun h => hf (h ▸ hy)
            have : y.val ≠ n ⟨k - 2, k_sub_two_lt hk⟩ - 1 := fun h => hne (Fin.ext h)
            dsimp; omega
        obtain ⟨hsh_pref, hsh_k2, hsh_k1⟩ :=
          thm17_eval_replicate_k2_shift hk n hn0 hnLast hnMid T' hT'pref m.val ht_bound hsafe
        funext ⟨jv, hjv⟩
        by_cases hj2 : jv + 2 < k
        · exact (hsh_pref ⟨jv, hjv⟩ hj2).trans (hpref ⟨jv, hjv⟩ hj2).symm
        · by_cases hj1 : jv + 1 < k
          · have : jv = k - 2 := by omega
            subst this
            rw [hsh_k2, hT'k2]
            ext x
            simp only [S'', Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
              have hle := hm_le y hy
              have hlt_n : (⟨y.val - m.val, by omega⟩ :
                  Fin (n ⟨k - 2, k_sub_two_lt hk⟩)).val + m.val < n ⟨k - 2, k_sub_two_lt hk⟩ := by
                dsimp; omega
              have heq_x : (finCycleStep (n ⟨k - 2, k_sub_two_lt hk⟩)
                  (thm17_pos hk n hn0 hnLast hnMid ⟨k - 2, k_sub_two_lt hk⟩))^[m.val]
                    ⟨y.val - m.val, by omega⟩ = y := by
                ext; rw [iterate_finCycleStep, Nat.mod_eq_of_lt hlt_n]; dsimp; omega
              rwa [heq_x]
            · intro hx
              have hle := hm_le x hx
              have hlt_n : x.val - m.val + m.val < n ⟨k - 2, k_sub_two_lt hk⟩ := by omega
              refine ⟨⟨x.val - m.val, by omega⟩, ⟨x, hx, rfl⟩, ?_⟩
              ext; rw [iterate_finCycleStep]; dsimp; rw [Nat.mod_eq_of_lt hlt_n]; omega
          · have : jv = k - 1 := by omega
            subst this
            rw [hsh_k1, hT'k1, himg_k1]

private lemma thm17_reach_from {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (d : ℕ) (hd2 : 2 ≤ d) (hdk : d < k) (T : ConcatTuple (fun i => Fin (n i)))
    (hV : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T)
    (hpref : ∀ j : Fin k, j.val < k - d → T j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}) :
    ∃ w : List (Fin k),
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w = T := by
  induction d using Nat.strongRecOn generalizing T with
  | ind d ih =>
    by_cases hd_eq2 : d = 2
    · subst hd_eq2
      exact thm17_reach_from_k2 hk n hn0 hnLast hnMid T hV
        (fun j hj => hpref j (by omega))
    · have hd_ne0 : d ≠ 0 := by omega
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne0
      have hd'2 : 2 ≤ d' := by omega
      have hd'k : d' < k := by omega
      let i : Fin k := ⟨k - (d' + 1), by omega⟩
      have hi_pos : 0 < i.val := by dsimp [i]; omega
      have hi2 : i.val + 2 < k := by dsimp [i]; omega
      by_cases hem : T i = ∅
      · have hzero_after : ∀ jv : ℕ, (hjv : jv < k) → i.val ≤ jv →
            T ⟨jv, hjv⟩ = ∅ := by
          intro jv hjv hle
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
          subst ht
          induction t with
          | zero => simpa [Nat.add_zero] using hem
          | succ t iht => exact hV.empty_next hjv (iht (by omega) (by omega))
        obtain ⟨w, hw⟩ := thm17_reach_prefix_zeros hk n hn0 hnLast hnMid (i.val - 1) (by omega)
        refine ⟨w, hw.trans ?_⟩
        funext ⟨jv, hjv⟩
        by_cases hjlt : jv < i.val
        · simp only [show jv ≤ i.val - 1 by omega, ↓reduceIte]
          exact (hpref ⟨jv, hjv⟩ (by dsimp [i] at hjlt; omega)).symm
        · simp only [show ¬ (jv ≤ i.val - 1) by omega, ↓reduceIte]
          exact (hzero_after jv hjv (by omega)).symm
      · have hTne : (T i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
        let T' : ConcatTuple (fun j => Fin (n j)) := fun j =>
          if j = i then {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} else T j
        have hT'i : T' i = {⟨0, thm17_pos hk n hn0 hnLast hnMid i⟩} := by simp [T']
        have hT'ne : ∀ j : Fin k, j ≠ i → T' j = T j := fun j hj => by simp [T', hj]
        have hT'valid : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T' := by
          refine ⟨?_, fun {r} hr => ?_, fun {r} hr h => ?_⟩
          · have h0ne : (⟨0, by omega⟩ : Fin k) ≠ i := fun h => by
              have := congrArg Fin.val h; dsimp [i] at this; omega
            rw [hT'ne _ h0ne]; exact hV.head_card
          · intro hem'
            by_cases hri : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin k) = i
            · rw [hri, hT'i] at hem'; exact absurd hem' (Finset.singleton_ne_empty _)
            · rw [hT'ne _ hri] at hem'
              have hr1_ne : (⟨r + 1, hr⟩ : Fin k) ≠ i := by
                intro h
                have hval := congrArg Fin.val h; dsimp [i] at hval
                have := hpref ⟨r, Nat.lt_of_succ_lt hr⟩ (by dsimp; omega)
                rw [this] at hem'; exact Finset.singleton_ne_empty _ hem'
              rw [hT'ne _ hr1_ne]; exact hV.empty_next hr hem'
          · rcases h with ⟨q, hq, ha⟩
            by_cases hri : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin k) = i
            · simp only [T', hri, ↓reduceIte, Finset.mem_singleton] at hq
              rw [hq, thm17_accept_zero_false] at ha; exact absurd ha Bool.false_ne_true
            · rw [hT'ne _ hri] at hq
              have hacc := hV.accept_next hr ⟨q, hq, ha⟩
              by_cases hr1i : (⟨r + 1, hr⟩ : Fin k) = i
              · simp only [T', hr1i, ↓reduceIte]; exact Finset.mem_singleton_self _
              · rwa [hT'ne _ hr1i]
        have hT'pref : ∀ j : Fin k, j.val < k - d' →
            T' j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} := by
          intro j hj
          by_cases hji : j = i
          · subst hji; exact hT'i
          · rw [hT'ne j hji]
            have hj_ne : j.val ≠ k - (d' + 1) := fun h => hji (Fin.ext h)
            exact hpref j (by dsimp [i] at hj_ne; omega)
        obtain ⟨w0, hw0⟩ := ih d' (Nat.lt_succ_self d') hd'2 hd'k T' hT'valid hT'pref
        let P : ConcatTuple (fun j => Fin (n j)) → Prop := fun U =>
          ∀ j : Fin k, j.val < i.val → U j = {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩}
        have hP_ext : ∀ U₁ U₂ : ConcatTuple (fun j => Fin (n j)),
            (∀ j, j ≠ i → U₁ j = U₂ j) → P U₁ → P U₂ := by
          intro U₁ U₂ heq hP1 j hj
          have hji : j ≠ i := fun h => by subst h; omega
          rw [← heq j hji]; exact hP1 j hj
        let resetWord : List (Fin k) := List.replicate (n ⟨i.val - 1, by omega⟩) ⟨i.val - 1, by omega⟩
        let shiftWord : List (Fin k) := [i]
        have hreset : ∀ (U : ConcatTuple (fun j => Fin (n j))),
            IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U → P U →
            ((∀ (hi : i.val + 1 < k), (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨i.val + 1, hi⟩).start ∈
                U ⟨i.val + 1, hi⟩) ∨
              (⟨n i - 1, Nat.sub_lt (thm17_pos hk n hn0 hnLast hnMid i) Nat.zero_lt_one⟩ :
                Fin (n i)) ∉ U i) →
            (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
                U resetWord i =
              insert (thm17WitnessDFA k hk n hn0 hnLast hnMid i).start (U i) ∧
            (∀ j : Fin k, j ≠ i →
              (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
                U resetWord j = U j) := by
          intro U hVU hPU _
          have hr_lt : (i.val - 1) + 2 < k := by dsimp [i]; omega
          have hU_prev : U ⟨i.val - 1, by omega⟩ =
              {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨i.val - 1, by omega⟩⟩} :=
            hPU _ (by dsimp; omega)
          have hev := thm17_eval_replicate_cycle_mid hk n hn0 hnLast hnMid (i.val - 1) hr_lt U hVU
            (fun j hj => hPU j (by omega)) hU_prev
          rw [hev]
          refine ⟨?_, fun j hj => ?_⟩
          · have hsub : (i.val - 1) + 1 = i.val := by dsimp [i]; omega
            simp only [hsub, ↓reduceIte]; rfl
          · have hne : j.val ≠ (i.val - 1) + 1 := fun h => hj (Fin.ext (by dsimp [i] at h ⊢; omega))
            simp [hne]
        have hshift : ∀ (U : ConcatTuple (fun j => Fin (n j))) (S₀ : Finset (Fin (n i))),
            IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) U → P U →
            U i = S₀ → (∀ q ∈ S₀, q.val + 1 < n i) →
            ((∀ (hi : i.val + 1 < k), (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨i.val + 1, hi⟩).start ∈
                U ⟨i.val + 1, hi⟩) ∨
              (∀ q ∈ S₀, q.val + 1 < n i - 1)) →
            (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
                U shiftWord i =
              S₀.image (finStepClamp (n i) (thm17_pos hk n hn0 hnLast hnMid i)) ∧
            (∀ j : Fin k, j ≠ i →
              (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).evalFrom
                U shiftWord j = U j) := by
          intro U S₀ hVU hPU hUi hb1 hsafe
          obtain ⟨hs_pref, hs_r, hs_r1, hs_gt⟩ :=
            thm17_step_letter_mid hk n hn0 hnLast hnMid i.val hi2 U hVU hPU
          simp only [shiftWord, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
          constructor
          · change (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step
                U ⟨i.val, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi2)⟩
                ⟨i.val, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi2)⟩ = _
            rw [hs_r, hUi]
            ext x
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨q, hq, rfl⟩
              refine ⟨q, hq, ?_⟩
              have hq1 := hb1 q hq
              ext; simp [finCycleStep, finStepClamp, hq1, Nat.mod_eq_of_lt hq1]
            · rintro ⟨q, hq, rfl⟩
              refine ⟨q, hq, ?_⟩
              have hq1 := hb1 q hq
              ext; simp [finCycleStep, finStepClamp, hq1, Nat.mod_eq_of_lt hq1]
          · intro j hj
            by_cases hjlt : j.val < i.val
            · exact (hs_pref j hjlt).trans (hPU j hjlt).symm
            · by_cases hj1 : j.val = i.val + 1
              · have hjeq : j = ⟨i.val + 1, Nat.lt_of_succ_lt hi2⟩ := Fin.ext hj1
                subst hjeq
                rw [hs_r1]
                rcases hsafe with hl | hr_safe
                · split_ifs
                  · exact Finset.insert_eq_of_mem (hl (Nat.lt_of_succ_lt hi2))
                  · rfl
                · have hno : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < k)
                      (thm17WitnessDFA k hk n hn0 hnLast hnMid)).step U
                        ⟨i.val, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi2)⟩
                        ⟨i.val, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi2)⟩,
                      (thm17WitnessDFA k hk n hn0 hnLast hnMid
                        ⟨i.val, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi2)⟩).accept q = true := by
                    rw [hs_r, hUi]
                    rintro ⟨x, hx, ha⟩
                    rw [Finset.mem_image] at hx
                    rcases hx with ⟨q, hq, rfl⟩
                    rw [thm17_accept_iff] at ha
                    have hq1 := hb1 q hq
                    have hq2 := hr_safe q hq
                    simp [finCycleStep, Nat.mod_eq_of_lt hq1] at ha
                    omega
                  simp [hno]
              · have hji_ne : j.val ≠ i.val := fun h => hj (Fin.ext h)
                exact hs_gt j (by omega)
        have hn2 : 2 ≤ n i := le_trans (by omega) (hnMid i hi_pos (by omega))
        have hTnext : (⟨n i - 1, Nat.sub_lt (thm17_pos hk n hn0 hnLast hnMid i) Nat.zero_lt_one⟩ :
            Fin (n i)) ∈ T i →
            ∀ (hi : i.val + 1 < k), (thm17WitnessDFA k hk n hn0 hnLast hnMid ⟨i.val + 1, hi⟩).start ∈
              T' ⟨i.val + 1, hi⟩ := by
          intro hf hi
          have hne : (⟨i.val + 1, hi⟩ : Fin k) ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [hT'ne _ hne]
          exact thm17_valid_accept_zero_mem hk n hn0 hnLast hnMid hV hi hf
        obtain ⟨hl1, hl2⟩ := lemma13_abstract (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)
          hn2 rfl P hP_ext resetWord shiftWord hreset hshift (T i).card (T i) hTne le_rfl
          T' hT'valid (fun j hj => hT'pref j (by dsimp [i] at hj; omega)) hT'i hTnext
        refine ⟨w0 ++ abstractShiftCopyWord resetWord shiftWord (T i) (T i).card, ?_⟩
        rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw0]
        funext j
        by_cases hji : j = i
        · subst hji; exact hl1
        · exact (hl2 j hji).trans (hT'ne j hji)

/-- Every valid tuple of `thm17WitnessDFA` is reachable from the initial tuple. -/
lemma thm17_all_valid_reachable {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnLast : 2 ≤ n ⟨k - 1, by omega⟩)
    (hnMid : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → 3 ≤ n i)
    (T : ConcatTuple (fun i => Fin (n i)))
    (hV : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T) :
    ∃ w : List (Fin k),
      (concatSubsetDFA (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid)).eval w = T := by
  obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hV.head_card
  by_cases hem1 : T ⟨1, by omega⟩ = ∅
  · have hzero : ∀ t : ℕ, ∀ ht : t + 1 < k, T ⟨t + 1, ht⟩ = ∅ := by
      intro t
      induction t with
      | zero => intro _; exact hem1
      | succ t iht => intro ht; exact hV.empty_next ht (iht (Nat.lt_of_succ_lt ht))
    obtain ⟨w0, hw0⟩ := thm17_reach_prefix_zeros hk n hn0 hnLast hnMid 0 (by omega)
    refine ⟨w0 ++ List.replicate q₀.val ⟨0, by omega⟩, ?_⟩
    rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw0]
    have hV0 := thm17_prefix_zeros_valid hk n hn0 hnLast hnMid 0 (by omega)
    obtain ⟨_, h0, hgt, hr1⟩ := thm17_step_cycle_lt_sub hk n hn0 hnLast hnMid 0 hk _ hV0
      (fun _ hj => by omega) (by simp) q₀.val (by omega)
    have hr1' := hr1 (Or.inl (by
      by_contra hlt
      have hqf : q₀.val = n ⟨0, by omega⟩ - 1 := by omega
      have h0mem : ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨1, by omega⟩⟩ ∈ T ⟨1, by omega⟩ :=
        thm17_valid_accept_zero_mem hk n hn0 hnLast hnMid hV (by omega)
          (by rw [hq₀]; simp [Fin.ext_iff, hqf])
      rw [hem1] at h0mem; exact Finset.notMem_empty _ h0mem))
    funext ⟨jv, hjv⟩
    by_cases hj0 : jv = 0
    · subst hj0; rw [h0, hq₀]
    · by_cases hj1 : jv = 1
      · subst hj1; rw [hr1']; simp [hem1]
      · rw [hgt ⟨jv, hjv⟩ (by dsimp; omega)]
        simp only [show ¬ (jv ≤ 0) by omega, ↓reduceIte]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        exact (hzero m hjv).symm
  · let T' : ConcatTuple (fun i => Fin (n i)) := fun j =>
      if j.val = 0 then {⟨0, thm17_pos hk n hn0 hnLast hnMid j⟩} else T j
    have hT'0 : T' ⟨0, by omega⟩ = {⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨0, by omega⟩⟩} := by simp [T']
    have hT'gt : ∀ j : Fin k, 0 < j.val → T' j = T j := fun j hj => by simp [T', show j.val ≠ 0 by omega]
    have hT'valid : IsValidTuple (by omega : 0 < k) (thm17WitnessDFA k hk n hn0 hnLast hnMid) T' := by
      refine ⟨by simp [T'], fun {i} hi hem => ?_, fun {i} hi h => ?_⟩
      · cases i with
        | zero => rw [hT'0] at hem; exact absurd hem (Finset.singleton_ne_empty _)
        | succ i => rw [hT'gt _ (by dsimp; omega)] at hem ⊢; exact hV.empty_next hi hem
      · rcases h with ⟨q, hq, ha⟩
        cases i with
        | zero =>
          rw [hT'0, Finset.mem_singleton] at hq
          rw [hq, thm17_accept_zero_false] at ha; exact absurd ha Bool.false_ne_true
        | succ i =>
          rw [hT'gt _ (by dsimp; omega)] at hq ⊢
          exact hV.accept_next hi ⟨q, hq, ha⟩
    obtain ⟨w0, hw0⟩ := thm17_reach_from hk n hn0 hnLast hnMid (k - 1) (by omega) (by omega) T' hT'valid
      (fun j hj => by have hj0 : j.val = 0 := by omega
                      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
                      rw [hj_eq, hT'0])
    refine ⟨w0 ++ List.replicate q₀.val ⟨0, by omega⟩, ?_⟩
    rw [RS59DFA.eval, rs59_evalFrom_append, ← RS59DFA.eval, hw0]
    obtain ⟨_, h0, hgt, hr1⟩ := thm17_step_cycle_lt_sub hk n hn0 hnLast hnMid 0 hk T' hT'valid
      (fun _ hj => by omega) hT'0 q₀.val (by omega)
    have hcond : q₀.val + 1 < n ⟨0, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ ∨
        ⟨0, thm17_pos hk n hn0 hnLast hnMid ⟨1, Nat.lt_of_succ_lt hk⟩⟩ ∈
          T' ⟨1, Nat.lt_of_succ_lt hk⟩ := by
      by_cases hlt : q₀.val + 1 < n ⟨0, by omega⟩
      · exact Or.inl hlt
      · refine Or.inr ?_
        rw [hT'gt _ (by dsimp; omega)]
        exact thm17_valid_accept_zero_mem hk n hn0 hnLast hnMid hV (by omega)
          (by rw [hq₀]; simp [Fin.ext_iff, show q₀.val = n ⟨0, by omega⟩ - 1 by omega])
    have hr1' := hr1 hcond
    funext ⟨jv, hjv⟩
    by_cases hj0 : jv = 0
    · subst hj0; rw [h0, hq₀]
    · by_cases hj1 : jv = 1
      · subst hj1; rw [hr1', hT'gt _ (by dsimp; omega)]
      · rw [hgt ⟨jv, hjv⟩ (by dsimp; omega), hT'gt _ (by dsimp; omega)]

/-! ## Section 3: Binary Impossibility for Three-Fold Concatenation (`Theorem 19`) -/



private lemma fin3_lt2 (i : Fin 3) (hi : i.val + 1 < 3) : i = 0 ∨ i = 1 := by
  rcases i with ⟨iv, _⟩
  have hiv : iv + 1 < 3 := hi
  rcases (by omega : iv = 0 ∨ iv = 1) with rfl | rfl <;> [left; right] <;> rfl

private lemma bool_eq_of_ne_ne {a b c : Bool} (hab : a ≠ b) (hcb : c ≠ b) : c = a := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_eq_or_eq (a b c : Bool) (hab : a ≠ b) : c = a ∨ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private def mkTuple3 {Q : Fin 3 → Type}
    (S₀ : Finset (Q 0)) (S₁ : Finset (Q 1)) (S₂ : Finset (Q 2)) : ConcatTuple Q :=
  fun i => match i with
  | ⟨0, _⟩ => S₀
  | ⟨1, _⟩ => S₁
  | ⟨2, _⟩ => S₂

@[simp] private lemma mkTuple3_0 {Q : Fin 3 → Type} (S₀ : Finset (Q 0)) (S₁ : Finset (Q 1))
    (S₂ : Finset (Q 2)) : mkTuple3 S₀ S₁ S₂ 0 = S₀ := rfl
@[simp] private lemma mkTuple3_1 {Q : Fin 3 → Type} (S₀ : Finset (Q 0)) (S₁ : Finset (Q 1))
    (S₂ : Finset (Q 2)) : mkTuple3 S₀ S₁ S₂ 1 = S₁ := rfl
@[simp] private lemma mkTuple3_2 {Q : Fin 3 → Type} (S₀ : Finset (Q 0)) (S₁ : Finset (Q 1))
    (S₂ : Finset (Q 2)) : mkTuple3 S₀ S₁ S₂ 2 = S₂ := rfl

private lemma concatStep_1 {Q : Fin 3 → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (T : ConcatTuple Q) (c : α) :
    (concatSubsetDFA (by omega : 0 < 3) A).step T c 1 =
      epsPropagate A (fun i => (T i).image (fun q => (A i).step q c)) ⟨0 + 1, by omega⟩ := rfl

private lemma concatStep_2 {Q : Fin 3 → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (T : ConcatTuple Q) (c : α) :
    (concatSubsetDFA (by omega : 0 < 3) A).step T c 2 =
      epsPropagate A (fun i => (T i).image (fun q => (A i).step q c)) ⟨1 + 1, by omega⟩ := rfl

private lemma fin3_1_eq : (1 : Fin 3) = ⟨0 + 1, by omega⟩ := rfl
private lemma fin3_2_eq : (2 : Fin 3) = ⟨1 + 1, by omega⟩ := rfl

private lemma univ_ne_empty_of_DFA {Q α : Type} [Fintype Q] (M : RS59DFA Q α) :
    (Finset.univ : Finset Q) ≠ ∅ := fun h => by
  have : M.start ∈ (∅ : Finset Q) := h ▸ Finset.mem_univ M.start
  simp at this

private lemma concatStep_0_eq {Q : Fin 3 → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (T : ConcatTuple Q) (c : α) :
    (concatSubsetDFA (by omega : 0 < 3) A).step T c 0 =
      (T 0).image (fun q => (A 0).step q c) := by
  have h : (concatSubsetDFA (by omega : 0 < 3) A).step T c ⟨0, by omega⟩ =
      epsPropagate A (fun i => (T i).image (fun q => (A i).step q c)) ⟨0, by omega⟩ := rfl
  rw [epsPropagate_apply_zero] at h
  exact h

private lemma concatStep_1_of_neg {Q : Fin 3 → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (T : ConcatTuple Q) (c : α)
    (h : ¬ ∃ q ∈ (T 0).image (fun q => (A 0).step q c), (A 0).accept q = true) :
    (concatSubsetDFA (by omega : 0 < 3) A).step T c 1 =
      (T 1).image (fun q => (A 1).step q c) := by
  rw [concatStep_1, epsPropagate_apply_succ A _ (by omega : 0 + 1 < 3), epsPropagate_apply_zero]
  split_ifs with hif
  · exact absurd hif h
  · rfl

private lemma concatStep_2_of_pos {Q : Fin 3 → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (T : ConcatTuple Q) (c : α)
    (h : ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step T c 1, (A 1).accept q = true) :
    (concatSubsetDFA (by omega : 0 < 3) A).step T c 2 =
      insert (A 2).start ((T 2).image (fun q => (A 2).step q c)) := by
  rw [concatStep_2, epsPropagate_apply_succ A _ (by omega : 1 + 1 < 3)]
  split_ifs with hif
  · rfl
  · exact absurd h hif

private lemma concatStep_2_of_neg {Q : Fin 3 → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (T : ConcatTuple Q) (c : α)
    (h : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step T c 1, (A 1).accept q = true) :
    (concatSubsetDFA (by omega : 0 < 3) A).step T c 2 =
      (T 2).image (fun q => (A 2).step q c) := by
  rw [concatStep_2, epsPropagate_apply_succ A _ (by omega : 1 + 1 < 3)]
  split_ifs with hif
  · exact absurd hif h
  · rfl

private lemma concatInit_1_eq {Q : Fin 3 → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (hacc0 : (A 0).accept (A 0).start = false) :
    (concatInitTuple (by omega : 0 < 3) A) 1 = ∅ := by
  unfold concatInitTuple
  rw [fin3_1_eq, epsPropagate_apply_succ A _ (by omega : 0 + 1 < 3), epsPropagate_apply_zero]
  have h0_eq : (⟨0, Nat.lt_of_succ_lt (by omega : 0 + 1 < 3)⟩ : Fin 3) = ⟨0, by omega⟩ := rfl
  have h1_ne : (⟨0 + 1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by decide
  rw [dite_eq_left_of_eq_true (eq_true h0_eq), dite_eq_right_of_eq_false (eq_false h1_ne)]
  split_ifs with hif
  · exfalso
    rcases hif with ⟨q, hq, ha⟩
    rw [Finset.mem_singleton] at hq
    have ha' : (A 0).accept (A 0).start = true := hq ▸ ha
    rw [hacc0] at ha'
    exact Bool.false_ne_true ha'
  · rfl

private lemma concatInit_2_eq {Q : Fin 3 → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (h1 : (concatInitTuple (by omega : 0 < 3) A) 1 = ∅) :
    (concatInitTuple (by omega : 0 < 3) A) 2 = ∅ := by
  have h1' : (concatInitTuple (by omega : 0 < 3) A) ⟨1, Nat.one_lt_succ_succ 1⟩ = ∅ := h1
  unfold concatInitTuple at h1' ⊢
  rw [fin3_2_eq, epsPropagate_apply_succ A _ (by omega : 1 + 1 < 3)]
  have h2_ne : (⟨1 + 1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by decide
  rw [h1', dite_eq_right_of_eq_false (eq_false h2_ne)]
  split_ifs with hif
  · exfalso
    rcases hif with ⟨_, hm, _⟩
    exact Finset.notMem_empty _ hm
  · rfl

private lemma mkTuple3_valid {Q : Fin 3 → Type} {α : Type}
    (A : (i : Fin 3) → RS59DFA (Q i) α)
    {S₀ : Finset (Q 0)} {S₁ : Finset (Q 1)} {S₂ : Finset (Q 2)}
    (h0_card : S₀.card = 1)
    (h1_empty : S₀ = ∅ → S₁ = ∅)
    (h2_empty : S₁ = ∅ → S₂ = ∅)
    (h0_acc : ∀ q ∈ S₀, (A 0).accept q = true → (A 1).start ∈ S₁)
    (h1_acc : ∀ q ∈ S₁, (A 1).accept q = true → (A 2).start ∈ S₂) :
    IsValidTuple (by omega : 0 < 3) A (mkTuple3 S₀ S₁ S₂) :=
  { head_card := h0_card
    empty_next := fun {i} hi => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact h1_empty
      · exact h2_empty
    accept_next := fun {i} hi h => by
      rcases h with ⟨q, hq, ha⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact h0_acc q hq ha
      · exact h1_acc q hq ha }

private theorem k3_both_surj_q2_false {Q : Fin 3 → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α)
    (hf0 : ∃ f₀ : Q 0, (A 0).start ≠ f₀ ∧ ∀ q, (A 0).accept q = decide (q = f₀))
    (hf2 : ∃ f₂ : Q 2, (A 2).accept f₂ = true)
    (hsurj : ∀ c : α, Function.Surjective (fun q : Q 2 => (A 2).step q c))
    (hdist : ∀ T₁ T₂ : ConcatTuple Q,
      IsValidTuple (by omega : 0 < 3) A T₁ → IsValidTuple (by omega : 0 < 3) A T₂ → T₁ ≠ T₂ →
      ∃ z : List α,
        (concatSubsetDFA (by omega : 0 < 3) A).accept
          ((concatSubsetDFA (by omega : 0 < 3) A).evalFrom T₁ z) ≠
        (concatSubsetDFA (by omega : 0 < 3) A).accept
          ((concatSubsetDFA (by omega : 0 < 3) A).evalFrom T₂ z)) :
    False := by
  obtain ⟨f₀, hne0, hacc0⟩ := hf0
  obtain ⟨f₂, hf2_acc⟩ := hf2
  let M := concatSubsetDFA (by omega : 0 < 3) A
  let T₁ : ConcatTuple Q := mkTuple3 {(A 0).start} {(A 1).start} Finset.univ
  let T₂ : ConcatTuple Q := mkTuple3 {f₀} {(A 1).start} Finset.univ
  have hV₁ : IsValidTuple (by omega : 0 < 3) A T₁ :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun q hq ha => by
        rw [Finset.mem_singleton] at hq
        have ha' : (A 0).accept (A 0).start = true := hq ▸ ha
        rw [hacc0, decide_eq_true_eq] at ha'
        exact absurd ha' hne0)
      (fun _ _ _ => Finset.mem_univ _)
  have hV₂ : IsValidTuple (by omega : 0 < 3) A T₂ :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun _ _ _ => Finset.mem_singleton_self _)
      (fun _ _ _ => Finset.mem_univ _)
  have hneT : T₁ ≠ T₂ := by
    intro h
    have h0 : T₁ 0 = T₂ 0 := congrFun h 0
    simp only [T₁, T₂, mkTuple3_0, Finset.singleton_inj] at h0
    exact hne0 h0
  have huniv : ∀ (T : ConcatTuple Q) (z : List α), T 2 = Finset.univ → (M.evalFrom T z) 2 = Finset.univ := by
    intro T z hT2
    induction z generalizing T with
    | nil => exact hT2
    | cons c z ih =>
      apply ih
      rw [concatStep_2, epsPropagate_apply_succ A _ (by omega : 1 + 1 < 3)]
      have himg : (T ⟨1 + 1, by omega⟩).image (fun q => (A ⟨1 + 1, by omega⟩).step q c) = Finset.univ := by
        change (T 2).image (fun q => (A 2).step q c) = Finset.univ
        rw [hT2]
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact iff_true_intro (hsurj c y)
      split_ifs
      · exact Finset.eq_univ_iff_forall.mpr (fun q => Finset.mem_insert_of_mem (by rw [himg]; exact Finset.mem_univ q))
      · exact himg
  obtain ⟨z, hz⟩ := hdist T₁ T₂ hV₁ hV₂ hneT
  apply hz
  have hz1 := huniv T₁ z (by simp [T₁])
  have hz2 := huniv T₂ z (by simp [T₂])
  have ha1 : M.accept (M.evalFrom T₁ z) = true := by
    simp only [M, concatSubsetDFA, decide_eq_true_eq]
    exact ⟨f₂, by change f₂ ∈ (M.evalFrom T₁ z) 2; rw [hz1]; exact Finset.mem_univ f₂, hf2_acc⟩
  have ha2 : M.accept (M.evalFrom T₂ z) = true := by
    simp only [M, concatSubsetDFA, decide_eq_true_eq]
    exact ⟨f₂, by change f₂ ∈ (M.evalFrom T₂ z) 2; rw [hz2]; exact Finset.mem_univ f₂, hf2_acc⟩
  rw [ha1, ha2]

private theorem k3_both_surj_q1_false {Q : Fin 3 → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α)
    (hf0 : ∃ f₀ : Q 0, (A 0).start ≠ f₀ ∧ ∀ q, (A 0).accept q = decide (q = f₀))
    (hsurj : ∀ c : α, Function.Surjective (fun q : Q 1 => (A 1).step q c))
    (hdist : ∀ T₁ T₂ : ConcatTuple Q,
      IsValidTuple (by omega : 0 < 3) A T₁ → IsValidTuple (by omega : 0 < 3) A T₂ → T₁ ≠ T₂ →
      ∃ z : List α,
        (concatSubsetDFA (by omega : 0 < 3) A).accept
          ((concatSubsetDFA (by omega : 0 < 3) A).evalFrom T₁ z) ≠
        (concatSubsetDFA (by omega : 0 < 3) A).accept
          ((concatSubsetDFA (by omega : 0 < 3) A).evalFrom T₂ z)) :
    False := by
  obtain ⟨f₀, hne0, _⟩ := hf0
  let M := concatSubsetDFA (by omega : 0 < 3) A
  let T₁ : ConcatTuple Q := mkTuple3 {(A 0).start} Finset.univ Finset.univ
  let T₂ : ConcatTuple Q := mkTuple3 {f₀} Finset.univ Finset.univ
  have hV₁ : IsValidTuple (by omega : 0 < 3) A T₁ :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (univ_ne_empty_of_DFA (A 1)))
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ => Finset.mem_univ _)
  have hV₂ : IsValidTuple (by omega : 0 < 3) A T₂ :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (univ_ne_empty_of_DFA (A 1)))
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ => Finset.mem_univ _)
  have hneT : T₁ ≠ T₂ := by
    intro h
    have h0 : T₁ 0 = T₂ 0 := congrFun h 0
    simp only [T₁, T₂, mkTuple3_0, Finset.singleton_inj] at h0
    exact hne0 h0
  have hstep1 : ∀ (T : ConcatTuple Q) (c : α), T 1 = Finset.univ → (M.step T c) 1 = Finset.univ := by
    intro T c hT1
    rw [concatStep_1, epsPropagate_apply_succ A _ (by omega : 0 + 1 < 3)]
    have himg : (T 1).image (fun q => (A 1).step q c) = Finset.univ := by
      rw [hT1]; ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact iff_true_intro (hsurj c y)
    split_ifs
    · have hq' : ∀ q : Q 1, q ∈ (T 1).image (fun q => (A 1).step q c) := by
        intro q; rw [himg]; exact Finset.mem_univ q
      exact Finset.eq_univ_iff_forall.mpr (fun q => Finset.mem_insert_of_mem (hq' q))
    · exact himg
  have heq : ∀ (z : List α) (S₁ S₂ : ConcatTuple Q),
      S₁ 1 = Finset.univ → S₂ 1 = Finset.univ → S₁ 2 = S₂ 2 →
      (M.evalFrom S₁ z) 2 = (M.evalFrom S₂ z) 2 := by
    intro z
    induction z with
    | nil => intro S₁ S₂ _ _ h2; exact h2
    | cons c z ih =>
      intro S₁ S₂ h11 h21 h2
      apply ih (M.step S₁ c) (M.step S₂ c) (hstep1 S₁ c h11) (hstep1 S₂ c h21)
      have h1' := hstep1 S₁ c h11
      have h2' := hstep1 S₂ c h21
      rw [concatStep_2, epsPropagate_apply_succ A _ (by omega : 1 + 1 < 3)]
      rw [concatStep_2, epsPropagate_apply_succ A _ (by omega : 1 + 1 < 3)]
      have hl1 : epsPropagate A (fun i => (S₁ i).image (fun q => (A i).step q c)) ⟨1, by omega⟩ =
          Finset.univ := h1'
      have hl2 : epsPropagate A (fun i => (S₂ i).image (fun q => (A i).step q c)) ⟨1, by omega⟩ =
          Finset.univ := h2'
      rw [hl1, hl2]
      have himg : (S₁ ⟨1 + 1, by omega⟩).image (fun q => (A ⟨1 + 1, by omega⟩).step q c) =
          (S₂ ⟨1 + 1, by omega⟩).image (fun q => (A ⟨1 + 1, by omega⟩).step q c) := by
        change (S₁ 2).image (fun q => (A 2).step q c) = (S₂ 2).image (fun q => (A 2).step q c)
        rw [h2]
      rw [himg]
  obtain ⟨z, hz⟩ := hdist T₁ T₂ hV₁ hV₂ hneT
  apply hz
  have h2z := heq z T₁ T₂ (by simp [T₁]) (by simp [T₂]) (by simp [T₁, T₂])
  change decide (∃ q ∈ (M.evalFrom T₁ z) 2, (A 2).accept q = true) =
    decide (∃ q ∈ (M.evalFrom T₂ z) 2, (A 2).accept q = true)
  rw [h2z]

private theorem k3_both_nonsurj_q1_false {Q : Fin 3 → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (_hn1 : 2 ≤ Fintype.card (Q 1))
    (hf0 : ∃ f₀ : Q 0, (A 0).start ≠ f₀ ∧ ∀ q, (A 0).accept q = decide (q = f₀))
    (hnonsurj : ∀ c : α, ¬ Function.Surjective (fun q : Q 1 => (A 1).step q c))
    (hreach : ∀ T : ConcatTuple Q, IsValidTuple (by omega : 0 < 3) A T →
      ∃ w : List α, (concatSubsetDFA (by omega : 0 < 3) A).eval w = T) :
    False := by
  obtain ⟨f₀, hne0, hacc0⟩ := hf0
  let T : ConcatTuple Q := mkTuple3 {(A 0).start} Finset.univ {(A 2).start}
  have hV : IsValidTuple (by omega : 0 < 3) A T :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (univ_ne_empty_of_DFA (A 1)))
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ => Finset.mem_singleton_self _)
  obtain ⟨w, hw⟩ := hreach T hV
  cases hw_rev : w.reverse with
  | nil =>
    have hw0 : w = [] := by simpa using congrArg List.reverse hw_rev
    rw [hw0] at hw
    have h1 := congrFun hw 1
    change (concatInitTuple (by omega : 0 < 3) A) 1 = Finset.univ at h1
    have hinit1 : (concatInitTuple (by omega : 0 < 3) A) 1 = ∅ :=
      concatInit_1_eq A (by rw [hacc0, decide_eq_false_iff_not]; exact hne0)
    rw [hinit1] at h1
    exact univ_ne_empty_of_DFA (A 1) h1.symm
  | cons c u =>
    have hw' : w = u.reverse ++ [c] := by
      have := congrArg List.reverse hw_rev; simpa using this
    rw [hw'] at hw
    let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u.reverse
    have hstep : (concatSubsetDFA (by omega : 0 < 3) A).step R c = T := by
      rwa [RS59DFA.eval, rs59_evalFrom_append] at hw
    have h0 := congrFun hstep 0
    have h1 := congrFun hstep 1
    have h0_eq : (R 0).image (fun q => (A 0).step q c) = {(A 0).start} := by
      rw [concatStep_0_eq] at h0
      exact h0
    have h1_eq : (concatSubsetDFA (by omega : 0 < 3) A).step R c 1 = Finset.univ := h1
    have hnoacc0 : ¬ ∃ q ∈ (R 0).image (fun q => (A 0).step q c), (A 0).accept q = true := by
      rw [h0_eq]
      rintro ⟨q, hq, ha⟩
      rw [Finset.mem_singleton] at hq
      rw [hq, hacc0, decide_eq_true_eq] at ha
      exact hne0 ha
    rw [concatStep_1_of_neg A R c hnoacc0] at h1_eq
    obtain ⟨y, hy⟩ : ∃ y : Q 1, ∀ q : Q 1, (A 1).step q c ≠ y := by
      have hn := hnonsurj c; unfold Function.Surjective at hn; push Not at hn; exact hn
    have hy_mem : y ∈ Finset.univ := Finset.mem_univ y
    rw [← h1_eq, Finset.mem_image] at hy_mem
    obtain ⟨q, _, hqy⟩ := hy_mem
    exact hy q hqy

private theorem k3_both_nonsurj_q2_false {Q : Fin 3 → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α) (_hn1 : 2 ≤ Fintype.card (Q 1)) (_hn2 : 2 ≤ Fintype.card (Q 2))
    (hf0 : ∃ f₀ : Q 0, (A 0).start ≠ f₀ ∧ ∀ q, (A 0).accept q = decide (q = f₀))
    (hf1 : ∃ f₁ : Q 1, (A 1).start ≠ f₁ ∧ ∀ q, (A 1).accept q = decide (q = f₁))
    (hnonsurj : ∀ c : α, ¬ Function.Surjective (fun q : Q 2 => (A 2).step q c))
    (hreach : ∀ T : ConcatTuple Q, IsValidTuple (by omega : 0 < 3) A T →
      ∃ w : List α, (concatSubsetDFA (by omega : 0 < 3) A).eval w = T) :
    False := by
  obtain ⟨f₀, hne0, hacc0⟩ := hf0
  obtain ⟨f₁, hne1, hacc1⟩ := hf1
  let T : ConcatTuple Q := mkTuple3 {(A 0).start} {(A 1).start} Finset.univ
  have hV : IsValidTuple (by omega : 0 < 3) A T :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun q hq ha => by
        rw [Finset.mem_singleton] at hq
        have ha' : (A 0).accept (A 0).start = true := hq ▸ ha
        rw [hacc0, decide_eq_true_eq] at ha'
        exact absurd ha' hne0)
      (fun _ _ _ => Finset.mem_univ _)
  obtain ⟨w, hw⟩ := hreach T hV
  cases hw_rev : w.reverse with
  | nil =>
    have hw0 : w = [] := by simpa using congrArg List.reverse hw_rev
    rw [hw0] at hw
    have h1 := congrFun hw 1
    change (concatInitTuple (by omega : 0 < 3) A) 1 = {(A 1).start} at h1
    have hinit1 : (concatInitTuple (by omega : 0 < 3) A) 1 = ∅ :=
      concatInit_1_eq A (by rw [hacc0, decide_eq_false_iff_not]; exact hne0)
    rw [hinit1] at h1
    exact Finset.singleton_ne_empty (A 1).start h1.symm
  | cons c u =>
    have hw' : w = u.reverse ++ [c] := by
      have := congrArg List.reverse hw_rev; simpa using this
    rw [hw'] at hw
    let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u.reverse
    have hstep : (concatSubsetDFA (by omega : 0 < 3) A).step R c = T := by
      rwa [RS59DFA.eval, rs59_evalFrom_append] at hw
    have h1 := congrFun hstep 1
    have h2 := congrFun hstep 2
    have h1_eq : (concatSubsetDFA (by omega : 0 < 3) A).step R c 1 = {(A 1).start} := h1
    have h2_eq : (concatSubsetDFA (by omega : 0 < 3) A).step R c 2 = Finset.univ := h2
    have hnoacc1 : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R c 1,
        (A 1).accept q = true := by
      rw [h1_eq]
      rintro ⟨q, hq, ha⟩
      rw [Finset.mem_singleton] at hq
      rw [hq, hacc1, decide_eq_true_eq] at ha
      exact hne1 ha
    rw [concatStep_2_of_neg A R c hnoacc1] at h2_eq
    obtain ⟨y, hy⟩ : ∃ y : Q 2, ∀ q : Q 2, (A 2).step q c ≠ y := by
      have hn := hnonsurj c; unfold Function.Surjective at hn; push Not at hn; exact hn
    have hy_mem : y ∈ Finset.univ := Finset.mem_univ y
    rw [← h2_eq, Finset.mem_image] at hy_mem
    obtain ⟨q, _, hqy⟩ := hy_mem
    exact hy q hqy

private theorem k3_wlog_case2_false {Q : Fin 3 → Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) Bool) (a b : Bool) (hab : a ≠ b)
    (hf0 : ∃ f₀ : Q 0, (A 0).start ≠ f₀ ∧ ∀ q, (A 0).accept q = decide (q = f₀))
    (hf1 : ∃ f₁ : Q 1, (A 1).start ≠ f₁ ∧ ∀ q, (A 1).accept q = decide (q = f₁))
    (_hacc_start : ∀ i : Fin 3, i.val + 1 < 3 → (A i).accept (A i).start = false)
    (ha1 : ¬ Function.Surjective (fun q : Q 1 => (A 1).step q a))
    (hb1 : Function.Surjective (fun q : Q 1 => (A 1).step q b))
    (hb2 : ¬ Function.Surjective (fun q : Q 2 => (A 2).step q b))
    (hreach : ∀ T : ConcatTuple Q, IsValidTuple (by omega : 0 < 3) A T →
      ∃ w : List Bool, (concatSubsetDFA (by omega : 0 < 3) A).eval w = T) :
    False := by
  obtain ⟨f₀, hne0, hacc0⟩ := hf0
  obtain ⟨f₁, hne1, hacc1⟩ := hf1
  have hb1_inj : Function.Injective (fun q : Q 1 => (A 1).step q b) :=
    (Finite.injective_iff_surjective).mpr hb1
  have hpre_b_only : ∀ (S₂ : Finset (Q 2)) (T : ConcatTuple Q),
      T = mkTuple3 {(A 0).start} Finset.univ S₂ →
      IsValidTuple (by omega : 0 < 3) A T →
      ∃ R : ConcatTuple Q, IsValidTuple (by omega : 0 < 3) A R ∧
        (concatSubsetDFA (by omega : 0 < 3) A).step R b = T ∧
        R 1 = Finset.univ ∧ (A 2).start ∈ R 2 := by
    intro S₂ T hTeq hV
    obtain ⟨w, hw⟩ := hreach T hV
    cases hw_rev : w.reverse with
    | nil =>
      have hw0 : w = [] := by simpa using congrArg List.reverse hw_rev
      rw [hw0] at hw
      have h1 := congrFun hw 1
      change (concatInitTuple (by omega : 0 < 3) A) 1 = T 1 at h1
      rw [hTeq] at h1
      have hinit1 : (concatInitTuple (by omega : 0 < 3) A) 1 = ∅ :=
        concatInit_1_eq A (by rw [hacc0, decide_eq_false_iff_not]; exact hne0)
      rw [hinit1] at h1
      exact absurd h1.symm (univ_ne_empty_of_DFA (A 1))
    | cons c u =>
      have hw' : w = u.reverse ++ [c] := by
        have := congrArg List.reverse hw_rev; simpa using this
      rw [hw'] at hw
      let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u.reverse
      have hVR : IsValidTuple (by omega : 0 < 3) A R :=
        concatSubsetDFA_eval_valid (by omega : 0 < 3) A u.reverse
      have hstep : (concatSubsetDFA (by omega : 0 < 3) A).step R c = T := by
        rwa [RS59DFA.eval, rs59_evalFrom_append] at hw
      have h0 : (concatSubsetDFA (by omega : 0 < 3) A).step R c 0 = {(A 0).start} := by
        rw [hstep, hTeq]; rfl
      have h1 : (concatSubsetDFA (by omega : 0 < 3) A).step R c 1 = Finset.univ := by
        rw [hstep, hTeq]; rfl
      have h0_eps : (R 0).image (fun q => (A 0).step q c) = {(A 0).start} := by
        rw [concatStep_0_eq] at h0
        exact h0
      have hnoacc0 : ¬ ∃ q ∈ (R 0).image (fun q => (A 0).step q c),
          (A 0).accept q = true := by
        rw [h0_eps]; rintro ⟨q, hq, ha⟩; rw [Finset.mem_singleton] at hq
        rw [hq, hacc0, decide_eq_true_eq] at ha; exact hne0 ha
      rw [concatStep_1_of_neg A R c hnoacc0] at h1
      have hcb : c = b := by
        by_contra hcb'
        have hca : c = a := bool_eq_of_ne_ne hab hcb'
        rw [hca] at h1
        obtain ⟨y, hy⟩ : ∃ y : Q 1, ∀ q : Q 1, (A 1).step q a ≠ y := by
          unfold Function.Surjective at ha1; push Not at ha1; exact ha1
        have hy_mem : y ∈ Finset.univ := Finset.mem_univ y
        rw [← h1, Finset.mem_image] at hy_mem
        obtain ⟨q, _, hqy⟩ := hy_mem
        exact hy q hqy
      subst c
      have hR1 : R 1 = Finset.univ := by
        ext q
        simp only [Finset.mem_univ, iff_true]
        have hq : (A 1).step q b ∈ Finset.univ := Finset.mem_univ _
        rw [← h1, Finset.mem_image] at hq
        obtain ⟨r, hr, hreq⟩ := hq
        rw [hb1_inj hreq] at hr
        exact hr
      have hs2 : (A 2).start ∈ R 2 :=
        hVR.accept_next (by omega : 1 + 1 < 3)
          ⟨f₁, by change f₁ ∈ R 1; rw [hR1]; exact Finset.mem_univ f₁,
            by change (A 1).accept f₁ = true; rw [hacc1, decide_eq_true_eq]⟩
      exact ⟨R, hVR, hstep, hR1, hs2⟩
  -- 1) T₁ = ({s₀}, univ, {s₂}) gives (A 2).step (A 2).start b = (A 2).start
  let T₁ : ConcatTuple Q := mkTuple3 {(A 0).start} Finset.univ {(A 2).start}
  have hV₁ : IsValidTuple (by omega : 0 < 3) A T₁ :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (univ_ne_empty_of_DFA (A 1)))
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ => Finset.mem_singleton_self _)
  obtain ⟨R₁, _, hstep₁, hR₁1, hs₂₁⟩ := hpre_b_only {(A 2).start} T₁ rfl hV₁
  have h2_₁ : (concatSubsetDFA (by omega : 0 < 3) A).step R₁ b 2 = {(A 2).start} := by
    rw [hstep₁]; rfl
  have hR₁_b2_mem : (A 2).step (A 2).start b ∈ ((R₁ 2).image (fun q => (A 2).step q b)) :=
    Finset.mem_image_of_mem _ hs₂₁
  have hb2_fix : (A 2).step (A 2).start b = (A 2).start := by
    by_cases hacc1' : ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R₁ b 1,
        (A 1).accept q = true
    · rw [concatStep_2_of_pos A R₁ b hacc1'] at h2_₁
      have hm : (A 2).step (A 2).start b ∈ ({(A 2).start} : Finset (Q 2)) := by
        rw [← h2_₁]; exact Finset.mem_insert_of_mem hR₁_b2_mem
      exact Finset.mem_singleton.mp hm
    · rw [concatStep_2_of_neg A R₁ b hacc1'] at h2_₁
      have hm : (A 2).step (A 2).start b ∈ ({(A 2).start} : Finset (Q 2)) := by
        rw [← h2_₁]; exact hR₁_b2_mem
      exact Finset.mem_singleton.mp hm
  -- 2) T₂ = ({s₀}, univ, univ) forces s₂ ∉ im(δ₂ · b), contradicting hb2_fix!
  let T₂ : ConcatTuple Q := mkTuple3 {(A 0).start} Finset.univ Finset.univ
  have hV₂ : IsValidTuple (by omega : 0 < 3) A T₂ :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (univ_ne_empty_of_DFA (A 1)))
      (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ => Finset.mem_univ _)
  obtain ⟨R₂, _, hstep₂, hR₂1, hs₂₂⟩ := hpre_b_only Finset.univ T₂ rfl hV₂
  have h2_₂ : (concatSubsetDFA (by omega : 0 < 3) A).step R₂ b 2 = Finset.univ := by
    rw [hstep₂]; rfl
  have h1' : (concatSubsetDFA (by omega : 0 < 3) A).step R₂ b 1 = Finset.univ := congrFun hstep₂ 1
  have hacc1_trig : ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R₂ b 1,
      (A 1).accept q = true := by
    rw [h1']; exact ⟨f₁, Finset.mem_univ f₁, by rw [hacc1, decide_eq_true_eq]⟩
  rw [concatStep_2_of_pos A R₂ b hacc1_trig] at h2_₂
  obtain ⟨y, hy⟩ : ∃ y : Q 2, ∀ q : Q 2, (A 2).step q b ≠ y := by
    unfold Function.Surjective at hb2; push Not at hb2; exact hb2
  have hys2 : y = (A 2).start := by
    have hy_mem : y ∈ insert (A 2).start ((R₂ 2).image (fun q => (A 2).step q b)) := by
      rw [h2_₂]; exact Finset.mem_univ y
    rcases Finset.mem_insert.mp hy_mem with rfl | himg
    · rfl
    · obtain ⟨q, _, hqy⟩ := Finset.mem_image.mp himg
      exact False.elim (hy q hqy)
  rw [hys2] at hy
  exact hy (A 2).start hb2_fix

private theorem k3_wlog_case1_false {Q : Fin 3 → Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) Bool)
    (_hn0 : 2 ≤ Fintype.card (Q 0)) (_hn1 : 2 ≤ Fintype.card (Q 1)) (hn2 : 2 ≤ Fintype.card (Q 2))
    (a b : Bool) (hab : a ≠ b)
    (hf0 : ∃ f₀ : Q 0, (A 0).start ≠ f₀ ∧ ∀ q, (A 0).accept q = decide (q = f₀))
    (hf1 : ∃ f₁ : Q 1, (A 1).start ≠ f₁ ∧ ∀ q, (A 1).accept q = decide (q = f₁))
    (ha1 : ¬ Function.Surjective (fun q : Q 1 => (A 1).step q a))
    (hb1 : Function.Surjective (fun q : Q 1 => (A 1).step q b))
    (ha2 : ¬ Function.Surjective (fun q : Q 2 => (A 2).step q a))
    (hb2 : Function.Surjective (fun q : Q 2 => (A 2).step q b))
    (hreach : ∀ T : ConcatTuple Q, IsValidTuple (by omega : 0 < 3) A T →
      ∃ w : List Bool, (concatSubsetDFA (by omega : 0 < 3) A).eval w = T) :
    False := by
  obtain ⟨f₀, hne0, hacc0⟩ := hf0
  obtain ⟨f₁, hne1, hacc1⟩ := hf1
  have hb1_inj : Function.Injective (fun q : Q 1 => (A 1).step q b) :=
    (Finite.injective_iff_surjective).mpr hb1
  have hb2_inj : Function.Injective (fun q : Q 2 => (A 2).step q b) :=
    (Finite.injective_iff_surjective).mpr hb2
  have hinit1 : (concatInitTuple (by omega : 0 < 3) A) 1 = ∅ :=
    concatInit_1_eq A (by rw [hacc0, decide_eq_false_iff_not]; exact hne0)
  -- 1. b₀ must be surjective on Q₀
  have hb0 : Function.Surjective (fun q : Q 0 => (A 0).step q b) := by
    by_contra hns0
    unfold Function.Surjective at hns0; push Not at hns0
    obtain ⟨q₀, hq₀⟩ := hns0
    by_cases hqf : q₀ = f₀
    · subst q₀
      let T : ConcatTuple Q := mkTuple3 {f₀} {(A 1).start} Finset.univ
      have hV : IsValidTuple (by omega : 0 < 3) A T :=
        mkTuple3_valid A (by simp)
          (fun h => absurd h (Finset.singleton_ne_empty _))
          (fun h => absurd h (Finset.singleton_ne_empty _))
          (fun _ _ _ => Finset.mem_singleton_self _)
          (fun _ _ _ => Finset.mem_univ _)
      obtain ⟨w, hw⟩ := hreach T hV
      cases hw_rev : w.reverse with
      | nil =>
        have hw0 : w = [] := by simpa using congrArg List.reverse hw_rev
        rw [hw0] at hw
        have h1 := congrFun hw 1
        change (concatInitTuple (by omega : 0 < 3) A) 1 = {(A 1).start} at h1
        rw [hinit1] at h1; exact Finset.singleton_ne_empty (A 1).start h1.symm
      | cons c u =>
        have hw' : w = u.reverse ++ [c] := by have := congrArg List.reverse hw_rev; simpa using this
        rw [hw'] at hw
        let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u.reverse
        have hstep : (concatSubsetDFA (by omega : 0 < 3) A).step R c = T := by
          rwa [RS59DFA.eval, rs59_evalFrom_append] at hw
        have h0 := congrFun hstep 0
        have hcb : c ≠ b := by
          intro hce
          have hVR := concatSubsetDFA_eval_valid (by omega : 0 < 3) A u.reverse
          obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hVR.head_card
          change R 0 = {p₀} at hp₀
          rw [hce, concatStep_0_eq, hp₀, Finset.image_singleton] at h0
          change ({(A 0).step p₀ b} : Finset (Q 0)) = {f₀} at h0
          exact hq₀ p₀ (Finset.singleton_injective h0)
        have hca : c = a := bool_eq_of_ne_ne hab hcb
        rw [hca] at hstep
        have h1 : (concatSubsetDFA (by omega : 0 < 3) A).step R a 1 = {(A 1).start} := congrFun hstep 1
        have hno1 : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R a 1,
            (A 1).accept q = true := by
          rw [h1]; rintro ⟨q, hq, ha⟩; rw [Finset.mem_singleton] at hq
          rw [hq, hacc1, decide_eq_true_eq] at ha; exact hne1 ha
        have h2 : (concatSubsetDFA (by omega : 0 < 3) A).step R a 2 = Finset.univ := congrFun hstep 2
        rw [concatStep_2_of_neg A R a hno1] at h2
        obtain ⟨y, hy⟩ : ∃ y : Q 2, ∀ q : Q 2, (A 2).step q a ≠ y := by
          unfold Function.Surjective at ha2; push Not at ha2; exact ha2
        have hy_mem : y ∈ Finset.univ := Finset.mem_univ y
        rw [← h2, Finset.mem_image] at hy_mem
        obtain ⟨q, _, hqy⟩ := hy_mem
        exact hy q hqy
    · let T : ConcatTuple Q := mkTuple3 {q₀} Finset.univ {(A 2).start}
      have hV : IsValidTuple (by omega : 0 < 3) A T :=
        mkTuple3_valid A (by simp)
          (fun h => absurd h (Finset.singleton_ne_empty _))
          (fun h => absurd h (univ_ne_empty_of_DFA (A 1)))
          (fun _ _ _ => Finset.mem_univ _)
          (fun _ _ _ => Finset.mem_singleton_self _)
      obtain ⟨w, hw⟩ := hreach T hV
      cases hw_rev : w.reverse with
      | nil =>
        have hw0 : w = [] := by simpa using congrArg List.reverse hw_rev
        rw [hw0] at hw
        have h1 := congrFun hw 1
        change (concatInitTuple (by omega : 0 < 3) A) 1 = Finset.univ at h1
        rw [hinit1] at h1; exact univ_ne_empty_of_DFA (A 1) h1.symm
      | cons c u =>
        have hw' : w = u.reverse ++ [c] := by have := congrArg List.reverse hw_rev; simpa using this
        rw [hw'] at hw
        let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u.reverse
        have hstep : (concatSubsetDFA (by omega : 0 < 3) A).step R c = T := by
          rwa [RS59DFA.eval, rs59_evalFrom_append] at hw
        have h0 := congrFun hstep 0
        have hcb : c ≠ b := by
          intro hce
          have hVR := concatSubsetDFA_eval_valid (by omega : 0 < 3) A u.reverse
          obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hVR.head_card
          change R 0 = {p₀} at hp₀
          rw [hce, concatStep_0_eq, hp₀, Finset.image_singleton] at h0
          change ({(A 0).step p₀ b} : Finset (Q 0)) = {q₀} at h0
          exact hq₀ p₀ (Finset.singleton_injective h0)
        have hca : c = a := bool_eq_of_ne_ne hab hcb
        subst c
        have h1 : (concatSubsetDFA (by omega : 0 < 3) A).step R a 1 = Finset.univ := congrFun hstep 1
        have h0e : (R 0).image (fun q => (A 0).step q a) = {q₀} := by
          rw [concatStep_0_eq] at h0
          exact h0
        have hno0 : ¬ ∃ q ∈ (R 0).image (fun q => (A 0).step q a),
            (A 0).accept q = true := by
          rw [h0e]; rintro ⟨q, hq, ha⟩; rw [Finset.mem_singleton] at hq
          rw [hq, hacc0, decide_eq_true_eq] at ha; exact hqf ha
        rw [concatStep_1_of_neg A R a hno0] at h1
        obtain ⟨y, hy⟩ : ∃ y : Q 1, ∀ q : Q 1, (A 1).step q a ≠ y := by
          unfold Function.Surjective at ha1; push Not at ha1; exact ha1
        have hy_mem : y ∈ Finset.univ := Finset.mem_univ y
        rw [← h1, Finset.mem_image] at hy_mem
        obtain ⟨q, _, hqy⟩ := hy_mem
        exact hy q hqy
  have hb0_inj : Function.Injective (fun q : Q 0 => (A 0).step q b) :=
    (Finite.injective_iff_surjective).mpr hb0
  -- 2. b₂(s₂) = s₂ from ({s₀}, univ, {s₂})
  have hb2_fix : (A 2).step (A 2).start b = (A 2).start := by
    let T₁ : ConcatTuple Q := mkTuple3 {(A 0).start} Finset.univ {(A 2).start}
    have hV₁ : IsValidTuple (by omega : 0 < 3) A T₁ :=
      mkTuple3_valid A (by simp)
        (fun h => absurd h (Finset.singleton_ne_empty _))
        (fun h => absurd h (univ_ne_empty_of_DFA (A 1)))
        (fun _ _ _ => Finset.mem_univ _)
        (fun _ _ _ => Finset.mem_singleton_self _)
    obtain ⟨w, hw⟩ := hreach T₁ hV₁
    cases hw_rev : w.reverse with
    | nil =>
      have hw0 : w = [] := by simpa using congrArg List.reverse hw_rev
      rw [hw0] at hw
      have h1 := congrFun hw 1
      change (concatInitTuple (by omega : 0 < 3) A) 1 = Finset.univ at h1
      rw [hinit1] at h1; exact False.elim (univ_ne_empty_of_DFA (A 1) h1.symm)
    | cons c u =>
      have hw' : w = u.reverse ++ [c] := by have := congrArg List.reverse hw_rev; simpa using this
      rw [hw'] at hw
      let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u.reverse
      have hVR := concatSubsetDFA_eval_valid (by omega : 0 < 3) A u.reverse
      have hstep : (concatSubsetDFA (by omega : 0 < 3) A).step R c = T₁ := by
        rwa [RS59DFA.eval, rs59_evalFrom_append] at hw
      have h0e : (R 0).image (fun q => (A 0).step q c) = {(A 0).start} := by
        have h0' := congrFun hstep 0
        rw [concatStep_0_eq] at h0'
        exact h0'
      have hno0 : ¬ ∃ q ∈ (R 0).image (fun q => (A 0).step q c),
          (A 0).accept q = true := by
        rw [h0e]; rintro ⟨q, hq, ha⟩; rw [Finset.mem_singleton] at hq
        rw [hq, hacc0, decide_eq_true_eq] at ha; exact hne0 ha
      have h1 : (concatSubsetDFA (by omega : 0 < 3) A).step R c 1 = Finset.univ := congrFun hstep 1
      rw [concatStep_1_of_neg A R c hno0] at h1
      have hcb : c = b := by
        by_contra hcb'
        have hca : c = a := bool_eq_of_ne_ne hab hcb'
        rw [hca] at h1
        obtain ⟨y, hy⟩ : ∃ y : Q 1, ∀ q : Q 1, (A 1).step q a ≠ y := by
          unfold Function.Surjective at ha1; push Not at ha1; exact ha1
        have hy_mem : y ∈ Finset.univ := Finset.mem_univ y
        rw [← h1, Finset.mem_image] at hy_mem
        obtain ⟨q, _, hqy⟩ := hy_mem
        exact hy q hqy
      rw [hcb] at hstep h1
      have hR1 : R 1 = Finset.univ := by
        ext q; simp only [Finset.mem_univ, iff_true]
        have hq : (A 1).step q b ∈ Finset.univ := Finset.mem_univ _
        rw [← h1, Finset.mem_image] at hq
        obtain ⟨r, hr, hreq⟩ := hq; rw [hb1_inj hreq] at hr; exact hr
      have hs2 : (A 2).start ∈ R 2 :=
        hVR.accept_next (by omega : 1 + 1 < 3)
          ⟨f₁, by change f₁ ∈ R 1; rw [hR1]; exact Finset.mem_univ f₁,
            by change (A 1).accept f₁ = true; rw [hacc1, decide_eq_true_eq]⟩
      have h2 : (concatSubsetDFA (by omega : 0 < 3) A).step R b 2 = {(A 2).start} := congrFun hstep 2
      have hmem : (A 2).step (A 2).start b ∈ ((R 2).image (fun q => (A 2).step q b)) :=
        Finset.mem_image_of_mem _ hs2
      by_cases hacc1' : ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R b 1,
          (A 1).accept q = true
      · rw [concatStep_2_of_pos A R b hacc1'] at h2
        exact Finset.mem_singleton.mp (by rw [← h2]; exact Finset.mem_insert_of_mem hmem)
      · rw [concatStep_2_of_neg A R b hacc1'] at h2
        exact Finset.mem_singleton.mp (by rw [← h2]; exact hmem)
  -- 3. s₂ ∉ im(δ₂ · a) via invariant (T 2 \ {s₂}).card ≤ n₂ - 2
  have ha2_misses_s2 : ∀ q : Q 2, (A 2).step q a ≠ (A 2).start := by
    by_contra hhit
    push Not at hhit
    obtain ⟨y, hy⟩ : ∃ y : Q 2, ∀ q : Q 2, (A 2).step q a ≠ y := by
      unfold Function.Surjective at ha2; push Not at ha2; exact ha2
    have hys2 : y ≠ (A 2).start := by
      intro hy_eq; obtain ⟨q, hq⟩ := hhit; rw [← hy_eq] at hq; exact hy q hq
    have hinv : ∀ w : List Bool,
        (((concatSubsetDFA (by omega : 0 < 3) A).eval w 2).erase (A 2).start).card ≤ Fintype.card (Q 2) - 2 := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        have hi2 : (concatInitTuple (by omega : 0 < 3) A) 2 = ∅ :=
          concatInit_2_eq A hinit1
        change ((concatInitTuple (by omega : 0 < 3) A 2).erase (A 2).start).card ≤ _
        rw [hi2]; simp
      | append_singleton u c ih =>
        let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u
        have hstep_eq : (concatSubsetDFA (by omega : 0 < 3) A).eval (u ++ [c]) 2 =
            (concatSubsetDFA (by omega : 0 < 3) A).step R c 2 := by
          change ((concatSubsetDFA (by omega : 0 < 3) A).evalFrom _ (u ++ [c])) 2 = _
          rw [rs59_evalFrom_append]
          rfl
        rw [hstep_eq]
        have hcab : c = a ∨ c = b := bool_eq_or_eq a b c hab
        rcases hcab with hca | hcb
        · rw [hca]
          have hsub_img : (R 2).image (fun q => (A 2).step q a) ⊆
              (Finset.univ : Finset (Q 2)).erase y := by
            intro z hz
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ z⟩
            intro hzy
            obtain ⟨q, _, hqy⟩ := Finset.mem_image.mp hz
            exact hy q (hqy.trans hzy)
          have hsub : ((concatSubsetDFA (by omega : 0 < 3) A).step R a 2).erase (A 2).start ⊆
              ((Finset.univ : Finset (Q 2)).erase (A 2).start).erase y := by
            by_cases haccR1 : ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R a 1,
                (A 1).accept q = true
            · rw [concatStep_2_of_pos A R a haccR1]
              intro z hz
              rw [Finset.mem_erase] at hz ⊢
              refine ⟨?_, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ z⟩⟩
              intro hzy
              rcases Finset.mem_insert.mp hz.2 with rfl | himg
              · exact hys2 hzy.symm
              · exact (Finset.mem_erase.mp (hsub_img himg)).1 hzy
            · rw [concatStep_2_of_neg A R a haccR1]
              intro z hz
              rw [Finset.mem_erase] at hz ⊢
              exact ⟨(Finset.mem_erase.mp (hsub_img hz.2)).1, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ z⟩⟩
          have hcard_le := Finset.card_le_card hsub
          have h1c : ((Finset.univ : Finset (Q 2)).erase (A 2).start).card = Fintype.card (Q 2) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          have h2c : (((Finset.univ : Finset (Q 2)).erase (A 2).start).erase y).card = Fintype.card (Q 2) - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hys2, Finset.mem_univ y⟩), h1c]; omega
          omega
        · rw [hcb]
          have heq_img : ((concatSubsetDFA (by omega : 0 < 3) A).step R b 2).erase (A 2).start =
              ((R 2).erase (A 2).start).image (fun q => (A 2).step q b) := by
            ext z
            rw [Finset.mem_erase, Finset.mem_image]
            constructor
            · rintro ⟨hzs, hzmem⟩
              have himg : z ∈ (R 2).image (fun q => (A 2).step q b) := by
                by_cases haccR1 : ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R b 1,
                    (A 1).accept q = true
                · rw [concatStep_2_of_pos A R b haccR1] at hzmem
                  rcases Finset.mem_insert.mp hzmem with rfl | hm; exact absurd rfl hzs; exact hm
                · rw [concatStep_2_of_neg A R b haccR1] at hzmem
                  exact hzmem
              obtain ⟨q, hqR, hqz⟩ := Finset.mem_image.mp himg
              refine ⟨q, Finset.mem_erase.mpr ⟨?_, hqR⟩, hqz⟩
              intro hqs; rw [hqs, hb2_fix] at hqz; exact hzs hqz.symm
            · rintro ⟨q, hqer, hqz⟩
              rw [Finset.mem_erase] at hqer
              refine ⟨?_, ?_⟩
              · intro hzs; rw [← hqz, ← hb2_fix] at hzs; exact hqer.1 (hb2_inj hzs)
              · have hm : z ∈ (R 2).image (fun q => (A 2).step q b) :=
                  Finset.mem_image.mpr ⟨q, hqer.2, hqz⟩
                by_cases haccR1 : ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R b 1,
                    (A 1).accept q = true
                · rw [concatStep_2_of_pos A R b haccR1]; exact Finset.mem_insert_of_mem hm
                · rw [concatStep_2_of_neg A R b haccR1]; exact hm
          rw [heq_img, Finset.card_image_of_injective _ hb2_inj]
          exact ih
    let Tu : ConcatTuple Q := mkTuple3 {(A 0).start} {(A 1).start} Finset.univ
    have hVu : IsValidTuple (by omega : 0 < 3) A Tu :=
      mkTuple3_valid A (by simp)
        (fun h => absurd h (Finset.singleton_ne_empty _))
        (fun h => absurd h (Finset.singleton_ne_empty _))
        (fun q hq ha => by
          rw [Finset.mem_singleton] at hq
          have ha' : (A 0).accept (A 0).start = true := hq ▸ ha
          rw [hacc0, decide_eq_true_eq] at ha'
          exact absurd ha' hne0)
        (fun _ _ _ => Finset.mem_univ _)
    obtain ⟨w, hw⟩ := hreach Tu hVu
    have hbig := hinv w
    rw [hw] at hbig
    have hTu2 : ((Tu 2).erase (A 2).start).card = Fintype.card (Q 2) - 1 := by
      change ((Finset.univ : Finset (Q 2)).erase (A 2).start).card = _
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [hTu2] at hbig
    omega
  -- 4. Prove b₁(s₁) = s₁ from ({b₀(f₀)}, {s₁}, {s₂})
  have hb1_fix : (A 1).step (A 1).start b = (A 1).start := by
    let Tb : ConcatTuple Q := mkTuple3 {(A 0).step f₀ b} {(A 1).start} {(A 2).start}
    have hVb : IsValidTuple (by omega : 0 < 3) A Tb :=
      mkTuple3_valid A (by simp)
        (fun h => absurd h (Finset.singleton_ne_empty _))
        (fun h => absurd h (Finset.singleton_ne_empty _))
        (fun _ _ _ => Finset.mem_singleton_self _)
        (fun q hq ha => by
          rw [Finset.mem_singleton] at hq
          have ha' : (A 1).accept (A 1).start = true := hq ▸ ha
          rw [hacc1, decide_eq_true_eq] at ha'
          exact absurd ha' hne1)
    obtain ⟨w, hw⟩ := hreach Tb hVb
    cases hw_rev : w.reverse with
    | nil =>
      have hw0 : w = [] := by simpa using congrArg List.reverse hw_rev
      rw [hw0] at hw
      have h1 := congrFun hw 1
      change (concatInitTuple (by omega : 0 < 3) A) 1 = {(A 1).start} at h1
      rw [hinit1] at h1; exact False.elim (Finset.singleton_ne_empty (A 1).start h1.symm)
    | cons c u =>
      have hw' : w = u.reverse ++ [c] := by have := congrArg List.reverse hw_rev; simpa using this
      rw [hw'] at hw
      let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u.reverse
      have hVR := concatSubsetDFA_eval_valid (by omega : 0 < 3) A u.reverse
      have hstep : (concatSubsetDFA (by omega : 0 < 3) A).step R c = Tb := by
        rwa [RS59DFA.eval, rs59_evalFrom_append] at hw
      have hcb : c = b := by
        by_contra hcb'
        have hca : c = a := bool_eq_of_ne_ne hab hcb'
        rw [hca] at hstep
        have h1 : (concatSubsetDFA (by omega : 0 < 3) A).step R a 1 = {(A 1).start} := congrFun hstep 1
        have hno1 : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R a 1,
            (A 1).accept q = true := by
          rw [h1]; rintro ⟨q, hq, ha⟩; rw [Finset.mem_singleton] at hq
          rw [hq, hacc1, decide_eq_true_eq] at ha; exact hne1 ha
        have h2 : (concatSubsetDFA (by omega : 0 < 3) A).step R a 2 = {(A 2).start} := congrFun hstep 2
        rw [concatStep_2_of_neg A R a hno1] at h2
        have hm : (A 2).start ∈ (R 2).image (fun q => (A 2).step q a) := by
          rw [h2]; exact Finset.mem_singleton_self _
        obtain ⟨q, _, hqs⟩ := Finset.mem_image.mp hm
        exact ha2_misses_s2 q hqs
      rw [hcb] at hstep
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hVR.head_card
      change R 0 = {p₀} at hp₀
      have h0 := congrFun hstep 0
      rw [concatStep_0_eq, hp₀, Finset.image_singleton] at h0
      change ({(A 0).step p₀ b} : Finset (Q 0)) = {(A 0).step f₀ b} at h0
      have hp0f : p₀ = f₀ := hb0_inj (Finset.singleton_injective h0)
      have hs1R : (A 1).start ∈ R 1 :=
        hVR.accept_next (by omega : 0 + 1 < 3)
          ⟨f₀, by change f₀ ∈ R 0; rw [hp₀, hp0f]; exact Finset.mem_singleton_self _,
            by change (A 0).accept f₀ = true; rw [hacc0, decide_eq_true_eq]⟩
      have h1 : (concatSubsetDFA (by omega : 0 < 3) A).step R b 1 = {(A 1).start} := by
        rw [hstep]; rfl
      rw [concatStep_1, epsPropagate_apply_succ A _ (by omega : 0 + 1 < 3)] at h1
      have hmem : (A 1).step (A 1).start b ∈ (R 1).image (fun q => (A 1).step q b) :=
        Finset.mem_image_of_mem _ hs1R
      have hmem' : (A 1).step (A 1).start b ∈ ({(A 1).start} : Finset (Q 1)) := by
        split_ifs at h1
        · rw [← h1]; exact Finset.mem_insert_of_mem hmem
        · rw [← h1]; exact hmem
      exact Finset.mem_singleton.mp hmem'
  -- 5. Invariant: for every reachable T, T 1 ≠ {s₁} ∨ s₂ ∉ T 2
  have hUinv : ∀ w : List Bool,
      (concatSubsetDFA (by omega : 0 < 3) A).eval w 1 ≠ {(A 1).start} ∨
      (A 2).start ∉ (concatSubsetDFA (by omega : 0 < 3) A).eval w 2 := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      left
      change (concatInitTuple (by omega : 0 < 3) A) 1 ≠ {(A 1).start}
      rw [hinit1]; exact (Finset.singleton_ne_empty (A 1).start).symm
    | append_singleton u c ih =>
      let R := (concatSubsetDFA (by omega : 0 < 3) A).eval u
      have hVR := concatSubsetDFA_eval_valid (by omega : 0 < 3) A u
      have hstep1 : (concatSubsetDFA (by omega : 0 < 3) A).eval (u ++ [c]) 1 =
          (concatSubsetDFA (by omega : 0 < 3) A).step R c 1 := by
        change ((concatSubsetDFA (by omega : 0 < 3) A).evalFrom _ (u ++ [c])) 1 = _
        rw [rs59_evalFrom_append]
        rfl
      have hstep2 : (concatSubsetDFA (by omega : 0 < 3) A).eval (u ++ [c]) 2 =
          (concatSubsetDFA (by omega : 0 < 3) A).step R c 2 := by
        change ((concatSubsetDFA (by omega : 0 < 3) A).evalFrom _ (u ++ [c])) 2 = _
        rw [rs59_evalFrom_append]
        rfl
      by_cases h1 : (concatSubsetDFA (by omega : 0 < 3) A).step R c 1 = {(A 1).start}
      · right
        rw [hstep2]
        have hno1 : ¬ ∃ q ∈ (concatSubsetDFA (by omega : 0 < 3) A).step R c 1,
            (A 1).accept q = true := by
          rw [h1]; rintro ⟨q, hq, ha⟩; rw [Finset.mem_singleton] at hq
          rw [hq, hacc1, decide_eq_true_eq] at ha; exact hne1 ha
        rw [concatStep_2_of_neg A R c hno1]
        simp only [Finset.mem_image, not_exists, not_and]
        intro q hq hqc
        have hcab : c = a ∨ c = b := bool_eq_or_eq a b c hab
        rcases hcab with hca | hcb
        · exact ha2_misses_s2 q (hca ▸ hqc)
        · have hqs2 : q = (A 2).start := hb2_inj ((hcb ▸ hqc).trans hb2_fix.symm)
          subst q
          have hR1ne : R 1 ≠ ∅ := by
            intro hRe
            have hR2e : R 2 = ∅ := hVR.empty_next (by omega : 1 + 1 < 3) hRe
            rw [hR2e] at hq; exact Finset.notMem_empty _ hq
          have hR1eq : R 1 = {(A 1).start} := by
            ext r; constructor
            · intro hr
              have hrb : (A 1).step r b ∈ (R 1).image (fun x => (A 1).step x b) :=
                Finset.mem_image_of_mem _ hr
              rw [hcb, concatStep_1,
                epsPropagate_apply_succ A _ (by omega : 0 + 1 < 3)] at h1
              have hmem : (A 1).step r b ∈ ({(A 1).start} : Finset (Q 1)) := by
                split_ifs at h1
                · rw [← h1]; exact Finset.mem_insert_of_mem hrb
                · rw [← h1]; exact hrb
              rw [Finset.mem_singleton]
              exact hb1_inj (Finset.mem_singleton.mp hmem |>.trans hb1_fix.symm)
            · intro hr
              rw [Finset.mem_singleton.mp hr]
              obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR1ne
              have hrb : (A 1).step r₀ b ∈ (R 1).image (fun x => (A 1).step x b) :=
                Finset.mem_image_of_mem _ hr₀
              rw [hcb, concatStep_1,
                epsPropagate_apply_succ A _ (by omega : 0 + 1 < 3)] at h1
              have hmem : (A 1).step r₀ b ∈ ({(A 1).start} : Finset (Q 1)) := by
                split_ifs at h1
                · rw [← h1]; exact Finset.mem_insert_of_mem hrb
                · rw [← h1]; exact hrb
              have hr0s : r₀ = (A 1).start := hb1_inj (Finset.mem_singleton.mp hmem |>.trans hb1_fix.symm)
              rw [← hr0s]; exact hr₀
          rcases ih with hneR1 | hns2R2
          · exact hneR1 hR1eq
          · exact hns2R2 hq
      · left; rw [hstep1]; exact h1
  let Tf : ConcatTuple Q := mkTuple3 {(A 0).start} {(A 1).start} {(A 2).start}
  have hVf : IsValidTuple (by omega : 0 < 3) A Tf :=
    mkTuple3_valid A (by simp)
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun h => absurd h (Finset.singleton_ne_empty _))
      (fun q hq ha => by
        rw [Finset.mem_singleton] at hq
        have ha' : (A 0).accept (A 0).start = true := hq ▸ ha
        rw [hacc0, decide_eq_true_eq] at ha'
        exact absurd ha' hne0)
      (fun q hq ha => by
        rw [Finset.mem_singleton] at hq
        have ha' : (A 1).accept (A 1).start = true := hq ▸ ha
        rw [hacc1, decide_eq_true_eq] at ha'
        exact absurd ha' hne1)
  obtain ⟨w, hw⟩ := hreach Tf hVf
  rcases hUinv w with hne1 | hns2
  · apply hne1; rw [hw]; rfl
  · apply hns2; rw [hw]; exact Finset.mem_singleton_self _

/-- **Theorem 19 (`thm:binary_impossibility`):** Over the binary alphabet `Bool`, no triple of
DFAs `(A₀, A₁, A₂)` of sizes `n₀, n₁, n₂ ≥ 2` can achieve state complexity `#τ₃(n₀, n₁, n₂)`
for three-fold concatenation `L(A₀) L(A₁) L(A₂)`; every minimal recognizing DFA has strictly
fewer than `#τ₃(n₀, n₁, n₂)` states. -/
theorem thm19_k3_binary_strictly_below_tau {Q : Fin 3 → Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) Bool)
    (hn2 : ∀ i : Fin 3, 2 ≤ Fintype.card (Q i)) :
    ∃ (Q' : Type) (_ : Fintype Q') (D : DFA Bool Q'),
      D.accepts = kConcat (fun i => rs59Lang (A i)) ∧
      dfaSize D < tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) := by
  classical
  by_contra hopt_neg
  push Not at hopt_neg
  have hopt : ∀ (Q' : Type) [Fintype Q'] (D : DFA Bool Q'),
      D.accepts = kConcat (fun i => rs59Lang (A i)) →
      tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) ≤ dfaSize D :=
    fun Q' _ D hD => hopt_neg Q' ‹_› D hD
  have hshape := k3_optimal_accept_shape A hn2 hopt
  obtain ⟨hf0, hf1, hf2⟩ := hshape
  obtain ⟨f₀, hne0, hacc0⟩ := hf0
  obtain ⟨f₁, hne1, hacc1⟩ := hf1
  have hacc_start : ∀ i : Fin 3, i.val + 1 < 3 → (A i).accept (A i).start = false := by
    intro i hi
    rcases fin3_lt2 i hi with rfl | rfl
    · rw [hacc0, decide_eq_false_iff_not]; exact hne0
    · rw [hacc1, decide_eq_false_iff_not]; exact hne1
  have hcard : Fintype.card { S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S } =
      tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) := by
    have hsf : ∀ i : Fin 3, ∃ f : Q i, (A i).accept f = true := by
      intro i
      rcases i with ⟨iv, hi'⟩
      rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2) with rfl | rfl | rfl
      · exact ⟨f₀, by change (A 0).accept f₀ = true; rw [hacc0, decide_eq_true_eq]⟩
      · exact ⟨f₁, by change (A 1).accept f₁ = true; rw [hacc1, decide_eq_true_eq]⟩
      · exact hf2
    have hle := thm6_general_valid_card_le_tauBound (by omega : 2 ≤ 3) A hn2 hsf
    obtain ⟨D, hD_acc, hD_sz⟩ := prop4_valid_state_upper_bound (by omega : 0 < 3) A
    have hlangD : D.accepts = kConcat (fun i => rs59Lang (A i)) := hD_acc
    have hge := hopt _ D hlangD
    rw [hD_sz] at hge
    omega
  obtain ⟨hreach, hdist⟩ := concat_optimal_valid_reach_and_dist (by omega : 2 ≤ 3) A hacc_start hcard hopt
  by_cases hs2 : ∀ c : Bool, Function.Surjective (fun q : Q 2 => (A 2).step q c)
  · exact k3_both_surj_q2_false A ⟨f₀, hne0, hacc0⟩ hf2 hs2 hdist
  · by_cases hs1 : ∀ c : Bool, Function.Surjective (fun q : Q 1 => (A 1).step q c)
    · exact k3_both_surj_q1_false A ⟨f₀, hne0, hacc0⟩ hs1 hdist
    · by_cases hns1 : ∀ c : Bool, ¬ Function.Surjective (fun q : Q 1 => (A 1).step q c)
      · exact k3_both_nonsurj_q1_false A (hn2 1) ⟨f₀, hne0, hacc0⟩ hns1 hreach
      · by_cases hns2 : ∀ c : Bool, ¬ Function.Surjective (fun q : Q 2 => (A 2).step q c)
        · exact k3_both_nonsurj_q2_false A (hn2 1) (hn2 2) ⟨f₀, hne0, hacc0⟩ ⟨f₁, hne1, hacc1⟩ hns2 hreach
        · -- Now exactly one letter a is non-surjective on Q₁ (and b = !a is surjective on Q₁)
          push Not at hs1 hns1 hs2 hns2
          obtain ⟨a, ha1⟩ := hs1
          let b := !a
          have hab : a ≠ b := by cases a <;> decide
          have hb1 : Function.Surjective (fun q : Q 1 => (A 1).step q b) := by
            obtain ⟨c, hc⟩ := hns1
            have hcb : c = b := by
              by_contra h
              have hca : c = a := bool_eq_of_ne_ne hab h
              exact ha1 (hca ▸ hc)
            exact hcb ▸ hc
          by_cases ha2_surj : Function.Surjective (fun q : Q 2 => (A 2).step q a)
          · -- a is surjective on Q₂, so b must be non-surjective on Q₂ (Case 2)
            obtain ⟨c, hc⟩ := hs2
            have hcb : c = b := by
              by_contra h
              have hca : c = a := bool_eq_of_ne_ne hab h
              exact hc (hca ▸ ha2_surj)
            exact k3_wlog_case2_false A a b hab ⟨f₀, hne0, hacc0⟩ ⟨f₁, hne1, hacc1⟩ hacc_start ha1 hb1
              (hcb ▸ hc) hreach
          · -- a is non-surjective on Q₂, so b must be surjective on Q₂ (Case 1)
            obtain ⟨c, hc⟩ := hns2
            have hcb : c = b := by
              by_contra h
              have hca : c = a := bool_eq_of_ne_ne hab h
              exact ha2_surj (hca ▸ hc)
            exact k3_wlog_case1_false A (hn2 0) (hn2 1) (hn2 2) a b hab
              ⟨f₀, hne0, hacc0⟩ ⟨f₁, hne1, hacc1⟩ ha1 hb1 ha2_surj (hcb ▸ hc) hreach

/-- **Theorem 19 (Non-tightness corollary):** Over `Bool`, no triple of DFAs of sizes
`n₀, n₁, n₂ ≥ 2` has every recognizing DFA of size at least `#τ₃(n₀, n₁, n₂)`. -/
theorem thm19_k3_binary_not_tight {Q : Fin 3 → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) Bool) (hn2 : ∀ i : Fin 3, 2 ≤ Fintype.card (Q i)) :
    ¬ ∀ (Q' : Type) [Fintype Q'] (D : DFA Bool Q'),
      D.accepts = kConcat (fun i => rs59Lang (A i)) →
      tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) ≤ dfaSize D := by
  intro hopt
  obtain ⟨Q', _, D, hD, hlt⟩ := thm19_k3_binary_strictly_below_tau A hn2
  have hle := hopt Q' D hD
  omega

/-! ## Section 4: Binary & Ternary Lower Bounds (`Example 22`, `Theorem 23`, `Figure 15`, `Theorem 24`) -/

/-- **Theorem 23 (`ℕ` Form):** For `2 ≤ k`, `2 ≤ n 0`, and `2 ≤ n i` (`0 < i`), every binary DFA `D`
recognizing the `k`-fold concatenation of `pipeWitnessDFA` satisfies
`(n 0 - 1) + 2 ^ ((∑_{i=1}^{k-1} nᵢ) - (2 * k - 2)) ≤ dfaSize D`. -/
theorem thm23_binary_lower_bound_nat {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA Bool Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (pipeWitnessDFA hk n hn0 hnTail i))) :
    (n ⟨0, by omega⟩ - 1) + 2 ^ ((∑ j : Fin (k - 1), n ⟨j.val + 1, by omega⟩) - (2 * k - 2)) ≤ dfaSize D := by
  have hlb := pipeWitness_myhill_nerode_lb hk n hn0 hnTail D hD; rw [← pipeTailSum_eq_sub hk n hnTail]
  have h1 : n ⟨0, by omega⟩ - 1 ≤ (n ⟨0, by omega⟩ - 1) * 2 ^ pipeTailSum hk n :=
    Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have h2 : (n ⟨0, by omega⟩ - 1) * 2 ^ pipeTailSum hk n + 2 ^ pipeTailSum hk n =
      n ⟨0, by omega⟩ * 2 ^ pipeTailSum hk n := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- **Theorem 23 (`ℚ` Form — Exact `1 / 2^{2k - 2}`):** Rational form of Theorem 23 with exact
denominator `2^{2k - 2}` (contrasting Figure 15's `2^{2k - 1}` caption typo). -/
theorem thm23_binary_lower_bound_rat {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA Bool Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (pipeWitnessDFA hk n hn0 hnTail i))) :
    ((n ⟨0, by omega⟩ - 1 : ℕ) : ℚ) +
      (1 / (2 : ℚ) ^ (2 * k - 2)) * (2 : ℚ) ^ (∑ j : Fin (k - 1), n ⟨j.val + 1, by omega⟩) ≤
      (dfaSize D : ℚ) := by
  have hnat := thm23_binary_lower_bound_nat hk n hn0 hnTail D hD; rw [← pipeTailSum_eq_sub hk n hnTail] at hnat
  rw [← pipeTailSum_add_eq hk n hnTail, pow_add, one_div, mul_comm ((2 : ℚ) ^ pipeTailSum hk n),
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by decide)), one_mul]
  have hq : (((n ⟨0, by omega⟩ - 1) + 2 ^ pipeTailSum hk n : ℕ) : ℚ) ≤ (dfaSize D : ℚ) := Nat.cast_le.mpr hnat
  simpa [Nat.cast_add, Nat.cast_pow] using hq

/-- **Example 22 (`k = 3` Binary Lower Bound):** Specialization of Theorem 23 to `k = 3`, giving
`(n 0 - 1) + 2 ^ (n 1 + n 2 - 4) ≤ dfaSize D` and the exact `1 / 2^4` rational bound. -/
theorem ex22_k3_binary_lower_bound (n : Fin 3 → ℕ) (hn0 : 2 ≤ n 0) (hn1 : 2 ≤ n 1) (hn2 : 2 ≤ n 2)
    {Q' : Type} [Fintype Q'] (D : DFA Bool Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (pipeWitnessDFA (by omega : 2 ≤ 3) n hn0 (fun j hj => by
        rcases j with ⟨jv, hjv⟩; dsimp at hj
        rcases (by omega : jv = 1 ∨ jv = 2) with rfl | rfl <;> assumption) i))) :
    (n 0 - 1) + 2 ^ (n 1 + n 2 - 4) ≤ dfaSize D ∧
    ((n 0 - 1 : ℕ) : ℚ) + (1 / (2 : ℚ) ^ 4) * (2 : ℚ) ^ (n 1 + n 2) ≤ (dfaSize D : ℚ) := by
  have htail : ∀ j : Fin 3, 0 < j.val → 2 ≤ n j := fun j hj => by
    rcases j with ⟨jv, hjv⟩; dsimp at hj
    rcases (by omega : jv = 1 ∨ jv = 2) with rfl | rfl <;> assumption
  have hsum : (∑ j : Fin (3 - 1), n ⟨j.val + 1, by omega⟩) = n 1 + n 2 := Fin.sum_univ_two _
  exact ⟨by simpa [hsum] using thm23_binary_lower_bound_nat (by omega : 2 ≤ 3) n hn0 htail D hD,
    by simpa [hsum] using thm23_binary_lower_bound_rat (by omega : 2 ≤ 3) n hn0 htail D hD⟩

/-- **Figure 15 Caption Typo Witness:** At `k = 3`, `(n₀, n₁, n₂) = (3, 4, 3)`, Figure 15's printed
`1 / 2^{2k - 1}` formula evaluates to `6`, strictly below Theorem 23's exact `1 / 2^{2k - 2}`
bound `10` (`6 < 10`), and every binary DFA for `pipeWitnessDFA` at `(3, 4, 3)` has `10 ≤ dfaSize D`. -/
theorem fig15_caption_typo_witness :
    let n : Fin 3 → ℕ := fun i => match i.val with | 0 => 3 | 1 => 4 | _ => 3
    let fig15Val : ℚ := ((n 0 - 1 : ℕ) : ℚ) + (1 / (2 : ℚ) ^ (2 * 3 - 1)) * (2 : ℚ) ^ (n 1 + n 2)
    let thm23Val : ℚ := ((n 0 - 1 : ℕ) : ℚ) + (1 / (2 : ℚ) ^ (2 * 3 - 2)) * (2 : ℚ) ^ (n 1 + n 2)
    fig15Val = 6 ∧ thm23Val = 10 ∧ fig15Val < thm23Val ∧
    (∀ (Q' : Type) [Fintype Q'] (D : DFA Bool Q'),
      D.accepts = kConcat (fun i => rs59Lang (pipeWitnessDFA (by omega : 2 ≤ 3) n (by decide) (fun j hj => by
          rcases j with ⟨jv, hjv⟩; dsimp at hj
          rcases (by omega : jv = 1 ∨ jv = 2) with rfl | rfl <;> (simp [n])) i)) →
      10 ≤ dfaSize D) := by
  have h6 : (((3 - 1 : ℕ) : ℚ) + (1 / (2 : ℚ) ^ (2 * 3 - 1)) * (2 : ℚ) ^ (4 + 3)) = 6 := by
    change (2 : ℚ) + (1 / (2 : ℚ) ^ 5) * (2 : ℚ) ^ 7 = 6; ring
  have h10 : (((3 - 1 : ℕ) : ℚ) + (1 / (2 : ℚ) ^ (2 * 3 - 2)) * (2 : ℚ) ^ (4 + 3)) = 10 := by
    change (2 : ℚ) + (1 / (2 : ℚ) ^ 4) * (2 : ℚ) ^ 7 = 10; ring
  have hlt : (2 : ℚ) + (1 / (2 : ℚ) ^ 5) * (2 : ℚ) ^ 7 < (2 : ℚ) + (1 / (2 : ℚ) ^ 4) * (2 : ℚ) ^ 7 := by linarith
  refine ⟨h6, h10, hlt, fun Q' _ D hD => ?_⟩
  exact (ex22_k3_binary_lower_bound (fun i => match i.val with | 0 => 3 | 1 => 4 | _ => 3)
    (by decide) (by decide) (by decide) D hD).1

/-- **Theorem 24 (`ℕ` Form — Ternary Lower Bound):** For `2 ≤ k`, `2 ≤ n 0`, and `2 ≤ n i` (`0 < i`),
every ternary (`Fin 3`) DFA `D` recognizing `kConcat (pipeWitnessFin3DFA)` satisfies
`n 0 * 2 ^ ((∑_{i=1}^{k-1} nᵢ) - (2 * k - 2)) ≤ dfaSize D`. -/
theorem thm24_ternary_lower_bound_nat {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA (Fin 3) Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (pipeWitnessFin3DFA hk n hn0 hnTail i))) :
    n ⟨0, by omega⟩ * 2 ^ ((∑ j : Fin (k - 1), n ⟨j.val + 1, by omega⟩) - (2 * k - 2)) ≤ dfaSize D := by
  rw [← pipeTailSum_eq_sub hk n hnTail]; exact pipeWitnessFin3_myhill_nerode_lb hk n hn0 hnTail D hD

/-- **Theorem 24 (`ℚ` Form — Exact `1 / 2^{2k - 2}`):** Rational form of Theorem 24 giving
`(1 / (2 : ℚ) ^ (2 * k - 2)) * (n 0 : ℚ) * (2 : ℚ) ^ (∑_{i=1}^{k-1} nᵢ) ≤ (dfaSize D : ℚ)`. -/
theorem thm24_ternary_lower_bound_rat {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA (Fin 3) Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (pipeWitnessFin3DFA hk n hn0 hnTail i))) :
    (1 / (2 : ℚ) ^ (2 * k - 2)) * (n ⟨0, by omega⟩ : ℚ) *
        (2 : ℚ) ^ (∑ j : Fin (k - 1), n ⟨j.val + 1, by omega⟩) ≤ (dfaSize D : ℚ) := by
  have hnat := pipeWitnessFin3_myhill_nerode_lb hk n hn0 hnTail D hD
  rw [← pipeTailSum_add_eq hk n hnTail, pow_add, one_div]
  have hcancel : ((2 : ℚ) ^ (2 * k - 2))⁻¹ * (n ⟨0, by omega⟩ : ℚ) *
      ((2 : ℚ) ^ pipeTailSum hk n * (2 : ℚ) ^ (2 * k - 2)) =
      (n ⟨0, by omega⟩ : ℚ) * (2 : ℚ) ^ pipeTailSum hk n := by
    have hne : (2 : ℚ) ^ (2 * k - 2) ≠ 0 := pow_ne_zero _ (by decide)
    calc ((2 : ℚ) ^ (2 * k - 2))⁻¹ * (n ⟨0, by omega⟩ : ℚ) * ((2 : ℚ) ^ pipeTailSum hk n * (2 : ℚ) ^ (2 * k - 2))
        = (((2 : ℚ) ^ (2 * k - 2))⁻¹ * (2 : ℚ) ^ (2 * k - 2)) *
            ((n ⟨0, by omega⟩ : ℚ) * (2 : ℚ) ^ pipeTailSum hk n) := by ring
      _ = (n ⟨0, by omega⟩ : ℚ) * (2 : ℚ) ^ pipeTailSum hk n := by rw [inv_mul_cancel₀ hne, one_mul]
  rw [hcancel]
  have hq : ((n ⟨0, by omega⟩ * 2 ^ pipeTailSum hk n : ℕ) : ℚ) ≤ (dfaSize D : ℚ) := Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul, Nat.cast_pow] using hq

end PNP.JJ25TernaryOptimalityAndBinaryLBTheorem

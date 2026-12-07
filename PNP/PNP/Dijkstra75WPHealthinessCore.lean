/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Dijkstra75GuardedCommandCore

/-!
# Dijkstra (1975) Five Healthiness Laws, `wp`/`wlp` Pairing, and Sharpness Counterexamples

This module establishes the algebraic foundation of Dijkstra's weakest-precondition calculus
(*Guarded commands, nondeterminacy and formal derivation of programs*, Communications of the ACM
18(8):453–457, August 1975, `doi:10.1145/360933.360975`, §2; extended in *A Discipline of
Programming*, 1976):

## Main Theorems

1. **Flagship Theorem 1 — Dijkstra's Five Healthiness Laws (`dijkstra75_five_healthiness_laws`):**
   Proved unconditionally for every `GCL` command `S : Cmd`:
   - **Law 1 (`wp_excluded_miracle`, Law of the Excluded Miracle / Strictness):**
     `wp S (fun _ => False) = (fun _ => False)`.
   - **Law 2 (`wp_monotonic`, Monotonicity):**
     `(∀ σ, P σ → Q σ) → ∀ σ, wp S P σ → wp S Q σ`.
   - **Law 3 (`wp_conjunctive`, Conjunctivity):**
     `wp S (Pred.and P Q) = Pred.and (wp S P) (wp S Q)`.
   - **Law 4 (`wp_sub_disjunctive`, `wp_disjunctive_of_deterministic`, Sub-Disjunctivity &
     Deterministic Disjunctivity):**
     `wp S P σ ∨ wp S Q σ → wp S (Pred.or P Q) σ` for every `GCL` command, strengthening to
     exact equality `wp S (Pred.or P Q) = Pred.or (wp S P) (wp S Q)` whenever
     `IsDeterministic S`.
   - **Law 5 (`wp_continuous`, Upward `ω`-Continuity / Bounded Nondeterminism):**
     for every ascending chain `F : Nat → Pred`,
     `wp S (Pred.iSup F) = Pred.iSup (fun n => wp S (F n))`.
2. **Fixed-Point Laws & Fundamental `wp`–`wlp` Pairing (`wp_eq_term_and_wlp`):**
   - `wp (.doOd gs) Q` is the exact least fixed point of
     `X ↦ (¬BB ∧ Q) ∨ wp (.ifFi gs) X` (`wp_doOd_unfold`, `wp_doOd_least_fixpoint`).
   - `wlp` is universally conjunctive (`wlp_iInf`), and `wlp (.doOd gs) Q` is the exact greatest
     fixed point of `X ↦ (¬BB → Q) ∧ wlp (.ifFi gs) X` (`wlp_doOd_unfold`,
     `wlp_doOd_greatest_fixpoint`).
   - **Pairing Law (`wp_eq_term_and_wlp`):**
     `wp S Q σ ↔ wp S (fun _ => True) σ ∧ wlp S Q σ` for every `S`, `Q`, `σ`.
   - **Deterministic Duality (`wlp_iff_not_wp_not_of_deterministic`):**
     for deterministic commands `S`, `wlp S Q σ ↔ ¬ wp S (Pred.not Q) σ`.
3. **Sharpness Counterexamples:**
   - **Law 4 Strictness (`nondetCoin_law4_strict`):** for the 2-branch demonic command
     `if true → x := 0 ▯ true → x := 1 fi`, `wp nondetCoin (x = 0 ∨ x = 1)` is universally true
     while `wp nondetCoin (x = 0) ∨ wp nondetCoin (x = 1)` is universally false; the same command
     also witnesses failure of deterministic `wlp`/`wp` duality under nondeterminism.
   - **Law 5 Sharpness (`chooseAnyNat_violates_law5`):** the unbounded demonic choice transformer
     `wpChooseAnyNat x Q σ := ∀ n, Q (update σ x n)` satisfies Laws 1–4 yet strictly violates
     Law 5 on the ascending chain `σ x ≤ n`.

## Prior Art and Scope

Credits Edsger W. Dijkstra (1975, 1976), Hoare (1969), Back & von Wright (Refinement Calculus),
and prior `wp`/`wlp` formalizations in Isabelle/HOL, Coq, and Lean.
-/

namespace PNP.Dijkstra75

/-! ## Section 1: Finite-List Uniform-Bound Lemma -/

/-- Given a finite list `xs` and a family of predicates `P : Nat → α → Prop` monotone in `Nat`,
if every element of `xs` satisfies `∃ n, P n a`, then a single uniform `N : Nat` witnesses all
elements of `xs`. This elementary lemma is the combinatorial engine behind Law 5 (`ω`-continuity)
for finite guarded command lists. -/
theorem exists_uniform_nat_of_list {α : Type} (P : Nat → α → Prop)
    (hMono : ∀ {m n a}, m ≤ n → P m a → P n a) :
    ∀ (xs : List α), (∀ a ∈ xs, ∃ n, P n a) → ∃ N, ∀ a ∈ xs, P N a
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | x :: xs, h => by
    rcases h x (List.mem_cons_self ..) with ⟨n₀, hn₀⟩
    rcases exists_uniform_nat_of_list P hMono xs (fun a ha => h a (List.mem_cons_of_mem _ ha)) with
      ⟨n₁, hn₁⟩
    refine ⟨max n₀ n₁, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hMono (Nat.le_max_left n₀ n₁) hn₀
    · exact hMono (Nat.le_max_right n₀ n₁) (hn₁ a ha')

/-! ## Section 2: Law 1 (Excluded Miracle) and Law 2 (Monotonicity) -/

/-- Monotonicity of `wpDoIter` assuming monotonicity of each branch body. -/
theorem wpDoIter_monotonic_of {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (P Q : Pred), Pred.entails P Q → Pred.entails (wp g.2 P) (wp g.2 Q))
    {P Q : Pred} (hPQ : Pred.entails P Q) :
    ∀ k σ, wpDoIter gs P k σ → wpDoIter gs Q k σ
  | 0, σ, h => ⟨h.1, hPQ σ h.2⟩
  | k + 1, σ, h => by
    rcases h with ⟨hno, hp⟩ | ⟨hA, hB⟩
    · exact Or.inl ⟨hno, hPQ σ hp⟩
    · refine Or.inr ⟨hA, fun g hg hb => ?_⟩
      exact hBody g hg _ _ (wpDoIter_monotonic_of hBody hPQ k) σ (hB g hg hb)

/-- **Dijkstra's Law 2 (Monotonicity):** If `P` pointwise entails `Q`, then `wp S P` pointwise
entails `wp S Q` for every `GCL` command `S`. -/
theorem wp_monotonic (S : Cmd) :
    ∀ {P Q : Pred}, Pred.entails P Q → Pred.entails (wp S P) (wp S Q) := by
  induction S using Cmd.ind with
  | hSkip =>
    intro P Q hPQ σ h
    rw [wp_skip] at h ⊢
    exact hPQ σ h
  | hAbort =>
    intro P Q _ σ h
    rw [wp_abort] at h
    exact False.elim h
  | hAssign x e =>
    intro P Q hPQ σ h
    rw [wp_assign] at h ⊢
    exact hPQ _ h
  | hSeq S₁ S₂ ih₁ ih₂ =>
    intro P Q hPQ σ h
    rw [wp_seq] at h ⊢
    exact ih₁ (ih₂ hPQ) σ h
  | hIf gs ih =>
    intro P Q hPQ σ h
    rw [wp_ifFi] at h ⊢
    exact ⟨h.1, fun g hg hb => ih g hg hPQ σ (h.2 g hg hb)⟩
  | hDo gs ih =>
    intro P Q hPQ σ h
    rw [wp_doOd] at h ⊢
    rcases h with ⟨k, hk⟩
    exact ⟨k, wpDoIter_monotonic_of (fun g hg _ _ hle => ih g hg hle) hPQ k σ hk⟩

/-- Pointwise extensionality of `wp`: equivalent postconditions yield equal preconditions. -/
theorem wp_congr (S : Cmd) {P Q : Pred} (h : ∀ σ, P σ ↔ Q σ) :
    wp S P = wp S Q := by
  funext σ
  exact propext ⟨wp_monotonic S (fun s hs => (h s).mp hs) σ,
    wp_monotonic S (fun s hs => (h s).mpr hs) σ⟩

/-- Monotonicity of `wpDoIter` in the postcondition `Q`. -/
theorem wpDoIter_monotonic (gs : List (BExpr × Cmd)) {P Q : Pred} (hPQ : Pred.entails P Q) :
    ∀ k σ, wpDoIter gs P k σ → wpDoIter gs Q k σ :=
  wpDoIter_monotonic_of (fun g _ _ _ hle => wp_monotonic g.2 hle) hPQ

/-- Each iteration step of `wpDoIter` is monotone: `H_k(Q) ⊆ H_{k+1}(Q)`. -/
theorem wpDoIter_step_mono (gs : List (BExpr × Cmd)) (Q : Pred) :
    IsAscendingChain (wpDoIter gs Q) := by
  intro k
  induction k with
  | zero =>
    intro σ h
    exact Or.inl h
  | succ k ih =>
    intro σ h
    rcases h with h0 | ⟨hA, hB⟩
    · exact Or.inl h0
    · refine Or.inr ⟨hA, fun g hg hb => ?_⟩
      exact wp_monotonic g.2 ih σ (hB g hg hb)

/-- `wpDoIter` is monotone across any `m ≤ n`. -/
theorem wpDoIter_mono_le (gs : List (BExpr × Cmd)) (Q : Pred) {m n : Nat} (hmn : m ≤ n)
    {σ : State} (hm : wpDoIter gs Q m σ) : wpDoIter gs Q n σ :=
  (wpDoIter_step_mono gs Q).mono hmn hm

/-- Excluded miracle for `wpDoIter` given excluded miracle on each branch body. -/
private theorem wpDoIter_false_of {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ σ, ¬ wp g.2 Pred.false σ) :
    ∀ k σ, ¬ wpDoIter gs Pred.false k σ
  | 0, _, h => h.2
  | k + 1, σ, h => by
    rcases h with ⟨_, hf⟩ | ⟨⟨g, hg, hb⟩, hB⟩
    · exact hf
    · have hwp := hB g hg hb
      have hfalse : wp g.2 Pred.false σ :=
        wp_monotonic g.2 (fun s hs => False.elim (wpDoIter_false_of hBody k s hs)) σ hwp
      exact hBody g hg σ hfalse

/-- **Dijkstra's Law 1 (Law of the Excluded Miracle / Strictness):**
No `GCL` command can establish the impossible postcondition `False` from any initial state. -/
theorem wp_excluded_miracle_iff (S : Cmd) (σ : State) :
    wp S Pred.false σ ↔ False := by
  suffices h : ∀ s, ¬ wp S Pred.false s from ⟨h σ, False.elim⟩
  induction S using Cmd.ind with
  | hSkip => intro s hf; rw [wp_skip] at hf; exact hf
  | hAbort => intro s hf; rw [wp_abort] at hf; exact hf
  | hAssign _ _ => intro s hf; rw [wp_assign] at hf; exact hf
  | hSeq S₁ S₂ ih₁ ih₂ =>
    intro s h
    rw [wp_seq] at h
    exact ih₁ s (wp_monotonic S₁ (fun t ht => False.elim (ih₂ t ht)) s h)
  | hIf gs ih =>
    intro s h
    rw [wp_ifFi] at h
    rcases h.1 with ⟨g, hg, hb⟩
    exact ih g hg s (h.2 g hg hb)
  | hDo gs ih =>
    intro s h
    rw [wp_doOd] at h
    rcases h with ⟨k, hk⟩
    exact wpDoIter_false_of ih k s hk

/-- Functional equality form of **Dijkstra's Law 1 (Law of the Excluded Miracle)**:
`wp S (fun _ => False) = (fun _ => False)`. -/
theorem wp_excluded_miracle (S : Cmd) :
    wp S Pred.false = Pred.false := by
  funext σ
  exact propext (wp_excluded_miracle_iff S σ)

/-! ## Section 3: Law 3 (Conjunctivity) -/

/-- Conjunctivity of `wpDoIter` at identical iteration index `k`, given conjunctivity on bodies. -/
private theorem wpDoIter_conjunctive_of {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (P Q : Pred) σ,
      wp g.2 (Pred.and P Q) σ ↔ wp g.2 P σ ∧ wp g.2 Q σ)
    (P Q : Pred) :
    ∀ k σ, wpDoIter gs (Pred.and P Q) k σ ↔ wpDoIter gs P k σ ∧ wpDoIter gs Q k σ
  | 0, σ => by
    constructor
    · rintro ⟨hno, hp, hq⟩; exact ⟨⟨hno, hp⟩, ⟨hno, hq⟩⟩
    · rintro ⟨⟨hno, hp⟩, ⟨_, hq⟩⟩; exact ⟨hno, hp, hq⟩
  | k + 1, σ => by
    constructor
    · intro h
      exact ⟨wpDoIter_monotonic gs (fun _ hpq => hpq.1) (k + 1) σ h,
        wpDoIter_monotonic gs (fun _ hpq => hpq.2) (k + 1) σ h⟩
    · rintro ⟨hP, hQ⟩
      rcases hP with ⟨hno, hp⟩ | ⟨hA, hBP⟩
      · rcases hQ with ⟨_, hq⟩ | ⟨hA, _⟩
        · exact Or.inl ⟨hno, hp, hq⟩
        · exact False.elim (hno hA)
      · rcases hQ with ⟨hno, _⟩ | ⟨_, hBQ⟩
        · exact False.elim (hno hA)
        · refine Or.inr ⟨hA, fun g hg hb => ?_⟩
          have hBoth : wp g.2 (Pred.and (wpDoIter gs P k) (wpDoIter gs Q k)) σ :=
            (hBody g hg _ _ σ).mpr ⟨hBP g hg hb, hBQ g hg hb⟩
          exact wp_monotonic g.2
            (fun s hs => (wpDoIter_conjunctive_of hBody P Q k s).mpr hs) σ hBoth

/-- **Dijkstra's Law 3 (Conjunctivity), pointwise form:**
`wp S (P ∧ Q) σ ↔ wp S P σ ∧ wp S Q σ` for every `GCL` command `S`. -/
theorem wp_conjunctive_iff (S : Cmd) (P Q : Pred) (σ : State) :
    wp S (Pred.and P Q) σ ↔ wp S P σ ∧ wp S Q σ := by
  induction S using Cmd.ind generalizing P Q σ with
  | hSkip => simp [Pred.and]
  | hAbort => simp
  | hAssign _ _ => simp [Pred.and]
  | hSeq S₁ S₂ ih₁ ih₂ =>
    rw [wp_seq, wp_seq, wp_seq]
    have hEq : wp S₂ (Pred.and P Q) = Pred.and (wp S₂ P) (wp S₂ Q) := by
      funext s; exact propext (ih₂ P Q s)
    rw [hEq, ih₁]
  | hIf gs ih =>
    rw [wp_ifFi, wp_ifFi, wp_ifFi]
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨⟨hA, fun g hg hb => ((ih g hg P Q σ).mp (hB g hg hb)).1⟩,
        ⟨hA, fun g hg hb => ((ih g hg P Q σ).mp (hB g hg hb)).2⟩⟩
    · rintro ⟨⟨hA, hBP⟩, ⟨_, hBQ⟩⟩
      exact ⟨hA, fun g hg hb => (ih g hg P Q σ).mpr ⟨hBP g hg hb, hBQ g hg hb⟩⟩
  | hDo gs ih =>
    rw [wp_doOd, wp_doOd, wp_doOd]
    constructor
    · rintro ⟨k, hk⟩
      have hBoth := (wpDoIter_conjunctive_of ih P Q k σ).mp hk
      exact ⟨⟨k, hBoth.1⟩, ⟨k, hBoth.2⟩⟩
    · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      refine ⟨max k₁ k₂, (wpDoIter_conjunctive_of ih P Q (max k₁ k₂) σ).mpr ?_⟩
      exact ⟨wpDoIter_mono_le gs P (Nat.le_max_left k₁ k₂) hk₁,
        wpDoIter_mono_le gs Q (Nat.le_max_right k₁ k₂) hk₂⟩

/-- **Dijkstra's Law 3 (Conjunctivity), predicate-equality form:**
`wp S (Pred.and P Q) = Pred.and (wp S P) (wp S Q)`. -/
theorem wp_conjunctive (S : Cmd) (P Q : Pred) :
    wp S (Pred.and P Q) = Pred.and (wp S P) (wp S Q) := by
  funext σ
  exact propext (wp_conjunctive_iff S P Q σ)

/-! ## Section 4: Law 4 (Sub-Disjunctivity and Deterministic Disjunctivity) -/

/-- **Dijkstra's Law 4 (Sub-Disjunctivity for all `GCL` commands):**
`wp S P σ ∨ wp S Q σ → wp S (Pred.or P Q) σ`. -/
theorem wp_sub_disjunctive (S : Cmd) (P Q : Pred) (σ : State) :
    Pred.or (wp S P) (wp S Q) σ → wp S (Pred.or P Q) σ := by
  rintro (hP | hQ)
  · exact wp_monotonic S (fun _ h => Or.inl h) σ hP
  · exact wp_monotonic S (fun _ h => Or.inr h) σ hQ

/-- Disjunctivity of `wpDoIter` under mutually exclusive guards and disjunctive branch bodies. -/
private theorem wpDoIter_disjunctive_of {gs : List (BExpr × Cmd)}
    (hME : MutuallyExclusiveGuards gs)
    (hBody : ∀ g ∈ gs, ∀ (P Q : Pred) σ,
      wp g.2 (Pred.or P Q) σ → wp g.2 P σ ∨ wp g.2 Q σ)
    (P Q : Pred) :
    ∀ k σ, wpDoIter gs (Pred.or P Q) k σ → wpDoIter gs P k σ ∨ wpDoIter gs Q k σ
  | 0, _, ⟨hno, Or.inl hP⟩ => Or.inl ⟨hno, hP⟩
  | 0, _, ⟨hno, Or.inr hQ⟩ => Or.inr ⟨hno, hQ⟩
  | k + 1, σ, h => by
    rcases h with ⟨hno, hPQ⟩ | ⟨hA, hB⟩
    · rcases hPQ with hP | hQ
      · exact Or.inl (Or.inl ⟨hno, hP⟩)
      · exact Or.inr (Or.inl ⟨hno, hQ⟩)
    · rcases hA with ⟨g₀, hg₀, hb₀⟩
      have hwp₀ : wp g₀.2 (Pred.or (wpDoIter gs P k) (wpDoIter gs Q k)) σ :=
        wp_monotonic g₀.2 (wpDoIter_disjunctive_of hME hBody P Q k) σ (hB g₀ hg₀ hb₀)
      rcases hBody g₀ hg₀ _ _ σ hwp₀ with hP | hQ
      · refine Or.inl (Or.inr ⟨⟨g₀, hg₀, hb₀⟩, fun g hg hb => ?_⟩)
        have hEq := hME.eq_of_mem_of_true hg hg₀ hb hb₀
        subst hEq
        exact hP
      · refine Or.inr (Or.inr ⟨⟨g₀, hg₀, hb₀⟩, fun g hg hb => ?_⟩)
        have hEq := hME.eq_of_mem_of_true hg hg₀ hb hb₀
        subst hEq
        exact hQ

/-- **Dijkstra's Law 4 (Exact Disjunctivity for Deterministic Programs), pointwise form:**
if `IsDeterministic S`, then `wp S (P ∨ Q) σ ↔ wp S P σ ∨ wp S Q σ`. -/
theorem wp_disjunctive_of_deterministic_iff {S : Cmd} (hDet : IsDeterministic S)
    (P Q : Pred) (σ : State) :
    wp S (Pred.or P Q) σ ↔ wp S P σ ∨ wp S Q σ := by
  refine ⟨?_, wp_sub_disjunctive S P Q σ⟩
  induction S using Cmd.ind generalizing P Q σ with
  | hSkip => intro h; rw [wp_skip] at h; simpa [wp_skip, Pred.or] using h
  | hAbort => intro h; rw [wp_abort] at h; exact False.elim h
  | hAssign _ _ => intro h; rw [wp_assign] at h; simpa [wp_assign, Pred.or] using h
  | hSeq S₁ S₂ ih₁ ih₂ =>
    rw [isDeterministic_seq] at hDet
    rw [wp_seq, wp_seq, wp_seq]
    intro h
    have h₁ : wp S₁ (Pred.or (wp S₂ P) (wp S₂ Q)) σ :=
      wp_monotonic S₁ (fun s hs => ih₂ hDet.2 P Q s hs) σ h
    exact ih₁ hDet.1 (wp S₂ P) (wp S₂ Q) σ h₁
  | hIf gs ih =>
    rw [isDeterministic_ifFi] at hDet
    rw [wp_ifFi, wp_ifFi, wp_ifFi]
    rintro ⟨⟨g₀, hg₀, hb₀⟩, hB⟩
    rcases ih g₀ hg₀ (hDet.2 g₀ hg₀) P Q σ (hB g₀ hg₀ hb₀) with hP | hQ
    · refine Or.inl ⟨⟨g₀, hg₀, hb₀⟩, fun g hg hb => ?_⟩
      have hEq := hDet.1.eq_of_mem_of_true hg hg₀ hb hb₀
      subst hEq
      exact hP
    · refine Or.inr ⟨⟨g₀, hg₀, hb₀⟩, fun g hg hb => ?_⟩
      have hEq := hDet.1.eq_of_mem_of_true hg hg₀ hb hb₀
      subst hEq
      exact hQ
  | hDo gs ih =>
    rw [isDeterministic_doOd] at hDet
    rw [wp_doOd, wp_doOd, wp_doOd]
    rintro ⟨k, hk⟩
    have hDisj := wpDoIter_disjunctive_of hDet.1
      (fun g hg P' Q' s h => ih g hg (hDet.2 g hg) P' Q' s h) P Q k σ hk
    rcases hDisj with hP | hQ
    · exact Or.inl ⟨k, hP⟩
    · exact Or.inr ⟨k, hQ⟩

/-- **Dijkstra's Law 4 (Exact Disjunctivity for Deterministic Programs), equality form:**
`IsDeterministic S → wp S (Pred.or P Q) = Pred.or (wp S P) (wp S Q)`. -/
theorem wp_disjunctive_of_deterministic {S : Cmd} (hDet : IsDeterministic S) (P Q : Pred) :
    wp S (Pred.or P Q) = Pred.or (wp S P) (wp S Q) := by
  funext σ
  exact propext (wp_disjunctive_of_deterministic_iff hDet P Q σ)

/-! ## Section 5: Law 5 (Upward `ω`-Continuity / Bounded Nondeterminism) -/

/-- Upward `ω`-continuity of `wpDoIter` at each finite iteration index `k`, given continuity of
each branch body. -/
private theorem wpDoIter_continuous_of {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (F : Nat → Pred), IsAscendingChain F →
      ∀ σ, wp g.2 (Pred.iSup F) σ → ∃ n, wp g.2 (F n) σ)
    {F : Nat → Pred} (hF : IsAscendingChain F) :
    ∀ k σ, wpDoIter gs (Pred.iSup F) k σ → ∃ n, wpDoIter gs (F n) k σ
  | 0, _, ⟨hno, n, hn⟩ => ⟨n, hno, hn⟩
  | k + 1, σ, h => by
    rcases h with ⟨hno, n, hn⟩ | ⟨hA, hB⟩
    · exact ⟨n, Or.inl ⟨hno, hn⟩⟩
    · have hChainK : IsAscendingChain (fun n => wpDoIter gs (F n) k) := by
        intro n s hs
        exact wpDoIter_monotonic gs (fun t ht => hF n t ht) k s hs
      have hPerBranch :
          ∀ g ∈ gs, ∃ n, evalBExpr g.1 σ = true → wp g.2 (wpDoIter gs (F n) k) σ := by
        intro g hg
        by_cases hb : evalBExpr g.1 σ = true
        · have hSup : wp g.2 (Pred.iSup (fun n => wpDoIter gs (F n) k)) σ :=
            wp_monotonic g.2 (wpDoIter_continuous_of hBody hF k) σ (hB g hg hb)
          rcases hBody g hg _ hChainK σ hSup with ⟨n, hn⟩
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun hbt => False.elim (hb hbt)⟩
      have hMonoBranch : ∀ {m n} {g : BExpr × Cmd}, m ≤ n →
          (evalBExpr g.1 σ = true → wp g.2 (wpDoIter gs (F m) k) σ) →
          (evalBExpr g.1 σ = true → wp g.2 (wpDoIter gs (F n) k) σ) := by
        intro m n g hmn hm hb
        exact wp_monotonic g.2 (fun s hs => hChainK.mono hmn hs) σ (hm hb)
      rcases exists_uniform_nat_of_list
          (fun n g => evalBExpr g.1 σ = true → wp g.2 (wpDoIter gs (F n) k) σ)
          hMonoBranch gs hPerBranch with ⟨N, hN⟩
      exact ⟨N, Or.inr ⟨hA, hN⟩⟩

/-- **Dijkstra's Law 5 (Upward `ω`-Continuity / Bounded Nondeterminism), pointwise form:**
for every ascending chain `F_0 ⊆ F_1 ⊆ ...`, `wp S (⋃ n, F_n) σ ↔ ∃ n, wp S (F_n) σ`. -/
theorem wp_continuous_iff (S : Cmd) {F : Nat → Pred} (hF : IsAscendingChain F) (σ : State) :
    wp S (Pred.iSup F) σ ↔ ∃ n, wp S (F n) σ := by
  refine ⟨?_, ?_⟩
  · induction S using Cmd.ind generalizing F σ with
    | hSkip => intro h; rw [wp_skip] at h; simpa [wp_skip, Pred.iSup] using h
    | hAbort => intro h; rw [wp_abort] at h; exact False.elim h
    | hAssign _ _ => intro h; rw [wp_assign] at h; simpa [wp_assign, Pred.iSup] using h
    | hSeq S₁ S₂ ih₁ ih₂ =>
      rw [wp_seq]
      intro h
      have hChain₂ : IsAscendingChain (fun n => wp S₂ (F n)) :=
        fun n s hs => wp_monotonic S₂ (fun t ht => hF n t ht) s hs
      have hStep₁ : wp S₁ (Pred.iSup (fun n => wp S₂ (F n))) σ :=
        wp_monotonic S₁ (fun s hs => ih₂ hF s hs) σ h
      rcases ih₁ hChain₂ σ hStep₁ with ⟨n, hn⟩
      exact ⟨n, by rw [wp_seq]; exact hn⟩
    | hIf gs ih =>
      rw [wp_ifFi]
      rintro ⟨hA, hB⟩
      have hPerBranch : ∀ g ∈ gs, ∃ n, evalBExpr g.1 σ = true → wp g.2 (F n) σ := by
        intro g hg
        by_cases hb : evalBExpr g.1 σ = true
        · rcases ih g hg hF σ (hB g hg hb) with ⟨n, hn⟩
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun hbt => False.elim (hb hbt)⟩
      have hMonoBranch : ∀ {m n} {g : BExpr × Cmd}, m ≤ n →
          (evalBExpr g.1 σ = true → wp g.2 (F m) σ) →
          (evalBExpr g.1 σ = true → wp g.2 (F n) σ) := by
        intro m n g hmn hm hb
        exact wp_monotonic g.2 (fun s hs => hF.mono hmn hs) σ (hm hb)
      rcases exists_uniform_nat_of_list
          (fun n g => evalBExpr g.1 σ = true → wp g.2 (F n) σ)
          hMonoBranch gs hPerBranch with ⟨N, hN⟩
      exact ⟨N, by rw [wp_ifFi]; exact ⟨hA, hN⟩⟩
    | hDo gs ih =>
      rw [wp_doOd]
      rintro ⟨k, hk⟩
      rcases wpDoIter_continuous_of (fun g hg F' hF' s hs => ih g hg hF' s hs) hF k σ hk with
        ⟨n, hn⟩
      exact ⟨n, by rw [wp_doOd]; exact ⟨k, hn⟩⟩
  · rintro ⟨n, hn⟩
    exact wp_monotonic S (fun s hs => ⟨n, hs⟩) σ hn

/-- **Dijkstra's Law 5 (Upward `ω`-Continuity / Bounded Nondeterminism), equality form:**
`IsAscendingChain F → wp S (Pred.iSup F) = Pred.iSup (fun n => wp S (F n))`. -/
theorem wp_continuous (S : Cmd) {F : Nat → Pred} (hF : IsAscendingChain F) :
    wp S (Pred.iSup F) = Pred.iSup (fun n => wp S (F n)) := by
  funext σ
  exact propext (wp_continuous_iff S hF σ)

/-- **Flagship Theorem 1 (`dijkstra75_five_healthiness_laws`):**
Every command `S` of Dijkstra's Guarded Command Language simultaneously satisfies all five
healthiness laws of Dijkstra (1975, §2):
1. Law of the Excluded Miracle (`wp S ⊥ = ⊥`),
2. Monotonicity (`P ⊆ Q → wp S P ⊆ wp S Q`),
3. Conjunctivity (`wp S (P ∧ Q) = wp S P ∧ wp S Q`),
4. Sub-Disjunctivity (`wp S P ∨ wp S Q ⊆ wp S (P ∨ Q)`), strengthening to equality for every
   deterministic command,
5. Upward `ω`-Continuity (`wp S (⋃ n, F_n) = ⋃ n, wp S F_n` for ascending chains `F`). -/
theorem dijkstra75_five_healthiness_laws (S : Cmd) :
    (wp S Pred.false = Pred.false) ∧
    (∀ P Q : Pred, Pred.entails P Q → Pred.entails (wp S P) (wp S Q)) ∧
    (∀ P Q : Pred, wp S (Pred.and P Q) = Pred.and (wp S P) (wp S Q)) ∧
    ((∀ P Q : Pred, Pred.entails (Pred.or (wp S P) (wp S Q)) (wp S (Pred.or P Q))) ∧
     (IsDeterministic S → ∀ P Q : Pred, wp S (Pred.or P Q) = Pred.or (wp S P) (wp S Q))) ∧
    (∀ F : Nat → Pred, IsAscendingChain F →
      wp S (Pred.iSup F) = Pred.iSup (fun n => wp S (F n))) :=
  ⟨wp_excluded_miracle S,
   fun _ _ hPQ => wp_monotonic S hPQ,
   fun P Q => wp_conjunctive S P Q,
   ⟨fun P Q σ h => wp_sub_disjunctive S P Q σ h,
    fun hDet P Q => wp_disjunctive_of_deterministic hDet P Q⟩,
   fun _ hF => wp_continuous S hF⟩

/-! ## Section 6: Fixed-Point Laws for `wp` and `wlp` -/

/-- Exact fixed-point unfolding equation for `wp (.doOd gs) Q`:
`wp (do gs od) Q σ ↔ (¬BB σ ∧ Q σ) ∨ wp (if gs fi) (wp (do gs od) Q) σ`. -/
theorem wp_doOd_unfold (gs : List (BExpr × Cmd)) (Q : Pred) (σ : State) :
    wp (.doOd gs) Q σ ↔
      (¬ anyGuard gs σ ∧ Q σ) ∨ wp (.ifFi gs) (wp (.doOd gs) Q) σ := by
  constructor
  · intro h
    rw [wp_doOd] at h
    rcases h with ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl hk
    | succ k =>
      rcases hk with h0 | ⟨hA, hB⟩
      · exact Or.inl h0
      · refine Or.inr ?_
        rw [wp_ifFi]
        refine ⟨hA, fun g hg hb => ?_⟩
        exact wp_monotonic g.2 (fun s hs => (wp_doOd gs Q s).mpr ⟨k, hs⟩) σ (hB g hg hb)
  · rintro (h0 | hIf)
    · rw [wp_doOd]
      exact ⟨0, h0⟩
    · have hEq : wp (.doOd gs) Q = Pred.iSup (wpDoIter gs Q) := by
        funext s; exact propext (wp_doOd gs Q s)
      rw [hEq] at hIf
      rcases (wp_continuous_iff (.ifFi gs) (wpDoIter_step_mono gs Q) σ).mp hIf with ⟨k, hk⟩
      rw [wp_doOd]
      exact ⟨k + 1, (wpDoIter_succ gs Q k σ).mpr (Or.inr hk)⟩

/-- `wp (.doOd gs) Q` is the **least** pre-fixed point of
`X ↦ (¬BB ∧ Q) ∨ wp (.ifFi gs) X`. -/
theorem wp_doOd_least_fixpoint (gs : List (BExpr × Cmd)) (Q X : Pred)
    (hPre : ∀ σ, ((¬ anyGuard gs σ ∧ Q σ) ∨ wp (.ifFi gs) X σ) → X σ) :
    Pred.entails (wp (.doOd gs) Q) X := by
  have hIter : ∀ k σ, wpDoIter gs Q k σ → X σ := by
    intro k
    induction k with
    | zero =>
      intro σ h0
      exact hPre σ (Or.inl h0)
    | succ k ih =>
      intro σ hk
      rcases (wpDoIter_succ gs Q k σ).mp hk with h0 | hIf
      · exact hPre σ (Or.inl h0)
      · exact hPre σ (Or.inr (wp_monotonic (.ifFi gs) ih σ hIf))
  intro σ h
  rcases (wp_doOd gs Q σ).mp h with ⟨k, hk⟩
  exact hIter k σ hk

/-- Monotonicity of `wlpDoIter` given monotonicity of each branch body. -/
private theorem wlpDoIter_monotonic_of {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (P Q : Pred), Pred.entails P Q → Pred.entails (wlp g.2 P) (wlp g.2 Q))
    {P Q : Pred} (hPQ : Pred.entails P Q) :
    ∀ k σ, wlpDoIter gs P k σ → wlpDoIter gs Q k σ
  | 0, _, _ => trivial
  | k + 1, σ, ⟨hExit, hStep⟩ =>
    ⟨fun hno => hPQ σ (hExit hno),
     fun g hg hb => hBody g hg _ _ (wlpDoIter_monotonic_of hBody hPQ k) σ (hStep g hg hb)⟩

/-- Monotonicity of `wlp` for every `GCL` command. -/
theorem wlp_monotonic (S : Cmd) :
    ∀ {P Q : Pred}, Pred.entails P Q → Pred.entails (wlp S P) (wlp S Q) := by
  induction S using Cmd.ind with
  | hSkip => intro P Q hPQ σ h; rw [wlp_skip] at h ⊢; exact hPQ σ h
  | hAbort => intro _ _ _ σ _; rw [wlp_abort]; trivial
  | hAssign _ _ => intro P Q hPQ σ h; rw [wlp_assign] at h ⊢; exact hPQ _ h
  | hSeq S₁ S₂ ih₁ ih₂ =>
    intro P Q hPQ σ h
    rw [wlp_seq] at h ⊢
    exact ih₁ (ih₂ hPQ) σ h
  | hIf gs ih =>
    intro P Q hPQ σ h
    rw [wlp_ifFi] at h ⊢
    exact fun g hg hb => ih g hg hPQ σ (h g hg hb)
  | hDo gs ih =>
    intro P Q hPQ σ h
    rw [wlp_doOd] at h ⊢
    intro k
    exact wlpDoIter_monotonic_of (fun g hg _ _ hle => ih g hg hle) hPQ k σ (h k)

/-- `wlp` always preserves `True`: `wlp S (fun _ => True) = (fun _ => True)`. -/
theorem wlp_true (S : Cmd) (σ : State) : wlp S Pred.true σ := by
  induction S using Cmd.ind generalizing σ with
  | hSkip => rw [wlp_skip]; trivial
  | hAbort => rw [wlp_abort]; trivial
  | hAssign _ _ => rw [wlp_assign]; trivial
  | hSeq S₁ S₂ ih₁ ih₂ =>
    rw [wlp_seq]
    exact wlp_monotonic S₁ (fun s _ => ih₂ s) σ (ih₁ σ)
  | hIf gs ih =>
    rw [wlp_ifFi]
    intro g hg _
    exact ih g hg σ
  | hDo gs ih =>
    rw [wlp_doOd]
    intro k
    induction k generalizing σ with
    | zero => trivial
    | succ k ihk =>
      exact ⟨fun _ => trivial,
        fun g hg _ => wlp_monotonic g.2 (fun s _ => ihk s) σ (ih g hg σ)⟩

/-- Universal conjunctivity of `wlpDoIter` given universal conjunctivity on branch bodies. -/
private theorem wlpDoIter_iInf_of {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ {ι : Type} (F : ι → Pred) σ,
      wlp g.2 (fun s => ∀ i, F i s) σ ↔ ∀ i, wlp g.2 (F i) σ)
    {ι : Type} (F : ι → Pred) :
    ∀ k σ, wlpDoIter gs (fun s => ∀ i, F i s) k σ ↔ ∀ i, wlpDoIter gs (F i) k σ
  | 0, _ => by simp
  | k + 1, σ => by
    constructor
    · rintro ⟨hExit, hStep⟩ i
      refine ⟨fun hno => hExit hno i, fun g hg hb => ?_⟩
      have hAll := hStep g hg hb
      have hAll' : wlp g.2 (fun s => ∀ j, wlpDoIter gs (F j) k s) σ :=
        wlp_monotonic g.2 (fun s hs => (wlpDoIter_iInf_of hBody F k s).mp hs) σ hAll
      exact (hBody g hg (fun j => wlpDoIter gs (F j) k) σ).mp hAll' i
    · intro hAll
      refine ⟨fun hno i => (hAll i).1 hno, fun g hg hb => ?_⟩
      have hBranch : wlp g.2 (fun s => ∀ i, wlpDoIter gs (F i) k s) σ :=
        (hBody g hg (fun i => wlpDoIter gs (F i) k) σ).mpr (fun i => (hAll i).2 g hg hb)
      exact wlp_monotonic g.2 (fun s hs => (wlpDoIter_iInf_of hBody F k s).mpr hs) σ hBranch

/-- **Universal Conjunctivity of `wlp`:** for any index type `ι` (including empty or infinite
families), `wlp S (fun s => ∀ i, F i s) σ ↔ ∀ i, wlp S (F i) σ`. -/
theorem wlp_iInf {ι : Type} (S : Cmd) (F : ι → Pred) (σ : State) :
    wlp S (fun s => ∀ i, F i s) σ ↔ ∀ i, wlp S (F i) σ := by
  induction S using Cmd.ind generalizing ι F σ with
  | hSkip => simp
  | hAbort => simp
  | hAssign _ _ => simp
  | hSeq S₁ S₂ ih₁ ih₂ =>
    rw [wlp_seq]
    have hEq : wlp S₂ (fun s => ∀ i, F i s) = fun s => ∀ i, wlp S₂ (F i) s := by
      funext s; exact propext (ih₂ F s)
    rw [hEq, ih₁]
    simp [wlp_seq]
  | hIf gs ih =>
    rw [wlp_ifFi]
    constructor
    · intro h i
      rw [wlp_ifFi]
      intro g hg hb
      exact (ih g hg F σ).mp (h g hg hb) i
    · intro h g hg hb
      exact (ih g hg F σ).mpr (fun i => (wlp_ifFi gs (F i) σ).mp (h i) g hg hb)
  | hDo gs ih =>
    rw [wlp_doOd]
    constructor
    · intro h i
      rw [wlp_doOd]
      intro k
      exact (wlpDoIter_iInf_of (fun g hg => ih g hg) F k σ).mp (h k) i
    · intro h k
      exact (wlpDoIter_iInf_of (fun g hg => ih g hg) F k σ).mpr
        (fun i => (wlp_doOd gs (F i) σ).mp (h i) k)

/-- Binary conjunctivity of `wlp`. -/
theorem wlp_conjunctive_iff (S : Cmd) (P Q : Pred) (σ : State) :
    wlp S (Pred.and P Q) σ ↔ wlp S P σ ∧ wlp S Q σ := by
  let F : Bool → Pred := fun b => if b then P else Q
  have hEq : Pred.and P Q = fun s => ∀ b : Bool, F b s := by
    funext s
    apply propext
    constructor
    · rintro ⟨hP, hQ⟩ (_ | _) <;> assumption
    · intro h; exact ⟨h true, h false⟩
  rw [hEq, wlp_iInf]
  constructor
  · intro h; exact ⟨h true, h false⟩
  · rintro ⟨hP, hQ⟩ (_ | _) <;> assumption

/-- Exact fixed-point unfolding equation for `wlp (.doOd gs) Q`:
`wlp (do gs od) Q σ ↔ (¬BB σ → Q σ) ∧ wlp (if gs fi) (wlp (do gs od) Q) σ`. -/
theorem wlp_doOd_unfold (gs : List (BExpr × Cmd)) (Q : Pred) (σ : State) :
    wlp (.doOd gs) Q σ ↔
      (¬ anyGuard gs σ → Q σ) ∧ wlp (.ifFi gs) (wlp (.doOd gs) Q) σ := by
  have hEq : wlp (.doOd gs) Q = fun s => ∀ k, wlpDoIter gs Q k s := by
    funext s; exact propext (wlp_doOd gs Q s)
  rw [wlp_doOd, hEq, wlp_iInf]
  constructor
  · intro h
    exact ⟨(h 1).1, fun k => (wlpDoIter_succ gs Q k σ).mp (h (k + 1)) |>.2⟩
  · rintro ⟨hExit, hStep⟩ k
    cases k with
    | zero => trivial
    | succ k => exact (wlpDoIter_succ gs Q k σ).mpr ⟨hExit, hStep k⟩

/-- `wlp (.doOd gs) Q` is the **greatest** post-fixed point of
`X ↦ (¬BB → Q) ∧ wlp (.ifFi gs) X`. -/
theorem wlp_doOd_greatest_fixpoint (gs : List (BExpr × Cmd)) (Q I : Pred)
    (hPost : ∀ σ, I σ → (¬ anyGuard gs σ → Q σ) ∧ wlp (.ifFi gs) I σ) :
    Pred.entails I (wlp (.doOd gs) Q) := by
  have hIter : ∀ k σ, I σ → wlpDoIter gs Q k σ := by
    intro k
    induction k with
    | zero => intro _ _; trivial
    | succ k ih =>
      intro σ hI
      rcases hPost σ hI with ⟨hExit, hStep⟩
      exact (wlpDoIter_succ gs Q k σ).mpr ⟨hExit, wlp_monotonic (.ifFi gs) ih σ hStep⟩
  intro σ hI
  rw [wlp_doOd]
  exact fun k => hIter k σ hI

/-! ## Section 7: Fundamental `wp`–`wlp` Pairing Law and Deterministic Duality -/

/-- Forward half of the loop pairing law: `H_k(Q) ⊆ K_n(Q)` for all `k, n`. -/
private theorem wpDoIter_imp_wlpDoIter {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (R : Pred) σ, wp g.2 R σ → wlp g.2 R σ) (Q : Pred) :
    ∀ k n σ, wpDoIter gs Q k σ → wlpDoIter gs Q n σ
  | 0, 0, _, _ => trivial
  | 0, _ + 1, _, ⟨hno, hq⟩ =>
    ⟨fun _ => hq, fun g hg hb => False.elim (hno ⟨g, hg, hb⟩)⟩
  | k + 1, 0, _, _ => trivial
  | k + 1, n + 1, σ, h => by
    rcases h with ⟨hno, hq⟩ | ⟨hA, hB⟩
    · exact ⟨fun _ => hq, fun g hg hb => False.elim (hno ⟨g, hg, hb⟩)⟩
    · refine ⟨fun hno => False.elim (hno hA), fun g hg hb => ?_⟩
      have hMono : wp g.2 (wlpDoIter gs Q n) σ :=
        wp_monotonic g.2 (fun s hs => wpDoIter_imp_wlpDoIter hBody Q k n s hs) σ (hB g hg hb)
      exact hBody g hg _ σ hMono

/-- Backward half of the loop pairing law: `H_k(True) ∧ K_{k+1}(Q) → H_k(Q)`. -/
private theorem wpDoIter_of_term_and_wlp {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (R : Pred) σ, wp g.2 Pred.true σ ∧ wlp g.2 R σ → wp g.2 R σ) (Q : Pred) :
    ∀ k σ, wpDoIter gs Pred.true k σ → wlpDoIter gs Q (k + 1) σ → wpDoIter gs Q k σ
  | 0, _, ⟨hno, _⟩, ⟨hExit, _⟩ => ⟨hno, hExit hno⟩
  | k + 1, σ, hTerm, ⟨hExit, hStep⟩ => by
    rcases hTerm with ⟨hno, _⟩ | ⟨hA, hB⟩
    · exact Or.inl ⟨hno, hExit hno⟩
    · refine Or.inr ⟨hA, fun g hg hb => ?_⟩
      have hTermBody : wp g.2 Pred.true σ :=
        wp_monotonic g.2 (fun _ _ => trivial) σ (hB g hg hb)
      have hWpWlp : wp g.2 (wlpDoIter gs Q (k + 1)) σ :=
        hBody g hg _ σ ⟨hTermBody, hStep g hg hb⟩
      have hConj : wp g.2 (Pred.and (wpDoIter gs Pred.true k) (wlpDoIter gs Q (k + 1))) σ :=
        (wp_conjunctive_iff g.2 _ _ σ).mpr ⟨hB g hg hb, hWpWlp⟩
      exact wp_monotonic g.2
        (fun s ⟨hT, hW⟩ => wpDoIter_of_term_and_wlp hBody Q k s hT hW) σ hConj

/-- **Fundamental `wp`–`wlp` Pairing Law (`wp_eq_term_and_wlp`):**
for EVERY `GCL` program `S`, postcondition `Q`, and state `σ`, total correctness `wp S Q σ`
is equivalent to guaranteed termination `wp S True σ` conjoined with partial correctness
`wlp S Q σ`. -/
theorem wp_eq_term_and_wlp (S : Cmd) (Q : Pred) (σ : State) :
    wp S Q σ ↔ wp S Pred.true σ ∧ wlp S Q σ := by
  induction S using Cmd.ind generalizing Q σ with
  | hSkip => simp [Pred.true]
  | hAbort => simp
  | hAssign _ _ => simp [Pred.true]
  | hSeq S₁ S₂ ih₁ ih₂ =>
    rw [wp_seq, wp_seq, wlp_seq]
    have hEq₂ : wp S₂ Q = Pred.and (wp S₂ Pred.true) (wlp S₂ Q) := by
      funext s; exact propext (ih₂ Q s)
    rw [hEq₂, wp_conjunctive_iff, ih₁ (wlp S₂ Q) σ]
    constructor
    · rintro ⟨hT, _, hW⟩
      exact ⟨hT, hW⟩
    · rintro ⟨hT, hW⟩
      exact ⟨hT, wp_monotonic S₁ (fun _ _ => trivial) σ hT, hW⟩
  | hIf gs ih =>
    rw [wp_ifFi, wp_ifFi, wlp_ifFi]
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨⟨hA, fun g hg hb => ((ih g hg Q σ).mp (hB g hg hb)).1⟩,
        fun g hg hb => ((ih g hg Q σ).mp (hB g hg hb)).2⟩
    · rintro ⟨⟨hA, hBT⟩, hBW⟩
      exact ⟨hA, fun g hg hb => (ih g hg Q σ).mpr ⟨hBT g hg hb, hBW g hg hb⟩⟩
  | hDo gs ih =>
    rw [wp_doOd, wp_doOd, wlp_doOd]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨⟨k, wpDoIter_monotonic gs (fun _ _ => trivial) k σ hk⟩,
        fun n => wpDoIter_imp_wlpDoIter (fun g hg R s h => ((ih g hg R s).mp h).2) Q k n σ hk⟩
    · rintro ⟨⟨k, hk⟩, hAll⟩
      exact ⟨k, wpDoIter_of_term_and_wlp (fun g hg R s h => (ih g hg R s).mpr h)
        Q k σ hk (hAll (k + 1))⟩

/-- For every `GCL` command `S`, `wlp S Q σ` is always incompatible with `wp S (¬Q) σ`. -/
theorem wlp_imp_not_wp_not (S : Cmd) (Q : Pred) (σ : State) :
    wlp S Q σ → ¬ wp S (Pred.not Q) σ := by
  intro hW hNot
  have hTerm : wp S Pred.true σ := wp_monotonic S (fun _ _ => trivial) σ hNot
  have hQ : wp S Q σ := (wp_eq_term_and_wlp S Q σ).mpr ⟨hTerm, hW⟩
  have hBoth : wp S (Pred.and Q (Pred.not Q)) σ := (wp_conjunctive_iff S Q (Pred.not Q) σ).mpr ⟨hQ, hNot⟩
  have hFalse : wp S Pred.false σ := wp_monotonic S (fun _ ⟨hq, hnq⟩ => hnq hq) σ hBoth
  exact (wp_excluded_miracle_iff S σ).mp hFalse

/-- Helper for deterministic `wlp`/`wp` duality on `do ... od`: non-termination implies every
`wlpDoIter` approximant holds. -/
private theorem wlpDoIter_of_not_wp_term_det {gs : List (BExpr × Cmd)}
    (hME : MutuallyExclusiveGuards gs)
    (hDualBody : ∀ g ∈ gs, ∀ (R : Pred) σ, ¬ wp g.2 (Pred.not R) σ → wlp g.2 R σ)
    (Q : Pred) :
    ∀ k σ, ¬ wp (.doOd gs) Pred.true σ → wlpDoIter gs Q k σ
  | 0, _, _ => trivial
  | k + 1, σ, hNoTerm => by
    refine ⟨fun hno => False.elim (hNoTerm ((wp_doOd gs Pred.true σ).mpr ⟨0, hno, trivial⟩)), ?_⟩
    intro g hg hb
    apply hDualBody g hg (wlpDoIter gs Q k) σ
    intro hNotK
    have hImpTerm : Pred.entails (Pred.not (wlpDoIter gs Q k)) (wp (.doOd gs) Pred.true) := by
      intro s hns
      exact Classical.byContradiction fun hnt =>
        hns (wlpDoIter_of_not_wp_term_det hME hDualBody Q k s hnt)
    have hSup : wp g.2 (Pred.iSup (wpDoIter gs Pred.true)) σ :=
      wp_monotonic g.2 (fun s hs => (wp_doOd gs Pred.true s).mp (hImpTerm s hs)) σ hNotK
    rcases (wp_continuous_iff g.2 (wpDoIter_step_mono gs Pred.true) σ).mp hSup with ⟨m, hm⟩
    apply hNoTerm
    rw [wp_doOd]
    refine ⟨m + 1, Or.inr ⟨⟨g, hg, hb⟩, fun g' hg' hb' => ?_⟩⟩
    have hEq := hME.eq_of_mem_of_true hg' hg hb' hb
    subst hEq
    exact hm

/-- **Deterministic `wlp`/`wp` Duality:** for every deterministic `GCL` command `S`,
`wlp S Q σ ↔ ¬ wp S (¬Q) σ`. (Fails strictly under demonic nondeterminism; see Section 8.) -/
theorem wlp_iff_not_wp_not_of_deterministic {S : Cmd} (hDet : IsDeterministic S)
    (Q : Pred) (σ : State) :
    wlp S Q σ ↔ ¬ wp S (Pred.not Q) σ := by
  refine ⟨wlp_imp_not_wp_not S Q σ, ?_⟩
  induction S using Cmd.ind generalizing Q σ with
  | hSkip =>
    intro h
    rw [wlp_skip]
    rw [wp_skip] at h
    exact Classical.byContradiction h
  | hAbort =>
    intro _
    rw [wlp_abort]
    trivial
  | hAssign _ _ =>
    intro h
    rw [wlp_assign]
    rw [wp_assign] at h
    exact Classical.byContradiction h
  | hSeq S₁ S₂ ih₁ ih₂ =>
    rw [isDeterministic_seq] at hDet
    rw [wp_seq, wlp_seq]
    intro h
    apply ih₁ hDet.1 (wlp S₂ Q) σ
    intro hNotWlp
    have hToNot : Pred.entails (Pred.not (wlp S₂ Q)) (wp S₂ (Pred.not Q)) := by
      intro s hns
      exact Classical.byContradiction fun hnw => hns (ih₂ hDet.2 Q s hnw)
    exact h (wp_monotonic S₁ hToNot σ hNotWlp)
  | hIf gs ih =>
    rw [isDeterministic_ifFi] at hDet
    rw [wp_ifFi, wlp_ifFi]
    intro h g hg hb
    apply ih g hg (hDet.2 g hg) Q σ
    intro hNotG
    apply h
    refine ⟨⟨g, hg, hb⟩, fun g' hg' hb' => ?_⟩
    have hEq := hDet.1.eq_of_mem_of_true hg' hg hb' hb
    subst hEq
    exact hNotG
  | hDo gs ih =>
    rw [isDeterministic_doOd] at hDet
    intro hNotQ
    by_cases hTerm : wp (.doOd gs) Pred.true σ
    · have hDisj : wp (.doOd gs) (Pred.or Q (Pred.not Q)) σ :=
        wp_monotonic (.doOd gs) (fun s _ => Classical.em (Q s)) σ hTerm
      rcases (wp_disjunctive_of_deterministic_iff
          ((isDeterministic_doOd gs).mpr hDet) Q (Pred.not Q) σ).mp hDisj with hQ | hNQ
      · exact ((wp_eq_term_and_wlp (.doOd gs) Q σ).mp hQ).2
      · exact False.elim (hNotQ hNQ)
    · rw [wlp_doOd]
      intro k
      exact wlpDoIter_of_not_wp_term_det hDet.1
        (fun g hg R s h => ih g hg (hDet.2 g hg) R s h) Q k σ hTerm

/-! ## Section 8: Sharpness Counterexamples (Law 4 Nondeterminism & Law 5 Unbounded Choice) -/

/-- Canonical 2-branch demonic coin flip: `if true → x₀ := 0 ▯ true → x₀ := 1 fi`. -/
def nondetCoin : Cmd :=
  .ifFi [(.tt, .assign 0 (.lit 0)), (.tt, .assign 0 (.lit 1))]

/-- `nondetCoin` is not deterministic (both branches are simultaneously enabled). -/
theorem nondetCoin_not_deterministic : ¬ IsDeterministic nondetCoin := by
  intro hDet
  rw [nondetCoin, isDeterministic_ifFi, MutuallyExclusiveGuards] at hDet
  have hPair := List.pairwise_cons.mp hDet.1
  exact hPair.1 (.tt, .assign 0 (.lit 1)) (List.mem_cons_self ..) (fun _ => 0) ⟨rfl, rfl⟩

/-- **Sharpness Counterexample to Law 4 Equality under Nondeterminism:**
For `nondetCoin = if true → x₀ := 0 ▯ true → x₀ := 1 fi`, every initial state satisfies
`wp nondetCoin (x₀ = 0 ∨ x₀ = 1)`, whereas NO initial state satisfies
`wp nondetCoin (x₀ = 0) ∨ wp nondetCoin (x₀ = 1)`. Hence Law 4 inclusion is strictly proper
for nondeterministic commands. -/
theorem nondetCoin_law4_strict :
    let P : Pred := fun σ => σ 0 = 0
    let Q : Pred := fun σ => σ 0 = 1
    (∀ σ, wp nondetCoin (Pred.or P Q) σ) ∧
    (∀ σ, ¬ Pred.or (wp nondetCoin P) (wp nondetCoin Q) σ) ∧
    wp nondetCoin (Pred.or P Q) ≠ Pred.or (wp nondetCoin P) (wp nondetCoin Q) := by
  intro P Q
  have hDisj : ∀ σ, wp nondetCoin (Pred.or P Q) σ := by
    intro σ
    rw [nondetCoin, wp_ifFi]
    refine ⟨⟨(.tt, .assign 0 (.lit 0)), List.mem_cons_self .., rfl⟩, ?_⟩
    intro g hg _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rw [wp_assign]; exact Or.inl (by simp [P, update])
    · rw [wp_assign]; exact Or.inr (by simp [Q, update])
  have hNeither : ∀ σ, ¬ Pred.or (wp nondetCoin P) (wp nondetCoin Q) σ := by
    intro σ h
    rcases h with hP | hQ
    · rw [nondetCoin, wp_ifFi] at hP
      have h1 := hP.2 (.tt, .assign 0 (.lit 1))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
      simp [P, wp_assign, update] at h1
    · rw [nondetCoin, wp_ifFi] at hQ
      have h0 := hQ.2 (.tt, .assign 0 (.lit 0)) (List.mem_cons_self ..) rfl
      simp [Q, wp_assign, update] at h0
  refine ⟨hDisj, hNeither, ?_⟩
  intro hEq
  have hEval := congrFun hEq (fun _ => 0)
  exact hNeither (fun _ => 0) (hEval ▸ hDisj (fun _ => 0))

/-- **Sharpness Counterexample to `wlp`/`wp` Duality under Nondeterminism:**
for `nondetCoin`, `¬ wp nondetCoin (x₀ ≠ 0)` holds everywhere while `wlp nondetCoin (x₀ = 0)`
is false everywhere. -/
theorem nondetCoin_duality_fails (σ : State) :
    ¬ wp nondetCoin (Pred.not (fun s => s 0 = 0)) σ ∧
    ¬ wlp nondetCoin (fun s => s 0 = 0) σ := by
  constructor
  · intro h
    rw [nondetCoin, wp_ifFi] at h
    have h0 := h.2 (.tt, .assign 0 (.lit 0)) (List.mem_cons_self ..) rfl
    simp [Pred.not, wp_assign, update] at h0
  · intro h
    rw [nondetCoin, wlp_ifFi] at h
    have h1 := h (.tt, .assign 0 (.lit 1))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
    simp [wlp_assign, update] at h1

/-- Semantic weakest-precondition transformer for **unbounded demonic natural-number choice**
`chooseAnyNat x` (sets variable `x` to an arbitrary `n : Nat` chosen by the demon). -/
def wpChooseAnyNat (x : Var) (Q : Pred) : Pred :=
  fun σ => ∀ n : Nat, Q (update σ x n)

/-- Ascending chain `P_n(σ) := (σ x ≤ n)` exhausting all natural numbers. -/
def boundedVarChain (x : Var) (n : Nat) : Pred :=
  fun σ => σ x ≤ n

/-- `boundedVarChain x` is an ascending `ω`-chain. -/
theorem boundedVarChain_isAscending (x : Var) :
    IsAscendingChain (boundedVarChain x) := by
  intro n σ h
  exact Nat.le_succ_of_le h

/-- Unbounded demonic choice `wpChooseAnyNat x` still satisfies Dijkstra's Laws 1–3 and Law 4
sub-disjunctivity. -/
theorem chooseAnyNat_satisfies_laws1_to_4 (x : Var) :
    (wpChooseAnyNat x Pred.false = Pred.false) ∧
    (∀ P Q : Pred, Pred.entails P Q →
      Pred.entails (wpChooseAnyNat x P) (wpChooseAnyNat x Q)) ∧
    (∀ P Q : Pred,
      wpChooseAnyNat x (Pred.and P Q) = Pred.and (wpChooseAnyNat x P) (wpChooseAnyNat x Q)) ∧
    (∀ P Q : Pred,
      Pred.entails (Pred.or (wpChooseAnyNat x P) (wpChooseAnyNat x Q))
        (wpChooseAnyNat x (Pred.or P Q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext σ
    exact propext ⟨fun h => h 0, False.elim⟩
  · intro P Q hPQ σ h n
    exact hPQ _ (h n)
  · intro P Q
    funext σ
    exact propext ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩,
      fun ⟨hP, hQ⟩ n => ⟨hP n, hQ n⟩⟩
  · intro P Q σ h n
    rcases h with hP | hQ
    · exact Or.inl (hP n)
    · exact Or.inr (hQ n)

/-- **Sharpness Counterexample to Law 5 (Unbounded Nondeterminism Breaks `ω`-Continuity):**
Although `wpChooseAnyNat x` satisfies Laws 1–4, it strictly violates Dijkstra's Law 5 on the
ascending chain `boundedVarChain x n = (σ x ≤ n)`: `wpChooseAnyNat x (⋃ n, P_n)` holds
everywhere, while `⋃ n, wpChooseAnyNat x P_n` is everywhere false. Thus bounded nondeterminism
is genuinely essential for Law 5 (Dijkstra 1975, §2; 1976, Ch. 9). -/
theorem chooseAnyNat_violates_law5 (x : Var) :
    IsAscendingChain (boundedVarChain x) ∧
    (∀ σ, wpChooseAnyNat x (Pred.iSup (boundedVarChain x)) σ) ∧
    (∀ σ, ¬ Pred.iSup (fun n => wpChooseAnyNat x (boundedVarChain x n)) σ) ∧
    wpChooseAnyNat x (Pred.iSup (boundedVarChain x)) ≠
      Pred.iSup (fun n => wpChooseAnyNat x (boundedVarChain x n)) := by
  have hAsc := boundedVarChain_isAscending x
  have hLhs : ∀ σ, wpChooseAnyNat x (Pred.iSup (boundedVarChain x)) σ := by
    intro σ n
    exact ⟨n, by simp [boundedVarChain, update]⟩
  have hRhs : ∀ σ, ¬ Pred.iSup (fun n => wpChooseAnyNat x (boundedVarChain x n)) σ := by
    intro σ ⟨n, hn⟩
    have hBad := hn (n + 1)
    simp only [boundedVarChain, update_self] at hBad
    omega
  refine ⟨hAsc, hLhs, hRhs, ?_⟩
  intro hEq
  have hEval := congrFun hEq (fun _ => 0)
  exact hRhs (fun _ => 0) (hEval ▸ hLhs (fun _ => 0))

end PNP.Dijkstra75

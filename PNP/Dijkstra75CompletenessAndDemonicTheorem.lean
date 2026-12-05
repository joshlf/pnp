/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Dijkstra75WPHealthinessCore
import Mathlib.Data.Nat.GCD.Basic

/-!
# Dijkstra (1975) Operational Completeness, Loop Invariance, Refinement, and Canonical Derivations

This module completes the core semantic and program-derivation theorems of Edsger W. Dijkstra,
*Guarded commands, nondeterminacy and formal derivation of programs*, Communications of the ACM
18(8):453–457 (August 1975), `doi:10.1145/360933.360975`:

## Main Theorems

1. **Flagship Theorem 2 — Exact Operational Completeness of `wp` and `wlp`
   (`wp_iff_mustTerm_and_eval`, `wlp_iff_forall_eval`):**
   - `wlp S Q σ ↔ ∀ σ', Eval S σ σ' → Q σ'` for EVERY `GCL` command `S`, state `σ`, and
     postcondition `Q`.
   - `wp S (fun _ => True) σ ↔ MustTerm S σ` (guaranteed demonic termination equals `wp S True`).
   - `wp S Q σ ↔ MustTerm S σ ∧ ∀ σ', Eval S σ σ' → Q σ'` for EVERY `GCL` command `S`.
   - **Fundamental Invariance & Variant Theorem for `do ... od` (`doOd_invariance_variant`):**
     Dijkstra 1975 §3 — if invariant `I` is preserved by every enabled branch (`I ∧ B_j → wp S_j I`)
     and well-founded variant `t : State → Nat` strictly decreases on every enabled branch while
     `I ∧ B_j` holds, then `I σ → wp (do ... od) (I ∧ ¬BB) σ`.
2. **Flagship Theorem 3 — Refinement Ordering and Canonical Dijkstra Derivations:**
   - **Refinement (`Refines S₁ S₂ := ∀ Q σ, wp S₁ Q σ → wp S₂ Q σ`):**
     reflexive and transitive preorder (`refines_refl`, `refines_trans`), congruence under `;`,
     `if ... fi`, and `do ... od` (`refines_seq`, `refines_ifFi`, `refines_doOd`), operational
     characterization (`refines_iff_operational`: every terminating initial state stays terminating
     and its reachable outcome set only shrinks), and **Nondeterminism Reduction Is Valid
     Refinement** (`refines_ifFi_subset`: dropping branches from `if ... fi` while preserving the
     disjunction of guards `BB` strictly refines the command).
   - **Three Canonical `GCL` Program Derivations with Total-Correctness `wp` Proofs and
     Kernel-Verified `decide` / `rfl` Execution Traces:**
     1. **Dijkstra's Guarded `max(x, y)`** (`if x ≥ y → m := x ▯ y ≥ x → m := y fi`), including
        both nondeterministic choices when `x = y` and deterministic refinement `maxProg ⊑ maxDetProg`.
     2. **Dijkstra's Guarded Euclidean `gcd(a, b)`**
        (`do x > y → x := x - y ▯ y > x → y := y - x od`), proving total correctness
        `wp gcdProg (x = Nat.gcd a b ∧ y = Nat.gcd a b)` via loop invariant
        `Nat.gcd x y = Nat.gcd a b ∧ x > 0 ∧ y > 0` and variant `x + y`.
     3. **Quotient–Remainder Division**
        (`r := a; q := 0; do r ≥ b → r := r - b; q := q + 1 od`), proving total correctness
        `wp divProg (q = a / b ∧ r = a % b ∧ a = q * b + r ∧ r < b)` for all `b > 0`, with
        kernel-verified `rfl` execution traces.

## Prior Art and Scope

Credits Edsger W. Dijkstra (1975, 1976 *A Discipline of Programming*), Hoare (1969), Back & von
Wright (Refinement Calculus), and prior mechanizations of guarded commands and refinement in
Isabelle/HOL, Coq, and Lean.
-/

namespace PNP.Dijkstra75

/-! ## Section 1: Exact Operational Completeness of `wlp` -/

/-- Bounded-iteration operational relation `EvalDoBounded gs k σ σ'`: `do gs od` terminates from `σ`
to `σ'` in strictly fewer than `k` loop body executions. -/
inductive EvalDoBounded (gs : List (BExpr × Cmd)) : Nat → State → State → Prop
  -- Exit immediately when no guard holds (uses 0 body iterations, so `< k + 1`).
  | done {k : Nat} {σ : State} :
      ¬ anyGuard gs σ → EvalDoBounded gs (k + 1) σ σ
  -- Execute one enabled branch and finish the remaining loop within `k` steps.
  | step {k : Nat} {g : BExpr × Cmd} {σ σ₁ σ₂ : State} :
      g ∈ gs → evalBExpr g.1 σ = true →
      Eval g.2 σ σ₁ → EvalDoBounded gs k σ₁ σ₂ →
      EvalDoBounded gs (k + 1) σ σ₂

/-- `EvalDoBounded gs 0` is empty. -/
theorem evalDoBounded_zero (gs : List (BExpr × Cmd)) (σ σ' : State) :
    ¬ EvalDoBounded gs 0 σ σ' := by
  intro h
  cases h

/-- Any bounded loop execution is an ordinary `Eval (.doOd gs)` execution. -/
theorem evalDoBounded_to_eval {gs : List (BExpr × Cmd)} {k : Nat} {σ σ' : State}
    (h : EvalDoBounded gs k σ σ') : Eval (.doOd gs) σ σ' := by
  induction h with
  | done hno => exact .doOd_done hno
  | step hg hb h1 _ ih => exact .doOd_step hg hb h1 ih

/-- Every terminating `Eval (.doOd gs)` execution finishes in some finite bound `k`. -/
theorem eval_doOd_to_bounded {gs : List (BExpr × Cmd)} {σ σ' : State}
    (h : Eval (.doOd gs) σ σ') : ∃ k, EvalDoBounded gs k σ σ' := by
  suffices aux : ∀ S s s', Eval S s s' → S = .doOd gs → ∃ k, EvalDoBounded gs k s s' from
    aux _ _ _ h rfl
  intro S s s' he
  induction he with
  | doOd_done hno =>
    intro hEq; cases hEq
    exact ⟨1, .done hno⟩
  | doOd_step hg hb h1 _ _ ih₂ =>
    intro hEq; cases hEq
    rcases ih₂ rfl with ⟨k, hk⟩
    exact ⟨k + 1, .step hg hb h1 hk⟩
  | _ =>
    intro hEq; cases hEq

/-- Exact correspondence between `wlpDoIter gs Q k` and bounded loop executions `EvalDoBounded`. -/
private theorem wlpDoIter_iff_evalDoBounded {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (R : Pred) σ, wlp g.2 R σ ↔ ∀ σ', Eval g.2 σ σ' → R σ')
    (Q : Pred) :
    ∀ k σ, wlpDoIter gs Q k σ ↔ ∀ σ', EvalDoBounded gs k σ σ' → Q σ'
  | 0, σ => by
    constructor
    · intro _ σ' h; exact False.elim (evalDoBounded_zero gs σ σ' h)
    · intro _; trivial
  | k + 1, σ => by
    constructor
    · rintro ⟨hExit, hStep⟩ σ' hEv
      cases hEv with
      | done hno => exact hExit hno
      | step hg hb h1 h2 =>
        have hWlp := hStep _ hg hb
        have hMid : wlpDoIter gs Q k _ := ((hBody _ hg _ σ).mp hWlp) _ h1
        exact (wlpDoIter_iff_evalDoBounded hBody Q k _).mp hMid _ h2
    · intro hAll
      refine ⟨fun hno => hAll σ (.done hno), fun g hg hb => ?_⟩
      apply (hBody g hg _ σ).mpr
      intro σ₁ h1
      apply (wlpDoIter_iff_evalDoBounded hBody Q k σ₁).mpr
      intro σ₂ h2
      exact hAll σ₂ (.step hg hb h1 h2)

/-- **Exact Operational Characterization of `wlp` (`wlp_iff_forall_eval`):**
for EVERY `GCL` command `S`, postcondition `Q`, and state `σ`,
`wlp S Q σ` holds iff every terminating operational execution `Eval S σ σ'` satisfies `Q σ'`. -/
theorem wlp_iff_forall_eval (S : Cmd) (Q : Pred) (σ : State) :
    wlp S Q σ ↔ ∀ σ', Eval S σ σ' → Q σ' := by
  induction S using Cmd.ind generalizing Q σ with
  | hSkip =>
    simp [wlp_skip, eval_skip_iff]
  | hAbort =>
    simp [wlp_abort, eval_abort_iff]
  | hAssign x e =>
    simp [wlp_assign, eval_assign_iff]
  | hSeq S₁ S₂ ih₁ ih₂ =>
    rw [wlp_seq, ih₁]
    constructor
    · intro h σ₂ hEv
      rcases (eval_seq_iff S₁ S₂ σ σ₂).mp hEv with ⟨σ₁, h1, h2⟩
      exact (ih₂ Q σ₁).mp (h σ₁ h1) σ₂ h2
    · intro h σ₁ h1
      exact (ih₂ Q σ₁).mpr (fun σ₂ h2 => h σ₂ (.seq h1 h2))
  | hIf gs ih =>
    rw [wlp_ifFi]
    constructor
    · intro h σ' hEv
      rcases (eval_ifFi_iff gs σ σ').mp hEv with ⟨g, hg, hb, h1⟩
      exact (ih g hg Q σ).mp (h g hg hb) σ' h1
    · intro h g hg hb
      exact (ih g hg Q σ).mpr (fun σ' h1 => h σ' (.ifFi hg hb h1))
  | hDo gs ih =>
    rw [wlp_doOd]
    constructor
    · intro h σ' hEv
      rcases eval_doOd_to_bounded hEv with ⟨k, hk⟩
      exact (wlpDoIter_iff_evalDoBounded ih Q k σ).mp (h k) σ' hk
    · intro h k
      exact (wlpDoIter_iff_evalDoBounded ih Q k σ).mpr
        (fun σ' hk => h σ' (evalDoBounded_to_eval hk))

/-! ## Section 2: Exact Operational Completeness of `wp` and `MustTerm` -/

/-- Forward direction for loops: every finite `wpDoIter` witness implies `MustTerm (.doOd gs)`. -/
private theorem wpDoIter_true_imp_mustTerm {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (R : Pred) σ,
      wp g.2 R σ ↔ MustTerm g.2 σ ∧ ∀ σ', Eval g.2 σ σ' → R σ') :
    ∀ k σ, wpDoIter gs Pred.true k σ → MustTerm (.doOd gs) σ
  | 0, _, ⟨hno, _⟩ => .doOd_done hno
  | k + 1, σ, h => by
    rcases h with ⟨hno, _⟩ | ⟨hA, hB⟩
    · exact .doOd_done hno
    · refine .doOd_step hA ?_ ?_
      · intro g hg hb
        exact ((hBody g hg _ σ).mp (hB g hg hb)).1
      · intro g hg hb σ₁ h1
        have hk := ((hBody g hg _ σ).mp (hB g hg hb)).2 σ₁ h1
        exact wpDoIter_true_imp_mustTerm hBody k σ₁ hk

/-- Backward direction for loops: `MustTerm (.doOd gs) σ` implies `wp (.doOd gs) Pred.true σ`. -/
private theorem mustTerm_doOd_imp_wp_true {gs : List (BExpr × Cmd)}
    (hBody : ∀ g ∈ gs, ∀ (R : Pred) σ,
      wp g.2 R σ ↔ MustTerm g.2 σ ∧ ∀ σ', Eval g.2 σ σ' → R σ')
    {σ : State} (h : MustTerm (.doOd gs) σ) :
    wp (.doOd gs) Pred.true σ := by
  suffices aux : ∀ S s, MustTerm S s → S = .doOd gs → wp (.doOd gs) Pred.true s from aux _ _ h rfl
  intro S s hm
  induction hm with
  | doOd_done hno =>
    intro hEq; cases hEq
    exact (wp_doOd gs Pred.true _).mpr ⟨0, hno, trivial⟩
  | doOd_step hA hMT _ _ ih₂ =>
    intro hEq; cases hEq
    rw [wp_doOd_unfold]
    refine Or.inr ?_
    rw [wp_ifFi]
    refine ⟨hA, fun g hg hb => ?_⟩
    exact (hBody g hg _ _).mpr ⟨hMT g hg hb, fun σ₁ h1 => ih₂ g hg hb σ₁ h1 rfl⟩
  | _ =>
    intro hEq; cases hEq

/-- **Flagship Theorem 2 (Part A — Exact Operational Characterization of `wp`):**
for EVERY `GCL` command `S`, postcondition `Q`, and initial state `σ`:
`wp S Q σ ↔ MustTerm S σ ∧ ∀ σ', Eval S σ σ' → Q σ'`. -/
theorem wp_iff_mustTerm_and_eval (S : Cmd) (Q : Pred) (σ : State) :
    wp S Q σ ↔ MustTerm S σ ∧ ∀ σ', Eval S σ σ' → Q σ' := by
  induction S using Cmd.ind generalizing Q σ with
  | hSkip =>
    simp [wp_skip, eval_skip_iff]
  | hAbort =>
    simp [wp_abort]
  | hAssign x e =>
    simp [wp_assign, eval_assign_iff]
  | hSeq S₁ S₂ ih₁ ih₂ =>
    rw [wp_seq, ih₁]
    constructor
    · rintro ⟨hT₁, hAll₁⟩
      refine ⟨.seq hT₁ (fun σ₁ h1 => ((ih₂ Q σ₁).mp (hAll₁ σ₁ h1)).1), ?_⟩
      intro σ₂ hEv
      rcases (eval_seq_iff S₁ S₂ σ σ₂).mp hEv with ⟨σ₁, h1, h2⟩
      exact ((ih₂ Q σ₁).mp (hAll₁ σ₁ h1)).2 σ₂ h2
    · rintro ⟨hT, hAll⟩
      rcases (mustTerm_seq_iff S₁ S₂ σ).mp hT with ⟨hT₁, hT₂⟩
      refine ⟨hT₁, fun σ₁ h1 => (ih₂ Q σ₁).mpr ⟨hT₂ σ₁ h1, fun σ₂ h2 => hAll σ₂ (.seq h1 h2)⟩⟩
  | hIf gs ih =>
    rw [wp_ifFi]
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨.ifFi hA (fun g hg hb => ((ih g hg Q σ).mp (hB g hg hb)).1), ?_⟩
      intro σ' hEv
      rcases (eval_ifFi_iff gs σ σ').mp hEv with ⟨g, hg, hb, h1⟩
      exact ((ih g hg Q σ).mp (hB g hg hb)).2 σ' h1
    · rintro ⟨hT, hAll⟩
      rcases (mustTerm_ifFi_iff gs σ).mp hT with ⟨hA, hTB⟩
      exact ⟨hA, fun g hg hb => (ih g hg Q σ).mpr ⟨hTB g hg hb, fun σ' h1 => hAll σ' (.ifFi hg hb h1)⟩⟩
  | hDo gs ih =>
    rw [wp_eq_term_and_wlp, wlp_iff_forall_eval]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hT
      rcases (wp_doOd gs Pred.true σ).mp hT with ⟨k, hk⟩
      exact wpDoIter_true_imp_mustTerm ih k σ hk
    · intro hMT
      exact mustTerm_doOd_imp_wp_true ih hMT

/-- Exact operational characterization of guaranteed termination:
`wp S (fun _ => True) σ ↔ MustTerm S σ`. -/
theorem wp_true_iff_mustTerm (S : Cmd) (σ : State) :
    wp S Pred.true σ ↔ MustTerm S σ := by
  rw [wp_iff_mustTerm_and_eval]
  simp [Pred.true]

/-- Total-correctness soundness: if `wp S Q σ`, then `S` terminates in some state `σ'` and EVERY
terminating state satisfies `Q`. -/
theorem wp_sound_exists_and_forall {S : Cmd} {Q : Pred} {σ : State} (h : wp S Q σ) :
    (∃ σ', Eval S σ σ' ∧ Q σ') ∧ (∀ σ', Eval S σ σ' → Q σ') := by
  rcases (wp_iff_mustTerm_and_eval S Q σ).mp h with ⟨hMT, hAll⟩
  rcases mustTerm_exists_eval hMT with ⟨σ', hEv⟩
  exact ⟨⟨σ', hEv, hAll σ' hEv⟩, hAll⟩

/-! ## Section 3: Fundamental Invariance and Variant Theorem for `do ... od` -/

/-- **Partial-Correctness Invariance Theorem for `do ... od`:**
if `I` is preserved by every guarded branch (`∀ g ∈ gs, ∀ σ, I σ ∧ B_g σ → wlp g.2 I σ`),
then `I σ → wlp (do gs od) (I ∧ ¬BB) σ`. -/
theorem doOd_wlp_invariance (gs : List (BExpr × Cmd)) (I : Pred)
    (hInv : ∀ g ∈ gs, ∀ σ, I σ → evalBExpr g.1 σ = true → wlp g.2 I σ) :
    Pred.entails I (wlp (.doOd gs) (Pred.and I (Pred.not (anyGuard gs)))) := by
  apply wlp_doOd_greatest_fixpoint
  intro σ hI
  refine ⟨fun hno => ⟨hI, hno⟩, ?_⟩
  rw [wlp_ifFi]
  exact fun g hg hb => hInv g hg σ hI hb

/-- **Flagship Theorem 2 (Part B — Dijkstra's Fundamental Invariance & Variant Theorem, 1975 §3):**
Suppose `I : Pred` is a loop invariant and `t : State → Nat` is a loop variant such that for every
branch `(B_j, S_j) ∈ gs` and every state `σ` with `I σ` and `B_j σ = true`:
`wp S_j (fun σ' => I σ' ∧ t σ' < t σ) σ`.
Then for every initial state `σ` satisfying `I σ`, the loop `do gs od` is guaranteed to terminate
and establish `I ∧ ¬BB`: `I σ → wp (do gs od) (I ∧ ¬BB) σ`. -/
theorem doOd_invariance_variant (gs : List (BExpr × Cmd)) (I : Pred) (t : State → Nat)
    (hStep : ∀ g ∈ gs, ∀ σ, I σ → evalBExpr g.1 σ = true →
      wp g.2 (fun σ' => I σ' ∧ t σ' < t σ) σ) :
    Pred.entails I (wp (.doOd gs) (Pred.and I (Pred.not (anyGuard gs)))) := by
  suffices hBound : ∀ n σ, I σ → t σ ≤ n →
      wpDoIter gs (Pred.and I (Pred.not (anyGuard gs))) n σ by
    intro σ hI
    exact (wp_doOd gs _ σ).mpr ⟨t σ, hBound (t σ) σ hI (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
    intro σ hI ht0
    by_cases hA : anyGuard gs σ
    · rcases hA with ⟨g, hg, hb⟩
      have hDec := hStep g hg σ hI hb
      have hFalse : wp g.2 Pred.false σ :=
        wp_monotonic g.2 (fun s ⟨_, hlt⟩ => by omega) σ hDec
      exact False.elim ((wp_excluded_miracle_iff g.2 σ).mp hFalse)
    · exact ⟨hA, hI, hA⟩
  | succ n ih =>
    intro σ hI htle
    by_cases hA : anyGuard gs σ
    · refine Or.inr ⟨hA, fun g hg hb => ?_⟩
      have hDec := hStep g hg σ hI hb
      exact wp_monotonic g.2 (fun s ⟨hIs, hlt⟩ => ih s hIs (by omega)) σ hDec
    · exact Or.inl ⟨hA, hI, hA⟩

/-- Corollary of `doOd_invariance_variant` when invariant preservation and variant decrease are
proved separately (using Law 3 conjunctivity to combine them). -/
theorem doOd_invariance_variant_split (gs : List (BExpr × Cmd)) (I : Pred) (t : State → Nat)
    (hInv : ∀ g ∈ gs, ∀ σ, I σ → evalBExpr g.1 σ = true → wp g.2 I σ)
    (hVar : ∀ g ∈ gs, ∀ σ, I σ → evalBExpr g.1 σ = true →
      wp g.2 (fun σ' => t σ' < t σ) σ) :
    Pred.entails I (wp (.doOd gs) (Pred.and I (Pred.not (anyGuard gs)))) := by
  apply doOd_invariance_variant gs I t
  intro g hg σ hI hb
  exact (wp_conjunctive_iff g.2 I (fun σ' => t σ' < t σ) σ).mpr
    ⟨hInv g hg σ hI hb, hVar g hg σ hI hb⟩

/-! ## Section 4: Refinement Ordering (`S₁ ⊑ S₂`) and Nondeterminism Reduction -/

/-- Dijkstra / Back–von Wright **Refinement Ordering** `Refines S₁ S₂` (`S₁ ⊑ S₂`):
command `S₂` satisfies every total-correctness specification satisfied by `S₁`. -/
def Refines (S₁ S₂ : Cmd) : Prop :=
  ∀ (Q : Pred) (σ : State), wp S₁ Q σ → wp S₂ Q σ

/-- Refinement is reflexive. -/
theorem refines_refl (S : Cmd) : Refines S S :=
  fun _ _ h => h

/-- Refinement is transitive. -/
theorem refines_trans {S₁ S₂ S₃ : Cmd} (h₁₂ : Refines S₁ S₂) (h₂₃ : Refines S₂ S₃) :
    Refines S₁ S₃ :=
  fun Q σ h => h₂₃ Q σ (h₁₂ Q σ h)

/-- `abort` is the bottom element of the refinement order: every command refines `abort`. -/
theorem abort_refines (S : Cmd) : Refines .abort S :=
  fun _ σ h => False.elim ((wp_abort _ σ).mp h)

/-- Exact operational characterization of refinement: `S₁ ⊑ S₂` iff on every state where `S₁`
must terminate, `S₂` also must terminate and every reachable outcome of `S₂` is already a
reachable outcome of `S₁` (demonic nondeterminism may only shrink). -/
theorem refines_iff_operational (S₁ S₂ : Cmd) :
    Refines S₁ S₂ ↔
      ∀ σ, MustTerm S₁ σ →
        MustTerm S₂ σ ∧ ∀ σ', Eval S₂ σ σ' → Eval S₁ σ σ' := by
  constructor
  · intro hRef σ hMT₁
    have hSpec : wp S₁ (fun σ' => Eval S₁ σ σ') σ :=
      (wp_iff_mustTerm_and_eval S₁ _ σ).mpr ⟨hMT₁, fun _ h => h⟩
    exact (wp_iff_mustTerm_and_eval S₂ _ σ).mp (hRef _ σ hSpec)
  · intro hOp Q σ hwp₁
    rcases (wp_iff_mustTerm_and_eval S₁ Q σ).mp hwp₁ with ⟨hMT₁, hAll₁⟩
    rcases hOp σ hMT₁ with ⟨hMT₂, hSub⟩
    exact (wp_iff_mustTerm_and_eval S₂ Q σ).mpr ⟨hMT₂, fun σ' h2 => hAll₁ σ' (hSub σ' h2)⟩

/-- Sequential composition is monotone with respect to refinement in both arguments. -/
theorem refines_seq {S₁ S₁' S₂ S₂' : Cmd}
    (h₁ : Refines S₁ S₁') (h₂ : Refines S₂ S₂') :
    Refines (.seq S₁ S₂) (.seq S₁' S₂') := by
  intro Q σ h
  rw [wp_seq] at h ⊢
  exact h₁ (wp S₂' Q) σ (wp_monotonic S₁ (fun s hs => h₂ Q s hs) σ h)

/-- Pointwise refinement of guarded command lists with identical guard expressions. -/
def GuardListRefines : List (BExpr × Cmd) → List (BExpr × Cmd) → Prop
  | [], [] => True
  | (b₁, S₁) :: gs₁, (b₂, S₂) :: gs₂ =>
      b₁ = b₂ ∧ Refines S₁ S₂ ∧ GuardListRefines gs₁ gs₂
  | _, _ => False

/-- Guard-preserving branch refinement preserves `anyGuard`. -/
theorem GuardListRefines.anyGuard_iff {gs₁ gs₂ : List (BExpr × Cmd)}
    (h : GuardListRefines gs₁ gs₂) (σ : State) :
    anyGuard gs₁ σ ↔ anyGuard gs₂ σ := by
  induction gs₁ generalizing gs₂ with
  | nil =>
    cases gs₂ with
    | nil => exact Iff.rfl
    | cons _ _ => exact False.elim h
  | cons g₁ tl₁ ih =>
    cases gs₂ with
    | nil => exact False.elim h
    | cons g₂ tl₂ =>
      rcases g₁ with ⟨b₁, S₁⟩
      rcases g₂ with ⟨b₂, S₂⟩
      rcases h with ⟨rfl, _, hTl⟩
      simp [anyGuard_cons, ih hTl]

/-- Guarded alternative `if ... fi` is monotone under branch-wise refinement. -/
theorem refines_ifFi {gs₁ gs₂ : List (BExpr × Cmd)} (h : GuardListRefines gs₁ gs₂) :
    Refines (.ifFi gs₁) (.ifFi gs₂) := by
  intro Q σ hwp
  rw [wp_ifFi] at hwp ⊢
  refine ⟨(h.anyGuard_iff σ).mp hwp.1, ?_⟩
  have aux : ∀ l₁ l₂, GuardListRefines l₁ l₂ →
      (∀ g ∈ l₁, evalBExpr g.1 σ = true → wp g.2 Q σ) →
      (∀ g ∈ l₂, evalBExpr g.1 σ = true → wp g.2 Q σ) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hR _ g hg
      cases l₂ with
      | nil => cases hg
      | cons _ _ => exact False.elim hR
    | cons g₁ tl₁ ih =>
      intro l₂ hR hB g hg hb
      cases l₂ with
      | nil => exact False.elim hR
      | cons g₂ tl₂ =>
        rcases g₁ with ⟨b₁, S₁⟩
        rcases g₂ with ⟨b₂, S₂⟩
        rcases hR with ⟨rfl, hRefS, hTl⟩
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact hRefS Q σ (hB (b₁, S₁) (List.mem_cons_self ..) hb)
        · exact ih tl₂ hTl (fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')) g hmem hb
  exact aux gs₁ gs₂ h hwp.2

/-- Guarded repetition `do ... od` is monotone under branch-wise refinement. -/
theorem refines_doOd {gs₁ gs₂ : List (BExpr × Cmd)} (h : GuardListRefines gs₁ gs₂) :
    Refines (.doOd gs₁) (.doOd gs₂) := by
  have hIter : ∀ Q k σ, wpDoIter gs₁ Q k σ → wpDoIter gs₂ Q k σ := by
    intro Q k
    induction k with
    | zero =>
      intro σ ⟨hno, hq⟩
      exact ⟨fun hA => hno ((h.anyGuard_iff σ).mpr hA), hq⟩
    | succ k ih =>
      intro σ hk
      rcases (wpDoIter_succ gs₁ Q k σ).mp hk with h0 | hIf
      · exact (wpDoIter_succ gs₂ Q k σ).mpr (Or.inl ⟨fun hA => h0.1 ((h.anyGuard_iff σ).mpr hA), h0.2⟩)
      · exact (wpDoIter_succ gs₂ Q k σ).mpr
          (Or.inr (refines_ifFi h _ σ (wp_monotonic (.ifFi gs₁) ih σ hIf)))
  intro Q σ hwp
  rw [wp_doOd] at hwp ⊢
  rcases hwp with ⟨k, hk⟩
  exact ⟨k, hIter Q k σ hk⟩

/-- **Nondeterminism Reduction Is Valid Refinement (`refines_ifFi_subset`):**
if every branch of `gs₂` appears in `gs₁` (so `gs₂` drops redundant nondeterministic branches)
and `gs₂` remains enabled whenever `gs₁` is enabled (`anyGuard gs₁ σ → anyGuard gs₂ σ`), then
`if gs₁ fi ⊑ if gs₂ fi`. -/
theorem refines_ifFi_subset {gs₁ gs₂ : List (BExpr × Cmd)}
    (hSub : ∀ g ∈ gs₂, g ∈ gs₁)
    (hCover : ∀ σ, anyGuard gs₁ σ → anyGuard gs₂ σ) :
    Refines (.ifFi gs₁) (.ifFi gs₂) := by
  intro Q σ h
  rw [wp_ifFi] at h ⊢
  exact ⟨hCover σ h.1, fun g hg hb => h.2 g (hSub g hg) hb⟩

/-- **Nondeterminism Reduction for Loops (`refines_doOd_subset`):**
dropping redundant nondeterministic branches from `do ... od` while keeping guard coverage
(`anyGuard gs₁ σ → anyGuard gs₂ σ`) validly refines the loop (`do gs₁ od ⊑ do gs₂ od`). -/
theorem refines_doOd_subset {gs₁ gs₂ : List (BExpr × Cmd)}
    (hSub : ∀ g ∈ gs₂, g ∈ gs₁)
    (hCover : ∀ σ, anyGuard gs₁ σ → anyGuard gs₂ σ) :
    Refines (.doOd gs₁) (.doOd gs₂) := by
  have hNo : ∀ σ, ¬ anyGuard gs₁ σ → ¬ anyGuard gs₂ σ := by
    intro σ hno ⟨g, hg, hb⟩
    exact hno ⟨g, hSub g hg, hb⟩
  have hIter : ∀ Q k σ, wpDoIter gs₁ Q k σ → wpDoIter gs₂ Q k σ := by
    intro Q k
    induction k with
    | zero =>
      intro σ ⟨hno, hq⟩
      exact ⟨hNo σ hno, hq⟩
    | succ k ih =>
      intro σ hk
      rcases (wpDoIter_succ gs₁ Q k σ).mp hk with h0 | hIf
      · exact (wpDoIter_succ gs₂ Q k σ).mpr (Or.inl ⟨hNo σ h0.1, h0.2⟩)
      · exact (wpDoIter_succ gs₂ Q k σ).mpr
          (Or.inr (refines_ifFi_subset hSub hCover _ σ (wp_monotonic (.ifFi gs₁) ih σ hIf)))
  intro Q σ hwp
  rw [wp_doOd] at hwp ⊢
  rcases hwp with ⟨k, hk⟩
  exact ⟨k, hIter Q k σ hk⟩

/-- **Guard-Strengthening Nondeterminism Reduction (`refines_ifFi_strengthen`):**
strengthening guards on branches while keeping overall coverage `anyGuard gs₁ σ → anyGuard gs₂ σ`
validly refines `if ... fi`. -/
theorem refines_ifFi_strengthen {gs₁ gs₂ : List (BExpr × Cmd)}
    (hCover : ∀ σ, anyGuard gs₁ σ → anyGuard gs₂ σ)
    (hDom : ∀ g₂ ∈ gs₂, ∀ σ, evalBExpr g₂.1 σ = true →
      ∃ g₁ ∈ gs₁, evalBExpr g₁.1 σ = true ∧ Refines g₁.2 g₂.2) :
    Refines (.ifFi gs₁) (.ifFi gs₂) := by
  intro Q σ h
  rw [wp_ifFi] at h ⊢
  refine ⟨hCover σ h.1, fun g₂ hg₂ hb₂ => ?_⟩
  rcases hDom g₂ hg₂ σ hb₂ with ⟨g₁, hg₁, hb₁, hRef⟩
  exact hRef Q σ (h.2 g₁ hg₁ hb₁)

/-! ## Section 5: Canonical Dijkstra 1975 Program Derivation 1 — Guarded `max(x, y)` -/

/-- Variable indices for Dijkstra's guarded `max(x, y)` program (`x = 0`, `y = 1`, `m = 2`). -/
abbrev varX : Var := 0

/-- Second input variable index `y = 1`. -/
abbrev varY : Var := 1

/-- Output variable index `m = 2`. -/
abbrev varM : Var := 2

/-- **Dijkstra's 1975 Symmetric Guarded `max(x, y)`:**
`if x ≥ y → m := x ▯ y ≥ x → m := y fi`.
Both guards are simultaneously true when `x = y`, demonstrating benign overlapping nondeterminism. -/
def maxProg : Cmd :=
  .ifFi
    [ (BExpr.ge (.var varX) (.var varY), .assign varM (.var varX))
    , (BExpr.ge (.var varY) (.var varX), .assign varM (.var varY)) ]

/-- Deterministic refinement of `maxProg` with mutually exclusive guards `x ≥ y` and `y > x`. -/
def maxDetProg : Cmd :=
  .ifFi
    [ (BExpr.ge (.var varX) (.var varY), .assign varM (.var varX))
    , (BExpr.gt (.var varY) (.var varX), .assign varM (.var varY)) ]

/-- `maxDetProg` is syntactically deterministic. -/
theorem maxDetProg_deterministic : IsDeterministic maxDetProg := by
  rw [maxDetProg, isDeterministic_ifFi]
  refine ⟨?_, ?_⟩
  · rw [MutuallyExclusiveGuards, List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro g hg σ ⟨h₁, h₂⟩
    simp only [List.mem_singleton] at hg
    subst hg
    simp only [evalBExpr_ge, evalBExpr_gt, evalAExpr_var] at h₁ h₂
    omega
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp

/-- **Total Correctness of Dijkstra's Guarded `max(x, y)`:**
from EVERY initial store `σ`, `wp maxProg (m = max x y ∧ x = σ x ∧ y = σ y) σ` holds. -/
theorem wp_maxProg_correct (σ : State) :
    wp maxProg (fun σ' => σ' varM = max (σ varX) (σ varY) ∧
      σ' varX = σ varX ∧ σ' varY = σ varY) σ := by
  rw [maxProg, wp_ifFi]
  refine ⟨?_, ?_⟩
  · by_cases hxy : σ varY ≤ σ varX
    · exact ⟨(BExpr.ge (.var varX) (.var varY), .assign varM (.var varX)),
        List.mem_cons_self .., by simp [hxy]⟩
    · exact ⟨(BExpr.ge (.var varY) (.var varX), .assign varM (.var varY)),
        List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp; omega⟩
  · intro g hg hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rw [wp_assign]
      simp only [evalBExpr_ge, evalAExpr_var] at hb
      refine ⟨?_, by simp [update, varX, varM], by simp [update, varY, varM]⟩
      simp [update, varM, Nat.max_eq_left hb]
    · rw [wp_assign]
      simp only [evalBExpr_ge, evalAExpr_var] at hb
      refine ⟨?_, by simp [update, varX, varM], by simp [update, varY, varM]⟩
      simp [update, varM, Nat.max_eq_right hb]

/-- Deterministic `maxDetProg` validly refines Dijkstra's nondeterministic `maxProg`. -/
theorem maxProg_refines_maxDetProg : Refines maxProg maxDetProg := by
  apply refines_ifFi_strengthen
  · intro σ _
    by_cases hxy : σ varY ≤ σ varX
    · exact ⟨(BExpr.ge (.var varX) (.var varY), .assign varM (.var varX)),
        List.mem_cons_self .., by simp [hxy]⟩
    · exact ⟨(BExpr.gt (.var varY) (.var varX), .assign varM (.var varY)),
        List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp; omega⟩
  · intro g₂ hg₂ σ hb₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
    rcases hg₂ with rfl | rfl
    · exact ⟨(BExpr.ge (.var varX) (.var varY), .assign varM (.var varX)),
        List.mem_cons_self .., hb₂, refines_refl _⟩
    · simp only [evalBExpr_gt, evalAExpr_var] at hb₂
      exact ⟨(BExpr.ge (.var varY) (.var varX), .assign varM (.var varY)),
        List.mem_cons_of_mem _ (List.mem_cons_self ..),
        by simp; omega, refines_refl _⟩

/-- Kernel-verified concrete execution trace of `maxProg` on `(x = 3, y = 7)` yielding `m = 7`. -/
theorem maxProg_trace_3_7 :
    (execFirst 10 maxProg (initState [(varX, 3), (varY, 7)])).map (fun σ => σ varM) = some 7 := rfl

/-- Kernel-verified choice traces of `maxProg` on `(x = 5, y = 5)` showing BOTH branch 0 and
branch 1 are executable at `x = y` and both yield `m = 5`. -/
theorem maxProg_trace_5_5_both_branches :
    (execChoice 10 [0] maxProg (initState [(varX, 5), (varY, 5)])).map (fun p => p.1 varM) = some 5 ∧
    (execChoice 10 [1] maxProg (initState [(varX, 5), (varY, 5)])).map (fun p => p.1 varM) = some 5 :=
  ⟨rfl, rfl⟩

/-! ## Section 6: Canonical Dijkstra 1975 Program Derivation 2 — Euclidean `gcd(a, b)` -/

/-- Guarded command list of Dijkstra's 1975 Euclidean subtraction GCD loop:
`x > y → x := x - y ▯ y > x → y := y - x`. -/
def gcdGuards : List (BExpr × Cmd) :=
  [ (BExpr.gt (.var varX) (.var varY), .assign varX (.sub (.var varX) (.var varY)))
  , (BExpr.gt (.var varY) (.var varX), .assign varY (.sub (.var varY) (.var varX))) ]

/-- **Dijkstra's 1975 Guarded Euclidean `gcd` Program:**
`do x > y → x := x - y ▯ y > x → y := y - x od`. -/
def gcdProg : Cmd :=
  .doOd gcdGuards

/-- `gcdProg` is syntactically deterministic (`x > y` and `y > x` are mutually exclusive). -/
theorem gcdProg_deterministic : IsDeterministic gcdProg := by
  rw [gcdProg, isDeterministic_doOd]
  refine ⟨?_, ?_⟩
  · rw [gcdGuards, MutuallyExclusiveGuards, List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro g hg σ ⟨h₁, h₂⟩
    simp only [List.mem_singleton] at hg
    subst hg
    simp only [evalBExpr_gt, evalAExpr_var] at h₁ h₂
    omega
  · intro g hg
    simp only [gcdGuards, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp

/-- Elementary subtraction invariance of `Nat.gcd` when `y < x`. -/
private theorem nat_gcd_sub_left {x y : Nat} (h : y < x) :
    Nat.gcd (x - y) y = Nat.gcd x y := by
  have hle : y ≤ x := Nat.le_of_lt h
  calc
    Nat.gcd (x - y) y = Nat.gcd (x - y + y) y := by
      rw [Nat.gcd_comm (x - y) y, Nat.gcd_comm (x - y + y) y]
      exact (Nat.gcd_add_self_right y (x - y)).symm
    _ = Nat.gcd x y := by rw [Nat.sub_add_cancel hle]

/-- Elementary subtraction invariance of `Nat.gcd` when `x < y`. -/
private theorem nat_gcd_sub_right {x y : Nat} (h : x < y) :
    Nat.gcd x (y - x) = Nat.gcd x y := by
  rw [Nat.gcd_comm x (y - x), Nat.gcd_comm x y]
  exact nat_gcd_sub_left h

/-- **Total Correctness of Dijkstra's Guarded Euclidean `gcd(a, b)` (Dijkstra 1975 §4):**
for any positive initial inputs `σ varX = a > 0` and `σ varY = b > 0`,
`wp gcdProg (fun σ' => σ' varX = Nat.gcd a b ∧ σ' varY = Nat.gcd a b) σ` holds.
Proved directly via `doOd_invariance_variant` with invariant
`Nat.gcd x y = Nat.gcd a b ∧ x > 0 ∧ y > 0` and variant `t(σ) = σ x + σ y`. -/
theorem wp_gcdProg_correct (a b : Nat) (ha : 0 < a) (hb : 0 < b) (σ : State)
    (hx : σ varX = a) (hy : σ varY = b) :
    wp gcdProg (fun σ' => σ' varX = Nat.gcd a b ∧ σ' varY = Nat.gcd a b) σ := by
  let I : Pred := fun s => Nat.gcd (s varX) (s varY) = Nat.gcd a b ∧ 0 < s varX ∧ 0 < s varY
  let t : State → Nat := fun s => s varX + s varY
  have hLoop : wp gcdProg (Pred.and I (Pred.not (anyGuard gcdGuards))) σ := by
    apply doOd_invariance_variant gcdGuards I t
    · intro g hg s ⟨hGcd, hPosX, hPosY⟩ hGuard
      simp only [gcdGuards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rw [wp_assign]
        simp only [evalBExpr_gt, evalAExpr_var] at hGuard
        simp only [evalAExpr_sub, evalAExpr_var]
        have hx' : update s varX (s varX - s varY) varX = s varX - s varY := by simp
        have hy' : update s varX (s varX - s varY) varY = s varY := by simp [varX, varY]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · simpa [hx', hy'] using (nat_gcd_sub_left hGuard).trans hGcd
        · rw [hx']; omega
        · rw [hy']; exact hPosY
        · dsimp only [t]; rw [hx', hy']; omega
      · rw [wp_assign]
        simp only [evalBExpr_gt, evalAExpr_var] at hGuard
        simp only [evalAExpr_sub, evalAExpr_var]
        have hx' : update s varY (s varY - s varX) varX = s varX := by simp [varX, varY]
        have hy' : update s varY (s varY - s varX) varY = s varY - s varX := by simp
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · simpa [hx', hy'] using (nat_gcd_sub_right hGuard).trans hGcd
        · rw [hx']; exact hPosX
        · rw [hy']; omega
        · dsimp only [t]; rw [hx', hy']; omega
    · exact ⟨by rw [hx, hy], by omega, by omega⟩
  refine wp_monotonic gcdProg ?_ σ hLoop
  intro s ⟨⟨hGcd, _, _⟩, hNoGuard⟩
  have hNotGt1 : ¬ (s varY < s varX) := by
    intro hlt
    exact hNoGuard ⟨(BExpr.gt (.var varX) (.var varY),
      .assign varX (.sub (.var varX) (.var varY))),
      List.mem_cons_self .., by simp [hlt]⟩
  have hNotGt2 : ¬ (s varX < s varY) := by
    intro hlt
    exact hNoGuard ⟨(BExpr.gt (.var varY) (.var varX),
      .assign varY (.sub (.var varY) (.var varX))),
      List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [hlt]⟩
  have hEq : s varX = s varY := by omega
  rw [hEq, Nat.gcd_self] at hGcd
  exact ⟨hEq.trans hGcd, hGcd⟩

/-- Operational corollary of `wp_gcdProg_correct`: `gcdProg` terminates from every positive
`(a, b)` state and every reachable final state satisfies `x = y = Nat.gcd a b`. -/
theorem gcdProg_eval_correct (a b : Nat) (ha : 0 < a) (hb : 0 < b) (σ : State)
    (hx : σ varX = a) (hy : σ varY = b) :
    MustTerm gcdProg σ ∧
      ∀ σ', Eval gcdProg σ σ' → σ' varX = Nat.gcd a b ∧ σ' varY = Nat.gcd a b :=
  (wp_iff_mustTerm_and_eval gcdProg _ σ).mp (wp_gcdProg_correct a b ha hb σ hx hy)

/-- Kernel-verified concrete execution trace of `gcdProg` on `(48, 18)` yielding `6`. -/
theorem gcdProg_trace_48_18 :
    (execFirst 30 gcdProg (initState [(varX, 48), (varY, 18)])).map
      (fun σ => (σ varX, σ varY)) = some (6, 6) := rfl

/-- Kernel-verified concrete execution trace of `gcdProg` on `(1071, 462)` yielding `21`. -/
theorem gcdProg_trace_1071_462 :
    (execFirst 40 gcdProg (initState [(varX, 1071), (varY, 462)])).map
      (fun σ => (σ varX, σ varY)) = some (21, 21) := rfl

/-! ## Section 7: Canonical Program Derivation 3 — Quotient–Remainder Division -/

/-- Variable index for remainder `r = 2`. -/
abbrev varR : Var := 2

/-- Variable index for quotient `q = 3`. -/
abbrev varQ : Var := 3

/-- Guarded command list of repeated-subtraction division: `r ≥ y → r := r - y; q := q + 1`. -/
def divGuards : List (BExpr × Cmd) :=
  [ (BExpr.ge (.var varR) (.var varY),
      .seq (.assign varR (.sub (.var varR) (.var varY)))
           (.assign varQ (.add (.var varQ) (.lit 1)))) ]

/-- Quotient–remainder division loop: `do r ≥ y → r := r - y; q := q + 1 od`. -/
def divLoop : Cmd :=
  .doOd divGuards

/-- Complete quotient–remainder division program: `r := x; q := 0; do r ≥ y → r := r - y; q := q + 1 od`. -/
def divProg : Cmd :=
  .seq (.assign varR (.var varX))
       (.seq (.assign varQ (.lit 0)) divLoop)

/-- `divProg` is syntactically deterministic. -/
theorem divProg_deterministic : IsDeterministic divProg := by
  simp [divProg, divLoop, divGuards, MutuallyExclusiveGuards]

/-- **Total Correctness of Quotient–Remainder Division (`wp_divProg_correct`):**
for every dividend `a : Nat` and positive divisor `b > 0`, `divProg` terminates and computes
the exact Euclidean quotient and remainder (`q = a / b`, `r = a % b`, `a = q * b + r`, `r < b`). -/
theorem wp_divProg_correct (a b : Nat) (hb : 0 < b) (σ : State)
    (hx : σ varX = a) (hy : σ varY = b) :
    wp divProg (fun σ' =>
      σ' varQ = a / b ∧ σ' varR = a % b ∧ a = σ' varQ * b + σ' varR ∧ σ' varR < b) σ := by
  rw [divProg, wp_seq, wp_assign, wp_seq, wp_assign]
  let σ₀ : State := update (update σ varR (evalAExpr (.var varX) σ)) varQ 0
  change wp divLoop _ σ₀
  let I : Pred := fun s => s varY = b ∧ a = s varQ * b + s varR
  let t : State → Nat := fun s => s varR
  have hLoop : wp divLoop (Pred.and I (Pred.not (anyGuard divGuards))) σ₀ := by
    apply doOd_invariance_variant divGuards I t
    · intro g hg s ⟨hY, hEq⟩ hGuard
      simp only [divGuards, List.mem_singleton] at hg
      subst hg
      simp only [evalBExpr_ge, evalAExpr_var] at hGuard
      rw [wp_seq, wp_assign, wp_assign]
      simp only [evalAExpr_sub, evalAExpr_add, evalAExpr_var, evalAExpr_lit]
      have hy1 : update (update s varR (s varR - s varY)) varQ
          (update s varR (s varR - s varY) varQ + 1) varY = b := by
        simp [update, varY, varQ, varR, hY]
      have hq1 : update (update s varR (s varR - s varY)) varQ
          (update s varR (s varR - s varY) varQ + 1) varQ = s varQ + 1 := by
        simp [update, varQ, varR]
      have hr1 : update (update s varR (s varR - s varY)) varQ
          (update s varR (s varR - s varY) varQ + 1) varR = s varR - b := by
        simp [update, varQ, varR, hY]
      refine ⟨⟨hy1, ?_⟩, ?_⟩
      · rw [hq1, hr1, Nat.add_mul, Nat.one_mul]
        rw [hY] at hGuard
        omega
      · dsimp only [t]
        rw [hr1]
        rw [hY] at hGuard
        omega
    · refine ⟨?_, ?_⟩
      · simp [σ₀, update, varY, varQ, varR, hy]
      · simp [σ₀, update, varQ, varR, hx]
  refine wp_monotonic divLoop ?_ σ₀ hLoop
  intro s ⟨⟨hY, hEq⟩, hNoGuard⟩
  have hLt : s varR < b := by
    by_contra hGe
    have hle : s varY ≤ s varR := by omega
    exact hNoGuard ⟨(BExpr.ge (.var varR) (.var varY),
      .seq (.assign varR (.sub (.var varR) (.var varY)))
           (.assign varQ (.add (.var varQ) (.lit 1)))),
      List.mem_cons_self .., by simp [hle]⟩
  have hDiv : a / b = s varQ := by
    rw [hEq, Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hLt, Nat.zero_add]
  have hMod : a % b = s varR := by
    rw [hEq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLt]
  exact ⟨hDiv.symm, hMod.symm, hEq, hLt⟩

/-- Kernel-verified concrete execution trace of `divProg` on `(47, 5)` yielding `(q = 9, r = 2)`. -/
theorem divProg_trace_47_5 :
    (execFirst 40 divProg (initState [(varX, 47), (varY, 5)])).map
      (fun σ => (σ varQ, σ varR)) = some (9, 2) := rfl

/-- Kernel-verified concrete execution trace of `divProg` on `(100, 7)` yielding `(q = 14, r = 2)`. -/
theorem divProg_trace_100_7 :
    (execFirst 60 divProg (initState [(varX, 100), (varY, 7)])).map
      (fun σ => (σ varQ, σ varR)) = some (14, 2) := rfl

/-- **Flagship Theorem 3 (`dijkstra75_completeness_refinement_and_derivations`):**
packages operational completeness of `wp` and `wlp`, Dijkstra's loop invariance–variant
theorem, refinement congruence and nondeterminism reduction, and the three verified canonical
`GCL` program derivations (`max`, `gcd`, and quotient–remainder division) with kernel-checked
traces. -/
theorem dijkstra75_completeness_refinement_and_derivations :
    (∀ S Q σ, wp S Q σ ↔ MustTerm S σ ∧ ∀ σ', Eval S σ σ' → Q σ') ∧
    (∀ S Q σ, wlp S Q σ ↔ ∀ σ', Eval S σ σ' → Q σ') ∧
    (∀ gs I (t : State → Nat),
      (∀ g ∈ gs, ∀ σ, I σ → evalBExpr g.1 σ = true →
        wp g.2 (fun σ' => I σ' ∧ t σ' < t σ) σ) →
      Pred.entails I (wp (.doOd gs) (Pred.and I (Pred.not (anyGuard gs))))) ∧
    (Refines maxProg maxDetProg ∧
     (∀ σ, wp maxProg (fun σ' => σ' varM = max (σ varX) (σ varY) ∧
       σ' varX = σ varX ∧ σ' varY = σ varY) σ) ∧
     (∀ a b, 0 < a → 0 < b → ∀ σ, σ varX = a → σ varY = b →
       wp gcdProg (fun σ' => σ' varX = Nat.gcd a b ∧ σ' varY = Nat.gcd a b) σ) ∧
     (∀ a b, 0 < b → ∀ σ, σ varX = a → σ varY = b →
       wp divProg (fun σ' =>
         σ' varQ = a / b ∧ σ' varR = a % b ∧ a = σ' varQ * b + σ' varR ∧ σ' varR < b) σ)) :=
  ⟨wp_iff_mustTerm_and_eval,
   wlp_iff_forall_eval,
   doOd_invariance_variant,
   ⟨maxProg_refines_maxDetProg,
    wp_maxProg_correct,
    wp_gcdProg_correct,
    wp_divProg_correct⟩⟩

end PNP.Dijkstra75

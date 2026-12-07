/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Plotkin75CBVLambdaCore
import PNP.Plotkin75CPSTranslationCore

/-!
# Plotkin (1975) CPS Simulation, Evaluation-Order Indifference, and Sharpness Separations

This module establishes the two central operational and equational theorems of Section 6 of
Gordon D. Plotkin, *"Call-by-name, call-by-value and the `λ`-calculus"*, *Theoretical Computer
Science* **1**(2):125–159 (December 1975), `doi:10.1016/0304-3975(75)90017-1`, together with
strict CBV-vs.-CBN and `λ_v`-vs.-`λ_β` separation witnesses and kernel-checked evaluation traces:

## Contents

1. **Flagship Theorem 2 (Plotkin 1975 Simulation & Adequacy Theorems):**
   - **CBV CPS Equational Simulation (`plotkin75_cpsV_simulation_beta`):**
     If `BetaVConv M N`, then `BetaConv (cpsV M) (cpsV N)` AND `BetaVConv (cpsV M) (cpsV N)`.
   - **CBV CPS Operational Simulation (`plotkin75_cpsV_simulation_eval`):**
     If `EvalV M V`, then `EvalN (app (cpsV M) idTerm) (psiV V)` AND
     `EvalV (app (cpsV M) idTerm) (psiV V)`.
   - **CBN CPS Operational Simulation (`plotkin75_cpsN_simulation_eval`):**
     For every closed `M`, if `EvalN M V`, then `EvalV (app (cpsN M) idTerm) (psiN V)` AND
     `EvalN (app (cpsN M) idTerm) (psiN V)` (proved via the general abstraction version
     `plotkin75_cpsN_simulation_eval_lam`).
   - **Step-Counting Reflection & Full Adequacy (`plotkin75_cpsV_adequacy`,
     `plotkin75_cpsN_adequacy`):** Using closed-term progress (`closed_evalV_progress`,
     `closed_evalN_progress`) and strictly non-empty (`≥ 1`-step) colon simulation, proves the
     exact bidirectional equivalences:
     - `EvalN (app (cpsV M) idTerm) W ↔ ∃ V, EvalV M V ∧ W = psiV V` (and for `EvalV`),
     - `EvalV (app (cpsN M) idTerm) W ↔ ∃ V, EvalN M V ∧ W = psiN V` (and for `EvalN`).
2. **Flagship Theorem 3 (Plotkin 1975 Evaluation-Order Indifference Theorem):**
   - **`plotkin75_indifference_theorem`:** For every term `M` (and specifically every closed `M`)
     and every result `W`,
     - `EvalN (app (cpsV M) idTerm) W ↔ EvalV (app (cpsV M) idTerm) W`, and
     - `EvalN (app (cpsN M) idTerm) W ↔ EvalV (app (cpsN M) idTerm) W`,
     and moreover full `BetaStar` and `BetaVStar` coincide on both `app (cpsV M) idTerm` and
     `app (cpsN M) idTerm`, showing that CPS renders evaluation order completely observable-indifferent.
3. **Sharpness Separations (Plotkin 1975 §3 & §6) and Concrete Traces:**
   - **Strict CBV vs. CBN Termination Separation (`plotkin75_cbv_cbn_termination_separation`):**
     Exhibits `constIdOmega = (λx. λy. y) Ω`, proving `EvalN constIdOmega idTerm` terminates in one
     step while `¬ ∃ V, EvalV constIdOmega V` diverges — and shows CPS flips the host strategy:
     `app (cpsN constIdOmega) idTerm` terminates under **CBV** (`EvalV`), while
     `app (cpsV constIdOmega) idTerm` diverges under **CBN** (`EvalN`)!
   - **Strict `λ_v` vs. `λ_β` Equational Separation (`plotkin75_lambda_v_vs_beta_separation`):**
     Proves `BetaConv constIdOmega idTerm` holds in full `λ_β`, whereas
     `¬ BetaVConv constIdOmega idTerm` in `λ_v` (using Flagship Theorem 1, `λ_v` Church–Rosser).
   - **Failure of Naive Substitution Without CPS (`plotkin75_naive_subst_failure_without_cps`):**
     Proves that `BetaVStep` and `BetaVConv` are not closed under arbitrary non-value substitution
     (`BetaVStep (I x) x`, yet `¬ BetaVConv (I Ω) Ω`), and that naive `subst0 (psiV Ω)` fails to
     commute with `cpsV` on `var 0` (unlike `cpsN_subst0`).
   - **Concrete Kernel-Checked Traces (`plotkin75_concrete_cps_traces`):**
     Verified by `rfl` / `decide` via `evalVFuel` and `evalNFuel` on `idTerm`, `K I`, Church
     numerals `churchZero`/`churchOne`/`churchTwo`, `((λx. x) (λy. y))`, and `cpsN constIdOmega`.

## Prior Art

The simulation, adequacy, and indifference theorems follow G. D. Plotkin (1975, §6), building on
M. J. Fischer (1972) and J. C. Reynolds (1972); related equational correspondences were studied by
A. Sabry and M. Felleisen (1992) and O. Danvy and A. Filinski (1992), and mechanized in Coq, Agda,
Isabelle/HOL, and Lean.
-/

namespace PNP.Plotkin75SimulationIndifferenceTheorem

open PNP.Plotkin75CBVLambdaCore
open PNP.Plotkin75CPSTranslationCore

/-! ## Section 1: Flagship Theorem 2 — Plotkin 1975 CPS Simulation Theorems -/

/-- **Flagship Theorem 2a (CBV CPS Equational Simulation — Plotkin 1975 Theorem 6.1):**
Every `λ_v`-conversion `BetaVConv M N` is preserved by `cpsV` under BOTH full `λ_β` (`BetaConv`)
and full `λ_v` (`BetaVConv`). -/
theorem plotkin75_cpsV_simulation_beta {M N : Term} (h : BetaVConv M N) :
    BetaConv (cpsV M) (cpsV N) ∧ BetaVConv (cpsV M) (cpsV N) := by
  have hv : BetaVConv (cpsV M) (cpsV N) :=
    h.lift cpsV (fun _ _ hs => cpsV_sim_betaVStep_betaVConv hs)
  exact ⟨hv.toBetaConv, hv⟩

/-- Multi-step corollary: `BetaVStar M N` implies `BetaConv (cpsV M) (cpsV N)` and
`BetaVConv (cpsV M) (cpsV N)`. -/
theorem plotkin75_cpsV_simulation_betaStar {M N : Term} (h : BetaVStar M N) :
    BetaConv (cpsV M) (cpsV N) ∧ BetaVConv (cpsV M) (cpsV N) :=
  plotkin75_cpsV_simulation_beta h.toEquivClos

/-- **Flagship Theorem 2b (CBV CPS Operational Simulation — Plotkin 1975 Theorem 6.2):**
If `EvalV M V`, then `app (cpsV M) idTerm` evaluates to `psiV V` under BOTH weak Call-by-Name
(`EvalN`) and weak Call-by-Value (`EvalV`). Holds for arbitrary (open or closed) terms `M`. -/
theorem plotkin75_cpsV_simulation_eval {M V : Term} (h : EvalV M V) :
    EvalN (.app (cpsV M) idTerm) (psiV V) ∧ EvalV (.app (cpsV M) idTerm) (psiV V) := by
  rcases h with ⟨hstar, hV⟩
  have h1 : EvalVStar (.app (cpsV M) idTerm) (colonV M idTerm) :=
    cpsV_app_to_colonV_evalV M (isVal_lam _)
  have h2 : EvalVStar (colonV M idTerm) (colonV V idTerm) :=
    colonV_sim_evalVStar_evalV hstar (isVal_lam _)
  have h3 : EvalVStep (colonV V idTerm) (psiV V) := by
    rw [colonV_eq_of_isVal hV idTerm]
    exact EvalVStep.betaV (.var 0) (psiV V) (isVal_psiV hV)
  have hEvalV : EvalV (.app (cpsV M) idTerm) (psiV V) :=
    ⟨((h1.trans h2).tail h3), isVal_psiV hV⟩
  have hAll : AllArgsVal (.app (cpsV M) idTerm) :=
    ⟨allArgsVal_cpsV M, allArgsVal_idTerm, isVal_lam _⟩
  exact ⟨hAll.evalN_iff_evalV.mpr hEvalV, hEvalV⟩

/-- Abstraction-target version of CBN CPS Operational Simulation: whenever `EvalN M (.lam body)`,
`app (cpsN M) idTerm` evaluates to `psiN (.lam body)` under BOTH weak CBV and weak CBN. -/
theorem plotkin75_cpsN_simulation_eval_lam {M body : Term} (h : EvalN M (.lam body)) :
    EvalV (.app (cpsN M) idTerm) (psiN (.lam body)) ∧
    EvalN (.app (cpsN M) idTerm) (psiN (.lam body)) := by
  rcases h with ⟨hstar, _⟩
  have h1 : EvalVStar (.app (cpsN M) idTerm) (colonN M idTerm) :=
    cpsN_app_to_colonN_evalV M (isVal_lam _)
  have h2 : EvalVStar (colonN M idTerm) (colonN (.lam body) idTerm) :=
    colonN_sim_evalNStar_evalV hstar (isVal_lam _)
  have h3 : EvalVStep (colonN (.lam body) idTerm) (psiN (.lam body)) := by
    exact EvalVStep.betaV (.var 0) (psiN (.lam body)) (isVal_lam _)
  have hEvalV : EvalV (.app (cpsN M) idTerm) (psiN (.lam body)) :=
    ⟨((h1.trans h2).tail h3), isVal_lam _⟩
  have hAll : AllArgsVal (.app (cpsN M) idTerm) :=
    ⟨allArgsVal_cpsN M, allArgsVal_idTerm, isVal_lam _⟩
  exact ⟨hEvalV, hAll.evalN_iff_evalV.mpr hEvalV⟩

/-- **Flagship Theorem 2c (CBN CPS Operational Simulation — Plotkin 1975 Theorem 6.3):**
For every closed program `M`, if `EvalN M V`, then `app (cpsN M) idTerm` evaluates to `psiN V`
under BOTH weak Call-by-Value (`EvalV`) and weak Call-by-Name (`EvalN`). -/
theorem plotkin75_cpsN_simulation_eval {M V : Term} (hClosed : Closed M) (h : EvalN M V) :
    EvalV (.app (cpsN M) idTerm) (psiN V) ∧ EvalN (.app (cpsN M) idTerm) (psiN V) := by
  have hClosedV : Closed V := h.1.toBetaStar.closedAt hClosed
  obtain ⟨body, rfl⟩ := closed_isVal_is_lam hClosedV h.2
  exact plotkin75_cpsN_simulation_eval_lam h

/-! ## Section 2: Step-Counted Reflection & Full Adequacy for Closed Terms -/

/-- Exact `n`-step deterministic reduction relation `StepN R n a b`. -/
inductive StepN {α : Type} (R : α → α → Prop) : Nat → α → α → Prop where
  -- Zero steps.
  | zero (a : α) : StepN R 0 a a
  -- One step followed by `n` steps.
  | succ {n : Nat} {a b c : α} : R a b → StepN R n b c → StepN R (n + 1) a c

/-- Transitivity of `StepN`: concatenating `m` steps and `n` steps gives `m + n` steps. -/
theorem StepN.trans {α : Type} {R : α → α → Prop} {m n : Nat} {a b c : α}
    (h1 : StepN R m a b) (h2 : StepN R n b c) : StepN R (m + n) a c := by
  induction h1 with
  | zero _ => simpa [Nat.zero_add] using h2
  | succ hab _ ih =>
    rw [Nat.succ_add]
    exact .succ hab (ih h2)

/-- Every `ReflTrans R a b` has some concrete step count `n : Nat`. -/
theorem reflTrans_toStepN {α : Type} {R : α → α → Prop} {a b : α} (h : ReflTrans R a b) :
    ∃ n, StepN R n a b := by
  induction h with
  | refl x => exact ⟨0, .zero x⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hab hn⟩

/-- A normal form reduces only to itself under `StepN R`. -/
theorem StepN.eq_of_isNormalForm {α : Type} {R : α → α → Prop} {n : Nat} {a b : α}
    (h : StepN R n a b) (ha : IsNormalForm R a) : a = b := by
  cases h with
  | zero _ => rfl
  | succ hab _ => exact False.elim (ha _ hab)

/-- Deterministic prefix cancellation: if `R` is deterministic and `a` reaches a normal form `w`
in `n` steps while also stepping to `b` in `k` steps, then `k ≤ n` and `b` reaches `w` in
`n - k` steps. -/
theorem StepN.det_suffix {α : Type} {R : α → α → Prop} {k n : Nat} {a b w : α}
    (hab : StepN R k a b) (haw : StepN R n a w)
    (hdet : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) (hw : IsNormalForm R w) :
    k ≤ n ∧ StepN R (n - k) b w := by
  induction hab generalizing n with
  | zero x => exact ⟨Nat.zero_le n, by simpa using haw⟩
  | succ hstep1 hrest ih =>
    cases haw with
    | zero _ => exact False.elim (hw _ hstep1)
    | succ hstep2 haw' =>
      rw [hdet _ _ _ hstep1 hstep2] at ih
      obtain ⟨hle, hsuf⟩ := ih haw'
      exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hsuf⟩

/-- Closed-term progress for weak CBV (`EvalVStep`): every closed term is either a value or
takes an `EvalVStep`. -/
theorem closed_evalV_progress {M : Term} (hc : Closed M) :
    IsVal M ∨ ∃ M', EvalVStep M M' := by
  induction M with
  | var n => exact False.elim (Nat.not_lt_zero n hc)
  | lam _ => exact Or.inl (isVal_lam _)
  | app A B ihA ihB =>
    rcases ihA hc.1 with hAVal | ⟨A', hAstep⟩
    · rcases ihB hc.2 with hBVal | ⟨B', hBstep⟩
      · obtain ⟨body, rfl⟩ := closed_isVal_is_lam hc.1 hAVal
        exact Or.inr ⟨subst0 B body, .betaV body B hBVal⟩
      · exact Or.inr ⟨.app A B', .appR hAVal hBstep⟩
    · exact Or.inr ⟨.app A' B, .appL hAstep⟩

/-- Closed-term progress for weak CBN (`EvalNStep`): every closed term is either a value or
takes an `EvalNStep`. -/
theorem closed_evalN_progress {M : Term} (hc : Closed M) :
    IsVal M ∨ ∃ M', EvalNStep M M' := by
  induction M with
  | var n => exact False.elim (Nat.not_lt_zero n hc)
  | lam _ => exact Or.inl (isVal_lam _)
  | app A B ihA _ =>
    rcases ihA hc.1 with hAVal | ⟨A', hAstep⟩
    · obtain ⟨body, rfl⟩ := closed_isVal_is_lam hc.1 hAVal
      exact Or.inr ⟨subst0 B body, .betaN body B⟩
    · exact Or.inr ⟨.app A' B, .appL hAstep⟩

/-- Strictly positive step count (`k ≥ 1`) for one-step weak CBV colon simulation under `EvalVStep`. -/
theorem colonV_sim_evalVStep_stepN_pos {M M' : Term} (h : EvalVStep M M')
    {K : Term} (hK : IsVal K) :
    ∃ k, 1 ≤ k ∧ StepN EvalVStep k (colonV M K) (colonV M' K) := by
  induction h generalizing K with
  | betaV body V hV =>
    let fnVal : Term := .lam (cpsV body)
    let innerK : Term := .lam (.app (.app (shift1 fnVal) (.var 0)) (shift1 K))
    have h1 : colonV (.app (.lam body) V) K = .app innerK (psiV V) := by
      rw [colonV_app_of_isVal (isVal_lam body), colonV_eq_of_isVal hV]
      rfl
    rw [h1]
    have h2 : EvalVStep (.app innerK (psiV V)) (.app (.app fnVal (psiV V)) K) := by
      have heq : subst0 (psiV V) (.app (.app (shift1 fnVal) (.var 0)) (shift1 K)) =
          .app (.app fnVal (psiV V)) K := by
        simp only [subst0_app, subst0_shift1]
        rfl
      rw [← heq]
      exact EvalVStep.betaV _ (psiV V) (isVal_psiV hV)
    have h3 : EvalVStep (.app (.app fnVal (psiV V)) K) (.app (cpsV (subst0 V body)) K) := by
      rw [← cpsV_subst0 hV body]
      exact .appL (.betaV (cpsV body) (psiV V) (isVal_psiV hV))
    obtain ⟨m, hm⟩ := reflTrans_toStepN (cpsV_app_to_colonV_evalV (subst0 V body) hK)
    exact ⟨m + 2, Nat.le_add_left 1 (m + 1), .succ h2 (.succ h3 hm)⟩
  | @appL P P' N hP ih =>
    cases P with
    | var _ => exact False.elim (hP.not_of_isVal (isVal_var _))
    | lam _ => exact False.elim (hP.not_of_isVal (isVal_lam _))
    | app P₁ P₂ =>
      let K_N : Term :=
        .lam (.app (shift1 (cpsV N)) (.lam (.app (.app (.var 1) (.var 0)) (shift2 K))))
      obtain ⟨k, hk, hsteps⟩ := ih (K := K_N) (isVal_lam _)
      cases P' with
      | app P₁' P₂' => exact ⟨k, hk, hsteps⟩
      | var n =>
        obtain ⟨m, hm⟩ := reflTrans_toStepN (colonV_val_app_admin_evalV (isVal_var n) N K)
        exact ⟨k + m, Nat.le_trans hk (Nat.le_add_right k m), hsteps.trans hm⟩
      | lam body =>
        obtain ⟨m, hm⟩ := reflTrans_toStepN (colonV_val_app_admin_evalV (isVal_lam body) N K)
        exact ⟨k + m, Nat.le_trans hk (Nat.le_add_right k m), hsteps.trans hm⟩
  | @appR V N N' hV _ ih =>
    rw [colonV_app_of_isVal hV, colonV_app_of_isVal hV]
    exact ih (isVal_lam _)

/-- Strictly positive step count (`k ≥ 1`) for one-step weak CBN colon simulation under `EvalVStep`. -/
theorem colonN_sim_evalNStep_stepN_pos {M M' : Term} (h : EvalNStep M M')
    {K : Term} (hK : IsVal K) :
    ∃ k, 1 ≤ k ∧ StepN EvalVStep k (colonN M K) (colonN M' K) := by
  induction h generalizing K with
  | betaN body N =>
    let fnVal : Term := .lam (cpsN body)
    have h1 :
        EvalVStep (colonN (.app (.lam body) N) K) (.app (.app fnVal (cpsN N)) K) := by
      have heq : subst0 fnVal (.app (.app (.var 0) (shift1 (cpsN N))) (shift1 K)) =
          .app (.app fnVal (cpsN N)) K := by
        simp only [subst0_app, subst0_shift1]
        rfl
      rw [← heq]
      exact EvalVStep.betaV _ fnVal (isVal_lam _)
    have h2 :
        EvalVStep (.app (.app fnVal (cpsN N)) K) (.app (cpsN (subst0 N body)) K) := by
      rw [← cpsN_subst0 N body]
      exact .appL (.betaV (cpsN body) (cpsN N) (isVal_cpsN N))
    obtain ⟨m, hm⟩ := reflTrans_toStepN (cpsN_app_to_colonN_evalV (subst0 N body) hK)
    exact ⟨m + 2, Nat.le_add_left 1 (m + 1), .succ h1 (.succ h2 hm)⟩
  | appL _ ih =>
    exact ih (isVal_lam _)

/-- Reflection lemma for `colonV`: if `M` is closed and `colonV M idTerm` evaluates to a value `W`
in at most `n` `EvalVStep`s, then `M` evaluates under `EvalV` to some value `V` with `W = psiV V`. -/
theorem colonV_reflect_evalV_aux :
    ∀ n (M W : Term), Closed M → IsVal W →
      (∃ m, m ≤ n ∧ StepN EvalVStep m (colonV M idTerm) W) →
      ∃ V, EvalV M V ∧ W = psiV V := by
  intro n
  induction n with
  | zero =>
    intro M W hc hW ⟨m, hm, hsteps⟩
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    cases hsteps with
    | zero _ =>
      rcases closed_evalV_progress hc with hMVal | ⟨M', hstep⟩
      · rw [colonV_eq_of_isVal hMVal idTerm] at hW
        exact False.elim hW
      · obtain ⟨k, hk, hpos⟩ := colonV_sim_evalVStep_stepN_pos hstep (K := idTerm) (isVal_lam _)
        have hnf : IsNormalForm EvalVStep (colonV M idTerm) := fun _ hs => hs.not_of_isVal hW
        obtain ⟨hle, _⟩ := hpos.det_suffix (.zero _) (fun _ _ _ => EvalVStep.det) hnf
        exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hk hle))
  | succ n ih =>
    intro M W hc hW ⟨m, hm, hsteps⟩
    rcases closed_evalV_progress hc with hMVal | ⟨M', hstep⟩
    · refine ⟨M, ⟨.refl M, hMVal⟩, ?_⟩
      have h1 : EvalVStep (colonV M idTerm) (psiV M) := by
        rw [colonV_eq_of_isVal hMVal idTerm]
        exact EvalVStep.betaV (.var 0) (psiV M) (isVal_psiV hMVal)
      have hnf : IsNormalForm EvalVStep W := fun _ hs => hs.not_of_isVal hW
      obtain ⟨_, hsuf⟩ := (StepN.succ h1 (.zero _)).det_suffix hsteps
        (fun _ _ _ => EvalVStep.det) hnf
      exact (hsuf.eq_of_isNormalForm (fun _ hbad => hbad.not_of_isVal (isVal_psiV hMVal))).symm
    · obtain ⟨k, hk, hpos⟩ := colonV_sim_evalVStep_stepN_pos hstep (K := idTerm) (isVal_lam _)
      have hnf : IsNormalForm EvalVStep W := fun _ hs => hs.not_of_isVal hW
      obtain ⟨_, hsuf⟩ := hpos.det_suffix hsteps (fun _ _ _ => EvalVStep.det) hnf
      have hc' : Closed M' := hstep.toBetaVStep.closedAt hc
      have hlt : m - k ≤ n := Nat.sub_le_of_le_add (Nat.le_trans hm (Nat.add_le_add_left hk n))
      obtain ⟨V, ⟨hstar', hV⟩, hEq⟩ := ih M' W hc' hW ⟨m - k, hlt, hsuf⟩
      exact ⟨V, ⟨.head hstep hstar', hV⟩, hEq⟩

/-- Reflection lemma for `colonN`: if `M` is closed and `colonN M idTerm` evaluates to a value `W`
in at most `n` `EvalVStep`s, then `M` evaluates under `EvalN` to some value `V` with `W = psiN V`. -/
theorem colonN_reflect_evalV_aux :
    ∀ n (M W : Term), Closed M → IsVal W →
      (∃ m, m ≤ n ∧ StepN EvalVStep m (colonN M idTerm) W) →
      ∃ V, EvalN M V ∧ W = psiN V := by
  intro n
  induction n with
  | zero =>
    intro M W hc hW ⟨m, hm, hsteps⟩
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    cases hsteps with
    | zero _ =>
      rcases closed_evalN_progress hc with hMVal | ⟨M', hstep⟩
      · obtain ⟨body, rfl⟩ := closed_isVal_is_lam hc hMVal
        exact False.elim hW
      · obtain ⟨k, hk, hpos⟩ := colonN_sim_evalNStep_stepN_pos hstep (K := idTerm) (isVal_lam _)
        have hnf : IsNormalForm EvalVStep (colonN M idTerm) := fun _ hs => hs.not_of_isVal hW
        obtain ⟨hle, _⟩ := hpos.det_suffix (.zero _) (fun _ _ _ => EvalVStep.det) hnf
        exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hk hle))
  | succ n ih =>
    intro M W hc hW ⟨m, hm, hsteps⟩
    rcases closed_evalN_progress hc with hMVal | ⟨M', hstep⟩
    · obtain ⟨body, rfl⟩ := closed_isVal_is_lam hc hMVal
      refine ⟨.lam body, ⟨.refl _, isVal_lam body⟩, ?_⟩
      have h1 : EvalVStep (colonN (.lam body) idTerm) (psiN (.lam body)) :=
        EvalVStep.betaV (.var 0) (psiN (.lam body)) (isVal_lam _)
      have hnf : IsNormalForm EvalVStep W := fun _ hs => hs.not_of_isVal hW
      obtain ⟨_, hsuf⟩ := (StepN.succ h1 (.zero _)).det_suffix hsteps
        (fun _ _ _ => EvalVStep.det) hnf
      exact (hsuf.eq_of_isNormalForm (fun _ hbad => hbad.not_of_isVal (isVal_lam _))).symm
    · obtain ⟨k, hk, hpos⟩ := colonN_sim_evalNStep_stepN_pos hstep (K := idTerm) (isVal_lam _)
      have hnf : IsNormalForm EvalVStep W := fun _ hs => hs.not_of_isVal hW
      obtain ⟨_, hsuf⟩ := hpos.det_suffix hsteps (fun _ _ _ => EvalVStep.det) hnf
      have hc' : Closed M' := hstep.toBetaStep.closedAt hc
      have hlt : m - k ≤ n := Nat.sub_le_of_le_add (Nat.le_trans hm (Nat.add_le_add_left hk n))
      obtain ⟨V, ⟨hstar', hV⟩, hEq⟩ := ih M' W hc' hW ⟨m - k, hlt, hsuf⟩
      exact ⟨V, ⟨.head hstep hstar', hV⟩, hEq⟩

/-- **Full CBV CPS Adequacy (Plotkin 1975 Theorem 6.2, both directions):**
For every closed `M` and term `W`, `app (cpsV M) idTerm` evaluates to `W` under weak CBN (or weak
CBV) if and only if `M` evaluates under weak CBV to some value `V` with `W = psiV V`. -/
theorem plotkin75_cpsV_adequacy {M : Term} (hc : Closed M) (W : Term) :
    (EvalN (.app (cpsV M) idTerm) W ↔ ∃ V, EvalV M V ∧ W = psiV V) ∧
    (EvalV (.app (cpsV M) idTerm) W ↔ ∃ V, EvalV M V ∧ W = psiV V) := by
  have hAll : AllArgsVal (.app (cpsV M) idTerm) :=
    ⟨allArgsVal_cpsV M, allArgsVal_idTerm, isVal_lam _⟩
  have hiffV : EvalV (.app (cpsV M) idTerm) W ↔ ∃ V, EvalV M V ∧ W = psiV V := by
    constructor
    · intro ⟨hstar, hW⟩
      obtain ⟨n, hsteps⟩ := reflTrans_toStepN hstar
      obtain ⟨k, hk⟩ := reflTrans_toStepN (cpsV_app_to_colonV_evalV M (isVal_lam _))
      have hnf : IsNormalForm EvalVStep W := fun _ hs => hs.not_of_isVal hW
      obtain ⟨_, hsuf⟩ := hk.det_suffix hsteps (fun _ _ _ => EvalVStep.det) hnf
      exact colonV_reflect_evalV_aux (n - k) M W hc hW ⟨n - k, Nat.le_refl _, hsuf⟩
    · rintro ⟨V, hEval, rfl⟩
      exact (plotkin75_cpsV_simulation_eval hEval).2
  exact ⟨hAll.evalN_iff_evalV.trans hiffV, hiffV⟩

/-- **Full CBN CPS Adequacy (Plotkin 1975 Theorem 6.3, both directions):**
For every closed `M` and term `W`, `app (cpsN M) idTerm` evaluates to `W` under weak CBV (or weak
CBN) if and only if `M` evaluates under weak CBN to some value `V` with `W = psiN V`. -/
theorem plotkin75_cpsN_adequacy {M : Term} (hc : Closed M) (W : Term) :
    (EvalV (.app (cpsN M) idTerm) W ↔ ∃ V, EvalN M V ∧ W = psiN V) ∧
    (EvalN (.app (cpsN M) idTerm) W ↔ ∃ V, EvalN M V ∧ W = psiN V) := by
  have hAll : AllArgsVal (.app (cpsN M) idTerm) :=
    ⟨allArgsVal_cpsN M, allArgsVal_idTerm, isVal_lam _⟩
  have hiffV : EvalV (.app (cpsN M) idTerm) W ↔ ∃ V, EvalN M V ∧ W = psiN V := by
    constructor
    · intro ⟨hstar, hW⟩
      obtain ⟨n, hsteps⟩ := reflTrans_toStepN hstar
      obtain ⟨k, hk⟩ := reflTrans_toStepN (cpsN_app_to_colonN_evalV M (isVal_lam _))
      have hnf : IsNormalForm EvalVStep W := fun _ hs => hs.not_of_isVal hW
      obtain ⟨_, hsuf⟩ := hk.det_suffix hsteps (fun _ _ _ => EvalVStep.det) hnf
      exact colonN_reflect_evalV_aux (n - k) M W hc hW ⟨n - k, Nat.le_refl _, hsuf⟩
    · rintro ⟨V, hEval, rfl⟩
      exact (plotkin75_cpsN_simulation_eval hc hEval).1
  exact ⟨hiffV, hAll.evalN_iff_evalV.trans hiffV⟩

/-! ## Section 3: Flagship Theorem 3 — Evaluation-Order Indifference Theorem -/

/-- General continuation-parameterized Evaluation-Order Indifference: for any term `M` and any
value continuation `K` satisfying `AllArgsVal K`, weak CBN and weak CBV evaluation (as well as
full `BetaStar` and `BetaVStar`) coincide identically on `app (cpsV M) K` and `app (cpsN M) K`. -/
theorem plotkin75_indifference_general (M : Term) {K : Term} (hK : AllArgsVal K) (hKVal : IsVal K)
    (W : Term) :
    (EvalN (.app (cpsV M) K) W ↔ EvalV (.app (cpsV M) K) W) ∧
    (EvalN (.app (cpsN M) K) W ↔ EvalV (.app (cpsN M) K) W) ∧
    (BetaStar (.app (cpsV M) K) W ↔ BetaVStar (.app (cpsV M) K) W) ∧
    (BetaStar (.app (cpsN M) K) W ↔ BetaVStar (.app (cpsN M) K) W) := by
  have hV : AllArgsVal (.app (cpsV M) K) := ⟨allArgsVal_cpsV M, hK, hKVal⟩
  have hN : AllArgsVal (.app (cpsN M) K) := ⟨allArgsVal_cpsN M, hK, hKVal⟩
  exact ⟨hV.evalN_iff_evalV, hN.evalN_iff_evalV, hV.betaStar_iff_betaVStar, hN.betaStar_iff_betaVStar⟩

/-- **Flagship Theorem 3 (Plotkin 1975 Evaluation-Order Indifference Theorem):**
For every closed term `M` and every candidate result `W`:
1. `EvalN (app (cpsV M) idTerm) W ↔ EvalV (app (cpsV M) idTerm) W`,
2. `EvalN (app (cpsN M) idTerm) W ↔ EvalV (app (cpsN M) idTerm) W`,
3. `BetaStar (app (cpsV M) idTerm) W ↔ BetaVStar (app (cpsV M) idTerm) W`,
4. `BetaStar (app (cpsN M) idTerm) W ↔ BetaVStar (app (cpsN M) idTerm) W`.

Thus Plotkin's CBV and CBN CPS translations render evaluation order completely unobservable. -/
theorem plotkin75_indifference_theorem (M : Term) (_hClosed : Closed M) (W : Term) :
    (EvalN (.app (cpsV M) idTerm) W ↔ EvalV (.app (cpsV M) idTerm) W) ∧
    (EvalN (.app (cpsN M) idTerm) W ↔ EvalV (.app (cpsN M) idTerm) W) ∧
    (BetaStar (.app (cpsV M) idTerm) W ↔ BetaVStar (.app (cpsV M) idTerm) W) ∧
    (BetaStar (.app (cpsN M) idTerm) W ↔ BetaVStar (.app (cpsN M) idTerm) W) :=
  plotkin75_indifference_general M allArgsVal_idTerm (isVal_lam _) W

/-! ## Section 4: Sharpness Separations (Plotkin 1975 §3 & §6) and Concrete Traces -/

/-- Self-application combinator `ω = λx. x x`. -/
def deltaTerm : Term := .lam (.app (.var 0) (.var 0))

/-- Canonical non-terminating combinator `Ω = (λx. x x) (λx. x x)`. -/
def omegaTerm : Term := .app deltaTerm deltaTerm

/-- Separation witness `(λx. λy. y) Ω`: ignores its diverging argument under CBN, diverges under CBV. -/
def constIdOmega : Term := .app falseTerm omegaTerm

/-- `deltaTerm` is closed. -/
theorem closed_deltaTerm : Closed deltaTerm :=
  ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩

/-- `omegaTerm` is closed. -/
theorem closed_omegaTerm : Closed omegaTerm :=
  ⟨closed_deltaTerm, closed_deltaTerm⟩

/-- `falseTerm` (`λx. λy. y`) is closed. -/
theorem closed_falseTerm : Closed falseTerm :=
  Nat.zero_lt_succ 1

/-- `constIdOmega` is closed. -/
theorem closed_constIdOmega : Closed constIdOmega :=
  ⟨closed_falseTerm, closed_omegaTerm⟩

/-- `deltaTerm` is a `β_v`-normal form (and `β`-normal form). -/
theorem isNormalForm_betaV_deltaTerm : IsNormalForm BetaVStep deltaTerm := by
  intro t h
  cases h with
  | lam h1 =>
    cases h1 with
    | appL h2 => cases h2
    | appR h2 => cases h2

/-- Every full `BetaVStep` from `omegaTerm` loops back to `omegaTerm`. -/
theorem omegaTerm_betaVStep_eq {t : Term} (h : BetaVStep omegaTerm t) : t = omegaTerm := by
  cases h with
  | betaV _ _ _ => rfl
  | appL hL => exact False.elim (isNormalForm_betaV_deltaTerm _ hL)
  | appR hR => exact False.elim (isNormalForm_betaV_deltaTerm _ hR)

/-- Every full `BetaVStep` from `constIdOmega` loops back to `constIdOmega`. -/
theorem constIdOmega_betaVStep_eq {t : Term} (h : BetaVStep constIdOmega t) : t = constIdOmega := by
  cases h with
  | betaV _ _ hV => exact False.elim hV
  | appL hL => exact False.elim (isNormalForm_betaV_falseTerm _ hL)
  | appR hR => rw [omegaTerm_betaVStep_eq hR]; rfl

/-- `constIdOmega` reduces under `BetaVStar` ONLY to itself. -/
theorem constIdOmega_betaVStar_eq {t : Term} (h : BetaVStar constIdOmega t) : t = constIdOmega := by
  suffices ∀ M u, BetaVStar M u → M = constIdOmega → u = constIdOmega from this _ _ h rfl
  intro M u hM
  induction hM with
  | refl _ => intro heq; exact heq
  | head hstep _ ih =>
    intro heq
    subst heq
    exact ih (constIdOmega_betaVStep_eq hstep)

/-- Every `EvalVStar` reduct of `constIdOmega` is `constIdOmega`. -/
theorem constIdOmega_evalVStar_eq {t : Term} (h : EvalVStar constIdOmega t) : t = constIdOmega :=
  constIdOmega_betaVStar_eq h.toBetaVStar

/-- **Sharpness Separation 1 (Strict CBV vs. CBN Termination Separation — Plotkin 1975 §3):**
For `M = (λx. λy. y) Ω`:
1. Weak CBN terminates in one step at `idTerm = λy. y` (`EvalN constIdOmega idTerm`).
2. Weak CBV diverges (`¬ ∃ V, EvalV constIdOmega V`).
3. Under CBN CPS, **CBV** now terminates at `psiN idTerm` (`EvalV (app (cpsN constIdOmega) idTerm) (psiN idTerm)`).
4. Under CBV CPS, **CBN** now diverges (`¬ ∃ W, EvalN (app (cpsV constIdOmega) idTerm) W`). -/
theorem plotkin75_cbv_cbn_termination_separation :
    EvalN constIdOmega idTerm ∧
    (¬ ∃ V, EvalV constIdOmega V) ∧
    EvalV (.app (cpsN constIdOmega) idTerm) (psiN idTerm) ∧
    (¬ ∃ W, EvalN (.app (cpsV constIdOmega) idTerm) W) := by
  have hEvalN : EvalN constIdOmega idTerm := by
    refine ⟨.single ?_, isVal_lam _⟩
    exact EvalNStep.betaN (.lam (.var 0)) omegaTerm
  have hDivV : ¬ ∃ V, EvalV constIdOmega V := by
    rintro ⟨V, hstar, hV⟩
    rw [constIdOmega_evalVStar_eq hstar] at hV
    exact hV
  have hCpsNTerm : EvalV (.app (cpsN constIdOmega) idTerm) (psiN idTerm) :=
    (plotkin75_cpsN_simulation_eval closed_constIdOmega hEvalN).1
  have hCpsVDiv : ¬ ∃ W, EvalN (.app (cpsV constIdOmega) idTerm) W := by
    rintro ⟨W, hW⟩
    obtain ⟨V, hV, _⟩ := (plotkin75_cpsV_adequacy closed_constIdOmega W).1.mp hW
    exact hDivV ⟨V, hV⟩
  exact ⟨hEvalN, hDivV, hCpsNTerm, hCpsVDiv⟩

/-- **Sharpness Separation 2 (Strict `λ_v` vs. `λ_β` Equational Separation — Plotkin 1975 §4):**
`constIdOmega = (λx. λy. y) Ω` is `β`-convertible to `idTerm = λy. y` in full `λ_β`, yet is NOT
`β_v`-convertible to `idTerm` in `λ_v` (certified via Flagship Theorem 1, `λ_v` Church–Rosser). -/
theorem plotkin75_lambda_v_vs_beta_separation :
    BetaConv constIdOmega idTerm ∧ ¬ BetaVConv constIdOmega idTerm := by
  refine ⟨.step (.beta (.lam (.var 0)) omegaTerm), ?_⟩
  intro hconv
  obtain ⟨C, h1, h2⟩ := plotkin75_lambda_v_church_rosser constIdOmega idTerm hconv
  have hC1 : C = constIdOmega := constIdOmega_betaVStar_eq h1
  have hC2 : idTerm = C := h2.eq_of_isNormalForm isNormalForm_betaV_idTerm
  rw [← hC2] at hC1
  cases hC1

/-- Every full `BetaVStep` from `app idTerm omegaTerm` loops back to `app idTerm omegaTerm`. -/
theorem idAppOmega_betaVStep_eq {t : Term} (h : BetaVStep (.app idTerm omegaTerm) t) :
    t = .app idTerm omegaTerm := by
  cases h with
  | betaV _ _ hV => exact False.elim hV
  | appL hL => exact False.elim (isNormalForm_betaV_idTerm _ hL)
  | appR hR => rw [omegaTerm_betaVStep_eq hR]

/-- `app idTerm omegaTerm` reduces under `BetaVStar` only to itself. -/
theorem idAppOmega_betaVStar_eq {t : Term} (h : BetaVStar (.app idTerm omegaTerm) t) :
    t = .app idTerm omegaTerm := by
  suffices ∀ M u, BetaVStar M u → M = .app idTerm omegaTerm → u = .app idTerm omegaTerm from
    this _ _ h rfl
  intro M u hM
  induction hM with
  | refl _ => intro heq; exact heq
  | head hstep _ ih =>
    intro heq
    subst heq
    exact ih (idAppOmega_betaVStep_eq hstep)

/-- `omegaTerm` reduces under `BetaVStar` only to itself. -/
theorem omegaTerm_betaVStar_eq {t : Term} (h : BetaVStar omegaTerm t) : t = omegaTerm := by
  suffices ∀ M u, BetaVStar M u → M = omegaTerm → u = omegaTerm from this _ _ h rfl
  intro M u hM
  induction hM with
  | refl _ => intro heq; exact heq
  | head hstep _ ih =>
    intro heq
    subst heq
    exact ih (omegaTerm_betaVStep_eq hstep)

/-- **Sharpness Separation 3 (Failure of Naive Non-Value Substitution Without CPS):**
1. In `λ_v`, `BetaVStep (I (var 0)) (var 0)` holds because `var 0` is a value, yet substituting the
   non-value `omegaTerm` breaks `β_v`-convertibility: `¬ BetaVConv (I Ω) Ω` (whereas `BetaConv (I Ω) Ω`
   holds in `λ_β`).
2. Naive substitution of `psiV omegaTerm` fails to commute with `cpsV` on `var 0` (unlike `cpsN`,
   whose arbitrary-term substitution law `cpsN_subst0` holds for `omegaTerm` unconditionally). -/
theorem plotkin75_naive_subst_failure_without_cps :
    BetaVStep (.app idTerm (.var 0)) (.var 0) ∧
    BetaConv (subst0 omegaTerm (.app idTerm (.var 0))) (subst0 omegaTerm (.var 0)) ∧
    ¬ BetaVConv (subst0 omegaTerm (.app idTerm (.var 0))) (subst0 omegaTerm (.var 0)) ∧
    subst0 (psiV omegaTerm) (cpsV (.var 0)) ≠ cpsV (subst0 omegaTerm (.var 0)) ∧
    subst0 (cpsN omegaTerm) (cpsN (.var 0)) = cpsN (subst0 omegaTerm (.var 0)) := by
  refine ⟨BetaVStep.betaV (.var 0) (.var 0) (isVal_var 0),
    .step (.beta (.var 0) omegaTerm), ?_, ?_, cpsN_subst0 omegaTerm (.var 0)⟩
  · intro hconv
    have hconv' : BetaVConv (.app idTerm omegaTerm) omegaTerm := hconv
    obtain ⟨C, h1, h2⟩ := plotkin75_lambda_v_church_rosser _ _ hconv'
    have hC1 : C = .app idTerm omegaTerm := idAppOmega_betaVStar_eq h1
    have hC2 : C = omegaTerm := omegaTerm_betaVStar_eq h2
    rw [hC1] at hC2
    cases hC2
  · decide

/-! ### Concrete Kernel-Checked `decide` / `rfl` Evaluation Traces -/

/-- Church numeral `0 = λf. λx. x`. -/
def churchZero : Term := .lam (.lam (.var 0))

/-- Church numeral `1 = λf. λx. f x`. -/
def churchOne : Term := .lam (.lam (.app (.var 1) (.var 0)))

/-- Church numeral `2 = λf. λx. f (f x)`. -/
def churchTwo : Term := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))

/-- Concrete term `K I = (λx. λy. x) (λz. z)`. -/
def appKI : Term := .app trueTerm idTerm

/-- Concrete term `((λx. x) (λy. y))`. -/
def appIdId : Term := .app idTerm idTerm

/-- Concrete Church-numeral application `(churchOne I) I`. -/
def churchOneAppIdId : Term := .app (.app churchOne idTerm) idTerm

/-- Concrete Church-numeral application `(churchTwo I) I`. -/
def churchTwoAppIdId : Term := .app (.app churchTwo idTerm) idTerm

/-- **Kernel-Checked Concrete CPS Execution Traces (`rfl` / `decide`):**
Exercises `evalVFuel` and `evalNFuel` on `cpsV` and `cpsN` across `idTerm`, `K I`,
`((λx. x) (λy. y))`, Church numerals `0`/`1`/`2` (`churchZero`, `(churchOne I) I`,
`(churchTwo I) I`), and the CBN-terminating separation witness `constIdOmega = (λx. λy. y) Ω`,
certifying exact agreement between CBV and CBN host evaluators on every CPS-translated program. -/
theorem plotkin75_concrete_cps_traces :
    -- 1. Identity `I` under `cpsV` and `cpsN`
    (evalVFuel 4 (.app (cpsV idTerm) idTerm) = psiV idTerm ∧
     evalNFuel 4 (.app (cpsV idTerm) idTerm) = psiV idTerm ∧
     evalVFuel 4 (.app (cpsN idTerm) idTerm) = psiN idTerm ∧
     evalNFuel 4 (.app (cpsN idTerm) idTerm) = psiN idTerm) ∧
    -- 2. `((λx. x) (λy. y))` under `cpsV` and `cpsN`
    (evalVFuel 16 (.app (cpsV appIdId) idTerm) = psiV idTerm ∧
     evalNFuel 16 (.app (cpsV appIdId) idTerm) = psiV idTerm ∧
     evalVFuel 16 (.app (cpsN appIdId) idTerm) = psiN idTerm ∧
     evalNFuel 16 (.app (cpsN appIdId) idTerm) = psiN idTerm) ∧
    -- 3. `K I` under `cpsV` and `cpsN` (reduces to `λy. I`)
    (evalVFuel 16 (.app (cpsV appKI) idTerm) = psiV (.lam idTerm) ∧
     evalNFuel 16 (.app (cpsV appKI) idTerm) = psiV (.lam idTerm) ∧
     evalVFuel 16 (.app (cpsN appKI) idTerm) = psiN (.lam idTerm) ∧
     evalNFuel 16 (.app (cpsN appKI) idTerm) = psiN (.lam idTerm)) ∧
    -- 4. Church numerals `0`, `(1 I) I`, and `(2 I) I` under `cpsV` and `cpsN`
    (evalVFuel 4 (.app (cpsV churchZero) idTerm) = psiV churchZero ∧
     evalNFuel 4 (.app (cpsV churchZero) idTerm) = psiV churchZero ∧
     evalVFuel 40 (.app (cpsV churchOneAppIdId) idTerm) = psiV idTerm ∧
     evalNFuel 40 (.app (cpsV churchOneAppIdId) idTerm) = psiV idTerm ∧
     evalVFuel 40 (.app (cpsN churchOneAppIdId) idTerm) = psiN idTerm ∧
     evalNFuel 40 (.app (cpsN churchOneAppIdId) idTerm) = psiN idTerm ∧
     evalVFuel 64 (.app (cpsV churchTwoAppIdId) idTerm) = psiV idTerm ∧
     evalNFuel 64 (.app (cpsV churchTwoAppIdId) idTerm) = psiV idTerm ∧
     evalVFuel 64 (.app (cpsN churchTwoAppIdId) idTerm) = psiN idTerm ∧
     evalNFuel 64 (.app (cpsN churchTwoAppIdId) idTerm) = psiN idTerm) ∧
    -- 5. Separation witness `constIdOmega = (λx. λy. y) Ω`: CBN CPS terminates under BOTH CBV & CBN!
    (evalVFuel 16 (.app (cpsN constIdOmega) idTerm) = psiN idTerm ∧
     evalNFuel 16 (.app (cpsN constIdOmega) idTerm) = psiN idTerm) := by
  decide

end PNP.Plotkin75SimulationIndifferenceTheorem

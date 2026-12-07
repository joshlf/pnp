/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HM85LTSAndBisimulationCore
import Mathlib.Data.Set.Finite.Basic

/-!
# Hennessy–Milner Logic, Modal-Depth Stratification, and the Hennessy–Milner Theorem

This module formalizes Hennessy–Milner modal logic (`HML`) and proves the Hennessy–Milner
Theorem from Matthew Hennessy and Robin Milner, *Algebraic laws for nondeterminism and
concurrency* (*Journal of the ACM* 32(1):137–161, 1985, `doi:10.1145/2455.2460`), together with
its exact image-finiteness sharpness boundary. Prior mechanizations of Hennessy–Milner logic and
modal bisimulation invariance exist in Coq, Isabelle/HOL, Agda, and Lean (including Kripke-frame
bisimulation in `FormalizedFormalLogic/Foundation` at
`Foundation/ProvabilityLogic/Kripke/Bisimulation.lean` and LTS tooling in `leanprover/cslib`).

## Main Definitions and Results

1. **Hennessy–Milner Logic (`HML Act`, `hmlDepth`, `hmlSat`, `hmlEval`)**:
   Full propositional and modal syntax (`tt`, `ff`, `neg`, `and`, `or`, `dia`, `box`), modal
   depth `hmlDepth`, relational satisfaction `hmlSat`, finite conjunction `bigAnd`, and
   computable finite-state model checking `hmlEval` (`hmlEval_eq_true_iff`).
2. **Modal-Depth Stratification (`distinguishFormula`, `hm85_bisimN_iff_hml_depth`)**:
   - Invariance of `HML` formulas of modal depth `≤ n` under `BisimN L n` for arbitrary LTSs
     (`bisimN_imp_hmlSat`).
   - Explicit distinguishing formula builder `distinguishFormula` (and computable
     `finDistinguishFormula` on `FinLTS`): under `ImageFinite L`, whenever `¬ BisimN L n s t`,
     constructs `φ : HML Act` with `hmlDepth φ ≤ n`, `hmlSat L s φ`, and `¬ hmlSat L t φ`.
   - Exact equivalence `hm85_bisimN_iff_hml_depth : BisimN L n s t ↔ HMLEquivN L n s t`.
3. **Flagship Theorem 1 (`hm85_hennessy_milner_theorem`)**:
   On every image-finite LTS `L`,
   `Bisim L s t ↔ (∀ φ : HML Act, hmlSat L s φ ↔ hmlSat L t φ)`.
4. **Image-Finiteness Sharpness Counterexample (`hm85_infinite_branching_counterexample`)**:
   Explicit infinitely-branching LTS (`infBranchLTS`) where `p` transitions to finite chains of
   every length `n : ℕ` and `q` transitions to those same chains plus an infinite `ω`-chain:
   `¬ ImageFinite infBranchLTS`, `∀ n, BisimN infBranchLTS n .p .q`,
   `∀ φ, hmlSat infBranchLTS .p φ ↔ hmlSat infBranchLTS .q φ`, yet `¬ Bisim infBranchLTS .p .q`.
-/

namespace PNP.HM85ModalLogicAndHennessyMilnerCore

open PNP.HM85LTSAndBisimulationCore

/-! ## Section 1: Hennessy–Milner Logic Syntax, Depth, and Semantics -/

/-- Formulas of Hennessy–Milner Logic (`HML`) parameterized by action alphabet `Act`. -/
inductive HML (Act : Type*) where
  -- Truth constant `⊤`.
  | tt : HML Act
  -- Falsity constant `⊥`.
  | ff : HML Act
  -- Boolean negation `¬φ`.
  | neg : HML Act → HML Act
  -- Binary conjunction `φ ∧ ψ`.
  | and : HML Act → HML Act → HML Act
  -- Binary disjunction `φ ∨ ψ`.
  | or : HML Act → HML Act → HML Act
  -- Existential diamond modality `⟨a⟩ φ`.
  | dia : Act → HML Act → HML Act
  -- Universal box modality `[a] φ`.
  | box : Act → HML Act → HML Act
  deriving DecidableEq, Repr

/-- Modal nesting depth of an `HML` formula. -/
def hmlDepth {Act : Type*} : HML Act → ℕ
  | .tt => 0
  | .ff => 0
  | .neg φ => hmlDepth φ
  | .and φ ψ => max (hmlDepth φ) (hmlDepth ψ)
  | .or φ ψ => max (hmlDepth φ) (hmlDepth ψ)
  | .dia _ φ => hmlDepth φ + 1
  | .box _ φ => hmlDepth φ + 1

/-- Satisfaction relation `L, s ⊨ φ` for Hennessy–Milner Logic on an arbitrary LTS. -/
def hmlSat {S Act : Type*} (L : LTS S Act) : S → HML Act → Prop
  | _, .tt => True
  | _, .ff => False
  | s, .neg φ => ¬ hmlSat L s φ
  | s, .and φ ψ => hmlSat L s φ ∧ hmlSat L s ψ
  | s, .or φ ψ => hmlSat L s φ ∨ hmlSat L s ψ
  | s, .dia a φ => ∃ s', L.step s a s' ∧ hmlSat L s' φ
  | s, .box a φ => ∀ s', L.step s a s' → hmlSat L s' φ

/-- Modal equivalence up to depth `n`: `s` and `t` satisfy the exact same `HML` formulas of
modal depth at most `n`. -/
def HMLEquivN {S Act : Type*} (L : LTS S Act) (n : ℕ) (s t : S) : Prop :=
  ∀ φ : HML Act, hmlDepth φ ≤ n → (hmlSat L s φ ↔ hmlSat L t φ)

/-- Full Hennessy–Milner modal equivalence: `s` and `t` satisfy the exact same `HML` formulas. -/
def HMLEquiv {S Act : Type*} (L : LTS S Act) (s t : S) : Prop :=
  ∀ φ : HML Act, hmlSat L s φ ↔ hmlSat L t φ

/-- Finite conjunction of a list of `HML` formulas. -/
def bigAnd {Act : Type*} : List (HML Act) → HML Act
  | [] => .tt
  | φ :: φs => .and φ (bigAnd φs)

/-- Satisfaction of `bigAnd φs` holds iff every conjunct in `φs` is satisfied. -/
theorem hmlSat_bigAnd {S Act : Type*} (L : LTS S Act) (s : S) :
    ∀ φs : List (HML Act), hmlSat L s (bigAnd φs) ↔ ∀ φ ∈ φs, hmlSat L s φ
  | [] => by simp [bigAnd, hmlSat]
  | φ :: φs => by
      simp only [bigAnd, hmlSat, List.mem_cons, forall_eq_or_imp, hmlSat_bigAnd L s φs]

/-- Modal depth of `bigAnd φs` is bounded by `n` whenever every conjunct has depth at most `n`. -/
theorem hmlDepth_bigAnd_le {Act : Type*} {n : ℕ} :
    ∀ {φs : List (HML Act)}, (∀ φ ∈ φs, hmlDepth φ ≤ n) → hmlDepth (bigAnd φs) ≤ n
  | [], _ => Nat.zero_le n
  | φ :: φs, h => by
      simp only [bigAnd, hmlDepth]
      exact max_le (h φ (List.mem_cons_self ..))
        (hmlDepth_bigAnd_le (fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)))

/-- Box-diamond duality in `HML`: `[a] φ` is semantically equivalent to `¬ ⟨a⟩ ¬ φ`. -/
theorem hmlSat_box_iff_neg_dia_neg {S Act : Type*} (L : LTS S Act) (s : S) (a : Act)
    (φ : HML Act) :
    hmlSat L s (.box a φ) ↔ hmlSat L s (.neg (.dia a (.neg φ))) := by
  classical
  simp [hmlSat]

/-- Computable Boolean evaluator for `HML (Fin k)` on a concrete finite-state `FinLTS m k`. -/
def hmlEval {m k : ℕ} (L : FinLTS m k) : Fin m → HML (Fin k) → Bool
  | _, .tt => true
  | _, .ff => false
  | s, .neg φ => !(hmlEval L s φ)
  | s, .and φ ψ => hmlEval L s φ && hmlEval L s ψ
  | s, .or φ ψ => hmlEval L s φ || hmlEval L s ψ
  | s, .dia a φ => (List.finRange m).any fun s' => L.step s a s' && hmlEval L s' φ
  | s, .box a φ => (List.finRange m).all fun s' => !L.step s a s' || hmlEval L s' φ

/-- Soundness and completeness of the computable evaluator `hmlEval` with respect to `hmlSat`. -/
theorem hmlEval_eq_true_iff {m k : ℕ} (L : FinLTS m k) (s : Fin m) (φ : HML (Fin k)) :
    hmlEval L s φ = true ↔ hmlSat L.toLTS s φ := by
  induction φ generalizing s with
  | tt => simp [hmlEval, hmlSat]
  | ff => simp [hmlEval, hmlSat]
  | neg φ ih =>
      simp only [hmlEval, hmlSat, Bool.not_eq_true', ← ih s]
      cases hmlEval L s φ <;> simp
  | and φ ψ ih₁ ih₂ =>
      simp only [hmlEval, hmlSat, Bool.and_eq_true, ih₁ s, ih₂ s]
  | or φ ψ ih₁ ih₂ =>
      simp only [hmlEval, hmlSat, Bool.or_eq_true, ih₁ s, ih₂ s]
  | dia a φ ih =>
      simp only [hmlEval, hmlSat, FinLTS.toLTS, List.any_eq_true, Bool.and_eq_true,
        List.mem_finRange, true_and]
      exact exists_congr fun s' => and_congr_right fun _ => ih s'
  | box a φ ih =>
      simp only [hmlEval, hmlSat, FinLTS.toLTS, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.mem_finRange, true_implies]
      constructor
      · intro h s' hs'
        rcases h s' with hfalse | hsat
        · exact absurd hs' (by simp [hfalse])
        · exact (ih s').mp hsat
      · intro h s'
        cases hs : L.step s a s'
        · exact Or.inl rfl
        · exact Or.inr ((ih s').mpr (h s' hs))

/-! ## Section 2: Modal-Depth Stratification and Distinguishing Formulas -/

/-- **Soundness of `BisimN` for depth-`n` `HML`:**
Without any image-finiteness assumption, `n`-step bisimilar states satisfy the exact same `HML`
formulas of modal depth at most `n`. -/
theorem bisimN_imp_hmlSat {S Act : Type*} {L : LTS S Act} :
    ∀ (φ : HML Act) {n : ℕ} {s t : S},
      BisimN L n s t → hmlDepth φ ≤ n → (hmlSat L s φ ↔ hmlSat L t φ)
  | .tt, _, _, _, _, _ => Iff.rfl
  | .ff, _, _, _, _, _ => Iff.rfl
  | .neg φ, _, _, _, hbn, hd =>
      not_congr (bisimN_imp_hmlSat φ hbn hd)
  | .and φ ψ, _, _, _, hbn, hd =>
      and_congr
        (bisimN_imp_hmlSat φ hbn (le_trans (Nat.le_max_left _ _) hd))
        (bisimN_imp_hmlSat ψ hbn (le_trans (Nat.le_max_right _ _) hd))
  | .or φ ψ, _, _, _, hbn, hd =>
      or_congr
        (bisimN_imp_hmlSat φ hbn (le_trans (Nat.le_max_left _ _) hd))
        (bisimN_imp_hmlSat ψ hbn (le_trans (Nat.le_max_right _ _) hd))
  | .dia a φ, 0, _, _, _, hd => absurd hd (Nat.not_succ_le_zero _)
  | .dia a φ, n + 1, _, _, hbn, hd => by
      have hd' : hmlDepth φ ≤ n := Nat.le_of_succ_le_succ hd
      constructor
      · rintro ⟨s', hs', hsat⟩
        obtain ⟨t', ht', hbn'⟩ := hbn.1 a s' hs'
        exact ⟨t', ht', (bisimN_imp_hmlSat φ hbn' hd').mp hsat⟩
      · rintro ⟨t', ht', hsat⟩
        obtain ⟨s', hs', hbn'⟩ := hbn.2 a t' ht'
        exact ⟨s', hs', (bisimN_imp_hmlSat φ hbn' hd').mpr hsat⟩
  | .box a φ, 0, _, _, _, hd => absurd hd (Nat.not_succ_le_zero _)
  | .box a φ, n + 1, _, _, hbn, hd => by
      have hd' : hmlDepth φ ≤ n := Nat.le_of_succ_le_succ hd
      constructor
      · intro h t' ht'
        obtain ⟨s', hs', hbn'⟩ := hbn.2 a t' ht'
        exact (bisimN_imp_hmlSat φ hbn' hd').mp (h s' hs')
      · intro h s' hs'
        obtain ⟨t', ht', hbn'⟩ := hbn.1 a s' hs'
        exact (bisimN_imp_hmlSat φ hbn' hd').mpr (h t' ht')

/-- Strong bisimilarity implies full `HML` equivalence on arbitrary LTSs. -/
theorem bisim_imp_hmlEquiv {S Act : Type*} {L : LTS S Act} {s t : S} (h : Bisim L s t) :
    HMLEquiv L s t :=
  fun φ => bisimN_imp_hmlSat φ (bisim_imp_bisimN h (hmlDepth φ)) (Nat.le_refl _)

/-- Helper: given a finite list `ts` of states none of which is `n`-bisimilar to `s'`,
and an inductive distinguishing-formula existence principle at depth `n`, there is a single
conjunctive formula of depth `≤ n` satisfied by `s'` and falsified by every `t' ∈ ts`. -/
private theorem exists_conj_distinguish {S Act : Type*} {L : LTS S Act} {n : ℕ} {s' : S}
    (ih : ∀ u v : S, ¬ BisimN L n u v →
      ∃ φ : HML Act, hmlDepth φ ≤ n ∧ hmlSat L u φ ∧ ¬ hmlSat L v φ) :
    ∀ ts : List S, (∀ t' ∈ ts, ¬ BisimN L n s' t') →
      ∃ Φ : HML Act, hmlDepth Φ ≤ n ∧ hmlSat L s' Φ ∧ ∀ t' ∈ ts, ¬ hmlSat L t' Φ
  | [], _ => ⟨.tt, Nat.zero_le n, trivial, fun _ h => nomatch h⟩
  | t' :: rest, hts => by
      obtain ⟨φ, hφd, hφs, hφt⟩ := ih s' t' (hts t' (List.mem_cons_self ..))
      obtain ⟨Ψ, hΨd, hΨs, hΨr⟩ :=
        exists_conj_distinguish ih rest (fun u hu => hts u (List.mem_cons_of_mem t' hu))
      refine ⟨.and φ Ψ, max_le hφd hΨd, ⟨hφs, hΨs⟩, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hmem
      · intro hsat; exact hφt hsat.1
      · intro hsat; exact hΨr u hmem hsat.2

/-- Existence of a depth-`≤ n` distinguishing `HML` formula whenever `¬ BisimN L n s t` on an
image-finite LTS. -/
theorem exists_distinguishFormula {S Act : Type*} {L : LTS S Act} (hfin : ImageFinite L) :
    ∀ (n : ℕ) (s t : S), ¬ BisimN L n s t →
      ∃ φ : HML Act, hmlDepth φ ≤ n ∧ hmlSat L s φ ∧ ¬ hmlSat L t φ
  | 0, _, _, hne => absurd trivial hne
  | n + 1, s, t, hne => by
      classical
      have hfail :
          (∃ a s', L.step s a s' ∧ ∀ t', L.step t a t' → ¬ BisimN L n s' t') ∨
          (∃ a t', L.step t a t' ∧ ∀ s', L.step s a s' → ¬ BisimN L n s' t') := by
        by_contra hboth
        push Not at hboth
        exact hne hboth
      rcases hfail with ⟨a, s', hs', hno⟩ | ⟨a, t', ht', hno⟩
      · let ts : List S := (hfin t a).toFinset.toList
        have hts : ∀ t' ∈ ts, ¬ BisimN L n s' t' := by
          intro t' ht'_mem
          exact hno t' ((Set.Finite.mem_toFinset (hfin t a)).mp (Finset.mem_toList.mp ht'_mem))
        obtain ⟨Φ, hΦd, hΦs', hΦts⟩ :=
          exists_conj_distinguish (exists_distinguishFormula hfin n) ts hts
        refine ⟨.dia a Φ, Nat.succ_le_succ hΦd, ⟨s', hs', hΦs'⟩, ?_⟩
        rintro ⟨t', ht', hsat⟩
        have hmem : t' ∈ ts :=
          Finset.mem_toList.mpr ((Set.Finite.mem_toFinset (hfin t a)).mpr ht')
        exact hΦts t' hmem hsat
      · let ss : List S := (hfin s a).toFinset.toList
        have hss : ∀ s' ∈ ss, ¬ BisimN L n t' s' := by
          intro s' hs'_mem hsym
          have hs' : L.step s a s' :=
            (Set.Finite.mem_toFinset (hfin s a)).mp (Finset.mem_toList.mp hs'_mem)
          exact hno s' hs' (bisimN_symm hsym)
        obtain ⟨Φ, hΦd, hΦt', hΦss⟩ :=
          exists_conj_distinguish (exists_distinguishFormula hfin n) ss hss
        refine ⟨.neg (.dia a Φ), Nat.succ_le_succ hΦd, ?_, ?_⟩
        · rintro ⟨s', hs', hsat⟩
          have hmem : s' ∈ ss :=
            Finset.mem_toList.mpr ((Set.Finite.mem_toFinset (hfin s a)).mpr hs')
          exact hΦss s' hmem hsat
        · intro hneg
          exact hneg ⟨t', ht', hΦt'⟩

/-- **Distinguishing Formula Builder (`distinguishFormula`):**
Given an image-finite LTS `L` and a proof `¬ BisimN L n s t`, returns an `HML Act` formula of
modal depth at most `n` satisfied by `s` and falsified by `t`. -/
noncomputable def distinguishFormula {S Act : Type*} {L : LTS S Act} (hfin : ImageFinite L)
    (n : ℕ) (s t : S) (hne : ¬ BisimN L n s t) : HML Act :=
  Classical.choose (exists_distinguishFormula hfin n s t hne)

/-- Specification of `distinguishFormula`: depth `≤ n`, true at `s`, false at `t`. -/
theorem distinguishFormula_spec {S Act : Type*} {L : LTS S Act} (hfin : ImageFinite L)
    (n : ℕ) (s t : S) (hne : ¬ BisimN L n s t) :
    hmlDepth (distinguishFormula hfin n s t hne) ≤ n ∧
    hmlSat L s (distinguishFormula hfin n s t hne) ∧
    ¬ hmlSat L t (distinguishFormula hfin n s t hne) :=
  Classical.choose_spec (exists_distinguishFormula hfin n s t hne)

/-- **Modal-Depth Stratification Theorem (`hm85_bisimN_iff_hml_depth`):**
On every image-finite LTS `L`, two states are `n`-step bisimilar if and only if they satisfy
the exact same `HML` formulas of modal depth at most `n`. -/
theorem hm85_bisimN_iff_hml_depth {S Act : Type*} {L : LTS S Act} (hfin : ImageFinite L)
    (n : ℕ) (s t : S) :
    BisimN L n s t ↔ HMLEquivN L n s t := by
  constructor
  · intro hbn φ hd
    exact bisimN_imp_hmlSat φ hbn hd
  · intro heq
    by_contra hne
    obtain ⟨hd, hs, hnt⟩ := distinguishFormula_spec hfin n s t hne
    exact hnt ((heq (distinguishFormula hfin n s t hne) hd).mp hs)

/-- **Computable Distinguishing Formula Builder on `FinLTS` (`finDistinguishFormula`):**
Given a concrete finite LTS `L : FinLTS m k`, depth `n`, and states `s, t : Fin m`, computes
`some φ` with `hmlDepth φ ≤ n`, `hmlEval L s φ = true`, and `hmlEval L t φ = false` whenever
`¬ BisimN L.toLTS n s t`, and `none` when `BisimN L.toLTS n s t`. -/
def finDistinguishFormula {m k : ℕ} (L : FinLTS m k) :
    ℕ → Fin m → Fin m → Option (HML (Fin k))
  | 0, _, _ => none
  | n + 1, s, t =>
      let findL := (List.finRange k).findSome? fun a =>
        (List.finRange m).findSome? fun s' =>
          if L.step s a s' then
            let ts := (List.finRange m).filter fun t' => L.step t a t'
            match ts.mapM (fun t' => finDistinguishFormula L n s' t') with
            | some φs => some (HML.dia a (bigAnd φs))
            | none => none
          else none
      match findL with
      | some φ => some φ
      | none =>
          (List.finRange k).findSome? fun a =>
            (List.finRange m).findSome? fun t' =>
              if L.step t a t' then
                let ss := (List.finRange m).filter fun s' => L.step s a s'
                match ss.mapM (fun s' => finDistinguishFormula L n t' s') with
                | some φs => some (HML.neg (HML.dia a (bigAnd φs)))
                | none => none
              else none

/-- Helper: `List.mapM` succeeding on `Option` relates each element to its output conjunct. -/
private theorem list_mapM_option_spec {α β : Type*} {f : α → Option β} {xs : List α}
    {ys : List β} (hm : xs.mapM f = some ys) :
    (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
      subst hm
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons x xs ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hm
      obtain ⟨y, hy, zs, hzs, rfl⟩ := hm
      obtain ⟨ih₁, ih₂⟩ := ih hzs
      refine ⟨fun w hw => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hmem
        · exact ⟨x, List.mem_cons_self .., hy⟩
        · obtain ⟨u, hu, hfu⟩ := ih₁ w hmem
          exact ⟨u, List.mem_cons_of_mem x hu, hfu⟩
      · rcases List.mem_cons.mp hu with rfl | hmem
        · exact ⟨y, List.mem_cons_self .., hy⟩
        · obtain ⟨w, hw, hfw⟩ := ih₂ u hmem
          exact ⟨w, List.mem_cons_of_mem y hw, hfw⟩

/-- Helper: if `f x` is `some` for every `x ∈ xs`, then `xs.mapM f` is `some`. -/
private theorem list_mapM_option_exists {α β : Type*} {f : α → Option β} :
    ∀ xs : List α, (∀ x ∈ xs, (f x).isSome) → ∃ ys : List β, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
      have hx := h x (List.mem_cons_self ..)
      cases hfx : f x with
      | none => simp [hfx] at hx
      | some y =>
          obtain ⟨ys, hys⟩ :=
            list_mapM_option_exists xs (fun u hu => h u (List.mem_cons_of_mem x hu))
          exact ⟨y :: ys, by simp [List.mapM_cons, hfx, hys]⟩

/-- Soundness of `finDistinguishFormula`: whenever it returns `some φ`, `φ` has modal depth
at most `n`, holds at `s`, and fails at `t`. -/
theorem finDistinguishFormula_sound {m k : ℕ} (L : FinLTS m k) :
    ∀ (n : ℕ) (s t : Fin m) (φ : HML (Fin k)),
      finDistinguishFormula L n s t = some φ →
        hmlDepth φ ≤ n ∧ hmlSat L.toLTS s φ ∧ ¬ hmlSat L.toLTS t φ
  | 0, _, _, _, h => by simp [finDistinguishFormula] at h
  | n + 1, s, t, φ, h => by
      unfold finDistinguishFormula at h
      dsimp only at h
      cases hL : (List.finRange k).findSome? (fun a =>
        (List.finRange m).findSome? fun s' =>
          if L.step s a s' then
            match ((List.finRange m).filter fun t' => L.step t a t').mapM
                (fun t' => finDistinguishFormula L n s' t') with
            | some φs => some (HML.dia a (bigAnd φs))
            | none => none
          else none) with
      | some ψ =>
          rw [hL] at h
          cases h
          obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hL
          obtain ⟨s', _, hs'⟩ := List.exists_of_findSome?_eq_some ha
          split at hs'
          · rename_i hstep
            cases hmap : ((List.finRange m).filter fun t' => L.step t a t').mapM
                (fun t' => finDistinguishFormula L n s' t') with
            | none => simp [hmap] at hs'
            | some φs =>
                rw [hmap] at hs'
                cases hs'
                obtain ⟨hspec₁, hspec₂⟩ := list_mapM_option_spec hmap
                have hdep : hmlDepth (bigAnd φs) ≤ n := by
                  apply hmlDepth_bigAnd_le
                  intro χ hχ
                  obtain ⟨t', _, ht'⟩ := hspec₁ χ hχ
                  exact (finDistinguishFormula_sound L n s' t' χ ht').1
                have hsat_s' : hmlSat L.toLTS s' (bigAnd φs) := by
                  rw [hmlSat_bigAnd]
                  intro χ hχ
                  obtain ⟨t', _, ht'⟩ := hspec₁ χ hχ
                  exact (finDistinguishFormula_sound L n s' t' χ ht').2.1
                refine ⟨Nat.succ_le_succ hdep, ⟨s', hstep, hsat_s'⟩, ?_⟩
                rintro ⟨t', ht', hsat_t'⟩
                have ht'_mem : t' ∈ (List.finRange m).filter (fun u => L.step t a u) :=
                  List.mem_filter.mpr ⟨List.mem_finRange t', ht'⟩
                obtain ⟨χ, hχ_mem, hχ_eq⟩ := hspec₂ t' ht'_mem
                have hnot := (finDistinguishFormula_sound L n s' t' χ hχ_eq).2.2
                exact hnot ((hmlSat_bigAnd L.toLTS t' φs).mp hsat_t' χ hχ_mem)
          · cases hs'
      | none =>
          rw [hL] at h
          obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some h
          obtain ⟨t', _, ht'⟩ := List.exists_of_findSome?_eq_some ha
          split at ht'
          · rename_i hstep
            cases hmap : ((List.finRange m).filter fun s' => L.step s a s').mapM
                (fun s' => finDistinguishFormula L n t' s') with
            | none => simp [hmap] at ht'
            | some φs =>
                rw [hmap] at ht'
                cases ht'
                obtain ⟨hspec₁, hspec₂⟩ := list_mapM_option_spec hmap
                have hdep : hmlDepth (bigAnd φs) ≤ n := by
                  apply hmlDepth_bigAnd_le
                  intro χ hχ
                  obtain ⟨s', _, hs'⟩ := hspec₁ χ hχ
                  exact (finDistinguishFormula_sound L n t' s' χ hs').1
                have hsat_t' : hmlSat L.toLTS t' (bigAnd φs) := by
                  rw [hmlSat_bigAnd]
                  intro χ hχ
                  obtain ⟨s', _, hs'⟩ := hspec₁ χ hχ
                  exact (finDistinguishFormula_sound L n t' s' χ hs').2.1
                refine ⟨Nat.succ_le_succ hdep, ?_, ?_⟩
                · rintro ⟨s', hs', hsat_s'⟩
                  have hs'_mem : s' ∈ (List.finRange m).filter (fun u => L.step s a u) :=
                    List.mem_filter.mpr ⟨List.mem_finRange s', hs'⟩
                  obtain ⟨χ, hχ_mem, hχ_eq⟩ := hspec₂ s' hs'_mem
                  have hnot := (finDistinguishFormula_sound L n t' s' χ hχ_eq).2.2
                  exact hnot ((hmlSat_bigAnd L.toLTS s' φs).mp hsat_s' χ hχ_mem)
                · intro hneg
                  exact hneg ⟨t', hstep, hsat_t'⟩
          · cases ht'

/-- Completeness of `finDistinguishFormula`: whenever `¬ BisimN L.toLTS n s t`, it returns
`some φ`. -/
theorem finDistinguishFormula_complete {m k : ℕ} (L : FinLTS m k) :
    ∀ (n : ℕ) (s t : Fin m), ¬ BisimN L.toLTS n s t →
      (finDistinguishFormula L n s t).isSome = true
  | 0, _, _, hne => absurd trivial hne
  | n + 1, s, t, hne => by
      have hfail :
          (∃ a s', L.toLTS.step s a s' ∧ ∀ t', L.toLTS.step t a t' → ¬ BisimN L.toLTS n s' t') ∨
          (∃ a t', L.toLTS.step t a t' ∧ ∀ s', L.toLTS.step s a s' → ¬ BisimN L.toLTS n s' t') := by
        by_contra hboth
        push Not at hboth
        exact hne hboth
      unfold finDistinguishFormula
      dsimp only
      cases hL : (List.finRange k).findSome? (fun a =>
        (List.finRange m).findSome? fun s' =>
          if L.step s a s' then
            match ((List.finRange m).filter fun t' => L.step t a t').mapM
                (fun t' => finDistinguishFormula L n s' t') with
            | some φs => some (HML.dia a (bigAnd φs))
            | none => none
          else none) with
      | some _ => rfl
      | none =>
          rcases hfail with ⟨a, s', hs', hno⟩ | ⟨a, t', ht', hno⟩
          · have hts : ∀ t' ∈ (List.finRange m).filter (fun u => L.step t a u),
                (finDistinguishFormula L n s' t').isSome := by
              intro t' ht'_mem
              have ht' : L.toLTS.step t a t' := (List.mem_filter.mp ht'_mem).2
              exact finDistinguishFormula_complete L n s' t' (hno t' ht')
            obtain ⟨φs, hφs⟩ := list_mapM_option_exists _ hts
            have hstep_b : L.step s a s' = true := hs'
            have hinner : ((List.finRange m).findSome? fun u =>
                if L.step s a u then
                  match ((List.finRange m).filter fun t' => L.step t a t').mapM
                      (fun t' => finDistinguishFormula L n u t') with
                  | some ψs => some (HML.dia a (bigAnd ψs))
                  | none => none
                else none) ≠ none := by
              intro hnone
              have := List.findSome?_eq_none_iff.mp hnone s' (List.mem_finRange s')
              simp [hstep_b, hφs] at this
            have := List.findSome?_eq_none_iff.mp hL a (List.mem_finRange a)
            exact absurd this hinner
          · have hss : ∀ s' ∈ (List.finRange m).filter (fun u => L.step s a u),
                (finDistinguishFormula L n t' s').isSome := by
              intro s' hs'_mem
              have hs' : L.toLTS.step s a s' := (List.mem_filter.mp hs'_mem).2
              exact finDistinguishFormula_complete L n t' s' (fun hsym =>
                hno s' hs' (bisimN_symm hsym))
            obtain ⟨φs, hφs⟩ := list_mapM_option_exists _ hss
            have hstep_b : L.step t a t' = true := ht'
            cases hR : (List.finRange k).findSome? (fun b =>
              (List.finRange m).findSome? fun u =>
                if L.step t b u then
                  match ((List.finRange m).filter fun s' => L.step s b s').mapM
                      (fun s' => finDistinguishFormula L n u s') with
                  | some ψs => some (HML.neg (HML.dia b (bigAnd ψs)))
                  | none => none
                else none) with
            | some _ => rfl
            | none =>
                have hinner := List.findSome?_eq_none_iff.mp hR a (List.mem_finRange a)
                have hmem := List.findSome?_eq_none_iff.mp hinner t' (List.mem_finRange t')
                simp [hstep_b, hφs] at hmem

/-! ## Section 3: Flagship Theorem 1 — The Hennessy–Milner Theorem (1985) -/

/-- **Flagship Theorem 1 (Hennessy–Milner Theorem, 1985):**
On every image-finite labeled transition system `L`, two states `s` and `t` are strongly
bisimilar if and only if they satisfy the exact same Hennessy–Milner Logic (`HML`) formulas:
`Bisim L s t ↔ (∀ φ : HML Act, hmlSat L s φ ↔ hmlSat L t φ)`. -/
theorem hm85_hennessy_milner_theorem {S Act : Type*} {L : LTS S Act} (hfin : ImageFinite L)
    (s t : S) :
    Bisim L s t ↔ (∀ φ : HML Act, hmlSat L s φ ↔ hmlSat L t φ) := by
  constructor
  · exact bisim_imp_hmlEquiv
  · intro heq
    rw [imageFinite_bisim_iff_forall_bisimN hfin]
    intro n
    rw [hm85_bisimN_iff_hml_depth hfin]
    intro φ _
    exact heq φ

/-! ## Section 4: Image-Finiteness Sharpness Counterexample -/

/-- State space for the classic infinitely-branching counterexample to the Hennessy–Milner
Theorem without image-finiteness:
- `p` branches via `()` to `fin k` for every `k : ℕ`,
- `q` branches via `()` to `fin k` for every `k : ℕ` AND to `omega`,
- `fin (k + 1)` transitions via `()` to `fin k` (`fin 0` deadlocks),
- `omega` self-loops via `()`. -/
inductive InfBranchState where
  -- State with finite-chain successors of every finite length `k : ℕ`.
  | p : InfBranchState
  -- State with all finite-chain successors of `p` plus the infinite chain `omega`.
  | q : InfBranchState
  -- Finite countdown chain of exact remaining length `k`.
  | fin : ℕ → InfBranchState
  -- Infinite `()`-looping state.
  | omega : InfBranchState
  deriving DecidableEq, Repr

/-- Transition relation of the infinitely-branching counterexample LTS over `Act = Unit`. -/
def infBranchStep : InfBranchState → Unit → InfBranchState → Prop
  | .p, (), .fin _ => True
  | .q, (), .fin _ => True
  | .q, (), .omega => True
  | .fin (k + 1), (), .fin j => j = k
  | .omega, (), .omega => True
  | _, _, _ => False

/-- The explicit infinitely-branching counterexample LTS. -/
def infBranchLTS : LTS InfBranchState Unit := ⟨infBranchStep⟩

/-- `infBranchLTS` is NOT image-finite: state `p` has infinitely many `()`-successors. -/
theorem infBranchLTS_not_imageFinite : ¬ ImageFinite infBranchLTS := by
  intro hfin
  have hfin_p : Set.Finite { t : InfBranchState | infBranchLTS.step .p () t } := hfin .p ()
  have hinf : Set.Infinite { t : InfBranchState | infBranchLTS.step .p () t } := by
    apply Set.infinite_of_injective_forall_mem (f := InfBranchState.fin)
    · intro a b hab
      cases hab
      rfl
    · intro n
      trivial
  exact hinf hfin_p

/-- No finite countdown state `fin k` is strongly bisimilar to the infinite loop `omega`. -/
theorem infBranch_fin_not_bisim_omega :
    ∀ k : ℕ, ¬ Bisim infBranchLTS (.fin k) .omega
  | 0, h => by
      obtain ⟨s', hs', _⟩ := (bisim_isBisim infBranchLTS _ _ h).2 () .omega trivial
      cases s' <;> exact hs'
  | k + 1, h => by
      obtain ⟨s', hs', hbis⟩ := (bisim_isBisim infBranchLTS _ _ h).2 () .omega trivial
      cases s' with
      | fin j =>
          have hjk : j = k := hs'
          rw [hjk] at hbis
          exact infBranch_fin_not_bisim_omega k hbis
      | p => exact hs'
      | q => exact hs'
      | omega => exact hs'

/-- `p` and `q` are NOT strongly bisimilar in `infBranchLTS`, because `q` can transition to
`omega` whereas every successor of `p` is a finite chain `fin k`. -/
theorem infBranch_p_not_bisim_q : ¬ Bisim infBranchLTS .p .q := by
  intro h
  obtain ⟨s', hs', hbis⟩ := (bisim_isBisim infBranchLTS _ _ h).2 () .omega trivial
  cases s' with
  | fin k => exact infBranch_fin_not_bisim_omega k hbis
  | p => exact hs'
  | q => exact hs'
  | omega => exact hs'

/-- For every `d ≤ k`, `fin k` and `omega` are `d`-step bisimilar. -/
theorem infBranch_fin_bisimN_omega :
    ∀ d k : ℕ, d ≤ k → BisimN infBranchLTS d (.fin k) .omega
  | 0, _, _ => trivial
  | d + 1, 0, hle => absurd hle (Nat.not_succ_le_zero _)
  | d + 1, k + 1, hle => by
      refine ⟨fun a s' hs' => ?_, fun a t' ht' => ?_⟩
      · cases a
        cases s' with
        | fin j =>
            have hjk : j = k := hs'
            subst j
            exact ⟨.omega, trivial, infBranch_fin_bisimN_omega d k (Nat.le_of_succ_le_succ hle)⟩
        | p => exact False.elim hs'
        | q => exact False.elim hs'
        | omega => exact False.elim hs'
      · cases a
        cases t' with
        | omega =>
            exact ⟨.fin k, rfl, infBranch_fin_bisimN_omega d k (Nat.le_of_succ_le_succ hle)⟩
        | p => exact False.elim ht'
        | q => exact False.elim ht'
        | fin _ => exact False.elim ht'

/-- `p` and `q` are `n`-step bisimilar for EVERY finite depth `n : ℕ`. -/
theorem infBranch_p_bisimN_q : ∀ n : ℕ, BisimN infBranchLTS n .p .q
  | 0 => trivial
  | n + 1 => by
      refine ⟨fun a s' hs' => ?_, fun a t' ht' => ?_⟩
      · cases a
        cases s' with
        | fin k => exact ⟨.fin k, trivial, bisimN_refl infBranchLTS n (.fin k)⟩
        | p => exact False.elim hs'
        | q => exact False.elim hs'
        | omega => exact False.elim hs'
      · cases a
        cases t' with
        | fin k => exact ⟨.fin k, trivial, bisimN_refl infBranchLTS n (.fin k)⟩
        | omega => exact ⟨.fin n, trivial, infBranch_fin_bisimN_omega n n (Nat.le_refl n)⟩
        | p => exact False.elim ht'
        | q => exact False.elim ht'

/-- `p` and `q` satisfy the exact same Hennessy–Milner Logic formulas despite not being
strongly bisimilar. -/
theorem infBranch_p_hmlEquiv_q : HMLEquiv infBranchLTS .p .q :=
  fun φ => bisimN_imp_hmlSat φ (infBranch_p_bisimN_q (hmlDepth φ)) (Nat.le_refl _)

/-- **Image-Finiteness Sharpness Counterexample (`hm85_infinite_branching_counterexample`):**
Without image-finiteness, both `ω`-closure of `BisimN` and the Hennessy–Milner Theorem fail:
`infBranchLTS` has `¬ ImageFinite`, `∀ n, BisimN n .p .q`, and `HMLEquiv .p .q`, yet
`¬ Bisim .p .q`. -/
theorem hm85_infinite_branching_counterexample :
    ¬ ImageFinite infBranchLTS ∧
    (∀ n : ℕ, BisimN infBranchLTS n .p .q) ∧
    (∀ φ : HML Unit, hmlSat infBranchLTS .p φ ↔ hmlSat infBranchLTS .q φ) ∧
    ¬ Bisim infBranchLTS .p .q :=
  ⟨infBranchLTS_not_imageFinite,
   infBranch_p_bisimN_q,
   infBranch_p_hmlEquiv_q,
   infBranch_p_not_bisim_q⟩

end PNP.HM85ModalLogicAndHennessyMilnerCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80KnuthBendixConfluenceTheorem

/-!
# Beckmann–Moser (2024): Disjoint Parallel Reduction, Residuals, and Generalised Ancestors

This module formalizes the rewriting foundations of Arnold Beckmann and Georg Moser,
*"On Complexity of Confluence and Church-Rosser Proofs"*, *MFCS 2024*, LIPIcs Vol. 306, Art. 21,
pp. 21:1–21:16 (`doi:10.4230/LIPIcs.MFCS.2024.21`), Sections 2 and 4, anchored on
`PNP.Huet80KnuthBendixConfluenceTheorem`.

## Scope and Clean-Cone Honesty

- **No additional Mathlib imports:** Imports only `PNP.Huet80KnuthBendixConfluenceTheorem`
  (transitively `Mathlib.Data.Finset.Card` and `Mathlib.Data.List.Nodup`, which pull a 1-file
  strict real-analysis dependency in the Mathlib graph of `Huet80TermUnificationCriticalPairCore`).
  No real or floating-point types appear anywhere in this formalization.
- **Disjoint parallel steps vs. `Huet80.ParStep`:** `Huet80KnuthBendixConfluenceTheorem.ParStep`
  permits nested reduction inside matched substitutions, whereas Beckmann–Moser Definition 4
  contracts only pairwise-disjoint redexes without rewriting inside matched substitutions. We
  define `DisjointParStep`, prove `DisjointParStep.toParStep` into `Huet80.ParStep`, and prove
  Lemma 5 (diamond), Proposition 6 (unique pairwise-disjoint residuals `T / S`), and
  Proposition 11 (generalised-ancestor path independence across all positions, including variables).
-/

namespace PNP.BeckmannMoser24DisjointParAndGACore

open PNP.Huet80AbstractRewritingCore
open PNP.Huet80TermUnificationCriticalPairCore
open PNP.Huet80KnuthBendixConfluenceTheorem

/-! ## Section 1: Position Geometry and Variable Lookup -/

private theorem getElem?_some_elim {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : ∃ hi : i < l.length, l[i] = a := by
  have hi : i < l.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  exact ⟨hi, Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)⟩

private theorem nonVar_root_of_isVar_false {F V : Type} {t : Term F V} (h : t.isVar = false) :
    [] ∈ t.nonVarPositions := by
  cases t with | var _ => simp [Term.isVar] at h | app _ _ => simp [Term.nonVarPositions]

/-- If `p₁ ++ a = p₂ ++ b`, then `p₁` and `p₂` are prefix-comparable. -/
theorem posPrefix_or_of_append_eq {p₁ p₂ a b : Pos} (h : p₁ ++ a = p₂ ++ b) :
    PosPrefix p₁ p₂ ∨ PosPrefix p₂ p₁ := by
  induction p₁ generalizing p₂ with
  | nil => exact Or.inl ⟨p₂, rfl⟩
  | cons x xs ih => cases p₂ with
    | nil => exact Or.inr ⟨x :: xs, rfl⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, ht⟩
      rcases ih ht with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
      · exact Or.inr ⟨q, rfl⟩

/-- Looking up `p ++ q` below a variable position `p` returns `some (.var v)` iff `q = []`. -/
theorem atPos_append_of_atPos_var {F V : Type} {t : Term F V} {p q : Pos} {v : V}
    (hat : t.atPos p = some (.var v)) :
    t.atPos (p ++ q) = if q = [] then some (.var v) else none := by
  rw [Term.atPos_append, hat]; cases q <;> simp [Term.atPos]

/-- Distinct variable positions in the same term are disjoint (`PosDisjoint`). -/
theorem posDisjoint_of_atPos_var_ne {F V : Type} {t : Term F V} {p₁ p₂ : Pos} {v₁ v₂ : V}
    (h1 : t.atPos p₁ = some (.var v₁)) (h2 : t.atPos p₂ = some (.var v₂)) (hne : p₁ ≠ p₂) :
    PosDisjoint p₁ p₂ :=
  ⟨fun ⟨q, hq⟩ => by subst hq; have h := atPos_append_of_atPos_var (q := q) h1; rw [h2] at h; cases q <;> simp_all,
   fun ⟨q, hq⟩ => by subst hq; have h := atPos_append_of_atPos_var (q := q) h2; rw [h1] at h; cases q <;> simp_all⟩

/-- No variable position of `t` is a prefix of a non-variable position of `t`. -/
theorem not_posPrefix_var_nonVar {F V : Type} {t : Term F V} {p₁ p₂ : Pos} {v : V}
    (h1 : t.atPos p₁ = some (.var v)) (h2 : p₂ ∈ t.nonVarPositions) : ¬ PosPrefix p₁ p₂ := by
  rintro ⟨q, rfl⟩; rcases Term.mem_nonVarPositions_iff.mp h2 with ⟨_, _, happ⟩
  have h := atPos_append_of_atPos_var (q := q) h1; rw [happ] at h; cases q <;> simp at h

/-- If `p₁ ++ s₁ = p₂ ++ s₂` with `p₁, p₂` variable positions of `t`, all parts coincide. -/
theorem eq_of_atPos_var_append_eq {F V : Type} {t : Term F V} {p₁ p₂ s₁ s₂ : Pos} {v₁ v₂ : V}
    (h1 : t.atPos p₁ = some (.var v₁)) (h2 : t.atPos p₂ = some (.var v₂))
    (heq : p₁ ++ s₁ = p₂ ++ s₂) : p₁ = p₂ ∧ v₁ = v₂ ∧ s₁ = s₂ := by
  have hp : p₁ = p₂ := by
    by_contra hne; have hd := posDisjoint_of_atPos_var_ne h1 h2 hne
    exact (posPrefix_or_of_append_eq heq).elim hd.1 hd.2
  subst hp; rw [h1] at h2; injection h2 with h2'; injection h2' with hv
  exact ⟨rfl, hv, List.append_cancel_left heq⟩

private def optIsVar {F V : Type} [DecidableEq V] (v : V) : Option (Term F V) → Bool
  | some (.var w) => decide (w = v)
  | _ => false

private theorem optIsVar_eq_true_iff {F V : Type} [DecidableEq V] {v : V} {o : Option (Term F V)} :
    optIsVar v o = true ↔ o = some (.var v) := by
  cases o with | none => simp [optIsVar] | some u => cases u <;> simp [optIsVar]

/-- Find a position of variable `v` in `t`, or `none` if `v ∉ t.vars`. -/
def findVarPos {F V : Type} [DecidableEq V] (t : Term F V) (v : V) : Option Pos :=
  t.positions.find? (fun p => optIsVar v (t.atPos p))

/-- Soundness of `findVarPos`: returning `some p` certifies `t.atPos p = some (.var v)`. -/
theorem findVarPos_sound {F V : Type} [DecidableEq V] {t : Term F V} {v : V} {p : Pos}
    (h : findVarPos t v = some p) : t.atPos p = some (.var v) :=
  optIsVar_eq_true_iff.mp (List.find?_some (p := fun q => optIsVar v (t.atPos q)) h)

/-- Every variable `v ∈ t.vars` occurs at some valid position of `t`. -/
theorem exists_atPos_var_of_mem_vars {F V : Type} [DecidableEq V] {t : Term F V} {v : V}
    (hv : v ∈ t.vars) : ∃ p, t.atPos p = some (.var v) := by
  induction t using Term.ind with
  | hvar w => simp only [Term.vars_var, Finset.mem_singleton] at hv; subst hv; exact ⟨[], rfl⟩
  | happ f args ih =>
    rcases Term.mem_vars_app_iff.mp hv with ⟨u, hu, hvu⟩; rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
    rcases ih args[i] hu hvu with ⟨q, hq⟩; exact ⟨i :: q, by simp [Term.atPos, List.getElem?_eq_getElem hi, hq]⟩

/-- Completeness of `findVarPos`: every `v ∈ t.vars` yields a position with `t.atPos p = some (.var v)`. -/
theorem findVarPos_complete {F V : Type} [DecidableEq V] {t : Term F V} {v : V} (hv : v ∈ t.vars) :
    ∃ p, findVarPos t v = some p ∧ t.atPos p = some (.var v) := by
  rcases exists_atPos_var_of_mem_vars hv with ⟨p₀, hp₀⟩
  have hsome : (findVarPos t v).isSome :=
    List.find?_isSome.mpr ⟨p₀, Term.mem_positions_iff.mpr (by simp [hp₀]), optIsVar_eq_true_iff.mpr hp₀⟩
  cases h : findVarPos t v with | none => rw [h] at hsome; simp at hsome | some p => exact ⟨p, rfl, findVarPos_sound h⟩

/-- Every variable occurring at a valid position of `t` lies in `t.vars`. -/
theorem mem_vars_of_atPos_var {F V : Type} [DecidableEq V]
    {t : Term F V} {p : Pos} {v : V} (hat : t.atPos p = some (.var v)) : v ∈ t.vars := by
  induction p generalizing t with
  | nil => simp only [Term.atPos, Option.some.injEq] at hat; subst hat; simp [Term.vars_var]
  | cons i q ih => cases t with | var _ => simp [Term.atPos] at hat | app f args =>
    simp only [Term.atPos] at hat; cases hget : args[i]? with | none => simp [hget] at hat | some u =>
      rw [hget] at hat; exact Term.mem_vars_app_iff.mpr ⟨u, List.mem_of_getElem? hget, ih hat⟩

/-- In a linear term `t`, every variable occurs at a unique position. -/
theorem atPos_var_unique_of_isLinear {F V : Type} [DecidableEq V]
    {t : Term F V} (hlin : t.IsLinear) {p₁ p₂ : Pos} {v : V}
    (h1 : t.atPos p₁ = some (.var v)) (h2 : t.atPos p₂ = some (.var v)) : p₁ = p₂ := by
  induction t using Term.ind generalizing p₁ p₂ with
  | hvar _ => cases p₁ <;> cases p₂ <;> simp [Term.atPos] at h1 h2 ⊢
  | happ f args ih =>
    cases p₁ with | nil => simp [Term.atPos] at h1 | cons i q₁ =>
    cases p₂ with | nil => simp [Term.atPos] at h2 | cons j q₂ =>
    simp only [Term.atPos] at h1 h2
    cases hgi : args[i]? with | none => simp [hgi] at h1 | some u₁ =>
    cases hgj : args[j]? with | none => simp [hgj] at h2 | some u₂ =>
    rw [hgi] at h1; rw [hgj] at h2
    rcases getElem?_some_elim hgi with ⟨hi, hu₁⟩; rcases getElem?_some_elim hgj with ⟨hj, hu₂⟩
    by_cases hij : i = j
    · subst hij; have : u₁ = u₂ := hu₁.symm.trans hu₂; subst this
      exact congrArg (i :: ·) (ih u₁ (List.mem_of_getElem? hgi)
        (Term.isLinear_app_child hlin (List.mem_of_getElem? hgi)) h1 h2)
    · exact False.elim (Term.isLinear_app_disjoint hlin hi hj hij
        (hu₁ ▸ Term.mem_vars_iff.mp (mem_vars_of_atPos_var h1))
        (hu₂ ▸ Term.mem_vars_iff.mp (mem_vars_of_atPos_var h2)))

/-- In a linear term `t`, `findVarPos t v = some p` whenever `t.atPos p = some (.var v)`. -/
theorem findVarPos_eq_of_isLinear {F V : Type} [DecidableEq V]
    {t : Term F V} (hlin : t.IsLinear) {p : Pos} {v : V} (hat : t.atPos p = some (.var v)) :
    findVarPos t v = some p := by
  rcases findVarPos_complete (mem_vars_of_atPos_var hat) with ⟨q, hf, hq⟩
  rwa [← atPos_var_unique_of_isLinear hlin hq hat]

/-- Split a position `p` at a variable occurrence of `t`: `some (v, p₂)` iff `p = p₁ ++ p₂` with
`t.atPos p₁ = some (.var v)`, and `none` otherwise. -/
def splitAtVar {F V : Type} : Term F V → Pos → Option (V × Pos)
  | .var v, p => some (v, p)
  | .app _ _, [] => none
  | .app _ args, i :: q => match args[i]? with | none => none | some u => splitAtVar u q

/-- Exact characterization of `splitAtVar t p = some (v, p₂)`. -/
theorem splitAtVar_eq_some_iff {F V : Type} {t : Term F V} {p p₂ : Pos} {v : V} :
    splitAtVar t p = some (v, p₂) ↔ ∃ p₁, p = p₁ ++ p₂ ∧ t.atPos p₁ = some (.var v) := by
  induction t using Term.ind generalizing p with
  | hvar w =>
    simp only [splitAtVar, Option.some.injEq, Prod.mk.injEq]
    refine ⟨fun ⟨h1, h2⟩ => ⟨[], h2, by rw [h1]; rfl⟩, fun ⟨p₁, hp, hat⟩ => ?_⟩
    cases p₁ with
    | nil => simp only [Term.atPos, Option.some.injEq] at hat; injection hat with h; exact ⟨h, by simpa using hp⟩
    | cons _ _ => simp [Term.atPos] at hat
  | happ _ args ih => cases p with
    | nil =>
      simp only [splitAtVar, reduceCtorEq, false_iff]
      rintro ⟨p₁, hp, hat⟩; cases p₁ <;> simp [Term.atPos] at hp hat
    | cons i q =>
      simp only [splitAtVar]
      cases hget : args[i]? with
      | none =>
        simp only [reduceCtorEq, false_iff]; rintro ⟨p₁, hp, hat⟩
        cases p₁ with | nil => simp [Term.atPos] at hat | cons j r =>
          injection hp with hij _; subst hij; simp [Term.atPos, hget] at hat
      | some u =>
        rw [ih u (List.mem_of_getElem? hget)]
        refine ⟨fun ⟨r, h1, h2⟩ => ⟨i :: r, by simp [h1], by simp [Term.atPos, hget, h2]⟩, fun ⟨p₁, hp, hat⟩ => ?_⟩
        cases p₁ with | nil => simp [Term.atPos] at hat | cons j r =>
          injection hp with hij hq; subst hij; simp only [Term.atPos, hget] at hat; exact ⟨r, hq, hat⟩

/-- `splitAtVar` returns `none` at every non-variable position of `t`. -/
theorem splitAtVar_eq_none_of_nonVar {F V : Type} {t : Term F V} {p : Pos}
    (hnv : p ∈ t.nonVarPositions) : splitAtVar t p = none := by
  cases h : splitAtVar t p with
  | none => rfl
  | some vp =>
    rcases splitAtVar_eq_some_iff.mp h with ⟨p₁, hp, hat⟩
    exact False.elim (not_posPrefix_var_nonVar hat hnv ⟨vp.2, hp⟩)

/-! ## Section 2: Disjoint Parallel Reduction (Definition 4) and `Huet80.ParStep` Embedding -/

/-- Concrete disjoint-parallel reduction tree `s ⇒_R t` (Beckmann–Moser 2024, Definition 4):
contracts pairwise-disjoint redexes without rewriting inside matched rule substitutions. -/
inductive DisjointParStep {F V : Type} [DecidableEq V] (R : TRS F V) :
    Term F V → Term F V → Type where
  -- Variable reflexivity `x ⇒_R x`.
  | var (v : V) : DisjointParStep R (.var v) (.var v)
  -- Congruence `f(s⃗) ⇒_R f(t⃗)` across pairwise-disjoint child steps.
  | app (f : F) {ss ts : List (Term F V)} (hlen : ss.length = ts.length)
      (args : ∀ (i : Nat) (h1 : i < ss.length) (h2 : i < ts.length),
        DisjointParStep R ss[i] ts[i]) :
      DisjointParStep R (.app f ss) (.app f ts)
  -- Root contraction `lσ ⇒_R rσ` for `l → r ∈ R` without reducing inside `σ`.
  | rule (ρ : Rule F V) (hρ : ρ ∈ R) (σ : Subst F V) {s t : Term F V}
      (hs : s = applySubst σ ρ.lhs) (ht : t = applySubst σ ρ.rhs) :
      DisjointParStep R s t

/-- Explicit embedding `DisjointParStep R s t → ParStep R s t` into
`Huet80KnuthBendixConfluenceTheorem.ParStep`. -/
theorem DisjointParStep.toParStep {F V : Type} [DecidableEq V] {R : TRS F V} :
    {s t : Term F V} → DisjointParStep R s t → ParStep R s t
  | _, _, .var v => ParStep.var v
  | _, _, .app f hlen args =>
    ParStep.app f _ _ hlen (fun i h1 h2 => (args i h1 h2).toParStep)
  | _, _, .rule ρ hρ σ hs ht =>
    hs.symm ▸ ht.symm ▸ ParStep.rule ρ hρ σ σ (fun v => ParStep.refl (σ v))
termination_by s _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem h1)

/-- Reflexive (zero-redex) disjoint parallel step `t ⇒_∅ t`. -/
def DisjointParStep.refl {F V : Type} [DecidableEq V] {R : TRS F V} :
    (t : Term F V) → DisjointParStep R t t
  | .var v => .var v
  | .app f args => .app f rfl (fun i h1 _ => DisjointParStep.refl args[i])
termination_by t => t.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem h1)

/-- Enumerate all redex root positions contracted by a `DisjointParStep`. -/
def DisjointParStep.redexes {F V : Type} [DecidableEq V] {R : TRS F V} :
    {s t : Term F V} → DisjointParStep R s t → List Pos
  | _, _, .var _ => []
  | _, _, .app _ hlen args =>
    (List.finRange _).flatMap (fun i => (args i.1 i.2 (hlen ▸ i.2)).redexes.map (i.1 :: ·))
  | _, _, .rule _ _ _ _ _ => [[]]
termination_by s _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem i.2)

/-- Cast the source and target terms of a `DisjointParStep` along propositional equalities. -/
def DisjointParStep.cast {F V : Type} [DecidableEq V] {R : TRS F V}
    {s₁ s₂ t₁ t₂ : Term F V} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (d : DisjointParStep R s₁ t₁) : DisjointParStep R s₂ t₂ :=
  hs ▸ ht ▸ d

/-- Casting a `DisjointParStep` preserves its redex list. -/
@[simp] theorem DisjointParStep.redexes_cast {F V : Type} [DecidableEq V] {R : TRS F V}
    {s₁ s₂ t₁ t₂ : Term F V} (hs : s₁ = s₂) (ht : t₁ = t₂) (d : DisjointParStep R s₁ t₁) :
    (d.cast hs ht).redexes = d.redexes := by
  subst hs; subst ht; rfl

/-- Membership characterization for redexes of `DisjointParStep.app`. -/
theorem DisjointParStep.mem_redexes_app_iff {F V : Type} [DecidableEq V] {R : TRS F V}
    {f : F} {ss ts : List (Term F V)} (hlen : ss.length = ts.length)
    (args : ∀ (i : Nat) (h1 : i < ss.length) (h2 : i < ts.length), DisjointParStep R ss[i] ts[i])
    {p : Pos} :
    p ∈ (DisjointParStep.app f hlen args).redexes ↔
    ∃ (i : Nat) (h1 : i < ss.length) (h2 : i < ts.length) (q : Pos),
      p = i :: q ∧ q ∈ (args i h1 h2).redexes := by
  simp only [DisjointParStep.redexes, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  exact ⟨fun ⟨⟨i, hi⟩, q, hq, h⟩ => ⟨i, hi, hlen ▸ hi, q, h.symm, hq⟩,
    fun ⟨i, h1, _, q, h, hq⟩ => ⟨⟨i, h1⟩, q, hq, h.symm⟩⟩

/-- Reflexive disjoint parallel steps contract zero redexes. -/
theorem DisjointParStep.redexes_refl {F V : Type} [DecidableEq V] {R : TRS F V} (t : Term F V) :
    (DisjointParStep.refl (R := R) t).redexes = [] := by
  induction t using Term.ind with
  | hvar _ => simp [DisjointParStep.refl, DisjointParStep.redexes]
  | happ f args ih =>
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp; rw [DisjointParStep.refl] at hp
    rcases (DisjointParStep.mem_redexes_app_iff ..).mp hp with ⟨i, h1, _, q, _, hq⟩
    rw [ih args[i] (List.getElem_mem h1)] at hq; cases hq

/-- Every redex position in `d.redexes` is a valid position of the source term `s`. -/
theorem DisjointParStep.redexes_mem_positions {F V : Type} [DecidableEq V] {R : TRS F V} :
    ∀ {s t : Term F V} (d : DisjointParStep R s t) {p : Pos}, p ∈ d.redexes → (s.atPos p).isSome
  | _, _, .var _, _, hp => by simp [DisjointParStep.redexes] at hp
  | _, _, .rule _ _ _ _ _, _, hp => by
    simp only [DisjointParStep.redexes, List.mem_singleton] at hp; subst hp; simp [Term.atPos]
  | _, _, .app f hlen args, p, hp => by
    rcases (DisjointParStep.mem_redexes_app_iff hlen args).mp hp with ⟨i, h1, h2, q, rfl, hq⟩
    simp only [Term.atPos, List.getElem?_eq_getElem h1]
    exact DisjointParStep.redexes_mem_positions (args i h1 h2) hq
termination_by s _ _ _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem h1)

private theorem pairwise_flatMap_finRange {α : Type} {n : Nat} {P : α → α → Prop}
    {g : Fin n → List α} (hin : ∀ i, (g i).Pairwise P)
    (hcross : ∀ i j : Fin n, i.1 < j.1 → ∀ a ∈ g i, ∀ b ∈ g j, P a b) :
    ((List.finRange n).flatMap g).Pairwise P := by
  have hgen : ∀ l : List (Fin n), l.Pairwise (fun i j => i.1 < j.1) → (l.flatMap g).Pairwise P := by
    intro l hpw; induction l with | nil => simp | cons i is ih =>
      simp only [List.pairwise_cons] at hpw; simp only [List.flatMap_cons, List.pairwise_append]
      exact ⟨hin i, ih hpw.2, fun a ha b hb => by
        rcases List.mem_flatMap.mp hb with ⟨j, hj, hbj⟩; exact hcross i j (hpw.1 j hj) a ha b hbj⟩
  have hfin : ∀ m : Nat, (List.finRange m).Pairwise (fun i j => i.1 < j.1) := by
    intro m; induction m with | zero => simp | succ k ih =>
      simpa [List.finRange_succ, List.pairwise_cons, List.pairwise_map] using ih.imp Nat.succ_lt_succ
  exact hgen _ (hfin n)

/-- All redex positions contracted by a `DisjointParStep` are pairwise disjoint (`PosDisjoint`). -/
theorem DisjointParStep.redexes_pairwise_disjoint {F V : Type} [DecidableEq V] {R : TRS F V} :
    ∀ {s t : Term F V} (d : DisjointParStep R s t), d.redexes.Pairwise PosDisjoint
  | _, _, .var _ => by simp [DisjointParStep.redexes]
  | _, _, .rule _ _ _ _ _ => by simp [DisjointParStep.redexes]
  | _, _, .app f hlen args => by
    simp only [DisjointParStep.redexes]
    refine pairwise_flatMap_finRange (fun i => List.pairwise_map.mpr
      ((DisjointParStep.redexes_pairwise_disjoint (args i.1 i.2 (hlen ▸ i.2))).imp
        (fun hab => ⟨fun ⟨q, hq⟩ => hab.1 ⟨q, (List.cons.inj hq).2⟩,
          fun ⟨q, hq⟩ => hab.2 ⟨q, (List.cons.inj hq).2⟩⟩))) (fun i j hij a ha b hb => ?_)
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    exact ⟨fun ⟨_, hr⟩ => by have := (List.cons.inj hr).1; omega,
      fun ⟨_, hr⟩ => by have := (List.cons.inj hr).1; omega⟩
termination_by s _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem i.2)

/-- Every `d.redexes` list is duplicate-free (`Nodup`). -/
theorem DisjointParStep.redexes_nodup {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t : Term F V} (d : DisjointParStep R s t) : d.redexes.Nodup :=
  d.redexes_pairwise_disjoint.imp (fun hne heq => hne.1 ⟨[], by simp [heq]⟩)

/-- Every one-step `TRSStep R s t` embeds as a singleton-redex `DisjointParStep R s t`. -/
theorem exists_disjointParStep_of_trsStep {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t : Term F V} (h : TRSStep R s t) : ∃ d : DisjointParStep R s t, d.redexes.length = 1 := by
  cases h with
  | mk ρ hρ p σ s hat =>
    suffices ∀ (s : Term F V) (p : Pos), s.atPos p = some (applySubst σ ρ.lhs) →
        ∃ d : DisjointParStep R s (s.replaceAt p (applySubst σ ρ.rhs)), d.redexes = [p] by
      rcases this s p hat with ⟨d, hd⟩; exact ⟨d, by simp [hd]⟩
    intro s p; induction p generalizing s with
    | nil =>
      intro hat; simp only [Term.atPos, Option.some.injEq] at hat
      exact ⟨.rule ρ hρ σ hat (by simp), by simp [DisjointParStep.redexes]⟩
    | cons i p' ih =>
      intro hat; cases s with | var _ => simp [Term.atPos] at hat | app f args =>
      simp only [Term.atPos] at hat
      cases hget : args[i]? with | none => rw [hget] at hat; simp at hat | some a =>
      rw [hget] at hat; rcases getElem?_some_elim hget with ⟨hi, ha⟩; rcases ih a hat with ⟨da, hda⟩
      have hrep_eq : (Term.replaceAtList args i p' (applySubst σ ρ.rhs))[i]'(by simp; exact hi) =
          a.replaceAt p' (applySubst σ ρ.rhs) :=
        (getElem?_some_elim (by rw [Term.getElem?_replaceAtList_eq, hget, Option.map_some])).2
      have hrep_ne : ∀ j (hj : j < args.length), j ≠ i →
          (Term.replaceAtList args i p' (applySubst σ ρ.rhs))[j]'(by simp; exact hj) = args[j] := fun j hj hne =>
        (getElem?_some_elim (by rw [Term.getElem?_replaceAtList_ne args (Ne.symm hne), List.getElem?_eq_getElem hj])).2
      let step : DisjointParStep R (.app f args) (.app f (Term.replaceAtList args i p' (applySubst σ ρ.rhs))) :=
        .app f (by simp) (fun j h1 _ =>
          if hji : j = i then da.cast (by subst hji; exact ha.symm) (by subst hji; exact hrep_eq.symm)
          else (DisjointParStep.refl args[j]).cast rfl (hrep_ne j h1 hji).symm)
      have hmem : ∀ q, q ∈ step.redexes ↔ q = i :: p' := fun q => by
        rw [DisjointParStep.mem_redexes_app_iff]
        refine ⟨fun ⟨j, _, _, r, hq, hr⟩ => ?_, fun hq => ⟨i, hi, by simp [hi], p', hq, by simp [hda]⟩⟩
        by_cases hji : j = i
        · subst hji; simp only [↓reduceDIte, DisjointParStep.redexes_cast, hda, List.mem_singleton] at hr; rw [hq, hr]
        · simp only [hji, ↓reduceDIte, DisjointParStep.redexes_cast, DisjointParStep.redexes_refl] at hr; cases hr
      refine ⟨step, ?_⟩
      cases hred : step.redexes with
      | nil => have := (hmem (i :: p')).mpr rfl; rw [hred] at this; cases this
      | cons x xs =>
        have hx : x = i :: p' := (hmem x).mp (by rw [hred]; simp); subst hx
        cases xs with | nil => exact hred | cons y ys =>
          have hnd := step.redexes_nodup; rw [hred, List.nodup_cons] at hnd
          exact False.elim (hnd.1 (by simp [(hmem y).mp (by rw [hred]; simp)]))

/-- Constructively lift a pointwise substitution step across any template term `u`. -/
def DisjointParStep.subst {F V : Type} [DecidableEq V] {R : TRS F V}
    {σ τ : Subst F V} (ds : ∀ v, DisjointParStep R (σ v) (τ v)) :
    (u : Term F V) → DisjointParStep R (applySubst σ u) (applySubst τ u)
  | .var v => ds v
  | .app f args =>
    (DisjointParStep.app f (by simp) (fun i h1 h2 =>
      (DisjointParStep.subst ds (args[i]'(by simpa using h1))).cast
        (List.getElem_map ..).symm (List.getElem_map ..).symm)).cast
      (applySubst_app ..).symm (applySubst_app ..).symm
termination_by u => u.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem (by simpa using h1))

/-- Exact characterization of redex positions in `DisjointParStep.subst ds u`. -/
theorem DisjointParStep.mem_redexes_subst_iff {F V : Type} [DecidableEq V] {R : TRS F V}
    {σ τ : Subst F V} (ds : ∀ v, DisjointParStep R (σ v) (τ v)) (u : Term F V) {p : Pos} :
    p ∈ (DisjointParStep.subst ds u).redexes ↔
    ∃ p₁ p₂ v, p = p₁ ++ p₂ ∧ u.atPos p₁ = some (.var v) ∧ p₂ ∈ (ds v).redexes := by
  induction u using Term.ind generalizing p with
  | hvar v =>
    rw [DisjointParStep.subst]
    refine ⟨fun hp => ⟨[], p, v, rfl, rfl, hp⟩, fun ⟨p₁, p₂, w, hp, hat, hp₂⟩ => ?_⟩
    cases p₁ with | cons _ _ => simp [Term.atPos] at hat | nil =>
      simp only [Term.atPos, Option.some.injEq] at hat; injection hat with h; subst h; simpa using hp.symm ▸ hp₂
  | happ f args ih =>
    rw [DisjointParStep.subst, DisjointParStep.redexes_cast, DisjointParStep.mem_redexes_app_iff]
    refine ⟨fun ⟨i, h1, _, q, hp, hq⟩ => ?_, fun ⟨p₁, p₂, v, hp, hat, hp₂⟩ => ?_⟩
    · have hi : i < args.length := by simpa using h1
      rw [DisjointParStep.redexes_cast] at hq
      rcases (ih args[i] (List.getElem_mem hi)).mp hq with ⟨r₁, r₂, v, rfl, hat, hr₂⟩
      exact ⟨i :: r₁, r₂, v, hp, by simp [Term.atPos, List.getElem?_eq_getElem hi, hat], hr₂⟩
    · cases p₁ with | nil => simp [Term.atPos] at hat | cons i r₁ =>
      simp only [Term.atPos] at hat
      cases hget : args[i]? with | none => simp [hget] at hat | some a =>
      rw [hget] at hat; rcases getElem?_some_elim hget with ⟨hi, ha⟩; subst ha
      refine ⟨i, by simpa using hi, by simpa using hi, r₁ ++ p₂, hp, ?_⟩
      rw [DisjointParStep.redexes_cast]; exact (ih args[i] (List.getElem_mem hi)).mpr ⟨r₁, p₂, v, rfl, hat, hp₂⟩

/-! ## Section 3: Position-Level Generalised Ancestors (`stepGA`) & Step Determinism -/

/-- Position-level generalised-ancestor map `stepGA d : Pos → Pos` across all valid tree positions
(function symbols and variables alike). -/
def stepGA {F V : Type} [DecidableEq V] {R : TRS F V} :
    {s t : Term F V} → DisjointParStep R s t → Pos → Pos
  | _, _, .var _, p => p
  | _, _, .app _ _ _, [] => []
  | _, _, .app _ hlen args, i :: q =>
    if h1 : i < _ then i :: stepGA (args i h1 (hlen ▸ h1)) q else i :: q
  | _, _, .rule ρ _ _ _ _, p =>
    match splitAtVar ρ.rhs p with
    | none => []
    | some (v, p₂) => match findVarPos ρ.lhs v with | none => [] | some q_v => q_v ++ p₂
termination_by s _ _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem h1)

/-- Casting a `DisjointParStep` preserves `stepGA`. -/
@[simp] theorem stepGA_cast {F V : Type} [DecidableEq V] {R : TRS F V}
    {s₁ s₂ t₁ t₂ : Term F V} (hs : s₁ = s₂) (ht : t₁ = t₂) (d : DisjointParStep R s₁ t₁) (p : Pos) :
    stepGA (d.cast hs ht) p = stepGA d p := by
  subst hs; subst ht; rfl

/-- On a reflexive step, `stepGA` is the identity on all positions. -/
theorem stepGA_refl {F V : Type} [DecidableEq V] {R : TRS F V} (t : Term F V) (p : Pos) :
    stepGA (DisjointParStep.refl (R := R) t) p = p := by
  induction t using Term.ind generalizing p with
  | hvar _ => simp [DisjointParStep.refl, stepGA]
  | happ f args ih => cases p with
    | nil => simp [DisjointParStep.refl, stepGA]
    | cons i q =>
      simp only [DisjointParStep.refl, stepGA]
      split; · rename_i h1; rw [ih args[i] (List.getElem_mem h1)]
      · rfl

/-- `stepGA` preserves valid positions (for both function symbols and variables). -/
theorem stepGA_mem_positions {F V : Type} [DecidableEq V] {R : TRS F V} :
    ∀ {s t : Term F V} (d : DisjointParStep R s t) {p : Pos},
      (t.atPos p).isSome → (s.atPos (stepGA d p)).isSome
  | _, _, .var _, _, hp => by simpa [stepGA] using hp
  | _, _, .app _ _ _, [], _ => by simp [stepGA, Term.atPos]
  | _, _, .app f hlen args, i :: q, hp => by
    simp only [Term.atPos] at hp
    cases hget : (_ : List (Term F V))[i]? with | none => rw [hget] at hp; simp at hp | some u =>
    rw [hget] at hp; rcases getElem?_some_elim hget with ⟨h2, hu⟩; rw [← hu] at hp
    have h1 : i < _ := hlen.symm ▸ h2
    simp only [stepGA, h1, ↓reduceDIte, Term.atPos, List.getElem?_eq_getElem h1]
    exact stepGA_mem_positions (args i h1 h2) hp
  | _, _, .rule ρ _ σ hs ht, p, hp => by
    subst hs; subst ht; simp only [stepGA]
    cases hsp : splitAtVar ρ.rhs p with | none => simp [Term.atPos] | some vp =>
    rcases vp with ⟨v, p₂⟩; rcases splitAtVar_eq_some_iff.mp hsp with ⟨p₁, rfl, hp₁⟩
    rcases findVarPos_complete (ρ.vars_subset (mem_vars_of_atPos_var hp₁)) with ⟨q_v, hfv, hqv⟩
    dsimp only; rw [hfv, Term.atPos_append, Term.atPos_applySubst_of_atPos hqv]
    rw [Term.atPos_append, Term.atPos_applySubst_of_atPos hp₁] at hp; simpa [applySubst_var] using hp
termination_by s _ _ _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem h1)

/-- On a rule step `lσ → rσ`, `stepGA` maps non-variable positions of `r` to `[]`. -/
theorem stepGA_rule_nonVar {F V : Type} [DecidableEq V] {R : TRS F V}
    {ρ : Rule F V} (hρ : ρ ∈ R) (σ : Subst F V) {s t : Term F V}
    (hs : s = applySubst σ ρ.lhs) (ht : t = applySubst σ ρ.rhs)
    {p : Pos} (hnv : p ∈ ρ.rhs.nonVarPositions) :
    stepGA (DisjointParStep.rule ρ hρ σ hs ht) p = [] := by
  simp [stepGA, splitAtVar_eq_none_of_nonVar hnv]

/-- On a rule step `lσ → rσ` (`l` linear), `stepGA` maps `p₁ ++ p₂` under `v` in `r` to `q_v ++ p₂`. -/
theorem stepGA_rule_var {F V : Type} [DecidableEq V] {R : TRS F V}
    {ρ : Rule F V} (hρ : ρ ∈ R) (hlin : ρ.lhs.IsLinear) (σ : Subst F V) {s t : Term F V}
    (hs : s = applySubst σ ρ.lhs) (ht : t = applySubst σ ρ.rhs)
    {p₁ q_v p₂ : Pos} {v : V}
    (hr : ρ.rhs.atPos p₁ = some (.var v)) (hl : ρ.lhs.atPos q_v = some (.var v)) :
    stepGA (DisjointParStep.rule ρ hρ σ hs ht) (p₁ ++ p₂) = q_v ++ p₂ := by
  simp [stepGA, splitAtVar_eq_some_iff.mpr ⟨p₁, rfl, hr⟩, findVarPos_eq_of_isLinear hlin hl]

/-- On `DisjointParStep.subst ds u`, `stepGA` fixes every non-variable position of `u`. -/
theorem stepGA_subst_nonVar {F V : Type} [DecidableEq V] {R : TRS F V}
    {σ τ : Subst F V} (ds : ∀ v, DisjointParStep R (σ v) (τ v))
    {u : Term F V} {p : Pos} (hnv : p ∈ u.nonVarPositions) :
    stepGA (DisjointParStep.subst ds u) p = p := by
  induction u using Term.ind generalizing p with
  | hvar _ => simp [Term.nonVarPositions] at hnv
  | happ f args ih => cases p with
    | nil => simp [DisjointParStep.subst, stepGA]
    | cons i q =>
      simp only [Term.nonVarPositions, List.mem_cons, reduceCtorEq, false_or,
        Term.mem_nonVarPositionsList_iff, Nat.zero_add] at hnv
      rcases hnv with ⟨j, q', a, hcons, hget, hq'⟩
      injection hcons with hij hqq; subst hij; subst hqq
      rcases getElem?_some_elim hget with ⟨hi, ha⟩; subst ha
      have h1 : i < (args.map (applySubst σ)).length := by simpa using hi
      rw [DisjointParStep.subst, stepGA_cast]; simp only [stepGA, h1, ↓reduceDIte, stepGA_cast]
      rw [ih args[i] (List.getElem_mem hi) hq']

/-- On `DisjointParStep.subst ds u`, `stepGA` maps `p₁ ++ p₂` under `v` to `p₁ ++ stepGA (ds v) p₂`. -/
theorem stepGA_subst_var {F V : Type} [DecidableEq V] {R : TRS F V}
    {σ τ : Subst F V} (ds : ∀ v, DisjointParStep R (σ v) (τ v))
    {u : Term F V} {p₁ p₂ : Pos} {v : V} (hat : u.atPos p₁ = some (.var v)) :
    stepGA (DisjointParStep.subst ds u) (p₁ ++ p₂) = p₁ ++ stepGA (ds v) p₂ := by
  induction p₁ generalizing u with
  | nil => simp only [Term.atPos, Option.some.injEq] at hat; subst hat; rw [DisjointParStep.subst]; rfl
  | cons i r ih => cases u with
    | var _ => simp [Term.atPos] at hat
    | app f args =>
      simp only [Term.atPos] at hat
      cases hget : args[i]? with | none => simp [hget] at hat | some a =>
      rw [hget] at hat; rcases getElem?_some_elim hget with ⟨hi, ha⟩; subst ha
      have h1 : i < (args.map (applySubst σ)).length := by simpa using hi
      rw [DisjointParStep.subst, stepGA_cast]; simp only [List.cons_append, stepGA, h1, ↓reduceDIte, stepGA_cast]
      rw [ih hat]

/-- Congruence of `stepGA (DisjointParStep.subst ds u)` under agreement of `ds` on `u.vars`. -/
theorem stepGA_subst_congr {F V : Type} [DecidableEq V] {R : TRS F V}
    {u : Term F V} {σ τ₁ τ₂ : Subst F V}
    {ds₁ : ∀ v, DisjointParStep R (σ v) (τ₁ v)} {ds₂ : ∀ v, DisjointParStep R (σ v) (τ₂ v)}
    (hga : ∀ v ∈ u.vars, ∀ q, ((τ₁ v).atPos q).isSome → stepGA (ds₁ v) q = stepGA (ds₂ v) q)
    {p : Pos} (hp : ((applySubst τ₁ u).atPos p).isSome) :
    stepGA (DisjointParStep.subst ds₁ u) p = stepGA (DisjointParStep.subst ds₂ u) p := by
  cases hpos : (applySubst τ₁ u).atPos p with
  | none => rw [hpos] at hp; simp at hp
  | some w =>
    rcases Term.atPos_applySubst_cases hpos with ⟨f, args, hnv, _⟩ | ⟨p₁, p₂, v, rfl, hp₁, hp₂⟩
    · have hm := Term.mem_nonVarPositions_iff.mpr ⟨f, args, hnv⟩
      rw [stepGA_subst_nonVar ds₁ hm, stepGA_subst_nonVar ds₂ hm]
    · rw [stepGA_subst_var ds₁ hp₁, stepGA_subst_var ds₂ hp₁]
      exact congrArg (p₁ ++ ·) (hga v (mem_vars_of_atPos_var hp₁) p₂ (by simp [hp₂]))

/-- Congruence of `(DisjointParStep.subst ds u).redexes` membership under agreement on `u.vars`. -/
theorem mem_redexes_subst_congr {F V : Type} [DecidableEq V] {R : TRS F V}
    {u : Term F V} {σ₁ σ₂ τ₁ τ₂ : Subst F V}
    {ds₁ : ∀ v, DisjointParStep R (σ₁ v) (τ₁ v)} {ds₂ : ∀ v, DisjointParStep R (σ₂ v) (τ₂ v)}
    (hred : ∀ v ∈ u.vars, ∀ q, q ∈ (ds₁ v).redexes ↔ q ∈ (ds₂ v).redexes) {p : Pos} :
    p ∈ (DisjointParStep.subst ds₁ u).redexes ↔ p ∈ (DisjointParStep.subst ds₂ u).redexes := by
  simp only [DisjointParStep.mem_redexes_subst_iff]
  exact ⟨fun ⟨p₁, p₂, v, hp, h1, h2⟩ => ⟨p₁, p₂, v, hp, h1, (hred v (mem_vars_of_atPos_var h1) p₂).mp h2⟩,
    fun ⟨p₁, p₂, v, hp, h1, h2⟩ => ⟨p₁, p₂, v, hp, h1, (hred v (mem_vars_of_atPos_var h1) p₂).mpr h2⟩⟩

/-- **Orthogonal Rule Uniqueness:** If `σ₁(ρ₁.lhs) = σ₂(ρ₂.lhs)` in a non-overlapping TRS,
then `ρ₁ = ρ₂` and `σ₁(ρ₁.rhs) = σ₂(ρ₂.rhs)`. -/
theorem orthogonal_rule_eq_of_lhs_eq {F V : Type} [DecidableEq V] {R : TRS F V}
    (hno : IsNonOverlapping R) {ρ₁ ρ₂ : Rule F V} (hρ₁ : ρ₁ ∈ R) (hρ₂ : ρ₂ ∈ R)
    {σ₁ σ₂ : Subst F V} (heq : applySubst σ₁ ρ₁.lhs = applySubst σ₂ ρ₂.lhs) :
    ρ₁ = ρ₂ ∧ applySubst σ₁ ρ₁.rhs = applySubst σ₂ ρ₂.rhs := by
  have hρ : ρ₁ = ρ₂ := by
    by_contra hne
    exact hno ρ₁ hρ₁ ρ₂ hρ₂ [] (nonVar_root_of_isVar_false ρ₁.lhs_not_var) ρ₁.lhs rfl (Or.inl hne) ⟨σ₁, σ₂, heq⟩
  subst hρ
  exact ⟨rfl, applySubst_eq_of_eq_on_vars
    (fun v hv => eq_on_vars_of_applySubst_eq heq v (ρ₁.vars_subset hv))⟩

private theorem not_mem_redexes_nil_app {F V : Type} [DecidableEq V] {R : TRS F V}
    {f : F} {ss ts : List (Term F V)} (hlen : ss.length = ts.length)
    (args : ∀ (i : Nat) (h1 : i < ss.length) (h2 : i < ts.length), DisjointParStep R ss[i] ts[i]) :
    [] ∉ (DisjointParStep.app f hlen args).redexes := by
  intro hm; rcases (DisjointParStep.mem_redexes_app_iff hlen args).mp hm with ⟨_, _, _, _, h, _⟩; cases h

private theorem rule_not_var {F V : Type} [DecidableEq V] {ρ : Rule F V} {σ : Subst F V} {v : V}
    (h : Term.var v = applySubst σ ρ.lhs) : False := by
  cases hl : ρ.lhs with
  | var _ => have hnv := ρ.lhs_not_var; rw [hl] at hnv; simp [Term.isVar] at hnv
  | app _ _ => rw [hl, applySubst_app] at h; cases h

private theorem same_redexes_app_child {F V : Type} [DecidableEq V] {R : TRS F V}
    {f : F} {ss ts₁ ts₂ : List (Term F V)} (h1 : ss.length = ts₁.length) (h2 : ss.length = ts₂.length)
    (a1 : ∀ i (hi : i < ss.length) (ht : i < ts₁.length), DisjointParStep R ss[i] ts₁[i])
    (a2 : ∀ i (hi : i < ss.length) (ht : i < ts₂.length), DisjointParStep R ss[i] ts₂[i])
    (hsame : ∀ p, p ∈ (DisjointParStep.app f h1 a1).redexes ↔ p ∈ (DisjointParStep.app f h2 a2).redexes)
    {i : Nat} (hi : i < ss.length) (q : Pos) :
    q ∈ (a1 i hi (h1 ▸ hi)).redexes ↔ q ∈ (a2 i hi (h2 ▸ hi)).redexes := by
  have h := hsame (i :: q)
  rw [DisjointParStep.mem_redexes_app_iff, DisjointParStep.mem_redexes_app_iff] at h
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rcases h.mp ⟨i, hi, h1 ▸ hi, q, rfl, hq⟩ with ⟨_, _, _, _, hc, hr⟩
    injection hc with e1 e2; subst e1; subst e2; exact hr
  · rcases h.mpr ⟨i, hi, h2 ▸ hi, q, rfl, hq⟩ with ⟨_, _, _, _, hc, hr⟩
    injection hc with e1 e2; subst e1; subst e2; exact hr

/-- **Determinism of Disjoint Parallel Steps from Redex Positions:** In an orthogonal TRS, any two
disjoint parallel steps from `s` with the same redex set yield identical target terms and identical
`stepGA` maps on every valid position. -/
theorem disjointParStep_unique_of_same_redexes {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) :
    ∀ {s t₁ t₂ : Term F V} (d₁ : DisjointParStep R s t₁) (d₂ : DisjointParStep R s t₂),
      (∀ p, p ∈ d₁.redexes ↔ p ∈ d₂.redexes) →
      t₁ = t₂ ∧ ∀ p, (t₁.atPos p).isSome → stepGA d₁ p = stepGA d₂ p
  | _, _, _, .var _, .var _, _ => ⟨rfl, fun _ _ => rfl⟩
  | _, _, _, .rule ρ₁ hρ₁ σ₁ hs₁ ht₁, .rule ρ₂ hρ₂ σ₂ hs₂ ht₂, _ => by
    rcases orthogonal_rule_eq_of_lhs_eq horth.2 hρ₁ hρ₂ (hs₁.symm.trans hs₂) with ⟨rfl, hrhs⟩
    exact ⟨ht₁.trans (hrhs.trans ht₂.symm), fun _ _ => by simp [stepGA]⟩
  | _, _, _, .rule _ _ _ _ _, .app f hl a, hs =>
    False.elim (not_mem_redexes_nil_app hl a ((hs []).mp (by simp [DisjointParStep.redexes])))
  | _, _, _, .app f hl a, .rule _ _ _ _ _, hs =>
    False.elim (not_mem_redexes_nil_app hl a ((hs []).mpr (by simp [DisjointParStep.redexes])))
  | _, _, _, .var _, .rule _ _ _ hs _, _ => False.elim (rule_not_var hs)
  | _, _, _, .rule _ _ _ hs _, .var _, _ => False.elim (rule_not_var hs)
  | _, _, _, .app f (ss := ss) (ts := ts₁) hlen₁ args₁, .app _ (ts := ts₂) hlen₂ args₂, hsame => by
    have hchild : ∀ i (h0 : i < ss.length), ts₁[i]'(hlen₁ ▸ h0) = ts₂[i]'(hlen₂ ▸ h0) ∧
        ∀ q, ((ts₁[i]'(hlen₁ ▸ h0)).atPos q).isSome →
          stepGA (args₁ i h0 (hlen₁ ▸ h0)) q = stepGA (args₂ i h0 (hlen₂ ▸ h0)) q := fun i h0 =>
      disjointParStep_unique_of_same_redexes horth (args₁ i h0 (hlen₁ ▸ h0))
        (args₂ i h0 (hlen₂ ▸ h0)) (same_redexes_app_child hlen₁ hlen₂ args₁ args₂ hsame h0)
    refine ⟨congrArg (Term.app f) (List.ext_getElem (hlen₁.symm.trans hlen₂)
      (fun i h1 _ => (hchild i (hlen₁.symm ▸ h1)).1)), fun p hp => ?_⟩
    cases p with | nil => simp [stepGA] | cons i q =>
    simp only [Term.atPos] at hp
    cases hget : ts₁[i]? with | none => rw [hget] at hp; simp at hp | some u =>
    rw [hget] at hp; rcases getElem?_some_elim hget with ⟨h1, hu⟩; rw [← hu] at hp
    have h0 : i < ss.length := hlen₁.symm ▸ h1
    simp only [stepGA, h0, ↓reduceDIte]; exact congrArg (i :: ·) ((hchild i h0).2 q hp)
termination_by s _ _ _ _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem h0)

private theorem unique_tgt_of_same_redexes_eq_src {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) {s₁ s₂ t₁ t₂ : Term F V} (hs : s₁ = s₂)
    (d₁ : DisjointParStep R s₁ t₁) (d₂ : DisjointParStep R s₂ t₂)
    (h : ∀ p, p ∈ d₁.redexes ↔ p ∈ d₂.redexes) : t₁ = t₂ := by
  subst hs; exact (disjointParStep_unique_of_same_redexes horth d₁ d₂ h).1

/-! ## Section 4: Constructive Diamond Square (Lemma 5, Proposition 6, Proposition 11) -/

/-- Constructive decomposition of `d : DisjointParStep R s t` along a linear non-overlapping
pattern `u` with `s = applySubst σ u`. -/
structure DecompResult {F V : Type} [DecidableEq V] (R : TRS F V)
    (u : Term F V) (σ : Subst F V) {s t : Term F V} (d : DisjointParStep R s t) where
  -- Target substitution `τ` with `t = applySubst τ u`.
  τ : Subst F V
  -- Pointwise disjoint parallel steps `σ v ⇒_R τ v`.
  sub : ∀ v, DisjointParStep R (σ v) (τ v)
  -- Target term matches `applySubst τ u`.
  ht : t = applySubst τ u
  -- `stepGA d` agrees with `stepGA (DisjointParStep.subst sub u)` on all valid positions of `t`.
  hga : ∀ p, (t.atPos p).isSome → stepGA d p = stepGA (DisjointParStep.subst sub u) p
  -- Redex positions of `d` coincide with those of `DisjointParStep.subst sub u`.
  hredex : ∀ p, p ∈ d.redexes ↔ p ∈ (DisjointParStep.subst sub u).redexes

private theorem getElem_eq_applySubst_of_map {F V : Type} {σ : Subst F V} {us ss : List (Term F V)}
    (hss : ss = us.map (applySubst σ)) {i : Nat} (h0 : i < us.length) (h1 : i < ss.length) :
    ss[i] = applySubst σ us[i] := by
  have hg := congrArg (fun l => l[i]?) hss
  simp only [List.getElem?_map, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    Option.map_some, Option.some.injEq] at hg; exact hg

private def glueDecomp {F V : Type} [DecidableEq V] {R : TRS F V} (σ : Subst F V) :
    (us : List (Term F V)) → {ss ts : List (Term F V)} →
    (hss : ss = us.map (applySubst σ)) → (hlen : ss.length = ts.length) →
    (args : ∀ (i : Nat) (h1 : i < ss.length) (h2 : i < ts.length), DisjointParStep R ss[i] ts[i]) →
    (Term.varListList us).Nodup →
    (∀ i (h0 : i < us.length) (h1 : i < ss.length) (h2 : i < ts.length),
      DecompResult R us[i] σ (args i h1 h2)) →
    Σ' (τ : Subst F V) (sub : ∀ v, DisjointParStep R (σ v) (τ v)),
      ts = us.map (applySubst τ) ∧
      (∀ i (h0 : i < us.length) (h1 : i < ss.length) (h2 : i < ts.length) (q : Pos),
        (ts[i].atPos q).isSome → stepGA (args i h1 h2) q = stepGA (DisjointParStep.subst sub us[i]) q) ∧
      (∀ i (h0 : i < us.length) (h1 : i < ss.length) (h2 : i < ts.length) (q : Pos),
        q ∈ (args i h1 h2).redexes ↔ q ∈ (DisjointParStep.subst sub us[i]).redexes)
  | [], [], [], _, _, _, _, _ =>
    ⟨σ, fun v => DisjointParStep.refl (σ v), rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | [], _ :: _, _, hss, _, _, _, _ => by cases hss
  | _ :: _, [], _, hss, _, _, _, _ => by cases hss
  | _ :: _, _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | u :: us, _ :: _, t :: ts, hss, hlen, args, hnodup, hdec =>
    let hnd := List.nodup_append.mp hnodup
    let r0 := hdec 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    let ⟨τ₁, sub₁, hts₁, hga₁, hred₁⟩ :=
      glueDecomp σ us (List.cons.inj hss).2 (Nat.succ.inj hlen)
        (fun i h1 h2 => args (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)) hnd.2.1
        (fun i h0 h1 h2 => hdec (i + 1) (Nat.succ_lt_succ h0) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    let pair (v : V) : Σ w : Term F V, DisjointParStep R (σ v) w :=
      if v ∈ u.vars then ⟨r0.τ v, r0.sub v⟩ else ⟨τ₁ v, sub₁ v⟩
    let τ : Subst F V := fun v => (pair v).1
    let sub : ∀ v, DisjointParStep R (σ v) (τ v) := fun v => (pair v).2
    have hpu : ∀ v ∈ u.vars, pair v = ⟨r0.τ v, r0.sub v⟩ := fun v hv => by simp [pair, hv]
    have hpus : ∀ b ∈ us, ∀ v ∈ b.vars, pair v = ⟨τ₁ v, sub₁ v⟩ := fun b hb v hv => by
      have hn : v ∉ u.vars := fun hvu => hnd.2.2 v (Term.mem_vars_iff.mp hvu) v
        (Term.mem_varListList_iff.mpr ⟨b, hb, Term.mem_vars_iff.mp hv⟩) rfl
      simp [pair, hn]
    have ht_eq : t = applySubst τ u := r0.ht.trans
      (applySubst_eq_of_eq_on_vars (fun v hv => (congrArg Sigma.fst (hpu v hv)).symm))
    have hts_eq : ts = us.map (applySubst τ) := hts₁.trans (List.map_congr_left
      (fun b hb => applySubst_eq_of_eq_on_vars (fun v hv => (congrArg Sigma.fst (hpus b hb v hv)).symm)))
    ⟨τ, sub, by simp [ht_eq, hts_eq], fun i h0 h1 h2 q hq => by
      cases i with
      | zero =>
        rw [r0.hga q hq]
        exact stepGA_subst_congr (τ₁ := r0.τ) (τ₂ := τ)
          (fun v hv r _ => by change stepGA (r0.sub v) r = stepGA (pair v).2 r; rw [hpu v hv]) (r0.ht ▸ hq)
      | succ i' =>
        have hi0 := Nat.lt_of_succ_lt_succ h0; have hi2 := Nat.lt_of_succ_lt_succ h2
        rw [hga₁ i' hi0 (Nat.lt_of_succ_lt_succ h1) hi2 q hq]
        exact stepGA_subst_congr (τ₁ := τ₁) (τ₂ := τ)
          (fun v hv r _ => by
            change stepGA (sub₁ v) r = stepGA (pair v).2 r; rw [hpus us[i'] (List.getElem_mem hi0) v hv])
          (getElem_eq_applySubst_of_map hts₁ hi0 hi2 ▸ hq),
      fun i h0 h1 h2 q => by cases i with
      | zero =>
        exact (r0.hredex q).trans (mem_redexes_subst_congr (fun v hv r => by
          change r ∈ (r0.sub v).redexes ↔ r ∈ (pair v).2.redexes; rw [hpu v hv]))
      | succ i' =>
        have hi0 := Nat.lt_of_succ_lt_succ h0
        exact (hred₁ i' hi0 (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) q).trans
          (mem_redexes_subst_congr (fun v hv r => by
            change r ∈ (sub₁ v).redexes ↔ r ∈ (pair v).2.redexes
            rw [hpus us[i'] (List.getElem_mem hi0) v hv]))⟩

private def buildAppDecomp {F V : Type} [DecidableEq V] {R : TRS F V} (σ : Subst F V)
    (f : F) (us ss ts : List (Term F V))
    (hss : ss = us.map (applySubst σ)) (hlen : ss.length = ts.length)
    (args : ∀ (i : Nat) (h1 : i < ss.length) (h2 : i < ts.length), DisjointParStep R ss[i] ts[i])
    (hlin : (Term.app f us).IsLinear)
    (hchildren : ∀ i (h0 : i < us.length) (h1 : i < ss.length) (h2 : i < ts.length),
      DecompResult R us[i] σ (args i h1 h2)) :
    DecompResult R (.app f us) σ (DisjointParStep.app f hlen args) :=
  let ⟨τ, sub, hts, hga_l, hred_l⟩ := glueDecomp σ us hss hlen args hlin hchildren
  { τ := τ, sub := sub, ht := by simp [applySubst_app, hts]
    hga := fun p hp => by
      cases p with | nil => simp [DisjointParStep.subst, stepGA] | cons i q =>
      simp only [Term.atPos] at hp
      cases hget : ts[i]? with | none => rw [hget] at hp; simp at hp | some a =>
      rw [hget] at hp; rcases getElem?_some_elim hget with ⟨h2, ha⟩; rw [← ha] at hp
      have h1 : i < ss.length := hlen.symm ▸ h2
      have h0 : i < us.length := by rw [hss, List.length_map] at h1; exact h1
      have h1' : i < (us.map (applySubst σ)).length := by simpa using h0
      rw [DisjointParStep.subst, stepGA_cast]; simp only [stepGA, h1, h1', ↓reduceDIte, stepGA_cast]
      exact congrArg (i :: ·) (hga_l i h0 h1 h2 q hp)
    hredex := fun p => by
      rw [DisjointParStep.subst, DisjointParStep.redexes_cast,
        DisjointParStep.mem_redexes_app_iff, DisjointParStep.mem_redexes_app_iff]
      refine ⟨fun ⟨i, h1, h2, q, hp, hq⟩ => ?_, fun ⟨i, h1', _, q, hp, hq⟩ => ?_⟩
      · have h0 : i < us.length := by rw [hss, List.length_map] at h1; exact h1
        exact ⟨i, by simpa using h0, by simpa using h0, q, hp, by
          rw [DisjointParStep.redexes_cast]; exact (hred_l i h0 h1 h2 q).mp hq⟩
      · have h0 : i < us.length := by simpa using h1'
        have h1 : i < ss.length := by rw [hss, List.length_map]; exact h0
        rw [DisjointParStep.redexes_cast] at hq
        exact ⟨i, h1, hlen ▸ h1, q, hp, (hred_l i h0 h1 (hlen ▸ h1) q).mpr hq⟩ }

/-- Constructively decompose a `DisjointParStep R s t` along a linear non-overlapping pattern `u`
with `s = applySubst σ u`. -/
def decomposeDisjointParStep {F V : Type} [DecidableEq V] {R : TRS F V} (σ : Subst F V) :
    (u : Term F V) → {s t : Term F V} → (hs : s = applySubst σ u) →
    (d : DisjointParStep R s t) → u.IsLinear → NoOverlapWith R u → DecompResult R u σ d
  | .var v, s, t, hs, d, _, _ =>
    let hs' : s = σ v := hs
    let pair (w : V) : Σ z : Term F V, DisjointParStep R (σ w) z :=
      if h : w = v then ⟨t, d.cast (by subst h; exact hs') rfl⟩ else ⟨σ w, DisjointParStep.refl (σ w)⟩
    have hpair : pair v = ⟨t, d.cast hs' rfl⟩ := by simp [pair]
    { τ := fun w => (pair w).1, sub := fun w => (pair w).2, ht := by simp [pair]
      hga := fun p _ => by
        rw [DisjointParStep.subst]; change stepGA d p = stepGA (pair v).2 p; rw [hpair]; simp
      hredex := fun p => by
        rw [DisjointParStep.subst]; change p ∈ d.redexes ↔ p ∈ (pair v).2.redexes; rw [hpair]; simp }
  | .app f us, s, t, hs, d, hlin, hno =>
    match s, d, hs with
    | _, .var _, hs => by rw [applySubst_app] at hs; cases hs
    | _, .rule ρ hρ σ' hs' _, hs =>
      False.elim (hno ρ hρ [] (by simp [Term.nonVarPositions]) (.app f us) rfl ⟨σ, σ', hs.symm.trans hs'⟩)
    | _, .app f' (ss := ss) (ts := ts) hlen args, hs => by
      rw [applySubst_app] at hs; injection hs with hf' hss; subst hf'
      exact buildAppDecomp σ f' us ss ts hss hlen args hlin (fun i h0 h1 h2 =>
        decomposeDisjointParStep σ us[i] (getElem_eq_applySubst_of_map hss h0 h1) (args i h1 h2)
          (Term.isLinear_app_child hlin (List.getElem_mem h0)) (noOverlapWith_app_child hno h0))
termination_by u _ _ _ _ _ _ => u.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem h0)

private def decomposeAgainstRuleLHS {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) (ρ : Rule F V) (hρ : ρ ∈ R) (σ : Subst F V)
    {f : F} {ss ts : List (Term F V)} (hs : Term.app f ss = applySubst σ ρ.lhs)
    (hlen : ss.length = ts.length)
    (args : ∀ (i : Nat) (h1 : i < ss.length) (h2 : i < ts.length), DisjointParStep R ss[i] ts[i]) :
    DecompResult R ρ.lhs σ (DisjointParStep.app f hlen args) := by
  cases hlhs : ρ.lhs with
  | var _ => have hnv := ρ.lhs_not_var; rw [hlhs] at hnv; simp [Term.isVar] at hnv
  | app f' us =>
    have hlin : (Term.app f' us).IsLinear := by have := horth.1 ρ hρ; rwa [hlhs] at this
    have hs' : Term.app f ss = applySubst σ (.app f' us) := by rwa [hlhs] at hs
    rw [applySubst_app] at hs'; injection hs' with hf' hss; subst hf'
    exact buildAppDecomp σ f us ss ts hss hlen args hlin (fun i h0 h1 h2 =>
      decomposeDisjointParStep σ us[i] (getElem_eq_applySubst_of_map hss h0 h1) (args i h1 h2)
        (Term.isLinear_app_child hlin (List.getElem_mem h0))
        (noOverlapWith_child_of_nonOverlapping horth.2 hρ hlhs h0))

/-- A complete orthogonal single-square diamond witnessing Lemma 5, Proposition 6 (`T / S` and
`S / T`), Proposition 11 (path independence of generalised ancestors), residual-redex ancestry,
and single-square collision separation (Lemma 13 engine). -/
structure DiamondSquare {F V : Type} [DecidableEq V] (R : TRS F V)
    {s t₁ t₂ : Term F V} (dH : DisjointParStep R s t₁) (dV : DisjointParStep R s t₂) where
  -- Common reduct closing the diamond.
  join : Term F V
  -- Right vertical residual step `dV / dH : t₁ ⇒_R join`.
  vertRes : DisjointParStep R t₁ join
  -- Bottom horizontal residual step `dH / dV : t₂ ⇒_R join`.
  horizRes : DisjointParStep R t₂ join
  -- Proposition 11: single-square path independence of generalised ancestors on all positions.
  ga_comm : ∀ p, (join.atPos p).isSome →
    stepGA dH (stepGA vertRes p) = stepGA dV (stepGA horizRes p)
  -- Every redex of `dV / dH` has its horizontal generalised ancestor in `dV.redexes`.
  vertRes_redex_ga : ∀ q ∈ vertRes.redexes, stepGA dH q ∈ dV.redexes
  -- Every redex of `dH / dV` has its vertical generalised ancestor in `dH.redexes`.
  horizRes_redex_ga : ∀ q ∈ horizRes.redexes, stepGA dV q ∈ dH.redexes
  -- Single-square horizontal collision preservation (core step of Lemma 13).
  horiz_collision_vert_ne : ∀ r₁ r₂, (join.atPos r₁).isSome → (join.atPos r₂).isSome →
    r₁ ≠ r₂ → stepGA horizRes r₁ = stepGA horizRes r₂ → stepGA vertRes r₁ ≠ stepGA vertRes r₂
  -- Symmetric single-square vertical collision preservation.
  vert_collision_horiz_ne : ∀ r₁ r₂, (join.atPos r₁).isSome → (join.atPos r₂).isSome →
    r₁ ≠ r₂ → stepGA vertRes r₁ = stepGA vertRes r₂ → stepGA horizRes r₁ ≠ stepGA horizRes r₂

/-- Swap the horizontal and vertical sides of a `DiamondSquare`. -/
def DiamondSquare.symm {F V : Type} [DecidableEq V] {R : TRS F V}
    {s t₁ t₂ : Term F V} {dH : DisjointParStep R s t₁} {dV : DisjointParStep R s t₂}
    (sq : DiamondSquare R dH dV) : DiamondSquare R dV dH where
  join := sq.join; vertRes := sq.horizRes; horizRes := sq.vertRes
  ga_comm := fun p hp => (sq.ga_comm p hp).symm
  vertRes_redex_ga := sq.horizRes_redex_ga; horizRes_redex_ga := sq.vertRes_redex_ga
  horiz_collision_vert_ne := sq.vert_collision_horiz_ne
  vert_collision_horiz_ne := sq.horiz_collision_vert_ne

private def diamondRuleVsApp {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) (ρ : Rule F V) (hρ : ρ ∈ R) (σ : Subst F V)
    {f : F} {ss ts : List (Term F V)} {t₁ : Term F V}
    (hs : Term.app f ss = applySubst σ ρ.lhs) (ht₁ : t₁ = applySubst σ ρ.rhs)
    (hlen : ss.length = ts.length)
    (args : ∀ (i : Nat) (h1 : i < ss.length) (h2 : i < ts.length), DisjointParStep R ss[i] ts[i]) :
    DiamondSquare R (DisjointParStep.rule ρ hρ σ hs ht₁) (DisjointParStep.app f hlen args) :=
  let dec := decomposeAgainstRuleLHS horth ρ hρ σ hs hlen args
  have hlin : ρ.lhs.IsLinear := horth.1 ρ hρ
  have hlnv : [] ∈ ρ.lhs.nonVarPositions := nonVar_root_of_isVar_false ρ.lhs_not_var
  have hvar_ne_nil : ∀ {q : Pos} {v : V}, ρ.lhs.atPos q = some (.var v) → q ≠ [] := fun hq hnil =>
    not_posPrefix_var_nonVar hq hlnv ⟨[], by simp [hnil]⟩
  { join := applySubst dec.τ ρ.rhs
    vertRes := (DisjointParStep.subst dec.sub ρ.rhs).cast ht₁.symm rfl
    horizRes := DisjointParStep.rule ρ hρ dec.τ dec.ht rfl
    ga_comm := fun p hp => by
      subst ht₁; simp only [stepGA_cast]
      cases hpos : (applySubst dec.τ ρ.rhs).atPos p with | none => rw [hpos] at hp; simp at hp | some _ =>
      rcases Term.atPos_applySubst_cases hpos with ⟨g, bs, hnv, _⟩ | ⟨p₁, p₂, v, rfl, hp₁, hp₂⟩
      · have hm := Term.mem_nonVarPositions_iff.mpr ⟨g, bs, hnv⟩
        rw [stepGA_subst_nonVar dec.sub hm, stepGA_rule_nonVar hρ σ hs rfl hm,
          stepGA_rule_nonVar hρ dec.τ dec.ht rfl hm, dec.hga [] (by simp [Term.atPos]),
          stepGA_subst_nonVar dec.sub hlnv]
      · rcases findVarPos_complete (ρ.vars_subset (mem_vars_of_atPos_var hp₁)) with ⟨q_v, _, hqv⟩
        rw [stepGA_subst_var dec.sub hp₁, stepGA_rule_var hρ hlin σ hs rfl hp₁ hqv,
          stepGA_rule_var hρ hlin dec.τ dec.ht rfl hp₁ hqv,
          dec.hga (q_v ++ p₂) (by rw [dec.ht, Term.atPos_append, Term.atPos_applySubst_of_atPos hqv]; simp [hp₂]),
          stepGA_subst_var dec.sub hqv]
    vertRes_redex_ga := fun q hq => by
      subst ht₁; rw [DisjointParStep.redexes_cast] at hq
      rcases (DisjointParStep.mem_redexes_subst_iff dec.sub ρ.rhs).mp hq with ⟨p₁, p₂, v, rfl, hp₁, hp₂⟩
      rcases findVarPos_complete (ρ.vars_subset (mem_vars_of_atPos_var hp₁)) with ⟨q_v, _, hqv⟩
      rw [stepGA_rule_var hρ hlin σ hs rfl hp₁ hqv, dec.hredex, DisjointParStep.mem_redexes_subst_iff]
      exact ⟨q_v, p₂, v, rfl, hqv, hp₂⟩
    horizRes_redex_ga := fun q hq => by
      simp only [DisjointParStep.redexes, List.mem_singleton] at hq; subst hq
      rw [dec.hga [] (by simp [Term.atPos]), stepGA_subst_nonVar dec.sub hlnv]; simp [DisjointParStep.redexes]
    horiz_collision_vert_ne := fun r₁ r₂ hr₁ hr₂ hne hcol => by
      subst ht₁; simp only [stepGA_cast]
      cases h1 : (applySubst dec.τ ρ.rhs).atPos r₁ with | none => rw [h1] at hr₁; simp at hr₁ | some _ =>
      cases h2 : (applySubst dec.τ ρ.rhs).atPos r₂ with | none => rw [h2] at hr₂; simp at hr₂ | some _ =>
      rcases Term.atPos_applySubst_cases h1 with ⟨g₁, bs₁, hnv₁, _⟩ | ⟨p₁, s₁, v₁, rfl, hp₁, _⟩
      · have hm₁ := Term.mem_nonVarPositions_iff.mpr ⟨g₁, bs₁, hnv₁⟩
        rcases Term.atPos_applySubst_cases h2 with ⟨g₂, bs₂, hnv₂, _⟩ | ⟨p₂, s₂, v₂, rfl, hp₂, _⟩
        · have hm₂ := Term.mem_nonVarPositions_iff.mpr ⟨g₂, bs₂, hnv₂⟩
          rw [stepGA_subst_nonVar dec.sub hm₁, stepGA_subst_nonVar dec.sub hm₂]; exact hne
        · rcases findVarPos_complete (ρ.vars_subset (mem_vars_of_atPos_var hp₂)) with ⟨q₂, _, hq₂⟩
          rw [stepGA_rule_nonVar hρ dec.τ dec.ht rfl hm₁, stepGA_rule_var hρ hlin dec.τ dec.ht rfl hp₂ hq₂] at hcol
          exact False.elim (hvar_ne_nil hq₂ (List.append_eq_nil_iff.mp hcol.symm).1)
      · rcases findVarPos_complete (ρ.vars_subset (mem_vars_of_atPos_var hp₁)) with ⟨q₁, _, hq₁⟩
        rcases Term.atPos_applySubst_cases h2 with ⟨g₂, bs₂, hnv₂, _⟩ | ⟨p₂, s₂, v₂, rfl, hp₂, _⟩
        · rw [stepGA_rule_var hρ hlin dec.τ dec.ht rfl hp₁ hq₁,
            stepGA_rule_nonVar hρ dec.τ dec.ht rfl (Term.mem_nonVarPositions_iff.mpr ⟨g₂, bs₂, hnv₂⟩)] at hcol
          exact False.elim (hvar_ne_nil hq₁ (List.append_eq_nil_iff.mp hcol).1)
        · rcases findVarPos_complete (ρ.vars_subset (mem_vars_of_atPos_var hp₂)) with ⟨q₂, _, hq₂⟩
          rw [stepGA_rule_var hρ hlin dec.τ dec.ht rfl hp₁ hq₁,
            stepGA_rule_var hρ hlin dec.τ dec.ht rfl hp₂ hq₂] at hcol
          rcases eq_of_atPos_var_append_eq hq₁ hq₂ hcol with ⟨_, _, hs_eq⟩; subst hs_eq
          rw [stepGA_subst_var dec.sub hp₁, stepGA_subst_var dec.sub hp₂]
          exact fun heqv => hne (by rw [(eq_of_atPos_var_append_eq hp₁ hp₂ heqv).1])
    vert_collision_horiz_ne := fun r₁ r₂ hr₁ hr₂ hne hcol => by
      subst ht₁; simp only [stepGA_cast] at hcol
      cases h1 : (applySubst dec.τ ρ.rhs).atPos r₁ with | none => rw [h1] at hr₁; simp at hr₁ | some _ =>
      cases h2 : (applySubst dec.τ ρ.rhs).atPos r₂ with | none => rw [h2] at hr₂; simp at hr₂ | some _ =>
      rcases Term.atPos_applySubst_cases h1 with ⟨g₁, bs₁, hnv₁, _⟩ | ⟨p₁, s₁, v₁, rfl, hp₁, _⟩
      · have hm₁ := Term.mem_nonVarPositions_iff.mpr ⟨g₁, bs₁, hnv₁⟩
        rcases Term.atPos_applySubst_cases h2 with ⟨g₂, bs₂, hnv₂, _⟩ | ⟨p₂, s₂, v₂, rfl, hp₂, _⟩
        · have hm₂ := Term.mem_nonVarPositions_iff.mpr ⟨g₂, bs₂, hnv₂⟩
          rw [stepGA_subst_nonVar dec.sub hm₁, stepGA_subst_nonVar dec.sub hm₂] at hcol; exact False.elim (hne hcol)
        · rw [stepGA_subst_nonVar dec.sub hm₁, stepGA_subst_var dec.sub hp₂] at hcol
          exact False.elim (not_posPrefix_var_nonVar hp₂ hm₁ ⟨stepGA (dec.sub v₂) s₂, hcol⟩)
      · rcases Term.atPos_applySubst_cases h2 with ⟨g₂, bs₂, hnv₂, _⟩ | ⟨p₂, s₂, v₂, rfl, hp₂, _⟩
        · have hm₂ := Term.mem_nonVarPositions_iff.mpr ⟨g₂, bs₂, hnv₂⟩
          rw [stepGA_subst_var dec.sub hp₁, stepGA_subst_nonVar dec.sub hm₂] at hcol
          exact False.elim (not_posPrefix_var_nonVar hp₁ hm₂ ⟨stepGA (dec.sub v₁) s₁, hcol.symm⟩)
        · rw [stepGA_subst_var dec.sub hp₁, stepGA_subst_var dec.sub hp₂] at hcol
          rcases eq_of_atPos_var_append_eq hp₁ hp₂ hcol with ⟨rfl, rfl, _⟩
          rcases findVarPos_complete (ρ.vars_subset (mem_vars_of_atPos_var hp₁)) with ⟨q_v, _, hqv⟩
          rw [stepGA_rule_var hρ hlin dec.τ dec.ht rfl hp₁ hqv, stepGA_rule_var hρ hlin dec.τ dec.ht rfl hp₁ hqv]
          exact fun hq => hne (by rw [List.append_cancel_left hq]) }

private theorem app_collision_ne {F V : Type} [DecidableEq V] {R : TRS F V}
    {f : F} {ts₁ ts₂ ws : List (Term F V)} (h1 : ts₁.length = ws.length) (h2 : ts₂.length = ws.length)
    (a1 : ∀ i (hi : i < ts₁.length) (hw : i < ws.length), DisjointParStep R ts₁[i] ws[i])
    (a2 : ∀ i (hi : i < ts₂.length) (hw : i < ws.length), DisjointParStep R ts₂[i] ws[i])
    (hchild : ∀ i (hw : i < ws.length) (q₁ q₂ : Pos), (ws[i].atPos q₁).isSome →
      (ws[i].atPos q₂).isSome → q₁ ≠ q₂ →
      stepGA (a1 i (h1.symm ▸ hw) hw) q₁ = stepGA (a1 i (h1.symm ▸ hw) hw) q₂ →
      stepGA (a2 i (h2.symm ▸ hw) hw) q₁ ≠ stepGA (a2 i (h2.symm ▸ hw) hw) q₂)
    {r₁ r₂ : Pos} (hr₁ : ((Term.app f ws).atPos r₁).isSome)
    (hr₂ : ((Term.app f ws).atPos r₂).isSome) (hne : r₁ ≠ r₂)
    (hcol : stepGA (DisjointParStep.app f h1 a1) r₁ = stepGA (DisjointParStep.app f h1 a1) r₂) :
    stepGA (DisjointParStep.app f h2 a2) r₁ ≠ stepGA (DisjointParStep.app f h2 a2) r₂ := by
  cases r₁ with
  | nil => cases r₂ with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp only [stepGA] at hcol; split at hcol <;> cases hcol
  | cons i q₁ => cases r₂ with
    | nil => simp only [stepGA] at hcol; split at hcol <;> cases hcol
    | cons j q₂ =>
    simp only [Term.atPos] at hr₁ hr₂
    cases hgi : ws[i]? with | none => rw [hgi] at hr₁; simp at hr₁ | some w₁ =>
    cases hgj : ws[j]? with | none => rw [hgj] at hr₂; simp at hr₂ | some w₂ =>
    rw [hgi] at hr₁; rw [hgj] at hr₂
    rcases getElem?_some_elim hgi with ⟨hwi, hw₁⟩; rcases getElem?_some_elim hgj with ⟨hwj, hw₂⟩
    have hi1 : i < ts₁.length := h1.symm ▸ hwi; have hj1 : j < ts₁.length := h1.symm ▸ hwj
    simp only [stepGA, hi1, hj1, ↓reduceDIte, List.cons.injEq] at hcol; rcases hcol with ⟨rfl, hqcol⟩
    rw [← hw₁] at hr₁; rw [← hw₂] at hr₂; simp only [stepGA, h2.symm ▸ hwi, ↓reduceDIte]
    exact fun hv => hchild i hwi q₁ q₂ hr₁ hr₂ (fun h => hne (by subst h; rfl)) hqcol (List.cons.inj hv).2

/-- **Constructive Single-Square Diamond (Lemma 5, Proposition 6, Proposition 11, and Single-Square
Collision Preservation):** Any two disjoint parallel steps from `s` in an orthogonal TRS `R` close
in a canonical `DiamondSquare`. -/
def diamondSquare {F V : Type} [DecidableEq V] {R : TRS F V} (horth : IsOrthogonal R) :
    {s t₁ t₂ : Term F V} → (dH : DisjointParStep R s t₁) → (dV : DisjointParStep R s t₂) →
    DiamondSquare R dH dV
  | _, _, _, .var v, dV => match dV with
    | .var _ =>
      { join := .var v, vertRes := .var v, horizRes := .var v, ga_comm := fun _ _ => rfl
        vertRes_redex_ga := fun _ h => by simp [DisjointParStep.redexes] at h
        horizRes_redex_ga := fun _ h => by simp [DisjointParStep.redexes] at h
        horiz_collision_vert_ne := fun _ _ _ _ hne hcol => by simp [stepGA] at hcol; exact False.elim (hne hcol)
        vert_collision_horiz_ne := fun _ _ _ _ hne hcol => by simp [stepGA] at hcol; exact False.elim (hne hcol) }
    | .rule _ _ _ hs _ => False.elim (rule_not_var hs)
  | _, _, _, .app f hlenH argsH, dV => match dV with
    | .rule ρ hρ σ hs ht => (diamondRuleVsApp horth ρ hρ σ hs ht hlenH argsH).symm
    | .app _ hlenV argsV =>
      let sq (i : Nat) (hi : i < _) := diamondSquare horth (argsH i hi (hlenH ▸ hi)) (argsV i hi (hlenV ▸ hi))
      let ws : List (Term F V) := List.ofFn (fun i : Fin _ => (sq i.1 i.2).join)
      have hws_len : ws.length = _ := List.length_ofFn ..
      have hws_get : ∀ i (hi : i < _) (hw : i < ws.length), ws[i]'hw = (sq i hi).join := fun _ _ _ => by simp [ws]
      let vRes : DisjointParStep R (.app f _) (.app f ws) := .app f (by rw [hws_len, hlenH])
        (fun i h1 h2 => (sq i (hlenH ▸ h1)).vertRes.cast rfl (hws_get i (hlenH ▸ h1) h2).symm)
      let hRes : DisjointParStep R (.app f _) (.app f ws) := .app f (by rw [hws_len, hlenV])
        (fun i h1 h2 => (sq i (hlenV ▸ h1)).horizRes.cast rfl (hws_get i (hlenV ▸ h1) h2).symm)
      { join := .app f ws, vertRes := vRes, horizRes := hRes
        ga_comm := fun p hp => by
          cases p with | nil => simp [vRes, hRes, stepGA] | cons i q =>
          simp only [Term.atPos] at hp
          cases hget : ws[i]? with | none => rw [hget] at hp; simp at hp | some w =>
          rw [hget] at hp; rcases getElem?_some_elim hget with ⟨hw, hweq⟩; rw [← hweq] at hp
          have hi : i < _ := hws_len ▸ hw
          simp only [vRes, hRes, stepGA, hi, hlenH ▸ hi, hlenV ▸ hi, ↓reduceDIte, stepGA_cast]
          rw [hws_get i hi hw] at hp; exact congrArg (i :: ·) ((sq i hi).ga_comm q hp)
        vertRes_redex_ga := fun q hq => by
          rcases (DisjointParStep.mem_redexes_app_iff ..).mp hq with ⟨i, h1, _, r, rfl, hr⟩
          have hi : i < _ := hlenH ▸ h1; rw [DisjointParStep.redexes_cast] at hr; simp only [stepGA, hi, ↓reduceDIte]
          exact (DisjointParStep.mem_redexes_app_iff hlenV argsV).mpr
            ⟨i, hi, hlenV ▸ hi, stepGA (argsH i hi h1) r, rfl, (sq i hi).vertRes_redex_ga r hr⟩
        horizRes_redex_ga := fun q hq => by
          rcases (DisjointParStep.mem_redexes_app_iff ..).mp hq with ⟨i, h2, _, r, rfl, hr⟩
          have hi : i < _ := hlenV ▸ h2; rw [DisjointParStep.redexes_cast] at hr; simp only [stepGA, hi, ↓reduceDIte]
          exact (DisjointParStep.mem_redexes_app_iff hlenH argsH).mpr
            ⟨i, hi, hlenH ▸ hi, stepGA (argsV i hi h2) r, rfl, (sq i hi).horizRes_redex_ga r hr⟩
        horiz_collision_vert_ne := fun _ _ hr₁ hr₂ hne hcol =>
          app_collision_ne _ _ _ _ (fun i hw q₁ q₂ h1 h2 hqne hqcol => by
            have hi : i < _ := hws_len ▸ hw; simp only [stepGA_cast] at hqcol ⊢
            rw [hws_get i hi hw] at h1 h2; exact (sq i hi).horiz_collision_vert_ne q₁ q₂ h1 h2 hqne hqcol)
            hr₁ hr₂ hne hcol
        vert_collision_horiz_ne := fun _ _ hr₁ hr₂ hne hcol =>
          app_collision_ne _ _ _ _ (fun i hw q₁ q₂ h1 h2 hqne hqcol => by
            have hi : i < _ := hws_len ▸ hw; simp only [stepGA_cast] at hqcol ⊢
            rw [hws_get i hi hw] at h1 h2; exact (sq i hi).vert_collision_horiz_ne q₁ q₂ h1 h2 hqne hqcol)
            hr₁ hr₂ hne hcol }
  | s, t₁, t₂, .rule ρ₁ hρ₁ σ₁ hs₁ ht₁, dV => match s, dV, hs₁ with
    | _, .var _, hs₁ => False.elim (rule_not_var hs₁)
    | _, .app f hlen args, hs₁ => diamondRuleVsApp horth ρ₁ hρ₁ σ₁ hs₁ ht₁ hlen args
    | _, .rule ρ₂ hρ₂ σ₂ hs₂ ht₂, hs₁ =>
      have h := orthogonal_rule_eq_of_lhs_eq horth.2 hρ₁ hρ₂ (hs₁.symm.trans hs₂)
      { join := t₁, vertRes := DisjointParStep.refl t₁
        horizRes := (DisjointParStep.refl t₁).cast (ht₁.trans (h.2.trans ht₂.symm)) rfl
        ga_comm := fun _ _ => by rcases h with ⟨hρ, _⟩; subst hρ; simp [stepGA_cast, stepGA_refl, stepGA]
        vertRes_redex_ga := fun _ hq => by rw [DisjointParStep.redexes_refl] at hq; cases hq
        horizRes_redex_ga := fun _ hq => by
          rw [DisjointParStep.redexes_cast, DisjointParStep.redexes_refl] at hq; cases hq
        horiz_collision_vert_ne := fun _ _ _ _ hne hcol => by
          rw [stepGA_cast, stepGA_cast, stepGA_refl, stepGA_refl] at hcol; exact False.elim (hne hcol)
        vert_collision_horiz_ne := fun _ _ _ _ hne hcol => by
          rw [stepGA_refl, stepGA_refl] at hcol; exact False.elim (hne hcol) }
termination_by s _ _ _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem hi)

/-- **Lemma 5 (Beckmann–Moser 2024):** Disjoint parallel rewriting `DisjointParStep R` satisfies
the diamond property for every orthogonal TRS `R`. -/
theorem lemma5_disjointParStep_diamond {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) {s t₁ t₂ : Term F V}
    (dH : DisjointParStep R s t₁) (dV : DisjointParStep R s t₂) :
    ∃ w, Nonempty (DisjointParStep R t₁ w) ∧ Nonempty (DisjointParStep R t₂ w) :=
  let sq := diamondSquare horth dH dV; ⟨sq.join, ⟨sq.vertRes⟩, ⟨sq.horizRes⟩⟩

private theorem rule_vs_app_res_unique {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) (ρ₁ ρ₂ : Rule F V) (hρ₁ : ρ₁ ∈ R) (hρ₂ : ρ₂ ∈ R)
    (σ₁ σ₂ : Subst F V) {f : F} {u₁ u₂ : Term F V} {ssl tsl₁ tsl₂ : List (Term F V)}
    (hs₁ : Term.app f ssl = applySubst σ₁ ρ₁.lhs) (ht₁ : u₁ = applySubst σ₁ ρ₁.rhs)
    (hs₂ : Term.app f ssl = applySubst σ₂ ρ₂.lhs) (ht₂ : u₂ = applySubst σ₂ ρ₂.rhs)
    (hlen₁ : ssl.length = tsl₁.length) (hlen₂ : ssl.length = tsl₂.length)
    (vs₁ : ∀ i (h1 : i < ssl.length) (h2 : i < tsl₁.length), DisjointParStep R ssl[i] tsl₁[i])
    (vs₂ : ∀ i (h1 : i < ssl.length) (h2 : i < tsl₂.length), DisjointParStep R ssl[i] tsl₂[i])
    (hV : ∀ p, p ∈ (DisjointParStep.app f hlen₁ vs₁).redexes ↔
               p ∈ (DisjointParStep.app f hlen₂ vs₂).redexes) :
    (diamondRuleVsApp horth ρ₁ hρ₁ σ₁ hs₁ ht₁ hlen₁ vs₁).join =
    (diamondRuleVsApp horth ρ₂ hρ₂ σ₂ hs₂ ht₂ hlen₂ vs₂).join ∧
    (∀ q, q ∈ (diamondRuleVsApp horth ρ₁ hρ₁ σ₁ hs₁ ht₁ hlen₁ vs₁).vertRes.redexes ↔
          q ∈ (diamondRuleVsApp horth ρ₂ hρ₂ σ₂ hs₂ ht₂ hlen₂ vs₂).vertRes.redexes) := by
  subst ht₁; subst ht₂
  rcases orthogonal_rule_eq_of_lhs_eq horth.2 hρ₁ hρ₂ (hs₁.symm.trans hs₂) with ⟨rfl, _⟩
  have hσ : ∀ v ∈ ρ₁.lhs.vars, σ₁ v = σ₂ v := eq_on_vars_of_applySubst_eq (hs₁.symm.trans hs₂)
  let dec₁ := decomposeAgainstRuleLHS horth ρ₁ hρ₁ σ₁ hs₁ hlen₁ vs₁
  let dec₂ := decomposeAgainstRuleLHS horth ρ₁ hρ₁ σ₂ hs₂ hlen₂ vs₂
  have hsub : ∀ v ∈ ρ₁.lhs.vars,
      dec₁.τ v = dec₂.τ v ∧ ∀ r, r ∈ (dec₁.sub v).redexes ↔ r ∈ (dec₂.sub v).redexes := by
    intro v hv; rcases findVarPos_complete hv with ⟨q_v, _, hqv⟩
    have hred_v : ∀ r, r ∈ (dec₁.sub v).redexes ↔ r ∈ (dec₂.sub v).redexes := fun r => by
      have h1 := dec₁.hredex (q_v ++ r); have h2 := dec₂.hredex (q_v ++ r)
      rw [DisjointParStep.mem_redexes_subst_iff] at h1 h2
      refine ⟨fun hr => ?_, fun hr => ?_⟩
      · rcases h2.mp ((hV (q_v ++ r)).mp (h1.mpr ⟨q_v, r, v, rfl, hqv, hr⟩)) with ⟨_, _, _, hp, hp₁, hp₂⟩
        rcases eq_of_atPos_var_append_eq hqv hp₁ hp with ⟨_, rfl, rfl⟩; exact hp₂
      · rcases h1.mp ((hV (q_v ++ r)).mpr (h2.mpr ⟨q_v, r, v, rfl, hqv, hr⟩)) with ⟨_, _, _, hp, hp₁, hp₂⟩
        rcases eq_of_atPos_var_append_eq hqv hp₁ hp with ⟨_, rfl, rfl⟩; exact hp₂
    exact ⟨unique_tgt_of_same_redexes_eq_src horth (hσ v hv) (dec₁.sub v) (dec₂.sub v) hred_v, hred_v⟩
  refine ⟨applySubst_eq_of_eq_on_vars (fun v hv => (hsub v (ρ₁.vars_subset hv)).1), fun q => ?_⟩
  dsimp only [diamondRuleVsApp]; rw [DisjointParStep.redexes_cast, DisjointParStep.redexes_cast]
  exact mem_redexes_subst_congr (ds₁ := dec₁.sub) (ds₂ := dec₂.sub) (fun v hv => (hsub v (ρ₁.vars_subset hv)).2)

private theorem rule_app_same_absurd {F V : Type} [DecidableEq V] {R : TRS F V}
    {ρ : Rule F V} {hρ : ρ ∈ R} {σ : Subst F V} {f : F} {ss ts : List (Term F V)} {u : Term F V}
    {hs : Term.app f ss = applySubst σ ρ.lhs} {ht : u = applySubst σ ρ.rhs}
    {hl : ss.length = ts.length}
    {a : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), DisjointParStep R ss[i] ts[i]}
    (h : ∀ p, p ∈ (DisjointParStep.rule ρ hρ σ hs ht).redexes ↔ p ∈ (DisjointParStep.app f hl a).redexes) :
    False :=
  not_mem_redexes_nil_app hl a ((h []).mp (by simp [DisjointParStep.redexes]))

/-- **Proposition 6 (Beckmann–Moser 2024 — Residual Uniqueness `T / S`):** In an orthogonal TRS,
the residual redex set `(diamondSquare horth dH dV).vertRes.redexes` consists of pairwise disjoint
redexes and is uniquely determined by the redex sets of `dH` (`S`) and `dV` (`T`). -/
theorem prop6_residual_unique {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) :
    ∀ {s t₁ t₁' t₂ t₂' : Term F V}
      (dH₁ : DisjointParStep R s t₁) (dH₂ : DisjointParStep R s t₁')
      (dV₁ : DisjointParStep R s t₂) (dV₂ : DisjointParStep R s t₂'),
      (∀ p, p ∈ dH₁.redexes ↔ p ∈ dH₂.redexes) → (∀ p, p ∈ dV₁.redexes ↔ p ∈ dV₂.redexes) →
      (diamondSquare horth dH₁ dV₁).vertRes.redexes.Pairwise PosDisjoint ∧
      (diamondSquare horth dH₁ dV₁).join = (diamondSquare horth dH₂ dV₂).join ∧
      ∀ q, q ∈ (diamondSquare horth dH₁ dV₁).vertRes.redexes ↔
           q ∈ (diamondSquare horth dH₂ dV₂).vertRes.redexes
  | _, _, _, _, _, .var v, dH₂, dV₁, dV₂, _, _ =>
    ⟨(diamondSquare horth (.var v) dV₁).vertRes.redexes_pairwise_disjoint, by
      cases dH₂ with | rule _ _ _ hs _ => exact False.elim (rule_not_var hs) | var _ =>
      cases dV₁ with | rule _ _ _ hs _ => exact False.elim (rule_not_var hs) | var _ =>
      cases dV₂ with | rule _ _ _ hs _ => exact False.elim (rule_not_var hs) | var _ => exact ⟨rfl, fun _ => Iff.rfl⟩⟩
  | _, _, _, _, _, .rule ρ₁ hρ₁ σ₁ hs₁ ht₁, dH₂, dV₁, dV₂, hH, hV =>
    ⟨(diamondSquare horth (.rule ρ₁ hρ₁ σ₁ hs₁ ht₁) dV₁).vertRes.redexes_pairwise_disjoint, by
      cases dH₂ with
      | var _ => exact False.elim (rule_not_var hs₁)
      | app _ _ _ => exact False.elim (rule_app_same_absurd hH)
      | rule ρ₂ hρ₂ σ₂ hs₂ ht₂ => cases dV₁ with
        | var _ => exact False.elim (rule_not_var hs₁)
        | rule _ _ _ _ _ => cases dV₂ with
          | var _ => exact False.elim (rule_not_var hs₁)
          | app _ _ _ => exact False.elim (rule_app_same_absurd hV)
          | rule _ _ _ _ _ =>
            rcases orthogonal_rule_eq_of_lhs_eq horth.2 hρ₁ hρ₂ (hs₁.symm.trans hs₂) with ⟨rfl, hrhs⟩
            rw [diamondSquare, diamondSquare]
            exact ⟨ht₁.trans (hrhs.trans ht₂.symm), fun _ => by simp [DisjointParStep.redexes_refl]⟩
        | app f hv₁ vs₁ => cases dV₂ with
          | rule _ _ _ _ _ => exact False.elim (rule_app_same_absurd (fun p => (hV p).symm))
          | app _ hv₂ vs₂ =>
            rw [diamondSquare, diamondSquare]
            exact rule_vs_app_res_unique horth ρ₁ ρ₂ hρ₁ hρ₂ σ₁ σ₂ hs₁ ht₁ hs₂ ht₂ hv₁ hv₂ vs₁ vs₂ hV⟩
  | _, _, _, _, _, .app f hh₁ hs₁, dH₂, dV₁, dV₂, hH, hV =>
    ⟨(diamondSquare horth (.app f hh₁ hs₁) dV₁).vertRes.redexes_pairwise_disjoint, by
      cases dH₂ with
      | rule _ _ _ _ _ => exact False.elim (rule_app_same_absurd (fun p => (hH p).symm))
      | app _ hh₂ hs₂ => cases dV₁ with
      | rule ρ₁ hρ₁ σ₁ hr₁ ht₁ => cases dV₂ with
        | app _ _ _ => exact False.elim (rule_app_same_absurd hV)
        | rule ρ₂ hρ₂ σ₂ hr₂ ht₂ =>
          rw [diamondSquare, diamondSquare]
          exact ⟨(rule_vs_app_res_unique horth ρ₁ ρ₂ hρ₁ hρ₂ σ₁ σ₂ hr₁ ht₁ hr₂ ht₂ hh₁ hh₂ hs₁ hs₂ hH).1,
            fun _ => by simp [DiamondSquare.symm, diamondRuleVsApp, DisjointParStep.redexes]⟩
      | app _ hv₁ vs₁ => cases dV₂ with
        | rule _ _ _ _ _ => exact False.elim (rule_app_same_absurd (fun p => (hV p).symm))
        | app _ hv₂ vs₂ =>
          have hchild := fun (i : Nat) (h0 : i < _) =>
            (prop6_residual_unique horth (hs₁ i h0 (hh₁ ▸ h0)) (hs₂ i h0 (hh₂ ▸ h0))
              (vs₁ i h0 (hv₁ ▸ h0)) (vs₂ i h0 (hv₂ ▸ h0))
              (same_redexes_app_child hh₁ hh₂ hs₁ hs₂ hH h0) (same_redexes_app_child hv₁ hv₂ vs₁ vs₂ hV h0)).2
          rw [diamondSquare, diamondSquare]; refine ⟨?_, fun q => ?_⟩
          · dsimp only; congr 1; apply List.ext_getElem (by simp)
            intro i h1 _; simp only [List.getElem_ofFn]; exact (hchild i (by simpa using h1)).1
          · dsimp only; rw [DisjointParStep.mem_redexes_app_iff, DisjointParStep.mem_redexes_app_iff]
            refine ⟨fun ⟨i, h1, _, r, hq, hr⟩ => ?_, fun ⟨i, h2, _, r, hq, hr⟩ => ?_⟩
            · have h0 : i < _ := hh₁ ▸ h1; rw [DisjointParStep.redexes_cast] at hr
              exact ⟨i, hh₂ ▸ h0, by simpa using h0, r, hq,
                by rw [DisjointParStep.redexes_cast]; exact ((hchild i h0).2 r).mp hr⟩
            · have h0 : i < _ := hh₂ ▸ h2; rw [DisjointParStep.redexes_cast] at hr
              exact ⟨i, hh₁ ▸ h0, by simpa using h0, r, hq,
                by rw [DisjointParStep.redexes_cast]; exact ((hchild i h0).2 r).mpr hr⟩⟩
termination_by s _ _ _ _ _ _ _ _ _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem h0)

/-- **Proposition 11 (Single-Square Form, Beckmann–Moser 2024):** Generalised ancestors in any
single orthogonal diamond square are path-independent across all valid positions (both function
symbols and variables). -/
theorem prop11_single_square_ga_unique {F V : Type} [DecidableEq V] {R : TRS F V}
    (horth : IsOrthogonal R) {s t₁ t₂ : Term F V}
    (dH : DisjointParStep R s t₁) (dV : DisjointParStep R s t₂) :
    let sq := diamondSquare horth dH dV
    ∀ p, (sq.join.atPos p).isSome →
      stepGA dH (stepGA sq.vertRes p) = stepGA dV (stepGA sq.horizRes p) :=
  (diamondSquare horth dH dV).ga_comm

end PNP.BeckmannMoser24DisjointParAndGACore

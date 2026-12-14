/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Itsykson-Okhotin-Oparin (2021) Shift-Resolution Preliminaries, Theorem 16, and Step Formulas

This module formalizes the foundational proof-complexity core of Dmitry Itsykson, Alexander
Okhotin, and Vsevolod Oparin, *Computational and proof complexity of partial string avoidability*
(MFCS 2016 `doi:10.4230/LIPIcs.MFCS.2016.51`; ECCC TR20-067
`https://eccc.weizmann.ac.il/report/2020/067/`; ACM Trans. Comput. Theory 13(1):1-25, 2021,
`doi:10.1145/3442365`), strictly scoped to Sections 4.1, 4.2, and 5.1 (Theorem 24):

1. **Clauses, Partial Strings, Shifts, and Substitutions (`Section 1`):**
   - Polymorphic literals `SLit`, clauses `SClause`, tautologies `IsTaut`, partial strings
     `PartialStr` and their forbidden-pattern clause encoding `forbidPattern`, infinite shifted
     formulas `Shifts`, and simultaneous variable/constant substitutions `Subst`.
2. **Resolution with Weakening, Shift-Resolution, Lemma 13, and Lemma 17 (`Section 2`):**
   - Formalizes classical DAG Resolution with weakening (`WResDeriv`, `WResProof`), weakening-free
     derivations (`NoWeakening`), and `Shift-Resolution` (`ShiftResDeriv`, `ShiftResProof`), with
     full soundness theorems.
   - Proves the subclause-invariant simultaneous substitution, tautology elimination, and weakening
     elimination theorem (`wResProof_subst_subclause`), yielding both `Lemma 17` (substitution
     closure and constant-true clause elimination without length increase) and `Lemma 13`
     (`S_Res(F) <= S_Res(F[x := 0]) + S_Res(F[x := 1]) + 1`) plus its `k`-variable case-split
     iteration.
   - Proves bounded-variable implicational completeness (`wResDeriv_of_semantic_entails`,
     `<= 3 * 2^|S| - 1` steps) and disjunction-context lifting (`wResDeriv_lift_disj`).
3. **The `Shifts(W_n /\ H_n)` Encoding and Theorem 16 (`Section 3`):**
   - Encodes the `W_n` separator/control constraints with 2-hole partial strings `01__1` and
     `01__00`, separator-gap constraints `0100 _^(4k) 0100`, and run-length bound `(011_)^(n+1)`,
     together with `D_$` and `H_n(phi)`.
   - Proves that under `y_i |-> y_{i mod 4(n+1)}` followed by `tau: $(011_)^n`, every shift of
     every clause of `W_n` evaluates to constant true, while shifts of `H_n(phi)` evaluate to
     constant true off-phase and to exact clauses of `phi` on-phase (with a negative control
     showing that the 1-hole variant `01_1` fails `tau`).
   - Eliminates shift rules via cyclic shifts mod `m = 4(n+1)` (`shiftResProof_elim_shifts_modM`),
     proving **Theorem 16** (`ioo21_theorem16_shift_res_lb`): every Shift-Resolution refutation of
     `Shifts(W_n /\ H_n(phi))` of size `s` yields a weakening-free Resolution refutation of `phi`
     of size at most `4 * (n + 1) * s`.
4. **Repaired Counter-Increment `Step_k^n` (`[IOO21-E1, E2]`) and Lemma 19 (`[IOO21-P1-1]`,
   `Section 4`):**
   - Formalizes `stepClauses n k hk x y` with the `[IOO21-E2]` repair (`1 <= j <= n - 1 - k`,
     i.e., 1-based `2 <= i <= n - k`) and proves exact equivalence with
     `binVal y = (binVal x + 2^k) mod 2^n` (`[IOO21-E1]`), alongside an explicit counterexample
     `Step_0^3(000, 011)` refuting the printed `i <= n - k - 1` bound.
   - Proves **Lemma 19** (`ioo21_lemma19_step_doubling`) with the `[IOO21-P1-1]` carry-propagation
     repair (bit `i + 1` rather than printed `i - 1`, and item 5 bound `n - k - 2`), deriving all
     clauses of `Step_{k+1}^n(x; z)` from `Step_k^n(x; y) /\ Step_k^n(y; z)` in `O(n)` steps.
-/

set_option autoImplicit false

namespace PNP.IOO21ShiftResPrelimCore

/-! ## Section 1: Literals, Clauses, Shifts, Partial Strings, and Substitutions -/

/-- A propositional literal over variable type `alpha`: `(var, pol)` is satisfied by `a` when
`a var = pol` (`pol = true` is `x_var`, `pol = false` is `~x_var`). -/
structure SLit (α : Type) where
  -- Variable index.
  var : α
  -- Polarity (`true` = positive literal, `false` = negative literal).
  pol : Bool
deriving DecidableEq

/-- Negation of a literal, flipping its Boolean polarity. -/
def SLit.neg {α : Type} (l : SLit α) : SLit α :=
  ⟨l.var, !l.pol⟩

/-- Double negation on literals is the identity. -/
@[simp]
theorem SLit.neg_neg {α : Type} (l : SLit α) : l.neg.neg = l := by
  cases l with
  | mk v p => cases p <;> rfl

/-- Evaluation of a literal under a Boolean assignment `a`. -/
def SLit.eval {α : Type} (a : α → Bool) (l : SLit α) : Prop :=
  a l.var = l.pol

instance {α : Type} (a : α → Bool) (l : SLit α) : Decidable (l.eval a) :=
  inferInstanceAs (Decidable (a l.var = l.pol))

/-- A literal's negation holds iff the literal itself fails. -/
theorem SLit.eval_neg_iff {α : Type} (a : α → Bool) (l : SLit α) :
    l.neg.eval a ↔ ¬ l.eval a := by
  cases l with
  | mk v p =>
      simp only [SLit.neg, SLit.eval]
      cases h : a v <;> cases p <;> simp

/-- A propositional clause over variable type `alpha`: a finite disjunction of literals. -/
abbrev SClause (α : Type) := Finset (SLit α)

/-- Evaluation of a clause under a Boolean assignment `a`. -/
def SClause.eval {α : Type} (a : α → Bool) (C : SClause α) : Prop :=
  ∃ l ∈ C, l.eval a

instance {α : Type} (a : α → Bool) (C : SClause α) : Decidable (C.eval a) :=
  inferInstanceAs (Decidable (∃ l ∈ C, l.eval a))

/-- The empty clause is never satisfied. -/
@[simp]
theorem SClause.eval_empty {α : Type} (a : α → Bool) : ¬ (∅ : SClause α).eval a := by
  simp [SClause.eval]

/-- Monotonicity of clause evaluation under clause inclusion (weakening soundness). -/
theorem SClause.eval_mono {α : Type} {a : α → Bool} {C D : SClause α}
    (hsub : C ⊆ D) (hC : C.eval a) : D.eval a := by
  obtain ⟨l, hl, hev⟩ := hC
  exact ⟨l, hsub hl, hev⟩

/-- Set of variables occurring in a clause `C`. -/
def SClause.vars {α : Type} [DecidableEq α] (C : SClause α) : Finset α :=
  C.image SLit.var

/-- Clause evaluation depends only on the values of variables in `C.vars`. -/
theorem SClause.eval_congr {α : Type} [DecidableEq α] {C : SClause α} {a b : α → Bool}
    (h : ∀ v ∈ C.vars, a v = b v) : C.eval a ↔ C.eval b := by
  constructor
  · rintro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    have hv : l.var ∈ C.vars := Finset.mem_image.mpr ⟨l, hl, rfl⟩
    simpa [SLit.eval, h l.var hv] using hev
  · rintro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    have hv : l.var ∈ C.vars := Finset.mem_image.mpr ⟨l, hl, rfl⟩
    simpa [SLit.eval, h l.var hv] using hev

/-- A clause is tautological if it contains both `x_v` and `~x_v` for some variable `v`. -/
def SClause.IsTaut {α : Type} (C : SClause α) : Prop :=
  ∃ v : α, (⟨v, true⟩ : SLit α) ∈ C ∧ (⟨v, false⟩ : SLit α) ∈ C

/-- Every tautological clause is satisfied by every assignment. -/
theorem SClause.eval_of_isTaut {α : Type} {C : SClause α} (h : C.IsTaut) (a : α → Bool) :
    C.eval a := by
  obtain ⟨v, ht, hf⟩ := h
  cases hv : a v
  · exact ⟨⟨v, false⟩, hf, hv⟩
  · exact ⟨⟨v, true⟩, ht, hv⟩

/-- The empty clause is not tautological. -/
theorem SClause.not_isTaut_empty {α : Type} : ¬ (∅ : SClause α).IsTaut := by
  rintro ⟨v, ht, _⟩
  exact Finset.notMem_empty _ ht

/-- Unsatisfiability of a (possibly infinite) set of clauses `F`. -/
def FormulaUnsat {α : Type} (F : Set (SClause α)) : Prop :=
  ∀ a : α → Bool, ¬ (∀ C ∈ F, C.eval a)

/-- Satisfiability of a (possibly infinite) set of clauses `F`. -/
def FormulaSat {α : Type} (F : Set (SClause α)) : Prop :=
  ∃ a : α → Bool, ∀ C ∈ F, C.eval a

/-- Rename variables in a clause along `f : alpha -> beta`. -/
def mapClause {α β : Type} [DecidableEq β] (f : α → β) (C : SClause α) : SClause β :=
  C.image fun l => ⟨f l.var, l.pol⟩

/-- Membership characterization for `mapClause`. -/
@[simp]
theorem mem_mapClause {α β : Type} [DecidableEq β] {f : α → β} {C : SClause α} {l' : SLit β} :
    l' ∈ mapClause f C ↔ ∃ l ∈ C, (⟨f l.var, l.pol⟩ : SLit β) = l' := by
  simp [mapClause]

/-- `mapClause` sends the empty clause to the empty clause. -/
@[simp]
theorem mapClause_empty {α β : Type} [DecidableEq β] (f : α → β) :
    mapClause f (∅ : SClause α) = ∅ := by
  simp [mapClause]

/-- `mapClause` commutes with clause union. -/
theorem mapClause_union {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (C₁ C₂ : SClause α) :
    mapClause f (C₁ ∪ C₂) = mapClause f C₁ ∪ mapClause f C₂ := by
  simp [mapClause, Finset.image_union]

/-- `mapClause` preserves inclusion. -/
theorem mapClause_mono {α β : Type} [DecidableEq β] (f : α → β) {C₁ C₂ : SClause α}
    (h : C₁ ⊆ C₂) : mapClause f C₁ ⊆ mapClause f C₂ :=
  Finset.image_subset_image h

/-- Functoriality of `mapClause`. -/
theorem mapClause_comp {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (g : β → γ) (f : α → β) (C : SClause α) :
    mapClause g (mapClause f C) = mapClause (g ∘ f) C := by
  ext l
  simp only [mem_mapClause, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨l₀, hl₀, rfl⟩, rfl⟩
    exact ⟨l₀, hl₀, rfl⟩
  · rintro ⟨l₀, hl₀, rfl⟩
    exact ⟨⟨f l₀.var, l₀.pol⟩, ⟨l₀, hl₀, rfl⟩, rfl⟩

/-- Evaluation of `mapClause f C` under `a` equals evaluation of `C` under `a o f`. -/
theorem mapClause_eval_iff {α β : Type} [DecidableEq β] (f : α → β) (C : SClause α)
    (a : β → Bool) : (mapClause f C).eval a ↔ C.eval (a ∘ f) := by
  simp only [SClause.eval, mem_mapClause, SLit.eval, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hev⟩
    exact ⟨l, hl, hev⟩
  · rintro ⟨l, hl, hev⟩
    exact ⟨⟨f l.var, l.pol⟩, ⟨l, hl, rfl⟩, hev⟩

/-- Shift all variable indices in a `Int`-indexed clause by `d : Int`. -/
def shiftClause (d : ℤ) (C : SClause ℤ) : SClause ℤ :=
  mapClause (· + d) C

/-- Shifting by `0` is the identity. -/
@[simp]
theorem shiftClause_zero (C : SClause ℤ) : shiftClause 0 C = C := by
  ext l
  simp [shiftClause]

/-- Composition of two clause shifts adds the offsets. -/
theorem shiftClause_shiftClause (d₁ d₂ : ℤ) (C : SClause ℤ) :
    shiftClause d₁ (shiftClause d₂ C) = shiftClause (d₂ + d₁) C := by
  unfold shiftClause
  rw [mapClause_comp]
  congr 1
  funext v
  simp [add_assoc]

/-- `shiftClause` distributes over clause union. -/
theorem shiftClause_union (d : ℤ) (C₁ C₂ : SClause ℤ) :
    shiftClause d (C₁ ∪ C₂) = shiftClause d C₁ ∪ shiftClause d C₂ :=
  mapClause_union (· + d) C₁ C₂

/-- `shiftClause` sends the empty clause to the empty clause. -/
@[simp]
theorem shiftClause_empty (d : ℤ) : shiftClause d (∅ : SClause ℤ) = ∅ :=
  mapClause_empty (· + d)

/-- `shiftClause` commutes with `Finset.erase` since `(. + d)` is injective. -/
theorem shiftClause_erase (d : ℤ) (C : SClause ℤ) (l : SLit ℤ) :
    shiftClause d (C.erase l) = (shiftClause d C).erase ⟨l.var + d, l.pol⟩ := by
  ext x
  simp only [shiftClause, mem_mapClause, Finset.mem_erase]
  constructor
  · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
    refine ⟨?_, ⟨y, hy, rfl⟩⟩
    intro heq
    apply hne
    cases y; cases l
    simp only [SLit.mk.injEq] at heq ⊢
    exact ⟨by omega, heq.2⟩
  · rintro ⟨hne, ⟨y, hy, rfl⟩⟩
    refine ⟨y, ⟨?_, hy⟩, rfl⟩
    intro heq
    subst heq
    exact hne rfl

/-- Evaluation of a shifted clause equals evaluation of the original clause on the shifted
assignment `fun v => a (v + d)`. -/
theorem shiftClause_eval_iff (d : ℤ) (C : SClause ℤ) (a : ℤ → Bool) :
    (shiftClause d C).eval a ↔ C.eval (fun v => a (v + d)) :=
  mapClause_eval_iff (· + d) C a

/-- The infinite `Shift-CNF` generated by all integer shifts of clauses in `F`. -/
def Shifts (F : Set (SClause ℤ)) : Set (SClause ℤ) :=
  { D | ∃ C ∈ F, ∃ d : ℤ, D = shiftClause d C }

/-- A set of `Int`-indexed clauses is shift-closed if it contains all integer shifts of its
elements. -/
def IsShiftClosed (F : Set (SClause ℤ)) : Prop :=
  ∀ C ∈ F, ∀ d : ℤ, shiftClause d C ∈ F

/-- Every `Shifts F` is shift-closed. -/
theorem isShiftClosed_shifts (F : Set (SClause ℤ)) : IsShiftClosed (Shifts F) := by
  rintro _ ⟨C, hC, d₀, rfl⟩ d
  exact ⟨C, hC, d₀ + d, shiftClause_shiftClause d d₀ C⟩

/-- Every clause of `F` belongs to `Shifts F` (at shift `0`). -/
theorem mem_shifts_self {F : Set (SClause ℤ)} {C : SClause ℤ} (hC : C ∈ F) :
    C ∈ Shifts F :=
  ⟨C, hC, 0, (shiftClause_zero C).symm⟩

/-- Every shift of a clause of `F` belongs to `Shifts F`. -/
theorem shiftClause_mem_shifts {F : Set (SClause ℤ)} {C : SClause ℤ} (hC : C ∈ F) (d : ℤ) :
    shiftClause d C ∈ Shifts F :=
  ⟨C, hC, d, rfl⟩

/-- A simultaneous substitution mapping each variable in `alpha` either to a target variable in
`beta` (`Sum.inl`) or to a Boolean constant (`Sum.inr`). -/
abbrev Subst (α β : Type) := α → Sum β Bool

/-- Composition of simultaneous substitutions: `Subst.comp g f` applies `f` then `g`. -/
def Subst.comp {α β γ : Type} (g : Subst β γ) (f : Subst α β) : Subst α γ :=
  fun x =>
    match f x with
    | Sum.inl y => g y
    | Sum.inr b => Sum.inr b

/-- Single-variable substitution `x := y` (variable-to-variable). -/
def substVar {α : Type} [DecidableEq α] (x y : α) : Subst α α :=
  fun v => if v = x then Sum.inl y else Sum.inl v

/-- Single-variable constant substitution `x := b` (`0` = `false`, `1` = `true`). -/
def substConst {α : Type} [DecidableEq α] (x : α) (b : Bool) : Subst α α :=
  fun v => if v = x then Sum.inr b else Sum.inl v

/-- Predicate asserting that literal `l` is satisfied to constant true by substitution `tau`. -/
def substMakesTrue {α β : Type} (τ : Subst α β) (l : SLit α) : Bool :=
  match τ l.var with
  | Sum.inl _ => false
  | Sum.inr b => b == l.pol

/-- Extended clause: `none` denotes constant true (top), `some C` denotes clause `C`. -/
abbrev ExtClause (α : Type) := Option (SClause α)

/-- An extended clause is constant true if it is `none` (top) or a tautological clause. -/
def ExtClause.IsConstTrue {α : Type} : ExtClause α → Prop
  | none => True
  | some C => C.IsTaut

/-- Apply a simultaneous substitution `tau` to a clause `C`, returning `none` if any literal
becomes constant true and `some D` with the surviving renamed literals otherwise. -/
def substClause {α β : Type} [DecidableEq β] (τ : Subst α β) (C : SClause α) : ExtClause β :=
  if ∃ l ∈ C, substMakesTrue τ l = true then
    none
  else
    some (C.biUnion fun l =>
      match τ l.var with
      | Sum.inl w => {⟨w, l.pol⟩}
      | Sum.inr _ => ∅)

/-- Lift `substClause` to extended clauses (preserving `none`). -/
def substExtClause {α β : Type} [DecidableEq β] (τ : Subst α β) : ExtClause α → ExtClause β
  | none => none
  | some C => substClause τ C

/-- Characterization of when `substClause tau C = none`. -/
theorem substClause_eq_none_iff {α β : Type} [DecidableEq β] (τ : Subst α β) (C : SClause α) :
    substClause τ C = none ↔ ∃ l ∈ C, τ l.var = Sum.inr l.pol := by
  unfold substClause substMakesTrue
  constructor
  · intro h
    by_cases hex : ∃ l ∈ C, (match τ l.var with | Sum.inl _ => false | Sum.inr b => b == l.pol) = true
    · obtain ⟨l, hl, hb⟩ := hex
      cases hτ : τ l.var with
      | inl _ => rw [hτ] at hb; simp at hb
      | inr b =>
          rw [hτ] at hb
          have hbeq : b = l.pol := by simpa using hb
          exact ⟨l, hl, hbeq ▸ hτ⟩
    · simp [hex] at h
  · rintro ⟨l, hl, hτ⟩
    have hex : ∃ l ∈ C, (match τ l.var with | Sum.inl _ => false | Sum.inr b => b == l.pol) = true :=
      ⟨l, hl, by simp [hτ]⟩
    simp [hex]

/-- Characterization of `substClause tau C = some D`. -/
theorem substClause_eq_some_iff {α β : Type} [DecidableEq β] (τ : Subst α β) (C : SClause α)
    (D : SClause β) :
    substClause τ C = some D ↔
      (∀ l ∈ C, τ l.var ≠ Sum.inr l.pol) ∧
      (∀ l' : SLit β, l' ∈ D ↔ ∃ l ∈ C, τ l.var = Sum.inl l'.var ∧ l.pol = l'.pol) := by
  constructor
  · intro h
    have hne : substClause τ C ≠ none := by rw [h]; simp
    have hno : ∀ l ∈ C, τ l.var ≠ Sum.inr l.pol := by
      intro l hl hτ
      exact hne ((substClause_eq_none_iff τ C).mpr ⟨l, hl, hτ⟩)
    refine ⟨hno, ?_⟩
    have hnotex : ¬ ∃ l ∈ C, substMakesTrue τ l = true := by
      rintro ⟨l, hl, ht⟩
      unfold substMakesTrue at ht
      cases hτ : τ l.var with
      | inl _ => rw [hτ] at ht; simp at ht
      | inr b =>
          rw [hτ] at ht
          have hbeq : b = l.pol := by simpa using ht
          exact hno l hl (hbeq ▸ hτ)
    unfold substClause at h
    simp only [hnotex, ↓reduceIte, Option.some.injEq] at h
    subst h
    intro l'
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨l, hl, hm⟩
      cases hτ : τ l.var with
      | inl w =>
          rw [hτ] at hm
          have heq := Finset.mem_singleton.mp hm
          subst heq
          exact ⟨l, hl, hτ, rfl⟩
      | inr _ =>
          rw [hτ] at hm
          exact False.elim (Finset.notMem_empty _ hm)
    · rintro ⟨l, hl, hτ, hp⟩
      refine ⟨l, hl, ?_⟩
      rw [hτ]
      apply Finset.mem_singleton.mpr
      cases l'; cases l; simp_all
  · rintro ⟨hno, hmem⟩
    have hnotex : ¬ ∃ l ∈ C, substMakesTrue τ l = true := by
      rintro ⟨l, hl, ht⟩
      unfold substMakesTrue at ht
      cases hτ : τ l.var with
      | inl _ => rw [hτ] at ht; simp at ht
      | inr b =>
          rw [hτ] at ht
          have hbeq : b = l.pol := by simpa using ht
          exact hno l hl (hbeq ▸ hτ)
    unfold substClause
    simp only [hnotex, ↓reduceIte, Option.some.injEq]
    ext l'
    rw [hmem l', Finset.mem_biUnion]
    constructor
    · rintro ⟨l, hl, hm⟩
      cases hτ : τ l.var with
      | inl w =>
          rw [hτ] at hm
          have heq := Finset.mem_singleton.mp hm
          subst heq
          exact ⟨l, hl, hτ, rfl⟩
      | inr _ =>
          rw [hτ] at hm
          exact False.elim (Finset.notMem_empty _ hm)
    · rintro ⟨l, hl, hτ, hp⟩
      refine ⟨l, hl, ?_⟩
      rw [hτ]
      apply Finset.mem_singleton.mpr
      cases l'; cases l; simp_all

/-- Substituting into the empty clause always yields `some empty`. -/
@[simp]
theorem substClause_empty {α β : Type} [DecidableEq β] (τ : Subst α β) :
    substClause τ (∅ : SClause α) = some ∅ := by
  rw [substClause_eq_some_iff]
  simp

/-- Variable-only substitution equals `some (mapClause f C)`. -/
theorem substClause_inl {α β : Type} [DecidableEq β] (f : α → β) (C : SClause α) :
    substClause (fun x => Sum.inl (f x)) C = some (mapClause f C) := by
  rw [substClause_eq_some_iff]
  refine ⟨by simp, fun l' => ?_⟩
  simp only [mem_mapClause]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl, rfl⟩
  · rintro ⟨l, hl, hvar, hpol⟩
    refine ⟨l, hl, ?_⟩
    cases l'; simp_all

/-- Monotonicity of `substClause` under clause inclusion: if `C1 <= C2` and `C2[tau] = some D2`,
then `C1[tau] = some D1` with `D1 <= D2`. -/
theorem substClause_mono {α β : Type} [DecidableEq β] (τ : Subst α β)
    {C₁ C₂ : SClause α} {D₂ : SClause β}
    (hsub : C₁ ⊆ C₂) (h₂ : substClause τ C₂ = some D₂) :
    ∃ D₁ : SClause β, substClause τ C₁ = some D₁ ∧ D₁ ⊆ D₂ := by
  rw [substClause_eq_some_iff] at h₂
  cases h₁ : substClause τ C₁ with
  | none =>
      obtain ⟨l, hl, hτ⟩ := (substClause_eq_none_iff τ C₁).mp h₁
      exact False.elim (h₂.1 l (hsub hl) hτ)
  | some D₁ =>
      refine ⟨D₁, rfl, fun l' hl' => ?_⟩
      obtain ⟨l, hl, hτ, hp⟩ := ((substClause_eq_some_iff τ C₁ D₁).mp h₁).2 l' |>.mp hl'
      exact (h₂.2 l').mpr ⟨l, hsub hl, hτ, hp⟩

/-- Functoriality of `substExtClause` under substitution composition. -/
theorem substExtClause_comp {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (g : Subst β γ) (f : Subst α β) (C : SClause α) :
    substExtClause g (substClause f C) = substClause (Subst.comp g f) C := by
  cases hf : substClause f C with
  | none =>
      obtain ⟨l, hl, hfl⟩ := (substClause_eq_none_iff f C).mp hf
      dsimp only [substExtClause]
      symm
      rw [substClause_eq_none_iff]
      exact ⟨l, hl, by simp [Subst.comp, hfl]⟩
  | some D =>
      have hf' := (substClause_eq_some_iff f C D).mp hf
      dsimp only [substExtClause]
      cases hg : substClause g D with
      | none =>
          obtain ⟨l', hl', hgl'⟩ := (substClause_eq_none_iff g D).mp hg
          obtain ⟨l, hl, hfl, hpl⟩ := (hf'.2 l').mp hl'
          symm
          rw [substClause_eq_none_iff]
          exact ⟨l, hl, by simp [Subst.comp, hfl, hpl, hgl']⟩
      | some E =>
          have hg' := (substClause_eq_some_iff g D E).mp hg
          symm
          rw [substClause_eq_some_iff]
          refine ⟨?_, ?_⟩
          · intro l hl hcomp
            unfold Subst.comp at hcomp
            cases hfl : f l.var with
            | inl w =>
                rw [hfl] at hcomp
                have hw : (⟨w, l.pol⟩ : SLit β) ∈ D := (hf'.2 _).mpr ⟨l, hl, hfl, rfl⟩
                exact hg'.1 ⟨w, l.pol⟩ hw hcomp
            | inr b =>
                rw [hfl] at hcomp
                have hbeq : b = l.pol := by simpa using hcomp
                exact hf'.1 l hl (hbeq ▸ hfl)
          · intro l''
            rw [hg'.2 l'']
            constructor
            · rintro ⟨l', hl', hgl', hpl'⟩
              obtain ⟨l, hl, hfl, hpl⟩ := (hf'.2 l').mp hl'
              exact ⟨l, hl, by simp [Subst.comp, hfl, hgl'], hpl.trans hpl'⟩
            · rintro ⟨l, hl, hcomp, hpl⟩
              unfold Subst.comp at hcomp
              cases hfl : f l.var with
              | inl w =>
                  rw [hfl] at hcomp
                  exact ⟨⟨w, l.pol⟩, (hf'.2 _).mpr ⟨l, hl, hfl, rfl⟩, hcomp, hpl⟩
              | inr b =>
                  rw [hfl] at hcomp
                  simp at hcomp

/-- Non-constant-true image of a formula `F` under a simultaneous substitution `tau`. -/
def substFormula {α β : Type} [DecidableEq β] (τ : Subst α β) (F : Set (SClause α)) :
    Set (SClause β) :=
  { D | ∃ C ∈ F, substClause τ C = some D ∧ ¬ D.IsTaut }

/-- Restrict a formula `F` by setting variable `x := b` (`F[x := b]`). -/
def restrictFormula {α : Type} [DecidableEq α] (x : α) (b : Bool) (F : Set (SClause α)) :
    Set (SClause α) :=
  { D | ∃ C ∈ F, substClause (substConst x b) C = some D }

/-- A partial string over `{0, 1, _}`: `none` is a wildcard hole, `some b` matches bit `b`. -/
abbrev PartialStr := List (Option Bool)

/-- Convert a partial string `p` to the `Int`-indexed clause forbidding `p` at offset `0`.
Position `j` with `some b` emits literal `<j, !b>`, falsified iff `a j = b`. -/
def forbidPattern (p : PartialStr) : SClause ℤ :=
  (Finset.range p.length).biUnion fun j =>
    match p[j]? with
    | some (some b) => {⟨(j : ℤ), !b⟩}
    | _ => ∅

/-- Membership characterization for `forbidPattern`. -/
theorem mem_forbidPattern {p : PartialStr} {l : SLit ℤ} :
    l ∈ forbidPattern p ↔
      ∃ (j : ℕ) (hj : j < p.length) (b : Bool),
        p[j] = some b ∧ l = ⟨(j : ℤ), !b⟩ := by
  unfold forbidPattern
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hl⟩
    rw [List.getElem?_eq_getElem hj] at hl
    cases hp : p[j] with
    | none => rw [hp] at hl; exact False.elim (Finset.notMem_empty _ hl)
    | some b =>
        rw [hp] at hl
        exact ⟨j, hj, b, hp, Finset.mem_singleton.mp hl⟩
  · rintro ⟨j, hj, b, hp, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [List.getElem?_eq_getElem hj, hp]
    exact Finset.mem_singleton_self _

/-- Evaluation semantics of `forbidPattern`: `forbidPattern p` holds on `a` iff `a` disagrees with
`p` at some non-hole position `j < p.length`. -/
theorem forbidPattern_eval_iff (p : PartialStr) (a : ℤ → Bool) :
    (forbidPattern p).eval a ↔
      ∃ (j : ℕ) (hj : j < p.length) (b : Bool), p[j] = some b ∧ a (j : ℤ) ≠ b := by
  simp only [SClause.eval, mem_forbidPattern, SLit.eval]
  constructor
  · rintro ⟨l, ⟨j, hj, b, hp, rfl⟩, hev⟩
    refine ⟨j, hj, b, hp, ?_⟩
    intro heq
    rw [heq] at hev
    cases b <;> simp at hev
  · rintro ⟨j, hj, b, hp, hne⟩
    refine ⟨⟨(j : ℤ), !b⟩, ⟨j, hj, b, hp, rfl⟩, ?_⟩
    cases ha : a (j : ℤ) <;> cases b <;> simp_all

/-! ## Section 2: Resolution with Weakening, Shift-Resolution, Lemma 13, and Lemma 17 -/

/-- A single step in a DAG Resolution derivation allowing explicit weakening. -/
inductive WResStep (α : Type) where
  -- Introduce an axiom clause from the formula.
  | axiom_ (C : SClause α) : WResStep α
  -- Weaken an earlier step `i` to a superclause `C`.
  | weaken (i : ℕ) (C : SClause α) : WResStep α
  -- Resolve earlier step `i` (with `<v, true>`) and step `j` (with `<v, false>`) on pivot `v`.
  | resolve (i j : ℕ) (v : α) (C : SClause α) : WResStep α
deriving DecidableEq

/-- Extract the clause produced by a `WResStep`. -/
def WResStep.clause {α : Type} : WResStep α → SClause α
  | .axiom_ C => C
  | .weaken _ C => C
  | .resolve _ _ _ C => C

/-- Validity of step `k` in a `WResStep` list for formula `F`. -/
def WResStepValid {α : Type} [DecidableEq α] (F : Set (SClause α))
    (steps : List (WResStep α)) (k : ℕ) (hk : k < steps.length) : Prop :=
  match steps[k] with
  | .axiom_ C => C ∈ F
  | .weaken i C =>
      ∃ hi : i < k, (steps[i]'(Nat.lt_trans hi hk)).clause ⊆ C
  | .resolve i j v C =>
      ∃ (hi : i < k) (hj : j < k),
        let C₁ := (steps[i]'(Nat.lt_trans hi hk)).clause
        let C₂ := (steps[j]'(Nat.lt_trans hj hk)).clause
        (⟨v, true⟩ : SLit α) ∈ C₁ ∧ (⟨v, false⟩ : SLit α) ∈ C₂ ∧
          C = (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩)

/-- Predicate stating that a `WResStep` list uses no weakening steps (pure binary Resolution). -/
def NoWeakening {α : Type} (steps : List (WResStep α)) : Prop :=
  ∀ s ∈ steps, match s with | .weaken _ _ => False | _ => True

/-- A valid DAG Resolution derivation (with weakening) from formula `F`. -/
structure WResDeriv {α : Type} [DecidableEq α] (F : Set (SClause α)) where
  -- Sequence of derivation steps.
  steps : List (WResStep α)
  -- Nonempty derivation.
  nonempty : steps ≠ []
  -- Step-by-step validity.
  valid : ∀ k (hk : k < steps.length), WResStepValid F steps k hk

/-- Final clause derived by a `WResDeriv`. -/
def WResDeriv.conclusion {α : Type} [DecidableEq α] {F : Set (SClause α)}
    (d : WResDeriv F) : SClause α :=
  (d.steps.getLast d.nonempty).clause

/-- Number of lines (proof length/size) of a `WResDeriv`. -/
def WResDeriv.size {α : Type} [DecidableEq α] {F : Set (SClause α)} (d : WResDeriv F) : ℕ :=
  d.steps.length

/-- A DAG Resolution refutation (with weakening) of `F`, deriving the empty clause. -/
structure WResProof {α : Type} [DecidableEq α] (F : Set (SClause α)) extends WResDeriv F where
  -- The final clause is the empty clause.
  refutes : (steps.getLast nonempty).clause = ∅

/-- Proof length (number of clauses) of a `WResProof`. -/
def WResProof.size {α : Type} [DecidableEq α] {F : Set (SClause α)} (π : WResProof F) : ℕ :=
  π.steps.length

/-- Every `WResProof` has length at least `1`. -/
theorem WResProof.one_le_size {α : Type} [DecidableEq α] {F : Set (SClause α)}
    (π : WResProof F) : 1 ≤ π.size := by
  cases h : π.steps with
  | nil => exact absurd h π.nonempty
  | cons _ _ => simp [WResProof.size, h]

/-- Soundness of a single binary resolution inference on `SClause`. -/
theorem sclause_resolve_sound {α : Type} [DecidableEq α] {a : α → Bool}
    {C₁ C₂ : SClause α} {v : α} (h₁ : C₁.eval a) (h₂ : C₂.eval a) :
    SClause.eval a ((C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩)) := by
  cases hv : a v
  · obtain ⟨l, hl, hev⟩ := h₁
    refine ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hl⟩), hev⟩
    intro heq
    subst heq
    simp [SLit.eval, hv] at hev
  · obtain ⟨l, hl, hev⟩ := h₂
    refine ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hl⟩), hev⟩
    intro heq
    subst heq
    simp [SLit.eval, hv] at hev

/-- Every step in a valid `WResDeriv F` is semantically entailed by `F`. -/
theorem wResDeriv_sound_step {α : Type} [DecidableEq α] {F : Set (SClause α)}
    (d : WResDeriv F) {a : α → Bool} (hsat : ∀ C ∈ F, C.eval a) :
    ∀ k (hk : k < d.steps.length), (d.steps[k]'hk).clause.eval a := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hv := d.valid k hk
      unfold WResStepValid at hv
      cases hs : d.steps[k]'hk with
      | axiom_ C =>
          rw [hs] at hv
          exact hsat C hv
      | weaken i C =>
          rw [hs] at hv
          obtain ⟨hi, hsub⟩ := hv
          exact SClause.eval_mono hsub (ih i hi (Nat.lt_trans hi hk))
      | resolve i j v C =>
          rw [hs] at hv
          obtain ⟨hi, hj, _, _, rfl⟩ := hv
          exact sclause_resolve_sound (ih i hi (Nat.lt_trans hi hk))
            (ih j hj (Nat.lt_trans hj hk))

/-- Soundness of DAG Resolution with weakening: any `WResProof F` implies `FormulaUnsat F`. -/
theorem wResProof_sound {α : Type} [DecidableEq α] {F : Set (SClause α)}
    (π : WResProof F) : FormulaUnsat F := by
  intro a hsat
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := wResDeriv_sound_step π.toWResDeriv hsat (π.steps.length - 1)
    (Nat.sub_lt hpos (by omega))
  rw [← List.getLast_eq_getElem π.nonempty, π.refutes] at hlast
  exact SClause.eval_empty a hlast

/-- Preserving `WResStepValid` when enlarging the axiom set `F <= G`. -/
theorem wResStepValid_mono {α : Type} [DecidableEq α] {F G : Set (SClause α)}
    (hsub : F ⊆ G) {steps : List (WResStep α)} {k : ℕ} (hk : k < steps.length)
    (hv : WResStepValid F steps k hk) : WResStepValid G steps k hk := by
  unfold WResStepValid at hv ⊢
  cases hsk : steps[k]'hk with
  | axiom_ C => rw [hsk] at hv; exact hsub hv
  | weaken i C => rw [hsk] at hv; exact hv
  | resolve i j v C => rw [hsk] at hv; exact hv

/-- Preserving `WResStepValid` when appending a list of steps on the right. -/
theorem wResStepValid_append_left {α : Type} [DecidableEq α] {F : Set (SClause α)}
    {xs ys : List (WResStep α)} {k : ℕ} (hk : k < xs.length)
    (hv : WResStepValid F xs k hk) :
    WResStepValid F (xs ++ ys) k (Nat.lt_of_lt_of_le hk (by simp)) := by
  unfold WResStepValid at hv ⊢
  rw [List.getElem_append_left hk]
  cases hsk : xs[k]'hk with
  | axiom_ C =>
      rw [hsk] at hv
      exact hv
  | weaken i C =>
      rw [hsk] at hv
      obtain ⟨hi, hsub⟩ := hv
      refine ⟨hi, ?_⟩
      simpa [List.getElem_append_left (Nat.lt_trans hi hk)] using hsub
  | resolve i j v C =>
      rw [hsk] at hv
      obtain ⟨hi, hj, h1, h2, hC⟩ := hv
      refine ⟨hi, hj, ?_, ?_, ?_⟩
      · simpa [List.getElem_append_left (Nat.lt_trans hi hk)] using h1
      · simpa [List.getElem_append_left (Nat.lt_trans hj hk)] using h2
      · simpa [List.getElem_append_left (Nat.lt_trans hi hk),
          List.getElem_append_left (Nat.lt_trans hj hk)] using hC

/-- Taking a nonempty prefix of a valid `WResStep` list preserves validity. -/
theorem wResStepValid_take {α : Type} [DecidableEq α] {F : Set (SClause α)}
    {steps : List (WResStep α)} (hval : ∀ k (hk : k < steps.length), WResStepValid F steps k hk)
    (m : ℕ) (k : ℕ) (hk : k < (steps.take m).length) :
    WResStepValid F (steps.take m) k hk := by
  have hk_s : k < steps.length := by simp only [List.length_take] at hk; omega
  have hv := hval k hk_s
  unfold WResStepValid at hv ⊢
  rw [List.getElem_take]
  cases hsk : steps[k]'hk_s with
  | axiom_ C => rw [hsk] at hv; exact hv
  | weaken i C =>
      rw [hsk] at hv
      obtain ⟨hi, hsub⟩ := hv
      refine ⟨hi, ?_⟩
      simpa [List.getElem_take] using hsub
  | resolve i j v C =>
      rw [hsk] at hv
      obtain ⟨hi, hj, h1, h2, hC⟩ := hv
      refine ⟨hi, hj, ?_, ?_, ?_⟩
      · simpa [List.getElem_take] using h1
      · simpa [List.getElem_take] using h2
      · simpa [List.getElem_take] using hC

/-- Shift all step indices in a `WResStep` upward by `off`. -/
def WResStep.shiftIdx {α : Type} (off : ℕ) : WResStep α → WResStep α
  | .axiom_ C => .axiom_ C
  | .weaken i C => .weaken (i + off) C
  | .resolve i j v C => .resolve (i + off) (j + off) v C

/-- Shifting step indices preserves the clause produced by a step. -/
@[simp]
theorem WResStep.clause_shiftIdx {α : Type} (off : ℕ) (s : WResStep α) :
    (s.shiftIdx off).clause = s.clause := by
  cases s <;> rfl

/-- Concatenating two valid `WResStep` lists (shifting indices of the second by `xs.length`)
produces a valid `WResStep` list. -/
theorem wResStepValid_concat {α : Type} [DecidableEq α] {F : Set (SClause α)}
    {xs ys : List (WResStep α)}
    (hx : ∀ k (hk : k < xs.length), WResStepValid F xs k hk)
    (hy : ∀ k (hk : k < ys.length), WResStepValid F ys k hk) :
    ∀ k (hk : k < (xs ++ ys.map (WResStep.shiftIdx xs.length)).length),
      WResStepValid F (xs ++ ys.map (WResStep.shiftIdx xs.length)) k hk := by
  intro k hk
  by_cases hkx : k < xs.length
  · exact wResStepValid_append_left hkx (hx k hkx)
  · have hk_ge : xs.length ≤ k := by omega
    have hky : k - xs.length < ys.length := by simp at hk; omega
    have hv := hy (k - xs.length) hky
    unfold WResStepValid at hv ⊢
    rw [List.getElem_append_right hk_ge, List.getElem_map]
    cases hsy : ys[k - xs.length]'hky with
    | axiom_ C =>
        rw [hsy] at hv
        exact hv
    | weaken i C =>
        rw [hsy] at hv
        obtain ⟨hi, hsub⟩ := hv
        refine ⟨by omega, ?_⟩
        rw [List.getElem_append_right (by omega : xs.length ≤ i + xs.length)]
        simp only [Nat.add_sub_cancel, List.getElem_map, WResStep.clause_shiftIdx]
        exact hsub
    | resolve i j v C =>
        rw [hsy] at hv
        obtain ⟨hi, hj, h1, h2, hC⟩ := hv
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [List.getElem_append_right (by omega : xs.length ≤ i + xs.length)]
          simp only [Nat.add_sub_cancel, List.getElem_map, WResStep.clause_shiftIdx]
          exact h1
        · rw [List.getElem_append_right (by omega : xs.length ≤ j + xs.length)]
          simp only [Nat.add_sub_cancel, List.getElem_map, WResStep.clause_shiftIdx]
          exact h2
        · rw [List.getElem_append_right (by omega : xs.length ≤ i + xs.length),
            List.getElem_append_right (by omega : xs.length ≤ j + xs.length)]
          simp only [Nat.add_sub_cancel, List.getElem_map, WResStep.clause_shiftIdx]
          exact hC

/-- **Unified Subclause-Invariant Substitution, Tautology Elimination, and Weakening Elimination
Theorem:** given any `WResProof F` of length `s` and any simultaneous substitution `tau`, there
exists a **weakening-free** `WResProof (substFormula tau F)` of length at most `s`. -/
theorem wResProof_subst_subclause {α β : Type} [DecidableEq α] [DecidableEq β]
    {F : Set (SClause α)} (τ : Subst α β) (π : WResProof F) :
    ∃ π' : WResProof (substFormula τ F), NoWeakening π'.steps ∧ π'.size ≤ π.size := by
  classical
  have hbuild : ∀ t (ht : t ≤ π.steps.length),
      ∃ out : List (WResStep β),
        out.length ≤ t ∧
        NoWeakening out ∧
        (∀ p (hp : p < out.length), WResStepValid (substFormula τ F) out p hp) ∧
        (∀ k (hk : k < t) (D : SClause β),
          substClause τ (π.steps[k]'(Nat.lt_of_lt_of_le hk ht)).clause = some D →
          ¬ D.IsTaut →
          ∃ (idx : ℕ) (hidx : idx < out.length), (out[idx]'hidx).clause ⊆ D) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h),
          fun p hp => False.elim (Nat.not_lt_zero p hp),
          fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
    | succ t ih =>
        intro ht
        obtain ⟨out, hlen, hnw, hval, hinv⟩ := ih (Nat.le_of_succ_le ht)
        have ht_lt : t < π.steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
        let C := (π.steps[t]'ht_lt).clause
        by_cases hct : ∃ D : SClause β, substClause τ C = some D ∧ ¬ D.IsTaut
        · obtain ⟨D, hCD, hDtaut⟩ := hct
          have keep_out :
              (∃ (idx : ℕ) (hidx : idx < out.length), (out[idx]'hidx).clause ⊆ D) →
              ∃ out' : List (WResStep β), out'.length ≤ t + 1 ∧ NoWeakening out' ∧
                (∀ p (hp : p < out'.length), WResStepValid (substFormula τ F) out' p hp) ∧
                (∀ k (hk : k < t + 1) (D' : SClause β),
                  substClause τ (π.steps[k]'(Nat.lt_of_lt_of_le hk ht)).clause = some D' →
                  ¬ D'.IsTaut → ∃ (idx : ℕ) (hidx : idx < out'.length), (out'[idx]'hidx).clause ⊆ D') := by
            rintro ⟨idx, hidx, hEsub⟩
            refine ⟨out, by omega, hnw, hval, fun k hk D' hD' hnt' => ?_⟩
            by_cases hkt : k < t
            · exact hinv k hkt D' hD' hnt'
            · have hkeq : k = t := by omega
              subst hkeq
              have hDD' : D = D' := Option.some.inj (hCD.symm.trans hD')
              subst hDD'
              exact ⟨idx, hidx, hEsub⟩
          have hstep := π.valid t ht_lt
          unfold WResStepValid at hstep
          cases hst : π.steps[t]'ht_lt with
          | axiom_ A =>
              rw [hst] at hstep
              have hCA : C = A := by simp [C, hst, WResStep.clause]
              have hAD : substClause τ A = some D := hCA ▸ hCD
              have hDmem : D ∈ substFormula τ F := ⟨A, hstep, hAD, hDtaut⟩
              let out' := out ++ [.axiom_ D]
              refine ⟨out', by simp [out']; omega, ?_, ?_, ?_⟩
              · intro s hs
                rcases List.mem_append.mp hs with h1 | h2
                · exact hnw s h1
                · rw [List.mem_singleton.mp h2]; trivial
              · intro p hp
                by_cases hp0 : p < out.length
                · exact wResStepValid_append_left hp0 (hval p hp0)
                · have hpeq : p = out.length := by simp [out'] at hp; omega
                  subst hpeq
                  unfold WResStepValid
                  simp [out', hDmem]
              · intro k hk D' hD' hnt'
                by_cases hkt : k < t
                · obtain ⟨idx, hidx, hsub⟩ := hinv k hkt D' hD' hnt'
                  refine ⟨idx, Nat.lt_trans hidx (by simp [out']), ?_⟩
                  simpa [out', List.getElem_append_left hidx] using hsub
                · have hkeq : k = t := by omega
                  subst hkeq
                  have hDD' : D = D' := Option.some.inj (hCD.symm.trans hD')
                  subst hDD'
                  refine ⟨out.length, by simp [out'], ?_⟩
                  simp [out', WResStep.clause]
          | weaken i A =>
              rw [hst] at hstep
              obtain ⟨hi, hsubA⟩ := hstep
              have hCA : C = A := by simp [C, hst, WResStep.clause]
              have hAD : substClause τ A = some D := hCA ▸ hCD
              obtain ⟨Di, hDi, hDiD⟩ := substClause_mono τ hsubA hAD
              have hDi_nt : ¬ Di.IsTaut := fun ⟨v, hv1, hv2⟩ => hDtaut ⟨v, hDiD hv1, hDiD hv2⟩
              obtain ⟨idx, hidx, hEsub⟩ := hinv i hi Di hDi hDi_nt
              exact keep_out ⟨idx, hidx, hEsub.trans hDiD⟩
          | resolve i j v A =>
              rw [hst] at hstep
              obtain ⟨hi, hj, _, _, hAeq⟩ := hstep
              have hCA : C = A := by simp [C, hst, WResStep.clause]
              have hAD : substClause τ A = some D := hCA ▸ hCD
              let Ci := (π.steps[i]'(Nat.lt_trans hi ht_lt)).clause
              let Cj := (π.steps[j]'(Nat.lt_trans hj ht_lt)).clause
              have hAD' := (substClause_eq_some_iff τ A D).mp hAD
              have hi_er : ∀ l ∈ Ci, l ≠ ⟨v, true⟩ → l ∈ A := fun l hl hne =>
                hAeq ▸ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl⟩)
              have hj_er : ∀ l ∈ Cj, l ≠ ⟨v, false⟩ → l ∈ A := fun l hl hne =>
                hAeq ▸ Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl⟩)
              cases hτv : τ v with
              | inr b =>
                  cases b with
                  | false =>
                      have hCi_no : ∀ l ∈ Ci, τ l.var ≠ Sum.inr l.pol := by
                        intro l hl hbad
                        by_cases hlv : l = ⟨v, true⟩
                        · subst hlv; rw [hτv] at hbad; simp at hbad
                        · exact hAD'.1 l (hi_er l hl hlv) hbad
                      cases hCi : substClause τ Ci with
                      | none =>
                          obtain ⟨l, hl, hbad⟩ := (substClause_eq_none_iff τ Ci).mp hCi
                          exact False.elim (hCi_no l hl hbad)
                      | some Di =>
                          have hDi_sub : Di ⊆ D := by
                            intro l' hl'
                            obtain ⟨l, hl, hτl, hpl⟩ :=
                              ((substClause_eq_some_iff τ Ci Di).mp hCi).2 l' |>.mp hl'
                            have hlv : l ≠ ⟨v, true⟩ := by
                              intro h; subst h; rw [hτv] at hτl; simp at hτl
                            exact (hAD'.2 l').mpr ⟨l, hi_er l hl hlv, hτl, hpl⟩
                          have hDi_nt : ¬ Di.IsTaut := fun ⟨w, hw1, hw2⟩ =>
                            hDtaut ⟨w, hDi_sub hw1, hDi_sub hw2⟩
                          obtain ⟨idx, hidx, hEsub⟩ := hinv i hi Di hCi hDi_nt
                          exact keep_out ⟨idx, hidx, hEsub.trans hDi_sub⟩
                  | true =>
                      have hCj_no : ∀ l ∈ Cj, τ l.var ≠ Sum.inr l.pol := by
                        intro l hl hbad
                        by_cases hlv : l = ⟨v, false⟩
                        · subst hlv; rw [hτv] at hbad; simp at hbad
                        · exact hAD'.1 l (hj_er l hl hlv) hbad
                      cases hCj : substClause τ Cj with
                      | none =>
                          obtain ⟨l, hl, hbad⟩ := (substClause_eq_none_iff τ Cj).mp hCj
                          exact False.elim (hCj_no l hl hbad)
                      | some Dj =>
                          have hDj_sub : Dj ⊆ D := by
                            intro l' hl'
                            obtain ⟨l, hl, hτl, hpl⟩ :=
                              ((substClause_eq_some_iff τ Cj Dj).mp hCj).2 l' |>.mp hl'
                            have hlv : l ≠ ⟨v, false⟩ := by
                              intro h; subst h; rw [hτv] at hτl; simp at hτl
                            exact (hAD'.2 l').mpr ⟨l, hj_er l hl hlv, hτl, hpl⟩
                          have hDj_nt : ¬ Dj.IsTaut := fun ⟨w, hw1, hw2⟩ =>
                            hDtaut ⟨w, hDj_sub hw1, hDj_sub hw2⟩
                          obtain ⟨idx, hidx, hEsub⟩ := hinv j hj Dj hCj hDj_nt
                          exact keep_out ⟨idx, hidx, hEsub.trans hDj_sub⟩
              | inl w =>
                  have hCi_no : ∀ l ∈ Ci, τ l.var ≠ Sum.inr l.pol := by
                    intro l hl hbad
                    by_cases hlv : l = ⟨v, true⟩
                    · subst hlv; rw [hτv] at hbad; simp at hbad
                    · exact hAD'.1 l (hi_er l hl hlv) hbad
                  have hCj_no : ∀ l ∈ Cj, τ l.var ≠ Sum.inr l.pol := by
                    intro l hl hbad
                    by_cases hlv : l = ⟨v, false⟩
                    · subst hlv; rw [hτv] at hbad; simp at hbad
                    · exact hAD'.1 l (hj_er l hl hlv) hbad
                  cases hCi : substClause τ Ci with
                  | none =>
                      obtain ⟨l, hl, hbad⟩ := (substClause_eq_none_iff τ Ci).mp hCi
                      exact False.elim (hCi_no l hl hbad)
                  | some Di =>
                      cases hCj : substClause τ Cj with
                      | none =>
                          obtain ⟨l, hl, hbad⟩ := (substClause_eq_none_iff τ Cj).mp hCj
                          exact False.elim (hCj_no l hl hbad)
                      | some Dj =>
                          have hDi_ins : Di ⊆ insert ⟨w, true⟩ D := by
                            intro l' hl'
                            obtain ⟨l, hl, hτl, hpl⟩ :=
                              ((substClause_eq_some_iff τ Ci Di).mp hCi).2 l' |>.mp hl'
                            by_cases hlv : l = ⟨v, true⟩
                            · subst hlv
                              have hw : w = l'.var := Sum.inl.inj (hτv.symm.trans hτl)
                              cases l'; simp_all
                            · exact Finset.mem_insert_of_mem
                                ((hAD'.2 l').mpr ⟨l, hi_er l hl hlv, hτl, hpl⟩)
                          have hDj_ins : Dj ⊆ insert ⟨w, false⟩ D := by
                            intro l' hl'
                            obtain ⟨l, hl, hτl, hpl⟩ :=
                              ((substClause_eq_some_iff τ Cj Dj).mp hCj).2 l' |>.mp hl'
                            by_cases hlv : l = ⟨v, false⟩
                            · subst hlv
                              have hw : w = l'.var := Sum.inl.inj (hτv.symm.trans hτl)
                              cases l'; simp_all
                            · exact Finset.mem_insert_of_mem
                                ((hAD'.2 l').mpr ⟨l, hj_er l hl hlv, hτl, hpl⟩)
                          by_cases hDi_t : Di.IsTaut
                          · have hwf : (⟨w, false⟩ : SLit β) ∈ D := by
                              obtain ⟨u, hu1, hu2⟩ := hDi_t
                              rcases Finset.mem_insert.mp (hDi_ins hu1) with h1 | h1
                              · have huw : u = w := congrArg SLit.var h1
                                subst huw
                                rcases Finset.mem_insert.mp (hDi_ins hu2) with h2 | h2
                                · simp at h2
                                · exact h2
                              · rcases Finset.mem_insert.mp (hDi_ins hu2) with h2 | h2
                                · simp at h2
                                · exact False.elim (hDtaut ⟨u, h1, h2⟩)
                            have hDj_sub : Dj ⊆ D := by
                              intro l' hl'
                              rcases Finset.mem_insert.mp (hDj_ins hl') with rfl | h
                              · exact hwf
                              · exact h
                            have hDj_nt : ¬ Dj.IsTaut := fun ⟨u, h1, h2⟩ =>
                              hDtaut ⟨u, hDj_sub h1, hDj_sub h2⟩
                            obtain ⟨idx, hidx, hEsub⟩ := hinv j hj Dj hCj hDj_nt
                            exact keep_out ⟨idx, hidx, hEsub.trans hDj_sub⟩
                          · by_cases hDj_t : Dj.IsTaut
                            · have hwt : (⟨w, true⟩ : SLit β) ∈ D := by
                                obtain ⟨u, hu1, hu2⟩ := hDj_t
                                rcases Finset.mem_insert.mp (hDj_ins hu2) with h2 | h2
                                · have huw : u = w := congrArg SLit.var h2
                                  subst huw
                                  rcases Finset.mem_insert.mp (hDj_ins hu1) with h1 | h1
                                  · simp at h1
                                  · exact h1
                                · rcases Finset.mem_insert.mp (hDj_ins hu1) with h1 | h1
                                  · simp at h1
                                  · exact False.elim (hDtaut ⟨u, h1, h2⟩)
                              have hDi_sub : Di ⊆ D := by
                                intro l' hl'
                                rcases Finset.mem_insert.mp (hDi_ins hl') with rfl | h
                                · exact hwt
                                · exact h
                              obtain ⟨idx, hidx, hEsub⟩ := hinv i hi Di hCi hDi_t
                              exact keep_out ⟨idx, hidx, hEsub.trans hDi_sub⟩
                            · obtain ⟨idx₁, hidx₁, hE₁⟩ := hinv i hi Di hCi hDi_t
                              obtain ⟨idx₂, hidx₂, hE₂⟩ := hinv j hj Dj hCj hDj_t
                              let E₁ := (out[idx₁]'hidx₁).clause
                              let E₂ := (out[idx₂]'hidx₂).clause
                              by_cases hm₁ : (⟨w, true⟩ : SLit β) ∈ E₁
                              · by_cases hm₂ : (⟨w, false⟩ : SLit β) ∈ E₂
                                · let R := (E₁.erase ⟨w, true⟩) ∪ (E₂.erase ⟨w, false⟩)
                                  have hRsub : R ⊆ D := by
                                    intro l' hl'
                                    rcases Finset.mem_union.mp hl' with h1 | h2
                                    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h1
                                      rcases Finset.mem_insert.mp (hDi_ins (hE₁ hm)) with heq | hD'
                                      · exact absurd heq hne
                                      · exact hD'
                                    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h2
                                      rcases Finset.mem_insert.mp (hDj_ins (hE₂ hm)) with heq | hD'
                                      · exact absurd heq hne
                                      · exact hD'
                                  let out' := out ++ [.resolve idx₁ idx₂ w R]
                                  refine ⟨out', by simp [out']; omega, ?_, ?_, ?_⟩
                                  · intro s hs
                                    rcases List.mem_append.mp hs with h1 | h2
                                    · exact hnw s h1
                                    · rw [List.mem_singleton.mp h2]; trivial
                                  · intro p hp
                                    by_cases hp0 : p < out.length
                                    · exact wResStepValid_append_left hp0 (hval p hp0)
                                    · have hpeq : p = out.length := by simp [out'] at hp; omega
                                      subst hpeq
                                      unfold WResStepValid
                                      simp only [out', List.getElem_append_right (le_refl _),
                                        Nat.sub_self, List.getElem_cons_zero]
                                      refine ⟨hidx₁, hidx₂, ?_, ?_, ?_⟩
                                      · simpa [List.getElem_append_left hidx₁] using hm₁
                                      · simpa [List.getElem_append_left hidx₂] using hm₂
                                      · simp [List.getElem_append_left hidx₁,
                                          List.getElem_append_left hidx₂, R, E₁, E₂]
                                  · intro k hk D' hD' hnt'
                                    by_cases hkt : k < t
                                    · obtain ⟨idx, hidx, hsub⟩ := hinv k hkt D' hD' hnt'
                                      refine ⟨idx, Nat.lt_trans hidx (by simp [out']), ?_⟩
                                      simpa [out', List.getElem_append_left hidx] using hsub
                                    · have hkeq : k = t := by omega
                                      subst hkeq
                                      have hDD' : D = D' := Option.some.inj (hCD.symm.trans hD')
                                      subst hDD'
                                      refine ⟨out.length, by simp [out'], ?_⟩
                                      simpa [out', WResStep.clause] using hRsub
                                · exact keep_out ⟨idx₂, hidx₂, fun l' hl' => by
                                    rcases Finset.mem_insert.mp (hDj_ins (hE₂ hl')) with rfl | h
                                    · exact absurd hl' hm₂
                                    · exact h⟩
                              · exact keep_out ⟨idx₁, hidx₁, fun l' hl' => by
                                  rcases Finset.mem_insert.mp (hDi_ins (hE₁ hl')) with rfl | h
                                  · exact absurd hl' hm₁
                                  · exact h⟩
        · refine ⟨out, by omega, hnw, hval, ?_⟩
          intro k hk D' hD' hnt'
          by_cases hkt : k < t
          · exact hinv k hkt D' hD' hnt'
          · have hkeq : k = t := by omega
            subst hkeq
            exact False.elim (hct ⟨D', hD', hnt'⟩)
  obtain ⟨out, hlen, hnw, hval, hinv⟩ := hbuild π.steps.length (Nat.le_refl _)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_eq : (π.steps[π.steps.length - 1]'(Nat.sub_lt hpos (by omega))).clause = ∅ := by
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.refutes
  have hlast_sub : substClause τ (π.steps[π.steps.length - 1]'(Nat.sub_lt hpos (by omega))).clause =
      some ∅ := by
    rw [hlast_eq, substClause_empty]
  obtain ⟨idx, hidx, hEempty⟩ :=
    hinv (π.steps.length - 1) (Nat.sub_lt hpos (by omega)) ∅ hlast_sub SClause.not_isTaut_empty
  have hEeq : (out[idx]'hidx).clause = ∅ := Finset.subset_empty.mp hEempty
  let out' := out.take (idx + 1)
  have hout'_len : out'.length = idx + 1 := List.length_take_of_le (by omega)
  have hout'_ne : out' ≠ [] := by
    intro h
    have : out'.length = 0 := by simp [h]
    omega
  have hout'_nw : NoWeakening out' := fun s hs => hnw s (List.mem_of_mem_take hs)
  have hout'_val : ∀ k (hk : k < out'.length), WResStepValid (substFormula τ F) out' k hk :=
    fun k hk => wResStepValid_take hval (idx + 1) k hk
  have hout'_ref : (out'.getLast hout'_ne).clause = ∅ := by
    rw [List.getLast_eq_getElem hout'_ne]
    have hidx' : out'.length - 1 = idx := by omega
    simp only [out', List.getElem_take]
    convert hEeq
  exact ⟨⟨⟨out', hout'_ne, hout'_val⟩, hout'_ref⟩, hout'_nw, by
    change out'.length ≤ π.steps.length
    omega⟩

/-- **IOO21 Lemma 17 (Part 2):** removing all constant-true (tautological) clauses from a formula
`F` preserves Resolution refutability without increasing proof length (`size <= s`), and
simultaneously eliminates weakening steps. -/
theorem ioo21_lemma17_elim_const_true {α : Type} [DecidableEq α] {F : Set (SClause α)}
    (π : WResProof F) :
    ∃ π' : WResProof { C ∈ F | ¬ C.IsTaut }, NoWeakening π'.steps ∧ π'.size ≤ π.size := by
  obtain ⟨π', hnw, hsize⟩ := wResProof_subst_subclause (fun x : α => (Sum.inl x : Sum α Bool)) π
  have hFeq : substFormula (fun x : α => (Sum.inl x : Sum α Bool)) F = { C ∈ F | ¬ C.IsTaut } := by
    ext D
    change (∃ C ∈ F, substClause (fun x : α => (Sum.inl x : Sum α Bool)) C = some D ∧ ¬ D.IsTaut) ↔
      D ∈ F ∧ ¬ D.IsTaut
    constructor
    · rintro ⟨C, hC, hsub, hnt⟩
      rw [substClause_inl] at hsub
      have hmap : mapClause id C = D := Option.some.inj hsub
      have hCid : mapClause id C = C := by ext l; simp
      have hCD : C = D := hCid.symm.trans hmap
      subst hCD
      exact ⟨hC, hnt⟩
    · rintro ⟨hD, hnt⟩
      refine ⟨D, hD, ?_, hnt⟩
      rw [substClause_inl]
      congr 1
      ext l; simp
  let π'' : WResProof { C ∈ F | ¬ C.IsTaut } :=
    ⟨⟨π'.steps, π'.nonempty, fun k hk => by rw [← hFeq]; exact π'.valid k hk⟩, π'.refutes⟩
  exact ⟨π'', hnw, hsize⟩

/-- **IOO21 Lemma 17 (Part 1, Single-Step Substitution Closure):** under any substitution `tau`
(variable-to-variable or variable-to-constant), weakening is preserved and every binary
resolution step whose substituted resolvent is `some D` is obtained either by weakening one
substituted premise or by resolving the two substituted premises (and optionally weakening). -/
theorem ioo21_lemma17_subst_step {α β : Type} [DecidableEq α] [DecidableEq β]
    (τ : Subst α β) :
    (∀ C₁ C₂ : SClause α, C₁ ⊆ C₂ →
      ∀ D₂ : SClause β, substClause τ C₂ = some D₂ →
        ∃ D₁ : SClause β, substClause τ C₁ = some D₁ ∧ D₁ ⊆ D₂) ∧
    (∀ C₁ C₂ : SClause α, ∀ v : α,
      (⟨v, true⟩ : SLit α) ∈ C₁ → (⟨v, false⟩ : SLit α) ∈ C₂ →
      ∀ D : SClause β,
        substClause τ ((C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩)) = some D →
        (∃ D₁ : SClause β, substClause τ C₁ = some D₁ ∧ D₁ ⊆ D) ∨
        (∃ D₂ : SClause β, substClause τ C₂ = some D₂ ∧ D₂ ⊆ D) ∨
        (∃ (D₁ D₂ : SClause β) (w : β),
          substClause τ C₁ = some D₁ ∧ substClause τ C₂ = some D₂ ∧
          (⟨w, true⟩ : SLit β) ∈ D₁ ∧ (⟨w, false⟩ : SLit β) ∈ D₂ ∧
          (D₁.erase ⟨w, true⟩) ∪ (D₂.erase ⟨w, false⟩) ⊆ D)) := by
  refine ⟨fun C₁ C₂ hsub D₂ h₂ => substClause_mono τ hsub h₂, ?_⟩
  intro C₁ C₂ v hv₁ hv₂ D hD
  have hD' := (substClause_eq_some_iff τ _ D).mp hD
  have h1_er : ∀ l ∈ C₁, l ≠ ⟨v, true⟩ → l ∈ (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩) :=
    fun l hl hne => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl⟩)
  have h2_er : ∀ l ∈ C₂, l ≠ ⟨v, false⟩ → l ∈ (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩) :=
    fun l hl hne => Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl⟩)
  cases hτv : τ v with
  | inr b =>
      cases b with
      | false =>
          left
          cases h1 : substClause τ C₁ with
          | none =>
              obtain ⟨l, hl, hbad⟩ := (substClause_eq_none_iff τ C₁).mp h1
              by_cases hlv : l = ⟨v, true⟩
              · subst hlv; rw [hτv] at hbad; simp at hbad
              · exact False.elim (hD'.1 l (h1_er l hl hlv) hbad)
          | some D₁ =>
              refine ⟨D₁, rfl, fun l' hl' => ?_⟩
              obtain ⟨l, hl, hτl, hpl⟩ :=
                ((substClause_eq_some_iff τ C₁ D₁).mp h1).2 l' |>.mp hl'
              have hlv : l ≠ ⟨v, true⟩ := by intro h; subst h; rw [hτv] at hτl; simp at hτl
              exact (hD'.2 l').mpr ⟨l, h1_er l hl hlv, hτl, hpl⟩
      | true =>
          right; left
          cases h2 : substClause τ C₂ with
          | none =>
              obtain ⟨l, hl, hbad⟩ := (substClause_eq_none_iff τ C₂).mp h2
              by_cases hlv : l = ⟨v, false⟩
              · subst hlv; rw [hτv] at hbad; simp at hbad
              · exact False.elim (hD'.1 l (h2_er l hl hlv) hbad)
          | some D₂ =>
              refine ⟨D₂, rfl, fun l' hl' => ?_⟩
              obtain ⟨l, hl, hτl, hpl⟩ :=
                ((substClause_eq_some_iff τ C₂ D₂).mp h2).2 l' |>.mp hl'
              have hlv : l ≠ ⟨v, false⟩ := by intro h; subst h; rw [hτv] at hτl; simp at hτl
              exact (hD'.2 l').mpr ⟨l, h2_er l hl hlv, hτl, hpl⟩
  | inl w =>
      right; right
      cases h1 : substClause τ C₁ with
      | none =>
          obtain ⟨l, hl, hbad⟩ := (substClause_eq_none_iff τ C₁).mp h1
          by_cases hlv : l = ⟨v, true⟩
          · subst hlv; rw [hτv] at hbad; simp at hbad
          · exact False.elim (hD'.1 l (h1_er l hl hlv) hbad)
      | some D₁ =>
          cases h2 : substClause τ C₂ with
          | none =>
              obtain ⟨l, hl, hbad⟩ := (substClause_eq_none_iff τ C₂).mp h2
              by_cases hlv : l = ⟨v, false⟩
              · subst hlv; rw [hτv] at hbad; simp at hbad
              · exact False.elim (hD'.1 l (h2_er l hl hlv) hbad)
          | some D₂ =>
              have h1' := (substClause_eq_some_iff τ C₁ D₁).mp h1
              have h2' := (substClause_eq_some_iff τ C₂ D₂).mp h2
              refine ⟨D₁, D₂, w, rfl, rfl, (h1'.2 _).mpr ⟨⟨v, true⟩, hv₁, hτv, rfl⟩,
                (h2'.2 _).mpr ⟨⟨v, false⟩, hv₂, hτv, rfl⟩, ?_⟩
              intro l' hl'
              rcases Finset.mem_union.mp hl' with ha | hb
              · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
                obtain ⟨l, hl, hτl, hpl⟩ := (h1'.2 l').mp hm
                have hlv : l ≠ ⟨v, true⟩ := by
                  intro h; subst h; apply hne
                  have hw : w = l'.var := Sum.inl.inj (hτv.symm.trans hτl)
                  cases l'; simp_all
                exact (hD'.2 l').mpr ⟨l, h1_er l hl hlv, hτl, hpl⟩
              · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hb
                obtain ⟨l, hl, hτl, hpl⟩ := (h2'.2 l').mp hm
                have hlv : l ≠ ⟨v, false⟩ := by
                  intro h; subst h; apply hne
                  have hw : w = l'.var := Sum.inl.inj (hτv.symm.trans hτl)
                  cases l'; simp_all
                exact (hD'.2 l').mpr ⟨l, h2_er l hl hlv, hτl, hpl⟩

/-- Helper: lift a `NoWeakening` refutation of `F[x := b]` (with `x` absent from every step) to
a derivation from `F` ending in either `empty` or `{<x, !b>}` without increasing length. -/
private theorem lift_restricted_proof {α : Type} [DecidableEq α] {F : Set (SClause α)}
    (x : α) (b : Bool) (π : WResProof (restrictFormula x b F)) :
    ∃ d : WResDeriv F,
      d.size ≤ π.size ∧ (d.conclusion = ∅ ∨ d.conclusion = {⟨x, !b⟩}) := by
  classical
  -- First eliminate all occurrences of variable `x` from `pi` via `substConst x b`.
  obtain ⟨π₀, hnw, hsz₀⟩ := wResProof_subst_subclause (substConst x b) π
  have hFsub : substFormula (substConst x b) (restrictFormula x b F) ⊆ restrictFormula x b F := by
    rintro D ⟨C, ⟨A, hA, hAC⟩, hCD, _⟩
    refine ⟨A, hA, ?_⟩
    have hcomp : Subst.comp (substConst x b) (substConst x b) = substConst x b := by
      funext v
      unfold Subst.comp substConst
      by_cases hv : v = x <;> simp [hv]
    have heq := substExtClause_comp (substConst x b) (substConst x b) A
    rw [hAC, hcomp] at heq
    simpa [substExtClause] using heq.symm.trans hCD
  -- Prove `x` does not occur in any clause of `pi0`.
  have hno_x : ∀ k (hk : k < π₀.steps.length) (p : Bool),
      (⟨x, p⟩ : SLit α) ∉ (π₀.steps[k]'hk).clause := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk p hmem
        have hv := π₀.valid k hk
        have hstep_nw := hnw (π₀.steps[k]'hk) (List.getElem_mem hk)
        unfold WResStepValid at hv
        cases hsk : π₀.steps[k]'hk with
        | axiom_ C =>
            rw [hsk] at hv
            obtain ⟨A, _, hAC, _⟩ := hv
            have hAC' := (substClause_eq_some_iff (substConst x b) A C).mp hAC
            have hCmem : (⟨x, p⟩ : SLit α) ∈ C := by simpa [hsk, WResStep.clause] using hmem
            obtain ⟨l, _, hτl, _⟩ := (hAC'.2 ⟨x, p⟩).mp hCmem
            unfold substConst at hτl
            by_cases hlv : l.var = x
            · simp [hlv] at hτl
            · simp [hlv] at hτl
        | weaken _ _ =>
            rw [hsk] at hstep_nw
            exact False.elim hstep_nw
        | resolve i j v C =>
            rw [hsk] at hv
            obtain ⟨hi, hj, _, _, hCeq⟩ := hv
            have hCmem : (⟨x, p⟩ : SLit α) ∈ C := by simpa [hsk, WResStep.clause] using hmem
            rw [hCeq] at hCmem
            rcases Finset.mem_union.mp hCmem with h1 | h2
            · exact ih i hi (Nat.lt_trans hi hk) p (Finset.mem_of_mem_erase h1)
            · exact ih j hj (Nat.lt_trans hj hk) p (Finset.mem_of_mem_erase h2)
  -- Helper: any axiom `D in restrictFormula x b F` comes from `D in F` or `insert <x, !b> D in F`.
  have hax_lift : ∀ D ∈ restrictFormula x b F, D ∈ F ∨ insert ⟨x, !b⟩ D ∈ F := by
    rintro D ⟨A, hA, hAD⟩
    have hAD' := (substClause_eq_some_iff (substConst x b) A D).mp hAD
    by_cases hxA : (⟨x, !b⟩ : SLit α) ∈ A
    · right
      have hEq : insert ⟨x, !b⟩ D = A := by
        ext l
        simp only [Finset.mem_insert, hAD'.2]
        constructor
        · rintro (rfl | ⟨l₀, hl₀, hτ, hp⟩)
          · exact hxA
          · unfold substConst at hτ
            by_cases hlv : l₀.var = x
            · simp [hlv] at hτ
            · simp [hlv] at hτ
              cases l; cases l₀; simp_all
        · intro hl
          by_cases hlv : l.var = x
          · left
            have hne := hAD'.1 l hl
            unfold substConst at hne
            simp only [hlv, ↓reduceIte, ne_eq, Sum.inr.injEq] at hne
            cases l with
            | mk lv lp =>
                dsimp only at hlv hne
                subst hlv
                cases b <;> cases lp <;> simp_all
          · right
            exact ⟨l, hl, by simp [substConst, hlv], rfl⟩
      exact hEq.symm ▸ hA
    · left
      have hEq : D = A := by
        ext l
        rw [hAD'.2]
        constructor
        · rintro ⟨l₀, hl₀, hτ, hp⟩
          unfold substConst at hτ
          by_cases hlv : l₀.var = x
          · simp [hlv] at hτ
          · simp [hlv] at hτ
            cases l; cases l₀; simp_all
        · intro hl
          by_cases hlv : l.var = x
          · exfalso
            have hne := hAD'.1 l hl
            unfold substConst at hne
            simp only [hlv, ↓reduceIte, ne_eq, Sum.inr.injEq] at hne
            have hpol : l.pol = !b := by cases b <;> cases hlp : l.pol <;> simp_all
            have hl_eq : l = ⟨x, !b⟩ := by cases l; simp_all
            exact hxA (hl_eq ▸ hl)
          · exact ⟨l, hl, by simp [substConst, hlv], rfl⟩
      exact hEq.symm ▸ hA
  -- Lift `pi0` step-by-step preserving exact length `t`.
  have hbuild : ∀ t (ht : t ≤ π₀.steps.length),
      ∃ (out : List (WResStep α)) (hlen : out.length = t),
        (∀ p (hp : p < out.length), WResStepValid F out p hp) ∧
        (∀ k (hk : k < t),
          let C := (π₀.steps[k]'(Nat.lt_of_lt_of_le hk ht)).clause
          let E := (out[k]'(hlen ▸ hk)).clause
          E = C ∨ E = insert ⟨x, !b⟩ C) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨[], rfl, fun p hp => False.elim (Nat.not_lt_zero p hp),
          fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
    | succ t ih =>
        intro ht
        obtain ⟨out, hlen, hval, hinv⟩ := ih (Nat.le_of_succ_le ht)
        have ht_lt : t < π₀.steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
        have hv := π₀.valid t ht_lt
        have hstep_nw := hnw (π₀.steps[t]'ht_lt) (List.getElem_mem ht_lt)
        unfold WResStepValid at hv
        cases hst : π₀.steps[t]'ht_lt with
        | axiom_ C =>
            rw [hst] at hv
            have hCmem : C ∈ restrictFormula x b F := hFsub hv
            rcases hax_lift C hCmem with hCF | hCxF
            · let out' := out ++ [.axiom_ C]
              refine ⟨out', by simp [out', hlen], ?_, ?_⟩
              · intro p hp
                by_cases hp0 : p < out.length
                · exact wResStepValid_append_left hp0 (hval p hp0)
                · have hpeq : p = out.length := by simp [out'] at hp; omega
                  subst hpeq; unfold WResStepValid; simp [out', hCF]
              · intro k hk
                by_cases hkt : k < t
                · simpa [out', List.getElem_append_left (by omega : k < out.length)] using hinv k hkt
                · have hkeq : k = t := by omega
                  subst hkeq; left
                  simp [out', hlen, hst, WResStep.clause]
            · let out' := out ++ [.axiom_ (insert ⟨x, !b⟩ C)]
              refine ⟨out', by simp [out', hlen], ?_, ?_⟩
              · intro p hp
                by_cases hp0 : p < out.length
                · exact wResStepValid_append_left hp0 (hval p hp0)
                · have hpeq : p = out.length := by simp [out'] at hp; omega
                  subst hpeq; unfold WResStepValid; simp [out', hCxF]
              · intro k hk
                by_cases hkt : k < t
                · simpa [out', List.getElem_append_left (by omega : k < out.length)] using hinv k hkt
                · have hkeq : k = t := by omega
                  subst hkeq; right
                  simp [out', hlen, hst, WResStep.clause]
        | weaken _ _ =>
            rw [hst] at hstep_nw
            exact False.elim hstep_nw
        | resolve i j v C =>
            rw [hst] at hv
            obtain ⟨hi, hj, hv1, hv2, hCeq⟩ := hv
            have hvne : v ≠ x := by
              intro h
              subst h
              exact hno_x i (Nat.lt_trans hi ht_lt) true hv1
            have hne1 : (⟨x, !b⟩ : SLit α) ≠ ⟨v, true⟩ := fun h => hvne (congrArg SLit.var h).symm
            have hne2 : (⟨x, !b⟩ : SLit α) ≠ ⟨v, false⟩ := fun h => hvne (congrArg SLit.var h).symm
            let Ci := (π₀.steps[i]'(Nat.lt_trans hi ht_lt)).clause
            let Cj := (π₀.steps[j]'(Nat.lt_trans hj ht_lt)).clause
            let Ei := (out[i]'(hlen ▸ hi)).clause
            let Ej := (out[j]'(hlen ▸ hj)).clause
            have hEi : Ei = Ci ∨ Ei = insert ⟨x, !b⟩ Ci := hinv i hi
            have hEj : Ej = Cj ∨ Ej = insert ⟨x, !b⟩ Cj := hinv j hj
            have hv1' : (⟨v, true⟩ : SLit α) ∈ Ei := by
              rcases hEi with h1 | h1
              · exact h1 ▸ hv1
              · rw [h1]; exact Finset.mem_insert_of_mem hv1
            have hv2' : (⟨v, false⟩ : SLit α) ∈ Ej := by
              rcases hEj with h2 | h2
              · exact h2 ▸ hv2
              · rw [h2]; exact Finset.mem_insert_of_mem hv2
            let R := (Ei.erase ⟨v, true⟩) ∪ (Ej.erase ⟨v, false⟩)
            have hReq : R = C ∨ R = insert ⟨x, !b⟩ C := by
              rcases hEi with h1 | h1 <;> rcases hEj with h2 | h2
              · left; dsimp only [R]; rw [h1, h2, hCeq]
              · right
                ext l
                dsimp only [R]
                rw [h1, h2, hCeq]
                simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
                constructor
                · rintro (⟨h, m⟩ | ⟨h, rfl | m⟩)
                  · right; left; exact ⟨h, m⟩
                  · left; rfl
                  · right; right; exact ⟨h, m⟩
                · rintro (rfl | ⟨h, m⟩ | ⟨h, m⟩)
                  · right; exact ⟨hne2, Or.inl rfl⟩
                  · left; exact ⟨h, m⟩
                  · right; exact ⟨h, Or.inr m⟩
              · right
                ext l
                dsimp only [R]
                rw [h1, h2, hCeq]
                simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
                constructor
                · rintro (⟨h, rfl | m⟩ | ⟨h, m⟩)
                  · left; rfl
                  · right; left; exact ⟨h, m⟩
                  · right; right; exact ⟨h, m⟩
                · rintro (rfl | ⟨h, m⟩ | ⟨h, m⟩)
                  · left; exact ⟨hne1, Or.inl rfl⟩
                  · left; exact ⟨h, Or.inr m⟩
                  · right; exact ⟨h, m⟩
              · right
                ext l
                dsimp only [R]
                rw [h1, h2, hCeq]
                simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
                constructor
                · rintro (⟨h, rfl | m⟩ | ⟨h, rfl | m⟩)
                  · left; rfl
                  · right; left; exact ⟨h, m⟩
                  · left; rfl
                  · right; right; exact ⟨h, m⟩
                · rintro (rfl | ⟨h, m⟩ | ⟨h, m⟩)
                  · left; exact ⟨hne1, Or.inl rfl⟩
                  · left; exact ⟨h, Or.inr m⟩
                  · right; exact ⟨h, Or.inr m⟩
            let out' := out ++ [.resolve i j v R]
            refine ⟨out', by simp [out', hlen], ?_, ?_⟩
            · intro p hp
              by_cases hp0 : p < out.length
              · exact wResStepValid_append_left hp0 (hval p hp0)
              · have hpeq : p = out.length := by simp [out'] at hp; omega
                subst hpeq
                unfold WResStepValid
                simp only [out', List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_cons_zero]
                refine ⟨by omega, by omega, ?_, ?_, ?_⟩
                · simpa [List.getElem_append_left (by omega : i < out.length)] using hv1'
                · simpa [List.getElem_append_left (by omega : j < out.length)] using hv2'
                · simp [List.getElem_append_left (by omega : i < out.length),
                    List.getElem_append_left (by omega : j < out.length), R, Ei, Ej]
            · intro k hk
              by_cases hkt : k < t
              · simpa [out', List.getElem_append_left (by omega : k < out.length)] using hinv k hkt
              · have hkeq : k = t := by omega
                subst hkeq
                simpa [out', hlen, hst, WResStep.clause] using hReq
  obtain ⟨out, hlen, hval, hinv⟩ := hbuild π₀.steps.length (Nat.le_refl _)
  have hpos : 0 < π₀.steps.length := List.length_pos_of_ne_nil π₀.nonempty
  have hout_ne : out ≠ [] := by intro h; simp [h] at hlen; omega
  have hlast := hinv (π₀.steps.length - 1) (Nat.sub_lt hpos (by omega))
  have hπ0_last : (π₀.steps[π₀.steps.length - 1]'(Nat.sub_lt hpos (by omega))).clause = ∅ := by
    rw [← List.getLast_eq_getElem π₀.nonempty]; exact π₀.refutes
  rw [hπ0_last] at hlast
  refine ⟨⟨out, hout_ne, hval⟩, ?_, ?_⟩
  · change out.length ≤ π.steps.length
    have hle : π₀.steps.length ≤ π.steps.length := hsz₀
    omega
  have hconc : (out.getLast hout_ne).clause = (out[π₀.steps.length - 1]'(by omega)).clause := by
    rw [List.getLast_eq_getElem hout_ne]
    congr 1
    simp [hlen]
  rw [WResDeriv.conclusion, hconc]
  simpa using hlast

/-- **IOO21 Lemma 13 (`S_Res(F) <= S_Res(F[x := 0]) + S_Res(F[x := 1]) + 1`):**
given DAG Resolution refutations of `F[x := false]` (length `s0`) and `F[x := true]` (length `s1`),
there exists a DAG Resolution refutation of `F` of length at most `s0 + s1 + 1`. -/
theorem ioo21_lemma13_case_split {α : Type} [DecidableEq α] {F : Set (SClause α)} (x : α)
    (π₀ : WResProof (restrictFormula x false F))
    (π₁ : WResProof (restrictFormula x true F)) :
    ∃ π : WResProof F, π.size ≤ π₀.size + π₁.size + 1 := by
  obtain ⟨d₀, hsz₀, hc₀⟩ := lift_restricted_proof x false π₀
  obtain ⟨d₁, hsz₁, hc₁⟩ := lift_restricted_proof x true π₁
  rcases hc₀ with h0empty | h0unit
  · exact ⟨⟨d₀, h0empty⟩, by change d₀.size ≤ π₀.size + π₁.size + 1; omega⟩
  · rcases hc₁ with h1empty | h1unit
    · exact ⟨⟨d₁, h1empty⟩, by change d₁.size ≤ π₀.size + π₁.size + 1; omega⟩
    · let xs := d₀.steps ++ d₁.steps.map (WResStep.shiftIdx d₀.steps.length)
      have hxs_val : ∀ k (hk : k < xs.length), WResStepValid F xs k hk :=
        wResStepValid_concat d₀.valid d₁.valid
      have hpos0 : 0 < d₀.steps.length := List.length_pos_of_ne_nil d₀.nonempty
      have hpos1 : 0 < d₁.steps.length := List.length_pos_of_ne_nil d₁.nonempty
      let idx0 := d₀.steps.length - 1
      let idx1 := d₀.steps.length + (d₁.steps.length - 1)
      have hidx0_lt : idx0 < xs.length := by simp [xs, idx0]; omega
      have hidx1_lt : idx1 < xs.length := by simp [xs, idx1]; omega
      have hidx0_cl : (xs[idx0]'hidx0_lt).clause = {⟨x, true⟩} := by
        have hlt : idx0 < d₀.steps.length := by omega
        rw [List.getElem_append_left hlt]
        have heq := List.getLast_eq_getElem d₀.nonempty
        rw [← heq]
        simpa [WResDeriv.conclusion] using h0unit
      have hidx1_cl : (xs[idx1]'hidx1_lt).clause = {⟨x, false⟩} := by
        have hge : d₀.steps.length ≤ idx1 := by omega
        rw [List.getElem_append_right hge]
        have hsub : idx1 - d₀.steps.length = d₁.steps.length - 1 := by omega
        simp only [List.getElem_map, WResStep.clause_shiftIdx, hsub]
        have heq := List.getLast_eq_getElem d₁.nonempty
        rw [← heq]
        simpa [WResDeriv.conclusion] using h1unit
      let out := xs ++ [.resolve idx0 idx1 x ∅]
      have hout_ne : out ≠ [] := by simp [out]
      have hout_val : ∀ k (hk : k < out.length), WResStepValid F out k hk := by
        intro k hk
        by_cases hk0 : k < xs.length
        · exact wResStepValid_append_left hk0 (hxs_val k hk0)
        · have hkeq : k = xs.length := by simp [out] at hk; omega
          subst hkeq
          unfold WResStepValid
          simp only [out, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
          refine ⟨hidx0_lt, hidx1_lt, ?_, ?_, ?_⟩
          · rw [List.getElem_append_left hidx0_lt, hidx0_cl]
            exact Finset.mem_singleton_self _
          · rw [List.getElem_append_left hidx1_lt, hidx1_cl]
            exact Finset.mem_singleton_self _
          · rw [List.getElem_append_left hidx0_lt, List.getElem_append_left hidx1_lt,
              hidx0_cl, hidx1_cl]
            simp
      have hout_ref : (out.getLast hout_ne).clause = ∅ := by simp [out, WResStep.clause]
      refine ⟨⟨⟨out, hout_ne, hout_val⟩, hout_ref⟩, ?_⟩
      change out.length ≤ π₀.size + π₁.size + 1
      have hlen : out.length = d₀.size + d₁.size + 1 := by
        simp only [out, xs, WResDeriv.size, List.length_append, List.length_map,
          List.length_singleton]
      omega

/-- Iterated restriction of a formula `F` by a list of `(var, val)` assignments. -/
def restrictList {α : Type} [DecidableEq α] :
    List (α × Bool) → Set (SClause α) → Set (SClause α)
  | [], F => F
  | (x, b) :: rest, F => restrictList rest (restrictFormula x b F)

/-- Iterated `Lemma 13` over a list of `k` variables: if every Boolean assignment `bs` of length
`vs.length` yields a refutation of `restrictList (vs.zip bs) F` of length at most `B`, then `F`
has a refutation of length at most `2 ^ vs.length * (B + 1) - 1`. -/
theorem wResProof_case_split_list {α : Type} [DecidableEq α] :
    ∀ (vs : List α) (F : Set (SClause α)) (B : ℕ),
      (∀ bs : List Bool, bs.length = vs.length →
        ∃ π : WResProof (restrictList (vs.zip bs) F), π.size ≤ B) →
      ∃ π : WResProof F, π.size ≤ 2 ^ vs.length * (B + 1) - 1 := by
  intro vs
  induction vs with
  | nil =>
      intro F B h
      obtain ⟨π, hsz⟩ := h [] rfl
      refine ⟨π, ?_⟩
      have hsz' : π.steps.length ≤ B := hsz
      change π.steps.length ≤ 2 ^ ([] : List α).length * (B + 1) - 1
      have hB : 2 ^ ([] : List α).length * (B + 1) - 1 = B := by simp
      omega
  | cons x rest ih =>
      intro F B h
      obtain ⟨π₀, hsz₀⟩ := ih (restrictFormula x false F) B fun bs hbs =>
        h (false :: bs) (by simp [hbs])
      obtain ⟨π₁, hsz₁⟩ := ih (restrictFormula x true F) B fun bs hbs =>
        h (true :: bs) (by simp [hbs])
      obtain ⟨π, hsz⟩ := ioo21_lemma13_case_split x π₀ π₁
      refine ⟨π, ?_⟩
      have hpos : 1 ≤ 2 ^ rest.length * (B + 1) :=
        Nat.mul_pos (Nat.two_pow_pos rest.length) (Nat.succ_pos B)
      have hpow : 2 ^ (x :: rest).length * (B + 1) = 2 * (2 ^ rest.length * (B + 1)) := by
        simp only [List.length_cons, Nat.pow_succ]
        ring
      omega

/-- Predicate asserting that every resolution pivot in `steps` belongs to the finite set `S`. -/
def PivotsIn {α : Type} (S : Finset α) (steps : List (WResStep α)) : Prop :=
  ∀ s ∈ steps, match s with | .resolve _ _ v _ => v ∈ S | _ => True

/-- **Bounded-Variable Implicational Completeness of Resolution:**
if `C` is non-tautological and every assignment falsifying `C` falsifies some axiom `A in F`
whose variables lie in `S \/ C.vars`, then `C` has a `WResDeriv F` of length at most
`3 * 2 ^ S.card - 1` using only resolution pivots from `S`. -/
theorem wResDeriv_of_semantic_entails {α : Type} [DecidableEq α] {F : Set (SClause α)} :
    ∀ (S : Finset α) (C : SClause α),
      ¬ C.IsTaut →
      (∀ a : α → Bool, ¬ C.eval a → ∃ A ∈ F, A.vars ⊆ S ∪ C.vars ∧ ¬ A.eval a) →
      ∃ d : WResDeriv F, d.conclusion = C ∧ d.size ≤ 3 * 2 ^ S.card - 1 ∧ PivotsIn S d.steps := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro C hnt hent
      let a : α → Bool := fun v => if (⟨v, false⟩ : SLit α) ∈ C then true else false
      have hCfalse : ¬ C.eval a := by
        rintro ⟨⟨v, p⟩, hmem, hev⟩
        dsimp only [SLit.eval, a] at hev
        cases p with
        | false =>
            simp only [hmem, ↓reduceIte] at hev
            exact Bool.noConfusion hev
        | true =>
            have hnf : (⟨v, false⟩ : SLit α) ∉ C := fun hf => hnt ⟨v, hmem, hf⟩
            simp only [hnf, ↓reduceIte] at hev
            exact Bool.noConfusion hev
      obtain ⟨A, hAF, hAvars, hAfalse⟩ := hent a hCfalse
      have hAC : A ⊆ C := by
        intro l hl
        have hv : l.var ∈ C.vars := by
          have := hAvars (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
          simpa using this
        obtain ⟨l₀, hl₀, hvar⟩ := Finset.mem_image.mp hv
        have hpol : l.pol = l₀.pol := by
          by_contra hne
          have ha_neq : a l₀.var ≠ l₀.pol := fun heq => hCfalse ⟨l₀, hl₀, heq⟩
          have ha_eq : a l.var = l.pol := by
            rw [← hvar]
            cases ha : a l₀.var <;> cases hp1 : l.pol <;> cases hp2 : l₀.pol <;> simp_all
          exact hAfalse ⟨l, hl, ha_eq⟩
        have hleq : l = l₀ := by cases l; cases l₀; simp_all
        exact hleq ▸ hl₀
      let steps : List (WResStep α) := [.axiom_ A, .weaken 0 C]
      have hval : ∀ k (hk : k < steps.length), WResStepValid F steps k hk := by
        intro k hk
        have hk2 : k < 2 := hk
        interval_cases k
        · exact hAF
        · refine ⟨by omega, ?_⟩
          simpa [steps, WResStep.clause] using hAC
      refine ⟨⟨steps, List.cons_ne_nil _ _, hval⟩, by simp [WResDeriv.conclusion, steps, WResStep.clause],
        by simp [WResDeriv.size, steps], ?_⟩
      intro s hs
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> trivial
  | @insert x S' hx ih =>
      intro C hnt hent
      by_cases hxC : x ∈ C.vars
      · have hvars_eq : insert x S' ∪ C.vars = S' ∪ C.vars := by
          ext v; simp only [Finset.mem_union, Finset.mem_insert]; constructor
          · rintro ((rfl | h1) | h2); · exact Or.inr hxC
            · exact Or.inl h1
            · exact Or.inr h2
          · rintro (h1 | h2); · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
        obtain ⟨d, hconc, hsz, hpiv⟩ := ih C hnt fun a ha => by
          obtain ⟨A, hAF, hAv, hAf⟩ := hent a ha
          exact ⟨A, hAF, hvars_eq ▸ hAv, hAf⟩
        refine ⟨d, hconc, ?_, fun s hs => ?_⟩
        · rw [Finset.card_insert_of_notMem hx, Nat.pow_succ]
          have hpos : 1 ≤ 3 * 2 ^ S'.card := by
            have := Nat.two_pow_pos S'.card; omega
          omega
        · have hs' := hpiv s hs
          cases s with
          | axiom_ _ => trivial
          | weaken _ _ => trivial
          | resolve _ _ v _ => exact Finset.mem_insert_of_mem hs'
      · have hxT : (⟨x, true⟩ : SLit α) ∉ C := fun h =>
          hxC (Finset.mem_image.mpr ⟨⟨x, true⟩, h, rfl⟩)
        have hxF : (⟨x, false⟩ : SLit α) ∉ C := fun h =>
          hxC (Finset.mem_image.mpr ⟨⟨x, false⟩, h, rfl⟩)
        let C₁ : SClause α := insert ⟨x, true⟩ C
        let C₂ : SClause α := insert ⟨x, false⟩ C
        have hnt₁ : ¬ C₁.IsTaut := by
          rintro ⟨v, hv1, hv2⟩
          rcases Finset.mem_insert.mp hv1 with h1 | h1
          · have hvx : v = x := congrArg SLit.var h1
            subst hvx
            rcases Finset.mem_insert.mp hv2 with h2 | h2
            · simp at h2
            · exact hxF h2
          · rcases Finset.mem_insert.mp hv2 with h2 | h2
            · simp at h2
            · exact hnt ⟨v, h1, h2⟩
        have hnt₂ : ¬ C₂.IsTaut := by
          rintro ⟨v, hv1, hv2⟩
          rcases Finset.mem_insert.mp hv2 with h2 | h2
          · have hvx : v = x := congrArg SLit.var h2
            subst hvx
            rcases Finset.mem_insert.mp hv1 with h1 | h1
            · simp at h1
            · exact hxT h1
          · rcases Finset.mem_insert.mp hv1 with h1 | h1
            · simp at h1
            · exact hnt ⟨v, h1, h2⟩
        have hv1_eq : insert x S' ∪ C.vars = S' ∪ C₁.vars := by
          ext v; simp [C₁, SClause.vars, Finset.image_insert]
        have hv2_eq : insert x S' ∪ C.vars = S' ∪ C₂.vars := by
          ext v; simp [C₂, SClause.vars, Finset.image_insert]
        obtain ⟨d₁, hc₁, hsz₁, hp₁⟩ := ih C₁ hnt₁ fun a ha => by
          have hCfalse : ¬ C.eval a := fun h => ha (SClause.eval_mono (Finset.subset_insert _ _) h)
          obtain ⟨A, hAF, hAv, hAf⟩ := hent a hCfalse
          exact ⟨A, hAF, hv1_eq ▸ hAv, hAf⟩
        obtain ⟨d₂, hc₂, hsz₂, hp₂⟩ := ih C₂ hnt₂ fun a ha => by
          have hCfalse : ¬ C.eval a := fun h => ha (SClause.eval_mono (Finset.subset_insert _ _) h)
          obtain ⟨A, hAF, hAv, hAf⟩ := hent a hCfalse
          exact ⟨A, hAF, hv2_eq ▸ hAv, hAf⟩
        let xs := d₁.steps ++ d₂.steps.map (WResStep.shiftIdx d₁.steps.length)
        have hxs_val : ∀ k (hk : k < xs.length), WResStepValid F xs k hk :=
          wResStepValid_concat d₁.valid d₂.valid
        have hpos1 : 0 < d₁.steps.length := List.length_pos_of_ne_nil d₁.nonempty
        have hpos2 : 0 < d₂.steps.length := List.length_pos_of_ne_nil d₂.nonempty
        let idx1 := d₁.steps.length - 1
        let idx2 := d₁.steps.length + (d₂.steps.length - 1)
        have hidx1_lt : idx1 < xs.length := by simp [xs, idx1]; omega
        have hidx2_lt : idx2 < xs.length := by simp [xs, idx2]; omega
        have hidx1_cl : (xs[idx1]'hidx1_lt).clause = C₁ := by
          rw [List.getElem_append_left (by omega : idx1 < d₁.steps.length),
            ← List.getLast_eq_getElem d₁.nonempty]
          exact hc₁
        have hidx2_cl : (xs[idx2]'hidx2_lt).clause = C₂ := by
          rw [List.getElem_append_right (by omega : d₁.steps.length ≤ idx2)]
          have hsub : idx2 - d₁.steps.length = d₂.steps.length - 1 := by omega
          simp only [List.getElem_map, WResStep.clause_shiftIdx, hsub,
            ← List.getLast_eq_getElem d₂.nonempty]
          exact hc₂
        have hres_eq : C = (C₁.erase ⟨x, true⟩) ∪ (C₂.erase ⟨x, false⟩) := by
          ext l
          simp only [C₁, C₂, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          constructor
          · intro hl
            left
            exact ⟨fun h => hxT (h ▸ hl), Or.inr hl⟩
          · rintro (⟨hne, rfl | hl⟩ | ⟨hne, rfl | hl⟩)
            · exact absurd rfl hne
            · exact hl
            · exact absurd rfl hne
            · exact hl
        let out := xs ++ [.resolve idx1 idx2 x C]
        have hout_ne : out ≠ [] := by simp [out]
        have hout_val : ∀ k (hk : k < out.length), WResStepValid F out k hk := by
          intro k hk
          by_cases hk0 : k < xs.length
          · exact wResStepValid_append_left hk0 (hxs_val k hk0)
          · have hkeq : k = xs.length := by simp [out] at hk; omega
            subst hkeq
            unfold WResStepValid
            simp only [out, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero]
            refine ⟨hidx1_lt, hidx2_lt, ?_, ?_, ?_⟩
            · rw [List.getElem_append_left hidx1_lt, hidx1_cl]
              exact Finset.mem_insert_self _ _
            · rw [List.getElem_append_left hidx2_lt, hidx2_cl]
              exact Finset.mem_insert_self _ _
            · rw [List.getElem_append_left hidx1_lt, List.getElem_append_left hidx2_lt,
                hidx1_cl, hidx2_cl]
              exact hres_eq
        refine ⟨⟨out, hout_ne, hout_val⟩, by simp [WResDeriv.conclusion, out, WResStep.clause],
          ?_, ?_⟩
        · change out.length ≤ 3 * 2 ^ (insert x S').card - 1
          rw [Finset.card_insert_of_notMem hx, Nat.pow_succ]
          have hlen : out.length = d₁.size + d₂.size + 1 := by
            simp only [out, xs, WResDeriv.size, List.length_append, List.length_map,
              List.length_singleton]
          have hpos : 1 ≤ 3 * 2 ^ S'.card := by
            have := Nat.two_pow_pos S'.card; omega
          omega
        · intro s hs
          rcases List.mem_append.mp hs with hxs | hlast
          · rcases List.mem_append.mp hxs with h1 | h2
            · have hp := hp₁ s h1
              cases s with
              | axiom_ _ => trivial
              | weaken _ _ => trivial
              | resolve _ _ v _ => exact Finset.mem_insert_of_mem hp
            · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp h2
              have hp := hp₂ s₀ hs₀
              cases s₀ with
              | axiom_ _ => trivial
              | weaken _ _ => trivial
              | resolve _ _ v _ => exact Finset.mem_insert_of_mem hp
          · rw [List.mem_singleton.mp hlast]
            exact Finset.mem_insert_self x S'

/-- **Disjunction-Context Lifting:** if `d` derives `d.conclusion` from `F` using only pivots
disjoint from `D.vars`, and every axiom `A in F` is covered by some subclause `B in G` with
`B <= D \/ A`, then `D \/ d.conclusion` has a `WResDeriv G` of length at most `2 * d.size`. -/
theorem wResDeriv_lift_disj {α : Type} [DecidableEq α] {F G : Set (SClause α)}
    (D : SClause α) (d : WResDeriv F)
    (hcov : ∀ A ∈ F, ∃ B ∈ G, B ⊆ D ∪ A)
    (hdisj : ∀ s ∈ d.steps, match s with | .resolve _ _ v _ => v ∉ D.vars | _ => True) :
    ∃ d' : WResDeriv G, d'.conclusion = D ∪ d.conclusion ∧ d'.size ≤ 2 * d.size := by
  classical
  have hbuild : ∀ t (ht : t ≤ d.steps.length),
      ∃ out : List (WResStep α),
        out.length ≤ 2 * t ∧
        (∀ p (hp : p < out.length), WResStepValid G out p hp) ∧
        (∀ k (hk : k < t),
          ∃ (idx : ℕ) (hidx : idx < out.length),
            (out[idx]'hidx).clause = D ∪ (d.steps[k]'(Nat.lt_of_lt_of_le hk ht)).clause) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨[], Nat.le_refl 0, fun p hp => False.elim (Nat.not_lt_zero p hp),
          fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
    | succ t ih =>
        intro ht
        obtain ⟨out, hlen, hval, hinv⟩ := ih (Nat.le_of_succ_le ht)
        have ht_lt : t < d.steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
        have hv := d.valid t ht_lt
        have hsd := hdisj (d.steps[t]'ht_lt) (List.getElem_mem ht_lt)
        unfold WResStepValid at hv
        cases hst : d.steps[t]'ht_lt with
        | axiom_ A =>
            rw [hst] at hv
            obtain ⟨B, hBG, hBsub⟩ := hcov A hv
            let out' := out ++ [.axiom_ B, .weaken out.length (D ∪ A)]
            refine ⟨out', by simp [out']; omega, ?_, ?_⟩
            · intro p hp
              by_cases hp0 : p < out.length
              · exact wResStepValid_append_left hp0 (hval p hp0)
              · by_cases hp1 : p = out.length
                · subst hp1
                  unfold WResStepValid
                  simp [out', hBG]
                · have hp2 : p = out.length + 1 := by simp [out'] at hp; omega
                  subst hp2
                  unfold WResStepValid
                  simp only [out', List.getElem_append_right (by omega : out.length ≤ out.length + 1),
                    Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
                  refine ⟨by omega, ?_⟩
                  simp [WResStep.clause, hBsub]
            · intro k hk
              by_cases hkt : k < t
              · obtain ⟨idx, hidx, hcl⟩ := hinv k hkt
                refine ⟨idx, Nat.lt_trans hidx (by simp [out']), ?_⟩
                simpa [out', List.getElem_append_left hidx] using hcl
              · have hkeq : k = t := by omega
                subst hkeq
                refine ⟨out.length + 1, by simp [out'], ?_⟩
                simp [out', hst, WResStep.clause]
        | weaken i C =>
            rw [hst] at hv
            obtain ⟨hi, hsub⟩ := hv
            obtain ⟨idx, hidx, hcl⟩ := hinv i hi
            let out' := out ++ [.weaken idx (D ∪ C)]
            refine ⟨out', by simp [out']; omega, ?_, ?_⟩
            · intro p hp
              by_cases hp0 : p < out.length
              · exact wResStepValid_append_left hp0 (hval p hp0)
              · have hpeq : p = out.length := by simp [out'] at hp; omega
                subst hpeq
                unfold WResStepValid
                simp only [out', List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_cons_zero]
                refine ⟨hidx, ?_⟩
                rw [List.getElem_append_left hidx, hcl]
                exact Finset.union_subset_union_right hsub
            · intro k hk
              by_cases hkt : k < t
              · obtain ⟨idx', hidx', hcl'⟩ := hinv k hkt
                refine ⟨idx', Nat.lt_trans hidx' (by simp [out']), ?_⟩
                simpa [out', List.getElem_append_left hidx'] using hcl'
              · have hkeq : k = t := by omega
                subst hkeq
                refine ⟨out.length, by simp [out'], ?_⟩
                simp [out', hst, WResStep.clause]
        | resolve i j v C =>
            rw [hst] at hv hsd
            obtain ⟨hi, hj, hv1, hv2, hCeq⟩ := hv
            obtain ⟨idx₁, hidx₁, hcl₁⟩ := hinv i hi
            obtain ⟨idx₂, hidx₂, hcl₂⟩ := hinv j hj
            have hvT : (⟨v, true⟩ : SLit α) ∉ D := fun h =>
              hsd (Finset.mem_image.mpr ⟨⟨v, true⟩, h, rfl⟩)
            have hvF : (⟨v, false⟩ : SLit α) ∉ D := fun h =>
              hsd (Finset.mem_image.mpr ⟨⟨v, false⟩, h, rfl⟩)
            let Ci := (d.steps[i]'(Nat.lt_trans hi ht_lt)).clause
            let Cj := (d.steps[j]'(Nat.lt_trans hj ht_lt)).clause
            have hReq : D ∪ C = ((D ∪ Ci).erase ⟨v, true⟩) ∪ ((D ∪ Cj).erase ⟨v, false⟩) := by
              rw [hCeq]
              ext l
              simp only [Finset.mem_union, Finset.mem_erase]
              constructor
              · rintro (hl | ⟨h, hl⟩ | ⟨h, hl⟩)
                · left; exact ⟨fun h => hvT (h ▸ hl), Or.inl hl⟩
                · left; exact ⟨h, Or.inr hl⟩
                · right; exact ⟨h, Or.inr hl⟩
              · rintro (⟨h, hl | hl⟩ | ⟨h, hl | hl⟩)
                · left; exact hl
                · right; left; exact ⟨h, hl⟩
                · left; exact hl
                · right; right; exact ⟨h, hl⟩
            let out' := out ++ [.resolve idx₁ idx₂ v (D ∪ C)]
            refine ⟨out', by simp [out']; omega, ?_, ?_⟩
            · intro p hp
              by_cases hp0 : p < out.length
              · exact wResStepValid_append_left hp0 (hval p hp0)
              · have hpeq : p = out.length := by simp [out'] at hp; omega
                subst hpeq
                unfold WResStepValid
                simp only [out', List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_cons_zero]
                refine ⟨hidx₁, hidx₂, ?_, ?_, ?_⟩
                · rw [List.getElem_append_left hidx₁, hcl₁]
                  exact Finset.mem_union_right D hv1
                · rw [List.getElem_append_left hidx₂, hcl₂]
                  exact Finset.mem_union_right D hv2
                · rw [List.getElem_append_left hidx₁, List.getElem_append_left hidx₂, hcl₁, hcl₂]
                  exact hReq
            · intro k hk
              by_cases hkt : k < t
              · obtain ⟨idx', hidx', hcl'⟩ := hinv k hkt
                refine ⟨idx', Nat.lt_trans hidx' (by simp [out']), ?_⟩
                simpa [out', List.getElem_append_left hidx'] using hcl'
              · have hkeq : k = t := by omega
                subst hkeq
                refine ⟨out.length, by simp [out'], ?_⟩
                simp [out', hst, WResStep.clause]
  obtain ⟨out, hlen, hval, hinv⟩ := hbuild d.steps.length (Nat.le_refl _)
  have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  obtain ⟨idx, hidx, hcl⟩ := hinv (d.steps.length - 1) (Nat.sub_lt hpos (by omega))
  let out' := out.take (idx + 1)
  have hout'_len : out'.length = idx + 1 := List.length_take_of_le (by omega)
  have hout'_ne : out' ≠ [] := by intro h; simp [h] at hout'_len
  have hout'_val : ∀ k (hk : k < out'.length), WResStepValid G out' k hk :=
    fun k hk => wResStepValid_take hval (idx + 1) k hk
  refine ⟨⟨out', hout'_ne, hout'_val⟩, ?_, ?_⟩
  · rw [WResDeriv.conclusion, List.getLast_eq_getElem hout'_ne]
    have hlast_idx : out'.length - 1 = idx := by omega
    simp only [out', List.getElem_take]
    rw [WResDeriv.conclusion, List.getLast_eq_getElem d.nonempty]
    convert hcl
  · change out'.length ≤ 2 * d.steps.length
    omega

/-- A single step in a `Shift-Resolution` derivation over `Int`-indexed variables. -/
inductive ShiftResStep where
  -- Introduce an axiom clause from the formula.
  | axiom_ (C : SClause ℤ) : ShiftResStep
  -- Weaken an earlier step `i` to a superclause `C`.
  | weaken (i : ℕ) (C : SClause ℤ) : ShiftResStep
  -- Resolve earlier steps `i` and `j` on integer variable `v`.
  | resolve (i j : ℕ) (v : ℤ) (C : SClause ℤ) : ShiftResStep
  -- Shift all variable indices of earlier step `i` by `d : Int`.
  | shift (i : ℕ) (d : ℤ) (C : SClause ℤ) : ShiftResStep
deriving DecidableEq

/-- Extract the clause produced by a `ShiftResStep`. -/
def ShiftResStep.clause : ShiftResStep → SClause ℤ
  | .axiom_ C => C
  | .weaken _ C => C
  | .resolve _ _ _ C => C
  | .shift _ _ C => C

/-- Validity of step `k` in a `Shift-Resolution` step list for formula `F`. -/
def ShiftResStepValid (F : Set (SClause ℤ)) (steps : List ShiftResStep)
    (k : ℕ) (hk : k < steps.length) : Prop :=
  match steps[k] with
  | .axiom_ C => C ∈ F
  | .weaken i C =>
      ∃ hi : i < k, (steps[i]'(Nat.lt_trans hi hk)).clause ⊆ C
  | .resolve i j v C =>
      ∃ (hi : i < k) (hj : j < k),
        let C₁ := (steps[i]'(Nat.lt_trans hi hk)).clause
        let C₂ := (steps[j]'(Nat.lt_trans hj hk)).clause
        (⟨v, true⟩ : SLit ℤ) ∈ C₁ ∧ (⟨v, false⟩ : SLit ℤ) ∈ C₂ ∧
          C = (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩)
  | .shift i d C =>
      ∃ hi : i < k, C = shiftClause d (steps[i]'(Nat.lt_trans hi hk)).clause

/-- A valid `Shift-Resolution` derivation from `F`. -/
structure ShiftResDeriv (F : Set (SClause ℤ)) where
  -- Sequence of derivation steps.
  steps : List ShiftResStep
  -- Nonempty derivation.
  nonempty : steps ≠ []
  -- Step-by-step validity.
  valid : ∀ k (hk : k < steps.length), ShiftResStepValid F steps k hk

/-- Final clause of a `ShiftResDeriv`. -/
def ShiftResDeriv.conclusion {F : Set (SClause ℤ)} (d : ShiftResDeriv F) : SClause ℤ :=
  (d.steps.getLast d.nonempty).clause

/-- Number of lines in a `ShiftResDeriv`. -/
def ShiftResDeriv.size {F : Set (SClause ℤ)} (d : ShiftResDeriv F) : ℕ :=
  d.steps.length

/-- A `Shift-Resolution` refutation of `F`, deriving the empty clause. -/
structure ShiftResProof (F : Set (SClause ℤ)) extends ShiftResDeriv F where
  -- Final derived clause is empty.
  refutes : (steps.getLast nonempty).clause = ∅

/-- Number of lines (length/size) of a `ShiftResProof`. -/
def ShiftResProof.size {F : Set (SClause ℤ)} (π : ShiftResProof F) : ℕ :=
  π.steps.length

/-- Soundness of every step in a `ShiftResDeriv F` when `F` is shift-closed. -/
theorem shiftResDeriv_sound_step {F : Set (SClause ℤ)} (hclosed : IsShiftClosed F)
    (d : ShiftResDeriv F) :
    ∀ k (hk : k < d.steps.length) (a : ℤ → Bool),
      (∀ A ∈ F, A.eval a) → (d.steps[k]'hk).clause.eval a := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk a hsat
      have hv := d.valid k hk
      unfold ShiftResStepValid at hv
      cases hsk : d.steps[k]'hk with
      | axiom_ C =>
          rw [hsk] at hv
          exact hsat C hv
      | weaken i C =>
          rw [hsk] at hv
          obtain ⟨hi, hsub⟩ := hv
          exact SClause.eval_mono hsub (ih i hi (Nat.lt_trans hi hk) a hsat)
      | resolve i j v C =>
          rw [hsk] at hv
          obtain ⟨hi, hj, _, _, rfl⟩ := hv
          exact sclause_resolve_sound (ih i hi (Nat.lt_trans hi hk) a hsat)
            (ih j hj (Nat.lt_trans hj hk) a hsat)
      | shift i d₀ C =>
          rw [hsk] at hv
          obtain ⟨hi, rfl⟩ := hv
          dsimp only [ShiftResStep.clause]
          rw [shiftClause_eval_iff]
          apply ih i hi (Nat.lt_trans hi hk) (fun v => a (v + d₀))
          intro A hA
          rw [← shiftClause_eval_iff]
          exact hsat (shiftClause d₀ A) (hclosed A hA d₀)

/-- Soundness of `Shift-Resolution` on any shift-closed formula `F` (including all `Shifts G`). -/
theorem shiftResProof_sound {F : Set (SClause ℤ)} (hclosed : IsShiftClosed F)
    (π : ShiftResProof F) : FormulaUnsat F := by
  intro a hsat
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := shiftResDeriv_sound_step hclosed π.toShiftResDeriv (π.steps.length - 1)
    (Nat.sub_lt hpos (by omega)) a hsat
  rw [← List.getLast_eq_getElem π.nonempty, π.refutes] at hlast
  exact SClause.eval_empty a hlast

/-! ## Section 3: The `Shifts(W_n /\ H_n)` Encoding, Cyclic Shifts, and Theorem 16 -/

/-- Separator identification clause `D_$ = x_0 \/ ~x_1 \/ x_2 \/ x_3` (false only on `0100`). -/
def sepClause : SClause ℤ :=
  forbidPattern [some false, some true, some false, some false]

/-- Exact literal set of `sepClause` (`D_$`). -/
theorem sepClause_eq :
    sepClause = ({⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, true⟩} : SClause ℤ) := by
  decide

/-- The 6 forbidden length-5 binary strings containing no control pair `01`. -/
def no01Patterns : List PartialStr :=
  [ [some true, some true, some true, some true, some true],
    [some true, some true, some true, some true, some false],
    [some true, some true, some true, some false, some false],
    [some true, some true, some false, some false, some false],
    [some true, some false, some false, some false, some false],
    [some false, some false, some false, some false, some false] ]

/-- Control-pair continuation pattern 1 (`01__1`, with 2 wildcard holes). -/
def patCtrl1 : PartialStr :=
  [some false, some true, none, none, some true]

/-- Control-pair continuation pattern 2 (`01__00`, with 2 wildcard holes). -/
def patCtrl00 : PartialStr :=
  [some false, some true, none, none, some false, some false]

/-- Data-digits pattern forbidding `0101`. -/
def patNo0101 : PartialStr :=
  [some false, some true, some false, some true]

/-- Separator-spacing pattern `0100 _^(4k) 0100` forbidding two separators within `< n` digits. -/
def patSepGap (k : ℕ) : PartialStr :=
  [some false, some true, some false, some false] ++
    List.replicate (4 * k) none ++
    [some false, some true, some false, some false]

/-- Run-length pattern `(011_)^(n+1)` requiring a separator within every `n + 1` blocks. -/
def patNoRun (n : ℕ) : PartialStr :=
  (List.replicate (n + 1) [some false, some true, some true, none]).flatten

/-- Length of `patSepGap k` is `4 * k + 8`. -/
theorem patSepGap_length (k : ℕ) : (patSepGap k).length = 4 * k + 8 := by
  simp [patSepGap]

/-- Length of `patNoRun n` is `4 * (n + 1)`. -/
theorem patNoRun_length (n : ℕ) : (patNoRun n).length = 4 * (n + 1) := by
  simp [patNoRun]; ring

/-- Finite base clause set `W_n` enforcing the periodic syntax `(${0~, 1~}^n)^infty`. -/
def wnClauses (n : ℕ) : Finset (SClause ℤ) :=
  (no01Patterns.map forbidPattern).toFinset ∪
    {forbidPattern patCtrl1, forbidPattern patCtrl00, forbidPattern patNo0101,
      forbidPattern (patNoRun n)} ∪
    (Finset.range n).image (fun k => forbidPattern (patSepGap k))

/-- Encode a clause `C` over `Fin n` into data positions `p(C)` at indices `4 * i + 7`
(corresponding to 1-based `4*(i+1)+4 = 4*i+8`). -/
def encodeDataClause (n : ℕ) (C : SClause (Fin n)) : SClause ℤ :=
  mapClause (fun i : Fin n => (4 * (i.val : ℤ) + 7)) C

/-- Clause set `H_n(phi)` pairing `D_$` with `p(C)` for each clause `C in phi`. -/
def hnClauses (n : ℕ) (φ : Finset (SClause (Fin n))) : Finset (SClause ℤ) :=
  φ.image (fun C => sepClause ∪ encodeDataClause n C)

/-- The Shift-CNF formula `Phi_n = Shifts(W_n /\ H_n(phi))` of Section 4.1. -/
def phiShiftCNF (n : ℕ) (φ : Finset (SClause (Fin n))) : Set (SClause ℤ) :=
  Shifts (↑(wnClauses n ∪ hnClauses n φ) : Set (SClause ℤ))

/-- Block modulus `m = 4 * (n + 1)` for `n` encoded variables plus one 4-bit separator. -/
def blockMod (n : ℕ) : ℕ := 4 * (n + 1)

/-- Positivity of `blockMod n`. -/
theorem blockMod_pos (n : ℕ) : 0 < blockMod n := by
  unfold blockMod; omega

/-- Modulo reduction `i |-> i mod m` from `Int` to `Fin m` (`0 < m`). -/
def modM (m : ℕ) (hm : 0 < m) (i : ℤ) : Fin m :=
  ⟨(i % (m : ℤ)).toNat, by
    have hnn : 0 ≤ i % (m : ℤ) := Int.emod_nonneg i (by omega)
    have hlt : i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos i (by omega)
    omega⟩

/-- Cast of `(modM m hm i).val` to `Int` equals `i % (m : Int)`. -/
theorem modM_val_int (m : ℕ) (hm : 0 < m) (i : ℤ) :
    ((modM m hm i).val : ℤ) = i % (m : ℤ) := by
  dsimp only [modM]
  exact Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))

/-- Cyclic addition on `Fin m` (`0 < m`). -/
def cycAdd (m : ℕ) (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩

/-- Cyclic shift of a `Fin m`-indexed clause by `r : Fin m`. -/
def cyclicShift (m : ℕ) (hm : 0 < m) (r : Fin m) (C : SClause (Fin m)) : SClause (Fin m) :=
  mapClause (fun j => cycAdd m hm j r) C

/-- `modM` turns integer addition into cyclic addition `cycAdd`. -/
theorem modM_add (m : ℕ) (hm : 0 < m) (i d : ℤ) :
    modM m hm (i + d) = cycAdd m hm (modM m hm i) (modM m hm d) := by
  apply Fin.ext
  have hi : ((modM m hm i).val : ℤ) = i % (m : ℤ) := modM_val_int m hm i
  have hd : ((modM m hm d).val : ℤ) = d % (m : ℤ) := modM_val_int m hm d
  have hid : ((modM m hm (i + d)).val : ℤ) = (i + d) % (m : ℤ) := modM_val_int m hm (i + d)
  have hcyc : ((cycAdd m hm (modM m hm i) (modM m hm d)).val : ℤ) =
      (((modM m hm i).val : ℤ) + ((modM m hm d).val : ℤ)) % (m : ℤ) := by
    dsimp only [cycAdd]
    norm_cast
  have hmod : (i + d) % (m : ℤ) = (i % (m : ℤ) + d % (m : ℤ)) % (m : ℤ) := Int.add_emod i d (m : ℤ)
  rw [hi, hd] at hcyc
  omega

/-- Associativity of `cycAdd`. -/
theorem cycAdd_assoc (m : ℕ) (hm : 0 < m) (a b c : Fin m) :
    cycAdd m hm (cycAdd m hm a b) c = cycAdd m hm a (cycAdd m hm b c) := by
  apply Fin.ext
  dsimp only [cycAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]

/-- Right identity `0` for `cycAdd`. -/
theorem cycAdd_zero (m : ℕ) (hm : 0 < m) (a : Fin m) :
    cycAdd m hm a ⟨0, hm⟩ = a := by
  apply Fin.ext
  dsimp only [cycAdd]
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

/-- `cyclicShift` by `0` is the identity. -/
@[simp]
theorem cyclicShift_zero (m : ℕ) (hm : 0 < m) (C : SClause (Fin m)) :
    cyclicShift m hm ⟨0, hm⟩ C = C := by
  ext l
  simp [cyclicShift, cycAdd_zero]

/-- `mapClause (modM m hm)` turns `shiftClause d` into `cyclicShift m hm (modM m hm d)`. -/
theorem mapClause_modM_shiftClause (m : ℕ) (hm : 0 < m) (d : ℤ) (C : SClause ℤ) :
    mapClause (modM m hm) (shiftClause d C) =
      cyclicShift m hm (modM m hm d) (mapClause (modM m hm) C) := by
  unfold shiftClause cyclicShift
  rw [mapClause_comp, mapClause_comp]
  congr 1
  funext i
  exact modM_add m hm i d

/-- Composing two cyclic shifts adds the shift offsets via `cycAdd`. -/
theorem cyclicShift_cyclicShift (m : ℕ) (hm : 0 < m) (r₁ r₂ : Fin m) (C : SClause (Fin m)) :
    cyclicShift m hm r₁ (cyclicShift m hm r₂ C) =
      cyclicShift m hm (cycAdd m hm r₂ r₁) C := by
  unfold cyclicShift
  rw [mapClause_comp]
  congr 1
  funext j
  exact cycAdd_assoc m hm j r₂ r₁

/-- The substitution `tau : Fin (4*(n+1)) -> Sum (Fin n) Bool` setting `y_0..y_{m-1} := $(011_)^n`:
- positions `0, 1, 2, 3` become `0, 1, 0, 0` (`$`);
- positions `4*i+4, 4*i+5, 4*i+6` (`i < n`) become `0, 1, 1`;
- positions `4*i+7` (`i < n`) remain free variable `i : Fin n`. -/
def tauSubst (n : ℕ) : Subst (Fin (blockMod n)) (Fin n) :=
  fun j =>
    if h0 : j.val % 4 = 0 then Sum.inr false
    else if h1 : j.val % 4 = 1 then Sum.inr true
    else if h2 : j.val % 4 = 2 then Sum.inr (j.val ≠ 2)
    else if h3 : j.val = 3 then Sum.inr false
    else Sum.inl ⟨(j.val - 4) / 4, by
      have hj := j.isLt
      unfold blockMod at hj
      omega⟩

/-- Composed substitution `tauMod n : Int -> Sum (Fin n) Bool` mapping `y_i |-> y_{i mod 4(n+1)}`
and then applying `tauSubst n`. -/
def tauMod (n : ℕ) : Subst ℤ (Fin n) :=
  fun i => tauSubst n (modM (blockMod n) (blockMod_pos n) i)

/-- Auxiliary lemma: `tauMod n i` evaluated by `i % 4` and `i % blockMod n`. -/
theorem tauMod_mod4_zero (n : ℕ) (i : ℤ) (h : i % 4 = 0) :
    tauMod n i = Sum.inr false := by
  unfold tauMod tauSubst
  have hval := modM_val_int (blockMod n) (blockMod_pos n) i
  have h4 : (modM (blockMod n) (blockMod_pos n) i).val % 4 = 0 := by
    have hdiv : (4 : ℤ) ∣ (blockMod n : ℤ) := ⟨(n + 1 : ℤ), by unfold blockMod; push_cast; ring⟩
    have hm4 : (i % (blockMod n : ℤ)) % 4 = i % 4 := Int.emod_emod_of_dvd i hdiv
    omega
  simp [h4]

/-- `tauMod n i = inr true` whenever `i % 4 = 1`. -/
theorem tauMod_mod4_one (n : ℕ) (i : ℤ) (h : i % 4 = 1) :
    tauMod n i = Sum.inr true := by
  unfold tauMod tauSubst
  have hval := modM_val_int (blockMod n) (blockMod_pos n) i
  have h4 : (modM (blockMod n) (blockMod_pos n) i).val % 4 = 1 := by
    have hdiv : (4 : ℤ) ∣ (blockMod n : ℤ) := ⟨(n + 1 : ℤ), by unfold blockMod; push_cast; ring⟩
    have hm4 : (i % (blockMod n : ℤ)) % 4 = i % 4 := Int.emod_emod_of_dvd i hdiv
    omega
  simp [h4]

/-- `tauMod n i = inr false` when `i % blockMod n = 2`. -/
theorem tauMod_modM_two (n : ℕ) (i : ℤ) (h : i % (blockMod n : ℤ) = 2) :
    tauMod n i = Sum.inr false := by
  unfold tauMod tauSubst
  have hval := modM_val_int (blockMod n) (blockMod_pos n) i
  have hv : (modM (blockMod n) (blockMod_pos n) i).val = 2 := by omega
  simp [hv]

/-- `tauMod n i = inr true` when `i % 4 = 2` and `i % blockMod n != 2`. -/
theorem tauMod_mod4_two_ne (n : ℕ) (i : ℤ) (h4 : i % 4 = 2) (hne : i % (blockMod n : ℤ) ≠ 2) :
    tauMod n i = Sum.inr true := by
  unfold tauMod tauSubst
  have hval := modM_val_int (blockMod n) (blockMod_pos n) i
  have hv4 : (modM (blockMod n) (blockMod_pos n) i).val % 4 = 2 := by
    have hdiv : (4 : ℤ) ∣ (blockMod n : ℤ) := ⟨(n + 1 : ℤ), by unfold blockMod; push_cast; ring⟩
    have hm4 : (i % (blockMod n : ℤ)) % 4 = i % 4 := Int.emod_emod_of_dvd i hdiv
    omega
  have hvne : (modM (blockMod n) (blockMod_pos n) i).val ≠ 2 := by omega
  simp [hv4, hvne]

/-- `tauMod n i = inr false` when `i % blockMod n = 3`. -/
theorem tauMod_modM_three (n : ℕ) (i : ℤ) (h : i % (blockMod n : ℤ) = 3) :
    tauMod n i = Sum.inr false := by
  unfold tauMod tauSubst
  have hval := modM_val_int (blockMod n) (blockMod_pos n) i
  have hv : (modM (blockMod n) (blockMod_pos n) i).val = 3 := by omega
  simp [hv]

/-- Helper: a shifted `forbidPattern p` becomes `none` under `tauMod n` whenever some non-hole
position `j` of `p` has `tauMod n (j + d) = inr (!b)`. -/
private theorem substClause_tauMod_forbidPattern_none (n : ℕ) (p : PartialStr) (d : ℤ)
    (j : ℕ) (hj : j < p.length) (b : Bool) (hp : p[j] = some b)
    (hτ : tauMod n ((j : ℤ) + d) = Sum.inr (!b)) :
    substClause (tauMod n) (shiftClause d (forbidPattern p)) = none := by
  rw [substClause_eq_none_iff]
  refine ⟨⟨(j : ℤ) + d, !b⟩, ?_, hτ⟩
  rw [shiftClause, mem_mapClause]
  exact ⟨⟨(j : ℤ), !b⟩, mem_forbidPattern.mpr ⟨j, hj, b, hp, rfl⟩, rfl⟩

/-- Helper: for any shift `d` with `d % 4 != 0`, `shiftClause d (forbidPattern p)` is constant true
under `tauMod n` whenever `p` starts with `0, 1` (`p[0] = some false, p[1] = some true`). -/
private theorem substClause_tauMod_prefix01_off4 (n : ℕ) (p : PartialStr) (d : ℤ)
    (h0 : 0 < p.length) (h1 : 1 < p.length)
    (hp0 : p[0] = some false) (hp1 : p[1] = some true)
    (hd4 : d % 4 ≠ 0) :
    substClause (tauMod n) (shiftClause d (forbidPattern p)) = none := by
  have hrem : d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hrem with h | h | h
  · exact substClause_tauMod_forbidPattern_none n p d 0 h0 false hp0
      (tauMod_mod4_one n (0 + d) (by omega))
  · by_cases hm : d % (blockMod n : ℤ) = 2
    · exact substClause_tauMod_forbidPattern_none n p d 1 h1 true hp1
        (tauMod_modM_three n (1 + d) (by
          have h4 : 4 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
          have hadd := Int.add_emod 1 d (blockMod n : ℤ)
          rw [hm, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < blockMod n)] at hadd
          have h3 : ((1 : ℤ) + 2) % (blockMod n : ℤ) = 3 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          exact hadd.trans h3))
    · exact substClause_tauMod_forbidPattern_none n p d 0 h0 false hp0
        (tauMod_mod4_two_ne n (0 + d) (by omega) (by simpa using hm))
  · exact substClause_tauMod_forbidPattern_none n p d 1 h1 true hp1
      (tauMod_mod4_zero n (1 + d) (by omega))

private theorem emod_add_two_eq_two_imp_zero {m : ℤ} (hm : 4 ≤ m) {d : ℤ}
    (h : (2 + d) % m = 2) : d % m = 0 := by
  have hd_nn : 0 ≤ d % m := Int.emod_nonneg d (by omega)
  have hd_lt : d % m < m := Int.emod_lt_of_pos d (by omega)
  have hadd := Int.add_emod 2 d m
  rw [h, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 2) (by omega : (2 : ℤ) < m)] at hadd
  by_cases hlt : 2 + d % m < m
  · rw [Int.emod_eq_of_lt (by omega) hlt] at hadd; omega
  · have hsub : (2 + d % m) % m = 2 + d % m - m := by
      have h1 : (2 + d % m - m) % m = (2 + d % m) % m := by
        simp [Int.sub_emod_right]
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hsub] at hadd
    omega

/-- Off-phase `D_$` (`d % blockMod n != 0`) evaluates to constant true (`none`) under `tauMod n`. -/
theorem substClause_tauMod_sep_off (n : ℕ) (d : ℤ) (hd : d % (blockMod n : ℤ) ≠ 0) :
    substClause (tauMod n) (shiftClause d sepClause) = none := by
  unfold sepClause
  by_cases hd4 : d % 4 = 0
  · refine substClause_tauMod_forbidPattern_none n _ d 2 (by decide) false rfl ?_
    apply tauMod_mod4_two_ne n (2 + d) (by omega)
    intro h2
    have h4 : 4 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
    exact hd (emod_add_two_eq_two_imp_zero h4 h2)
  · exact substClause_tauMod_prefix01_off4 n _ d (by decide) (by decide) rfl rfl hd4

/-- Every shift of every clause in `wnClauses n` becomes constant true (`none`) under `tauMod n`. -/
theorem substClause_tauMod_wn_none (n : ℕ) {C : SClause ℤ} (hC : C ∈ wnClauses n) (d : ℤ) :
    substClause (tauMod n) (shiftClause d C) = none := by
  unfold wnClauses at hC
  rcases Finset.mem_union.mp hC with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · -- Case 1: one of the 6 length-5 substrings without `01`.
      simp only [List.mem_toFinset, List.mem_map] at h1
      obtain ⟨p, hp, rfl⟩ := h1
      have hno01 : ∀ q ∈ no01Patterns, ∀ r : Fin 4,
          ∃ (h5 : q.length = 5), q[r.val]'(by omega) = some true ∨ q[r.val + 1]'(by omega) = some false := by
        decide
      let r : Fin 4 := ⟨((4 - d % 4) % 4).toNat, by omega⟩
      have hr0 : ((r.val : ℤ) + d) % 4 = 0 := by
        dsimp only [r]
        have hnn : 0 ≤ (4 - d % 4) % 4 := by omega
        have hcast : (((4 - d % 4) % 4).toNat : ℤ) = (4 - d % 4) % 4 := Int.toNat_of_nonneg hnn
        rw [hcast]
        omega
      obtain ⟨h5, hbad⟩ := hno01 p hp r
      rcases hbad with ht | hf
      · exact substClause_tauMod_forbidPattern_none n p d r.val (by omega) true ht
          (tauMod_mod4_zero n _ hr0)
      · exact substClause_tauMod_forbidPattern_none n p d (r.val + 1) (by omega) false hf
          (tauMod_mod4_one n _ (by push_cast; omega))
    · -- Case 2: `01__1`, `01__00`, `0101`, or `(011_)^(n+1)`.
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl
      · -- `01__1`
        by_cases hd4 : d % 4 = 0
        · exact substClause_tauMod_forbidPattern_none n patCtrl1 d 4 (by decide) true rfl
            (tauMod_mod4_zero n _ (by omega))
        · exact substClause_tauMod_prefix01_off4 n patCtrl1 d (by decide) (by decide) rfl rfl hd4
      · -- `01__00`
        by_cases hd4 : d % 4 = 0
        · exact substClause_tauMod_forbidPattern_none n patCtrl00 d 5 (by decide) false rfl
            (tauMod_mod4_one n _ (by omega))
        · exact substClause_tauMod_prefix01_off4 n patCtrl00 d (by decide) (by decide) rfl rfl hd4
      · -- `0101`
        by_cases hd4 : d % 4 = 0
        · by_cases hdm : d % (blockMod n : ℤ) = 0
          · refine substClause_tauMod_forbidPattern_none n patNo0101 d 3 (by decide) true rfl ?_
            apply tauMod_modM_three n (3 + d)
            have h4 : 4 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
            rw [Int.add_emod, hdm, add_zero, Int.emod_emod]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          · refine substClause_tauMod_forbidPattern_none n patNo0101 d 2 (by decide) false rfl ?_
            apply tauMod_mod4_two_ne n (2 + d) (by omega)
            intro h2eq
            have h4 : 4 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
            exact hdm (emod_add_two_eq_two_imp_zero h4 h2eq)
        · exact substClause_tauMod_prefix01_off4 n patNo0101 d (by decide) (by decide) rfl rfl hd4
      · -- `(011_)^(n+1)`
        have hlen : (patNoRun n).length = 4 * (n + 1) := patNoRun_length n
        have hget : ∀ (q : ℕ) (hq : q < n + 1) (r : ℕ) (hr : r < 4),
            (patNoRun n)[4 * q + r]'(by omega) =
              match r with
              | 0 => some false
              | 1 => some true
              | 2 => some true
              | _ => none := by
          intro q hq r hr
          unfold patNoRun
          have hflat : ∀ (k : ℕ) (q' : ℕ) (hq' : q' < k) (r' : ℕ) (hr' : r' < 4),
              ((List.replicate k ([some false, some true, some true, none] : PartialStr)).flatten)[4 * q' + r']'(by
                simp; omega) =
                ([some false, some true, some true, none] : PartialStr)[r']'hr' := by
            intro k
            induction k with
            | zero => intro q' hq'; omega
            | succ k ih =>
                intro q' hq' r' hr'
                simp only [List.replicate_succ, List.flatten_cons]
                cases q' with
                | zero =>
                    simp only [Nat.mul_zero, Nat.zero_add]
                    rw [List.getElem_append_left (by simp; omega)]
                | succ q'' =>
                    rw [List.getElem_append_right (by simp; omega)]
                    have hsub : 4 * (q'' + 1) + r' - 4 = 4 * q'' + r' := by omega
                    simpa [hsub] using ih q'' (by omega) r' hr'
          rw [hflat (n + 1) q hq r hr]
          interval_cases r <;> rfl
        by_cases hd4 : d % 4 = 0
        · -- Pick `q < n + 1` with `(4 * q + d) % blockMod n = 0`; then position `4*q + 2` has
          -- `patNoRun[4*q+2] = some true` while `tauMod` assigns `false`.
          let dmod := (d % (blockMod n : ℤ)).toNat
          have hdmod_nn : 0 ≤ d % (blockMod n : ℤ) := Int.emod_nonneg d (by unfold blockMod; omega)
          have hdmod_lt : d % (blockMod n : ℤ) < (blockMod n : ℤ) :=
            Int.emod_lt_of_pos d (by unfold blockMod; omega)
          have hdmod_div4 : dmod % 4 = 0 := by
            have hdiv : (4 : ℤ) ∣ (blockMod n : ℤ) := ⟨(n + 1 : ℤ), by unfold blockMod; push_cast; ring⟩
            have hm4 : (d % (blockMod n : ℤ)) % 4 = d % 4 := Int.emod_emod_of_dvd d hdiv
            omega
          let q : ℕ := if dmod = 0 then 0 else (blockMod n - dmod) / 4
          have hq_lt : q < n + 1 := by
            dsimp only [q]
            unfold blockMod at *
            split_ifs <;> omega
          have h4qd : (4 * (q : ℤ) + d) % (blockMod n : ℤ) = 0 := by
            have hdmod_eq : (dmod : ℤ) = d % (blockMod n : ℤ) := Int.toNat_of_nonneg hdmod_nn
            have hmod : (4 * (q : ℤ) + d) % (blockMod n : ℤ) =
                (4 * (q : ℤ) + (dmod : ℤ)) % (blockMod n : ℤ) := by
              rw [Int.add_emod, Int.add_emod (4 * (q : ℤ)) (dmod : ℤ), hdmod_eq, Int.emod_emod]
            rw [hmod]
            dsimp only [q]
            split_ifs with h0
            · simp [h0]
            · have hsum : 4 * (((blockMod n - dmod) / 4 : ℕ) : ℤ) + (dmod : ℤ) = (blockMod n : ℤ) := by
                have hle : dmod ≤ blockMod n := by omega
                have h4m : blockMod n % 4 = 0 := by unfold blockMod; omega
                omega
              rw [hsum, Int.emod_self]
          refine substClause_tauMod_forbidPattern_none n (patNoRun n) d (4 * q + 2) (by omega)
            true (hget q hq_lt 2 (by omega)) ?_
          apply tauMod_modM_two n ((4 * q + 2 : ℕ) + d)
          have h4 : 4 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
          have heq : ((4 * q + 2 : ℕ) : ℤ) + d = 2 + (4 * (q : ℤ) + d) := by push_cast; ring
          rw [heq, Int.add_emod, h4qd, add_zero, Int.emod_emod]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        · exact substClause_tauMod_prefix01_off4 n (patNoRun n) d (by omega) (by omega)
            (hget 0 (by omega) 0 (by omega)) (hget 0 (by omega) 1 (by omega)) hd4
  · -- Case 3: separator-spacing pattern `patSepGap k` (`k < n`).
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h3
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hlen : (patSepGap k).length = 4 * k + 8 := patSepGap_length k
    have hpref : ∀ (r : ℕ) (hr : r < 4),
        (patSepGap k)[r]'(by omega) = ([some false, some true, some false, some false] : PartialStr)[r]'hr := by
      intro r hr
      unfold patSepGap
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    have hsuff : ∀ (r : ℕ) (hr : r < 4),
        (patSepGap k)[4 * (k + 1) + r]'(by omega) =
          ([some false, some true, some false, some false] : PartialStr)[r]'hr := by
      intro r hr
      unfold patSepGap
      have hlen1 : ([some false, some true, some false, some false] ++
          List.replicate (4 * k) (none : Option Bool)).length = 4 * (k + 1) := by simp; omega
      rw [List.getElem_append_right (by omega)]
      congr 1
      simp; omega
    by_cases hdm : d % (blockMod n : ℤ) = 0
    · -- When `d % m = 0`, position `4*(k+1) + 2` has `patSepGap = some false`, while `tauMod` sets `true`.
      refine substClause_tauMod_forbidPattern_none n (patSepGap k) d (4 * (k + 1) + 2) (by omega)
        false (hsuff 2 (by omega)) ?_
      apply tauMod_mod4_two_ne n ((4 * (k + 1) + 2 : ℕ) + d)
      · have hdiv : (4 : ℤ) ∣ (blockMod n : ℤ) := ⟨(n + 1 : ℤ), by unfold blockMod; push_cast; ring⟩
        have hd4 : d % 4 = 0 := by
          have := Int.emod_emod_of_dvd d hdiv
          rw [hdm] at this
          omega
        omega
      · have hmod : (((4 * (k + 1) + 2 : ℕ) : ℤ) + d) % (blockMod n : ℤ) =
            (4 * (k + 1) + 2 : ℕ) := by
          rw [Int.add_emod, hdm, add_zero, Int.emod_emod]
          apply Int.emod_eq_of_lt (by omega)
          unfold blockMod; omega
        rw [hmod]
        omega
    · -- When `d % m != 0`, the prefix `0100` already fails `tauMod` (same as `sepClause`).
      by_cases hd4 : d % 4 = 0
      · refine substClause_tauMod_forbidPattern_none n (patSepGap k) d 2 (by omega)
          false (hpref 2 (by omega)) ?_
        apply tauMod_mod4_two_ne n (2 + d) (by omega)
        intro h2
        have h4 : 4 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
        exact hdm (emod_add_two_eq_two_imp_zero h4 h2)
      · exact substClause_tauMod_prefix01_off4 n (patSepGap k) d (by omega) (by omega)
          (hpref 0 (by omega)) (hpref 1 (by omega)) hd4

/-- Negative control (`1`-hole `01_1` fails `tauMod`): the 1-hole partial string `01_1` is NOT
satisfied to constant true under `tauMod n` at shift `0` (in fact at `d = 4` it reduces to a
single variable literal `~x_0`, not `none`!). -/
theorem one_hole_pattern_fails_tau_control (n : ℕ) (hn : 1 ≤ n) :
    substClause (tauMod n) (shiftClause 4 (forbidPattern [some false, some true, none, some true])) ≠
      none := by
  rw [ne_eq, substClause_eq_none_iff]
  rintro ⟨l, hl, hτ⟩
  rw [shiftClause, mem_mapClause] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  obtain ⟨j, hj, b, hp, rfl⟩ := mem_forbidPattern.mp hl₀
  have hj4 : j < 4 := hj
  interval_cases j
  · simp at hp; subst hp
    dsimp only at hτ
    have h0 : tauMod n (((0 : ℕ) : ℤ) + 4) = Sum.inr false := tauMod_mod4_zero n _ (by omega)
    rw [h0] at hτ; cases hτ
  · simp at hp; subst hp
    dsimp only at hτ
    have h1 : tauMod n (((1 : ℕ) : ℤ) + 4) = Sum.inr true := tauMod_mod4_one n _ (by omega)
    rw [h1] at hτ; cases hτ
  · simp at hp
  · simp at hp; subst hp
    -- At index `3 + 4 = 7`, `tauMod n 7 = Sum.inl 0` (free variable `x_0`), NOT `Sum.inr`!
    unfold tauMod tauSubst at hτ
    have h7 : (modM (blockMod n) (blockMod_pos n) (((3 : ℕ) : ℤ) + 4)).val = 7 := by
      have hval := modM_val_int (blockMod n) (blockMod_pos n) (((3 : ℕ) : ℤ) + 4)
      have h8 : 8 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
      have hmod : (((3 : ℕ) : ℤ) + 4) % (blockMod n : ℤ) = 7 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
    simp only [h7, Nat.reduceMod, OfNat.ofNat_ne_zero, ↓reduceDIte, Nat.reduceEqDiff] at hτ
    cases hτ

/-- Action of `tauMod n` on shifted clauses of `H_n(phi)`:
- off-phase (`d % blockMod n != 0`): reduces to `none` (constant true);
- on-phase (`d % blockMod n = 0`): reduces to exact `some C`. -/
theorem substClause_tauMod_hn_cases (n : ℕ) (C : SClause (Fin n)) (d : ℤ) :
    (d % (blockMod n : ℤ) ≠ 0 →
      substClause (tauMod n) (shiftClause d (sepClause ∪ encodeDataClause n C)) = none) ∧
    (d % (blockMod n : ℤ) = 0 →
      substClause (tauMod n) (shiftClause d (sepClause ∪ encodeDataClause n C)) = some C) := by
  constructor
  · intro hne
    have hsep := substClause_tauMod_sep_off n d hne
    obtain ⟨l, hl, hτ⟩ := (substClause_eq_none_iff _ _).mp hsep
    rw [substClause_eq_none_iff]
    exact ⟨l, by rw [shiftClause_union]; exact Finset.mem_union_left _ hl, hτ⟩
  · intro hzero
    rw [substClause_eq_some_iff]
    have hsep_vals : ∀ l ∈ shiftClause d sepClause, ∃ b, tauMod n l.var = Sum.inr b ∧ b ≠ l.pol := by
      intro l hl
      rw [shiftClause, mem_mapClause] at hl
      obtain ⟨l₀, hl₀, rfl⟩ := hl
      rw [sepClause_eq] at hl₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl₀
      have h4 : 4 ≤ (blockMod n : ℤ) := by unfold blockMod; omega
      have hd4 : d % 4 = 0 := by
        have hdiv : (4 : ℤ) ∣ (blockMod n : ℤ) := ⟨(n + 1 : ℤ), by unfold blockMod; push_cast; ring⟩
        have := Int.emod_emod_of_dvd d hdiv
        rw [hzero] at this; omega
      rcases hl₀ with rfl | rfl | rfl | rfl
      · exact ⟨false, tauMod_mod4_zero n (0 + d) (by omega), by simp⟩
      · exact ⟨true, tauMod_mod4_one n (1 + d) (by omega), by simp⟩
      · refine ⟨false, tauMod_modM_two n (2 + d) ?_, by simp⟩
        rw [Int.add_emod, hzero, add_zero, Int.emod_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      · refine ⟨false, tauMod_modM_three n (3 + d) ?_, by simp⟩
        rw [Int.add_emod, hzero, add_zero, Int.emod_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
    have hdata_val : ∀ i : Fin n, tauMod n (4 * (i.val : ℤ) + 7 + d) = Sum.inl i := by
      intro i
      unfold tauMod tauSubst
      have hlt : 4 * i.val + 7 < blockMod n := by unfold blockMod; have := i.isLt; omega
      have hval := modM_val_int (blockMod n) (blockMod_pos n) (4 * (i.val : ℤ) + 7 + d)
      have hmod : (4 * (i.val : ℤ) + 7 + d) % (blockMod n : ℤ) = (4 * i.val + 7 : ℕ) := by
        rw [Int.add_emod, hzero, add_zero, Int.emod_emod]
        have hcast : 4 * (i.val : ℤ) + 7 = ((4 * i.val + 7 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hv : (modM (blockMod n) (blockMod_pos n) (4 * (i.val : ℤ) + 7 + d)).val = 4 * i.val + 7 := by
        omega
      have hmod4 : (4 * i.val + 7) % 4 = 3 := by omega
      have hne3 : 4 * i.val + 7 ≠ 3 := by omega
      simp only [hv, hmod4, OfNat.ofNat_ne_zero, ↓reduceDIte, Nat.reduceEqDiff, hne3]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    refine ⟨?_, ?_⟩
    · intro l hl hbad
      rw [shiftClause_union] at hl
      rcases Finset.mem_union.mp hl with h1 | h2
      · obtain ⟨b, hb, hne⟩ := hsep_vals l h1
        rw [hb] at hbad
        exact hne (Sum.inr.inj hbad)
      · rw [shiftClause, encodeDataClause, mapClause_comp, mem_mapClause] at h2
        obtain ⟨l₀, _, rfl⟩ := h2
        have hd := hdata_val l₀.var
        dsimp only [Function.comp_apply] at hbad
        rw [hd] at hbad
        cases hbad
    · intro l'
      constructor
      · intro hl'
        refine ⟨⟨4 * (l'.var.val : ℤ) + 7 + d, l'.pol⟩, ?_, hdata_val l'.var, rfl⟩
        rw [shiftClause_union]
        apply Finset.mem_union_right
        rw [shiftClause, encodeDataClause, mapClause_comp, mem_mapClause]
        exact ⟨l', hl', rfl⟩
      · rintro ⟨l, hl, hτ, hpol⟩
        rw [shiftClause_union] at hl
        rcases Finset.mem_union.mp hl with h1 | h2
        · obtain ⟨b, hb, _⟩ := hsep_vals l h1
          rw [hb] at hτ
          cases hτ
        · rw [shiftClause, encodeDataClause, mapClause_comp, mem_mapClause] at h2
          obtain ⟨l₀, hl₀, rfl⟩ := h2
          have hd := hdata_val l₀.var
          dsimp only [Function.comp_apply] at hτ
          rw [hd] at hτ
          have hveq : l₀.var = l'.var := Sum.inl.inj hτ
          have hleq : l₀ = l' := by cases l₀; cases l'; simp_all
          exact hleq ▸ hl₀

/-- **Cyclic-Shift Elimination (`mod m`):** every `ShiftResProof` of a shift-closed formula `F`
of size `s` transforms into a weakening-free `WResProof` over `Fin m` of `{ C[modM] | C in F }`
of size at most `m * s`. -/
theorem shiftResProof_elim_shifts_modM (m : ℕ) (hm : 0 < m)
    {F : Set (SClause ℤ)} (hclosed : IsShiftClosed F) (π : ShiftResProof F) :
    ∃ π' : WResProof { D : SClause (Fin m) | ∃ C ∈ F, D = mapClause (modM m hm) C },
      NoWeakening π'.steps ∧ π'.size ≤ m * π.size := by
  classical
  let F_mod : Set (SClause (Fin m)) := { D | ∃ C ∈ F, D = mapClause (modM m hm) C }
  have hbuild : ∀ t (ht : t ≤ π.steps.length),
      ∃ out : List (WResStep (Fin m)),
        out.length ≤ t * m ∧
        NoWeakening out ∧
        (∀ p (hp : p < out.length), WResStepValid F_mod out p hp) ∧
        (∀ k (hk : k < t) (r : Fin m),
          ∃ (idx : ℕ) (hidx : idx < out.length),
            (out[idx]'hidx).clause ⊆
              cyclicShift m hm r (mapClause (modM m hm) (π.steps[k]'(Nat.lt_of_lt_of_le hk ht)).clause)) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h),
          fun p hp => False.elim (Nat.not_lt_zero p hp),
          fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
    | succ t ih =>
        intro ht
        obtain ⟨out₀, hlen₀, hnw₀, hval₀, hinv₀⟩ := ih (Nat.le_of_succ_le ht)
        have ht_lt : t < π.steps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
        let C := (π.steps[t]'ht_lt).clause
        -- Inner loop over `u <= m` processing cyclic shifts `r = 0, ..., u - 1` of step `t`.
        have hinner : ∀ u (hu : u ≤ m),
            ∃ out : List (WResStep (Fin m)),
              out.length ≤ out₀.length + u ∧
              NoWeakening out ∧
              (∀ p (hp : p < out.length), WResStepValid F_mod out p hp) ∧
              (∀ k (hk : k < t) (r : Fin m),
                ∃ (idx : ℕ) (hidx : idx < out.length),
                  (out[idx]'hidx).clause ⊆
                    cyclicShift m hm r
                      (mapClause (modM m hm) (π.steps[k]'(Nat.lt_trans hk ht_lt)).clause)) ∧
              (∀ r : Fin m, r.val < u →
                ∃ (idx : ℕ) (hidx : idx < out.length),
                  (out[idx]'hidx).clause ⊆ cyclicShift m hm r (mapClause (modM m hm) C)) := by
          intro u
          induction u with
          | zero =>
              intro _
              exact ⟨out₀, by omega, hnw₀, hval₀, hinv₀, fun r hr => False.elim (Nat.not_lt_zero _ hr)⟩
          | succ u ihu =>
              intro hu
              obtain ⟨out, hlen, hnw, hval, hinv_old, hinv_cur⟩ := ihu (Nat.le_of_succ_le hu)
              let r₀ : Fin m := ⟨u, Nat.lt_of_lt_of_le (Nat.lt_succ_self u) hu⟩
              have hstep := π.valid t ht_lt
              unfold ShiftResStepValid at hstep
              -- Helper to extend `out` by 0 steps given an existing `idx` for `r0`.
              have extend_zero :
                  (∃ (idx : ℕ) (hidx : idx < out.length),
                    (out[idx]'hidx).clause ⊆ cyclicShift m hm r₀ (mapClause (modM m hm) C)) →
                  ∃ out' : List (WResStep (Fin m)),
                    out'.length ≤ out₀.length + (u + 1) ∧
                    NoWeakening out' ∧
                    (∀ p (hp : p < out'.length), WResStepValid F_mod out' p hp) ∧
                    (∀ k (hk : k < t) (r : Fin m),
                      ∃ (idx : ℕ) (hidx : idx < out'.length),
                        (out'[idx]'hidx).clause ⊆
                          cyclicShift m hm r
                            (mapClause (modM m hm) (π.steps[k]'(Nat.lt_trans hk ht_lt)).clause)) ∧
                    (∀ r : Fin m, r.val < u + 1 →
                      ∃ (idx : ℕ) (hidx : idx < out'.length),
                        (out'[idx]'hidx).clause ⊆ cyclicShift m hm r (mapClause (modM m hm) C)) := by
                rintro ⟨idx, hidx, hsub⟩
                refine ⟨out, by omega, hnw, hval, hinv_old, fun r hr => ?_⟩
                by_cases hru : r.val < u
                · exact hinv_cur r hru
                · have hreq : r = r₀ := Fin.ext (by dsimp [r₀]; omega)
                  subst hreq
                  exact ⟨idx, hidx, hsub⟩
              cases hst : π.steps[t]'ht_lt with
              | axiom_ A =>
                  rw [hst] at hstep
                  let D := cyclicShift m hm r₀ (mapClause (modM m hm) A)
                  have hDmem : D ∈ F_mod := by
                    refine ⟨shiftClause (r₀.val : ℤ) A, hclosed A hstep (r₀.val : ℤ), ?_⟩
                    rw [mapClause_modM_shiftClause]
                    have hr_mod : modM m hm (r₀.val : ℤ) = r₀ := by
                      apply Fin.ext
                      have hval := modM_val_int m hm (r₀.val : ℤ)
                      have hlt : (r₀.val : ℤ) < (m : ℤ) := by exact_mod_cast r₀.isLt
                      rw [Int.emod_eq_of_lt (by omega) hlt] at hval
                      omega
                    rw [hr_mod]
                  let out' := out ++ [.axiom_ D]
                  refine ⟨out', by simp [out']; omega, ?_, ?_, ?_, ?_⟩
                  · intro s hs
                    rcases List.mem_append.mp hs with h1 | h2
                    · exact hnw s h1
                    · rw [List.mem_singleton.mp h2]; trivial
                  · intro p hp
                    by_cases hp0 : p < out.length
                    · exact wResStepValid_append_left hp0 (hval p hp0)
                    · have hpeq : p = out.length := by simp [out'] at hp; omega
                      subst hpeq; unfold WResStepValid; simp [out', hDmem]
                  · intro k hk r
                    obtain ⟨idx, hidx, hsub⟩ := hinv_old k hk r
                    refine ⟨idx, Nat.lt_trans hidx (by simp [out']), ?_⟩
                    simpa [out', List.getElem_append_left hidx] using hsub
                  · intro r hr
                    by_cases hru : r.val < u
                    · obtain ⟨idx, hidx, hsub⟩ := hinv_cur r hru
                      refine ⟨idx, Nat.lt_trans hidx (by simp [out']), ?_⟩
                      simpa [out', List.getElem_append_left hidx] using hsub
                    · have hreq : r = r₀ := Fin.ext (by dsimp [r₀]; omega)
                      subst hreq
                      refine ⟨out.length, by simp [out'], ?_⟩
                      simp [out', WResStep.clause, D, C, hst, ShiftResStep.clause]
              | weaken i A =>
                  rw [hst] at hstep
                  obtain ⟨hi, hsubA⟩ := hstep
                  obtain ⟨idx, hidx, hsub⟩ := hinv_old i hi r₀
                  apply extend_zero
                  refine ⟨idx, hidx, hsub.trans ?_⟩
                  have hCA : C = A := by simp [C, hst, ShiftResStep.clause]
                  rw [hCA]
                  exact mapClause_mono _ (mapClause_mono _ hsubA)
              | shift i d A =>
                  rw [hst] at hstep
                  obtain ⟨hi, hAeq⟩ := hstep
                  let r' := cycAdd m hm (modM m hm d) r₀
                  obtain ⟨idx, hidx, hsub⟩ := hinv_old i hi r'
                  apply extend_zero
                  refine ⟨idx, hidx, ?_⟩
                  have hCA : C = A := by simp [C, hst, ShiftResStep.clause]
                  rw [hCA, hAeq, mapClause_modM_shiftClause, cyclicShift_cyclicShift]
                  exact hsub
              | resolve i j v A =>
                  rw [hst] at hstep
                  obtain ⟨hi, hj, _, _, hAeq⟩ := hstep
                  have hCA : C = A := by simp [C, hst, ShiftResStep.clause]
                  obtain ⟨idx₁, hidx₁, hsub₁⟩ := hinv_old i hi r₀
                  obtain ⟨idx₂, hidx₂, hsub₂⟩ := hinv_old j hj r₀
                  let E₁ := (out[idx₁]'hidx₁).clause
                  let E₂ := (out[idx₂]'hidx₂).clause
                  let w := cycAdd m hm (modM m hm v) r₀
                  have hi_sub : ∀ l' ∈ E₁, l' ≠ ⟨w, true⟩ →
                      l' ∈ cyclicShift m hm r₀ (mapClause (modM m hm) C) := by
                    intro l' hl' hne
                    have hm1 := hsub₁ hl'
                    unfold cyclicShift at hm1 ⊢
                    rw [mapClause_comp, mem_mapClause] at hm1 ⊢
                    obtain ⟨l, hl, rfl⟩ := hm1
                    refine ⟨l, ?_, rfl⟩
                    rw [hCA, hAeq]
                    apply Finset.mem_union_left
                    refine Finset.mem_erase.mpr ⟨?_, hl⟩
                    intro heq
                    subst heq
                    exact hne rfl
                  have hj_sub : ∀ l' ∈ E₂, l' ≠ ⟨w, false⟩ →
                      l' ∈ cyclicShift m hm r₀ (mapClause (modM m hm) C) := by
                    intro l' hl' hne
                    have hm2 := hsub₂ hl'
                    unfold cyclicShift at hm2 ⊢
                    rw [mapClause_comp, mem_mapClause] at hm2 ⊢
                    obtain ⟨l, hl, rfl⟩ := hm2
                    refine ⟨l, ?_, rfl⟩
                    rw [hCA, hAeq]
                    apply Finset.mem_union_right
                    refine Finset.mem_erase.mpr ⟨?_, hl⟩
                    intro heq
                    subst heq
                    exact hne rfl
                  by_cases hm₁ : (⟨w, true⟩ : SLit (Fin m)) ∈ E₁
                  · by_cases hm₂ : (⟨w, false⟩ : SLit (Fin m)) ∈ E₂
                    · let R := (E₁.erase ⟨w, true⟩) ∪ (E₂.erase ⟨w, false⟩)
                      have hRsub : R ⊆ cyclicShift m hm r₀ (mapClause (modM m hm) C) := by
                        intro l' hl'
                        rcases Finset.mem_union.mp hl' with ha | hb
                        · exact hi_sub l' (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
                        · exact hj_sub l' (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
                      let out' := out ++ [.resolve idx₁ idx₂ w R]
                      refine ⟨out', by simp [out']; omega, ?_, ?_, ?_, ?_⟩
                      · intro s hs
                        rcases List.mem_append.mp hs with h1 | h2
                        · exact hnw s h1
                        · rw [List.mem_singleton.mp h2]; trivial
                      · intro p hp
                        by_cases hp0 : p < out.length
                        · exact wResStepValid_append_left hp0 (hval p hp0)
                        · have hpeq : p = out.length := by simp [out'] at hp; omega
                          subst hpeq
                          unfold WResStepValid
                          simp only [out', List.getElem_append_right (le_refl _), Nat.sub_self,
                            List.getElem_cons_zero]
                          refine ⟨hidx₁, hidx₂, ?_, ?_, ?_⟩
                          · simpa [List.getElem_append_left hidx₁] using hm₁
                          · simpa [List.getElem_append_left hidx₂] using hm₂
                          · simp [List.getElem_append_left hidx₁,
                              List.getElem_append_left hidx₂, R, E₁, E₂]
                      · intro k hk r
                        obtain ⟨idx, hidx, hsub⟩ := hinv_old k hk r
                        refine ⟨idx, Nat.lt_trans hidx (by simp [out']), ?_⟩
                        simpa [out', List.getElem_append_left hidx] using hsub
                      · intro r hr
                        by_cases hru : r.val < u
                        · obtain ⟨idx, hidx, hsub⟩ := hinv_cur r hru
                          refine ⟨idx, Nat.lt_trans hidx (by simp [out']), ?_⟩
                          simpa [out', List.getElem_append_left hidx] using hsub
                        · have hreq : r = r₀ := Fin.ext (by dsimp [r₀]; omega)
                          subst hreq
                          refine ⟨out.length, by simp [out'], ?_⟩
                          simpa [out', WResStep.clause] using hRsub
                    · apply extend_zero
                      refine ⟨idx₂, hidx₂, fun l' hl' => hj_sub l' hl' (fun h => hm₂ (h ▸ hl'))⟩
                  · apply extend_zero
                    refine ⟨idx₁, hidx₁, fun l' hl' => hi_sub l' hl' (fun h => hm₁ (h ▸ hl'))⟩
        obtain ⟨out, hlen, hnw, hval, hinv_old, hinv_cur⟩ := hinner m (Nat.le_refl m)
        refine ⟨out, ?_, hnw, hval, fun k hk r => ?_⟩
        · have : (t + 1) * m = t * m + m := by ring
          omega
        · by_cases hkt : k < t
          · exact hinv_old k hkt r
          · have hkeq : k = t := by omega
            subst hkeq
            exact hinv_cur r r.isLt
  obtain ⟨out, hlen, hnw, hval, hinv⟩ := hbuild π.steps.length (Nat.le_refl _)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  obtain ⟨idx, hidx, hsub⟩ := hinv (π.steps.length - 1) (Nat.sub_lt hpos (by omega)) ⟨0, hm⟩
  have hlast_eq : (π.steps[π.steps.length - 1]'(Nat.sub_lt hpos (by omega))).clause = ∅ := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.refutes
  rw [hlast_eq, mapClause_empty, cyclicShift_zero] at hsub
  have hEeq : (out[idx]'hidx).clause = ∅ := Finset.subset_empty.mp hsub
  let out' := out.take (idx + 1)
  have hout'_len : out'.length = idx + 1 := List.length_take_of_le (by omega)
  have hout'_ne : out' ≠ [] := by intro h; simp [h] at hout'_len
  have hout'_nw : NoWeakening out' := fun s hs => hnw s (List.mem_of_mem_take hs)
  have hout'_val : ∀ k (hk : k < out'.length), WResStepValid F_mod out' k hk :=
    fun k hk => wResStepValid_take hval (idx + 1) k hk
  have hout'_ref : (out'.getLast hout'_ne).clause = ∅ := by
    rw [List.getLast_eq_getElem hout'_ne]
    have hidx' : out'.length - 1 = idx := by omega
    simp only [out', List.getElem_take]
    convert hEeq
  exact ⟨⟨⟨out', hout'_ne, hout'_val⟩, hout'_ref⟩, hout'_nw, by
    change out'.length ≤ m * π.steps.length
    have hmul : π.steps.length * m = m * π.steps.length := mul_comm _ _
    omega⟩

/-- **IOO21 Theorem 16 (`S_Res(phi_n) <= 4*(n+1) * S_{Shift-Res}(Shifts(W_n /\ H_n))`):**
every `Shift-Resolution` refutation of `phiShiftCNF n phi` of size `s` yields a weakening-free
classical DAG Resolution refutation of `phi` of size at most `4 * (n + 1) * s`. -/
theorem ioo21_theorem16_shift_res_lb (n : ℕ) (φ : Finset (SClause (Fin n)))
    (π : ShiftResProof (phiShiftCNF n φ)) :
    ∃ π' : WResProof (↑φ : Set (SClause (Fin n))),
      NoWeakening π'.steps ∧ π'.size ≤ 4 * (n + 1) * π.size := by
  have hclosed : IsShiftClosed (phiShiftCNF n φ) := isShiftClosed_shifts _
  obtain ⟨π_mod, _, hsz_mod⟩ :=
    shiftResProof_elim_shifts_modM (blockMod n) (blockMod_pos n) hclosed π
  obtain ⟨π_tau, hnw_tau, hsz_tau⟩ := wResProof_subst_subclause (tauSubst n) π_mod
  have hsubF : substFormula (tauSubst n)
      { D : SClause (Fin (blockMod n)) |
        ∃ C ∈ phiShiftCNF n φ, D = mapClause (modM (blockMod n) (blockMod_pos n)) C } ⊆
      (↑φ : Set (SClause (Fin n))) := by
    rintro E ⟨D, ⟨A, hA, rfl⟩, hDE, _⟩
    have hcomp : substClause (tauMod n) A = some E := by
      have hc := substExtClause_comp (tauSubst n) (fun i => Sum.inl (modM (blockMod n) (blockMod_pos n) i)) A
      rw [substClause_inl] at hc
      dsimp only [substExtClause] at hc
      have hsub_eq : Subst.comp (tauSubst n) (fun i => Sum.inl (modM (blockMod n) (blockMod_pos n) i)) =
          tauMod n := rfl
      rw [hsub_eq] at hc
      exact hc.symm.trans hDE
    obtain ⟨B, hB, d, rfl⟩ := hA
    have hBmem : B ∈ wnClauses n ∪ hnClauses n φ := hB
    rcases Finset.mem_union.mp hBmem with hW | hH
    · rw [substClause_tauMod_wn_none n hW d] at hcomp
      cases hcomp
    · obtain ⟨C, hCφ, rfl⟩ := Finset.mem_image.mp hH
      by_cases hdm : d % (blockMod n : ℤ) = 0
      · rw [(substClause_tauMod_hn_cases n C d).2 hdm] at hcomp
        have hCE : C = E := Option.some.inj hcomp
        exact hCE ▸ hCφ
      · rw [(substClause_tauMod_hn_cases n C d).1 hdm] at hcomp
        cases hcomp
  let π' : WResProof (↑φ : Set (SClause (Fin n))) :=
    ⟨⟨π_tau.steps, π_tau.nonempty,
      fun k hk => wResStepValid_mono hsubF hk (π_tau.valid k hk)⟩, π_tau.refutes⟩
  refine ⟨π', hnw_tau, ?_⟩
  change π_tau.size ≤ 4 * (n + 1) * π.size
  exact hsz_tau.trans hsz_mod

/-- Unsatisfiability transfer for Section 4.1: if `phi` is unsatisfiable, then `phiShiftCNF n phi`
is unsatisfiable (and conversely, any satisfying assignment of `phi` extends periodically to
satisfy `phiShiftCNF n phi`). -/
theorem phiShiftCNF_sat_of_sat (n : ℕ) (φ : Finset (SClause (Fin n)))
    (a : Fin n → Bool) (hsat : ∀ C ∈ φ, C.eval a) :
    FormulaSat (phiShiftCNF n φ) := by
  let aZ : ℤ → Bool := fun i =>
    match tauMod n i with
    | Sum.inl k => a k
    | Sum.inr b => b
  refine ⟨aZ, ?_⟩
  rintro _ ⟨B, hB, d, rfl⟩
  have heval_none : ∀ (C : SClause ℤ), substClause (tauMod n) C = none → C.eval aZ := by
    intro C hnone
    obtain ⟨l, hl, hτ⟩ := (substClause_eq_none_iff _ _).mp hnone
    exact ⟨l, hl, by simp [SLit.eval, aZ, hτ]⟩
  have hBmem : B ∈ wnClauses n ∪ hnClauses n φ := hB
  rcases Finset.mem_union.mp hBmem with hW | hH
  · exact heval_none _ (substClause_tauMod_wn_none n hW d)
  · obtain ⟨C, hCφ, rfl⟩ := Finset.mem_image.mp hH
    by_cases hdm : d % (blockMod n : ℤ) = 0
    · have hsome := (substClause_tauMod_hn_cases n C d).2 hdm
      have hsome' := (substClause_eq_some_iff _ _ _).mp hsome
      obtain ⟨l', hl', hev⟩ := hsat C hCφ
      obtain ⟨l, hl, hτ, hpol⟩ := (hsome'.2 l').mp hl'
      refine ⟨l, hl, ?_⟩
      simp only [SLit.eval, aZ, hτ]
      simpa [SLit.eval, hpol] using hev
    · exact heval_none _ ((substClause_tauMod_hn_cases n C d).1 hdm)

/-! ## Section 4: Repaired `Step_k^n` Counter-Increment Formulas (`[IOO21-E1, E2]`) -/

/-- Big-endian `n`-bit binary value `sum_{j < n} (if x j then 2^(n - 1 - j) else 0)`. -/
def binVal (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ j : Fin n, if x j then 2 ^ (n - 1 - j.val) else 0

/-- Low-`t`-bit suffix value of `x : Fin n -> Bool` (`t <= n`). -/
def suffixVal (n t : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ j : Fin n, if n - t ≤ j.val then (if x j then 2 ^ (n - 1 - j.val) else 0) else 0

/-- `suffixVal n 0 x = 0`. -/
@[simp]
theorem suffixVal_zero (n : ℕ) (x : Fin n → Bool) : suffixVal n 0 x = 0 := by
  unfold suffixVal
  apply Finset.sum_eq_zero
  intro j _
  have := j.isLt
  have : ¬ (n - 0 ≤ j.val) := by omega
  simp

/-- `suffixVal n n x = binVal n x`. -/
theorem suffixVal_full (n : ℕ) (x : Fin n → Bool) : suffixVal n n x = binVal n x := by
  unfold suffixVal binVal
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- One-bit recurrence for `suffixVal`: adding bit `n - 1 - t` (`t < n`) adds `2^t` when `x` is
true at that position. -/
theorem suffixVal_succ (n t : ℕ) (ht : t < n) (x : Fin n → Bool) :
    suffixVal n (t + 1) x =
      suffixVal n t x + if x ⟨n - 1 - t, by omega⟩ then 2 ^ t else 0 := by
  unfold suffixVal
  let j₀ : Fin n := ⟨n - 1 - t, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have h1 : (if n - (t + 1) ≤ j₀.val then if x j₀ then 2 ^ (n - 1 - j₀.val) else 0 else 0) =
      if x j₀ then 2 ^ t else 0 := by
    have hle : n - (t + 1) ≤ j₀.val := by dsimp [j₀]; omega
    have hexp : n - 1 - j₀.val = t := by dsimp [j₀]; omega
    simp [hle, hexp]
  have h2 : (if n - t ≤ j₀.val then if x j₀ then 2 ^ (n - 1 - j₀.val) else 0 else 0) = 0 := by
    have hgt : ¬ (n - t ≤ j₀.val) := by dsimp [j₀]; omega
    simp [hgt]
  have hrest :
      (∑ j ∈ Finset.univ.erase j₀,
        if n - (t + 1) ≤ j.val then if x j then 2 ^ (n - 1 - j.val) else 0 else 0) =
      ∑ j ∈ Finset.univ.erase j₀,
        if n - t ≤ j.val then if x j then 2 ^ (n - 1 - j.val) else 0 else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j.val ≠ n - 1 - t := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hiff : (n - (t + 1) ≤ j.val) ↔ (n - t ≤ j.val) := by omega
    simp [hiff]
  rw [h1, h2, zero_add, hrest, add_comm]

/-- `suffixVal n t x < 2 ^ t` for all `t <= n`. -/
theorem suffixVal_lt_two_pow (n t : ℕ) (ht : t ≤ n) (x : Fin n → Bool) :
    suffixVal n t x < 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [suffixVal_succ n t (by omega) x, Nat.pow_succ]
      have hlt := ih (by omega)
      cases x ⟨n - 1 - t, by omega⟩ <;> simp <;> omega

/-- Every `n`-bit binary value satisfies `binVal n x < 2 ^ n`. -/
theorem binVal_lt_two_pow (n : ℕ) (x : Fin n → Bool) : binVal n x < 2 ^ n := by
  rw [← suffixVal_full]
  exact suffixVal_lt_two_pow n n (le_refl n) x

/-- `binVal n` is injective on `Fin n -> Bool`. -/
theorem binVal_inj (n : ℕ) {x y : Fin n → Bool} (h : binVal n x = binVal n y) : x = y := by
  have hsuf : ∀ t (ht : t ≤ n), suffixVal n t x = suffixVal n t y →
      ∀ j : Fin n, n - t ≤ j.val → x j = y j := by
    intro t
    induction t with
    | zero => intro _ _ j hj; omega
    | succ t ih =>
        intro ht heq j hj
        rw [suffixVal_succ n t (by omega) x, suffixVal_succ n t (by omega) y] at heq
        have hlt_x := suffixVal_lt_two_pow n t (by omega) x
        have hlt_y := suffixVal_lt_two_pow n t (by omega) y
        have hbit : x ⟨n - 1 - t, by omega⟩ = y ⟨n - 1 - t, by omega⟩ := by
          cases hx : x ⟨n - 1 - t, by omega⟩ <;> cases hy : y ⟨n - 1 - t, by omega⟩ <;>
            simp [hx, hy] at heq ⊢ <;> omega
        have hsuf_eq : suffixVal n t x = suffixVal n t y := by
          rw [hbit] at heq; omega
        by_cases hj0 : j.val = n - 1 - t
        · have : j = ⟨n - 1 - t, by omega⟩ := Fin.ext hj0
          rw [this]; exact hbit
        · exact ih (by omega) hsuf_eq j (by omega)
  funext j
  exact hsuf n (le_refl n) (by rwa [suffixVal_full, suffixVal_full]) j (by omega)

/-- The 2 binary clauses encoding `u = v` (`~u \/ v` and `u \/ ~v`). -/
def eqClauses {α : Type} [DecidableEq α] (u v : α) : Finset (SClause α) :=
  {{⟨u, false⟩, ⟨v, true⟩}, {⟨u, true⟩, ⟨v, false⟩}}

/-- The 2 binary clauses encoding `u != v` (`u \/ v` and `~u \/ ~v`). -/
def neClauses {α : Type} [DecidableEq α] (u v : α) : Finset (SClause α) :=
  {{⟨u, true⟩, ⟨v, true⟩}, {⟨u, false⟩, ⟨v, false⟩}}

/-- The 8 clauses encoding Conditions 3, 4, and 5 of `Step_k^n` between bit `j` (`(u, v)`) and its
higher neighbor `j - 1` (`(u', v')`):
- Cond 3: `(u = v) -> (u' = v')`
- Cond 4: `(u < v) -> (u' = v')` (i.e. `u = 0, v = 1 -> u' = v'`)
- Cond 5: `(u > v) -> (u' != v')` (i.e. `u = 1, v = 0 -> u' != v'`). -/
def carryStepClauses {α : Type} [DecidableEq α] (u v u' v' : α) : Finset (SClause α) :=
  { {⟨u, true⟩, ⟨v, true⟩, ⟨u', false⟩, ⟨v', true⟩},
    {⟨u, true⟩, ⟨v, true⟩, ⟨u', true⟩, ⟨v', false⟩},
    {⟨u, false⟩, ⟨v, false⟩, ⟨u', false⟩, ⟨v', true⟩},
    {⟨u, false⟩, ⟨v, false⟩, ⟨u', true⟩, ⟨v', false⟩},
    {⟨u, true⟩, ⟨v, false⟩, ⟨u', false⟩, ⟨v', true⟩},
    {⟨u, true⟩, ⟨v, false⟩, ⟨u', true⟩, ⟨v', false⟩},
    {⟨u, false⟩, ⟨v, true⟩, ⟨u', true⟩, ⟨v', true⟩},
    {⟨u, false⟩, ⟨v, true⟩, ⟨u', false⟩, ⟨v', false⟩} }

/-- Semantic characterization of `eqClauses`. -/
theorem eqClauses_eval_iff {α : Type} [DecidableEq α] (u v : α) (a : α → Bool) :
    (∀ C ∈ eqClauses u v, C.eval a) ↔ a u = a v := by
  simp only [eqClauses, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    SClause.eval, SLit.eval, exists_eq_or_imp, exists_eq_left]
  cases a u <;> cases a v <;> simp

/-- Semantic characterization of `neClauses`. -/
theorem neClauses_eval_iff {α : Type} [DecidableEq α] (u v : α) (a : α → Bool) :
    (∀ C ∈ neClauses u v, C.eval a) ↔ a u ≠ a v := by
  simp only [neClauses, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    SClause.eval, SLit.eval, exists_eq_or_imp, exists_eq_left]
  cases a u <;> cases a v <;> simp

/-- Semantic characterization of `carryStepClauses`: `(u' != v') <-> (u = true /\ v = false)`. -/
theorem carryStepClauses_eval_iff {α : Type} [DecidableEq α] (u v u' v' : α) (a : α → Bool) :
    (∀ C ∈ carryStepClauses u v u' v', C.eval a) ↔
      (a u' ≠ a v' ↔ a u = true ∧ a v = false) := by
  simp only [carryStepClauses, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    SClause.eval, SLit.eval, exists_eq_or_imp, exists_eq_left]
  cases a u <;> cases a v <;> cases a u' <;> cases a v' <;> simp

/-- **Repaired `Step_k^n(x; y)` CNF formula (`[IOO21-E1, E2]`):**
for `k < n` and variable tuples `x, y : Fin n -> alpha`:
- Cond 1 (`n - k <= j < n`): `x j = y j`;
- Cond 2 (`j = n - 1 - k`): `x j != y j`;
- Conds 3-5 (`1 <= j <= n - 1 - k`, repairing the printed `i <= n - k - 1` bound in `[IOO21-E2]`):
  `carryStepClauses (x j) (y j) (x (j - 1)) (y (j - 1))`. -/
def stepClauses {α : Type} [DecidableEq α] (n k : ℕ) (hk : k < n)
    (x y : Fin n → α) : Finset (SClause α) :=
  ((Finset.univ.filter fun j : Fin n => n - k ≤ j.val).biUnion fun j => eqClauses (x j) (y j)) ∪
  neClauses (x ⟨n - 1 - k, by omega⟩) (y ⟨n - 1 - k, by omega⟩) ∪
  ((Finset.univ.filter fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ n - 1 - k).biUnion fun j =>
    carryStepClauses (x j) (y j) (x ⟨j.val - 1, by omega⟩) (y ⟨j.val - 1, by omega⟩))

/-- Cardinality bound on `stepClauses`: at most `8 * n` clauses. -/
theorem stepClauses_card_le {α : Type} [DecidableEq α] (n k : ℕ) (hk : k < n)
    (x y : Fin n → α) : (stepClauses n k hk x y).card ≤ 8 * n := by
  unfold stepClauses
  have h1 : ((Finset.univ.filter fun j : Fin n => n - k ≤ j.val).biUnion
      fun j => eqClauses (x j) (y j)).card ≤ 2 * k := by
    calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val),
              (eqClauses (x j) (y j)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n => n - k ≤ j.val), 2 :=
            Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = (Finset.univ.filter (fun j : Fin n => n - k ≤ j.val)).card * 2 := by simp
      _ ≤ k * 2 := by
            apply Nat.mul_le_mul_right
            have hbij : (Finset.univ.filter (fun j : Fin n => n - k ≤ j.val)).card ≤
                (Finset.range k).card := by
              refine Finset.card_le_card_of_injOn (fun j => j.val - (n - k)) ?_ ?_
              · intro j hj
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                simp only [Finset.coe_range, Set.mem_Iio]; have := j.isLt; omega
              · intro a ha b hb hab
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                dsimp only at hab
                exact Fin.ext (by omega)
            simpa using hbij
      _ = 2 * k := mul_comm k 2
  have h2 : (neClauses (x ⟨n - 1 - k, by omega⟩) (y ⟨n - 1 - k, by omega⟩)).card ≤ 2 :=
    Finset.card_le_two
  have h3 : ((Finset.univ.filter fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ n - 1 - k).biUnion fun j =>
      carryStepClauses (x j) (y j) (x ⟨j.val - 1, by omega⟩) (y ⟨j.val - 1, by omega⟩)).card ≤
      8 * (n - 1 - k) := by
    calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ n - 1 - k),
              (carryStepClauses (x j) (y j) (x ⟨j.val - 1, by omega⟩)
                (y ⟨j.val - 1, by omega⟩)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ n - 1 - k), 8 := by
            refine Finset.sum_le_sum fun _ _ => ?_
            unfold carryStepClauses
            repeat (refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
            exact (Finset.card_singleton _).le
      _ = (Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ n - 1 - k)).card * 8 := by simp
      _ ≤ (n - 1 - k) * 8 := by
            apply Nat.mul_le_mul_right
            have hbij : (Finset.univ.filter (fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ n - 1 - k)).card ≤
                (Finset.range (n - 1 - k)).card := by
              refine Finset.card_le_card_of_injOn (fun j => j.val - 1) ?_ ?_
              · intro j hj
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                simp only [Finset.coe_range, Set.mem_Iio]; omega
              · intro a ha b hb hab
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                dsimp only at hab
                exact Fin.ext (by omega)
            simpa using hbij
      _ = 8 * (n - 1 - k) := mul_comm _ _
  have hu1 := Finset.card_union_le
    ((Finset.univ.filter fun j : Fin n => n - k ≤ j.val).biUnion fun j => eqClauses (x j) (y j))
    (neClauses (x ⟨n - 1 - k, by omega⟩) (y ⟨n - 1 - k, by omega⟩))
  have hu2 := Finset.card_union_le
    (((Finset.univ.filter fun j : Fin n => n - k ≤ j.val).biUnion fun j => eqClauses (x j) (y j)) ∪
      neClauses (x ⟨n - 1 - k, by omega⟩) (y ⟨n - 1 - k, by omega⟩))
    ((Finset.univ.filter fun j : Fin n => 1 ≤ j.val ∧ j.val ≤ n - 1 - k).biUnion fun j =>
      carryStepClauses (x j) (y j) (x ⟨j.val - 1, by omega⟩) (y ⟨j.val - 1, by omega⟩))
  omega

/-- Structural satisfaction equivalence for `stepClauses n k hk x y`. -/
theorem stepClauses_eval_struct_iff {α : Type} [DecidableEq α] (n k : ℕ) (hk : k < n)
    (x y : Fin n → α) (a : α → Bool) :
    (∀ C ∈ stepClauses n k hk x y, C.eval a) ↔
      (∀ j : Fin n, n - k ≤ j.val → a (x j) = a (y j)) ∧
      a (x ⟨n - 1 - k, by omega⟩) ≠ a (y ⟨n - 1 - k, by omega⟩) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ n - 1 - k →
        (a (x ⟨j.val - 1, by omega⟩) ≠ a (y ⟨j.val - 1, by omega⟩) ↔
          a (x j) = true ∧ a (y j) = false)) := by
  unfold stepClauses
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact (eqClauses_eval_iff _ _ a).mp fun C hC => hall C (Or.inl (Or.inl ⟨j, hj, hC⟩))
    · exact (neClauses_eval_iff _ _ a).mp fun C hC => hall C (Or.inl (Or.inr hC))
    · intro j hj1 hj2
      exact (carryStepClauses_eval_iff _ _ _ _ a).mp fun C hC =>
        hall C (Or.inr ⟨j, ⟨hj1, hj2⟩, hC⟩)
  · rintro ⟨h1, h2, h3⟩ C hC
    rcases hC with (⟨j, hj, hmem⟩ | hmem) | ⟨j, ⟨hj1, hj2⟩, hmem⟩
    · exact (eqClauses_eval_iff _ _ a).mpr (h1 j hj) C hmem
    · exact (neClauses_eval_iff _ _ a).mpr h2 C hmem
    · exact (carryStepClauses_eval_iff _ _ _ _ a).mpr (h3 j hj1 hj2) C hmem

/-- **Exact Semantic Characterization of Repaired `Step_k^n` (`[IOO21-E1, E2]`):**
`stepClauses n k hk x y` is satisfied by `a` iff `binVal (a o y) = (binVal (a o x) + 2^k) mod 2^n`
(resolving `[IOO21-E1]`'s prose direction and `[IOO21-E2]`'s `i <= n - k` index bound). -/
theorem stepClauses_eval_iff {α : Type} [DecidableEq α] (n k : ℕ) (hk : k < n)
    (x y : Fin n → α) (a : α → Bool) :
    (∀ C ∈ stepClauses n k hk x y, C.eval a) ↔
      binVal n (a ∘ y) = (binVal n (a ∘ x) + 2 ^ k) % 2 ^ n := by
  rw [stepClauses_eval_struct_iff]
  let bx : Fin n → Bool := a ∘ x
  let by_ : Fin n → Bool := a ∘ y
  -- Forward direction: structural conditions imply `binVal by_ = (binVal bx + 2^k) mod 2^n`.
  have hfwd : ∀ (u v : Fin n → Bool),
      (∀ j : Fin n, n - k ≤ j.val → u j = v j) →
      u ⟨n - 1 - k, by omega⟩ ≠ v ⟨n - 1 - k, by omega⟩ →
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ n - 1 - k →
        (u ⟨j.val - 1, by omega⟩ ≠ v ⟨j.val - 1, by omega⟩ ↔ u j = true ∧ v j = false)) →
      binVal n v = (binVal n u + 2 ^ k) % 2 ^ n := by
    intro u v h1 h2 h3
    have hlow : suffixVal n k v = suffixVal n k u := by
      unfold suffixVal
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : n - k ≤ j.val
      · simp [hj, h1 j hj]
      · simp [hj]
    have hinv : ∀ t (ht1 : k + 1 ≤ t) (ht2 : t ≤ n),
        suffixVal n t v +
            (if u ⟨n - t, by omega⟩ = true ∧ v ⟨n - t, by omega⟩ = false then 2 ^ t else 0) =
          suffixVal n t u + 2 ^ k := by
      intro t ht1
      induction t with
      | zero => omega
      | succ t ih =>
          intro ht2
          by_cases hbase : t = k
          · subst hbase
            rw [suffixVal_succ n t (by omega) v, suffixVal_succ n t (by omega) u, hlow,
              Nat.pow_succ]
            have hidx : (⟨n - (t + 1), by omega⟩ : Fin n) = ⟨n - 1 - t, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]
            cases hu : u ⟨n - 1 - t, by omega⟩ <;> cases hv : v ⟨n - 1 - t, by omega⟩
            · exact absurd (hu.trans hv.symm) h2
            · simp
            · simp; omega
            · exact absurd (hu.trans hv.symm) h2
          · have hprev := ih (by omega) (by omega)
            rw [suffixVal_succ n t (by omega) v, suffixVal_succ n t (by omega) u, Nat.pow_succ]
            let j : Fin n := ⟨n - t, by omega⟩
            have hj1 : 1 ≤ j.val := by dsimp [j]; omega
            have hj2 : j.val ≤ n - 1 - k := by dsimp [j]; omega
            have hcarry := h3 j hj1 hj2
            have hidx1 : (⟨n - (t + 1), by omega⟩ : Fin n) = ⟨n - 1 - t, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hidx2 : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨n - 1 - t, by omega⟩ :=
              Fin.ext (by dsimp only [j]; omega)
            rw [hidx1]
            rw [hidx2] at hcarry
            by_cases hc : u j = true ∧ v j = false
            · simp only [j] at hc
              split_ifs at hprev with h'
              · have hne : u ⟨n - 1 - t, by omega⟩ ≠ v ⟨n - 1 - t, by omega⟩ := hcarry.mpr hc
                cases hu : u ⟨n - 1 - t, by omega⟩ <;> cases hv : v ⟨n - 1 - t, by omega⟩
                · exact absurd (hu.trans hv.symm) hne
                · simp; omega
                · simp; omega
                · exact absurd (hu.trans hv.symm) hne
              · exact absurd hc h'
            · simp only [j] at hc
              split_ifs at hprev with h'
              · exact absurd h' hc
              · rw [add_zero] at hprev
                have heq : u ⟨n - 1 - t, by omega⟩ = v ⟨n - 1 - t, by omega⟩ := by
                  by_contra hne; exact hc (hcarry.mp hne)
                cases hu : u ⟨n - 1 - t, by omega⟩ <;> cases hv : v ⟨n - 1 - t, by omega⟩
                · simp; omega
                · exact absurd (hu.symm.trans heq |>.trans hv) (by decide)
                · exact absurd (hu.symm.trans heq |>.trans hv) (by decide)
                · simp; omega
    have hfull := hinv n (by omega) (le_refl n)
    rw [suffixVal_full, suffixVal_full] at hfull
    have hlt := binVal_lt_two_pow n v
    by_cases hc : u ⟨n - n, by omega⟩ = true ∧ v ⟨n - n, by omega⟩ = false
    · rw [show (if u ⟨n - n, by omega⟩ = true ∧ v ⟨n - n, by omega⟩ = false then 2 ^ n else 0) =
          2 ^ n by split_ifs; rfl] at hfull
      rw [← hfull, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · rw [show (if u ⟨n - n, by omega⟩ = true ∧ v ⟨n - n, by omega⟩ = false then 2 ^ n else 0) =
          0 by split_ifs; rfl, add_zero] at hfull
      rw [← hfull, Nat.mod_eq_of_lt hlt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact hfwd bx by_ h1 h2 h3
  · intro heq
    -- Construct the unique `v : Fin n -> Bool` obtained by adding `2^k` to `bx` with carry chain:
    -- bit `j` flips iff `j <= n - 1 - k` and all bits in `(j, n - 1 - k]` of `bx` are `true`.
    let v : Fin n → Bool := fun j =>
      if j.val ≤ n - 1 - k ∧ ∀ r : Fin n, j.val < r.val → r.val ≤ n - 1 - k → bx r = true
      then !bx j else bx j
    have hv1 : ∀ j : Fin n, n - k ≤ j.val → bx j = v j := by
      intro j hj; dsimp only [v]; have : ¬ (j.val ≤ n - 1 - k) := by omega
      simp [this]
    have hv2 : bx ⟨n - 1 - k, by omega⟩ ≠ v ⟨n - 1 - k, by omega⟩ := by
      dsimp only [v]
      have hall : ∀ r : Fin n, n - 1 - k < r.val → r.val ≤ n - 1 - k → bx r = true := by
        intro r h1 h2; omega
      split_ifs with h'
      · cases bx ⟨n - 1 - k, by omega⟩ <;> simp
      · exact absurd ⟨le_refl _, hall⟩ h'
    have hv3 : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ n - 1 - k →
        (bx ⟨j.val - 1, by omega⟩ ≠ v ⟨j.val - 1, by omega⟩ ↔ bx j = true ∧ v j = false) := by
      intro j hj1 hj2
      dsimp only [v]
      have hflip_prev : (bx ⟨j.val - 1, by omega⟩ ≠
          if j.val - 1 ≤ n - 1 - k ∧
            ∀ r : Fin n, j.val - 1 < r.val → r.val ≤ n - 1 - k → bx r = true
          then !bx ⟨j.val - 1, by omega⟩ else bx ⟨j.val - 1, by omega⟩) ↔
          (∀ r : Fin n, j.val - 1 < r.val → r.val ≤ n - 1 - k → bx r = true) := by
        split_ifs with h'
        · refine ⟨fun _ => h'.2, fun _ => ?_⟩
          cases bx ⟨j.val - 1, by omega⟩ <;> simp
        · exact ⟨fun hne => absurd rfl hne, fun hall => absurd ⟨by omega, hall⟩ h'⟩
      rw [hflip_prev]
      constructor
      · intro hall
        have hxj : bx j = true := hall j (by omega) hj2
        have hall' : ∀ r : Fin n, j.val < r.val → r.val ≤ n - 1 - k → bx r = true :=
          fun r hr1 hr2 => hall r (by omega) hr2
        refine ⟨hxj, ?_⟩
        split_ifs with h'
        · rw [hxj]; rfl
        · exact absurd ⟨hj2, hall'⟩ h'
      · rintro ⟨hxj, hvj⟩ r hr1 hr2
        by_cases hrj : r.val = j.val
        · exact (Fin.ext hrj : r = j) ▸ hxj
        · by_contra hrf
          split_ifs at hvj with h'
          · exact hrf (h'.2 r (by omega) hr2)
          · rw [hxj] at hvj; exact Bool.noConfusion hvj
    have hv_val : binVal n v = (binVal n bx + 2 ^ k) % 2 ^ n := hfwd bx v hv1 hv2 hv3
    have hby_eq : by_ = v := binVal_inj n (heq.trans hv_val.symm)
    have hy_eq : ∀ j : Fin n, a (y j) = v j := fun j => congrFun hby_eq j
    exact ⟨fun j hj => by rw [hy_eq]; exact hv1 j hj,
      by rw [hy_eq]; exact hv2,
      fun j hj1 hj2 => by rw [hy_eq, hy_eq]; exact hv3 j hj1 hj2⟩

/-- Literally printed (buggy) `Step_k^n` from TR20-067 pp. 16-17, omitting `j = n - 1 - k`
(1-based `i = n - k`) from Conditions 3-5. -/
def stepClausesPrintedBuggy {α : Type} [DecidableEq α] (n k : ℕ) (hk : k < n)
    (x y : Fin n → α) : Finset (SClause α) :=
  ((Finset.univ.filter fun j : Fin n => n - k ≤ j.val).biUnion fun j => eqClauses (x j) (y j)) ∪
  neClauses (x ⟨n - 1 - k, by omega⟩) (y ⟨n - 1 - k, by omega⟩) ∪
  ((Finset.univ.filter fun j : Fin n => 1 ≤ j.val ∧ j.val < n - 1 - k).biUnion fun j =>
    carryStepClauses (x j) (y j) (x ⟨j.val - 1, by omega⟩) (y ⟨j.val - 1, by omega⟩))

/-- **`[IOO21-E2]` Negative Control Counterexample:** on `n = 3, k = 0`, the pair
`x = 000, y = 011` (`0 + 1 != 3`) satisfies every clause of the literally printed
`stepClausesPrintedBuggy 3 0`, whereas it falsifies the repaired `stepClauses 3 0`! -/
theorem stepClauses_printed_buggy_counterexample :
    let x : Fin 3 → Fin 6 := fun j => ⟨j.val, by omega⟩
    let y : Fin 3 → Fin 6 := fun j => ⟨j.val + 3, by omega⟩
    let a : Fin 6 → Bool := fun v => v.val = 4 ∨ v.val = 5
    (∀ C ∈ stepClausesPrintedBuggy 3 0 (by omega) x y, C.eval a) ∧
    ¬ (∀ C ∈ stepClauses 3 0 (by omega) x y, C.eval a) ∧
    binVal 3 (a ∘ x) = 0 ∧ binVal 3 (a ∘ y) = 3 := by
  decide

end PNP.IOO21ShiftResPrelimCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Post43CanonicalSystemCore
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Post (1943) Normal Form Reduction and Turing Machine Universality Core

This module proves the two central reduction theorems of Emil L. Post,
*Formal Reductions of the General Combinatorial Decision Problem*, American Journal of
Mathematics 65(2):197–215 (1943), `doi:10.2307/2371809`:

1. **Flagship Theorem 1 — Post's 1943 Normal Form Theorem (`post43_semiThue_to_normal_equiv`):**
   Every Semi-Thue string rewriting system compiles constructively into a Post Normal System
   (`semiThueToNormal`) generating the exact same language. First `eliminateEmptyLHS` removes
   empty left-hand sides via a left boundary marker; then `nonemptySemiThueToNormal` applies
   Post's primed-alphabet cyclic rotation (`a P ⊢ P a'`, `a' P ⊢ P a`, `u P ⊢ P v'`), preserving
   an exact two-block unprimed/primed cyclic invariant so no cyclic shift ever leaks into the
   unprimed terminal alphabet.
2. **Turing Machine → Semi-Thue → Post Normal Universality (`post43_normal_iff_re`):**
   We define concrete finite-state deterministic single-tape Turing machines (`FinTM`), compile
   every `FinTM` constructively into a reverse-simulating Semi-Thue system (`tmToSemiThue`) and
   hence into a Post Normal System (`tmToNormal`), and prove that every `REPred` language over a
   finite alphabet is accepted by a `FinTM` (`re_to_finTM`) by composing Mathlib's
   `PartrecToTM2` → `TM2to1` → `TM1to0` pipeline with a finite-state left-growing input-encoding
   preprocessor. Together these yield Post's Universality Theorem (`IsPostNormalLang L ↔ REPred L`).
-/

namespace PNP.Post43

open Encodable Denumerable Relation StateTransition Turing

/-! ## Section 1: Flagship Theorem 1 — Post's 1943 `SemiThue → PostNormal` Cyclic Rotation -/

/-- Predicate asserting that every rule of a Semi-Thue system has a non-empty left-hand side. -/
def SemiThueSys.NonemptyLHS {α : Type} (S : SemiThueSys α) : Prop :=
  ∀ r ∈ S.rules, r.lhs ≠ []

/-- Constructive elimination of empty-LHS Semi-Thue rules using `none : Option α` as a left
boundary marker and `some a` for original symbols. -/
noncomputable def eliminateEmptyLHS {α : Type} [Fintype α] [DecidableEq α] (S : SemiThueSys α) :
    SemiThueSys (Option α) :=
  let allSyms : List α := Finset.univ.toList
  let nonemptyRules : List (SemiThueRule (Option α)) :=
    (S.rules.filter (fun r => !r.lhs.isEmpty)).map fun r =>
      { lhs := r.lhs.map some, rhs := r.rhs.map some }
  let emptyStartRules : List (SemiThueRule (Option α)) :=
    (S.rules.filter (fun r => r.lhs.isEmpty)).map fun r =>
      { lhs := [none], rhs := none :: r.rhs.map some }
  let emptyAfterRules : List (SemiThueRule (Option α)) :=
    (S.rules.filter (fun r => r.lhs.isEmpty)).flatMap fun r =>
      allSyms.map fun a =>
        { lhs := [some a], rhs := some a :: r.rhs.map some }
  let stripRule : SemiThueRule (Option α) := { lhs := [none], rhs := [] }
  { terminals := S.terminals.image some
    axioms := S.axioms.map fun w => none :: w.map some
    rules := nonemptyRules ++ emptyStartRules ++ emptyAfterRules ++ [stripRule] }

/-- Every rule of `eliminateEmptyLHS S` has a non-empty left-hand side. -/
theorem eliminateEmptyLHS_nonemptyLHS {α : Type} [Fintype α] [DecidableEq α] (S : SemiThueSys α) :
    (eliminateEmptyLHS S).NonemptyLHS := by
  intro r hr
  simp only [eliminateEmptyLHS, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    List.mem_singleton, Finset.mem_toList, Finset.mem_univ, true_and] at hr
  rcases hr with (((⟨r₀, ⟨_, hne⟩, rfl⟩ | ⟨r₀, _, rfl⟩) | ⟨r₀, _, a, rfl⟩) | rfl)
  · intro he
    have hnil : r₀.lhs = [] := List.map_eq_nil_iff.mp he
    simp [hnil] at hne
  · simp
  · simp
  · simp

private theorem map_some_inj {α : Type} {u v : List α} (h : u.map some = v.map some) : u = v :=
  List.map_injective_iff.mpr (Option.some_injective α) h

private theorem none_not_mem_map_some {α : Type} (w : List α) : (none : Option α) ∉ w.map some := by
  intro hm
  rcases List.mem_map.mp hm with ⟨_, _, h⟩
  cases h

private theorem list_map_some_append_split {α : Type} {u v : List α} {x y : List (Option α)}
    (heq : u.map some = x ++ v.map some ++ y) :
    ∃ x' y' : List α, x = x'.map some ∧ y = y'.map some ∧ u = x' ++ v ++ y' := by
  have lift : ∀ l : List (Option α), (∀ s ∈ l, ∃ a, s = some a) → ∃ l' : List α, l = l'.map some := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons hd tl ih =>
      intro hall
      obtain ⟨a, rfl⟩ := hall hd List.mem_cons_self
      obtain ⟨tl', rfl⟩ := ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
      exact ⟨a :: tl', rfl⟩
  have hx : ∀ s ∈ x, ∃ a, s = some a := by
    intro s hs
    have hm : s ∈ u.map some := by rw [heq]; exact List.mem_append_left _ (List.mem_append_left _ hs)
    rcases List.mem_map.mp hm with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have hy : ∀ s ∈ y, ∃ a, s = some a := by
    intro s hs
    have hm : s ∈ u.map some := by rw [heq]; exact List.mem_append_right _ hs
    rcases List.mem_map.mp hm with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  obtain ⟨x', rfl⟩ := lift x hx
  obtain ⟨y', rfl⟩ := lift y hy
  refine ⟨x', y', rfl, rfl, map_some_inj ?_⟩
  simpa [List.map_append, List.append_assoc] using heq

/-- Two-state soundness invariant for `eliminateEmptyLHS S`. -/
private inductive ElimEmptyInv {α : Type} (S : SemiThueSys α) : List (Option α) → Prop where
  | marked (w : List α) (hw : SemiThueDerives S w) : ElimEmptyInv S (none :: w.map some)
  | unmarked (w : List α) (hw : SemiThueDerives S w) : ElimEmptyInv S (w.map some)

private theorem eliminateEmptyLHS_step_inv {α : Type} [Fintype α] [DecidableEq α]
    (S : SemiThueSys α) {W₁ W₂ : List (Option α)}
    (hinv : ElimEmptyInv S W₁) (hstep : SemiThueStep (eliminateEmptyLHS S) W₁ W₂) :
    ElimEmptyInv S W₂ := by
  rcases hstep with ⟨r, hr, x, y, hW₁, rfl⟩
  simp only [eliminateEmptyLHS, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    List.mem_singleton, Finset.mem_toList, Finset.mem_univ, true_and] at hr
  rcases hr with (((⟨r₀, ⟨hr₀, hne⟩, rfl⟩ | ⟨r₀, ⟨hr₀, hemp⟩, rfl⟩) |
      ⟨r₀, ⟨hr₀, hemp⟩, a, rfl⟩) | rfl)
  · have hne' : r₀.lhs ≠ [] := by
      intro he; simp [he] at hne
    cases hinv with
    | marked w hw =>
      cases x with
      | nil =>
        cases hlu : r₀.lhs with
        | nil => exact False.elim (hne' hlu)
        | cons hd tl => simp [hlu] at hW₁
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hW₁
        obtain ⟨rfl, htl⟩ := hW₁
        obtain ⟨x', y', rfl, rfl, rfl⟩ := list_map_some_append_split htl
        have hstepS : SemiThueDerives S (x' ++ r₀.rhs ++ y') :=
          SemiThueDerives.step hw ⟨r₀, hr₀, x', y', rfl, rfl⟩
        simpa [List.map_append, List.append_assoc] using ElimEmptyInv.marked _ hstepS
    | unmarked w hw =>
      obtain ⟨x', y', rfl, rfl, rfl⟩ := list_map_some_append_split hW₁
      have hstepS : SemiThueDerives S (x' ++ r₀.rhs ++ y') :=
        SemiThueDerives.step hw ⟨r₀, hr₀, x', y', rfl, rfl⟩
      simpa [List.map_append, List.append_assoc] using ElimEmptyInv.unmarked _ hstepS
  · have hnil : r₀.lhs = [] := List.isEmpty_iff.mp hemp
    cases hinv with
    | marked w hw =>
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
        rw [← hW₁]
        have hstepS : SemiThueDerives S (r₀.rhs ++ w) :=
          SemiThueDerives.step hw ⟨r₀, hr₀, [], w, by simp [hnil], by simp⟩
        simpa [List.map_append, List.append_assoc] using ElimEmptyInv.marked _ hstepS
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hW₁
        have hm : (none : Option α) ∈ w.map some := by rw [hW₁.2]; simp
        exact False.elim (none_not_mem_map_some w hm)
    | unmarked w hw =>
      have hm : (none : Option α) ∈ w.map some := by rw [hW₁]; simp
      exact False.elim (none_not_mem_map_some w hm)
  · have hnil : r₀.lhs = [] := List.isEmpty_iff.mp hemp
    cases hinv with
    | marked w hw =>
      cases x with
      | nil => simp at hW₁
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hW₁
        obtain ⟨rfl, htl⟩ := hW₁
        obtain ⟨x', y', rfl, rfl, rfl⟩ :=
          list_map_some_append_split (v := [a]) (by simpa using htl)
        have hstepS : SemiThueDerives S ((x' ++ [a]) ++ r₀.rhs ++ y') :=
          SemiThueDerives.step hw ⟨r₀, hr₀, x' ++ [a], y', by simp [hnil, List.append_assoc], rfl⟩
        simpa [List.map_append, List.append_assoc] using ElimEmptyInv.marked _ hstepS
    | unmarked w hw =>
      obtain ⟨x', y', rfl, rfl, rfl⟩ :=
        list_map_some_append_split (v := [a]) (by simpa using hW₁)
      have hstepS : SemiThueDerives S ((x' ++ [a]) ++ r₀.rhs ++ y') :=
        SemiThueDerives.step hw ⟨r₀, hr₀, x' ++ [a], y', by simp [hnil, List.append_assoc], rfl⟩
      simpa [List.map_append, List.append_assoc] using ElimEmptyInv.unmarked _ hstepS
  · cases hinv with
    | marked w hw =>
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
        rw [← hW₁]
        simpa using ElimEmptyInv.unmarked w hw
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hW₁
        have hm : (none : Option α) ∈ w.map some := by rw [hW₁.2]; simp
        exact False.elim (none_not_mem_map_some w hm)
    | unmarked w hw =>
      have hm : (none : Option α) ∈ w.map some := by rw [hW₁]; simp
      exact False.elim (none_not_mem_map_some w hm)

/-- Eliminating empty-LHS Semi-Thue rules preserves derivability on all words `w.map some`. -/
theorem eliminateEmptyLHS_derives_iff {α : Type} [Fintype α] [DecidableEq α]
    (S : SemiThueSys α) (w : List α) :
    SemiThueDerives (eliminateEmptyLHS S) (w.map some) ↔ SemiThueDerives S w := by
  constructor
  · intro h
    have hinv : ∀ W, SemiThueDerives (eliminateEmptyLHS S) W → ElimEmptyInv S W := by
      intro W hW
      induction hW with
      | axiom_mem hax =>
        rcases List.mem_map.mp hax with ⟨w₀, hw₀, rfl⟩
        exact ElimEmptyInv.marked w₀ (SemiThueDerives.axiom_mem hw₀)
      | step _ hstep ih =>
        exact eliminateEmptyLHS_step_inv S ih hstep
    have hf := hinv (w.map some) h
    generalize hW : w.map some = W at hf
    cases hf with
    | unmarked w' hw' =>
      cases map_some_inj hW
      exact hw'
    | marked w' _ =>
      have hm : (none : Option α) ∈ w.map some := by rw [hW]; simp
      exact False.elim (none_not_mem_map_some w hm)
  · intro h
    have hmarked : SemiThueDerives (eliminateEmptyLHS S) (none :: w.map some) := by
      induction h with
      | axiom_mem hax =>
        exact SemiThueDerives.axiom_mem (List.mem_map_of_mem hax)
      | @step w₁ w₂ _ hstep ih =>
        rcases hstep with ⟨r, hr, x, y, rfl, rfl⟩
        by_cases hne : r.lhs = []
        · cases x using List.reverseRecOn with
          | nil =>
            refine SemiThueDerives.step ih
              ⟨{ lhs := [none], rhs := none :: r.rhs.map some }, ?_, [], y.map some, ?_, ?_⟩
            · simp only [eliminateEmptyLHS, List.mem_append, List.mem_map, List.mem_filter]
              exact Or.inl (Or.inl (Or.inr ⟨r, ⟨hr, by simp [hne]⟩, rfl⟩))
            · simp [hne]
            · simp [List.map_append]
          | append_singleton x' a =>
            refine SemiThueDerives.step ih
              ⟨{ lhs := [some a], rhs := some a :: r.rhs.map some }, ?_,
                none :: x'.map some, y.map some, ?_, ?_⟩
            · simp only [eliminateEmptyLHS, List.mem_append, List.mem_flatMap, List.mem_map,
                List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and]
              exact Or.inl (Or.inr ⟨r, ⟨hr, by simp [hne]⟩, a, rfl⟩)
            · simp [hne, List.map_append, List.append_assoc]
            · simp [List.map_append, List.append_assoc]
        · have hneB : (!r.lhs.isEmpty) = true := by
            cases hl : r.lhs with
            | nil => exact False.elim (hne hl)
            | cons _ _ => rfl
          refine SemiThueDerives.step ih
            ⟨{ lhs := r.lhs.map some, rhs := r.rhs.map some }, ?_,
              none :: x.map some, y.map some, ?_, ?_⟩
          · simp only [eliminateEmptyLHS, List.mem_append, List.mem_map, List.mem_filter]
            exact Or.inl (Or.inl (Or.inl ⟨r, ⟨hr, hneB⟩, rfl⟩))
          · simp [List.map_append, List.append_assoc]
          · simp [List.map_append, List.append_assoc]
    exact SemiThueDerives.step hmarked
      ⟨{ lhs := [none], rhs := [] }, by simp [eliminateEmptyLHS], [], w.map some, rfl, rfl⟩

/-- Post's (1943) two-copy alphabet for cyclic-rotation normal form reduction: every original symbol
`a : α` has an `unprimed a` and a `primed a` counterpart. -/
inductive PostPrimedSym (α : Type) where
  | unprimed (a : α)
  | primed (a : α)
  deriving DecidableEq

/-- `Fintype` instance for `PostPrimedSym α` whenever `α` is finite. -/
instance instFintypePostPrimedSym {α : Type} [Fintype α] : Fintype (PostPrimedSym α) :=
  Fintype.ofEquiv (α ⊕ α)
    { toFun := fun
        | .inl a => .unprimed a
        | .inr a => .primed a
      invFun := fun
        | .unprimed a => .inl a
        | .primed a => .inr a
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Post's (1943) primed cyclic-rotation compilation of a non-empty-LHS Semi-Thue system `S` into a
Post Normal System with rules `a P ⊢ P a'`, `a' P ⊢ P a`, and `u P ⊢ P v'`. -/
noncomputable def nonemptySemiThueToNormal {α : Type} [Fintype α] [DecidableEq α]
    (S : SemiThueSys α) : PostNormalSys (PostPrimedSym α) :=
  let allSyms : List α := Finset.univ.toList
  let primeRules : List (NormalRule (PostPrimedSym α)) :=
    allSyms.map fun a => { lhs := [.unprimed a], rhs := [.primed a] }
  let unprimeRules : List (NormalRule (PostPrimedSym α)) :=
    allSyms.map fun a => { lhs := [.primed a], rhs := [.unprimed a] }
  let simRules : List (NormalRule (PostPrimedSym α)) :=
    S.rules.map fun r => { lhs := r.lhs.map .unprimed, rhs := r.rhs.map .primed }
  { terminals := S.terminals.image .unprimed
    axioms := S.axioms.map (List.map .unprimed)
    rules := primeRules ++ unprimeRules ++ simRules }

private theorem map_unprimed_inj {α : Type} {u v : List α}
    (h : u.map PostPrimedSym.unprimed = v.map PostPrimedSym.unprimed) : u = v :=
  List.map_injective_iff.mpr (fun _ _ h' => PostPrimedSym.unprimed.inj h') h

private theorem prefix_unprimed_of_append {α : Type} {u y x : List α} {p : List (PostPrimedSym α)}
    (heq : y.map .unprimed ++ x.map .primed = u.map .unprimed ++ p) :
    ∃ y' : List α, y = u ++ y' ∧ p = y'.map .unprimed ++ x.map .primed := by
  induction u generalizing y with
  | nil => exact ⟨y, rfl, by simpa using heq.symm⟩
  | cons a u' ih =>
    cases y with
    | nil =>
      cases x with
      | nil => simp at heq
      | cons _ _ => simp at heq
    | cons b y₁ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
      cases PostPrimedSym.unprimed.inj heq.1
      obtain ⟨y', rfl, hp⟩ := ih heq.2
      exact ⟨y', rfl, hp⟩

/-- Two-phase cyclic soundness invariant for `nonemptySemiThueToNormal S`. -/
private inductive PrimedCycleInv {α : Type} (S : SemiThueSys α) :
    List (PostPrimedSym α) → Prop where
  | unprimedFirst (x y : List α) (h : SemiThueDerives S (x ++ y)) :
      PrimedCycleInv S (y.map .unprimed ++ x.map .primed)
  | primedFirst (x y : List α) (h : SemiThueDerives S (x ++ y)) :
      PrimedCycleInv S (y.map .primed ++ x.map .unprimed)

private theorem nonemptySemiThueToNormal_step_inv {α : Type} [Fintype α] [DecidableEq α]
    (S : SemiThueSys α) (hne : S.NonemptyLHS) {W₁ W₂ : List (PostPrimedSym α)}
    (hinv : PrimedCycleInv S W₁) (hstep : NormalStep (nonemptySemiThueToNormal S) W₁ W₂) :
    PrimedCycleInv S W₂ := by
  rcases hstep with ⟨r, hr, p, hW₁, rfl⟩
  simp only [nonemptySemiThueToNormal, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and] at hr
  rcases hr with ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨r₀, hr₀, rfl⟩)
  · cases hinv with
    | unprimedFirst x y hxy =>
      cases y with
      | nil =>
        cases x with
        | nil => simp at hW₁
        | cons _ _ => simp at hW₁
      | cons b y' =>
        simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at hW₁
        cases PostPrimedSym.unprimed.inj hW₁.1
        rw [← hW₁.2]
        simpa [List.map_append, List.append_assoc] using
          PrimedCycleInv.unprimedFirst (x ++ [a]) y' (by simpa [List.append_assoc] using hxy)
    | primedFirst x y hxy =>
      cases y with
      | nil =>
        cases x with
        | nil => simp at hW₁
        | cons b x' =>
          simp only [List.map_nil, List.nil_append, List.map_cons, List.singleton_append,
            List.cons.injEq] at hW₁
          cases PostPrimedSym.unprimed.inj hW₁.1
          rw [← hW₁.2]
          simpa using PrimedCycleInv.unprimedFirst [a] x' (by simpa using hxy)
      | cons _ _ => simp at hW₁
  · cases hinv with
    | primedFirst x y hxy =>
      cases y with
      | nil =>
        cases x with
        | nil => simp at hW₁
        | cons _ _ => simp at hW₁
      | cons b y' =>
        simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at hW₁
        cases PostPrimedSym.primed.inj hW₁.1
        rw [← hW₁.2]
        simpa [List.map_append, List.append_assoc] using
          PrimedCycleInv.primedFirst (x ++ [a]) y' (by simpa [List.append_assoc] using hxy)
    | unprimedFirst x y hxy =>
      cases y with
      | nil =>
        cases x with
        | nil => simp at hW₁
        | cons b x' =>
          simp only [List.map_nil, List.nil_append, List.map_cons, List.singleton_append,
            List.cons.injEq] at hW₁
          cases PostPrimedSym.primed.inj hW₁.1
          rw [← hW₁.2]
          simpa using PrimedCycleInv.primedFirst [a] x' (by simpa using hxy)
      | cons _ _ => simp at hW₁
  · have hne₀ : r₀.lhs ≠ [] := hne r₀ hr₀
    cases hinv with
    | unprimedFirst x y hxy =>
      obtain ⟨y', rfl, rfl⟩ := prefix_unprimed_of_append hW₁
      have hstepS : SemiThueDerives S ((x ++ r₀.rhs) ++ y') :=
        SemiThueDerives.step hxy ⟨r₀, hr₀, x, y', by simp [List.append_assoc], rfl⟩
      simpa [List.map_append, List.append_assoc] using
        PrimedCycleInv.unprimedFirst (x ++ r₀.rhs) y' hstepS
    | primedFirst x y hxy =>
      cases y with
      | nil =>
        simp only [List.map_nil, List.nil_append] at hW₁
        obtain ⟨x', rfl, hp⟩ := prefix_unprimed_of_append (x := []) (by simpa using hW₁)
        have hp' : p = x'.map .unprimed := by simpa using hp
        rw [hp']
        have hstepS : SemiThueDerives S (r₀.rhs ++ x') :=
          SemiThueDerives.step hxy ⟨r₀, hr₀, [], x', by simp, by simp⟩
        exact PrimedCycleInv.unprimedFirst r₀.rhs x' hstepS
      | cons b y' =>
        cases hl : r₀.lhs with
        | nil => exact False.elim (hne₀ hl)
        | cons c ls => simp [hl] at hW₁

private theorem rotate_unprimed_to_primed {α : Type} [Fintype α] [DecidableEq α]
    (S : SemiThueSys α) (x : List α) (rest : List (PostPrimedSym α)) :
    NormalReach (nonemptySemiThueToNormal S) (x.map .unprimed ++ rest) (rest ++ x.map .primed) := by
  induction x generalizing rest with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons a x' ih =>
    have hstep : NormalStep (nonemptySemiThueToNormal S)
        ((a :: x').map .unprimed ++ rest) (x'.map .unprimed ++ (rest ++ [.primed a])) := by
      refine ⟨{ lhs := [.unprimed a], rhs := [.primed a] }, ?_, x'.map .unprimed ++ rest, ?_, ?_⟩
      · simp [nonemptySemiThueToNormal]
      · simp
      · simp [List.append_assoc]
    refine Relation.ReflTransGen.head hstep ?_
    have hih := ih (rest ++ [.primed a])
    simp only [List.append_assoc, List.singleton_append] at hih
    exact hih

private theorem rotate_primed_to_unprimed {α : Type} [Fintype α] [DecidableEq α]
    (S : SemiThueSys α) (x : List α) (rest : List (PostPrimedSym α)) :
    NormalReach (nonemptySemiThueToNormal S) (x.map .primed ++ rest) (rest ++ x.map .unprimed) := by
  induction x generalizing rest with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons a x' ih =>
    have hstep : NormalStep (nonemptySemiThueToNormal S)
        ((a :: x').map .primed ++ rest) (x'.map .primed ++ (rest ++ [.unprimed a])) := by
      refine ⟨{ lhs := [.primed a], rhs := [.unprimed a] }, ?_, x'.map .primed ++ rest, ?_, ?_⟩
      · simp [nonemptySemiThueToNormal]
      · simp
      · simp [List.append_assoc]
    refine Relation.ReflTransGen.head hstep ?_
    have hih := ih (rest ++ [.unprimed a])
    simp only [List.append_assoc, List.singleton_append] at hih
    exact hih

/-- **Post's (1943) Primed Cyclic-Rotation Theorem (Non-Empty LHS):** For any Semi-Thue system `S`
whose rules have non-empty left-hand sides, `nonemptySemiThueToNormal S` derives `w.map unprimed`
if and only if `S` derives `w`. -/
theorem post43_nonempty_semiThue_to_normal_equiv {α : Type} [Fintype α] [DecidableEq α]
    (S : SemiThueSys α) (hne : S.NonemptyLHS) (w : List α) :
    NormalDerives (nonemptySemiThueToNormal S) (w.map .unprimed) ↔ SemiThueDerives S w := by
  constructor
  · intro h
    have hinv : ∀ W, NormalDerives (nonemptySemiThueToNormal S) W → PrimedCycleInv S W := by
      intro W hW
      induction hW with
      | axiom_mem hax =>
        rcases List.mem_map.mp hax with ⟨w₀, hw₀, rfl⟩
        simpa using PrimedCycleInv.unprimedFirst [] w₀ (by simpa using SemiThueDerives.axiom_mem hw₀)
      | step _ hstep ih =>
        exact nonemptySemiThueToNormal_step_inv S hne ih hstep
    have hf := hinv (w.map .unprimed) h
    generalize hW : w.map PostPrimedSym.unprimed = W at hf
    cases hf with
    | unprimedFirst x y hxy =>
      cases x with
      | nil =>
        have hw' : w = y := map_unprimed_inj (by simpa using hW)
        simpa [hw'] using hxy
      | cons a x' =>
        have hm : PostPrimedSym.primed a ∈ w.map PostPrimedSym.unprimed := by rw [hW]; simp
        rcases List.mem_map.mp hm with ⟨_, _, hc⟩
        cases hc
    | primedFirst x y hxy =>
      cases y with
      | nil =>
        have hw' : w = x := map_unprimed_inj (by simpa using hW)
        simpa [hw'] using hxy
      | cons a y' =>
        have hm : PostPrimedSym.primed a ∈ w.map PostPrimedSym.unprimed := by rw [hW]; simp
        rcases List.mem_map.mp hm with ⟨_, _, hc⟩
        cases hc
  · intro h
    induction h with
    | axiom_mem hax =>
      exact NormalDerives.axiom_mem (List.mem_map_of_mem hax)
    | @step w₁ w₂ _ hstep ih =>
      rcases hstep with ⟨r, hr, x, y, rfl, rfl⟩
      have h1 : NormalDerives (nonemptySemiThueToNormal S)
          ((r.lhs ++ y).map .unprimed ++ x.map .primed) :=
        normalDerives_of_reach (by simpa [List.map_append, List.append_assoc] using ih)
          (rotate_unprimed_to_primed S x ((r.lhs ++ y).map .unprimed))
      have h2 : NormalDerives (nonemptySemiThueToNormal S)
          (y.map .unprimed ++ (x ++ r.rhs).map .primed) :=
        NormalDerives.step h1
          ⟨{ lhs := r.lhs.map .unprimed, rhs := r.rhs.map .primed },
            by simp only [nonemptySemiThueToNormal, List.mem_append, List.mem_map]
               exact Or.inr ⟨r, hr, rfl⟩,
            y.map .unprimed ++ x.map .primed,
            by simp [List.map_append, List.append_assoc],
            by simp [List.map_append, List.append_assoc]⟩
      have h3 : NormalDerives (nonemptySemiThueToNormal S) ((x ++ r.rhs ++ y).map .primed) := by
        have hr3 := rotate_unprimed_to_primed S y ((x ++ r.rhs).map .primed)
        simpa [List.map_append, List.append_assoc] using normalDerives_of_reach h2 hr3
      have h4 := rotate_primed_to_unprimed S (x ++ r.rhs ++ y) []
      simpa using normalDerives_of_reach (by simpa using h3) h4

/-- Unconditional constructive compilation of an arbitrary Semi-Thue system `S` into an equivalent
Post Normal System over `PostPrimedSym (Option α)`. -/
noncomputable def semiThueToNormal {α : Type} [Fintype α] [DecidableEq α] (S : SemiThueSys α) :
    PostNormalSys (PostPrimedSym (Option α)) :=
  nonemptySemiThueToNormal (eliminateEmptyLHS S)

/-- **Flagship Theorem 1 (Post's 1943 Normal Form Theorem):** Every Semi-Thue system compiles
constructively into a Post Normal System (`semiThueToNormal`) generating the exact same language,
with no empty-LHS restriction. -/
theorem post43_semiThue_to_normal_equiv {α : Type} [Fintype α] [DecidableEq α]
    (S : SemiThueSys α) (w : List α) :
    NormalDerives (semiThueToNormal S) (w.map fun a => .unprimed (some a)) ↔
      SemiThueDerives S w := by
  have h1 := post43_nonempty_semiThue_to_normal_equiv (eliminateEmptyLHS S)
    (eliminateEmptyLHS_nonemptyLHS S) (w.map some)
  rw [List.map_map] at h1
  exact h1.trans (eliminateEmptyLHS_derives_iff S w)

/-- Every Semi-Thue language is a Post Normal language (`SemiThue ⊆ PostNormal`). -/
theorem isSemiThueLang_to_isPostNormalLang {Γ : Type} {L : Set (List Γ)}
    (h : IsSemiThueLang L) : IsPostNormalLang L := by
  rcases h with ⟨α, hfin, hdec, ι, S, hinj, heq⟩
  refine ⟨PostPrimedSym (Option α), inferInstance, inferInstance,
    fun a => .unprimed (some (ι a)), semiThueToNormal S, ?_, fun w => ?_⟩
  · intro a b hab
    exact hinj (Option.some.inj (PostPrimedSym.unprimed.inj hab))
  · rw [heq w, ← post43_semiThue_to_normal_equiv S (w.map ι), List.map_map]
    rfl

/-! ## Section 2: Concrete Single-Tape Turing Machines (`FinTM`) and `FinTM → SemiThue` -/

/-- A concrete finite-state deterministic single-tape Turing machine over input alphabet `Γ`,
using `Turing.TM0.Stmt` (move left, move right, or write symbol) and halting when `stepFn`
returns `none`. -/
structure FinTM (Γ : Type) where
  -- Finite internal control state type.
  State : Type
  stateFintype : Fintype State
  stateDecEq : DecidableEq State
  -- Finite tape alphabet with distinguished blank symbol.
  TapeSym : Type
  tapeFintype : Fintype TapeSym
  tapeDecEq : DecidableEq TapeSym
  blank : TapeSym
  -- Injective input-symbol embedding disjoint from `blank`.
  inSym : Γ → TapeSym
  inSym_injective : Function.Injective inSym
  inSym_ne_blank : ∀ a : Γ, inSym a ≠ blank
  -- Initial control state.
  initState : State
  -- Deterministic transition function (`none` denotes halting).
  stepFn : State → TapeSym → Option (State × TM0.Stmt TapeSym)

attribute [instance] FinTM.stateFintype FinTM.stateDecEq FinTM.tapeFintype FinTM.tapeDecEq

/-- Acceptance predicate for a concrete `FinTM`: starting from `initState` with `w.map inSym` on
the tape, the machine reaches a halting configuration in finitely many steps. -/
def FinTM.Accepts {Γ : Type} (M : FinTM Γ) (w : List Γ) : Prop :=
  letI : Inhabited M.State := ⟨M.initState⟩
  letI : Inhabited M.TapeSym := ⟨M.blank⟩
  (TM0.eval (M := M.stepFn) (w.map M.inSym)).Dom

/-- Language class predicate: `L : Set (List Γ)` is accepted by a concrete finite-state
deterministic single-tape Turing machine (`FinTM Γ`). -/
def IsTMLang {Γ : Type} (L : Set (List Γ)) : Prop :=
  ∃ M : FinTM Γ, ∀ w : List Γ, w ∈ L ↔ M.Accepts w

/-- Working alphabet for the reverse-simulating Semi-Thue compilation `tmToSemiThue M`. Combining
state and scanned symbol into `.head q a` keeps the tape head strictly disjoint from ordinary tape
cells `.sym s`. -/
inductive TMSimSym (Γ Q A : Type) where
  | term (a : Γ)
  | sym (s : A)
  | head (q : Q) (a : A)
  | genHead (q : Q) (a : A)
  | readyL (q : Q) (a : A)
  | genL
  | genR
  | leftEnd
  | rightEnd
  | scan
  deriving DecidableEq

/-- `Fintype` instance for `TMSimSym Γ Q A` whenever `Γ`, `Q`, and `A` are finite. -/
instance instFintypeTMSimSym {Γ Q A : Type} [Fintype Γ] [Fintype Q] [Fintype A] :
    Fintype (TMSimSym Γ Q A) :=
  Fintype.ofEquiv (Γ ⊕ A ⊕ (Q × A) ⊕ (Q × A) ⊕ (Q × A) ⊕ Fin 5)
    { toFun := fun
        | .inl a => .term a
        | .inr (.inl s) => .sym s
        | .inr (.inr (.inl (q, a))) => .head q a
        | .inr (.inr (.inr (.inl (q, a)))) => .genHead q a
        | .inr (.inr (.inr (.inr (.inl (q, a))))) => .readyL q a
        | .inr (.inr (.inr (.inr (.inr ⟨0, _⟩)))) => .genL
        | .inr (.inr (.inr (.inr (.inr ⟨1, _⟩)))) => .genR
        | .inr (.inr (.inr (.inr (.inr ⟨2, _⟩)))) => .leftEnd
        | .inr (.inr (.inr (.inr (.inr ⟨3, _⟩)))) => .rightEnd
        | .inr (.inr (.inr (.inr (.inr ⟨4, _⟩)))) => .scan
      invFun := fun
        | .term a => .inl a
        | .sym s => .inr (.inl s)
        | .head q a => .inr (.inr (.inl (q, a)))
        | .genHead q a => .inr (.inr (.inr (.inl (q, a))))
        | .readyL q a => .inr (.inr (.inr (.inr (.inl (q, a)))))
        | .genL => .inr (.inr (.inr (.inr (.inr ⟨0, by omega⟩))))
        | .genR => .inr (.inr (.inr (.inr (.inr ⟨1, by omega⟩))))
        | .leftEnd => .inr (.inr (.inr (.inr (.inr ⟨2, by omega⟩))))
        | .rightEnd => .inr (.inr (.inr (.inr (.inr ⟨3, by omega⟩))))
        | .scan => .inr (.inr (.inr (.inr (.inr ⟨4, by omega⟩))))
      left_inv := fun x => by
        rcases x with a | s | ⟨q, a⟩ | ⟨q, a⟩ | ⟨q, a⟩ | ⟨k, hk⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · match k, hk with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Constructive compilation of a finite-state Turing machine `M : FinTM Γ` into a Semi-Thue system
that guesses any halting configuration, runs `M` in reverse, and scans initial input tapes into
terminal words `w.map term`. -/
noncomputable def tmToSemiThue {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ) :
    SemiThueSys (TMSimSym Γ M.State M.TapeSym) :=
  let allIn : List Γ := Finset.univ.toList
  let allQ : List M.State := Finset.univ.toList
  let allA : List M.TapeSym := Finset.univ.toList
  let haltingAxioms : List (List (TMSimSym Γ M.State M.TapeSym)) :=
    allQ.flatMap fun q =>
      (allA.filter fun a => (M.stepFn q a).isNone).map fun a =>
        [.leftEnd, .genL, .genHead q a, .genR, .rightEnd]
  let genRules : List (SemiThueRule (TMSimSym Γ M.State M.TapeSym)) :=
    (allA.map fun b => { lhs := [.genL], rhs := [.sym b, .genL] }) ++
    (allA.map fun b => { lhs := [.genR], rhs := [.genR, .sym b] }) ++
    (allQ.flatMap fun q => allA.map fun a =>
      { lhs := [.genL, .genHead q a], rhs := [.readyL q a] }) ++
    (allQ.flatMap fun q => allA.map fun a =>
      { lhs := [.readyL q a, .genR], rhs := [.head q a] })
  let padRules : List (SemiThueRule (TMSimSym Γ M.State M.TapeSym)) :=
    [ { lhs := [.leftEnd, .sym M.blank], rhs := [.leftEnd] },
      { lhs := [.leftEnd], rhs := [.leftEnd, .sym M.blank] },
      { lhs := [.sym M.blank, .rightEnd], rhs := [.rightEnd] },
      { lhs := [.rightEnd], rhs := [.sym M.blank, .rightEnd] } ]
  let revStepRules : List (SemiThueRule (TMSimSym Γ M.State M.TapeSym)) :=
    allQ.flatMap fun q => allA.flatMap fun a =>
      match M.stepFn q a with
      | none => []
      | some (q', .write b) =>
        [ { lhs := [.head q' b], rhs := [.head q a] } ]
      | some (q', .move .right) =>
        (allA.map fun c => { lhs := [.sym a, .head q' c], rhs := [.head q a, .sym c] }) ++
        [ { lhs := [.sym a, .head q' M.blank, .rightEnd], rhs := [.head q a, .rightEnd] } ]
      | some (q', .move .left) =>
        (allA.map fun c => { lhs := [.head q' c, .sym a], rhs := [.sym c, .head q a] }) ++
        [ { lhs := [.leftEnd, .head q' M.blank, .sym a], rhs := [.leftEnd, .head q a] } ]
  let scanRules : List (SemiThueRule (TMSimSym Γ M.State M.TapeSym)) :=
    (allIn.map fun a => { lhs := [.leftEnd, .head M.initState (M.inSym a)],
                          rhs := [.term a, .scan] }) ++
    [ { lhs := [.leftEnd, .head M.initState M.blank, .rightEnd], rhs := [] } ] ++
    (allIn.map fun a => { lhs := [.scan, .sym (M.inSym a)], rhs := [.term a, .scan] }) ++
    [ { lhs := [.scan, .rightEnd], rhs := [] } ]
  { terminals := Finset.univ.image .term
    axioms := haltingAxioms
    rules := genRules ++ padRules ++ revStepRules ++ scanRules }

private theorem listBlank_mk_append_default {A : Type} [Inhabited A] (l : List A) :
    ListBlank.mk (l ++ [default]) = ListBlank.mk l := by
  refine ListBlank.ext fun n => ?_
  simp only [ListBlank.nth_mk, List.getI_eq_getElem?_getD]
  by_cases h : n < l.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h)]
    have hnone : l[n]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
    rw [hnone]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with heq | hgt
    · simp [heq]
    · have hgt1 : 1 ≤ n - l.length := by omega
      have hnone' : ([default] : List A)[n - l.length]? = none := List.getElem?_eq_none hgt1
      simp [hnone']

private theorem tm_not_mem_map_sym {Γ Q A : Type} (s : TMSimSym Γ Q A)
    (hs : ∀ a, s ≠ .sym a) (u : List A) : s ∉ u.map .sym := by
  intro hm
  rcases List.mem_map.mp hm with ⟨a, _, ha⟩
  exact hs a ha.symm

private theorem tm_not_mem_map_term {Γ Q A : Type} (s : TMSimSym Γ Q A)
    (hs : ∀ a, s ≠ .term a) (u : List Γ) : s ∉ u.map .term := by
  intro hm
  rcases List.mem_map.mp hm with ⟨a, _, ha⟩
  exact hs a ha.symm

private theorem tm_map_term_inj {Γ Q A : Type} {u v : List Γ}
    (h : u.map (TMSimSym.term (Q := Q) (A := A)) = v.map TMSimSym.term) : u = v :=
  List.map_injective_iff.mpr (fun _ _ h' => TMSimSym.term.inj h') h

private theorem tm_split_unique {α : Type} {m : α} {a₁ b₁ a₂ b₂ : List α}
    (hm₁ : m ∉ a₁) (hm₂ : m ∉ a₂)
    (heq : a₁ ++ m :: b₁ = a₂ ++ m :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (hm₂ (heq.1 ▸ List.mem_cons_self))
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (hm₁ (heq.1.symm ▸ List.mem_cons_self))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have ⟨hxs, hbs⟩ := ih (fun h => hm₁ (List.mem_cons_of_mem _ h))
        (fun h => hm₂ (List.mem_cons_of_mem _ h)) heq.2
      exact ⟨congrArg₂ List.cons heq.1 hxs, hbs⟩

private def TMHaltsFrom {Γ : Type} (M : FinTM Γ)
    (c : @TM0.Cfg M.TapeSym M.State ⟨M.blank⟩) : Prop :=
  letI : Inhabited M.State := ⟨M.initState⟩
  letI : Inhabited M.TapeSym := ⟨M.blank⟩
  (StateTransition.eval (TM0.step M.stepFn) c).Dom

private theorem tmHaltsFrom_of_step {Γ : Type} (M : FinTM Γ)
    {c₁ c₂ : @TM0.Cfg M.TapeSym M.State ⟨M.blank⟩}
    (hs : @TM0.step M.TapeSym M.State ⟨M.initState⟩ ⟨M.blank⟩ M.stepFn c₁ = some c₂)
    (h₂ : TMHaltsFrom M c₂) : TMHaltsFrom M c₁ := by
  let : Inhabited M.State := ⟨M.initState⟩
  let : Inhabited M.TapeSym := ⟨M.blank⟩
  have hreach : StateTransition.Reaches (TM0.step M.stepFn) c₁ c₂ :=
    Relation.ReflTransGen.single hs
  have heq : StateTransition.eval (TM0.step M.stepFn) c₁ =
      StateTransition.eval (TM0.step M.stepFn) c₂ :=
    StateTransition.reaches_eval hreach
  show (StateTransition.eval (TM0.step M.stepFn) c₁).Dom
  rw [heq]
  exact h₂

private theorem tmHaltsFrom_of_none {Γ : Type} (M : FinTM Γ)
    {c : @TM0.Cfg M.TapeSym M.State ⟨M.blank⟩}
    (hs : @TM0.step M.TapeSym M.State ⟨M.initState⟩ ⟨M.blank⟩ M.stepFn c = none) :
    TMHaltsFrom M c := by
  let : Inhabited M.State := ⟨M.initState⟩
  let : Inhabited M.TapeSym := ⟨M.blank⟩
  show (StateTransition.eval (TM0.step M.stepFn) c).Dom
  rw [Part.dom_iff_mem]
  exact ⟨c, StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, hs⟩⟩

private theorem tape_mk₂_append_blank_left {A : Type} [Inhabited A] (ls rs : List A) :
    Tape.mk₂ (ls ++ [default]) rs = Tape.mk₂ ls rs := by
  simp [Tape.mk₂, listBlank_mk_append_default]

private theorem tape_mk₂_append_blank_right {A : Type} [Inhabited A] (ls rs : List A) :
    Tape.mk₂ ls (rs ++ [default]) = Tape.mk₂ ls rs := by
  simp [Tape.mk₂, listBlank_mk_append_default]

private theorem tape_mk₁_append_blank {A : Type} [Inhabited A] (rs : List A) :
    Tape.mk₁ (rs ++ [default]) = Tape.mk₁ rs := by
  simp [Tape.mk₁, Tape.mk₂, listBlank_mk_append_default]

private theorem tape_mk₂_write {A : Type} [Inhabited A] (ls : List A) (a b : A) (rs : List A) :
    (Tape.mk₂ ls (a :: rs)).write b = Tape.mk₂ ls (b :: rs) := by
  simp [Tape.mk₂, Tape.write_mk']

private theorem tape_mk₂_move_right_cons {A : Type} [Inhabited A]
    (ls : List A) (a c : A) (rs : List A) :
    (Tape.mk₂ ls (a :: c :: rs)).move .right = Tape.mk₂ (a :: ls) (c :: rs) := by
  simp [Tape.mk₂, Tape.move_right_mk']

private theorem tape_mk₂_move_right_nil {A : Type} [Inhabited A] (ls : List A) (a : A) :
    (Tape.mk₂ ls [a]).move .right = Tape.mk₂ (a :: ls) [default] := by
  simp [Tape.mk₂, Tape.move_right_mk']
  congr 1
  refine ListBlank.ext fun n => ?_
  cases n <;> simp

private theorem tape_mk₂_move_left_cons {A : Type} [Inhabited A]
    (c : A) (ls : List A) (a : A) (rs : List A) :
    (Tape.mk₂ (c :: ls) (a :: rs)).move .left = Tape.mk₂ ls (c :: a :: rs) := by
  simp [Tape.mk₂, Tape.move_left_mk']

private theorem tape_mk₂_move_left_nil {A : Type} [Inhabited A] (a : A) (rs : List A) :
    (Tape.mk₂ [] (a :: rs)).move .left = Tape.mk₂ [] (default :: a :: rs) := by
  simp [Tape.mk₂, Tape.move_left_mk']

/-- Five-phase soundness invariant for `tmToSemiThue M`. -/
private inductive TMSimInv {Γ : Type} (M : FinTM Γ) :
    List (TMSimSym Γ M.State M.TapeSym) → Prop where
  | genBoth (q : M.State) (a : M.TapeSym) (ls rs : List M.TapeSym)
      (hhalt : M.stepFn q a = none) :
      TMSimInv M ([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++
        rs.map .sym ++ [.rightEnd])
  | genRight (q : M.State) (a : M.TapeSym) (ls rs : List M.TapeSym)
      (hhalt : M.stepFn q a = none) :
      TMSimInv M ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR] ++
        rs.map .sym ++ [.rightEnd])
  | active (q : M.State) (h : M.TapeSym) (ls rs : List M.TapeSym)
      (hhalt : letI : Inhabited M.TapeSym := ⟨M.blank⟩
               TMHaltsFrom M ⟨q, Tape.mk₂ ls (h :: rs)⟩) :
      TMSimInv M ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++
        rs.map .sym ++ [.rightEnd])
  | scanning (pre : List Γ) (rest : List M.TapeSym)
      (hhalt : letI : Inhabited M.TapeSym := ⟨M.blank⟩
               TMHaltsFrom M ⟨M.initState, Tape.mk₁ (pre.map M.inSym ++ rest)⟩) :
      TMSimInv M (pre.map .term ++ [.scan] ++ rest.map .sym ++ [.rightEnd])
  | done (w : List Γ) (hacc : M.Accepts w) :
      TMSimInv M (w.map .term)

private theorem split_unique_of_count1 {α : Type} [DecidableEq α] {m : α}
    {a₁ b₁ a₂ b₂ : List α}
    (hm₁ : m ∉ a₁) (hcnt : List.count m (a₁ ++ m :: b₁) = 1)
    (heq : a₁ ++ m :: b₁ = a₂ ++ m :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hm₂ : m ∉ a₂ := by
    intro hm
    have hc := congrArg (List.count m) heq
    rw [hcnt] at hc
    have hpos := List.count_pos_iff.mpr hm
    rw [List.count_append, List.count_cons_self] at hc
    omega
  exact tm_split_unique hm₁ hm₂ heq

private theorem tm0_step_eq {A Q : Type} [Inhabited A] [Inhabited Q] (M : TM0.Machine A Q)
    (q q' : Q) (T T' : Tape A) (s : TM0.Stmt A)
    (hfn : M q T.head = some (q', s))
    (hT : (match s with | .move d => T.move d | .write b => T.write b) = T') :
    TM0.step M ⟨q, T⟩ = some ⟨q', T'⟩ := by
  cases s <;> simp [TM0.step, hfn, hT]

private theorem tmToSemiThue_step_inv {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    {W₁ W₂ : List (TMSimSym Γ M.State M.TapeSym)}
    (hinv : TMSimInv M W₁) (hstep : SemiThueStep (tmToSemiThue M) W₁ W₂) :
    TMSimInv M W₂ := by
  let : Inhabited M.State := ⟨M.initState⟩
  let : Inhabited M.TapeSym := ⟨M.blank⟩
  rcases hstep with ⟨r, hr, x, y, hW₁, rfl⟩
  simp only [tmToSemiThue, List.mem_append] at hr
  rcases hr with ((hgen | hpad) | hrev) | hscan
  · -- Phase 1: `genRules`
    simp only [List.mem_map, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and] at hgen
    rcases hgen with ((⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨q₀, a₀, rfl⟩) | ⟨q₀, a₀, rfl⟩
    · -- `[.genL] → [.sym b, .genL]`
      cases hinv with
      | genBoth q a ls rs hh =>
        have hm1 : (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym) := by simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym) ++
              .genL :: ([.genHead q a, .genR] ++ rs.map .sym ++ [.rightEnd])) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym) ++
            .genL :: ([.genHead q a, .genR] ++ rs.map .sym ++ [.rightEnd]) = x ++ .genL :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
        rw [← hx, ← hy]
        simpa [List.map_append, List.append_assoc] using TMSimInv.genBoth q a (b :: ls) rs hh
      | genRight _ _ _ _ _ | active _ _ _ _ _ | scanning _ _ _ | done _ _ =>
        have hm : (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈ x ++ [.genL] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
    · -- `[.genR] → [.genR, .sym b]`
      cases hinv with
      | genBoth q a ls rs hh =>
        have hm1 : (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a]) := by
          simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a]) ++
              .genR :: (rs.map .sym ++ [.rightEnd])) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a]) ++
            .genR :: (rs.map .sym ++ [.rightEnd]) = x ++ .genR :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
        rw [← hx, ← hy]
        simpa [List.append_assoc] using TMSimInv.genBoth q a ls (b :: rs) hh
      | genRight q a ls rs hh =>
        have hm1 : (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a]) := by
          simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a]) ++
              .genR :: (rs.map .sym ++ [.rightEnd])) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a]) ++
            .genR :: (rs.map .sym ++ [.rightEnd]) = x ++ .genR :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
        rw [← hx, ← hy]
        simpa [List.append_assoc] using TMSimInv.genRight q a ls (b :: rs) hh
      | active _ _ _ _ _ | scanning _ _ _ | done _ _ =>
        have hm : (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈ x ++ [.genR] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
    · -- `[.genL, .genHead q₀ a₀] → [.readyL q₀ a₀]`
      cases hinv with
      | genBoth q a ls rs hh =>
        have hm1 : (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym) := by simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym) ++
              .genL :: ([.genHead q a, .genR] ++ rs.map .sym ++ [.rightEnd])) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym) ++
            .genL :: ([.genHead q a, .genR] ++ rs.map .sym ++ [.rightEnd]) =
            x ++ .genL :: (.genHead q₀ a₀ :: y) := by simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
        simp only [List.cons_append, List.cons.injEq] at hy
        obtain ⟨rfl, rfl⟩ := TMSimSym.genHead.inj hy.1
        rw [← hx, ← hy.2]
        simpa [List.append_assoc] using TMSimInv.genRight q a ls rs hh
      | genRight _ _ _ _ _ | active _ _ _ _ _ | scanning _ _ _ | done _ _ =>
        have hm : (TMSimSym.genL (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
            x ++ [.genL, .genHead q₀ a₀] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
    · -- `[.readyL q₀ a₀, .genR] → [.head q₀ a₀]`
      cases hinv with
      | genRight q a ls rs hh =>
        have hm1 : (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a]) := by simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a]) ++
              .genR :: (rs.map .sym ++ [.rightEnd])) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.genR (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a]) ++
            .genR :: (rs.map .sym ++ [.rightEnd]) =
            (x ++ [.readyL q₀ a₀]) ++ .genR :: y := by simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
        have ⟨hx', hqa⟩ := List.append_inj' hx rfl
        obtain ⟨rfl, rfl⟩ := TMSimSym.readyL.inj (List.cons.inj hqa).1
        rw [← hx', ← hy]
        have hh' : TMHaltsFrom M ⟨q, Tape.mk₂ ls (a :: rs)⟩ := by
          apply tmHaltsFrom_of_none M
          simp [TM0.step, Tape.mk₂, Tape.mk'_head, hh]
        simpa [List.append_assoc] using TMSimInv.active q a ls rs hh'
      | genBoth _ _ _ _ _ | active _ _ _ _ _ | scanning _ _ _ | done _ _ =>
        have hm : TMSimSym.readyL q₀ a₀ ∈ x ++ [.readyL q₀ a₀, .genR] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
  · -- Phase 2a: `padRules`
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpad
    rcases hpad with rfl | rfl | rfl | rfl
    · -- `[.leftEnd, .sym M.blank] → [.leftEnd]`
      cases hinv with
      | genBoth q a ls rs hh =>
        cases x with
        | nil =>
          cases ls using List.reverseRecOn with
          | nil => simp at hW₁
          | append_singleton ls' c =>
            simp only [List.reverse_append, List.reverse_singleton, List.map_cons,
              List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
            cases TMSimSym.sym.inj hW₁.1
            rw [← hW₁.2]
            simpa [List.append_assoc] using TMSimInv.genBoth q a ls' rs hh
        | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW₁
          have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
              ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++
              rs.map .sym ++ [.rightEnd] := by rw [hW₁.2]; simp
          simp [tm_not_mem_map_sym] at hm
      | genRight q a ls rs hh =>
        cases x with
        | nil =>
          cases ls using List.reverseRecOn with
          | nil => simp at hW₁
          | append_singleton ls' c =>
            simp only [List.reverse_append, List.reverse_singleton, List.map_cons,
              List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
            cases TMSimSym.sym.inj hW₁.1
            rw [← hW₁.2]
            simpa [List.append_assoc] using TMSimInv.genRight q a ls' rs hh
        | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW₁
          have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
              ls.reverse.map .sym ++ [.readyL q a, .genR] ++
              rs.map .sym ++ [.rightEnd] := by rw [hW₁.2]; simp
          simp [tm_not_mem_map_sym] at hm
      | active q h ls rs hh =>
        cases x with
        | nil =>
          cases ls using List.reverseRecOn with
          | nil => simp at hW₁
          | append_singleton ls' c =>
            simp only [List.reverse_append, List.reverse_singleton, List.map_cons,
              List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
            cases TMSimSym.sym.inj hW₁.1
            rw [← hW₁.2]
            have hh' : TMHaltsFrom M ⟨q, Tape.mk₂ ls' (h :: rs)⟩ := by
              change TMHaltsFrom M ⟨q, Tape.mk₂ (ls' ++ [default]) (h :: rs)⟩ at hh
              rwa [tape_mk₂_append_blank_left] at hh
            simpa [List.append_assoc] using TMSimInv.active q h ls' rs hh'
        | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW₁
          have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
              ls.reverse.map .sym ++ [.head q h] ++ rs.map .sym ++ [.rightEnd] := by
            rw [hW₁.2]; simp
          simp [tm_not_mem_map_sym] at hm
      | scanning _ _ _ | done _ _ =>
        have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
            x ++ [.leftEnd, .sym M.blank] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
    · -- `[.leftEnd] → [.leftEnd, .sym M.blank]`
      cases hinv with
      | genBoth q a ls rs hh =>
        cases x with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
          rw [← hW₁]
          simpa [List.reverse_append, List.append_assoc] using
            TMSimInv.genBoth q a (ls ++ [M.blank]) rs hh
        | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW₁
          have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
              ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++
              rs.map .sym ++ [.rightEnd] := by rw [hW₁.2]; simp
          simp [tm_not_mem_map_sym] at hm
      | genRight q a ls rs hh =>
        cases x with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
          rw [← hW₁]
          simpa [List.reverse_append, List.append_assoc] using
            TMSimInv.genRight q a (ls ++ [M.blank]) rs hh
        | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW₁
          have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
              ls.reverse.map .sym ++ [.readyL q a, .genR] ++
              rs.map .sym ++ [.rightEnd] := by rw [hW₁.2]; simp
          simp [tm_not_mem_map_sym] at hm
      | active q h ls rs hh =>
        cases x with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hW₁
          rw [← hW₁]
          have hh' : TMHaltsFrom M ⟨q, Tape.mk₂ (ls ++ [M.blank]) (h :: rs)⟩ := by
            change TMHaltsFrom M ⟨q, Tape.mk₂ (ls ++ [default]) (h :: rs)⟩
            rwa [tape_mk₂_append_blank_left]
          simpa [List.reverse_append, List.append_assoc] using
            TMSimInv.active q h (ls ++ [M.blank]) rs hh'
        | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW₁
          have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
              ls.reverse.map .sym ++ [.head q h] ++ rs.map .sym ++ [.rightEnd] := by
            rw [hW₁.2]; simp
          simp [tm_not_mem_map_sym] at hm
      | scanning _ _ _ | done _ _ =>
        have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
            x ++ [.leftEnd] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
    · -- `[.sym M.blank, .rightEnd] → [.rightEnd]`
      cases hinv with
      | genBoth q a ls rs hh =>
        have hrm1 : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++ rs.map .sym) := by
          simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++ rs.map .sym) ++
              .rightEnd :: []) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++
            rs.map .sym) ++ .rightEnd :: [] = (x ++ [.sym M.blank]) ++ .rightEnd :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hrm1 hcnt hW₁'
        cases rs using List.reverseRecOn with
        | nil => have hrev := congrArg List.reverse hx; simp at hrev
        | append_singleton rs' c =>
          simp only [List.map_append, List.map_singleton, ← List.append_assoc] at hx
          have ⟨hx', hc⟩ := List.append_inj' hx rfl
          cases TMSimSym.sym.inj (List.cons.inj hc).1
          rw [← hx', ← hy]
          simpa [List.append_assoc] using TMSimInv.genBoth q a ls rs' hh
      | genRight q a ls rs hh =>
        have hrm1 : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR] ++ rs.map .sym) := by
          simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR] ++ rs.map .sym) ++
              .rightEnd :: []) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR] ++
            rs.map .sym) ++ .rightEnd :: [] = (x ++ [.sym M.blank]) ++ .rightEnd :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hrm1 hcnt hW₁'
        cases rs using List.reverseRecOn with
        | nil => have hrev := congrArg List.reverse hx; simp at hrev
        | append_singleton rs' c =>
          simp only [List.map_append, List.map_singleton, ← List.append_assoc] at hx
          have ⟨hx', hc⟩ := List.append_inj' hx rfl
          cases TMSimSym.sym.inj (List.cons.inj hc).1
          rw [← hx', ← hy]
          simpa [List.append_assoc] using TMSimInv.genRight q a ls rs' hh
      | active q h ls rs hh =>
        have hrm1 : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++ rs.map .sym) := by
          simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++ rs.map .sym) ++
              .rightEnd :: []) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++
            rs.map .sym) ++ .rightEnd :: [] = (x ++ [.sym M.blank]) ++ .rightEnd :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hrm1 hcnt hW₁'
        cases rs using List.reverseRecOn with
        | nil => have hrev := congrArg List.reverse hx; simp at hrev
        | append_singleton rs' c =>
          simp only [List.map_append, List.map_singleton, ← List.append_assoc] at hx
          have ⟨hx', hc⟩ := List.append_inj' hx rfl
          cases TMSimSym.sym.inj (List.cons.inj hc).1
          rw [← hx', ← hy]
          have hh' : TMHaltsFrom M ⟨q, Tape.mk₂ ls (h :: rs')⟩ := by
            have heq : Tape.mk₂ ls (h :: (rs' ++ [M.blank])) = Tape.mk₂ ls (h :: rs') := by
              change Tape.mk₂ ls ((h :: rs') ++ [default]) = Tape.mk₂ ls (h :: rs')
              exact tape_mk₂_append_blank_right ls (h :: rs')
            rwa [← heq]
          simpa [List.append_assoc] using TMSimInv.active q h ls rs' hh'
      | scanning pre rest hh =>
        have hrm1 : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            (pre.map .term ++ [.scan] ++ rest.map .sym) := by
          simp [tm_not_mem_map_term, tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            ((pre.map .term ++ [.scan] ++ rest.map .sym) ++ .rightEnd :: []) = 1 := by
          have h1 := tm_not_mem_map_term (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) pre
          have h2 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rest
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : (pre.map .term ++ [.scan] ++ rest.map .sym) ++ .rightEnd :: [] =
            (x ++ [.sym M.blank]) ++ .rightEnd :: y := by simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hrm1 hcnt hW₁'
        cases rest using List.reverseRecOn with
        | nil => have hrev := congrArg List.reverse hx; simp at hrev
        | append_singleton rest' c =>
          simp only [List.map_append, List.map_singleton, ← List.append_assoc] at hx
          have ⟨hx', hc⟩ := List.append_inj' hx rfl
          cases TMSimSym.sym.inj (List.cons.inj hc).1
          rw [← hx', ← hy]
          have hh' : TMHaltsFrom M ⟨M.initState, Tape.mk₁ (pre.map M.inSym ++ rest')⟩ := by
            have heq : Tape.mk₁ (pre.map M.inSym ++ (rest' ++ [M.blank])) =
                Tape.mk₁ (pre.map M.inSym ++ rest') := by
              rw [← List.append_assoc]
              exact tape_mk₁_append_blank (pre.map M.inSym ++ rest')
            rwa [← heq]
          simpa [List.append_assoc] using TMSimInv.scanning pre rest' hh'
      | done _ _ =>
        have hm : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
            x ++ [.sym M.blank, .rightEnd] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_term] at hm
    · -- `[.rightEnd] → [.sym M.blank, .rightEnd]`
      cases hinv with
      | genBoth q a ls rs hh =>
        have hrm1 : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++ rs.map .sym) := by
          simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++ rs.map .sym) ++
              .rightEnd :: []) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.genL, .genHead q a, .genR] ++
            rs.map .sym) ++ .rightEnd :: [] = x ++ .rightEnd :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hrm1 hcnt hW₁'
        rw [← hx, ← hy]
        simpa [List.map_append, List.append_assoc] using TMSimInv.genBoth q a ls (rs ++ [M.blank]) hh
      | genRight q a ls rs hh =>
        have hrm1 : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR] ++ rs.map .sym) := by
          simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR] ++ rs.map .sym) ++
              .rightEnd :: []) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR] ++
            rs.map .sym) ++ .rightEnd :: [] = x ++ .rightEnd :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hrm1 hcnt hW₁'
        rw [← hx, ← hy]
        simpa [List.map_append, List.append_assoc] using TMSimInv.genRight q a ls (rs ++ [M.blank]) hh
      | active q h ls rs hh =>
        have hrm1 : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++ rs.map .sym) := by
          simp [tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++ rs.map .sym) ++
              .rightEnd :: []) = 1 := by
          have h1 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) ls
          have h2 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rs
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++
            rs.map .sym) ++ .rightEnd :: [] = x ++ .rightEnd :: y := by
          simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hrm1 hcnt hW₁'
        rw [← hx, ← hy]
        have hh' : TMHaltsFrom M ⟨q, Tape.mk₂ ls (h :: (rs ++ [M.blank]))⟩ := by
          have heq : Tape.mk₂ ls (h :: (rs ++ [M.blank])) = Tape.mk₂ ls (h :: rs) := by
            change Tape.mk₂ ls ((h :: rs) ++ [default]) = Tape.mk₂ ls (h :: rs)
            exact tape_mk₂_append_blank_right ls (h :: rs)
          rwa [heq]
        simpa [List.map_append, List.append_assoc] using
          TMSimInv.active q h ls (rs ++ [M.blank]) hh'
      | scanning pre rest hh =>
        have hrm1 : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉
            (pre.map .term ++ [.scan] ++ rest.map .sym) := by
          simp [tm_not_mem_map_term, tm_not_mem_map_sym]
        have hcnt : List.count (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            ((pre.map .term ++ [.scan] ++ rest.map .sym) ++ .rightEnd :: []) = 1 := by
          have h1 := tm_not_mem_map_term (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) pre
          have h2 := tm_not_mem_map_sym (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rest
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : (pre.map .term ++ [.scan] ++ rest.map .sym) ++ .rightEnd :: [] =
            x ++ .rightEnd :: y := by simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hrm1 hcnt hW₁'
        rw [← hx, ← hy]
        have hh' : TMHaltsFrom M ⟨M.initState, Tape.mk₁ (pre.map M.inSym ++ (rest ++ [M.blank]))⟩ := by
          have heq : Tape.mk₁ (pre.map M.inSym ++ (rest ++ [M.blank])) =
              Tape.mk₁ (pre.map M.inSym ++ rest) := by
            rw [← List.append_assoc]
            exact tape_mk₁_append_blank (pre.map M.inSym ++ rest)
          rwa [heq]
        simpa [List.map_append, List.append_assoc] using
          TMSimInv.scanning pre (rest ++ [M.blank]) hh'
      | done _ _ =>
        have hm : (TMSimSym.rightEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
            x ++ [.rightEnd] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_term] at hm
  · -- Phase 2b: `revStepRules`
    simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hrev
    rcases hrev with ⟨q₀, a₀, hr₀⟩
    cases hst : M.stepFn q₀ a₀ with
    | none => simp [hst] at hr₀
    | some val =>
      rcases val with ⟨q', stmt⟩
      rw [hst] at hr₀
      cases stmt with
      | write b =>
        simp only [List.mem_singleton] at hr₀
        subst hr₀
        cases hinv with
        | active q h ls rs hh =>
          have hmem : TMSimSym.head (Γ := Γ) q' b ∈ ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++
              rs.map .sym ++ [.rightEnd]) := by rw [hW₁]; simp
          have hqh : q' = q ∧ b = h := by
            simp [tm_not_mem_map_sym] at hmem
            exact hmem
          obtain ⟨rfl, rfl⟩ := hqh
          have hm1 : TMSimSym.head (Γ := Γ) q' b ∉ ([.leftEnd] ++ ls.reverse.map .sym) := by
            simp [tm_not_mem_map_sym]
          have hcnt : List.count (TMSimSym.head (Γ := Γ) q' b)
              (([.leftEnd] ++ ls.reverse.map .sym) ++
                .head q' b :: (rs.map .sym ++ [.rightEnd])) = 1 := by
            have h1 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' b) (fun _ h => by cases h) ls
            have h2 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' b) (fun _ h => by cases h) rs
            simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
          have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym) ++
              .head q' b :: (rs.map .sym ++ [.rightEnd]) = x ++ .head q' b :: y := by
            simpa [List.append_assoc] using hW₁
          obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
          rw [← hx, ← hy]
          have hstepM : TM0.step M.stepFn ⟨q₀, Tape.mk₂ ls (a₀ :: rs)⟩ =
              some ⟨q', Tape.mk₂ ls (b :: rs)⟩ := by
            simp [TM0.step, Tape.mk₂, Tape.mk'_head, hst]
          simpa [List.append_assoc] using
            TMSimInv.active q₀ a₀ ls rs (tmHaltsFrom_of_step M hstepM hh)
        | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | scanning _ _ _ | done _ _ =>
          have hm : TMSimSym.head (Γ := Γ) q' b ∈ x ++ [.head q' b] ++ y := by simp
          rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
      | move d =>
        cases d with
        | right =>
          simp only [List.mem_append, List.mem_map, List.mem_singleton, Finset.mem_toList,
            Finset.mem_univ, true_and] at hr₀
          rcases hr₀ with ⟨c, rfl⟩ | rfl
          · -- `[.sym a₀, .head q' c] → [.head q₀ a₀, .sym c]`
            cases hinv with
            | active q h ls rs hh =>
              have hmem : TMSimSym.head (Γ := Γ) q' c ∈ ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++
                  rs.map .sym ++ [.rightEnd]) := by rw [hW₁]; simp
              have hqh : q' = q ∧ c = h := by
                simp [tm_not_mem_map_sym] at hmem; exact hmem
              obtain ⟨rfl, rfl⟩ := hqh
              have hm1 : TMSimSym.head (Γ := Γ) q' c ∉ ([.leftEnd] ++ ls.reverse.map .sym) := by
                simp [tm_not_mem_map_sym]
              have hcnt : List.count (TMSimSym.head (Γ := Γ) q' c)
                  (([.leftEnd] ++ ls.reverse.map .sym) ++
                    .head q' c :: (rs.map .sym ++ [.rightEnd])) = 1 := by
                have h1 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' c) (fun _ h => by cases h) ls
                have h2 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' c) (fun _ h => by cases h) rs
                simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
              have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym) ++
                  .head q' c :: (rs.map .sym ++ [.rightEnd]) =
                  (x ++ [.sym a₀]) ++ .head q' c :: y := by simpa [List.append_assoc] using hW₁
              obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
              cases ls with
              | nil => have hrev := congrArg List.reverse hx; simp at hrev
              | cons a₁ ls' =>
                simp only [List.reverse_cons, List.map_append, List.map_singleton,
                  ← List.append_assoc] at hx
                have ⟨hx', ha⟩ := List.append_inj' hx rfl
                cases TMSimSym.sym.inj (List.cons.inj ha).1
                rw [← hx', ← hy]
                have hstepM : TM0.step M.stepFn ⟨q₀, Tape.mk₂ ls' (a₀ :: c :: rs)⟩ =
                    some ⟨q', Tape.mk₂ (a₀ :: ls') (c :: rs)⟩ :=
                  tm0_step_eq M.stepFn _ _ _ _ (.move .right)
                    (by simp [Tape.mk₂, Tape.mk'_head, hst])
                    (tape_mk₂_move_right_cons ls' a₀ c rs)
                simpa [List.append_assoc] using
                  TMSimInv.active q₀ a₀ ls' (c :: rs) (tmHaltsFrom_of_step M hstepM hh)
            | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | scanning _ _ _ | done _ _ =>
              have hm : TMSimSym.head (Γ := Γ) q' c ∈ x ++ [.sym a₀, .head q' c] ++ y := by simp
              rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
          · -- `[.sym a₀, .head q' M.blank, .rightEnd] → [.head q₀ a₀, .rightEnd]`
            cases hinv with
            | active q h ls rs hh =>
              have hmem : TMSimSym.head (Γ := Γ) q' M.blank ∈ ([.leftEnd] ++ ls.reverse.map .sym ++
                  [.head q h] ++ rs.map .sym ++ [.rightEnd]) := by rw [hW₁]; simp
              have hqh : q' = q ∧ M.blank = h := by
                simp [tm_not_mem_map_sym] at hmem; exact hmem
              obtain ⟨rfl, rfl⟩ := hqh
              have hm1 : TMSimSym.head (Γ := Γ) q' M.blank ∉ ([.leftEnd] ++ ls.reverse.map .sym) := by
                simp [tm_not_mem_map_sym]
              have hcnt : List.count (TMSimSym.head (Γ := Γ) q' M.blank)
                  (([.leftEnd] ++ ls.reverse.map .sym) ++
                    .head q' M.blank :: (rs.map .sym ++ [.rightEnd])) = 1 := by
                have h1 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' M.blank) (fun _ h => by cases h) ls
                have h2 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' M.blank) (fun _ h => by cases h) rs
                simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
              have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym) ++
                  .head q' M.blank :: (rs.map .sym ++ [.rightEnd]) =
                  (x ++ [.sym a₀]) ++ .head q' M.blank :: (.rightEnd :: y) := by
                simpa [List.append_assoc] using hW₁
              obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
              cases rs with
              | cons _ _ => simp at hy
              | nil =>
                simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at hy
                cases ls with
                | nil => have hrev := congrArg List.reverse hx; simp at hrev
                | cons a₁ ls' =>
                  simp only [List.reverse_cons, List.map_append, List.map_singleton,
                    ← List.append_assoc] at hx
                  have ⟨hx', ha⟩ := List.append_inj' hx rfl
                  cases TMSimSym.sym.inj (List.cons.inj ha).1
                  rw [← hx', ← hy]
                  have hstepM : TM0.step M.stepFn ⟨q₀, Tape.mk₂ ls' [a₀]⟩ =
                      some ⟨q', Tape.mk₂ (a₀ :: ls') [M.blank]⟩ :=
                    tm0_step_eq M.stepFn _ _ _ _ (.move .right)
                      (by simp [Tape.mk₂, Tape.mk'_head, hst])
                      (tape_mk₂_move_right_nil ls' a₀)
                  simpa [List.append_assoc] using
                    TMSimInv.active q₀ a₀ ls' [] (tmHaltsFrom_of_step M hstepM hh)
            | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | scanning _ _ _ | done _ _ =>
              have hm : TMSimSym.head (Γ := Γ) q' M.blank ∈ x ++ [.sym a₀, .head q' M.blank, .rightEnd] ++ y := by
                simp
              rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
        | left =>
          simp only [List.mem_append, List.mem_map, List.mem_singleton, Finset.mem_toList,
            Finset.mem_univ, true_and] at hr₀
          rcases hr₀ with ⟨c, rfl⟩ | rfl
          · -- `[.head q' c, .sym a₀] → [.sym c, .head q₀ a₀]`
            cases hinv with
            | active q h ls rs hh =>
              have hmem : TMSimSym.head (Γ := Γ) q' c ∈ ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q h] ++
                  rs.map .sym ++ [.rightEnd]) := by rw [hW₁]; simp
              have hqh : q' = q ∧ c = h := by
                simp [tm_not_mem_map_sym] at hmem; exact hmem
              obtain ⟨rfl, rfl⟩ := hqh
              have hm1 : TMSimSym.head (Γ := Γ) q' c ∉ ([.leftEnd] ++ ls.reverse.map .sym) := by
                simp [tm_not_mem_map_sym]
              have hcnt : List.count (TMSimSym.head (Γ := Γ) q' c)
                  (([.leftEnd] ++ ls.reverse.map .sym) ++
                    .head q' c :: (rs.map .sym ++ [.rightEnd])) = 1 := by
                have h1 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' c) (fun _ h => by cases h) ls
                have h2 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' c) (fun _ h => by cases h) rs
                simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
              have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym) ++
                  .head q' c :: (rs.map .sym ++ [.rightEnd]) =
                  x ++ .head q' c :: (.sym a₀ :: y) := by simpa [List.append_assoc] using hW₁
              obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
              cases rs with
              | nil => simp at hy
              | cons a₁ rs' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq] at hy
                cases TMSimSym.sym.inj hy.1
                rw [← hx, ← hy.2]
                have hstepM : TM0.step M.stepFn ⟨q₀, Tape.mk₂ (c :: ls) (a₀ :: rs')⟩ =
                    some ⟨q', Tape.mk₂ ls (c :: a₀ :: rs')⟩ :=
                  tm0_step_eq M.stepFn _ _ _ _ (.move .left)
                    (by simp [Tape.mk₂, Tape.mk'_head, hst])
                    (tape_mk₂_move_left_cons c ls a₀ rs')
                simpa [List.reverse_cons, List.map_append, List.append_assoc] using
                  TMSimInv.active q₀ a₀ (c :: ls) rs' (tmHaltsFrom_of_step M hstepM hh)
            | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | scanning _ _ _ | done _ _ =>
              have hm : TMSimSym.head (Γ := Γ) q' c ∈ x ++ [.head q' c, .sym a₀] ++ y := by simp
              rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
          · -- `[.leftEnd, .head q' M.blank, .sym a₀] → [.leftEnd, .head q₀ a₀]`
            cases hinv with
            | active q h ls rs hh =>
              have hmem : TMSimSym.head (Γ := Γ) q' M.blank ∈ ([.leftEnd] ++ ls.reverse.map .sym ++
                  [.head q h] ++ rs.map .sym ++ [.rightEnd]) := by rw [hW₁]; simp
              have hqh : q' = q ∧ M.blank = h := by
                simp [tm_not_mem_map_sym] at hmem; exact hmem
              obtain ⟨rfl, rfl⟩ := hqh
              have hm1 : TMSimSym.head (Γ := Γ) q' M.blank ∉ ([.leftEnd] ++ ls.reverse.map .sym) := by
                simp [tm_not_mem_map_sym]
              have hcnt : List.count (TMSimSym.head (Γ := Γ) q' M.blank)
                  (([.leftEnd] ++ ls.reverse.map .sym) ++
                    .head q' M.blank :: (rs.map .sym ++ [.rightEnd])) = 1 := by
                have h1 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' M.blank) (fun _ h => by cases h) ls
                have h2 := tm_not_mem_map_sym (TMSimSym.head (Γ := Γ) q' M.blank) (fun _ h => by cases h) rs
                simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
              have hW₁' : ([.leftEnd] ++ ls.reverse.map .sym) ++
                  .head q' M.blank :: (rs.map .sym ++ [.rightEnd]) =
                  (x ++ [.leftEnd]) ++ .head q' M.blank :: (.sym a₀ :: y) := by
                simpa [List.append_assoc] using hW₁
              obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
              cases ls with
              | cons _ _ =>
                have hrev := congrArg List.reverse hx
                simp [List.reverse_cons] at hrev
              | nil =>
                simp only [List.reverse_nil, List.map_nil, List.append_nil] at hx
                have hx' : x = [] := by
                  cases x with
                  | nil => rfl
                  | cons _ _ => simp at hx
                subst hx'
                cases rs with
                | nil => simp at hy
                | cons a₁ rs' =>
                  simp only [List.map_cons, List.cons_append, List.cons.injEq] at hy
                  cases TMSimSym.sym.inj hy.1
                  rw [← hy.2]
                  have hstepM : TM0.step M.stepFn ⟨q₀, Tape.mk₂ [] (a₀ :: rs')⟩ =
                      some ⟨q', Tape.mk₂ [] (M.blank :: a₀ :: rs')⟩ :=
                    tm0_step_eq M.stepFn _ _ _ _ (.move .left)
                      (by simp [Tape.mk₂, Tape.mk'_head, hst])
                      (tape_mk₂_move_left_nil a₀ rs')
                  simpa [List.append_assoc] using
                    TMSimInv.active q₀ a₀ [] rs' (tmHaltsFrom_of_step M hstepM hh)
            | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | scanning _ _ _ | done _ _ =>
              have hm : TMSimSym.head (Γ := Γ) q' M.blank ∈
                  x ++ [.leftEnd, .head q' M.blank, .sym a₀] ++ y := by simp
              rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
  · -- Phase 3: `scanRules`
    simp only [List.mem_map, List.mem_singleton, Finset.mem_toList,
      Finset.mem_univ, true_and] at hscan
    rcases hscan with ((⟨a, rfl⟩ | rfl) | ⟨a, rfl⟩) | rfl
    · -- `[.leftEnd, .head M.initState (M.inSym a)] → [.term a, .scan]`
      cases hinv with
      | active q h ls rs hh =>
        cases x with
        | nil =>
          cases ls using List.reverseRecOn with
          | append_singleton _ _ => simp [List.reverse_append] at hW₁
          | nil =>
            simp only [List.reverse_nil, List.map_nil, List.append_nil, List.nil_append,
              List.cons_append, List.cons.injEq, true_and] at hW₁
            obtain ⟨rfl, rfl⟩ := TMSimSym.head.inj hW₁.1
            rw [← hW₁.2]
            have hh' : TMHaltsFrom M ⟨M.initState, Tape.mk₁ ([a].map M.inSym ++ rs)⟩ := by
              simpa [Tape.mk₁] using hh
            simpa [List.append_assoc] using TMSimInv.scanning [a] rs hh'
        | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW₁
          have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
              ls.reverse.map .sym ++ [.head q h] ++ rs.map .sym ++ [.rightEnd] := by
            rw [hW₁.2]; simp
          simp [tm_not_mem_map_sym] at hm
      | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | scanning _ _ _ | done _ _ =>
        have hm : TMSimSym.head (Γ := Γ) M.initState (M.inSym a) ∈
            x ++ [.leftEnd, .head M.initState (M.inSym a)] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
    · -- `[.leftEnd, .head M.initState M.blank, .rightEnd] → []`
      cases hinv with
      | active q h ls rs hh =>
        cases x with
        | nil =>
          cases ls using List.reverseRecOn with
          | append_singleton _ _ => simp [List.reverse_append] at hW₁
          | nil =>
            simp only [List.reverse_nil, List.map_nil, List.append_nil, List.nil_append,
              List.cons_append, List.cons.injEq, true_and] at hW₁
            obtain ⟨rfl, rfl⟩ := TMSimSym.head.inj hW₁.1
            cases rs with
            | cons _ _ => simp at hW₁
            | nil =>
              simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at hW₁
              rw [← hW₁]
              have hacc : M.Accepts [] := by
                have hT : Tape.mk₂ ([] : List M.TapeSym) [M.blank] = Tape.mk₁ [] := by
                  change Tape.mk₂ [] ([] ++ [default]) = Tape.mk₂ [] []
                  exact tape_mk₂_append_blank_right ([] : List M.TapeSym) []
                have hh' : TMHaltsFrom M ⟨M.initState, Tape.mk₁ []⟩ := hT ▸ hh
                simpa [FinTM.Accepts, TM0.eval, TM0.init, TMHaltsFrom] using hh'
              simpa using TMSimInv.done [] hacc
        | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hW₁
          have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
              ls.reverse.map .sym ++ [.head q h] ++ rs.map .sym ++ [.rightEnd] := by
            rw [hW₁.2]; simp
          simp [tm_not_mem_map_sym] at hm
      | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | scanning _ _ _ | done _ _ =>
        have hm : TMSimSym.head (Γ := Γ) M.initState M.blank ∈
            x ++ [.leftEnd, .head M.initState M.blank, .rightEnd] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
    · -- `[.scan, .sym (M.inSym a)] → [.term a, .scan]`
      cases hinv with
      | scanning pre rest hh =>
        have hm1 : (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉ pre.map .term :=
          tm_not_mem_map_term _ (fun _ h => by cases h) _
        have hcnt : List.count (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (pre.map .term ++ .scan :: (rest.map .sym ++ [.rightEnd])) = 1 := by
          have h1 := tm_not_mem_map_term (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) pre
          have h2 := tm_not_mem_map_sym (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rest
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : pre.map .term ++ .scan :: (rest.map .sym ++ [.rightEnd]) =
            x ++ .scan :: (.sym (M.inSym a) :: y) := by simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
        cases rest with
        | nil => simp at hy
        | cons b rest' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hy
          cases TMSimSym.sym.inj hy.1
          rw [← hx, ← hy.2]
          simpa [List.map_append, List.append_assoc] using
            TMSimInv.scanning (pre ++ [a]) rest' (by simpa [List.map_append, List.append_assoc] using hh)
      | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | active _ _ _ _ _ | done _ _ =>
        have hm : (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
            x ++ [.scan, .sym (M.inSym a)] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm
    · -- `[.scan, .rightEnd] → []`
      cases hinv with
      | scanning pre rest hh =>
        have hm1 : (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∉ pre.map .term :=
          tm_not_mem_map_term _ (fun _ h => by cases h) _
        have hcnt : List.count (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (pre.map .term ++ .scan :: (rest.map .sym ++ [.rightEnd])) = 1 := by
          have h1 := tm_not_mem_map_term (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) pre
          have h2 := tm_not_mem_map_sym (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym))
            (fun _ h => by cases h) rest
          simp [List.count_append, List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
        have hW₁' : pre.map .term ++ .scan :: (rest.map .sym ++ [.rightEnd]) =
            x ++ .scan :: (.rightEnd :: y) := by simpa [List.append_assoc] using hW₁
        obtain ⟨hx, hy⟩ := split_unique_of_count1 hm1 hcnt hW₁'
        cases rest with
        | cons _ _ => simp at hy
        | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at hy
          rw [← hx, ← hy]
          have hacc : M.Accepts pre := by
            simpa [FinTM.Accepts, TM0.eval, TM0.init, TMHaltsFrom] using hh
          simpa using TMSimInv.done pre hacc
      | genBoth _ _ _ _ _ | genRight _ _ _ _ _ | active _ _ _ _ _ | done _ _ =>
        have hm : (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈
            x ++ [.scan, .rightEnd] ++ y := by simp
        rw [← hW₁] at hm; simp [tm_not_mem_map_sym, tm_not_mem_map_term] at hm

private theorem listBlank_eq_exists_list {A : Type} [Inhabited A] (L : ListBlank A) :
    ∃ l : List A, L = ListBlank.mk l :=
  Quotient.inductionOn L fun l => ⟨l, rfl⟩

private theorem listBlank_mk_eq_pad {A : Type} [Inhabited A] {l₁ l₂ : List A}
    (h : ListBlank.mk l₁ = ListBlank.mk l₂) :
    ∃ k₁ k₂ : Nat, l₁ ++ List.replicate k₁ default = l₂ ++ List.replicate k₂ default := by
  refine ⟨l₂.length, l₁.length, ?_⟩
  refine List.ext_getElem (by simp; omega) fun n hn₁ hn₂ => ?_
  have hnth := congrArg (fun L : ListBlank A => L.nth n) h
  simp only [ListBlank.nth_mk, List.getI_eq_getElem?_getD] at hnth
  have hget : ∀ (l : List A) (k : Nat) (hn : n < (l ++ List.replicate k default).length),
      (l ++ List.replicate k default)[n] = l[n]?.getD default := by
    intro l k hn
    by_cases hlt : n < l.length
    · rw [List.getElem_append_left hlt, List.getElem?_eq_getElem hlt]; rfl
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (Nat.le_of_not_lt hlt), List.getElem_replicate]; rfl
  rw [hget l₁ l₂.length hn₁, hget l₂ l₁.length hn₂, hnth]

private theorem tmToSemiThue_pad_left_add {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    (k : Nat) (rest : List (TMSimSym Γ M.State M.TapeSym)) :
    SemiThueReach (tmToSemiThue M) (.leftEnd :: rest)
      (.leftEnd :: List.replicate k (.sym M.blank) ++ rest) := by
  induction k with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : SemiThueStep (tmToSemiThue M)
        (.leftEnd :: List.replicate k (.sym M.blank) ++ rest)
        (.leftEnd :: List.replicate (k + 1) (.sym M.blank) ++ rest) := by
      refine ⟨{ lhs := [.leftEnd], rhs := [.leftEnd, .sym M.blank] }, ?_,
        [], List.replicate k (.sym M.blank) ++ rest, ?_, ?_⟩
      · simp [tmToSemiThue]
      · simp
      · simp [List.replicate_succ]
    exact Relation.ReflTransGen.tail ih hstep

private theorem tmToSemiThue_pad_left_sub {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    (k : Nat) (rest : List (TMSimSym Γ M.State M.TapeSym)) :
    SemiThueReach (tmToSemiThue M)
      (.leftEnd :: List.replicate k (.sym M.blank) ++ rest) (.leftEnd :: rest) := by
  induction k with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : SemiThueStep (tmToSemiThue M)
        (.leftEnd :: List.replicate (k + 1) (.sym M.blank) ++ rest)
        (.leftEnd :: List.replicate k (.sym M.blank) ++ rest) := by
      refine ⟨{ lhs := [.leftEnd, .sym M.blank], rhs := [.leftEnd] }, ?_,
        [], List.replicate k (.sym M.blank) ++ rest, ?_, ?_⟩
      · simp [tmToSemiThue]
      · simp [List.replicate_succ]
      · simp
    exact Relation.ReflTransGen.head hstep ih

private theorem tmToSemiThue_pad_right_add {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    (k : Nat) (pre : List (TMSimSym Γ M.State M.TapeSym)) :
    SemiThueReach (tmToSemiThue M) (pre ++ [.rightEnd])
      (pre ++ List.replicate k (.sym M.blank) ++ [.rightEnd]) := by
  induction k with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : SemiThueStep (tmToSemiThue M)
        (pre ++ List.replicate k (.sym M.blank) ++ [.rightEnd])
        (pre ++ List.replicate (k + 1) (.sym M.blank) ++ [.rightEnd]) := by
      refine ⟨{ lhs := [.rightEnd], rhs := [.sym M.blank, .rightEnd] }, ?_,
        pre ++ List.replicate k (.sym M.blank), [], ?_, ?_⟩
      · simp [tmToSemiThue]
      · simp [List.append_assoc]
      · simp [List.replicate_succ', List.append_assoc]
    exact Relation.ReflTransGen.tail ih hstep

private theorem tmToSemiThue_pad_right_sub {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    (k : Nat) (pre : List (TMSimSym Γ M.State M.TapeSym)) :
    SemiThueReach (tmToSemiThue M)
      (pre ++ List.replicate k (.sym M.blank) ++ [.rightEnd]) (pre ++ [.rightEnd]) := by
  induction k with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : SemiThueStep (tmToSemiThue M)
        (pre ++ List.replicate (k + 1) (.sym M.blank) ++ [.rightEnd])
        (pre ++ List.replicate k (.sym M.blank) ++ [.rightEnd]) := by
      refine ⟨{ lhs := [.sym M.blank, .rightEnd], rhs := [.rightEnd] }, ?_,
        pre ++ List.replicate k (.sym M.blank), [], ?_, ?_⟩
      · simp [tmToSemiThue]
      · simp [List.replicate_succ', List.append_assoc]
      · simp [List.append_assoc]
    exact Relation.ReflTransGen.head hstep ih

private theorem tmToSemiThue_eq_tape_reach {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    (q : M.State) (h : M.TapeSym) (ls₁ rs₁ ls₂ rs₂ : List M.TapeSym)
    (hL : let : Inhabited M.TapeSym := ⟨M.blank⟩; ListBlank.mk ls₁ = ListBlank.mk ls₂)
    (hR : let : Inhabited M.TapeSym := ⟨M.blank⟩; ListBlank.mk rs₁ = ListBlank.mk rs₂) :
    SemiThueReach (tmToSemiThue M)
      ([.leftEnd] ++ ls₁.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd])
      ([.leftEnd] ++ ls₂.reverse.map .sym ++ [.head q h] ++ rs₂.map .sym ++ [.rightEnd]) := by
  let : Inhabited M.TapeSym := ⟨M.blank⟩
  obtain ⟨k₁, k₂, hleq⟩ := listBlank_mk_eq_pad hL
  obtain ⟨m₁, m₂, hreq⟩ := listBlank_mk_eq_pad hR
  have h1 := tmToSemiThue_pad_left_add M k₁ (ls₁.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd])
  have h2 := tmToSemiThue_pad_left_sub M k₂ (ls₂.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd])
  have hLmid : ((TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ::
      List.replicate k₁ (.sym M.blank) ++
      (ls₁.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd])) =
      (TMSimSym.leftEnd :: List.replicate k₂ (.sym M.blank) ++
      (ls₂.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd])) := by
    have hrev := congrArg (fun l : List M.TapeSym => l.reverse.map (TMSimSym.sym (Γ := Γ) (Q := M.State))) hleq
    simp only [List.reverse_append, List.reverse_replicate, List.map_append, List.map_replicate] at hrev
    simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and]
    rw [← List.append_assoc (List.replicate k₁ _), hrev, List.append_assoc]
  have hleft : SemiThueReach (tmToSemiThue M)
      ([.leftEnd] ++ ls₁.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd])
      ([.leftEnd] ++ ls₂.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd]) := by
    have h1' : SemiThueReach (tmToSemiThue M)
        (.leftEnd :: (ls₁.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd]))
        (.leftEnd :: List.replicate k₂ (.sym M.blank) ++
          (ls₂.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd])) := hLmid ▸ h1
    simpa [List.append_assoc] using Relation.ReflTransGen.trans h1' h2
  have h3 := tmToSemiThue_pad_right_add M m₁ ([.leftEnd] ++ ls₂.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym)
  have h4 := tmToSemiThue_pad_right_sub M m₂ ([.leftEnd] ++ ls₂.reverse.map .sym ++ [.head q h] ++ rs₂.map .sym)
  have hRmid : (([(TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym))] ++
      ls₂.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym) ++
      List.replicate m₁ (.sym M.blank) ++ [.rightEnd]) =
      (([TMSimSym.leftEnd] ++ ls₂.reverse.map .sym ++ [.head q h] ++ rs₂.map .sym) ++
      List.replicate m₂ (.sym M.blank) ++ [.rightEnd]) := by
    have hm := congrArg (List.map (TMSimSym.sym (Γ := Γ) (Q := M.State))) hreq
    simp only [List.map_append, List.map_replicate] at hm
    simp only [List.append_assoc]
    rw [← List.append_assoc (rs₁.map (TMSimSym.sym (Γ := Γ) (Q := M.State))), hm, List.append_assoc]
  have hright : SemiThueReach (tmToSemiThue M)
      ([.leftEnd] ++ ls₂.reverse.map .sym ++ [.head q h] ++ rs₁.map .sym ++ [.rightEnd])
      ([.leftEnd] ++ ls₂.reverse.map .sym ++ [.head q h] ++ rs₂.map .sym ++ [.rightEnd]) :=
    Relation.ReflTransGen.trans (hRmid ▸ h3) h4
  exact Relation.ReflTransGen.trans hleft hright

private theorem tmToSemiThue_gen_halting {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    (q : M.State) (a : M.TapeSym) (ls rs : List M.TapeSym) (hh : M.stepFn q a = none) :
    SemiThueDerives (tmToSemiThue M)
      ([.leftEnd] ++ ls.reverse.map .sym ++ [.head q a] ++ rs.map .sym ++ [.rightEnd]) := by
  have hax : SemiThueDerives (tmToSemiThue M)
      ([.leftEnd] ++ ([] : List M.TapeSym).reverse.map .sym ++ [.genL, .genHead q a, .genR] ++
        ([] : List M.TapeSym).map .sym ++ [.rightEnd]) := by
    refine SemiThueDerives.axiom_mem ?_
    simp [tmToSemiThue, hh]
  have hgenL : ∀ l : List M.TapeSym, SemiThueDerives (tmToSemiThue M)
      ([.leftEnd] ++ l.reverse.map .sym ++ [.genL, .genHead q a, .genR, .rightEnd]) := by
    intro l
    induction l with
    | nil => simpa using hax
    | cons b l' ih =>
      refine SemiThueDerives.step ih
        ⟨{ lhs := [.genL], rhs := [.sym b, .genL] }, ?_,
          [.leftEnd] ++ l'.reverse.map .sym, [.genHead q a, .genR, .rightEnd], ?_, ?_⟩
      · simp [tmToSemiThue]
      · simp [List.append_assoc]
      · simp [List.reverse_cons, List.map_append, List.append_assoc]
  have h1 := hgenL ls
  have h2 : SemiThueDerives (tmToSemiThue M)
      ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR, .rightEnd]) :=
    SemiThueDerives.step h1
      ⟨{ lhs := [.genL, .genHead q a], rhs := [.readyL q a] },
        by simp [tmToSemiThue],
        [.leftEnd] ++ ls.reverse.map .sym, [.genR, .rightEnd],
        by simp [List.append_assoc], by simp [List.append_assoc]⟩
  have hgenR : ∀ r : List M.TapeSym, SemiThueDerives (tmToSemiThue M)
      ([.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a, .genR] ++ r.map .sym ++ [.rightEnd]) := by
    intro r
    induction r with
    | nil => simpa [List.append_assoc] using h2
    | cons b r' ih =>
      refine SemiThueDerives.step ih
        ⟨{ lhs := [.genR], rhs := [.genR, .sym b] }, ?_,
          [.leftEnd] ++ ls.reverse.map .sym ++ [.readyL q a], r'.map .sym ++ [.rightEnd], ?_, ?_⟩
      · simp [tmToSemiThue]
      · simp [List.append_assoc]
      · simp [List.append_assoc]
  exact SemiThueDerives.step (hgenR rs)
    ⟨{ lhs := [.readyL q a, .genR], rhs := [.head q a] },
      by simp [tmToSemiThue],
      [.leftEnd] ++ ls.reverse.map .sym, rs.map .sym ++ [.rightEnd],
      by simp [List.append_assoc], by simp [List.append_assoc]⟩

private theorem tmToSemiThue_scan_sweep {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    (pre rest : List Γ) :
    SemiThueReach (tmToSemiThue M)
      (pre.map .term ++ [.scan] ++ (rest.map M.inSym).map .sym ++ [.rightEnd])
      ((pre ++ rest).map .term ++ [.scan, .rightEnd]) := by
  induction rest generalizing pre with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons a rest' ih =>
    have hstep : SemiThueStep (tmToSemiThue M)
        (pre.map .term ++ [.scan] ++ ((a :: rest').map M.inSym).map .sym ++ [.rightEnd])
        ((pre ++ [a]).map .term ++ [.scan] ++ (rest'.map M.inSym).map .sym ++ [.rightEnd]) := by
      refine ⟨{ lhs := [.scan, .sym (M.inSym a)], rhs := [.term a, .scan] }, ?_,
        pre.map .term, (rest'.map M.inSym).map .sym ++ [.rightEnd], ?_, ?_⟩
      · simp [tmToSemiThue]
      · simp [List.append_assoc]
      · simp [List.map_append, List.append_assoc]
    refine Relation.ReflTransGen.head hstep ?_
    simpa [List.append_assoc] using ih (pre ++ [a])

/-- Exact simulation theorem: `tmToSemiThue M` derives `w.map term` if and only if `M` accepts `w`. -/
theorem tmToSemiThue_derives_iff {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ)
    (w : List Γ) :
    SemiThueDerives (tmToSemiThue M) (w.map .term) ↔ M.Accepts w := by
  let : Inhabited M.State := ⟨M.initState⟩
  let : Inhabited M.TapeSym := ⟨M.blank⟩
  constructor
  · intro h
    have hinv : ∀ W, SemiThueDerives (tmToSemiThue M) W → TMSimInv M W := by
      intro W hW
      induction hW with
      | axiom_mem hax =>
        simp only [tmToSemiThue, List.mem_flatMap, List.mem_map, List.mem_filter,
          Finset.mem_toList, Finset.mem_univ, true_and] at hax
        rcases hax with ⟨q, a, hnone, rfl⟩
        exact TMSimInv.genBoth q a [] [] (Option.isNone_iff_eq_none.mp hnone)
      | step _ hstep ih =>
        exact tmToSemiThue_step_inv M ih hstep
    have hf := hinv (w.map .term) h
    generalize hW : w.map (TMSimSym.term (Q := M.State) (A := M.TapeSym)) = W at hf
    cases hf with
    | done w' hacc =>
      cases tm_map_term_inj hW
      exact hacc
    | genBoth _ _ _ _ _ =>
      have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈ w.map .term := by
        rw [hW]; simp
      exact False.elim (tm_not_mem_map_term _ (fun _ h' => by cases h') w hm)
    | genRight _ _ _ _ _ =>
      have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈ w.map .term := by
        rw [hW]; simp
      exact False.elim (tm_not_mem_map_term _ (fun _ h' => by cases h') w hm)
    | active _ _ _ _ _ =>
      have hm : (TMSimSym.leftEnd (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈ w.map .term := by
        rw [hW]; simp
      exact False.elim (tm_not_mem_map_term _ (fun _ h' => by cases h') w hm)
    | scanning _ _ _ =>
      have hm : (TMSimSym.scan (Γ := Γ) (Q := M.State) (A := M.TapeSym)) ∈ w.map .term := by
        rw [hW]; simp
      exact False.elim (tm_not_mem_map_term _ (fun _ h' => by cases h') w hm)
  · intro hacc
    have hdom : (StateTransition.eval (TM0.step M.stepFn) (TM0.init (w.map M.inSym))).Dom := by
      simpa [FinTM.Accepts, TM0.eval] using hacc
    obtain ⟨cf, hcf⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.mp hcf
    -- Prove by induction on `hreach` that every config along a halting run is derivable.
    have hback : ∀ c : TM0.Cfg M.TapeSym M.State,
        StateTransition.Reaches (TM0.step M.stepFn) c cf →
        ∀ (ls rs : List M.TapeSym), c.Tape = Tape.mk₂ ls (c.Tape.head :: rs) →
        SemiThueDerives (tmToSemiThue M)
          ([.leftEnd] ++ ls.reverse.map .sym ++ [.head c.q c.Tape.head] ++
            rs.map .sym ++ [.rightEnd]) := by
      intro c hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro ls rs _
        have hstepNone : M.stepFn cf.q cf.Tape.head = none := by
          simp [TM0.step] at hnone
          exact hnone
        exact tmToSemiThue_gen_halting M cf.q cf.Tape.head ls rs hstepNone
      | @head c₁ c₂ hstep _ ih =>
        intro ls rs hT₁
        rcases c₁ with ⟨q₁, T₁⟩
        simp only at hT₁ ⊢
        cases hfn : M.stepFn q₁ T₁.head with
        | none => simp [TM0.step, hfn] at hstep
        | some val =>
          rcases val with ⟨q₂, stmt⟩
          simp only [TM0.step, hfn, Option.map_some, Option.mem_def, Option.some.injEq] at hstep
          subst hstep
          cases stmt with
          | write b =>
            have hT₂ : T₁.write b = Tape.mk₂ ls (b :: rs) := by
              rw [hT₁, tape_mk₂_write]
            have hhd₂ : (T₁.write b).head = b := rfl
            have hd₂ := ih ls rs (by simpa [hhd₂] using hT₂)
            rw [hhd₂] at hd₂
            refine SemiThueDerives.step hd₂
              ⟨{ lhs := [.head q₂ b], rhs := [.head q₁ T₁.head] }, ?_,
                [.leftEnd] ++ ls.reverse.map .sym, rs.map .sym ++ [.rightEnd],
                by simp [List.append_assoc], by simp [List.append_assoc]⟩
            simp only [tmToSemiThue, List.mem_append, List.mem_flatMap, Finset.mem_toList,
              Finset.mem_univ, true_and]
            exact Or.inl (Or.inr ⟨q₁, T₁.head, by simp [hfn]⟩)
          | move d =>
            cases d with
            | right =>
              cases rs with
              | nil =>
                have hT₂ : T₁.move .right = Tape.mk₂ (T₁.head :: ls) [M.blank] := by
                  rw [hT₁]; exact tape_mk₂_move_right_nil ls T₁.head
                have hhd₂ : (T₁.move .right).head = M.blank := by
                  rw [hT₂]; simp [Tape.mk₂, Tape.mk'_head]
                have hd₂ := ih (T₁.head :: ls) [] (by simpa [hhd₂] using hT₂)
                rw [hhd₂] at hd₂
                refine SemiThueDerives.step hd₂
                  ⟨{ lhs := [.sym T₁.head, .head q₂ M.blank, .rightEnd],
                     rhs := [.head q₁ T₁.head, .rightEnd] }, ?_,
                    [.leftEnd] ++ ls.reverse.map .sym, [],
                    by simp [List.reverse_cons, List.map_append, List.append_assoc],
                    by simp [List.append_assoc]⟩
                simp only [tmToSemiThue, List.mem_append, List.mem_flatMap, Finset.mem_toList,
                  Finset.mem_univ, true_and]
                exact Or.inl (Or.inr ⟨q₁, T₁.head, by simp [hfn]⟩)
              | cons c rs' =>
                have hT₂ : T₁.move .right = Tape.mk₂ (T₁.head :: ls) (c :: rs') := by
                  rw [hT₁]; exact tape_mk₂_move_right_cons ls T₁.head c rs'
                have hhd₂ : (T₁.move .right).head = c := by
                  rw [hT₂]; simp [Tape.mk₂, Tape.mk'_head]
                have hd₂ := ih (T₁.head :: ls) rs' (by simpa [hhd₂] using hT₂)
                rw [hhd₂] at hd₂
                refine SemiThueDerives.step hd₂
                  ⟨{ lhs := [.sym T₁.head, .head q₂ c],
                     rhs := [.head q₁ T₁.head, .sym c] }, ?_,
                    [.leftEnd] ++ ls.reverse.map .sym, rs'.map .sym ++ [.rightEnd],
                    by simp [List.reverse_cons, List.map_append, List.append_assoc],
                    by simp [List.append_assoc]⟩
                simp only [tmToSemiThue, List.mem_append, List.mem_flatMap, Finset.mem_toList,
                  Finset.mem_univ, true_and]
                exact Or.inl (Or.inr ⟨q₁, T₁.head, by simp [hfn]⟩)
            | left =>
              cases ls with
              | nil =>
                have hT₂ : T₁.move .left = Tape.mk₂ [] (M.blank :: T₁.head :: rs) := by
                  rw [hT₁]; exact tape_mk₂_move_left_nil T₁.head rs
                have hhd₂ : (T₁.move .left).head = M.blank := by
                  rw [hT₂]; simp [Tape.mk₂, Tape.mk'_head]
                have hd₂ := ih [] (T₁.head :: rs) (by simpa [hhd₂] using hT₂)
                rw [hhd₂] at hd₂
                refine SemiThueDerives.step hd₂
                  ⟨{ lhs := [.leftEnd, .head q₂ M.blank, .sym T₁.head],
                     rhs := [.leftEnd, .head q₁ T₁.head] }, ?_,
                    [], rs.map .sym ++ [.rightEnd],
                    by simp,
                    by simp⟩
                simp only [tmToSemiThue, List.mem_append, List.mem_flatMap, Finset.mem_toList,
                  Finset.mem_univ, true_and]
                exact Or.inl (Or.inr ⟨q₁, T₁.head, by simp [hfn]⟩)
              | cons c ls' =>
                have hT₂ : T₁.move .left = Tape.mk₂ ls' (c :: T₁.head :: rs) := by
                  rw [hT₁]; exact tape_mk₂_move_left_cons c ls' T₁.head rs
                have hhd₂ : (T₁.move .left).head = c := by
                  rw [hT₂]; simp [Tape.mk₂, Tape.mk'_head]
                have hd₂ := ih ls' (T₁.head :: rs) (by simpa [hhd₂] using hT₂)
                rw [hhd₂] at hd₂
                refine SemiThueDerives.step hd₂
                  ⟨{ lhs := [.head q₂ c, .sym T₁.head],
                     rhs := [.sym c, .head q₁ T₁.head] }, ?_,
                    [.leftEnd] ++ ls'.reverse.map .sym, rs.map .sym ++ [.rightEnd],
                    by simp [List.append_assoc],
                    by simp [List.reverse_cons, List.map_append, List.append_assoc]⟩
                simp only [tmToSemiThue, List.mem_append, List.mem_flatMap, Finset.mem_toList,
                  Finset.mem_univ, true_and]
                exact Or.inl (Or.inr ⟨q₁, T₁.head, by simp [hfn]⟩)
    -- Apply `hback` to `TM0.init (w.map M.inSym)` and scan out `w.map term`.
    cases w with
    | nil =>
      have hT0 : (TM0.init ([] : List M.TapeSym) : TM0.Cfg M.TapeSym M.State).Tape =
          Tape.mk₂ [] [M.blank] := by
        change Tape.mk₂ [] [] = Tape.mk₂ [] ([] ++ [default])
        exact (tape_mk₂_append_blank_right ([] : List M.TapeSym) []).symm
      have hhd0 : (TM0.init ([] : List M.TapeSym) : TM0.Cfg M.TapeSym M.State).Tape.head = M.blank :=
        rfl
      have hinit := hback (TM0.init []) hreach [] [] (by rw [hhd0]; exact hT0)
      rw [hhd0] at hinit
      refine SemiThueDerives.step hinit
        ⟨{ lhs := [.leftEnd, .head M.initState M.blank, .rightEnd], rhs := [] },
          by simp [tmToSemiThue], [], [], rfl, rfl⟩
    | cons a w' =>
      have hT0 : (TM0.init ((a :: w').map M.inSym) : TM0.Cfg M.TapeSym M.State).Tape =
          Tape.mk₂ [] (M.inSym a :: w'.map M.inSym) := rfl
      have hhd0 : (TM0.init ((a :: w').map M.inSym) : TM0.Cfg M.TapeSym M.State).Tape.head =
          M.inSym a := rfl
      have hinit := hback (TM0.init ((a :: w').map M.inSym)) hreach [] (w'.map M.inSym)
        (by rw [hhd0]; exact hT0)
      rw [hhd0] at hinit
      have hs1 : SemiThueDerives (tmToSemiThue M)
          ([a].map .term ++ [.scan] ++ (w'.map M.inSym).map .sym ++ [.rightEnd]) :=
        SemiThueDerives.step hinit
          ⟨{ lhs := [.leftEnd, .head M.initState (M.inSym a)], rhs := [.term a, .scan] },
            by simp [tmToSemiThue], [], (w'.map M.inSym).map .sym ++ [.rightEnd],
            rfl, rfl⟩
      have hs2 := semiThueDerives_of_reach hs1 (tmToSemiThue_scan_sweep M [a] w')
      exact SemiThueDerives.step hs2
        ⟨{ lhs := [.scan, .rightEnd], rhs := [] },
          by simp [tmToSemiThue], (a :: w').map .term, [],
          by simp, by simp⟩

/-- Every Turing-machine-accepted language is a Semi-Thue language (`TM ⊆ SemiThue`). -/
theorem isTMLang_to_isSemiThueLang {Γ : Type} [Fintype Γ] [DecidableEq Γ] {L : Set (List Γ)}
    (h : IsTMLang L) : IsSemiThueLang L := by
  rcases h with ⟨M, hM⟩
  refine ⟨TMSimSym Γ M.State M.TapeSym, inferInstance, inferInstance, .term, tmToSemiThue M,
    fun _ _ h' => TMSimSym.term.inj h', fun w => (hM w).trans (tmToSemiThue_derives_iff M w).symm⟩

/-- Direct compilation of a finite-state Turing machine into a Post Normal System generating the
exact same language. -/
noncomputable def tmToNormal {Γ : Type} [Fintype Γ] [DecidableEq Γ] (M : FinTM Γ) :
    PostNormalSys (PostPrimedSym (Option (TMSimSym Γ M.State M.TapeSym))) :=
  semiThueToNormal (tmToSemiThue M)

/-- Every Turing-machine-accepted language is generated by a Post Normal System. -/
theorem isTMLang_to_isPostNormalLang {Γ : Type} [Fintype Γ] [DecidableEq Γ] {L : Set (List Γ)}
    (h : IsTMLang L) : IsPostNormalLang L :=
  isSemiThueLang_to_isPostNormalLang (isTMLang_to_isSemiThueLang h)

/-! ## Section 3: `REPred → FinTM` via Mathlib `PartrecToTM2` + Input Preprocessor -/

/-- Prefix-free unary-per-symbol bit code for an indexed symbol `a : Γ` under `e : Γ ≃ Fin k`. -/
def symBits {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) (a : Γ) : List Bool :=
  List.replicate (e a).1 false ++ [true]

/-- Encode a word `w : List Γ` as a bit list by concatenating `symBits e` over `w.reverse`. -/
def wordBits {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) (w : List Γ) : List Bool :=
  w.reverse.flatMap (symBits e)

/-- Convert a list of bits (LSB-first) with a sentinel MSB `1` into a `PosNum`. -/
def posNumOfBits : List Bool → PosNum
  | [] => PosNum.one
  | false :: bs => PosNum.bit0 (posNumOfBits bs)
  | true :: bs => PosNum.bit1 (posNumOfBits bs)

/-- Convert a list of bits (LSB-first) with a sentinel MSB `1` into a natural number. -/
def bitsToNat : List Bool → Nat
  | [] => 1
  | false :: bs => 2 * bitsToNat bs
  | true :: bs => 2 * bitsToNat bs + 1

/-- Injective, primitive-recursive natural-number encoding of words `w : List Γ` aligned with
Mathlib's `PartrecToTM2.trNat`. -/
def wordNat {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) (w : List Γ) : Nat :=
  bitsToNat (wordBits e w)

private theorem posNumOfBits_toNat (bs : List Bool) :
    ((posNumOfBits bs : PosNum) : Nat) = bitsToNat bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [posNumOfBits, bitsToNat, PosNum.cast_bit0, PosNum.cast_bit1, ih] <;> omega

private theorem trNat_bitsToNat (bs : List Bool) :
    PartrecToTM2.trNat (bitsToNat bs) =
      bs.map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) ++
        [PartrecToTM2.Γ'.bit1] := by
  have hcast : (bitsToNat bs : Num) = Num.pos (posNumOfBits bs) := by
    rw [← posNumOfBits_toNat bs, PosNum.cast_to_nat, PosNum.cast_to_num]
  rw [PartrecToTM2.trNat, hcast, PartrecToTM2.trNum]
  clear hcast
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp [posNumOfBits, PartrecToTM2.trPosNum, ih]
    · simp [posNumOfBits, PartrecToTM2.trPosNum, ih]

private theorem bitsToNat_injective : Function.Injective bitsToNat := by
  intro bs₁ bs₂ h
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons b₂ bs₂' =>
      have hpos : 1 ≤ bitsToNat bs₂' := by
        clear h
        induction bs₂' with
        | nil => exact Nat.le_refl 1
        | cons b tl ih =>
          cases b
          · simp only [bitsToNat]; omega
          · simp only [bitsToNat]; omega
      cases b₂
      · simp only [bitsToNat] at h; omega
      · simp only [bitsToNat] at h; omega
  | cons b₁ bs₁' ih =>
    cases bs₂ with
    | nil =>
      have hpos : 1 ≤ bitsToNat bs₁' := by
        clear h ih
        induction bs₁' with
        | nil => exact Nat.le_refl 1
        | cons b tl ih' =>
          cases b
          · simp only [bitsToNat]; omega
          · simp only [bitsToNat]; omega
      cases b₁
      · simp only [bitsToNat] at h; omega
      · simp only [bitsToNat] at h; omega
    | cons b₂ bs₂' =>
      cases b₁ <;> cases b₂ <;> simp [bitsToNat] at h
      · exact congrArg (false :: ·) (ih (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih (by omega))

private theorem symBits_flatMap_injective {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) :
    Function.Injective (fun w : List Γ => w.flatMap (symBits e)) := by
  have hprefix : ∀ {m₁ m₂ : Nat} {t₁ t₂ : List Bool},
      List.replicate m₁ false ++ true :: t₁ = List.replicate m₂ false ++ true :: t₂ →
      m₁ = m₂ ∧ t₁ = t₂ := by
    intro m₁
    induction m₁ with
    | zero =>
      intro m₂ t₁ t₂ h
      cases m₂ with
      | zero => simpa using h
      | succ m₂' => simp [List.replicate_succ] at h
    | succ m₁' ih =>
      intro m₂ t₁ t₂ h
      cases m₂ with
      | zero => simp [List.replicate_succ] at h
      | succ m₂' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨hm, ht⟩ := ih h
        exact ⟨congrArg Nat.succ hm, ht⟩
  intro w₁ w₂ h
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons a₂ w₂' =>
      simp [symBits] at h
  | cons a₁ w₁' ih =>
    cases w₂ with
    | nil =>
      simp [symBits] at h
    | cons a₂ w₂' =>
      simp only [List.flatMap_cons, symBits, List.append_assoc, List.singleton_append] at h
      obtain ⟨hval, htl⟩ := hprefix h
      have ha : a₁ = a₂ := e.injective (Fin.ext hval)
      subst ha
      exact congrArg (a₁ :: ·) (ih htl)

private theorem wordNat_injective {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) :
    Function.Injective (wordNat e) := by
  intro w₁ w₂ h
  have hbits : wordBits e w₁ = wordBits e w₂ := bitsToNat_injective h
  have hrev : w₁.reverse = w₂.reverse := symBits_flatMap_injective e hbits
  exact List.reverse_injective hrev

private theorem primrec_bitsToNat : Primrec bitsToNat := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × Nat) =>
      cond p.1 (2 * p.2 + 1) (2 * p.2)) := by
    refine Primrec.cond (Primrec.fst.comp Primrec.snd) ?_ ?_
    · exact Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 1)
    · exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  have hfold : Primrec (fun bs : List Bool =>
      bs.foldr (fun b acc => cond b (2 * acc + 1) (2 * acc)) 1) :=
    Primrec.list_foldr Primrec.id (Primrec.const 1) hstep
  refine hfold.of_eq fun bs => ?_
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [List.foldr_cons, Bool.cond_false, bitsToNat]; rw [ih]
    · simp only [List.foldr_cons, Bool.cond_true, bitsToNat]; rw [ih]

private theorem primrec_wordNat {Γ : Type} [Fintype Γ] [Primcodable Γ]
    {k : Nat} (e : Γ ≃ Fin k) : Primrec (wordNat e) := by
  have hsb : Primrec (symBits e) := Primrec.dom_finite (symBits e)
  have hwb : Primrec (wordBits e) :=
    Primrec.list_flatMap Primrec.list_reverse (hsb.comp Primrec.snd)
  exact primrec_bitsToNat.comp hwb

/-- Tape symbol type of Mathlib's `TM2to1` compilation of `PartrecToTM2`. -/
private abbrev M0TapeSym : Type :=
  TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

/-- Lift a `PartrecToTM2.Γ'` symbol on the `main` stack into an `M0TapeSym` cell. -/
private def mkMainSym (isBot : Bool) (g : PartrecToTM2.Γ') : M0TapeSym :=
  (isBot, Function.update (fun _ => none) PartrecToTM2.K'.main (some g))

private theorem mkMainSym_ne_default (isBot : Bool) (g : PartrecToTM2.Γ') :
    mkMainSym isBot g ≠ default := by
  intro h
  have h2 := congrArg (fun x : M0TapeSym => x.2 PartrecToTM2.K'.main) h
  simp [mkMainSym] at h2

/-- Output tape segment written by the finite-state preprocessor for one input symbol `a : Γ`. -/
private def symTapeOut {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) (a : Γ) : List M0TapeSym :=
  (symBits e a).reverse.map fun b =>
    mkMainSym false (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)

private theorem symTapeOut_length {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) (a : Γ) :
    (symTapeOut e a).length = (e a).1 + 1 := by
  simp [symTapeOut, symBits]

private theorem symTapeOut_ne_default {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) (a : Γ) :
    ∀ s ∈ symTapeOut e a, s ≠ default := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
  exact mkMainSym_ne_default false _

private theorem trInit_wordNat_eq {Γ : Type} {k : Nat} (e : Γ ≃ Fin k) (w : List Γ) :
    TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [wordNat e w]) =
      mkMainSym true PartrecToTM2.Γ'.cons ::
        mkMainSym false PartrecToTM2.Γ'.bit1 ::
        w.flatMap (symTapeOut e) := by
  have htr : PartrecToTM2.trList [wordNat e w] =
      (wordBits e w).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) ++
        [PartrecToTM2.Γ'.bit1, PartrecToTM2.Γ'.cons] := by
    simp [PartrecToTM2.trList, wordNat, trNat_bitsToNat, List.append_assoc]
  have hrev : (PartrecToTM2.trList [wordNat e w]).reverse =
      PartrecToTM2.Γ'.cons :: PartrecToTM2.Γ'.bit1 ::
        w.flatMap (fun a => (symBits e a).reverse.map
          (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)) := by
    rw [htr, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, true_and]
    rw [← List.map_reverse, wordBits, List.reverse_flatMap, List.reverse_reverse, List.map_flatMap]
    rfl
  unfold TM2to1.trInit
  rw [hrev]
  change mkMainSym true PartrecToTM2.Γ'.cons ::
      mkMainSym false PartrecToTM2.Γ'.bit1 ::
      (w.flatMap (fun a => (symBits e a).reverse.map
        (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0))).map
        (mkMainSym false) = _
  congr 2
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  simp only [symTapeOut, List.map_map]
  rfl

private instance instFintypePartrecK' : Fintype PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | ⟨0, _⟩ => .main
        | ⟨1, _⟩ => .rev
        | ⟨2, _⟩ => .aux
        | ⟨3, _⟩ => .stack
      invFun := fun
        | .main => ⟨0, by omega⟩
        | .rev => ⟨1, by omega⟩
        | .aux => ⟨2, by omega⟩
        | .stack => ⟨3, by omega⟩
      left_inv := fun ⟨k, hk⟩ => by
        match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      right_inv := fun k => by cases k <;> rfl }

private instance instDecEqM0TapeSym : DecidableEq M0TapeSym :=
  letI : DecidableEq (∀ _ : PartrecToTM2.K', Option PartrecToTM2.Γ') :=
    Fintype.decidablePiFintype
  inferInstanceAs (DecidableEq (Bool × (∀ _ : PartrecToTM2.K', Option PartrecToTM2.Γ')))

private instance instFintypeM0TapeSym : Fintype M0TapeSym :=
  @instFintypeProd Bool (∀ _ : PartrecToTM2.K', Option PartrecToTM2.Γ') _ inferInstance

private instance instInhabitedPrepTape {Γ : Type} : Inhabited (M0TapeSym ⊕ Γ) :=
  ⟨Sum.inl default⟩

/-- Control states for the finite-state left-growing input-encoding preprocessor followed by the
compiled finite-support `TM0` machine over `Q0`. -/
private inductive PrepState (Γ Q0 : Type) {k : Nat} (e : Γ ≃ Fin k) where
  | seekRight
  | pickLast
  | stepLeftAfterErase (a : Γ)
  | carryLeft (a : Γ)
  | writeSym (a : Γ) (idx : Fin ((e a).1 + 1))
  | moveLeftForWrite (a : Γ) (idx : Fin ((e a).1 + 1))
  | goToLeftmost
  | moveLeftForCons
  | writeCons
  | runTM0 (q : Q0)
  deriving DecidableEq

private instance instInhabitedPrepState {Γ Q0 : Type} {k : Nat} (e : Γ ≃ Fin k) :
    Inhabited (PrepState Γ Q0 e) :=
  ⟨.seekRight⟩

private instance instFintypePrepState {Γ Q0 : Type} {k : Nat} (e : Γ ≃ Fin k)
    [Fintype Γ] [Fintype Q0] : Fintype (PrepState Γ Q0 e) :=
  Fintype.ofEquiv (Fin 5 ⊕ Γ ⊕ Γ ⊕ (Sigma fun a : Γ => Fin ((e a).1 + 1)) ⊕
      (Sigma fun a : Γ => Fin ((e a).1 + 1)) ⊕ Q0)
    { toFun := fun
        | .inl ⟨0, _⟩ => .seekRight
        | .inl ⟨1, _⟩ => .pickLast
        | .inl ⟨2, _⟩ => .goToLeftmost
        | .inl ⟨3, _⟩ => .moveLeftForCons
        | .inl ⟨4, _⟩ => .writeCons
        | .inr (.inl a) => .stepLeftAfterErase a
        | .inr (.inr (.inl a)) => .carryLeft a
        | .inr (.inr (.inr (.inl ⟨a, idx⟩))) => .writeSym a idx
        | .inr (.inr (.inr (.inr (.inl ⟨a, idx⟩)))) => .moveLeftForWrite a idx
        | .inr (.inr (.inr (.inr (.inr q)))) => .runTM0 q
      invFun := fun
        | .seekRight => .inl ⟨0, by omega⟩
        | .pickLast => .inl ⟨1, by omega⟩
        | .goToLeftmost => .inl ⟨2, by omega⟩
        | .moveLeftForCons => .inl ⟨3, by omega⟩
        | .writeCons => .inl ⟨4, by omega⟩
        | .stepLeftAfterErase a => .inr (.inl a)
        | .carryLeft a => .inr (.inr (.inl a))
        | .writeSym a idx => .inr (.inr (.inr (.inl ⟨a, idx⟩)))
        | .moveLeftForWrite a idx => .inr (.inr (.inr (.inr (.inl ⟨a, idx⟩))))
        | .runTM0 q => .inr (.inr (.inr (.inr (.inr q))))
      left_inv := fun x => by
        rcases x with ⟨j, hj⟩ | a | a | ⟨a, idx⟩ | ⟨a, idx⟩ | q
        · match j, hj with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Construct a `FinTM Γ` that runs a finite-state preprocessor encoding `w : List Γ` into
`TM2to1.trInit K'.main (trList [wordNat e w])`, then executes the finitely-supported `TM0`
machine `(M0, S0)`. -/
private def prepStepFn {Γ Q0 : Type} [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (qInit0 : Q0) (step0 : TM0.Machine M0TapeSym Q0) :
    TM0.Machine (M0TapeSym ⊕ Γ) (PrepState Γ Q0 e) := fun st cell =>
  let bit1Cell : M0TapeSym := mkMainSym false PartrecToTM2.Γ'.bit1
  let consCell : M0TapeSym := mkMainSym true PartrecToTM2.Γ'.cons
  match st with
  | .seekRight =>
    match cell with
    | .inl s =>
      if s = default then some (.pickLast, .move .left)
      else some (.seekRight, .move .right)
    | .inr _ => some (.seekRight, .move .right)
  | .pickLast =>
    match cell with
    | .inr a => some (.stepLeftAfterErase a, .write (.inl default))
    | .inl s =>
      if s = default then some (.moveLeftForCons, .write (.inl bit1Cell))
      else some (.goToLeftmost, .move .left)
  | .stepLeftAfterErase a =>
    some (.carryLeft a, .move .left)
  | .carryLeft a =>
    match cell with
    | .inl s =>
      if s = default then
        some (.writeSym a ⟨(e a).1, Nat.lt_succ_self _⟩, .write (.inl default))
      else some (.carryLeft a, .move .left)
    | .inr _ => some (.carryLeft a, .move .left)
  | .writeSym a idx =>
    let outSym : M0TapeSym := (symTapeOut e a)[idx.1]'(by rw [symTapeOut_length]; exact idx.2)
    match idx with
    | ⟨0, _⟩ => some (.seekRight, .write (.inl outSym))
    | ⟨j + 1, hj⟩ =>
      some (.moveLeftForWrite a ⟨j, Nat.lt_of_succ_lt hj⟩, .write (.inl outSym))
  | .moveLeftForWrite a idx =>
    some (.writeSym a idx, .move .left)
  | .goToLeftmost =>
    match cell with
    | .inl s =>
      if s = default then some (.moveLeftForCons, .write (.inl bit1Cell))
      else some (.goToLeftmost, .move .left)
    | .inr _ => some (.goToLeftmost, .move .left)
  | .moveLeftForCons =>
    some (.writeCons, .move .left)
  | .writeCons =>
    some (.runTM0 qInit0, .write (.inl consCell))
  | .runTM0 q =>
    let s : M0TapeSym := match cell with | .inl a0 => a0 | .inr _ => default
    (step0 q s).map fun (q', act) =>
      (.runTM0 q', match act with
        | .move d => .move d
        | .write b => .write (.inl b))

private noncomputable def buildPrepTM {Γ Q0 : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q0] [DecidableEq Q0] [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (qInit0 : Q0) (step0 : TM0.Machine M0TapeSym Q0) : FinTM Γ :=
  { State := PrepState Γ Q0 e
    stateFintype := instFintypePrepState e
    stateDecEq := inferInstance
    TapeSym := M0TapeSym ⊕ Γ
    tapeFintype := inferInstance
    tapeDecEq := inferInstance
    blank := Sum.inl default
    inSym := Sum.inr
    inSym_injective := fun _ _ h => Sum.inr.inj h
    inSym_ne_blank := fun _ h => by cases h
    initState := .seekRight
    stepFn := prepStepFn e qInit0 step0 }

private theorem buildPrepTM_seekRight {Γ Q0 : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q0] [DecidableEq Q0] [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (qInit0 : Q0) (step0 : TM0.Machine M0TapeSym Q0)
    (pre suf : List (M0TapeSym ⊕ Γ))
    (hsuf : ∀ c ∈ suf, c ≠ Sum.inl default) :
        TM0.Reaches (prepStepFn e qInit0 step0)
      ⟨.seekRight, Tape.mk₂ pre suf⟩
      ⟨.seekRight, Tape.mk₂ (suf.reverse ++ pre) []⟩ := by
    induction suf generalizing pre with
  | nil => exact Relation.ReflTransGen.refl
  | cons c suf' ih =>
    have hc : c ≠ Sum.inl default := hsuf c List.mem_cons_self
    have hstep : TM0.step (prepStepFn e qInit0 step0) ⟨.seekRight, Tape.mk₂ pre (c :: suf')⟩ =
        some ⟨.seekRight, Tape.mk₂ (c :: pre) suf'⟩ := by
      have hmv : (Tape.mk₂ pre (c :: suf')).move .right = Tape.mk₂ (c :: pre) suf' := by
        cases suf' with
        | nil =>
          exact (tape_mk₂_move_right_nil pre c).trans (by
            simpa using tape_mk₂_append_blank_right (c :: pre) [])
        | cons d rest => exact tape_mk₂_move_right_cons pre c d rest
      cases c with
      | inl s =>
        have hne : s ≠ default := fun h => hc (congrArg Sum.inl h)
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .right)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, hne]) hmv
      | inr a =>
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .right)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) hmv
    refine Relation.ReflTransGen.head hstep ?_
    have hih := ih (c :: pre) (fun x hx => hsuf x (List.mem_cons_of_mem _ hx))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact hih

private theorem buildPrepTM_carryLeft {Γ Q0 : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q0] [DecidableEq Q0] [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (qInit0 : Q0) (step0 : TM0.Machine M0TapeSym Q0)
    (a : Γ) (xs : List (M0TapeSym ⊕ Γ)) (c : M0TapeSym ⊕ Γ) (suf : List (M0TapeSym ⊕ Γ))
    (hxs : ∀ x ∈ xs, x ≠ Sum.inl default) (hc : c ≠ Sum.inl default) :
        TM0.Reaches (prepStepFn e qInit0 step0)
      ⟨.carryLeft a, Tape.mk₂ xs (c :: suf)⟩
      ⟨.carryLeft a, Tape.mk₂ [] (Sum.inl default :: (xs.reverse ++ c :: suf))⟩ := by
    induction xs generalizing c suf with
  | nil =>
    have hstep : TM0.step (prepStepFn e qInit0 step0) ⟨.carryLeft a, Tape.mk₂ [] (c :: suf)⟩ =
        some ⟨.carryLeft a, Tape.mk₂ [] (Sum.inl default :: (c :: suf))⟩ := by
      have hmv : (Tape.mk₂ [] (c :: suf)).move .left = Tape.mk₂ [] (Sum.inl default :: (c :: suf)) :=
        tape_mk₂_move_left_nil c suf
      cases c with
      | inl s =>
        have hne : s ≠ default := fun h => hc (congrArg Sum.inl h)
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, hne]) hmv
      | inr b =>
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) hmv
    exact Relation.ReflTransGen.single (by simpa using hstep)
  | cons d xs' ih =>
    have hd : d ≠ Sum.inl default := hxs d List.mem_cons_self
    have hstep : TM0.step (prepStepFn e qInit0 step0) ⟨.carryLeft a, Tape.mk₂ (d :: xs') (c :: suf)⟩ =
        some ⟨.carryLeft a, Tape.mk₂ xs' (d :: c :: suf)⟩ := by
      have hmv : (Tape.mk₂ (d :: xs') (c :: suf)).move .left = Tape.mk₂ xs' (d :: c :: suf) :=
        tape_mk₂_move_left_cons d xs' c suf
      cases c with
      | inl s =>
        have hne : s ≠ default := fun h => hc (congrArg Sum.inl h)
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, hne]) hmv
      | inr b =>
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) hmv
    refine Relation.ReflTransGen.head hstep ?_
    have hih := ih d (c :: suf) (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hd
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact hih

private theorem buildPrepTM_goToLeftmost {Γ Q0 : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q0] [DecidableEq Q0] [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (qInit0 : Q0) (step0 : TM0.Machine M0TapeSym Q0)
    (xs : List (M0TapeSym ⊕ Γ)) (c : M0TapeSym ⊕ Γ) (suf : List (M0TapeSym ⊕ Γ))
    (hxs : ∀ x ∈ xs, x ≠ Sum.inl default) (hc : c ≠ Sum.inl default) :
        TM0.Reaches (prepStepFn e qInit0 step0)
      ⟨.goToLeftmost, Tape.mk₂ xs (c :: suf)⟩
      ⟨.goToLeftmost, Tape.mk₂ [] (Sum.inl default :: (xs.reverse ++ c :: suf))⟩ := by
    induction xs generalizing c suf with
  | nil =>
    have hstep : TM0.step (prepStepFn e qInit0 step0) ⟨.goToLeftmost, Tape.mk₂ [] (c :: suf)⟩ =
        some ⟨.goToLeftmost, Tape.mk₂ [] (Sum.inl default :: (c :: suf))⟩ := by
      have hmv : (Tape.mk₂ [] (c :: suf)).move .left = Tape.mk₂ [] (Sum.inl default :: (c :: suf)) :=
        tape_mk₂_move_left_nil c suf
      cases c with
      | inl s =>
        have hne : s ≠ default := fun h => hc (congrArg Sum.inl h)
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, hne]) hmv
      | inr b =>
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) hmv
    exact Relation.ReflTransGen.single (by simpa using hstep)
  | cons d xs' ih =>
    have hd : d ≠ Sum.inl default := hxs d List.mem_cons_self
    have hstep : TM0.step (prepStepFn e qInit0 step0) ⟨.goToLeftmost, Tape.mk₂ (d :: xs') (c :: suf)⟩ =
        some ⟨.goToLeftmost, Tape.mk₂ xs' (d :: c :: suf)⟩ := by
      have hmv : (Tape.mk₂ (d :: xs') (c :: suf)).move .left = Tape.mk₂ xs' (d :: c :: suf) :=
        tape_mk₂_move_left_cons d xs' c suf
      cases c with
      | inl s =>
        have hne : s ≠ default := fun h => hc (congrArg Sum.inl h)
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, hne]) hmv
      | inr b =>
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) hmv
    refine Relation.ReflTransGen.head hstep ?_
    have hih := ih d (c :: suf) (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hd
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact hih

private theorem buildPrepTM_writeSym {Γ Q0 : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q0] [DecidableEq Q0] [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (qInit0 : Q0) (step0 : TM0.Machine M0TapeSym Q0)
    (a : Γ) (m : Nat) :
    ∀ (hm : m < (e a).1 + 1) (suf : List (M0TapeSym ⊕ Γ)),
      TM0.Reaches (prepStepFn e qInit0 step0)
        ⟨.writeSym a ⟨m, hm⟩, Tape.mk₂ [] (Sum.inl default :: suf)⟩
        ⟨.seekRight, Tape.mk₂ [] (((symTapeOut e a).take (m + 1)).map Sum.inl ++ suf)⟩ := by
    induction m with
  | zero =>
    intro hm suf
    have hlen : 0 < (symTapeOut e a).length := by rw [symTapeOut_length]; exact hm
    let s0 : M0TapeSym := (symTapeOut e a)[0]'hlen
    have hstep : TM0.step (prepStepFn e qInit0 step0)
        ⟨.writeSym a ⟨0, hm⟩, Tape.mk₂ [] (Sum.inl default :: suf)⟩ =
        some ⟨.seekRight, Tape.mk₂ [] (Sum.inl s0 :: suf)⟩ := by
      exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.write (.inl s0))
        (by simp [prepStepFn, s0]) (tape_mk₂_write _ _ _ _)
    have htake : ((symTapeOut e a).take 1).map Sum.inl ++ suf = Sum.inl s0 :: suf := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp [s0]
    rw [htake]
    exact Relation.ReflTransGen.single hstep
  | succ j ih =>
    intro hj suf
    have hlen : j + 1 < (symTapeOut e a).length := by rw [symTapeOut_length]; exact hj
    let sj : M0TapeSym := (symTapeOut e a)[j + 1]'hlen
    have hstep1 : TM0.step (prepStepFn e qInit0 step0)
        ⟨.writeSym a ⟨j + 1, hj⟩, Tape.mk₂ [] (Sum.inl default :: suf)⟩ =
        some ⟨.moveLeftForWrite a ⟨j, Nat.lt_of_succ_lt hj⟩, Tape.mk₂ [] (Sum.inl sj :: suf)⟩ := by
      exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.write (.inl sj))
        (by simp [prepStepFn, sj]) (tape_mk₂_write _ _ _ _)
    have hstep2 : TM0.step (prepStepFn e qInit0 step0)
        ⟨.moveLeftForWrite a ⟨j, Nat.lt_of_succ_lt hj⟩, Tape.mk₂ [] (Sum.inl sj :: suf)⟩ =
        some ⟨.writeSym a ⟨j, Nat.lt_of_succ_lt hj⟩,
          Tape.mk₂ [] (Sum.inl default :: Sum.inl sj :: suf)⟩ := by
      exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
        (by simp [prepStepFn]) (tape_mk₂_move_left_nil _ _)
    have hrest := ih (Nat.lt_of_succ_lt hj) (Sum.inl sj :: suf)
    have htake : ((symTapeOut e a).take (j + 1)).map Sum.inl ++ (Sum.inl sj :: suf) =
        ((symTapeOut e a).take (j + 2)).map Sum.inl ++ suf := by
      have ht : (symTapeOut e a).take (j + 2) = (symTapeOut e a).take (j + 1) ++ [sj] :=
        List.take_succ_eq_append_getElem hlen
      rw [ht]
      simp
    rw [htake] at hrest
    exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.head hstep2 hrest)

private theorem buildPrepTM_finish_from_blank {Γ Q0 : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q0] [DecidableEq Q0] [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (qInit0 : Q0) (step0 : TM0.Machine M0TapeSym Q0)
    (suf : List M0TapeSym) :
    TM0.Reaches (prepStepFn e qInit0 step0)
      ⟨.moveLeftForCons, Tape.mk₂ [] (Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1) :: suf.map Sum.inl)⟩
      ⟨.runTM0 qInit0, Tape.mk₁ ((mkMainSym true PartrecToTM2.Γ'.cons ::
        mkMainSym false PartrecToTM2.Γ'.bit1 :: suf).map Sum.inl)⟩ := by
  have hstep1 : TM0.step (prepStepFn e qInit0 step0)
      ⟨.moveLeftForCons, Tape.mk₂ [] (Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1) :: suf.map Sum.inl)⟩ =
      some ⟨.writeCons, Tape.mk₂ [] (Sum.inl default :: Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1) ::
        suf.map Sum.inl)⟩ := by
    exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
      (by simp [prepStepFn]) (tape_mk₂_move_left_nil _ _)
  have hstep2 : TM0.step (prepStepFn e qInit0 step0)
      ⟨.writeCons, Tape.mk₂ [] (Sum.inl default :: Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1) ::
        suf.map Sum.inl)⟩ =
      some ⟨.runTM0 qInit0, Tape.mk₁ ((mkMainSym true PartrecToTM2.Γ'.cons ::
        mkMainSym false PartrecToTM2.Γ'.bit1 :: suf).map Sum.inl)⟩ := by
    have hwr : (Tape.mk₂ ([] : List (M0TapeSym ⊕ Γ))
        (Sum.inl default :: Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1) ::
          suf.map Sum.inl)).write (Sum.inl (mkMainSym true PartrecToTM2.Γ'.cons)) =
        Tape.mk₁ ((mkMainSym true PartrecToTM2.Γ'.cons ::
          mkMainSym false PartrecToTM2.Γ'.bit1 :: suf).map Sum.inl) := by
      simpa [Tape.mk₁] using tape_mk₂_write ([] : List (M0TapeSym ⊕ Γ)) (Sum.inl default)
        (Sum.inl (mkMainSym true PartrecToTM2.Γ'.cons))
        (Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1) :: suf.map Sum.inl)
    exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _
      (.write (.inl (mkMainSym true PartrecToTM2.Γ'.cons))) (by simp [prepStepFn]) hwr
  exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)

private theorem buildPrepTM_loop {Γ Q0 : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q0] [DecidableEq Q0] [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (qInit0 : Q0) (step0 : TM0.Machine M0TapeSym Q0)
    (remIn : List Γ) (outList : List M0TapeSym)
    (hout : ∀ s ∈ outList, s ≠ default) :
        TM0.Reaches (prepStepFn e qInit0 step0)
      ⟨.seekRight, Tape.mk₁ (outList.map Sum.inl ++ remIn.map Sum.inr)⟩
      ⟨.runTM0 qInit0, Tape.mk₁ ((mkMainSym true PartrecToTM2.Γ'.cons ::
        mkMainSym false PartrecToTM2.Γ'.bit1 :: (remIn.flatMap (symTapeOut e) ++ outList)).map Sum.inl)⟩ := by
    induction remIn using List.reverseRecOn generalizing outList with
  | nil =>
    have hnb : ∀ c ∈ outList.map (Sum.inl (β := Γ)), c ≠ Sum.inl default := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
      exact fun h => hout s hs (Sum.inl.inj h)
    have h1 := buildPrepTM_seekRight e qInit0 step0 [] (outList.map Sum.inl) hnb
    -- At `⟨.seekRight, Tape.mk₂ ((outList.map Sum.inl).reverse) []⟩`, head is blank -> `pickLast` moves left.
    cases outList using List.reverseRecOn with
    | nil =>
      have hstep1 : TM0.step (prepStepFn e qInit0 step0) ⟨.seekRight, Tape.mk₂ [] []⟩ =
          some ⟨.pickLast, Tape.mk₂ [] []⟩ := by
        have hmv : (Tape.mk₂ ([] : List (M0TapeSym ⊕ Γ)) []).move .left = Tape.mk₂ [] [] := by
          have h0 : Tape.mk₂ ([] : List (M0TapeSym ⊕ Γ)) [] = Tape.mk₂ [] [Sum.inl default] := by
            exact (tape_mk₂_append_blank_right ([] : List (M0TapeSym ⊕ Γ)) []).symm
          rw [h0, tape_mk₂_move_left_nil]
          have h1' := tape_mk₂_append_blank_right ([] : List (M0TapeSym ⊕ Γ)) [Sum.inl default]
          have h2' := tape_mk₂_append_blank_right ([] : List (M0TapeSym ⊕ Γ)) []
          exact h1'.trans h2'
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, default]; rfl) hmv
      have hstep2 : TM0.step (prepStepFn e qInit0 step0) ⟨.pickLast, Tape.mk₂ [] []⟩ =
          some ⟨.moveLeftForCons, Tape.mk₂ [] [Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1)]⟩ := by
        have h0 : Tape.mk₂ ([] : List (M0TapeSym ⊕ Γ)) [] = Tape.mk₂ [] [Sum.inl default] :=
          (tape_mk₂_append_blank_right ([] : List (M0TapeSym ⊕ Γ)) []).symm
        rw [h0]
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.write (.inl (mkMainSym false PartrecToTM2.Γ'.bit1)))
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) (tape_mk₂_write _ _ _ _)
      have hfin := buildPrepTM_finish_from_blank e qInit0 step0 []
      have hfin' : TM0.Reaches (prepStepFn e qInit0 step0)
          ⟨.moveLeftForCons, Tape.mk₂ [] [Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1)]⟩
          ⟨.runTM0 qInit0, Tape.mk₁ ([mkMainSym true PartrecToTM2.Γ'.cons,
            mkMainSym false PartrecToTM2.Γ'.bit1].map Sum.inl)⟩ := by
        simpa using hfin
      simp only [List.map_nil, List.append_nil, List.flatMap_nil, Tape.mk₁]
      exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.head hstep2 hfin')
    | append_singleton out' sLast =>
      have hsLast : sLast ≠ default := hout sLast (by simp)
      have hrev : ((out' ++ [sLast]).map (Sum.inl (β := Γ))).reverse =
          Sum.inl sLast :: (out'.map Sum.inl).reverse := by
        simp [List.map_append]
      have hstep1 : TM0.step (prepStepFn e qInit0 step0)
          ⟨.seekRight, Tape.mk₂ (Sum.inl sLast :: (out'.map Sum.inl).reverse) []⟩ =
          some ⟨.pickLast, Tape.mk₂ ((out'.map Sum.inl).reverse) [Sum.inl sLast]⟩ := by
        have h0 : Tape.mk₂ (Sum.inl sLast :: (out'.map (Sum.inl (β := Γ))).reverse) [] =
            Tape.mk₂ (Sum.inl sLast :: (out'.map Sum.inl).reverse) [Sum.inl default] := by
          exact (tape_mk₂_append_blank_right (Sum.inl sLast :: (out'.map (Sum.inl (β := Γ))).reverse) []).symm
        have hmv : (Tape.mk₂ (Sum.inl sLast :: (out'.map (Sum.inl (β := Γ))).reverse) []).move .left =
            Tape.mk₂ ((out'.map Sum.inl).reverse) [Sum.inl sLast] := by
          rw [h0, tape_mk₂_move_left_cons]
          exact tape_mk₂_append_blank_right ((out'.map Sum.inl).reverse) [Sum.inl sLast]
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, default]; rfl) hmv
      have hstep2 : TM0.step (prepStepFn e qInit0 step0)
          ⟨.pickLast, Tape.mk₂ ((out'.map Sum.inl).reverse) [Sum.inl sLast]⟩ =
          some ⟨.goToLeftmost, (Tape.mk₂ ((out'.map Sum.inl).reverse) [Sum.inl sLast]).move .left⟩ := by
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, hsLast]) rfl
      have hreachGo : TM0.Reaches (prepStepFn e qInit0 step0)
          ⟨.goToLeftmost, (Tape.mk₂ ((out'.map Sum.inl).reverse) [Sum.inl sLast]).move .left⟩
          ⟨.goToLeftmost, Tape.mk₂ [] (Sum.inl default :: (out' ++ [sLast]).map Sum.inl)⟩ := by
        cases out' using List.reverseRecOn with
        | nil =>
          simp only [List.map_nil, List.reverse_nil, List.nil_append, List.map_singleton]
          rw [tape_mk₂_move_left_nil]
          exact Relation.ReflTransGen.refl
        | append_singleton out'' sPrev =>
          have hsPrev : sPrev ≠ default := hout sPrev (by simp)
          have hnb'' : ∀ c ∈ (out''.map (Sum.inl (β := Γ))).reverse, c ≠ Sum.inl default := by
            intro c hc
            rw [List.mem_reverse] at hc
            rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
            exact fun h => hout x (by simp [hx]) (Sum.inl.inj h)
          have hmv : (Tape.mk₂ (((out'' ++ [sPrev]).map (Sum.inl (β := Γ))).reverse) [Sum.inl sLast]).move .left =
              Tape.mk₂ ((out''.map Sum.inl).reverse) (Sum.inl sPrev :: [Sum.inl sLast]) := by
            simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
            exact tape_mk₂_move_left_cons (Sum.inl sPrev) ((out''.map Sum.inl).reverse) (Sum.inl sLast) []
          rw [hmv]
          have hgo := buildPrepTM_goToLeftmost e qInit0 step0 ((out''.map Sum.inl).reverse)
            (Sum.inl sPrev) [Sum.inl sLast] hnb'' (fun h => hsPrev (Sum.inl.inj h))
          simpa [List.reverse_reverse, List.map_append, List.append_assoc] using hgo
      have hstep3 : TM0.step (prepStepFn e qInit0 step0)
          ⟨.goToLeftmost, Tape.mk₂ [] (Sum.inl default :: (out' ++ [sLast]).map Sum.inl)⟩ =
          some ⟨.moveLeftForCons, Tape.mk₂ [] (Sum.inl (mkMainSym false PartrecToTM2.Γ'.bit1) ::
            (out' ++ [sLast]).map Sum.inl)⟩ := by
        exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _
          (.write (.inl (mkMainSym false PartrecToTM2.Γ'.bit1)))
          (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) (tape_mk₂_write _ _ _ _)
      have hfin := buildPrepTM_finish_from_blank e qInit0 step0 (out' ++ [sLast])
      have h1' : TM0.Reaches (prepStepFn e qInit0 step0)
          ⟨.seekRight, Tape.mk₁ ((out' ++ [sLast]).map Sum.inl ++ ([] : List Γ).map Sum.inr)⟩
          ⟨.seekRight, Tape.mk₂ (Sum.inl sLast :: (out'.map Sum.inl).reverse) []⟩ := by
        simpa [Tape.mk₁, hrev] using h1
      exact Relation.ReflTransGen.trans h1'
        (Relation.ReflTransGen.head hstep1
          (Relation.ReflTransGen.head hstep2
            (Relation.ReflTransGen.trans hreachGo
              (Relation.ReflTransGen.head hstep3 hfin))))
  | append_singleton rem' a ih =>
    let body : List (M0TapeSym ⊕ Γ) := outList.map Sum.inl ++ rem'.map Sum.inr
    have hnbBody : ∀ c ∈ body, c ≠ Sum.inl default := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨s, hs, rfl⟩
        exact fun h => hout s hs (Sum.inl.inj h)
      · rcases List.mem_map.mp h2 with ⟨b, _, rfl⟩
        intro h; cases h
    have hnbAll : ∀ c ∈ body ++ [Sum.inr a], c ≠ Sum.inl default := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hnbBody c h1
      · simp only [List.mem_singleton] at h2; subst h2; intro h; cases h
    -- Step 1: `seekRight` walks right across `body ++ [Sum.inr a]`.
    have h1 := buildPrepTM_seekRight e qInit0 step0 [] (body ++ [Sum.inr a]) hnbAll
    -- Step 2: `seekRight` on blank moves left into `pickLast` standing on `Sum.inr a`.
    have hstep2 : TM0.step (prepStepFn e qInit0 step0) ⟨.seekRight, Tape.mk₂ (Sum.inr a :: body.reverse) []⟩ =
        some ⟨.pickLast, Tape.mk₂ body.reverse [Sum.inr a]⟩ := by
      have h0 : Tape.mk₂ (Sum.inr a :: body.reverse) [] =
          Tape.mk₂ (Sum.inr a :: body.reverse) [Sum.inl default] := by
        exact (tape_mk₂_append_blank_right (Sum.inr a :: body.reverse) []).symm
      have hmv : (Tape.mk₂ (Sum.inr a :: body.reverse) []).move .left =
          Tape.mk₂ body.reverse [Sum.inr a] := by
        rw [h0, tape_mk₂_move_left_cons]
        exact tape_mk₂_append_blank_right body.reverse [Sum.inr a]
      exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left)
        (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head, default]; rfl) hmv
    -- Step 3: `pickLast` erases `Sum.inr a` to blank -> `stepLeftAfterErase a`.
    have hstep3 : TM0.step (prepStepFn e qInit0 step0) ⟨.pickLast, Tape.mk₂ body.reverse [Sum.inr a]⟩ =
        some ⟨.stepLeftAfterErase a, Tape.mk₂ body.reverse []⟩ := by
      have hwr : (Tape.mk₂ body.reverse [Sum.inr a]).write (Sum.inl default) =
          Tape.mk₂ body.reverse [] := by
        rw [tape_mk₂_write]
        exact tape_mk₂_append_blank_right body.reverse []
      exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.write (.inl default))
        (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) hwr
    -- Step 4: `stepLeftAfterErase a` moves left into `carryLeft a`, which walks to blank left of `body`.
    have hstep4 : TM0.step (prepStepFn e qInit0 step0) ⟨.stepLeftAfterErase a, Tape.mk₂ body.reverse []⟩ =
        some ⟨.carryLeft a, (Tape.mk₂ body.reverse []).move .left⟩ := by
      exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.move .left) (by simp [prepStepFn]) rfl
    have hreachCarry : TM0.Reaches (prepStepFn e qInit0 step0)
        ⟨.carryLeft a, (Tape.mk₂ body.reverse []).move .left⟩
        ⟨.carryLeft a, Tape.mk₂ [] (Sum.inl default :: body)⟩ := by
      cases hbody : body using List.reverseRecOn with
      | nil =>
        have hmv : (Tape.mk₂ ([] : List (M0TapeSym ⊕ Γ)) []).move .left =
            Tape.mk₂ [] [Sum.inl default] := by
          have h0 : Tape.mk₂ ([] : List (M0TapeSym ⊕ Γ)) [] = Tape.mk₂ [] [Sum.inl default] := by
            exact (tape_mk₂_append_blank_right ([] : List (M0TapeSym ⊕ Γ)) []).symm
          rw [h0, tape_mk₂_move_left_nil]
          exact tape_mk₂_append_blank_right [] [Sum.inl default]
        rw [List.reverse_nil, hmv]
        exact Relation.ReflTransGen.refl
      | append_singleton b' cLast =>
        have hcLast : cLast ≠ Sum.inl default := hnbBody cLast (by rw [hbody]; simp)
        have hnb' : ∀ x ∈ b'.reverse, x ≠ Sum.inl default := by
          intro x hx
          rw [List.mem_reverse] at hx
          exact hnbBody x (by rw [hbody]; simp [hx])
        have hmv : (Tape.mk₂ ((b' ++ [cLast]).reverse) []).move .left =
            Tape.mk₂ b'.reverse [cLast] := by
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
          have h0 : Tape.mk₂ (cLast :: b'.reverse) [] =
              Tape.mk₂ (cLast :: b'.reverse) [Sum.inl default] := by
            exact (tape_mk₂_append_blank_right (cLast :: b'.reverse) []).symm
          rw [h0, tape_mk₂_move_left_cons]
          exact tape_mk₂_append_blank_right b'.reverse [cLast]
        rw [hmv]
        have hc := buildPrepTM_carryLeft e qInit0 step0 a b'.reverse cLast [] hnb' hcLast
        simpa [List.reverse_reverse] using hc
    -- Step 5: `carryLeft a` on blank transitions to `writeSym a ⟨(e a).1, _⟩`, writing `symTapeOut e a`.
    have hstep5 : TM0.step (prepStepFn e qInit0 step0)
        ⟨.carryLeft a, Tape.mk₂ [] (Sum.inl default :: body)⟩ =
        some ⟨.writeSym a ⟨(e a).1, Nat.lt_succ_self _⟩, Tape.mk₂ [] (Sum.inl default :: body)⟩ := by
      exact tm0_step_eq (prepStepFn e qInit0 step0) _ _ _ _ (.write (.inl default))
        (by simp [prepStepFn, Tape.mk₂, Tape.mk'_head]) (tape_mk₂_write _ _ _ _)
    have hwrite := buildPrepTM_writeSym e qInit0 step0 a (e a).1 (Nat.lt_succ_self _) body
    have htakeFull : (symTapeOut e a).take ((e a).1 + 1) = symTapeOut e a := by
      rw [List.take_of_length_le (by rw [symTapeOut_length])]
    rw [htakeFull] at hwrite
    -- Step 6: Apply IH with `outList' = symTapeOut e a ++ outList` and `remIn' = rem'`.
    have hout' : ∀ s ∈ symTapeOut e a ++ outList, s ≠ default := by
      intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · exact symTapeOut_ne_default e a s h1
      · exact hout s h2
    have hih := ih (symTapeOut e a ++ outList) hout'
    have h1' : TM0.Reaches (prepStepFn e qInit0 step0)
        ⟨.seekRight, Tape.mk₁ (outList.map Sum.inl ++ (rem' ++ [a]).map Sum.inr)⟩
        ⟨.seekRight, Tape.mk₂ (Sum.inr a :: body.reverse) []⟩ := by
      simpa [Tape.mk₁, body, List.map_append, List.append_assoc] using h1
    have hwrite' : TM0.Reaches (prepStepFn e qInit0 step0)
        ⟨.writeSym a ⟨(e a).1, Nat.lt_succ_self _⟩, Tape.mk₂ [] (Sum.inl default :: body)⟩
        ⟨.seekRight, Tape.mk₁ ((symTapeOut e a ++ outList).map Sum.inl ++ rem'.map Sum.inr)⟩ := by
      simpa [Tape.mk₁, body, List.map_append, List.append_assoc] using hwrite
    have hih' : TM0.Reaches (prepStepFn e qInit0 step0)
        ⟨.seekRight, Tape.mk₁ ((symTapeOut e a ++ outList).map Sum.inl ++ rem'.map Sum.inr)⟩
        ⟨.runTM0 qInit0, Tape.mk₁ ((mkMainSym true PartrecToTM2.Γ'.cons ::
          mkMainSym false PartrecToTM2.Γ'.bit1 ::
          ((rem' ++ [a]).flatMap (symTapeOut e) ++ outList)).map Sum.inl)⟩ := by
      simpa [List.flatMap_append, List.append_assoc] using hih
    exact Relation.ReflTransGen.trans h1'
      (Relation.ReflTransGen.head hstep2
        (Relation.ReflTransGen.head hstep3
          (Relation.ReflTransGen.head hstep4
            (Relation.ReflTransGen.trans hreachCarry
              (Relation.ReflTransGen.head hstep5
                (Relation.ReflTransGen.trans hwrite' hih'))))))

private theorem part_map_dom {α β : Type} (f : α → β) (p : Part α) :
    (p.map f).Dom ↔ p.Dom := by
  simp [Part.dom_iff_mem]

private theorem buildPrepTM_runTM0_eval_dom {Γ Q0 : Type} [Fintype Γ] [DecidableEq Γ]
    [Fintype Q0] [DecidableEq Q0] [Inhabited Q0] {k : Nat} (e : Γ ≃ Fin k)
    (step0 : TM0.Machine M0TapeSym Q0) (l : List M0TapeSym) :
    (StateTransition.eval (TM0.step (prepStepFn e (default : Q0) step0))
      ⟨.runTM0 (default : Q0), Tape.mk₁ (l.map Sum.inl)⟩).Dom ↔
      (TM0.eval (M := step0) l).Dom := by
  let fInl : PointedMap M0TapeSym (M0TapeSym ⊕ Γ) := ⟨Sum.inl, rfl⟩
  let trCfg : TM0.Cfg M0TapeSym Q0 → TM0.Cfg (M0TapeSym ⊕ Γ) (PrepState Γ Q0 e) :=
    fun c => ⟨.runTM0 c.q, c.Tape.map fInl⟩
  have hresp : StateTransition.Respects (TM0.step step0)
      (TM0.step (prepStepFn e (default : Q0) step0)) (fun c₁ c₂ => trCfg c₁ = c₂) := by
    refine StateTransition.fun_respects.mpr fun ⟨q, T⟩ => ?_
    cases hs : step0 q T.head with
    | none =>
      simp [StateTransition.FRespects, TM0.step, trCfg, prepStepFn, fInl, hs]
    | some val =>
      rcases val with ⟨q', act⟩
      simp only [StateTransition.FRespects, TM0.step, trCfg, hs, Option.map_some]
      refine Relation.TransGen.single ?_
      cases act with
      | move d =>
        simp [TM0.step, prepStepFn, fInl, hs, Tape.map_move]
      | write b =>
        simp [TM0.step, prepStepFn, fInl, hs, Tape.map_write]
  have hinit : trCfg (TM0.init l) = ⟨.runTM0 (default : Q0), Tape.mk₁ (l.map Sum.inl)⟩ := by
    simp [trCfg, TM0.init, Tape.map_mk₁, fInl]
  have hdom := StateTransition.tr_eval_dom hresp hinit
  dsimp only [TM0.eval]
  rw [part_map_dom]
  exact hdom

/-- **Every `REPred` language over a finite alphabet is accepted by a concrete `FinTM`
(`re_to_finTM`):** Composes Mathlib's `PartrecToTM2` → `TM2to1` → `TM1to0` pipeline with the
finite-state input-encoding preprocessor `buildPrepTM`. -/
theorem re_to_finTM {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    {L : Set (List Γ)} (hRE : REPred (fun w : List Γ => w ∈ L)) : IsTMLang L := by
  let k := Fintype.card Γ
  let e : Γ ≃ Fin k := (Fintype.truncEquivFin Γ).out
  -- Step 1: Build a `Nat.Partrec` function `g : ℕ →. ℕ` whose domain on `wordNat e w` is `w ∈ L`.
  let check : Nat × Nat → Bool := fun p =>
    Option.casesOn (decode (α := List Γ) p.2) false (fun w => decide (wordNat e w = p.1))
  have hcheckPrim : Primrec check := by
    refine Primrec.option_casesOn (o := fun p : Nat × Nat => decode (α := List Γ) p.2)
      ((Primrec.decode (α := List Γ)).comp Primrec.snd) (Primrec.const false) ?_
    exact Primrec.beq.comp ((primrec_wordNat e).comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)
  let searchK : Nat →. Nat := fun n => Nat.rfind (fun m => Part.some (check (n, m)))
  have hsearchPart : Partrec searchK := Partrec.rfind hcheckPrim.to_comp.partrec
  have hLpart : Partrec (fun w : List Γ => Part.assert (w ∈ L) fun _ => Part.some 0) :=
    hRE.map (Computable.const 0).to₂
  let g : Nat →. Nat := fun n =>
    (searchK n).bind fun m =>
      (Part.ofOption (decode (α := List Γ) m)).bind fun w =>
        Part.assert (w ∈ L) fun _ => Part.some 0
  have hgPart : Partrec g := by
    refine hsearchPart.bind ?_
    refine Partrec.bind (((Primrec.decode (α := List Γ)).to_comp.comp Computable.snd).ofOption) ?_
    exact hLpart.comp Computable.snd
  have hgDom : ∀ w : List Γ, (g (wordNat e w)).Dom ↔ w ∈ L := by
    intro w
    have hsearch_w : ∃ m, m ∈ searchK (wordNat e w) ∧ decode (α := List Γ) m = some w := by
      have hdomS : (searchK (wordNat e w)).Dom := by
        let pred : Nat →. Bool := fun m => Part.some (check (wordNat e w, m))
        change (Nat.rfind pred).Dom
        rw [Nat.rfind_dom]
        refine ⟨encode w, ?_, fun _ => trivial⟩
        simp [pred, check, encodek]
      obtain ⟨m, hm⟩ := Part.dom_iff_mem.mp hdomS
      have htrue : check (wordNat e w, m) = true := by
        have hs := Nat.rfind_spec hm
        simpa [Part.mem_some_iff] using hs
      cases hd : decode (α := List Γ) m with
      | none => simp [check, hd] at htrue
      | some w' =>
        simp only [check, hd, decide_eq_true_eq] at htrue
        have hww' : w' = w := wordNat_injective e htrue
        subst hww'
        exact ⟨m, hm, hd⟩
    obtain ⟨m, hm, hdec⟩ := hsearch_w
    simp only [g, Part.bind_dom]
    constructor
    · rintro ⟨hd, hd2, hrest⟩
      have heq : (searchK (wordNat e w)).get hd = m := Part.get_eq_of_mem hm hd
      have hmemw : w ∈ Part.ofOption (decode (α := List Γ) ((searchK (wordNat e w)).get hd)) := by
        rw [heq, hdec]; simp
      have heqw : (Part.ofOption (decode (α := List Γ) ((searchK (wordNat e w)).get hd))).get hd2 = w :=
        Part.get_eq_of_mem hmemw hd2
      rw [heqw] at hrest
      simpa [Part.dom_iff_mem, Part.mem_assert_iff] using hrest
    · intro hw
      have hd : (searchK (wordNat e w)).Dom := Part.dom_iff_mem.mpr ⟨m, hm⟩
      have heq : (searchK (wordNat e w)).get hd = m := Part.get_eq_of_mem hm hd
      have hd2 : (Part.ofOption (decode (α := List Γ) ((searchK (wordNat e w)).get hd))).Dom := by
        rw [heq, hdec]; simp
      refine ⟨hd, hd2, ?_⟩
      have hmemw : w ∈ Part.ofOption (decode (α := List Γ) ((searchK (wordNat e w)).get hd)) := by
        rw [heq, hdec]; simp
      have heqw : (Part.ofOption (decode (α := List Γ) ((searchK (wordNat e w)).get hd))).get hd2 = w :=
        Part.get_eq_of_mem hmemw hd2
      rw [heqw]
      simpa [Part.dom_iff_mem, Part.mem_assert_iff] using hw
  -- Step 2: Compile `g` to `ToPartrec.Code` -> `PartrecToTM2` -> `TM2to1` -> `TM1to0`.
  have hgPart' : Nat.Partrec' (fun v : List.Vector Nat 1 => g v.head) :=
    Nat.Partrec'.part_iff₁.mpr hgPart
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code hgPart'
  let : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  let M2 := PartrecToTM2.tr
  let M1 := TM2to1.tr M2
  let M0 := TM1to0.tr M1
  let S2 := PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt
  let S1 := TM2to1.trSupp M2 S2
  let S0 := TM1to0.trStmts M1 S1
  have hsupp0 : TM0.Supports M0 ↑S0 :=
    TM1to0.tr_supports M1 (TM2to1.tr_supports M2 (PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt))
  -- Step 3: Restrict `M0` to the finite support subtype `Q0 = { q // q ∈ S0 }`.
  classical
  let Q0 := { q : TM1to0.Λ' M1 // q ∈ S0 }
  let qInit0 : Q0 := ⟨default, hsupp0.1⟩
  let : Inhabited Q0 := ⟨qInit0⟩
  let step0 : TM0.Machine M0TapeSym Q0 := fun q s =>
    match h : M0 q.1 s with
    | none => none
    | some (q', act) => some (⟨q', hsupp0.2 h q.2⟩, act)
  -- Show `step0` and `M0` have identical halting domains on all inputs.
  have hstep0_dom : ∀ l : List M0TapeSym,
      (TM0.eval (M := step0) l).Dom ↔ (TM0.eval (M := M0) l).Dom := by
    intro l
    let liftCfg : TM0.Cfg M0TapeSym Q0 → TM0.Cfg M0TapeSym (TM1to0.Λ' M1) :=
      fun cfg => ⟨cfg.q.1, cfg.Tape⟩
    have hresp : StateTransition.Respects (TM0.step step0) (TM0.step M0)
        (fun c₁ c₂ => liftCfg c₁ = c₂) := by
      refine StateTransition.fun_respects.mpr fun ⟨q, T⟩ => ?_
      cases hs : M0 q.1 T.head with
      | none =>
        have hs0 : step0 q T.head = none := by dsimp only [step0]; split <;> simp_all
        simp [StateTransition.FRespects, TM0.step, liftCfg, hs, hs0]
      | some val =>
        rcases val with ⟨q', act⟩
        have hs0 : step0 q T.head = some (⟨q', hsupp0.2 hs q.2⟩, act) := by
          dsimp only [step0]
          split
          · simp_all
          · rename_i q1 act1 heq
            rw [hs] at heq
            cases heq
            rfl
        simp only [StateTransition.FRespects, TM0.step, liftCfg, hs0, Option.map_some]
        refine Relation.TransGen.single ?_
        simp [TM0.step, hs]
    have hinit : liftCfg (TM0.init l) = TM0.init l := rfl
    have hdom := StateTransition.tr_eval_dom hresp hinit
    dsimp only [TM0.eval]
    rw [part_map_dom, part_map_dom]
    exact hdom.symm
  -- Step 4: Wrap `(qInit0, step0)` with `buildPrepTM` to obtain a concrete `FinTM Γ`.
  refine ⟨buildPrepTM e (default : Q0) step0, fun w => ?_⟩
  have hprep : TM0.Reaches (prepStepFn e (default : Q0) step0)
      (TM0.init (w.map Sum.inr))
      ⟨.runTM0 (default : Q0), Tape.mk₁ ((TM2to1.trInit PartrecToTM2.K'.main
        (PartrecToTM2.trList [wordNat e w])).map Sum.inl)⟩ := by
    have hloop := buildPrepTM_loop e (default : Q0) step0 w [] (fun _ h => False.elim (List.not_mem_nil h))
    rw [trInit_wordNat_eq]
    change TM0.Reaches (prepStepFn e (default : Q0) step0)
      ⟨.seekRight, Tape.mk₁ (w.map Sum.inr)⟩ _
    simpa using hloop
  have heqEval : StateTransition.eval (TM0.step (prepStepFn e (default : Q0) step0))
      (TM0.init (w.map Sum.inr)) =
      StateTransition.eval (TM0.step (prepStepFn e (default : Q0) step0))
        ⟨.runTM0 (default : Q0), Tape.mk₁ ((TM2to1.trInit PartrecToTM2.K'.main
          (PartrecToTM2.trList [wordNat e w])).map Sum.inl)⟩ :=
    StateTransition.reaches_eval hprep
  have h1 : (buildPrepTM e (default : Q0) step0).Accepts w ↔
      (TM0.eval (M := M0)
        (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [wordNat e w]))).Dom := by
    change (TM0.eval (M := prepStepFn e (default : Q0) step0) (w.map Sum.inr)).Dom ↔ _
    dsimp only [TM0.eval]
    rw [part_map_dom, heqEval, buildPrepTM_runTM0_eval_dom e step0, hstep0_dom]
    exact Iff.rfl
  have h2 : (TM0.eval (M := M0)
      (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [wordNat e w]))).Dom ↔
      (TM2.eval M2 PartrecToTM2.K'.main (PartrecToTM2.trList [wordNat e w])).Dom := by
    rw [TM1to0.tr_eval M1, TM2to1.tr_eval_dom M2]
  have h3 : (TM2.eval M2 PartrecToTM2.K'.main (PartrecToTM2.trList [wordNat e w])).Dom ↔
      (ToPartrec.Code.eval c [wordNat e w]).Dom := by
    have hinit2 : TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [wordNat e w]) =
        PartrecToTM2.init c [wordNat e w] := by
      simp only [TM2.init, PartrecToTM2.init, default]
      congr 1
      funext k'
      cases k' <;> rfl
    have heval2 := PartrecToTM2.tr_eval c [wordNat e w]
    dsimp only [TM2.eval]
    rw [part_map_dom, hinit2, heval2]
    exact part_map_dom _ _
  have h4 : (ToPartrec.Code.eval c [wordNat e w]).Dom ↔ (g (wordNat e w)).Dom := by
    have hcv := hc ⟨[wordNat e w], rfl⟩
    change (ToPartrec.Code.eval c [wordNat e w]).Dom ↔ _
    rw [hcv]
    exact part_map_dom _ _
  rw [h1, h2, h3, h4, hgDom w]

/-- **Post's Universality Theorem (`post43_normal_iff_re`):** A language over a finite alphabet `Γ`
is generated by a Post Normal System if and only if it is recursively enumerable (`REPred`). -/
theorem post43_normal_iff_re {Γ : Type} [Fintype Γ] [DecidableEq Γ] [Primcodable Γ]
    (L : Set (List Γ)) :
    IsPostNormalLang L ↔ REPred (fun w : List Γ => w ∈ L) :=
  ⟨postNormal_isRE, fun hRE => isTMLang_to_isPostNormalLang (re_to_finTM hRE)⟩

end PNP.Post43

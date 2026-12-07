/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AC96ObjectCalculusCore

set_option autoImplicit false

/-!
# Abadi–Cardelli (1996) First-Order Object Subtyping (`Ob_{1<:}`) and Variance Decider

This module formalizes the first-order object type system and variance-annotated subtyping
relation (`<:`) of Martín Abadi and Luca Cardelli, *"A Theory of Objects"*, Monographs in
Computer Science, Springer (1996), `doi:10.1007/978-1-4419-8598-9` (Chapter 8, Sections
8.1–8.5).

## Main Definitions and Results

1. **First-Order Object Types with Variance Annotations (`Variance`, `OTy`):**
   - Three Abadi–Cardelli variance annotations on object methods:
     - `Variance.inv` (`°`): invariant — readable and overridable; requires exact subtyping
       equivalence (`A <: B ∧ B <: A`).
     - `Variance.cov` (`+`): covariant — read-only (forbids override); allows covariant depth
       refinement (`A <: B`).
     - `Variance.contra` (`-`): contravariant — write-only (forbids invocation); allows
       contravariant depth refinement (`B <: A`).
   - Object types `OTy`: `top`, `nat`, and `objTy (List (Label × Variance × OTy))`, with
     computable decidable equality and strict tree-size measure `tySize`.
2. **Declarative Subtyping (`Sub`, `FieldSub`):**
   - Rules `Sub.top`, `Sub.refl`, `Sub.trans`, and `Sub.obj` with variance-guided `FieldSub`
     (`invInv`, `invCov`, `invContra`, `covCov`, `contraContra`).
   - Explicit derived structural rules for width subtyping (`sub_width`), distinct-label
     permutation (`sub_perm`), depth refinement (`sub_depth_cons`), and variance weakening
     (`sub_inv_to_cov`, `sub_inv_to_contra`).
3. **Algorithmic / Structural Subtyping Characterization (`AlgSub`, `sub_iff_algSub`):**
   - Transitivity-free structural subtyping `AlgSub`, proved reflexive (`algSub_refl`) and
     transitive (`algSub_trans`) by strong induction on `tySize`.
   - Exact equivalence `sub_iff_algSub : Sub A B ↔ AlgSub A B` yielding complete structural
     inversion lemmas (`sub_top_left_iff`, `sub_nat_right_iff`, `sub_obj_right_inv`,
     `sub_obj_inv`, `fieldSub_read_preserve`, `fieldSub_write_preserve`).
4. **Computable Decidable Subtyping Checker (`decideSub`, `decideSub_iff`):**
   - Fuel-bounded structural checker `decideSubAux` instantiated at exact size budget
     `tySize A + tySize B`, yielding a sound and complete Boolean decider
     `decideSub_iff : decideSub A B = true ↔ Sub A B` and a computable `Decidable (Sub A B)`
     instance verified on concrete width, permutation, variance, and invariance witnesses.

## Prior Art Credit

First-order object subtyping with variance annotations (`°`, `+`, `-`) was formulated by
Abadi and Cardelli (1996, `doi:10.1007/978-1-4419-8598-9`, Chapter 8), building on Cardelli
and Wegner (1985) and structural record subtyping (Pierce, *TAPL*). Prior mechanizations of
object calculi and algorithmic subtyping include Ciaffaglione–Liquori–Miculan (Coq), Nipkow
(Isabelle/HOL), and POPLmark developments.
-/

namespace PNP.AC96FirstOrderSubtypingCore

open PNP.AC96ObjectCalculusCore

/-! ## Section 1: Variance Annotations and First-Order Object Types -/

/-- Abadi–Cardelli variance annotations on object methods:
- `inv` (`°`): invariant (both invocation and override permitted);
- `cov` (`+`): covariant / read-only (invocation permitted, override forbidden);
- `contra` (`-`): contravariant / write-only (override permitted, invocation forbidden). -/
inductive Variance : Type
  | inv : Variance
  | cov : Variance
  | contra : Variance
  deriving DecidableEq, Repr

/-- Whether a method with variance `v` may be invoked (read). -/
def Variance.allowsRead : Variance → Bool
  | .inv => true
  | .cov => true
  | .contra => false

/-- Whether a method with variance `v` may be overridden (written). -/
def Variance.allowsWrite : Variance → Bool
  | .inv => true
  | .cov => false
  | .contra => true

/-- First-order object types of `Ob_{1<:}`: top type `⊤`, natural numbers `Nat`,
and variance-annotated object interfaces `[l_i :_{v_i} B_i]`. -/
inductive OTy : Type
  | top : OTy
  | nat : OTy
  | objTy (fields : List (Label × Variance × OTy)) : OTy
  deriving Repr

mutual
  /-- Structural Boolean equality for `OTy`. -/
  def beqOTy : OTy → OTy → Bool
    | .top, .top => true
    | .nat, .nat => true
    | .objTy fs₁, .objTy fs₂ => beqFields fs₁ fs₂
    | _, _ => false

  /-- Structural Boolean equality for object-type field lists. -/
  def beqFields : List (Label × Variance × OTy) → List (Label × Variance × OTy) → Bool
    | [], [] => true
    | (l₁, v₁, T₁) :: fs₁, (l₂, v₂, T₂) :: fs₂ =>
        (l₁ == l₂) && (v₁ == v₂) && beqOTy T₁ T₂ && beqFields fs₁ fs₂
    | _, _ => false
end

mutual
  /-- Soundness and completeness of `beqOTy` with respect to propositional equality. -/
  theorem beqOTy_iff : ∀ A B : OTy, beqOTy A B = true ↔ A = B
    | .top, .top => by simp [beqOTy]
    | .nat, .nat => by simp [beqOTy]
    | .objTy fs₁, .objTy fs₂ => by simp [beqOTy, beqFields_iff fs₁ fs₂]
    | .top, .nat | .top, .objTy _
    | .nat, .top | .nat, .objTy _
    | .objTy _, .top | .objTy _, .nat => by simp [beqOTy]

  /-- Soundness and completeness of `beqFields` with respect to propositional equality. -/
  theorem beqFields_iff : ∀ fs₁ fs₂ : List (Label × Variance × OTy),
      beqFields fs₁ fs₂ = true ↔ fs₁ = fs₂
    | [], [] => by simp [beqFields]
    | [], _ :: _ => by simp [beqFields]
    | _ :: _, [] => by simp [beqFields]
    | (l₁, v₁, T₁) :: fs₁, (l₂, v₂, T₂) :: fs₂ => by
        simp [beqFields, beqOTy_iff T₁ T₂, beqFields_iff fs₁ fs₂, and_assoc]
end

/-- Decidable propositional equality for `OTy`. -/
instance instDecidableEqOTy : DecidableEq OTy := fun A B =>
  if h : beqOTy A B = true then
    isTrue ((beqOTy_iff A B).mp h)
  else
    isFalse (fun heq => h ((beqOTy_iff A B).mpr heq))

/-! ## Section 2: Field Lookup and Strict Type-Size Measure -/

/-- First-match lookup of `(variance, type)` for label `l` in an object-type signature. -/
def lookupField : List (Label × Variance × OTy) → Label → Option (Variance × OTy)
  | [], _ => none
  | (l', v, T) :: fs, l => if l' = l then some (v, T) else lookupField fs l

/-- Appending additional fields on the right preserves every field already present in `fs`. -/
theorem lookupField_append_of_some {fs gs : List (Label × Variance × OTy)} {l : Label}
    {v : Variance} {T : OTy} (h : lookupField fs l = some (v, T)) :
    lookupField (fs ++ gs) l = some (v, T) := by
  induction fs with
  | nil => simp [lookupField] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, v', T'⟩
      by_cases hk : k = l
      · simp only [lookupField, hk, ↓reduceIte] at h
        simp [lookupField, hk, h]
      · simp only [lookupField, hk, ↓reduceIte] at h
        simp [lookupField, hk, ih h]

/-- If `lookupField fs l = some (v, T)`, then `(l, v, T)` appears in `fs`. -/
theorem mem_of_lookupField {fs : List (Label × Variance × OTy)} {l : Label}
    {v : Variance} {T : OTy} (h : lookupField fs l = some (v, T)) : (l, v, T) ∈ fs := by
  induction fs with
  | nil => simp [lookupField] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, v', T'⟩
      by_cases hk : k = l
      · subst hk
        simp only [lookupField, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact List.Mem.head _
      · simp only [lookupField, hk, ↓reduceIte] at h
        exact List.Mem.tail _ (ih h)

/-- In a field list with distinct labels (`(fs.map Prod.fst).Nodup`), membership `(l, v, T) ∈ fs`
uniquely determines `lookupField fs l = some (v, T)`. -/
theorem lookupField_eq_some_of_mem_nodup {fs : List (Label × Variance × OTy)}
    (hnodup : (fs.map Prod.fst).Nodup) {l : Label} {v : Variance} {T : OTy}
    (hmem : (l, v, T) ∈ fs) : lookupField fs l = some (v, T) := by
  induction fs with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨k, v', T'⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hkNotMem, htlNodup⟩
      cases hmem with
      | head => simp [lookupField]
      | tail _ htl =>
          have hne : k ≠ l := by
            intro heq
            subst heq
            exact hkNotMem (List.mem_map.mpr ⟨(k, v, T), htl, rfl⟩)
          simp [lookupField, hne, ih htlNodup htl]

/-- Permuting a distinct-label field list leaves `lookupField` identically unchanged. -/
theorem lookupField_perm {fs gs : List (Label × Variance × OTy)}
    (hperm : fs.Perm gs) (hnodup : (fs.map Prod.fst).Nodup) (l : Label) :
    lookupField fs l = lookupField gs l := by
  have hnodupG : (gs.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mp hnodup
  cases h : lookupField gs l with
  | none =>
      cases hf : lookupField fs l with
      | none => rfl
      | some p =>
          rcases p with ⟨v, T⟩
          have hmG : (l, v, T) ∈ gs := hperm.subset (mem_of_lookupField hf)
          have hsome := lookupField_eq_some_of_mem_nodup hnodupG hmG
          rw [h] at hsome
          cases hsome
  | some p =>
      rcases p with ⟨v, T⟩
      have hmF : (l, v, T) ∈ fs := hperm.symm.subset (mem_of_lookupField h)
      exact lookupField_eq_some_of_mem_nodup hnodup hmF

mutual
  /-- Strict structural tree size of a first-order object type `OTy`. -/
  def tySize : OTy → Nat
    | .top => 1
    | .nat => 1
    | .objTy fs => 1 + tyFieldsSize fs

  /-- Combined structural size of an object-type field list. -/
  def tyFieldsSize : List (Label × Variance × OTy) → Nat
    | [] => 0
    | (_, _, T) :: fs => 1 + tySize T + tyFieldsSize fs
end

/-- Every type has strictly positive `tySize`. -/
theorem tySize_pos (A : OTy) : 0 < tySize A := by
  cases A <;> simp [tySize] <;> omega

/-- Any field type looked up in `fs` has strictly smaller size than `tyFieldsSize fs`. -/
theorem lookupField_tySize_lt_fields {fs : List (Label × Variance × OTy)} {l : Label}
    {v : Variance} {T : OTy} (h : lookupField fs l = some (v, T)) :
    tySize T < tyFieldsSize fs := by
  induction fs with
  | nil => simp [lookupField] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, v', T'⟩
      by_cases hk : k = l
      · simp only [lookupField, hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        simp only [tyFieldsSize]
        omega
      · simp only [lookupField, hk, ↓reduceIte] at h
        have hlt := ih h
        simp only [tyFieldsSize]
        omega

/-- Any field type looked up in `objTy fs` has strictly smaller `tySize` than `objTy fs`. -/
theorem lookupField_tySize_lt {fs : List (Label × Variance × OTy)} {l : Label}
    {v : Variance} {T : OTy} (h : lookupField fs l = some (v, T)) :
    tySize T < tySize (.objTy fs) := by
  have hlt := lookupField_tySize_lt_fields h
  simp only [tySize]
  omega

/-! ## Section 3: Declarative Variance-Guided Subtyping (`Sub`, `FieldSub`) -/

mutual
  /-- Declarative `Ob_{1<:}` subtyping relation (`A <: B`), featuring `Top`, Reflexivity,
  Transitivity, and variance-guided object subtyping (subsuming width, permutation, and
  variance-guided depth subtyping). -/
  inductive Sub : OTy → OTy → Prop
    | top (A : OTy) : Sub A .top
    | refl (A : OTy) : Sub A A
    | trans {A B C : OTy} : Sub A B → Sub B C → Sub A C
    | obj {sigA sigB : List (Label × Variance × OTy)} :
        (∀ l vB TB, lookupField sigB l = some (vB, TB) →
          HasMatchingField sigA l vB TB) →
        Sub (.objTy sigA) (.objTy sigB)

  /-- Witness that object signature `sigA` provides label `l` with some `(vA, TA)` satisfying
  `FieldSub vA TA vB TB`. -/
  inductive HasMatchingField :
      List (Label × Variance × OTy) → Label → Variance → OTy → Prop
    | mk {sigA : List (Label × Variance × OTy)} {l : Label}
        {vA vB : Variance} {TA TB : OTy} :
        lookupField sigA l = some (vA, TA) →
        FieldSub vA TA vB TB →
        HasMatchingField sigA l vB TB

  /-- Variance-guided field subtyping `(vA, TA) <: (vB, TB)`:
  - `invInv`: invariant fields require mutual subtyping (`TA <: TB ∧ TB <: TA`);
  - `invCov` / `covCov`: covariant targets require `TA <: TB` and forbid override;
  - `invContra` / `contraContra`: contravariant targets require `TB <: TA` and forbid read. -/
  inductive FieldSub : Variance → OTy → Variance → OTy → Prop
    | invInv {A B : OTy} : Sub A B → Sub B A → FieldSub .inv A .inv B
    | invCov {A B : OTy} : Sub A B → FieldSub .inv A .cov B
    | invContra {A B : OTy} : Sub B A → FieldSub .inv A .contra B
    | covCov {A B : OTy} : Sub A B → FieldSub .cov A .cov B
    | contraContra {A B : OTy} : Sub B A → FieldSub .contra A .contra B
end

/-- Introduction helper for `Sub.obj` using existential witnesses directly. -/
theorem sub_obj_intro {sigA sigB : List (Label × Variance × OTy)}
    (h : ∀ l vB TB, lookupField sigB l = some (vB, TB) →
      ∃ vA TA, lookupField sigA l = some (vA, TA) ∧ FieldSub vA TA vB TB) :
    Sub (.objTy sigA) (.objTy sigB) := by
  apply Sub.obj
  intro l vB TB hlB
  obtain ⟨vA, TA, hlA, hf⟩ := h l vB TB hlB
  exact .mk hlA hf

/-- Reflexivity of `FieldSub`. -/
theorem fieldSub_refl (v : Variance) (A : OTy) : FieldSub v A v A := by
  cases v with
  | inv => exact .invInv (.refl A) (.refl A)
  | cov => exact .covCov (.refl A)
  | contra => exact .contraContra (.refl A)

/-- Transitivity of `FieldSub`. -/
theorem fieldSub_trans {v₁ v₂ v₃ : Variance} {A B C : OTy}
    (h₁ : FieldSub v₁ A v₂ B) (h₂ : FieldSub v₂ B v₃ C) : FieldSub v₁ A v₃ C := by
  cases h₁ with
  | invInv hAB hBA =>
      cases h₂ with
      | invInv hBC hCB => exact .invInv (.trans hAB hBC) (.trans hCB hBA)
      | invCov hBC => exact .invCov (.trans hAB hBC)
      | invContra hCB => exact .invContra (.trans hCB hBA)
  | invCov hAB =>
      cases h₂ with
      | covCov hBC => exact .invCov (.trans hAB hBC)
  | invContra hBA =>
      cases h₂ with
      | contraContra hCB => exact .invContra (.trans hCB hBA)
  | covCov hAB =>
      cases h₂ with
      | covCov hBC => exact .covCov (.trans hAB hBC)
  | contraContra hBA =>
      cases h₂ with
      | contraContra hCB => exact .contraContra (.trans hCB hBA)

/-- Derived **Width Subtyping**: adding extra methods on the right produces a subtype. -/
theorem sub_width (fs gs : List (Label × Variance × OTy)) :
    Sub (.objTy (fs ++ gs)) (.objTy fs) := by
  apply sub_obj_intro
  intro l vB TB hB
  exact ⟨vB, TB, lookupField_append_of_some hB, fieldSub_refl vB TB⟩

/-- Derived **Permutation Subtyping**: permuting distinct-label fields preserves equivalence. -/
theorem sub_perm {fs gs : List (Label × Variance × OTy)}
    (hperm : fs.Perm gs) (hnodup : (fs.map Prod.fst).Nodup) :
    Sub (.objTy fs) (.objTy gs) := by
  apply sub_obj_intro
  intro l vB TB hB
  refine ⟨vB, TB, ?_, fieldSub_refl vB TB⟩
  rw [lookupField_perm hperm hnodup l]
  exact hB

/-- Derived **Depth + Variance Refinement** at the head method of an object type. -/
theorem sub_depth_cons {l : Label} {vA vB : Variance} {TA TB : OTy}
    {fs : List (Label × Variance × OTy)} (hf : FieldSub vA TA vB TB) :
    Sub (.objTy ((l, vA, TA) :: fs)) (.objTy ((l, vB, TB) :: fs)) := by
  apply sub_obj_intro
  intro k v' T' hlook
  by_cases hkl : l = k
  · subst hkl
    simp only [lookupField, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlook
    rcases hlook with ⟨rfl, rfl⟩
    exact ⟨vA, TA, by simp [lookupField], hf⟩
  · simp only [lookupField, hkl, ↓reduceIte] at hlook
    exact ⟨v', T', by simp [lookupField, hkl, hlook], fieldSub_refl v' T'⟩

/-- Derived **Variance Weakening (`inv` → `cov`)**: forgetting write permission allows
covariant refinement. -/
theorem sub_inv_to_cov {l : Label} {TA TB : OTy} {fs : List (Label × Variance × OTy)}
    (hsub : Sub TA TB) :
    Sub (.objTy ((l, .inv, TA) :: fs)) (.objTy ((l, .cov, TB) :: fs)) :=
  sub_depth_cons (.invCov hsub)

/-- Derived **Variance Weakening (`inv` → `contra`)**: forgetting read permission allows
contravariant refinement. -/
theorem sub_inv_to_contra {l : Label} {TA TB : OTy} {fs : List (Label × Variance × OTy)}
    (hsub : Sub TB TA) :
    Sub (.objTy ((l, .inv, TA) :: fs)) (.objTy ((l, .contra, TB) :: fs)) :=
  sub_depth_cons (.invContra hsub)

/-- Readable supertype fields (`inv` or `cov`) guarantee a readable subtype field with
covariant type subtyping (`TA <: TB`). -/
theorem fieldSub_read_preserve {vA vB : Variance} {TA TB : OTy}
    (hf : FieldSub vA TA vB TB) (hr : vB.allowsRead = true) :
    vA.allowsRead = true ∧ Sub TA TB := by
  cases hf with
  | invInv hAB _ => exact ⟨rfl, hAB⟩
  | invCov hAB => exact ⟨rfl, hAB⟩
  | invContra _ => simp [Variance.allowsRead] at hr
  | covCov hAB => exact ⟨rfl, hAB⟩
  | contraContra _ => simp [Variance.allowsRead] at hr

/-- Writable supertype fields (`inv` or `contra`) guarantee a writable subtype field with
contravariant type subtyping (`TB <: TA`). -/
theorem fieldSub_write_preserve {vA vB : Variance} {TA TB : OTy}
    (hf : FieldSub vA TA vB TB) (hw : vB.allowsWrite = true) :
    vA.allowsWrite = true ∧ Sub TB TA := by
  cases hf with
  | invInv _ hBA => exact ⟨rfl, hBA⟩
  | invCov _ => simp [Variance.allowsWrite] at hw
  | invContra hBA => exact ⟨rfl, hBA⟩
  | covCov _ => simp [Variance.allowsWrite] at hw
  | contraContra hBA => exact ⟨rfl, hBA⟩

/-- Exact characterization of `FieldSub vA TA .inv TB`: invariant targets demand an
invariant source with mutual subtyping (`TA <: TB ∧ TB <: TA`). -/
theorem fieldSub_inv_iff (vA : Variance) (TA TB : OTy) :
    FieldSub vA TA .inv TB ↔ vA = .inv ∧ Sub TA TB ∧ Sub TB TA := by
  constructor
  · intro h
    cases h with
    | invInv hAB hBA => exact ⟨rfl, hAB, hBA⟩
  · rintro ⟨rfl, hAB, hBA⟩
    exact .invInv hAB hBA

/-- Exact characterization of `FieldSub vA TA .cov TB`. -/
theorem fieldSub_cov_iff (vA : Variance) (TA TB : OTy) :
    FieldSub vA TA .cov TB ↔ (vA = .inv ∨ vA = .cov) ∧ Sub TA TB := by
  constructor
  · intro h
    cases h with
    | invCov hAB => exact ⟨Or.inl rfl, hAB⟩
    | covCov hAB => exact ⟨Or.inr rfl, hAB⟩
  · rintro ⟨rfl | rfl, hAB⟩
    · exact .invCov hAB
    · exact .covCov hAB

/-- Exact characterization of `FieldSub vA TA .contra TB`. -/
theorem fieldSub_contra_iff (vA : Variance) (TA TB : OTy) :
    FieldSub vA TA .contra TB ↔ (vA = .inv ∨ vA = .contra) ∧ Sub TB TA := by
  constructor
  · intro h
    cases h with
    | invContra hBA => exact ⟨Or.inl rfl, hBA⟩
    | contraContra hBA => exact ⟨Or.inr rfl, hBA⟩
  · rintro ⟨rfl | rfl, hBA⟩
    · exact .invContra hBA
    · exact .contraContra hBA

/-! ## Section 4: Algorithmic / Structural Subtyping Characterization and Inversion -/

mutual
  /-- Syntax-directed (transitivity-free) structural subtyping relation `AlgSub A B`. -/
  inductive AlgSub : OTy → OTy → Prop
    | top (A : OTy) : AlgSub A .top
    | nat : AlgSub .nat .nat
    | obj {sigA sigB : List (Label × Variance × OTy)} :
        (∀ l vB TB, lookupField sigB l = some (vB, TB) →
          AlgHasMatchingField sigA l vB TB) →
        AlgSub (.objTy sigA) (.objTy sigB)

  /-- Syntax-directed witness that `sigA` provides label `l` matching `(vB, TB)`. -/
  inductive AlgHasMatchingField :
      List (Label × Variance × OTy) → Label → Variance → OTy → Prop
    | mk {sigA : List (Label × Variance × OTy)} {l : Label}
        {vA vB : Variance} {TA TB : OTy} :
        lookupField sigA l = some (vA, TA) →
        AlgFieldSub vA TA vB TB →
        AlgHasMatchingField sigA l vB TB

  /-- Syntax-directed field subtyping `AlgFieldSub vA TA vB TB`. -/
  inductive AlgFieldSub : Variance → OTy → Variance → OTy → Prop
    | invInv {A B : OTy} : AlgSub A B → AlgSub B A → AlgFieldSub .inv A .inv B
    | invCov {A B : OTy} : AlgSub A B → AlgFieldSub .inv A .cov B
    | invContra {A B : OTy} : AlgSub B A → AlgFieldSub .inv A .contra B
    | covCov {A B : OTy} : AlgSub A B → AlgFieldSub .cov A .cov B
    | contraContra {A B : OTy} : AlgSub B A → AlgFieldSub .contra A .contra B
end

/-- Reflexivity of `AlgSub` proved by strong induction on `tySize`. -/
theorem algSub_refl (A : OTy) : AlgSub A A := by
  suffices ∀ n (T : OTy), tySize T ≤ n → AlgSub T T from this (tySize A) A (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro T hle
      have hpos := tySize_pos T
      omega
  | succ k ih =>
      intro T hle
      cases T with
      | top => exact .top .top
      | nat => exact .nat
      | objTy sig =>
          apply AlgSub.obj
          intro l v TB hlook
          have hlt := lookupField_tySize_lt hlook
          have hself : AlgSub TB TB := ih TB (by omega)
          refine .mk hlook ?_
          cases v with
          | inv => exact .invInv hself hself
          | cov => exact .covCov hself
          | contra => exact .contraContra hself

/-- Transitivity of `AlgSub` proved by strong induction on `tySize A + tySize B + tySize C`. -/
theorem algSub_trans {A B C : OTy} (hAB : AlgSub A B) (hBC : AlgSub B C) : AlgSub A C := by
  suffices ∀ n (X Y Z : OTy), tySize X + tySize Y + tySize Z ≤ n →
      AlgSub X Y → AlgSub Y Z → AlgSub X Z from
    this (tySize A + tySize B + tySize C) A B C (Nat.le_refl _) hAB hBC
  intro n
  induction n with
  | zero =>
      intro X Y Z hle _ _
      have hpos := tySize_pos X
      omega
  | succ k ih =>
      intro X Y Z hle hXY hYZ
      cases hYZ with
      | top _ => exact .top X
      | nat =>
          cases hXY with
          | nat => exact .nat
      | @obj sigY sigZ hYZf =>
          cases hXY with
          | @obj sigX _ hXYf =>
              apply AlgSub.obj
              intro l vZ TZ hlZ
              cases hYZf l vZ TZ hlZ with
              | @mk _ _ vY _ TY _ hlY hfYZ =>
                  cases hXYf l vY TY hlY with
                  | @mk _ _ vX _ TX _ hlX hfXY =>
                      have hltX := lookupField_tySize_lt hlX
                      have hltY := lookupField_tySize_lt hlY
                      have hltZ := lookupField_tySize_lt hlZ
                      refine .mk hlX ?_
                      cases hfXY with
                      | invInv h1 h2 =>
                          cases hfYZ with
                          | invInv h3 h4 =>
                              exact .invInv
                                (ih TX TY TZ (by omega) h1 h3)
                                (ih TZ TY TX (by omega) h4 h2)
                          | invCov h3 =>
                              exact .invCov (ih TX TY TZ (by omega) h1 h3)
                          | invContra h4 =>
                              exact .invContra (ih TZ TY TX (by omega) h4 h2)
                      | invCov h1 =>
                          cases hfYZ with
                          | covCov h3 => exact .invCov (ih TX TY TZ (by omega) h1 h3)
                      | invContra h2 =>
                          cases hfYZ with
                          | contraContra h4 => exact .invContra (ih TZ TY TX (by omega) h4 h2)
                      | covCov h1 =>
                          cases hfYZ with
                          | covCov h3 => exact .covCov (ih TX TY TZ (by omega) h1 h3)
                      | contraContra h2 =>
                          cases hfYZ with
                          | contraContra h4 => exact .contraContra (ih TZ TY TX (by omega) h4 h2)

/-- Forward sound embedding from declarative `Sub` to algorithmic `AlgSub` (transitivity
elimination). -/
theorem sub_to_algSub {A B : OTy} (h : Sub A B) : AlgSub A B := by
  exact @Sub.rec
    (motive_1 := fun X Y _ => AlgSub X Y)
    (motive_2 := fun sigA l vB TB _ => AlgHasMatchingField sigA l vB TB)
    (motive_3 := fun vX TX vY TY _ => AlgFieldSub vX TX vY TY)
    (fun X => .top X)
    (fun X => algSub_refl X)
    (fun _ _ ih1 ih2 => algSub_trans ih1 ih2)
    (fun _ ih => .obj ih)
    (fun hlA _ ih => .mk hlA ih)
    (fun _ _ ih1 ih2 => .invInv ih1 ih2)
    (fun _ ih => .invCov ih)
    (fun _ ih => .invContra ih)
    (fun _ ih => .covCov ih)
    (fun _ ih => .contraContra ih)
    A B h

/-- Backward embedding from algorithmic `AlgSub` to declarative `Sub`. -/
theorem algSub_to_sub {A B : OTy} (h : AlgSub A B) : Sub A B := by
  exact @AlgSub.rec
    (motive_1 := fun X Y _ => Sub X Y)
    (motive_2 := fun sigA l vB TB _ => HasMatchingField sigA l vB TB)
    (motive_3 := fun vX TX vY TY _ => FieldSub vX TX vY TY)
    (fun X => .top X)
    (.refl .nat)
    (fun _ ih => .obj ih)
    (fun hlA _ ih => .mk hlA ih)
    (fun _ _ ih1 ih2 => .invInv ih1 ih2)
    (fun _ ih => .invCov ih)
    (fun _ ih => .invContra ih)
    (fun _ ih => .covCov ih)
    (fun _ ih => .contraContra ih)
    A B h

/-- Exact equivalence between declarative `Sub` and transitivity-free `AlgSub`. -/
theorem sub_iff_algSub (A B : OTy) : Sub A B ↔ AlgSub A B :=
  ⟨sub_to_algSub, algSub_to_sub⟩

/-- Exact equivalence between `FieldSub` and `AlgFieldSub`. -/
theorem fieldSub_iff_algFieldSub (vA : Variance) (TA : OTy) (vB : Variance) (TB : OTy) :
    FieldSub vA TA vB TB ↔ AlgFieldSub vA TA vB TB := by
  constructor
  · intro h
    cases h with
    | invInv h1 h2 => exact .invInv (sub_to_algSub h1) (sub_to_algSub h2)
    | invCov h1 => exact .invCov (sub_to_algSub h1)
    | invContra h1 => exact .invContra (sub_to_algSub h1)
    | covCov h1 => exact .covCov (sub_to_algSub h1)
    | contraContra h1 => exact .contraContra (sub_to_algSub h1)
  · intro h
    cases h with
    | invInv h1 h2 => exact .invInv (algSub_to_sub h1) (algSub_to_sub h2)
    | invCov h1 => exact .invCov (algSub_to_sub h1)
    | invContra h1 => exact .invContra (algSub_to_sub h1)
    | covCov h1 => exact .covCov (algSub_to_sub h1)
    | contraContra h1 => exact .contraContra (algSub_to_sub h1)

/-! ### Structural Inversion Corollaries -/

/-- The only supertype of `⊤` is `⊤`. -/
theorem sub_top_left_iff (B : OTy) : Sub .top B ↔ B = .top := by
  constructor
  · intro h
    have ha := sub_to_algSub h
    cases ha with
    | top => rfl
  · rintro rfl
    exact .top .top

/-- The only subtype of `Nat` is `Nat`. -/
theorem sub_nat_right_iff (A : OTy) : Sub A .nat ↔ A = .nat := by
  constructor
  · intro h
    have ha := sub_to_algSub h
    cases ha with
    | nat => rfl
  · rintro rfl
    exact .refl .nat

/-- Supertypes of `Nat` are precisely `Nat` and `⊤`. -/
theorem sub_nat_left_iff (B : OTy) : Sub .nat B ↔ B = .nat ∨ B = .top := by
  constructor
  · intro h
    have ha := sub_to_algSub h
    cases ha with
    | top => exact Or.inr rfl
    | nat => exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact .refl .nat
    · exact .top .nat

/-- Structural inversion for subtyping into an object type: any subtype of `objTy sigB`
must itself be an object type `objTy sigA` matching every field of `sigB` via `FieldSub`. -/
theorem sub_obj_right_inv {A : OTy} {sigB : List (Label × Variance × OTy)}
    (h : Sub A (.objTy sigB)) :
    ∃ sigA, A = .objTy sigA ∧
      (∀ l vB TB, lookupField sigB l = some (vB, TB) →
        ∃ vA TA, lookupField sigA l = some (vA, TA) ∧ FieldSub vA TA vB TB) := by
  have ha := sub_to_algSub h
  cases ha with
  | @obj sigA _ hfields =>
      refine ⟨sigA, rfl, fun l vB TB hlB => ?_⟩
      cases hfields l vB TB hlB with
      | @mk _ _ vA _ TA _ hlA hf =>
          exact ⟨vA, TA, hlA, (fieldSub_iff_algFieldSub vA TA vB TB).mpr hf⟩

/-- Complete structural characterization of object-to-object subtyping. -/
theorem sub_obj_inv (sigA sigB : List (Label × Variance × OTy)) :
    Sub (.objTy sigA) (.objTy sigB) ↔
      (∀ l vB TB, lookupField sigB l = some (vB, TB) →
        ∃ vA TA, lookupField sigA l = some (vA, TA) ∧ FieldSub vA TA vB TB) := by
  constructor
  · intro h
    obtain ⟨sigA', heq, hfields⟩ := sub_obj_right_inv h
    cases heq
    exact hfields
  · exact sub_obj_intro

/-- Exact characterization of invariant single-field object subtyping: requires mutual
subtyping (`Sub A B ∧ Sub B A`), ruling out strict covariant or contravariant depth
refinement on invariant methods. -/
theorem sub_single_inv_iff (l : Label) (A B : OTy) :
    Sub (.objTy [(l, .inv, A)]) (.objTy [(l, .inv, B)]) ↔ Sub A B ∧ Sub B A := by
  rw [sub_obj_inv]
  constructor
  · intro h
    obtain ⟨vA, TA, hlA, hf⟩ := h l .inv B (by simp [lookupField])
    simp only [lookupField, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlA
    rcases hlA with ⟨rfl, rfl⟩
    exact ((fieldSub_inv_iff .inv A B).mp hf).2
  · rintro ⟨hAB, hBA⟩ k vB TB hlB
    by_cases hlk : l = k
    · subst hlk
      simp only [lookupField, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlB
      rcases hlB with ⟨rfl, rfl⟩
      exact ⟨.inv, A, by simp [lookupField], .invInv hAB hBA⟩
    · simp [lookupField, hlk] at hlB

/-! ## Section 5: Computable Decidable Subtyping Checker (`decideSub_iff`) -/

/-- Fuel-bounded computable subtyping checker. Structural recursion on `fuel` avoids
well-founded kernel reduction overhead while remaining exact whenever
`tySize A + tySize B ≤ fuel`. -/
def decideSubAux : Nat → OTy → OTy → Bool
  | 0, _, _ => false
  | _ + 1, _, .top => true
  | _ + 1, .nat, .nat => true
  | fuel + 1, .objTy sigA, .objTy sigB =>
      sigB.all fun (l, _, _) =>
        match lookupField sigB l with
        | none => true
        | some (vB, TB) =>
            match lookupField sigA l with
            | none => false
            | some (vA, TA) =>
                match vA, vB with
                | .inv, .inv => decideSubAux fuel TA TB && decideSubAux fuel TB TA
                | .inv, .cov => decideSubAux fuel TA TB
                | .inv, .contra => decideSubAux fuel TB TA
                | .cov, .cov => decideSubAux fuel TA TB
                | .contra, .contra => decideSubAux fuel TB TA
                | _, _ => false
  | _ + 1, _, _ => false

/-- Exact correctness of `decideSubAux` at any sufficient fuel budget `tySize A + tySize B ≤ fuel`. -/
theorem decideSubAux_iff :
    ∀ (fuel : Nat) (A B : OTy),
      tySize A + tySize B ≤ fuel → (decideSubAux fuel A B = true ↔ AlgSub A B)
  | 0, A, B, hle => by
      have hpos := tySize_pos A
      omega
  | fuel + 1, A, .top, _ => by
      simp [decideSubAux]
      exact .top A
  | fuel + 1, .nat, .nat, _ => by
      simp [decideSubAux]
      exact .nat
  | fuel + 1, .top, .nat, _ => by
      constructor
      · intro h; simp [decideSubAux] at h
      · intro h; cases h
  | fuel + 1, .top, .objTy _, _ => by
      constructor
      · intro h; simp [decideSubAux] at h
      · intro h; cases h
  | fuel + 1, .nat, .objTy _, _ => by
      constructor
      · intro h; simp [decideSubAux] at h
      · intro h; cases h
  | fuel + 1, .objTy _, .nat, _ => by
      constructor
      · intro h; simp [decideSubAux] at h
      · intro h; cases h
  | fuel + 1, .objTy sigA, .objTy sigB, hle => by
      simp only [decideSubAux, List.all_eq_true]
      constructor
      · intro hall
        apply AlgSub.obj
        intro l vB TB hlB
        have hmemB := mem_of_lookupField hlB
        have hitem := hall (l, vB, TB) hmemB
        simp only [hlB] at hitem
        cases hlA : lookupField sigA l with
        | none => simp [hlA] at hitem
        | some pA =>
            rcases pA with ⟨vA, TA⟩
            simp only [hlA] at hitem
            have hltA := lookupField_tySize_lt hlA
            have hltB := lookupField_tySize_lt hlB
            have hbud1 : tySize TA + tySize TB ≤ fuel := by omega
            have hbud2 : tySize TB + tySize TA ≤ fuel := by omega
            refine .mk hlA ?_
            cases vA <;> cases vB <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at hitem
            · exact .invInv
                ((decideSubAux_iff fuel TA TB hbud1).mp hitem.1)
                ((decideSubAux_iff fuel TB TA hbud2).mp hitem.2)
            · exact .invCov ((decideSubAux_iff fuel TA TB hbud1).mp hitem)
            · exact .invContra ((decideSubAux_iff fuel TB TA hbud2).mp hitem)
            · exact .covCov ((decideSubAux_iff fuel TA TB hbud1).mp hitem)
            · exact .contraContra ((decideSubAux_iff fuel TB TA hbud2).mp hitem)
      · intro halg
        cases halg with
        | obj hfields =>
            intro entry _
            rcases entry with ⟨l, _, _⟩
            cases hlB : lookupField sigB l with
            | none => rfl
            | some pB =>
                rcases pB with ⟨vB, TB⟩
                cases hfields l vB TB hlB with
                | @mk _ _ vA _ TA _ hlA hf =>
                    have hltA := lookupField_tySize_lt hlA
                    have hltB := lookupField_tySize_lt hlB
                    have hbud1 : tySize TA + tySize TB ≤ fuel := by omega
                    have hbud2 : tySize TB + tySize TA ≤ fuel := by omega
                    simp only [hlA]
                    cases hf with
                    | invInv h1 h2 =>
                        simp only [Bool.and_eq_true]
                        exact ⟨(decideSubAux_iff fuel TA TB hbud1).mpr h1,
                               (decideSubAux_iff fuel TB TA hbud2).mpr h2⟩
                    | invCov h1 => exact (decideSubAux_iff fuel TA TB hbud1).mpr h1
                    | invContra h1 => exact (decideSubAux_iff fuel TB TA hbud2).mpr h1
                    | covCov h1 => exact (decideSubAux_iff fuel TA TB hbud1).mpr h1
                    | contraContra h1 => exact (decideSubAux_iff fuel TB TA hbud2).mpr h1

/-- Computable Boolean decider for Abadi–Cardelli `Ob_{1<:}` subtyping. -/
def decideSub (A B : OTy) : Bool :=
  decideSubAux (tySize A + tySize B) A B

/-- Soundness and completeness of the computable subtyping decider (`decideSub_iff`). -/
theorem decideSub_iff (A B : OTy) : decideSub A B = true ↔ Sub A B := by
  rw [sub_iff_algSub]
  exact decideSubAux_iff (tySize A + tySize B) A B (Nat.le_refl _)

/-- Computable `Decidable` instance for `Ob_{1<:}` subtyping `Sub A B`. -/
instance instDecidableSub (A B : OTy) : Decidable (Sub A B) :=
  if h : decideSub A B = true then
    isTrue ((decideSub_iff A B).mp h)
  else
    isFalse (fun hsub => h ((decideSub_iff A B).mpr hsub))

/-! ## Section 6: Kernel-Verified Subtyping and Variance Witnesses -/

/-- Canonical 1D point type `[0 :° Nat]`. -/
def Point1DTy : OTy := .objTy [(0, .inv, .nat)]

/-- Canonical 2D point type `[0 :° Nat, 1 :° Nat]`. -/
def Point2DTy : OTy := .objTy [(0, .inv, .nat), (1, .inv, .nat)]

/-- Kernel-checked witness suite validating width, permutation, variance weakening,
covariant/contravariant depth subtyping, and invariant depth rejection via `decide`. -/
theorem ac96_subtyping_decider_witnesses :
    Sub Point2DTy Point1DTy ∧
    ¬ Sub Point1DTy Point2DTy ∧
    Sub (.objTy [(0, .inv, .nat), (1, .inv, .nat)])
        (.objTy [(1, .inv, .nat), (0, .inv, .nat)]) ∧
    Sub (.objTy [(0, .cov, Point2DTy)]) (.objTy [(0, .cov, Point1DTy)]) ∧
    Sub (.objTy [(0, .inv, Point2DTy)]) (.objTy [(0, .cov, Point1DTy)]) ∧
    Sub (.objTy [(0, .contra, Point1DTy)]) (.objTy [(0, .contra, Point2DTy)]) ∧
    Sub (.objTy [(0, .inv, Point1DTy)]) (.objTy [(0, .contra, Point2DTy)]) ∧
    ¬ Sub (.objTy [(0, .inv, Point2DTy)]) (.objTy [(0, .inv, Point1DTy)]) ∧
    ¬ Sub (.objTy [(0, .cov, .nat)]) (.objTy [(0, .inv, .nat)]) ∧
    ¬ Sub (.objTy [(0, .contra, .nat)]) (.objTy [(0, .inv, .nat)]) := by
  decide

end PNP.AC96FirstOrderSubtypingCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Benton (1995) Mixed Linear and Non-Linear (LNL) Type System Core

This module formalizes the syntax, dual typing judgments, structural rules, exact linear
context-splitting discipline, and cut-admissibility theorems of P. N. Benton's landmark CSL '94
paper (*A mixed linear and non-linear logic: Proofs, terms and models*, LNCS 933, pp. 121–135,
1995, `doi:10.1007/bfb0022251`).

## Architecture

1. **Two-World Type System (`ITy`, `LTy`):**
   - *Intuitionistic (Cartesian) types `ITy`:* atomic types `atomI`, terminal unit `unitI` (`1`),
     Cartesian product `prodI` (`X × Y`), intuitionistic function space `arrI` (`X → Y`), and
     the forgetful adjoint modality `G A` embedding linear types into the intuitionistic world.
   - *Linear (Symmetric Monoidal) types `LTy`:* atomic types `atomL`, tensor unit `unitL` (`I`),
     tensor product `tens` (`A ⊗ B`), linear implication `lolli` (`A ⊸ B`), and the free
     adjoint modality `F X` lifting intuitionistic types into the linear world.
   - Girard's exponential modality is defined as the adjunction composite `bang A := F (G A)`.
2. **Usage-Tracked De Bruijn Linear Contexts (`LCtx := List (Option LTy)`):**
   - Intuitionistic contexts `ICtx := List ITy` support full Weakening, Exchange, and Contraction
     via general context renamings (`IRen`).
   - Linear contexts `LCtx := List (Option LTy)` track available (`some A`) and already-allocated
     (`none`) variable slots without index shifting across context splits. Exact disjoint context
     splitting (`Split Δ Δ₁ Δ₂`) partitions every `some A` slot to strictly one branch, enforcing
     no linear weakening and no linear contraction.
3. **Constructive Derivations (`DerI`, `DerL`) and Cut Admissibility:**
   - Proof-relevant derivations `DerI Θ M X` and `DerL Θ Δ E A` (with `Prop`-level typing
     judgments `HasTypeI` and `HasTypeL`) support both constructive categorical semantics and
     metatheoretic reasoning.
   - Proves general intuitionistic renaming (yielding Weakening, Exchange, and Contraction),
     linear `none`-slot insertion (`lshiftDerL`), linear Exchange (`lswapDerL`, `exchangeDerL`),
     parallel intuitionistic substitution (`isubstDerI`, `isubstDerL`), linear substitution
     (`substLDerL`), Cut Admissibility in both worlds (`cutI`, `cutIL`, `cutL`), exact linear
     variable use-once counting (`countLVar_eq_one_of_hasTypeL`), and substitution algebra.

## Prior Art & Attribution

Linear logic was introduced by J.-Y. Girard (1987); its categorical semantics via symmetric
monoidal adjunctions was developed by P. N. Benton, G. M. Bierman, V. de Paiva, and J. M. E.
Hyland (TLCA '93) and distilled into the symmetric two-world LNL calculus by P. N. Benton
(CSL '94, LNCS 933, 1995, `doi:10.1007/bfb0022251`), alongside A. Barber's DILL (1996) and
N. R. Krishnaswami, P. Pradic, and P. N. Benton (POPL '15). Prior mechanizations of linear logic
and LNL-style substructural calculi exist in Coq, Agda, and Lean (including usage-masked and
leftover-splitting de Bruijn encodings due to Allais and Rouvoet–Bach Poulsen–Krebbers–Visser).
This module provides a self-contained Lean 4 formalization integrated with the surrounding
categorical, operational, and complexity modules.
-/

set_option autoImplicit false

namespace PNP.Benton95LNLTypeSystemCore

/-! ## Section 1: Two-World Types (`ITy`, `LTy`) and Contexts -/

mutual
  /-- Intuitionistic (Cartesian / non-linear) types of Benton's LNL logic:
  atomic types `atomI`, unit `1`, product `X × Y`, function space `X → Y`, and `G A`. -/
  inductive ITy : Type where
    | atomI : Nat → ITy
    | unitI : ITy
    | prodI : ITy → ITy → ITy
    | arrI : ITy → ITy → ITy
    | G : LTy → ITy
    deriving DecidableEq, Repr

  /-- Linear (symmetric monoidal) types of Benton's LNL logic:
  atomic types `atomL`, tensor unit `I`, tensor `A ⊗ B`, linear implication `A ⊸ B`, and `F X`. -/
  inductive LTy : Type where
    | atomL : Nat → LTy
    | unitL : LTy
    | tens : LTy → LTy → LTy
    | lolli : LTy → LTy → LTy
    | F : ITy → LTy
    deriving DecidableEq, Repr
end

/-- Girard's linear exponential modality defined as Benton's adjunction composite `!A := F(G(A))`. -/
abbrev bang (A : LTy) : LTy := LTy.F (ITy.G A)

/-- Intuitionistic typing context `Θ` (unrestricted structural rules). -/
abbrev ICtx : Type := List ITy

/-- Linear typing context `Δ`: `some A` marks an available linear variable; `none` marks a
slot allocated to another branch of a split so de Bruijn indices stay aligned across splits. -/
abbrev LCtx : Type := List (Option LTy)

/-- All-`none` linear context of length `n` (contains zero available linear resources). -/
def emptyCtx (n : Nat) : LCtx := List.replicate n none

/-- Linear context wrapping every linear type in `Δ` as an available `some` slot. -/
def allSomeCtx (Δ : List LTy) : LCtx := Δ.map some

/-- Linear context wrapping every linear type `A ∈ Δ` as `some (!A)`. -/
def bangCtx (Δ : List LTy) : LCtx := Δ.map (fun A => some (bang A))

/-- Insert a `none` slot at position `c` in a linear context. -/
def insertNoneAt : Nat → LCtx → LCtx
  | 0, Δ => none :: Δ
  | _ + 1, [] => [none]
  | c + 1, x :: Δ => x :: insertNoneAt c Δ

/-- Erase the slot at position `k` from a linear context. -/
def eraseAt : Nat → LCtx → LCtx
  | _, [] => []
  | 0, _ :: Δ => Δ
  | k + 1, x :: Δ => x :: eraseAt k Δ

/-- Swap adjacent slots `k` and `k + 1` in a linear context (when in bounds). -/
def swapAt : Nat → LCtx → LCtx
  | 0, a :: b :: Δ => b :: a :: Δ
  | k + 1, x :: Δ => x :: swapAt k Δ
  | _, Δ => Δ

/-- Disjoint merge of two split branches `Δ₁` and `Δ₂`, taking `some A` from whichever side owns
each slot. -/
def mergeCtx : LCtx → LCtx → LCtx
  | [], Δ₂ => Δ₂
  | Δ₁, [] => Δ₁
  | none :: Δ₁, y :: Δ₂ => y :: mergeCtx Δ₁ Δ₂
  | some A :: Δ₁, _ :: Δ₂ => some A :: mergeCtx Δ₁ Δ₂

/-- Helper function swapping indices `k` and `k + 1`. -/
def swapIdx (k j : Nat) : Nat :=
  if j == k then k + 1 else if j == k + 1 then k else j

/-! ## Section 2: Linear Context Predicates & Exact Disjoint Splitting -/

/-- `EmptyLin Δ` holds iff every slot in `Δ` is `none` (no unconsumed linear resources). -/
inductive EmptyLin : LCtx → Prop where
  | nil : EmptyLin []
  | cons {Δ : LCtx} : EmptyLin Δ → EmptyLin (none :: Δ)

/-- `SingletonLin Δ k A` holds iff slot `k` of `Δ` is `some A` and all other slots are `none`. -/
inductive SingletonLin : LCtx → Nat → LTy → Prop where
  | here {A : LTy} {Δ : LCtx} : EmptyLin Δ → SingletonLin (some A :: Δ) 0 A
  | there {k : Nat} {A : LTy} {Δ : LCtx} :
      SingletonLin Δ k A → SingletonLin (none :: Δ) (k + 1) A

/-- Exact disjoint splitting `Split Δ Δ₁ Δ₂`: every `some A` slot in `Δ` goes to strictly one
of `Δ₁` or `Δ₂` (never both, never neither), while every `none` slot stays `none` in both. -/
inductive Split : LCtx → LCtx → LCtx → Prop where
  | nil : Split [] [] []
  | none {Δ Δ₁ Δ₂ : LCtx} : Split Δ Δ₁ Δ₂ → Split (none :: Δ) (none :: Δ₁) (none :: Δ₂)
  | left {A : LTy} {Δ Δ₁ Δ₂ : LCtx} :
      Split Δ Δ₁ Δ₂ → Split (some A :: Δ) (some A :: Δ₁) (none :: Δ₂)
  | right {A : LTy} {Δ Δ₁ Δ₂ : LCtx} :
      Split Δ Δ₁ Δ₂ → Split (some A :: Δ) (none :: Δ₁) (some A :: Δ₂)

/-- `emptyCtx n` satisfies `EmptyLin`. -/
theorem emptyLin_emptyCtx : ∀ n : Nat, EmptyLin (emptyCtx n)
  | 0 => EmptyLin.nil
  | n + 1 => EmptyLin.cons (emptyLin_emptyCtx n)

/-- Every slot in an `EmptyLin` context is `none` (never `some (some A)`). -/
theorem emptyLin_getElem?_ne_some {Δ : LCtx} (h : EmptyLin Δ) :
    ∀ (k : Nat) (A : LTy), Δ[k]? ≠ some (some A) := by
  induction h with
  | nil => intro k A hk; simp at hk
  | cons _ ih =>
      intro k A hk
      cases k with
      | zero => simp at hk
      | succ k => exact ih k A (by simpa using hk)

/-- An `EmptyLin` context equals `emptyCtx Δ.length`. -/
theorem emptyLin_eq_emptyCtx {Δ : LCtx} (h : EmptyLin Δ) : Δ = emptyCtx Δ.length := by
  induction h with
  | nil => rfl
  | cons _ ih =>
      rw [emptyCtx, List.length_cons, List.replicate_succ]
      exact congrArg (none :: ·) ih

/-- In `SingletonLin Δ k A`, index `k` is strictly within bounds of `Δ`. -/
theorem singletonLin_lt_length {Δ : LCtx} {k : Nat} {A : LTy}
    (h : SingletonLin Δ k A) : k < Δ.length := by
  induction h with
  | here _ => exact Nat.zero_lt_succ _
  | there _ ih => exact Nat.succ_lt_succ ih

/-- In `SingletonLin Δ k A`, lookup at `k` yields `some (some A)`. -/
theorem singletonLin_getElem?_eq {Δ : LCtx} {k : Nat} {A : LTy}
    (h : SingletonLin Δ k A) : Δ[k]? = some (some A) := by
  induction h with
  | here _ => rfl
  | there _ ih => simpa using ih

/-- In `SingletonLin Δ k A`, lookup at any `j ≠ k` never yields `some (some B)`. -/
theorem singletonLin_getElem?_ne {Δ : LCtx} {k : Nat} {A : LTy}
    (h : SingletonLin Δ k A) : ∀ (j : Nat) (B : LTy), j ≠ k → Δ[j]? ≠ some (some B) := by
  induction h with
  | here he =>
      intro j B hne
      cases j with
      | zero => exact absurd rfl hne
      | succ j => exact emptyLin_getElem?_ne_some he j B
  | there _ ih =>
      intro j B hne
      cases j with
      | zero => intro hk; simp at hk
      | succ j => exact ih j B (fun heq => hne (congrArg Nat.succ heq))

/-- `Split` preserves context lengths. -/
theorem split_lengths {Δ Δ₁ Δ₂ : LCtx} (h : Split Δ Δ₁ Δ₂) :
    Δ.length = Δ₁.length ∧ Δ.length = Δ₂.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | none _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩
  | left _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩
  | right _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

/-- Symmetry of `Split`. -/
theorem split_symm {Δ Δ₁ Δ₂ : LCtx} (h : Split Δ Δ₁ Δ₂) : Split Δ Δ₂ Δ₁ := by
  induction h with
  | nil => exact Split.nil
  | none _ ih => exact Split.none ih
  | left _ ih => exact Split.right ih
  | right _ ih => exact Split.left ih

/-- Splitting `Δ` into `Δ` on the left and all-`none` on the right. -/
theorem split_self_empty : ∀ Δ : LCtx, Split Δ Δ (emptyCtx Δ.length)
  | [] => Split.nil
  | none :: Δ => Split.none (split_self_empty Δ)
  | some _ :: Δ => Split.left (split_self_empty Δ)

/-- Splitting `Δ` into all-`none` on the left and `Δ` on the right. -/
theorem split_empty_self (Δ : LCtx) : Split Δ (emptyCtx Δ.length) Δ :=
  split_symm (split_self_empty Δ)

/-- If `Split Δ Δ₁ Δ₂` and `EmptyLin Δ₂`, then `Δ = Δ₁`. -/
theorem split_eq_left_of_emptyRight {Δ Δ₁ Δ₂ : LCtx}
    (hs : Split Δ Δ₁ Δ₂) (he : EmptyLin Δ₂) : Δ = Δ₁ := by
  induction hs with
  | nil => rfl
  | none _ ih => cases he with | cons he' => exact congrArg (none :: ·) (ih he')
  | left _ ih => cases he with | cons he' => exact congrArg (some _ :: ·) (ih he')
  | right _ _ => cases he

/-- If `Split Δ Δ₁ Δ₂` and `EmptyLin Δ₁`, then `Δ = Δ₂`. -/
theorem split_eq_right_of_emptyLeft {Δ Δ₁ Δ₂ : LCtx}
    (hs : Split Δ Δ₁ Δ₂) (he : EmptyLin Δ₁) : Δ = Δ₂ :=
  split_eq_left_of_emptyRight (split_symm hs) he

/-- If `Split Δ Δ₁ Δ₂` and `EmptyLin Δ`, then both `Δ₁` and `Δ₂` are `EmptyLin`. -/
theorem split_empty_both {Δ Δ₁ Δ₂ : LCtx}
    (hs : Split Δ Δ₁ Δ₂) (he : EmptyLin Δ) : EmptyLin Δ₁ ∧ EmptyLin Δ₂ := by
  induction hs with
  | nil => exact ⟨EmptyLin.nil, EmptyLin.nil⟩
  | none _ ih =>
      cases he with
      | cons he' =>
          have ⟨h₁, h₂⟩ := ih he'
          exact ⟨EmptyLin.cons h₁, EmptyLin.cons h₂⟩
  | left _ _ => cases he
  | right _ _ => cases he

/-- Re-associating `Split Δ Δ₁ Δ₂₃` and `Split Δ₂₃ Δ₂ Δ₃` using constructive `mergeCtx`. -/
theorem split_assoc_left {Δ Δ₁ Δ₂₃ Δ₂ Δ₃ : LCtx}
    (h₁ : Split Δ Δ₁ Δ₂₃) (h₂ : Split Δ₂₃ Δ₂ Δ₃) :
    Split Δ (mergeCtx Δ₁ Δ₂) Δ₃ ∧ Split (mergeCtx Δ₁ Δ₂) Δ₁ Δ₂ := by
  induction h₁ generalizing Δ₂ Δ₃ with
  | nil =>
      cases h₂
      exact ⟨Split.nil, Split.nil⟩
  | none _ ih =>
      cases h₂ with
      | none h₂' =>
          have ⟨ha, hb⟩ := ih h₂'
          exact ⟨Split.none ha, Split.none hb⟩
  | left _ ih =>
      cases h₂ with
      | none h₂' =>
          have ⟨ha, hb⟩ := ih h₂'
          exact ⟨Split.left ha, Split.left hb⟩
  | right _ ih =>
      cases h₂ with
      | left h₂' =>
          have ⟨ha, hb⟩ := ih h₂'
          exact ⟨Split.left ha, Split.right hb⟩
      | right h₂' =>
          have ⟨ha, hb⟩ := ih h₂'
          exact ⟨Split.right ha, Split.none hb⟩

/-- Re-associating `Split Δ Δ₁ Δ₂₃` and `Split Δ₂₃ Δ₂ Δ₃` to group `Δ₁` with `Δ₃`. -/
theorem split_assoc_right {Δ Δ₁ Δ₂₃ Δ₂ Δ₃ : LCtx}
    (h₁ : Split Δ Δ₁ Δ₂₃) (h₂ : Split Δ₂₃ Δ₂ Δ₃) :
    Split Δ Δ₂ (mergeCtx Δ₁ Δ₃) ∧ Split (mergeCtx Δ₁ Δ₃) Δ₁ Δ₃ := by
  have ⟨ha, hb⟩ := split_assoc_left h₁ (split_symm h₂)
  exact ⟨split_symm ha, hb⟩

/-- Inserting a `none` slot preserves `EmptyLin`. -/
theorem emptyLin_insertNoneAt (c : Nat) {Δ : LCtx} (he : EmptyLin Δ) :
    EmptyLin (insertNoneAt c Δ) := by
  induction he generalizing c with
  | nil =>
      cases c with
      | zero => exact EmptyLin.cons EmptyLin.nil
      | succ _ => exact EmptyLin.cons EmptyLin.nil
  | cons _ ih =>
      cases c with
      | zero => exact EmptyLin.cons (EmptyLin.cons ‹_›)
      | succ c => exact EmptyLin.cons (ih c)

/-- Inserting a `none` slot shifts `SingletonLin` index by `+1` when `j ≥ c`. -/
theorem singletonLin_insertNoneAt (c : Nat) {j : Nat} {A : LTy} {Δ : LCtx}
    (hs : SingletonLin Δ j A) :
    SingletonLin (insertNoneAt c Δ) (if j < c then j else j + 1) A := by
  induction hs generalizing c with
  | @here B Δ' he =>
      cases c with
      | zero =>
          simp only [insertNoneAt, Nat.not_lt_zero, ↓reduceIte]
          exact SingletonLin.there (SingletonLin.here he)
      | succ c =>
          simp only [insertNoneAt, Nat.zero_lt_succ, ↓reduceIte]
          exact SingletonLin.here (emptyLin_insertNoneAt c he)
  | @there j' B Δ' hs' ih =>
      cases c with
      | zero =>
          simp only [insertNoneAt, Nat.not_lt_zero, ↓reduceIte]
          exact SingletonLin.there (SingletonLin.there hs')
      | succ c =>
          have hstep := ih c
          by_cases hlt : j' < c
          · simp only [hlt, ↓reduceIte] at hstep
            have hlt' : j' + 1 < c + 1 := Nat.succ_lt_succ hlt
            simp only [insertNoneAt, hlt', ↓reduceIte]
            exact SingletonLin.there hstep
          · simp only [hlt, ↓reduceIte] at hstep
            have hlt' : ¬ (j' + 1 < c + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
            simp only [insertNoneAt, hlt', ↓reduceIte]
            exact SingletonLin.there hstep

/-- Inserting a `none` slot preserves `Split`. -/
theorem split_insertNoneAt (c : Nat) {Δ Δ₁ Δ₂ : LCtx} (hs : Split Δ Δ₁ Δ₂) :
    Split (insertNoneAt c Δ) (insertNoneAt c Δ₁) (insertNoneAt c Δ₂) := by
  induction hs generalizing c with
  | nil =>
      cases c <;> exact Split.none Split.nil
  | none _ ih =>
      cases c with
      | zero => exact Split.none (Split.none ‹_›)
      | succ c => exact Split.none (ih c)
  | left _ ih =>
      cases c with
      | zero => exact Split.none (Split.left ‹_›)
      | succ c => exact Split.left (ih c)
  | right _ ih =>
      cases c with
      | zero => exact Split.none (Split.right ‹_›)
      | succ c => exact Split.right (ih c)

/-- Erasing a slot preserves `EmptyLin`. -/
theorem emptyLin_eraseAt (k : Nat) {Δ : LCtx} (he : EmptyLin Δ) :
    EmptyLin (eraseAt k Δ) := by
  induction he generalizing k with
  | nil => simpa [eraseAt] using EmptyLin.nil
  | cons he' ih =>
      cases k with
      | zero => exact he'
      | succ k => exact EmptyLin.cons (ih k)

/-- Erasing a slot preserves `Split`. -/
theorem split_eraseAt (k : Nat) {Δ Δ₁ Δ₂ : LCtx} (hs : Split Δ Δ₁ Δ₂) :
    Split (eraseAt k Δ) (eraseAt k Δ₁) (eraseAt k Δ₂) := by
  induction hs generalizing k with
  | nil => simpa [eraseAt] using Split.nil
  | none hs' ih =>
      cases k with
      | zero => exact hs'
      | succ k => exact Split.none (ih k)
  | left hs' ih =>
      cases k with
      | zero => exact hs'
      | succ k => exact Split.left (ih k)
  | right hs' ih =>
      cases k with
      | zero => exact hs'
      | succ k => exact Split.right (ih k)

/-- Erasing a `none` slot from `SingletonLin Δ j A` implies `j ≠ k` and updates `j`. -/
theorem singletonLin_eraseAt_none {k j : Nat} {A : LTy} {Δ : LCtx}
    (hs : SingletonLin Δ j A) (hnone : Δ[k]? = some none) :
    j ≠ k ∧ SingletonLin (eraseAt k Δ) (if j < k then j else j - 1) A := by
  induction hs generalizing k with
  | @here B Δ' he =>
      cases k with
      | zero => simp at hnone
      | succ k =>
          refine ⟨(Nat.succ_ne_zero k).symm, ?_⟩
          simp only [eraseAt, Nat.zero_lt_succ, ↓reduceIte]
          exact SingletonLin.here (emptyLin_eraseAt k he)
  | @there j' B Δ' hs' ih =>
      cases k with
      | zero =>
          refine ⟨Nat.succ_ne_zero j', ?_⟩
          simp only [eraseAt, Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact hs'
      | succ k =>
          have hnone' : Δ'[k]? = some none := by simpa using hnone
          rcases ih hnone' with ⟨hne, hstep⟩
          refine ⟨fun h => hne (Nat.succ.inj h), ?_⟩
          by_cases hlt : j' < k
          · simp only [hlt, ↓reduceIte] at hstep
            have hlt' : j' + 1 < k + 1 := Nat.succ_lt_succ hlt
            simp only [eraseAt, hlt', ↓reduceIte]
            exact SingletonLin.there hstep
          · simp only [hlt, ↓reduceIte] at hstep
            have hlt' : ¬ (j' + 1 < k + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
            have heq : j' + 1 - 1 = (j' - 1) + 1 := by omega
            simp only [eraseAt, hlt', ↓reduceIte, heq]
            exact SingletonLin.there hstep

/-- Erasing a `some A` slot from `SingletonLin Δ j B` forces `j = k`, `A = B`, and
`EmptyLin (eraseAt k Δ)`. -/
theorem singletonLin_eraseAt_some {k j : Nat} {A B : LTy} {Δ : LCtx}
    (hs : SingletonLin Δ j B) (hsome : Δ[k]? = some (some A)) :
    j = k ∧ A = B ∧ EmptyLin (eraseAt k Δ) := by
  induction hs generalizing k with
  | @here C Δ' he =>
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hsome
          exact ⟨rfl, hsome.symm, he⟩
      | succ k =>
          exact False.elim (emptyLin_getElem?_ne_some he k A (by simpa using hsome))
  | @there j' C Δ' hs' ih =>
      cases k with
      | zero => simp at hsome
      | succ k =>
          rcases ih (by simpa using hsome) with ⟨rfl, rfl, he'⟩
          exact ⟨rfl, rfl, EmptyLin.cons he'⟩

/-- Swapping two adjacent slots preserves `EmptyLin`. -/
theorem emptyLin_swapAt (k : Nat) {Δ : LCtx} (he : EmptyLin Δ) :
    EmptyLin (swapAt k Δ) := by
  induction k generalizing Δ with
  | zero =>
      cases he with
      | nil => exact EmptyLin.nil
      | cons he₁ =>
          cases he₁ with
          | nil => exact EmptyLin.cons EmptyLin.nil
          | cons he₂ => exact EmptyLin.cons (EmptyLin.cons he₂)
  | succ k ih =>
      cases he with
      | nil => exact EmptyLin.nil
      | cons he' => exact EmptyLin.cons (ih he')

/-- Swapping two adjacent slots preserves `Split`. -/
theorem split_swapAt (k : Nat) {Δ Δ₁ Δ₂ : LCtx} (hs : Split Δ Δ₁ Δ₂) :
    Split (swapAt k Δ) (swapAt k Δ₁) (swapAt k Δ₂) := by
  induction k generalizing Δ Δ₁ Δ₂ with
  | zero =>
      cases hs with
      | nil => exact Split.nil
      | none hs₁ =>
          cases hs₁ with
          | nil => exact Split.none Split.nil
          | none hs₂ => exact Split.none (Split.none hs₂)
          | left hs₂ => exact Split.left (Split.none hs₂)
          | right hs₂ => exact Split.right (Split.none hs₂)
      | left hs₁ =>
          cases hs₁ with
          | nil => exact Split.left Split.nil
          | none hs₂ => exact Split.none (Split.left hs₂)
          | left hs₂ => exact Split.left (Split.left hs₂)
          | right hs₂ => exact Split.right (Split.left hs₂)
      | right hs₁ =>
          cases hs₁ with
          | nil => exact Split.right Split.nil
          | none hs₂ => exact Split.none (Split.right hs₂)
          | left hs₂ => exact Split.left (Split.right hs₂)
          | right hs₂ => exact Split.right (Split.right hs₂)
  | succ k ih =>
      cases hs with
      | nil => exact Split.nil
      | none hs' => exact Split.none (ih hs')
      | left hs' => exact Split.left (ih hs')
      | right hs' => exact Split.right (ih hs')

/-- `swapIdx` commutes with `Nat.succ`. -/
theorem swapIdx_succ (k j : Nat) : swapIdx (k + 1) (j + 1) = swapIdx k j + 1 := by
  unfold swapIdx
  by_cases h1 : j = k
  · subst h1; simp
  · by_cases h2 : j = k + 1
    · subst h2; simp
    · simp [h1, h2]

/-- Swapping two in-bounds adjacent slots updates `SingletonLin` via `swapIdx`. -/
theorem singletonLin_swapAt {k j : Nat} {A : LTy} {Δ : LCtx}
    (hs : SingletonLin Δ j A) (hb : k + 1 < Δ.length) :
    SingletonLin (swapAt k Δ) (swapIdx k j) A := by
  induction k generalizing j Δ with
  | zero =>
      cases hs with
      | here he =>
          cases he with
          | nil => simp at hb
          | cons he' =>
              simpa [swapAt, swapIdx] using SingletonLin.there (SingletonLin.here he')
      | there hs' =>
          cases hs' with
          | here he' =>
              simpa [swapAt, swapIdx] using SingletonLin.here (EmptyLin.cons he')
          | @there j'' _ _ hs'' =>
              have hne0 : (j'' + 2 == 0) = false := beq_false_of_ne (by omega)
              have hne1 : (j'' + 2 == 1) = false := beq_false_of_ne (by omega)
              simp only [swapAt, swapIdx, hne0, hne1, Bool.false_eq_true, ↓reduceIte]
              exact SingletonLin.there (SingletonLin.there hs'')
  | succ k ih =>
      cases hs with
      | here he =>
          have h1 : (0 == k + 1) = false := beq_false_of_ne (by omega)
          have h2 : (0 == k + 1 + 1) = false := beq_false_of_ne (by omega)
          simp only [swapAt, swapIdx, h1, h2, Bool.false_eq_true, ↓reduceIte]
          exact SingletonLin.here (emptyLin_swapAt k he)
      | @there j' _ Δ' hs' =>
          have hb' : k + 1 < Δ'.length := by simp at hb; omega
          rw [swapIdx_succ]
          exact SingletonLin.there (ih hs' hb')

/-- Lookup lemma connecting `Split Δ Δ₁ Δ₂` to `some (some B)` slots. -/
theorem split_getElem?_some {Δ Δ₁ Δ₂ : LCtx} (hs : Split Δ Δ₁ Δ₂) :
    ∀ (k : Nat) (B : LTy), Δ[k]? = some (some B) →
      (Δ₁[k]? = some (some B) ∧ Δ₂[k]? = some none) ∨
      (Δ₁[k]? = some none ∧ Δ₂[k]? = some (some B)) := by
  induction hs with
  | nil => intro k B hk; simp at hk
  | none _ ih =>
      intro k B hk
      cases k with
      | zero => simp at hk
      | succ k => exact ih k B (by simpa using hk)
  | left _ ih =>
      intro k B hk
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact Or.inl ⟨rfl, rfl⟩
      | succ k => exact ih k B (by simpa using hk)
  | right _ ih =>
      intro k B hk
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact Or.inr ⟨rfl, rfl⟩
      | succ k => exact ih k B (by simpa using hk)

/-- Lookup lemma connecting `Split Δ Δ₁ Δ₂` to `some none` slots. -/
theorem split_getElem?_none {Δ Δ₁ Δ₂ : LCtx} (hs : Split Δ Δ₁ Δ₂) :
    ∀ (k : Nat), Δ[k]? = some none → Δ₁[k]? = some none ∧ Δ₂[k]? = some none := by
  induction hs with
  | nil => intro k hk; simp at hk
  | none _ ih =>
      intro k hk
      cases k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k => exact ih k (by simpa using hk)
  | left _ ih =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ k => exact ih k (by simpa using hk)
  | right _ ih =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ k => exact ih k (by simpa using hk)

/-! ## Section 3: Two-World Terms (`ITerm`, `LTerm`), Renamings, Substitutions, & Linear Counts -/

mutual
  /-- Intuitionistic terms of Benton's LNL calculus (`Θ ⊢_I M : X`). -/
  inductive ITerm : Type where
    | ivar : Nat → ITerm
    | starI : ITerm
    | pairI : ITerm → ITerm → ITerm
    | fstI : ITerm → ITerm
    | sndI : ITerm → ITerm
    | lamI : ITy → ITerm → ITerm
    | appI : ITerm → ITerm → ITerm
    | boxG : LTerm → ITerm
    deriving DecidableEq, Repr

  /-- Linear terms of Benton's LNL calculus (`Θ ; Δ ⊢_L E : A`). -/
  inductive LTerm : Type where
    | lvar : Nat → LTerm
    | starL : LTerm
    | letUnitL : LTerm → LTerm → LTerm
    | pairL : LTerm → LTerm → LTerm
    | letPairL : LTerm → LTerm → LTerm
    | lamL : LTy → LTerm → LTerm
    | appL : LTerm → LTerm → LTerm
    | liftF : ITerm → LTerm
    | letF : ITy → LTerm → LTerm → LTerm
    | derelictG : ITerm → LTerm
    deriving DecidableEq, Repr
end

/-- Lift an intuitionistic variable renaming `ρ` under one intuitionistic binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

mutual
  /-- Apply an intuitionistic variable renaming `ρ` to an intuitionistic term. -/
  def irenameI (ρ : Nat → Nat) : ITerm → ITerm
    | ITerm.ivar i => ITerm.ivar (ρ i)
    | ITerm.starI => ITerm.starI
    | ITerm.pairI M N => ITerm.pairI (irenameI ρ M) (irenameI ρ N)
    | ITerm.fstI M => ITerm.fstI (irenameI ρ M)
    | ITerm.sndI M => ITerm.sndI (irenameI ρ M)
    | ITerm.lamI X M => ITerm.lamI X (irenameI (liftRen ρ) M)
    | ITerm.appI M N => ITerm.appI (irenameI ρ M) (irenameI ρ N)
    | ITerm.boxG E => ITerm.boxG (irenameL ρ E)

  /-- Apply an intuitionistic variable renaming `ρ` to a linear term. -/
  def irenameL (ρ : Nat → Nat) : LTerm → LTerm
    | LTerm.lvar k => LTerm.lvar k
    | LTerm.starL => LTerm.starL
    | LTerm.letUnitL E₁ E₂ => LTerm.letUnitL (irenameL ρ E₁) (irenameL ρ E₂)
    | LTerm.pairL E₁ E₂ => LTerm.pairL (irenameL ρ E₁) (irenameL ρ E₂)
    | LTerm.letPairL E₁ E₂ => LTerm.letPairL (irenameL ρ E₁) (irenameL ρ E₂)
    | LTerm.lamL A E => LTerm.lamL A (irenameL ρ E)
    | LTerm.appL E₁ E₂ => LTerm.appL (irenameL ρ E₁) (irenameL ρ E₂)
    | LTerm.liftF M => LTerm.liftF (irenameI ρ M)
    | LTerm.letF X E₁ E₂ => LTerm.letF X (irenameL ρ E₁) (irenameL (liftRen ρ) E₂)
    | LTerm.derelictG M => LTerm.derelictG (irenameI ρ M)
end

/-- Intuitionistic weakening renaming (`i ↦ i + 1` for `i ≥ c`). -/
def shiftRen (c i : Nat) : Nat := if i < c then i else i + 1

/-- Shift intuitionistic variables `≥ c` up by `1` in an intuitionistic term. -/
abbrev ishiftI (c : Nat) (M : ITerm) : ITerm := irenameI (shiftRen c) M

/-- Shift intuitionistic variables `≥ c` up by `1` in a linear term. -/
abbrev ishiftL (c : Nat) (E : LTerm) : LTerm := irenameL (shiftRen c) E

/-- Intuitionistic contraction renaming (`0 ↦ 0`, `i + 1 ↦ i`). -/
def contractRen : Nat → Nat
  | 0 => 0
  | i + 1 => i

/-- Lift a parallel intuitionistic substitution `σ` under one intuitionistic binder. -/
def liftISub (σ : Nat → ITerm) : Nat → ITerm
  | 0 => ITerm.ivar 0
  | i + 1 => ishiftI 0 (σ i)

/-- Single intuitionistic substitution environment `0 ↦ M`, `i + 1 ↦ ivar i`. -/
def consISub (M : ITerm) : Nat → ITerm
  | 0 => M
  | i + 1 => ITerm.ivar i

mutual
  /-- Parallel intuitionistic substitution on an intuitionistic term. -/
  def isubstI (σ : Nat → ITerm) : ITerm → ITerm
    | ITerm.ivar i => σ i
    | ITerm.starI => ITerm.starI
    | ITerm.pairI M N => ITerm.pairI (isubstI σ M) (isubstI σ N)
    | ITerm.fstI M => ITerm.fstI (isubstI σ M)
    | ITerm.sndI M => ITerm.sndI (isubstI σ M)
    | ITerm.lamI X M => ITerm.lamI X (isubstI (liftISub σ) M)
    | ITerm.appI M N => ITerm.appI (isubstI σ M) (isubstI σ N)
    | ITerm.boxG E => ITerm.boxG (isubstL σ E)

  /-- Parallel intuitionistic substitution on a linear term. -/
  def isubstL (σ : Nat → ITerm) : LTerm → LTerm
    | LTerm.lvar k => LTerm.lvar k
    | LTerm.starL => LTerm.starL
    | LTerm.letUnitL E₁ E₂ => LTerm.letUnitL (isubstL σ E₁) (isubstL σ E₂)
    | LTerm.pairL E₁ E₂ => LTerm.pairL (isubstL σ E₁) (isubstL σ E₂)
    | LTerm.letPairL E₁ E₂ => LTerm.letPairL (isubstL σ E₁) (isubstL σ E₂)
    | LTerm.lamL A E => LTerm.lamL A (isubstL σ E)
    | LTerm.appL E₁ E₂ => LTerm.appL (isubstL σ E₁) (isubstL σ E₂)
    | LTerm.liftF M => LTerm.liftF (isubstI σ M)
    | LTerm.letF X E₁ E₂ => LTerm.letF X (isubstL σ E₁) (isubstL (liftISub σ) E₂)
    | LTerm.derelictG M => LTerm.derelictG (isubstI σ M)
end

/-- Substitute intuitionistic term `M` for `ivar 0` in intuitionistic term `N`. -/
abbrev substI0 (M N : ITerm) : ITerm := isubstI (consISub M) N

/-- Substitute intuitionistic term `M` for `ivar 0` in linear term `E`. -/
abbrev substIL0 (M : ITerm) (E : LTerm) : LTerm := isubstL (consISub M) E

/-- Shift linear de Bruijn variables `≥ c` up by `1`. Never crosses into `ITerm` because
`boxG E` is always typed under an empty linear context `[]`. -/
def lshift (c : Nat) : LTerm → LTerm
  | LTerm.lvar j => LTerm.lvar (if j < c then j else j + 1)
  | LTerm.starL => LTerm.starL
  | LTerm.letUnitL E₁ E₂ => LTerm.letUnitL (lshift c E₁) (lshift c E₂)
  | LTerm.pairL E₁ E₂ => LTerm.pairL (lshift c E₁) (lshift c E₂)
  | LTerm.letPairL E₁ E₂ => LTerm.letPairL (lshift c E₁) (lshift (c + 2) E₂)
  | LTerm.lamL A E => LTerm.lamL A (lshift (c + 1) E)
  | LTerm.appL E₁ E₂ => LTerm.appL (lshift c E₁) (lshift c E₂)
  | LTerm.liftF M => LTerm.liftF M
  | LTerm.letF X E₁ E₂ => LTerm.letF X (lshift c E₁) (lshift c E₂)
  | LTerm.derelictG M => LTerm.derelictG M

/-- Swap adjacent linear de Bruijn variables `k` and `k + 1`. -/
def lswap (k : Nat) : LTerm → LTerm
  | LTerm.lvar j => LTerm.lvar (swapIdx k j)
  | LTerm.starL => LTerm.starL
  | LTerm.letUnitL E₁ E₂ => LTerm.letUnitL (lswap k E₁) (lswap k E₂)
  | LTerm.pairL E₁ E₂ => LTerm.pairL (lswap k E₁) (lswap k E₂)
  | LTerm.letPairL E₁ E₂ => LTerm.letPairL (lswap k E₁) (lswap (k + 2) E₂)
  | LTerm.lamL A E => LTerm.lamL A (lswap (k + 1) E)
  | LTerm.appL E₁ E₂ => LTerm.appL (lswap k E₁) (lswap k E₂)
  | LTerm.liftF M => LTerm.liftF M
  | LTerm.letF X E₁ E₂ => LTerm.letF X (lswap k E₁) (lswap k E₂)
  | LTerm.derelictG M => LTerm.derelictG M

/-- Linear substitution `substL k E_arg E_body`: replaces linear variable `k` by `E_arg` and
decrements linear variables `> k` by `1`. -/
def substL (k : Nat) (E_arg : LTerm) : LTerm → LTerm
  | LTerm.lvar j =>
      if j == k then E_arg else LTerm.lvar (if j < k then j else j - 1)
  | LTerm.starL => LTerm.starL
  | LTerm.letUnitL E₁ E₂ => LTerm.letUnitL (substL k E_arg E₁) (substL k E_arg E₂)
  | LTerm.pairL E₁ E₂ => LTerm.pairL (substL k E_arg E₁) (substL k E_arg E₂)
  | LTerm.letPairL E₁ E₂ =>
      LTerm.letPairL (substL k E_arg E₁) (substL (k + 2) (lshift 0 (lshift 0 E_arg)) E₂)
  | LTerm.lamL A E => LTerm.lamL A (substL (k + 1) (lshift 0 E_arg) E)
  | LTerm.appL E₁ E₂ => LTerm.appL (substL k E_arg E₁) (substL k E_arg E₂)
  | LTerm.liftF M => LTerm.liftF M
  | LTerm.letF X E₁ E₂ => LTerm.letF X (substL k E_arg E₁) (substL k (ishiftL 0 E_arg) E₂)
  | LTerm.derelictG M => LTerm.derelictG M

/-- Substitute linear term `E_arg` for `lvar 0` in `E_body`. -/
abbrev substL0 (E_arg E_body : LTerm) : LTerm := substL 0 E_arg E_body

/-- Exact syntactic count of free occurrences of linear variable `k` in `E`. -/
def countLVar (k : Nat) : LTerm → Nat
  | LTerm.lvar j => if j == k then 1 else 0
  | LTerm.starL => 0
  | LTerm.letUnitL E₁ E₂ => countLVar k E₁ + countLVar k E₂
  | LTerm.pairL E₁ E₂ => countLVar k E₁ + countLVar k E₂
  | LTerm.letPairL E₁ E₂ => countLVar k E₁ + countLVar (k + 2) E₂
  | LTerm.lamL _ E => countLVar (k + 1) E
  | LTerm.appL E₁ E₂ => countLVar k E₁ + countLVar k E₂
  | LTerm.liftF _ => 0
  | LTerm.letF _ E₁ E₂ => countLVar k E₁ + countLVar k E₂
  | LTerm.derelictG _ => 0

/-! ## Section 4: Dual Typing Derivations (`DerI`, `DerL`) and Judgments -/

mutual
  /-- Proof-relevant intuitionistic typing derivations `Θ ⊢_I M : X`. -/
  inductive DerI : ICtx → ITerm → ITy → Type where
    | ivar {Θ : ICtx} {i : Nat} {X : ITy} :
        Θ[i]? = some X → DerI Θ (ITerm.ivar i) X
    | starI {Θ : ICtx} :
        DerI Θ ITerm.starI ITy.unitI
    | pairI {Θ : ICtx} {M N : ITerm} {X Y : ITy} :
        DerI Θ M X → DerI Θ N Y → DerI Θ (ITerm.pairI M N) (ITy.prodI X Y)
    | fstI {Θ : ICtx} {M : ITerm} {X Y : ITy} :
        DerI Θ M (ITy.prodI X Y) → DerI Θ (ITerm.fstI M) X
    | sndI {Θ : ICtx} {M : ITerm} {X Y : ITy} :
        DerI Θ M (ITy.prodI X Y) → DerI Θ (ITerm.sndI M) Y
    | lamI {Θ : ICtx} {X Y : ITy} {M : ITerm} :
        DerI (X :: Θ) M Y → DerI Θ (ITerm.lamI X M) (ITy.arrI X Y)
    | appI {Θ : ICtx} {M N : ITerm} {X Y : ITy} :
        DerI Θ M (ITy.arrI X Y) → DerI Θ N X → DerI Θ (ITerm.appI M N) Y
    | boxG {Θ : ICtx} {E : LTerm} {A : LTy} :
        DerL Θ [] E A → DerI Θ (ITerm.boxG E) (ITy.G A)

  /-- Proof-relevant linear typing derivations `Θ ; Δ ⊢_L E : A`. -/
  inductive DerL : ICtx → LCtx → LTerm → LTy → Type where
    | lvar {Θ : ICtx} {Δ : LCtx} {k : Nat} {A : LTy} :
        SingletonLin Δ k A → DerL Θ Δ (LTerm.lvar k) A
    | starL {Θ : ICtx} {Δ : LCtx} :
        EmptyLin Δ → DerL Θ Δ LTerm.starL LTy.unitL
    | letUnitL {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {E₁ E₂ : LTerm} {C : LTy} :
        Split Δ Δ₁ Δ₂ →
        DerL Θ Δ₁ E₁ LTy.unitL → DerL Θ Δ₂ E₂ C →
        DerL Θ Δ (LTerm.letUnitL E₁ E₂) C
    | pairL {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {E₁ E₂ : LTerm} {A B : LTy} :
        Split Δ Δ₁ Δ₂ →
        DerL Θ Δ₁ E₁ A → DerL Θ Δ₂ E₂ B →
        DerL Θ Δ (LTerm.pairL E₁ E₂) (LTy.tens A B)
    | letPairL {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {E₁ E₂ : LTerm} {A B C : LTy} :
        Split Δ Δ₁ Δ₂ →
        DerL Θ Δ₁ E₁ (LTy.tens A B) →
        DerL Θ (some A :: some B :: Δ₂) E₂ C →
        DerL Θ Δ (LTerm.letPairL E₁ E₂) C
    | lamL {Θ : ICtx} {Δ : LCtx} {A B : LTy} {E : LTerm} :
        DerL Θ (some A :: Δ) E B → DerL Θ Δ (LTerm.lamL A E) (LTy.lolli A B)
    | appL {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {E₁ E₂ : LTerm} {A B : LTy} :
        Split Δ Δ₁ Δ₂ →
        DerL Θ Δ₁ E₁ (LTy.lolli A B) → DerL Θ Δ₂ E₂ A →
        DerL Θ Δ (LTerm.appL E₁ E₂) B
    | liftF {Θ : ICtx} {Δ : LCtx} {M : ITerm} {X : ITy} :
        EmptyLin Δ → DerI Θ M X → DerL Θ Δ (LTerm.liftF M) (LTy.F X)
    | letF {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {X : ITy} {E₁ E₂ : LTerm} {C : LTy} :
        Split Δ Δ₁ Δ₂ →
        DerL Θ Δ₁ E₁ (LTy.F X) →
        DerL (X :: Θ) Δ₂ E₂ C →
        DerL Θ Δ (LTerm.letF X E₁ E₂) C
    | derelictG {Θ : ICtx} {Δ : LCtx} {M : ITerm} {A : LTy} :
        EmptyLin Δ → DerI Θ M (ITy.G A) → DerL Θ Δ (LTerm.derelictG M) A
end

/-- `Prop`-level intuitionistic typing judgment `Θ ⊢_I M : X`. -/
def HasTypeI (Θ : ICtx) (M : ITerm) (X : ITy) : Prop := Nonempty (DerI Θ M X)

/-- `Prop`-level linear typing judgment `Θ ; Δ ⊢_L E : A`. -/
def HasTypeL (Θ : ICtx) (Δ : LCtx) (E : LTerm) (A : LTy) : Prop := Nonempty (DerL Θ Δ E A)

/-! ## Section 5: Structural Rules (Intuitionistic Weakening, Exchange, Contraction & Linear Exchange) -/

/-- Context-preserving intuitionistic variable renaming `ρ : Θ → Θ'`. -/
def IRen (Θ Θ' : ICtx) (ρ : Nat → Nat) : Prop :=
  ∀ (i : Nat) (X : ITy), Θ[i]? = some X → Θ'[ρ i]? = some X

/-- Lifting a context-preserving renaming under a newly bound intuitionistic type `Z`. -/
theorem iren_lift {Θ Θ' : ICtx} {ρ : Nat → Nat} (hρ : IRen Θ Θ' ρ) (Z : ITy) :
    IRen (Z :: Θ) (Z :: Θ') (liftRen ρ) := by
  intro i X hi
  cases i with
  | zero => simpa [liftRen] using hi
  | succ i => simpa [liftRen] using hρ i X (by simpa using hi)

/-- Weakening renaming `shiftRen 0` maps `Θ` into `Y :: Θ`. -/
theorem iren_weaken (Y : ITy) (Θ : ICtx) : IRen Θ (Y :: Θ) (shiftRen 0) := by
  intro i X hi
  simpa [shiftRen] using hi

/-- Exchange renaming `swapIdx 0` maps `X :: Y :: Θ` into `Y :: X :: Θ`. -/
theorem iren_exchange (X Y : ITy) (Θ : ICtx) :
    IRen (X :: Y :: Θ) (Y :: X :: Θ) (swapIdx 0) := by
  intro i Z hi
  cases i with
  | zero => simpa [swapIdx] using hi
  | succ i =>
      cases i with
      | zero => simpa [swapIdx] using hi
      | succ i =>
          have h1 : (i + 2 == 0) = false := beq_false_of_ne (by omega)
          have h2 : (i + 2 == 1) = false := beq_false_of_ne (by omega)
          simpa [swapIdx, h1, h2] using hi

/-- Contraction renaming `contractRen` maps `X :: X :: Θ` into `X :: Θ`. -/
theorem iren_contract (X : ITy) (Θ : ICtx) :
    IRen (X :: X :: Θ) (X :: Θ) contractRen := by
  intro i Z hi
  cases i with
  | zero => simpa [contractRen] using hi
  | succ i => simpa [contractRen] using hi

mutual
  /-- General intuitionistic renaming preserves intuitionistic derivations. -/
  def renameDerI {Θ Θ' : ICtx} {ρ : Nat → Nat} (hρ : IRen Θ Θ' ρ) :
      ∀ {M : ITerm} {X : ITy}, DerI Θ M X → DerI Θ' (irenameI ρ M) X
    | _, _, DerI.ivar hi => DerI.ivar (hρ _ _ hi)
    | _, _, DerI.starI => DerI.starI
    | _, _, DerI.pairI d₁ d₂ => DerI.pairI (renameDerI hρ d₁) (renameDerI hρ d₂)
    | _, _, DerI.fstI d => DerI.fstI (renameDerI hρ d)
    | _, _, DerI.sndI d => DerI.sndI (renameDerI hρ d)
    | _, _, DerI.lamI d => DerI.lamI (renameDerI (iren_lift hρ _) d)
    | _, _, DerI.appI d₁ d₂ => DerI.appI (renameDerI hρ d₁) (renameDerI hρ d₂)
    | _, _, DerI.boxG d => DerI.boxG (renameDerL hρ d)

  /-- General intuitionistic renaming preserves linear derivations. -/
  def renameDerL {Θ Θ' : ICtx} {ρ : Nat → Nat} (hρ : IRen Θ Θ' ρ) :
      ∀ {Δ : LCtx} {E : LTerm} {A : LTy}, DerL Θ Δ E A → DerL Θ' Δ (irenameL ρ E) A
    | _, _, _, DerL.lvar hs => DerL.lvar hs
    | _, _, _, DerL.starL he => DerL.starL he
    | _, _, _, DerL.letUnitL hs d₁ d₂ =>
        DerL.letUnitL hs (renameDerL hρ d₁) (renameDerL hρ d₂)
    | _, _, _, DerL.pairL hs d₁ d₂ =>
        DerL.pairL hs (renameDerL hρ d₁) (renameDerL hρ d₂)
    | _, _, _, DerL.letPairL hs d₁ d₂ =>
        DerL.letPairL hs (renameDerL hρ d₁) (renameDerL hρ d₂)
    | _, _, _, DerL.lamL d => DerL.lamL (renameDerL hρ d)
    | _, _, _, DerL.appL hs d₁ d₂ =>
        DerL.appL hs (renameDerL hρ d₁) (renameDerL hρ d₂)
    | _, _, _, DerL.liftF he d => DerL.liftF he (renameDerI hρ d)
    | _, _, _, DerL.letF hs d₁ d₂ =>
        DerL.letF hs (renameDerL hρ d₁) (renameDerL (iren_lift hρ _) d₂)
    | _, _, _, DerL.derelictG he d => DerL.derelictG he (renameDerI hρ d)
end

/-- Intuitionistic Weakening on `DerI`. -/
def weakenDerI {Θ : ICtx} {M : ITerm} {X : ITy} (Y : ITy) (d : DerI Θ M X) :
    DerI (Y :: Θ) (ishiftI 0 M) X :=
  renameDerI (iren_weaken Y Θ) d

/-- Intuitionistic Weakening on `DerL`. -/
def weakenDerIL {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy} (Y : ITy) (d : DerL Θ Δ E A) :
    DerL (Y :: Θ) Δ (ishiftL 0 E) A :=
  renameDerL (iren_weaken Y Θ) d

/-- Intuitionistic Exchange on `DerI`. -/
def exchangeDerI {X Y Z : ITy} {Θ : ICtx} {M : ITerm} (d : DerI (X :: Y :: Θ) M Z) :
    DerI (Y :: X :: Θ) (irenameI (swapIdx 0) M) Z :=
  renameDerI (iren_exchange X Y Θ) d

/-- Intuitionistic Exchange on `DerL`. -/
def exchangeDerIL {X Y : ITy} {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy}
    (d : DerL (X :: Y :: Θ) Δ E A) :
    DerL (Y :: X :: Θ) Δ (irenameL (swapIdx 0) E) A :=
  renameDerL (iren_exchange X Y Θ) d

/-- Intuitionistic Contraction on `DerI`. -/
def contractDerI {X Z : ITy} {Θ : ICtx} {M : ITerm} (d : DerI (X :: X :: Θ) M Z) :
    DerI (X :: Θ) (irenameI contractRen M) Z :=
  renameDerI (iren_contract X Θ) d

/-- Intuitionistic Contraction on `DerL`. -/
def contractDerIL {X : ITy} {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy}
    (d : DerL (X :: X :: Θ) Δ E A) :
    DerL (X :: Θ) Δ (irenameL contractRen E) A :=
  renameDerL (iren_contract X Θ) d

/-- Inserting a `none` slot at index `c` preserves linear derivations (via `lshift c`). -/
def lshiftDerL (c : Nat) : ∀ {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy},
    DerL Θ Δ E A → DerL Θ (insertNoneAt c Δ) (lshift c E) A
  | _, _, _, _, DerL.lvar hs => DerL.lvar (singletonLin_insertNoneAt c hs)
  | _, _, _, _, DerL.starL he => DerL.starL (emptyLin_insertNoneAt c he)
  | _, _, _, _, DerL.letUnitL hs d₁ d₂ =>
      DerL.letUnitL (split_insertNoneAt c hs) (lshiftDerL c d₁) (lshiftDerL c d₂)
  | _, _, _, _, DerL.pairL hs d₁ d₂ =>
      DerL.pairL (split_insertNoneAt c hs) (lshiftDerL c d₁) (lshiftDerL c d₂)
  | _, _, _, _, DerL.letPairL hs d₁ d₂ =>
      DerL.letPairL (split_insertNoneAt c hs) (lshiftDerL c d₁) (lshiftDerL (c + 2) d₂)
  | _, _, _, _, DerL.lamL d => DerL.lamL (lshiftDerL (c + 1) d)
  | _, _, _, _, DerL.appL hs d₁ d₂ =>
      DerL.appL (split_insertNoneAt c hs) (lshiftDerL c d₁) (lshiftDerL c d₂)
  | _, _, _, _, DerL.liftF he d => DerL.liftF (emptyLin_insertNoneAt c he) d
  | _, _, _, _, DerL.letF hs d₁ d₂ =>
      DerL.letF (split_insertNoneAt c hs) (lshiftDerL c d₁) (lshiftDerL c d₂)
  | _, _, _, _, DerL.derelictG he d => DerL.derelictG (emptyLin_insertNoneAt c he) d

/-- Linear Exchange at any in-bounds adjacent pair `k, k+1` preserves linear derivations. -/
def lswapDerL : ∀ {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy} (k : Nat),
    k + 1 < Δ.length → DerL Θ Δ E A → DerL Θ (swapAt k Δ) (lswap k E) A
  | _, _, _, _, k, hb, DerL.lvar hs => DerL.lvar (singletonLin_swapAt hs hb)
  | _, _, _, _, k, _, DerL.starL he => DerL.starL (emptyLin_swapAt k he)
  | _, _, _, _, k, hb, DerL.letUnitL hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_lengths hs
      DerL.letUnitL (split_swapAt k hs)
        (lswapDerL k (h₁ ▸ hb) d₁) (lswapDerL k (h₂ ▸ hb) d₂)
  | _, _, _, _, k, hb, DerL.pairL hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_lengths hs
      DerL.pairL (split_swapAt k hs)
        (lswapDerL k (h₁ ▸ hb) d₁) (lswapDerL k (h₂ ▸ hb) d₂)
  | _, _, _, _, k, hb, DerL.letPairL hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_lengths hs
      DerL.letPairL (split_swapAt k hs)
        (lswapDerL k (h₁ ▸ hb) d₁)
        (lswapDerL (k + 2) (by simp only [List.length_cons]; omega) d₂)
  | _, _, _, _, k, hb, DerL.lamL d =>
      DerL.lamL (lswapDerL (k + 1) (by simp only [List.length_cons]; omega) d)
  | _, _, _, _, k, hb, DerL.appL hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_lengths hs
      DerL.appL (split_swapAt k hs)
        (lswapDerL k (h₁ ▸ hb) d₁) (lswapDerL k (h₂ ▸ hb) d₂)
  | _, _, _, _, k, _, DerL.liftF he d => DerL.liftF (emptyLin_swapAt k he) d
  | _, _, _, _, k, hb, DerL.letF hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_lengths hs
      DerL.letF (split_swapAt k hs)
        (lswapDerL k (h₁ ▸ hb) d₁) (lswapDerL k (h₂ ▸ hb) d₂)
  | _, _, _, _, k, _, DerL.derelictG he d => DerL.derelictG (emptyLin_swapAt k he) d

/-- Linear Exchange at the head of the linear context (`a :: b :: Δ ↦ b :: a :: Δ`). -/
def exchangeDerL {Θ : ICtx} {a b : Option LTy} {Δ : LCtx} {E : LTerm} {C : LTy}
    (d : DerL Θ (a :: b :: Δ) E C) : DerL Θ (b :: a :: Δ) (lswap 0 E) C :=
  lswapDerL 0 (by simp) d

/-! ## Section 6: Intuitionistic Substitution, Linear Substitution, & Cut Admissibility -/

/-- Well-typed parallel intuitionistic substitution environment from `Θ` to `Θ'`. -/
def ISubDer (Θ Θ' : ICtx) (σ : Nat → ITerm) : Type :=
  ∀ (i : Nat) (X : ITy), Θ[i]? = some X → DerI Θ' (σ i) X

/-- Lifting a well-typed intuitionistic substitution under one binder `Z`. -/
def isubDer_lift {Θ Θ' : ICtx} {σ : Nat → ITerm} (hσ : ISubDer Θ Θ' σ) (Z : ITy) :
    ISubDer (Z :: Θ) (Z :: Θ') (liftISub σ) := by
  intro i X hi
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact DerI.ivar rfl
  | succ i =>
      exact weakenDerI Z (hσ i X (by simpa using hi))

/-- Single-variable intuitionistic substitution environment for `consISub M`. -/
def isubDer_cons {Θ : ICtx} {M : ITerm} {X : ITy} (dM : DerI Θ M X) :
    ISubDer (X :: Θ) Θ (consISub M) := by
  intro i Y hi
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact dM
  | succ i =>
      exact DerI.ivar (by simpa using hi)

mutual
  /-- Parallel intuitionistic substitution preserves intuitionistic derivations. -/
  def isubstDerI {Θ Θ' : ICtx} {σ : Nat → ITerm} (hσ : ISubDer Θ Θ' σ) :
      ∀ {M : ITerm} {X : ITy}, DerI Θ M X → DerI Θ' (isubstI σ M) X
    | _, _, DerI.ivar hi => hσ _ _ hi
    | _, _, DerI.starI => DerI.starI
    | _, _, DerI.pairI d₁ d₂ => DerI.pairI (isubstDerI hσ d₁) (isubstDerI hσ d₂)
    | _, _, DerI.fstI d => DerI.fstI (isubstDerI hσ d)
    | _, _, DerI.sndI d => DerI.sndI (isubstDerI hσ d)
    | _, _, DerI.lamI d => DerI.lamI (isubstDerI (isubDer_lift hσ _) d)
    | _, _, DerI.appI d₁ d₂ => DerI.appI (isubstDerI hσ d₁) (isubstDerI hσ d₂)
    | _, _, DerI.boxG d => DerI.boxG (isubstDerL hσ d)

  /-- Parallel intuitionistic substitution preserves linear derivations. -/
  def isubstDerL {Θ Θ' : ICtx} {σ : Nat → ITerm} (hσ : ISubDer Θ Θ' σ) :
      ∀ {Δ : LCtx} {E : LTerm} {A : LTy}, DerL Θ Δ E A → DerL Θ' Δ (isubstL σ E) A
    | _, _, _, DerL.lvar hs => DerL.lvar hs
    | _, _, _, DerL.starL he => DerL.starL he
    | _, _, _, DerL.letUnitL hs d₁ d₂ =>
        DerL.letUnitL hs (isubstDerL hσ d₁) (isubstDerL hσ d₂)
    | _, _, _, DerL.pairL hs d₁ d₂ =>
        DerL.pairL hs (isubstDerL hσ d₁) (isubstDerL hσ d₂)
    | _, _, _, DerL.letPairL hs d₁ d₂ =>
        DerL.letPairL hs (isubstDerL hσ d₁) (isubstDerL hσ d₂)
    | _, _, _, DerL.lamL d => DerL.lamL (isubstDerL hσ d)
    | _, _, _, DerL.appL hs d₁ d₂ =>
        DerL.appL hs (isubstDerL hσ d₁) (isubstDerL hσ d₂)
    | _, _, _, DerL.liftF he d => DerL.liftF he (isubstDerI hσ d)
    | _, _, _, DerL.letF hs d₁ d₂ =>
        DerL.letF hs (isubstDerL hσ d₁) (isubstDerL (isubDer_lift hσ _) d₂)
    | _, _, _, DerL.derelictG he d => DerL.derelictG he (isubstDerI hσ d)
end

/-- **Intuitionistic Cut Admissibility (`cutI`):** substituting `Θ ⊢_I M : X` into
`X :: Θ ⊢_I N : Y` yields `Θ ⊢_I substI0 M N : Y`. -/
def cutI {Θ : ICtx} {M N : ITerm} {X Y : ITy}
    (dM : DerI Θ M X) (dN : DerI (X :: Θ) N Y) : DerI Θ (substI0 M N) Y :=
  isubstDerI (isubDer_cons dM) dN

/-- **Cross-World Intuitionistic-into-Linear Cut Admissibility (`cutIL`):** substituting
`Θ ⊢_I M : X` into `X :: Θ ; Δ ⊢_L E : A` yields `Θ ; Δ ⊢_L substIL0 M E : A`. -/
def cutIL {Θ : ICtx} {Δ : LCtx} {M : ITerm} {E : LTerm} {X : ITy} {A : LTy}
    (dM : DerI Θ M X) (dE : DerL (X :: Θ) Δ E A) : DerL Θ Δ (substIL0 M E) A :=
  isubstDerL (isubDer_cons dM) dE

/-- Substituting for a `none` slot `k` never encounters `lvar k`, so it erases the `none` slot
regardless of `E_arg`. -/
def substLNoneDerL (k : Nat) (E_arg : LTerm) :
    ∀ {Θ : ICtx} {Δ : LCtx} {E : LTerm} {B : LTy},
      Δ[k]? = some none → DerL Θ Δ E B → DerL Θ (eraseAt k Δ) (substL k E_arg E) B
  | _, _, _, _, hnone, DerL.lvar hs => by
      have ⟨hne, hs'⟩ := singletonLin_eraseAt_none hs hnone
      have hbeq : (_ == k) = false := beq_false_of_ne hne
      simpa [substL, hbeq] using DerL.lvar hs'
  | _, _, _, _, _, DerL.starL he =>
      DerL.starL (emptyLin_eraseAt k he)
  | _, _, _, _, hnone, DerL.letUnitL hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_getElem?_none hs k hnone
      DerL.letUnitL (split_eraseAt k hs)
        (substLNoneDerL k E_arg h₁ d₁) (substLNoneDerL k E_arg h₂ d₂)
  | _, _, _, _, hnone, DerL.pairL hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_getElem?_none hs k hnone
      DerL.pairL (split_eraseAt k hs)
        (substLNoneDerL k E_arg h₁ d₁) (substLNoneDerL k E_arg h₂ d₂)
  | _, _, _, _, hnone, DerL.letPairL hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_getElem?_none hs k hnone
      DerL.letPairL (split_eraseAt k hs)
        (substLNoneDerL k E_arg h₁ d₁)
        (substLNoneDerL (k + 2) (lshift 0 (lshift 0 E_arg)) (by simpa using h₂) d₂)
  | _, _, _, _, hnone, DerL.lamL d =>
      DerL.lamL (substLNoneDerL (k + 1) (lshift 0 E_arg) (by simpa using hnone) d)
  | _, _, _, _, hnone, DerL.appL hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_getElem?_none hs k hnone
      DerL.appL (split_eraseAt k hs)
        (substLNoneDerL k E_arg h₁ d₁) (substLNoneDerL k E_arg h₂ d₂)
  | _, _, _, _, _, DerL.liftF he d =>
      DerL.liftF (emptyLin_eraseAt k he) d
  | _, _, _, _, hnone, DerL.letF hs d₁ d₂ =>
      have ⟨h₁, h₂⟩ := split_getElem?_none hs k hnone
      DerL.letF (split_eraseAt k hs)
        (substLNoneDerL k E_arg h₁ d₁) (substLNoneDerL k (ishiftL 0 E_arg) h₂ d₂)
  | _, _, _, _, _, DerL.derelictG he d =>
      DerL.derelictG (emptyLin_eraseAt k he) d

/-- Constructive decision lemma for which branch of `Split Δ₂ Δ₂a Δ₂b` owns slot `k`. -/
def split_decide_some {Δ₂ Δ₂a Δ₂b : LCtx} {k : Nat} {A : LTy}
    (hs : Split Δ₂ Δ₂a Δ₂b) (hk : Δ₂[k]? = some (some A)) :
    PLift (Δ₂a[k]? = some (some A) ∧ Δ₂b[k]? = some none) ⊕
    PLift (Δ₂a[k]? = some none ∧ Δ₂b[k]? = some (some A)) :=
  match h : Δ₂a[k]? with
  | some (some _) =>
      Sum.inl ⟨by
        rcases split_getElem?_some hs k A hk with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
        · exact ⟨by rw [← h]; exact h₁, h₂⟩
        · rw [h] at h₁; cases h₁⟩
  | some none =>
      Sum.inr ⟨by
        rcases split_getElem?_some hs k A hk with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
        · rw [h] at h₁; cases h₁
        · exact ⟨rfl, h₂⟩⟩
  | none =>
      False.elim (by
        rcases split_getElem?_some hs k A hk with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
          (rw [h] at h₁; cases h₁))

/-- **General Linear Substitution (`substLDerL`):** substituting `Θ ; Δ₁ ⊢_L E₁ : A` into slot `k`
(`Δ₂[k]? = some (some A)`) of `Θ ; Δ₂ ⊢_L E₂ : B` under exact context splitting
`Split Δ Δ₁ (eraseAt k Δ₂)` yields `Θ ; Δ ⊢_L substL k E₁ E₂ : B`. -/
def substLDerL : ∀ {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {E₁ E₂ : LTerm} {A B : LTy} (k : Nat),
    Δ₂[k]? = some (some A) → Split Δ Δ₁ (eraseAt k Δ₂) →
    DerL Θ Δ₁ E₁ A → DerL Θ Δ₂ E₂ B →
    DerL Θ Δ (substL k E₁ E₂) B
  | _, Δ, Δ₁, _, _, _, _, _, k, hk, hs, d₁, DerL.lvar hsing => by
      have ⟨hj, hAB, he⟩ := singletonLin_eraseAt_some hsing hk
      subst hj; subst hAB
      have hΔ : Δ = Δ₁ := split_eq_left_of_emptyRight hs he
      subst hΔ
      simpa [substL] using d₁
  | _, _, _, _, _, _, _, _, k, hk, _, _, DerL.starL he =>
      False.elim (emptyLin_getElem?_ne_some he k _ hk)
  | _, _, _, _, _, _, _, _, k, hk, hs, d₁, DerL.letUnitL hsp d₂₁ d₂₂ =>
      match split_decide_some hsp hk with
      | Sum.inl ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_left hs (split_eraseAt k hsp)
          DerL.letUnitL hs_out (substLDerL k h₁ hs_in d₁ d₂₁) (substLNoneDerL k _ h₂ d₂₂)
      | Sum.inr ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_right hs (split_eraseAt k hsp)
          DerL.letUnitL hs_out (substLNoneDerL k _ h₁ d₂₁) (substLDerL k h₂ hs_in d₁ d₂₂)
  | _, _, _, _, _, _, _, _, k, hk, hs, d₁, DerL.pairL hsp d₂₁ d₂₂ =>
      match split_decide_some hsp hk with
      | Sum.inl ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_left hs (split_eraseAt k hsp)
          DerL.pairL hs_out (substLDerL k h₁ hs_in d₁ d₂₁) (substLNoneDerL k _ h₂ d₂₂)
      | Sum.inr ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_right hs (split_eraseAt k hsp)
          DerL.pairL hs_out (substLNoneDerL k _ h₁ d₂₁) (substLDerL k h₂ hs_in d₁ d₂₂)
  | _, _, _, _, _, _, _, _, k, hk, hs, d₁, DerL.letPairL hsp d₂₁ d₂₂ =>
      match split_decide_some hsp hk with
      | Sum.inl ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_left hs (split_eraseAt k hsp)
          DerL.letPairL hs_out (substLDerL k h₁ hs_in d₁ d₂₁)
            (substLNoneDerL (k + 2) (lshift 0 (lshift 0 _)) (by simpa using h₂) d₂₂)
      | Sum.inr ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_right hs (split_eraseAt k hsp)
          have d₁' := lshiftDerL 0 (lshiftDerL 0 d₁)
          DerL.letPairL hs_out (substLNoneDerL k _ h₁ d₂₁)
            (substLDerL (k + 2) (by simpa using h₂) (Split.right (Split.right hs_in)) d₁' d₂₂)
  | _, _, _, _, _, _, _, _, k, hk, hs, d₁, DerL.lamL d₂ =>
      DerL.lamL (substLDerL (k + 1) (by simpa using hk) (Split.right hs) (lshiftDerL 0 d₁) d₂)
  | _, _, _, _, _, _, _, _, k, hk, hs, d₁, DerL.appL hsp d₂₁ d₂₂ =>
      match split_decide_some hsp hk with
      | Sum.inl ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_left hs (split_eraseAt k hsp)
          DerL.appL hs_out (substLDerL k h₁ hs_in d₁ d₂₁) (substLNoneDerL k _ h₂ d₂₂)
      | Sum.inr ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_right hs (split_eraseAt k hsp)
          DerL.appL hs_out (substLNoneDerL k _ h₁ d₂₁) (substLDerL k h₂ hs_in d₁ d₂₂)
  | _, _, _, _, _, _, _, _, k, hk, _, _, DerL.liftF he _ =>
      False.elim (emptyLin_getElem?_ne_some he k _ hk)
  | _, _, _, _, _, _, _, _, k, hk, hs, d₁, DerL.letF hsp d₂₁ d₂₂ =>
      match split_decide_some hsp hk with
      | Sum.inl ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_left hs (split_eraseAt k hsp)
          DerL.letF hs_out (substLDerL k h₁ hs_in d₁ d₂₁) (substLNoneDerL k (ishiftL 0 _) h₂ d₂₂)
      | Sum.inr ⟨⟨h₁, h₂⟩⟩ =>
          have ⟨hs_out, hs_in⟩ := split_assoc_right hs (split_eraseAt k hsp)
          DerL.letF hs_out (substLNoneDerL k _ h₁ d₂₁)
            (substLDerL k h₂ hs_in (weakenDerIL _ d₁) d₂₂)
  | _, _, _, _, _, _, _, _, k, hk, _, _, DerL.derelictG he _ =>
      False.elim (emptyLin_getElem?_ne_some he k _ hk)

/-- **Linear Cut Admissibility (`cutL`):** substituting `Θ ; Δ₁ ⊢_L E₁ : A` for `lvar 0` in
`Θ ; some A :: Δ₂ ⊢_L E₂ : B` under exact context splitting `Split Δ Δ₁ Δ₂` yields
`Θ ; Δ ⊢_L substL0 E₁ E₂ : B`. -/
def cutL {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {E₁ E₂ : LTerm} {A B : LTy}
    (hs : Split Δ Δ₁ Δ₂) (d₁ : DerL Θ Δ₁ E₁ A) (d₂ : DerL Θ (some A :: Δ₂) E₂ B) :
    DerL Θ Δ (substL0 E₁ E₂) B :=
  substLDerL 0 rfl hs d₁ d₂

/-- `Prop`-level intuitionistic Weakening. -/
theorem hasTypeI_weaken {Θ : ICtx} {M : ITerm} {X : ITy} (Y : ITy)
    (h : HasTypeI Θ M X) : HasTypeI (Y :: Θ) (ishiftI 0 M) X :=
  h.elim fun d => ⟨weakenDerI Y d⟩

/-- `Prop`-level intuitionistic Exchange. -/
theorem hasTypeI_exchange {X Y Z : ITy} {Θ : ICtx} {M : ITerm}
    (h : HasTypeI (X :: Y :: Θ) M Z) : HasTypeI (Y :: X :: Θ) (irenameI (swapIdx 0) M) Z :=
  h.elim fun d => ⟨exchangeDerI d⟩

/-- `Prop`-level intuitionistic Contraction. -/
theorem hasTypeI_contract {X Z : ITy} {Θ : ICtx} {M : ITerm}
    (h : HasTypeI (X :: X :: Θ) M Z) : HasTypeI (X :: Θ) (irenameI contractRen M) Z :=
  h.elim fun d => ⟨contractDerI d⟩

/-- `Prop`-level linear Exchange. -/
theorem hasTypeL_exchange {Θ : ICtx} {a b : Option LTy} {Δ : LCtx} {E : LTerm} {C : LTy}
    (h : HasTypeL Θ (a :: b :: Δ) E C) : HasTypeL Θ (b :: a :: Δ) (lswap 0 E) C :=
  h.elim fun d => ⟨exchangeDerL d⟩

/-- `Prop`-level Intuitionistic Cut Admissibility. -/
theorem hasTypeI_cut {Θ : ICtx} {M N : ITerm} {X Y : ITy}
    (hM : HasTypeI Θ M X) (hN : HasTypeI (X :: Θ) N Y) :
    HasTypeI Θ (substI0 M N) Y :=
  hM.elim fun dM => hN.elim fun dN => ⟨cutI dM dN⟩

/-- `Prop`-level Cross-World Intuitionistic-into-Linear Cut Admissibility. -/
theorem hasTypeIL_cut {Θ : ICtx} {Δ : LCtx} {M : ITerm} {E : LTerm} {X : ITy} {A : LTy}
    (hM : HasTypeI Θ M X) (hE : HasTypeL (X :: Θ) Δ E A) :
    HasTypeL Θ Δ (substIL0 M E) A :=
  hM.elim fun dM => hE.elim fun dE => ⟨cutIL dM dE⟩

/-- `Prop`-level Linear Cut Admissibility. -/
theorem hasTypeL_cut {Θ : ICtx} {Δ Δ₁ Δ₂ : LCtx} {E₁ E₂ : LTerm} {A B : LTy}
    (hs : Split Δ Δ₁ Δ₂) (h₁ : HasTypeL Θ Δ₁ E₁ A) (h₂ : HasTypeL Θ (some A :: Δ₂) E₂ B) :
    HasTypeL Θ Δ (substL0 E₁ E₂) B :=
  h₁.elim fun d₁ => h₂.elim fun d₂ => ⟨cutL hs d₁ d₂⟩

/-! ## Section 7: Exact Linear Resource Use-Once Conservation -/

/-- Combined linear variable count invariant on any linear derivation `DerL Θ Δ E A`:
every available slot `some B` occurs with exact count `1`, and every `none` slot occurs `0` times. -/
theorem countLVar_spec_of_derL : ∀ {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy},
    DerL Θ Δ E A →
    (∀ (k : Nat) (B : LTy), Δ[k]? = some (some B) → countLVar k E = 1) ∧
    (∀ (k : Nat), Δ[k]? = some none → countLVar k E = 0)
  | _, _, _, _, DerL.lvar (k := j) hs => by
      constructor
      · intro k B hk
        by_cases hjk : j = k
        · subst hjk; simp [countLVar]
        · exact False.elim (singletonLin_getElem?_ne hs k B (Ne.symm hjk) hk)
      · intro k hk
        by_cases hjk : j = k
        · subst hjk
          have heq := singletonLin_getElem?_eq hs
          rw [heq] at hk; cases hk
        · simp [countLVar, beq_false_of_ne hjk]
  | _, _, _, _, DerL.starL he =>
      ⟨fun k B hk => False.elim (emptyLin_getElem?_ne_some he k B hk),
       fun _ _ => rfl⟩
  | _, _, _, _, DerL.letUnitL hs d₁ d₂ => by
      have ih₁ := countLVar_spec_of_derL d₁
      have ih₂ := countLVar_spec_of_derL d₂
      constructor
      · intro k B hk
        rcases split_getElem?_some hs k B hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [countLVar, ih₁.1 k B h₁, ih₂.2 k h₂]
        · simp [countLVar, ih₁.2 k h₁, ih₂.1 k B h₂]
      · intro k hk
        have ⟨h₁, h₂⟩ := split_getElem?_none hs k hk
        simp [countLVar, ih₁.2 k h₁, ih₂.2 k h₂]
  | _, _, _, _, DerL.pairL hs d₁ d₂ => by
      have ih₁ := countLVar_spec_of_derL d₁
      have ih₂ := countLVar_spec_of_derL d₂
      constructor
      · intro k B hk
        rcases split_getElem?_some hs k B hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [countLVar, ih₁.1 k B h₁, ih₂.2 k h₂]
        · simp [countLVar, ih₁.2 k h₁, ih₂.1 k B h₂]
      · intro k hk
        have ⟨h₁, h₂⟩ := split_getElem?_none hs k hk
        simp [countLVar, ih₁.2 k h₁, ih₂.2 k h₂]
  | _, _, _, _, DerL.letPairL hs d₁ d₂ => by
      have ih₁ := countLVar_spec_of_derL d₁
      have ih₂ := countLVar_spec_of_derL d₂
      constructor
      · intro k B hk
        rcases split_getElem?_some hs k B hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [countLVar, ih₁.1 k B h₁, ih₂.2 (k + 2) (by simpa using h₂)]
        · simp [countLVar, ih₁.2 k h₁, ih₂.1 (k + 2) B (by simpa using h₂)]
      · intro k hk
        have ⟨h₁, h₂⟩ := split_getElem?_none hs k hk
        simp [countLVar, ih₁.2 k h₁, ih₂.2 (k + 2) (by simpa using h₂)]
  | _, _, _, _, DerL.lamL d => by
      have ih := countLVar_spec_of_derL d
      exact ⟨fun k B hk => ih.1 (k + 1) B (by simpa using hk),
             fun k hk => ih.2 (k + 1) (by simpa using hk)⟩
  | _, _, _, _, DerL.appL hs d₁ d₂ => by
      have ih₁ := countLVar_spec_of_derL d₁
      have ih₂ := countLVar_spec_of_derL d₂
      constructor
      · intro k B hk
        rcases split_getElem?_some hs k B hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [countLVar, ih₁.1 k B h₁, ih₂.2 k h₂]
        · simp [countLVar, ih₁.2 k h₁, ih₂.1 k B h₂]
      · intro k hk
        have ⟨h₁, h₂⟩ := split_getElem?_none hs k hk
        simp [countLVar, ih₁.2 k h₁, ih₂.2 k h₂]
  | _, _, _, _, DerL.liftF he _ =>
      ⟨fun k B hk => False.elim (emptyLin_getElem?_ne_some he k B hk),
       fun _ _ => rfl⟩
  | _, _, _, _, DerL.letF hs d₁ d₂ => by
      have ih₁ := countLVar_spec_of_derL d₁
      have ih₂ := countLVar_spec_of_derL d₂
      constructor
      · intro k B hk
        rcases split_getElem?_some hs k B hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · simp [countLVar, ih₁.1 k B h₁, ih₂.2 k h₂]
        · simp [countLVar, ih₁.2 k h₁, ih₂.1 k B h₂]
      · intro k hk
        have ⟨h₁, h₂⟩ := split_getElem?_none hs k hk
        simp [countLVar, ih₁.2 k h₁, ih₂.2 k h₂]
  | _, _, _, _, DerL.derelictG he _ =>
      ⟨fun k B hk => False.elim (emptyLin_getElem?_ne_some he k B hk),
       fun _ _ => rfl⟩

/-- **Exact Linear Use-Once Theorem:** every available linear variable `k` (`Δ[k]? = some (some B)`)
occurs with exact syntactic count `1` in every well-typed `Θ ; Δ ⊢_L E : A`. -/
theorem countLVar_eq_one_of_hasTypeL {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy}
    (h : HasTypeL Θ Δ E A) {k : Nat} {B : LTy} (hk : Δ[k]? = some (some B)) :
    countLVar k E = 1 :=
  h.elim fun d => (countLVar_spec_of_derL d).1 k B hk

/-- Every `none` slot `k` (`Δ[k]? = some none`) occurs with exact count `0` in any well-typed
`Θ ; Δ ⊢_L E : A`. -/
theorem countLVar_eq_zero_of_hasTypeL {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy}
    (h : HasTypeL Θ Δ E A) {k : Nat} (hk : Δ[k]? = some none) :
    countLVar k E = 0 :=
  h.elim fun d => (countLVar_spec_of_derL d).2 k hk

/-! ## Section 8: Syntactic Substitution Algebraic Identities (Supporting Term Model & Reduction) -/

/-- `liftRen id = id`. -/
theorem liftRen_id : liftRen id = id := by
  funext i; cases i <;> rfl

/-- `liftRen (g ∘ f) = liftRen g ∘ liftRen f`. -/
theorem liftRen_comp (g f : Nat → Nat) : liftRen (g ∘ f) = liftRen g ∘ liftRen f := by
  funext i; cases i <;> rfl

mutual
  /-- Renaming by `id` is the identity on `ITerm`. -/
  theorem irenameI_id : ∀ M : ITerm, irenameI id M = M
    | ITerm.ivar _ => rfl
    | ITerm.starI => rfl
    | ITerm.pairI M N => by simp [irenameI, irenameI_id M, irenameI_id N]
    | ITerm.fstI M => by simp [irenameI, irenameI_id M]
    | ITerm.sndI M => by simp [irenameI, irenameI_id M]
    | ITerm.lamI X M => by simp [irenameI, liftRen_id, irenameI_id M]
    | ITerm.appI M N => by simp [irenameI, irenameI_id M, irenameI_id N]
    | ITerm.boxG E => by simp [irenameI, irenameL_id E]

  /-- Renaming by `id` is the identity on `LTerm`. -/
  theorem irenameL_id : ∀ E : LTerm, irenameL id E = E
    | LTerm.lvar _ => rfl
    | LTerm.starL => rfl
    | LTerm.letUnitL E₁ E₂ => by simp [irenameL, irenameL_id E₁, irenameL_id E₂]
    | LTerm.pairL E₁ E₂ => by simp [irenameL, irenameL_id E₁, irenameL_id E₂]
    | LTerm.letPairL E₁ E₂ => by simp [irenameL, irenameL_id E₁, irenameL_id E₂]
    | LTerm.lamL A E => by simp [irenameL, irenameL_id E]
    | LTerm.appL E₁ E₂ => by simp [irenameL, irenameL_id E₁, irenameL_id E₂]
    | LTerm.liftF M => by simp [irenameL, irenameI_id M]
    | LTerm.letF X E₁ E₂ => by simp [irenameL, liftRen_id, irenameL_id E₁, irenameL_id E₂]
    | LTerm.derelictG M => by simp [irenameL, irenameI_id M]
end

mutual
  /-- Composition of intuitionistic renamings on `ITerm`. -/
  theorem irenameI_comp (ρ₂ ρ₁ : Nat → Nat) :
      ∀ M : ITerm, irenameI ρ₂ (irenameI ρ₁ M) = irenameI (ρ₂ ∘ ρ₁) M
    | ITerm.ivar _ => rfl
    | ITerm.starI => rfl
    | ITerm.pairI M N => by simp [irenameI, irenameI_comp ρ₂ ρ₁ M, irenameI_comp ρ₂ ρ₁ N]
    | ITerm.fstI M => by simp [irenameI, irenameI_comp ρ₂ ρ₁ M]
    | ITerm.sndI M => by simp [irenameI, irenameI_comp ρ₂ ρ₁ M]
    | ITerm.lamI X M => by
        simp [irenameI, liftRen_comp, irenameI_comp (liftRen ρ₂) (liftRen ρ₁) M]
    | ITerm.appI M N => by simp [irenameI, irenameI_comp ρ₂ ρ₁ M, irenameI_comp ρ₂ ρ₁ N]
    | ITerm.boxG E => by simp [irenameI, irenameL_comp ρ₂ ρ₁ E]

  /-- Composition of intuitionistic renamings on `LTerm`. -/
  theorem irenameL_comp (ρ₂ ρ₁ : Nat → Nat) :
      ∀ E : LTerm, irenameL ρ₂ (irenameL ρ₁ E) = irenameL (ρ₂ ∘ ρ₁) E
    | LTerm.lvar _ => rfl
    | LTerm.starL => rfl
    | LTerm.letUnitL E₁ E₂ => by simp [irenameL, irenameL_comp ρ₂ ρ₁ E₁, irenameL_comp ρ₂ ρ₁ E₂]
    | LTerm.pairL E₁ E₂ => by simp [irenameL, irenameL_comp ρ₂ ρ₁ E₁, irenameL_comp ρ₂ ρ₁ E₂]
    | LTerm.letPairL E₁ E₂ => by simp [irenameL, irenameL_comp ρ₂ ρ₁ E₁, irenameL_comp ρ₂ ρ₁ E₂]
    | LTerm.lamL A E => by simp [irenameL, irenameL_comp ρ₂ ρ₁ E]
    | LTerm.appL E₁ E₂ => by simp [irenameL, irenameL_comp ρ₂ ρ₁ E₁, irenameL_comp ρ₂ ρ₁ E₂]
    | LTerm.liftF M => by simp [irenameL, irenameI_comp ρ₂ ρ₁ M]
    | LTerm.letF X E₁ E₂ => by
        simp [irenameL, liftRen_comp, irenameL_comp ρ₂ ρ₁ E₁,
          irenameL_comp (liftRen ρ₂) (liftRen ρ₁) E₂]
    | LTerm.derelictG M => by simp [irenameL, irenameI_comp ρ₂ ρ₁ M]
end

/-- `liftISub ITerm.ivar = ITerm.ivar`. -/
theorem liftISub_ivar : liftISub ITerm.ivar = ITerm.ivar := by
  funext i; cases i <;> rfl

mutual
  /-- Parallel substitution by `ITerm.ivar` is the identity on `ITerm`. -/
  theorem isubstI_ivar : ∀ M : ITerm, isubstI ITerm.ivar M = M
    | ITerm.ivar _ => rfl
    | ITerm.starI => rfl
    | ITerm.pairI M N => by simp [isubstI, isubstI_ivar M, isubstI_ivar N]
    | ITerm.fstI M => by simp [isubstI, isubstI_ivar M]
    | ITerm.sndI M => by simp [isubstI, isubstI_ivar M]
    | ITerm.lamI X M => by simp [isubstI, liftISub_ivar, isubstI_ivar M]
    | ITerm.appI M N => by simp [isubstI, isubstI_ivar M, isubstI_ivar N]
    | ITerm.boxG E => by simp [isubstI, isubstL_ivar E]

  /-- Parallel substitution by `ITerm.ivar` is the identity on `LTerm`. -/
  theorem isubstL_ivar : ∀ E : LTerm, isubstL ITerm.ivar E = E
    | LTerm.lvar _ => rfl
    | LTerm.starL => rfl
    | LTerm.letUnitL E₁ E₂ => by simp [isubstL, isubstL_ivar E₁, isubstL_ivar E₂]
    | LTerm.pairL E₁ E₂ => by simp [isubstL, isubstL_ivar E₁, isubstL_ivar E₂]
    | LTerm.letPairL E₁ E₂ => by simp [isubstL, isubstL_ivar E₁, isubstL_ivar E₂]
    | LTerm.lamL A E => by simp [isubstL, isubstL_ivar E]
    | LTerm.appL E₁ E₂ => by simp [isubstL, isubstL_ivar E₁, isubstL_ivar E₂]
    | LTerm.liftF M => by simp [isubstL, isubstI_ivar M]
    | LTerm.letF X E₁ E₂ => by simp [isubstL, liftISub_ivar, isubstL_ivar E₁, isubstL_ivar E₂]
    | LTerm.derelictG M => by simp [isubstL, isubstI_ivar M]
end

/-- Helper lemma: `liftISub (σ ∘ ρ) = liftISub σ ∘ liftRen ρ`. -/
theorem liftISub_comp_ren (σ : Nat → ITerm) (ρ : Nat → Nat) :
    liftISub (fun i => σ (ρ i)) = fun i => liftISub σ (liftRen ρ i) := by
  funext i; cases i <;> rfl

mutual
  /-- Substitution after renaming on `ITerm`. -/
  theorem isubstI_irenameI (σ : Nat → ITerm) (ρ : Nat → Nat) :
      ∀ M : ITerm, isubstI σ (irenameI ρ M) = isubstI (fun i => σ (ρ i)) M
    | ITerm.ivar _ => rfl
    | ITerm.starI => rfl
    | ITerm.pairI M N => by
        simp [irenameI, isubstI, isubstI_irenameI σ ρ M, isubstI_irenameI σ ρ N]
    | ITerm.fstI M => by simp [irenameI, isubstI, isubstI_irenameI σ ρ M]
    | ITerm.sndI M => by simp [irenameI, isubstI, isubstI_irenameI σ ρ M]
    | ITerm.lamI X M => by
        simp [irenameI, isubstI, isubstI_irenameI (liftISub σ) (liftRen ρ) M, liftISub_comp_ren]
    | ITerm.appI M N => by
        simp [irenameI, isubstI, isubstI_irenameI σ ρ M, isubstI_irenameI σ ρ N]
    | ITerm.boxG E => by simp [irenameI, isubstI, isubstL_irenameL σ ρ E]

  /-- Substitution after renaming on `LTerm`. -/
  theorem isubstL_irenameL (σ : Nat → ITerm) (ρ : Nat → Nat) :
      ∀ E : LTerm, isubstL σ (irenameL ρ E) = isubstL (fun i => σ (ρ i)) E
    | LTerm.lvar _ => rfl
    | LTerm.starL => rfl
    | LTerm.letUnitL E₁ E₂ => by
        simp [irenameL, isubstL, isubstL_irenameL σ ρ E₁, isubstL_irenameL σ ρ E₂]
    | LTerm.pairL E₁ E₂ => by
        simp [irenameL, isubstL, isubstL_irenameL σ ρ E₁, isubstL_irenameL σ ρ E₂]
    | LTerm.letPairL E₁ E₂ => by
        simp [irenameL, isubstL, isubstL_irenameL σ ρ E₁, isubstL_irenameL σ ρ E₂]
    | LTerm.lamL A E => by simp [irenameL, isubstL, isubstL_irenameL σ ρ E]
    | LTerm.appL E₁ E₂ => by
        simp [irenameL, isubstL, isubstL_irenameL σ ρ E₁, isubstL_irenameL σ ρ E₂]
    | LTerm.liftF M => by simp [irenameL, isubstL, isubstI_irenameI σ ρ M]
    | LTerm.letF X E₁ E₂ => by
        simp [irenameL, isubstL, isubstL_irenameL σ ρ E₁,
          isubstL_irenameL (liftISub σ) (liftRen ρ) E₂, liftISub_comp_ren]
    | LTerm.derelictG M => by simp [irenameL, isubstL, isubstI_irenameI σ ρ M]
end

/-- Helper lemma: `liftISub (irenameI ρ ∘ σ) = irenameI (liftRen ρ) ∘ liftISub σ`. -/
theorem liftISub_irenameI (ρ : Nat → Nat) (σ : Nat → ITerm) :
    liftISub (fun i => irenameI ρ (σ i)) = fun i => irenameI (liftRen ρ) (liftISub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      simp only [liftISub, ishiftI, irenameI_comp]
      congr 1

mutual
  /-- Renaming after substitution on `ITerm`. -/
  theorem irenameI_isubstI (ρ : Nat → Nat) (σ : Nat → ITerm) :
      ∀ M : ITerm, irenameI ρ (isubstI σ M) = isubstI (fun i => irenameI ρ (σ i)) M
    | ITerm.ivar _ => rfl
    | ITerm.starI => rfl
    | ITerm.pairI M N => by
        simp [irenameI, isubstI, irenameI_isubstI ρ σ M, irenameI_isubstI ρ σ N]
    | ITerm.fstI M => by simp [irenameI, isubstI, irenameI_isubstI ρ σ M]
    | ITerm.sndI M => by simp [irenameI, isubstI, irenameI_isubstI ρ σ M]
    | ITerm.lamI X M => by
        simp [irenameI, isubstI, irenameI_isubstI (liftRen ρ) (liftISub σ) M, liftISub_irenameI]
    | ITerm.appI M N => by
        simp [irenameI, isubstI, irenameI_isubstI ρ σ M, irenameI_isubstI ρ σ N]
    | ITerm.boxG E => by simp [irenameI, isubstI, irenameL_isubstL ρ σ E]

  /-- Renaming after substitution on `LTerm`. -/
  theorem irenameL_isubstL (ρ : Nat → Nat) (σ : Nat → ITerm) :
      ∀ E : LTerm, irenameL ρ (isubstL σ E) = isubstL (fun i => irenameI ρ (σ i)) E
    | LTerm.lvar _ => rfl
    | LTerm.starL => rfl
    | LTerm.letUnitL E₁ E₂ => by
        simp [irenameL, isubstL, irenameL_isubstL ρ σ E₁, irenameL_isubstL ρ σ E₂]
    | LTerm.pairL E₁ E₂ => by
        simp [irenameL, isubstL, irenameL_isubstL ρ σ E₁, irenameL_isubstL ρ σ E₂]
    | LTerm.letPairL E₁ E₂ => by
        simp [irenameL, isubstL, irenameL_isubstL ρ σ E₁, irenameL_isubstL ρ σ E₂]
    | LTerm.lamL A E => by simp [irenameL, isubstL, irenameL_isubstL ρ σ E]
    | LTerm.appL E₁ E₂ => by
        simp [irenameL, isubstL, irenameL_isubstL ρ σ E₁, irenameL_isubstL ρ σ E₂]
    | LTerm.liftF M => by simp [irenameL, isubstL, irenameI_isubstI ρ σ M]
    | LTerm.letF X E₁ E₂ => by
        simp [irenameL, isubstL, irenameL_isubstL ρ σ E₁,
          irenameL_isubstL (liftRen ρ) (liftISub σ) E₂, liftISub_irenameI]
    | LTerm.derelictG M => by simp [irenameL, isubstL, irenameI_isubstI ρ σ M]
end

/-- Helper lemma: `liftISub (isubstI τ ∘ σ) = isubstI (liftISub τ) ∘ liftISub σ`. -/
theorem liftISub_comp (τ σ : Nat → ITerm) :
    liftISub (fun i => isubstI τ (σ i)) = fun i => isubstI (liftISub τ) (liftISub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      simp only [liftISub, ishiftI, isubstI_irenameI, irenameI_isubstI]
      congr 1

mutual
  /-- Composition of parallel intuitionistic substitutions on `ITerm`. -/
  theorem isubstI_comp (τ σ : Nat → ITerm) :
      ∀ M : ITerm, isubstI τ (isubstI σ M) = isubstI (fun i => isubstI τ (σ i)) M
    | ITerm.ivar _ => rfl
    | ITerm.starI => rfl
    | ITerm.pairI M N => by simp [isubstI, isubstI_comp τ σ M, isubstI_comp τ σ N]
    | ITerm.fstI M => by simp [isubstI, isubstI_comp τ σ M]
    | ITerm.sndI M => by simp [isubstI, isubstI_comp τ σ M]
    | ITerm.lamI X M => by
        simp [isubstI, isubstI_comp (liftISub τ) (liftISub σ) M, liftISub_comp]
    | ITerm.appI M N => by simp [isubstI, isubstI_comp τ σ M, isubstI_comp τ σ N]
    | ITerm.boxG E => by simp [isubstI, isubstL_comp τ σ E]

  /-- Composition of parallel intuitionistic substitutions on `LTerm`. -/
  theorem isubstL_comp (τ σ : Nat → ITerm) :
      ∀ E : LTerm, isubstL τ (isubstL σ E) = isubstL (fun i => isubstI τ (σ i)) E
    | LTerm.lvar _ => rfl
    | LTerm.starL => rfl
    | LTerm.letUnitL E₁ E₂ => by simp [isubstL, isubstL_comp τ σ E₁, isubstL_comp τ σ E₂]
    | LTerm.pairL E₁ E₂ => by simp [isubstL, isubstL_comp τ σ E₁, isubstL_comp τ σ E₂]
    | LTerm.letPairL E₁ E₂ => by simp [isubstL, isubstL_comp τ σ E₁, isubstL_comp τ σ E₂]
    | LTerm.lamL A E => by simp [isubstL, isubstL_comp τ σ E]
    | LTerm.appL E₁ E₂ => by simp [isubstL, isubstL_comp τ σ E₁, isubstL_comp τ σ E₂]
    | LTerm.liftF M => by simp [isubstL, isubstI_comp τ σ M]
    | LTerm.letF X E₁ E₂ => by
        simp [isubstL, isubstL_comp τ σ E₁, isubstL_comp (liftISub τ) (liftISub σ) E₂, liftISub_comp]
    | LTerm.derelictG M => by simp [isubstL, isubstI_comp τ σ M]
end

/-- `substI0 M (ishiftI 0 N) = N`. -/
theorem substI0_ishiftI0 (M N : ITerm) : substI0 M (ishiftI 0 N) = N := by
  rw [substI0, ishiftI, isubstI_irenameI]
  have h : (fun i => consISub M (shiftRen 0 i)) = ITerm.ivar := by
    funext i; simp [shiftRen, consISub]
  rw [h, isubstI_ivar]

/-- `substIL0 M (ishiftL 0 E) = E`. -/
theorem substIL0_ishiftL0 (M : ITerm) (E : LTerm) : substIL0 M (ishiftL 0 E) = E := by
  rw [substIL0, ishiftL, isubstL_irenameL]
  have h : (fun i => consISub M (shiftRen 0 i)) = ITerm.ivar := by
    funext i; simp [shiftRen, consISub]
  rw [h, isubstL_ivar]

/-- Substituting any term for a freshly `lshift`-inserted `none` slot `k` returns `E` identically. -/
theorem substL_lshift_self : ∀ (k : Nat) (E_arg E : LTerm), substL k E_arg (lshift k E) = E
  | k, E_arg, LTerm.lvar j => by
      simp only [lshift, substL]
      by_cases hlt : j < k
      · simp only [hlt, ↓reduceIte]
        have hne : (j == k) = false := beq_false_of_ne (by omega)
        simp [hne]
      · simp only [hlt, ↓reduceIte]
        have hne : (j + 1 == k) = false := beq_false_of_ne (by omega)
        have hlt' : ¬ (j + 1 < k) := by omega
        simp [hne, hlt']
  | _, _, LTerm.starL => rfl
  | k, E_arg, LTerm.letUnitL E₁ E₂ => by
      simp [lshift, substL, substL_lshift_self k E_arg E₁, substL_lshift_self k E_arg E₂]
  | k, E_arg, LTerm.pairL E₁ E₂ => by
      simp [lshift, substL, substL_lshift_self k E_arg E₁, substL_lshift_self k E_arg E₂]
  | k, E_arg, LTerm.letPairL E₁ E₂ => by
      simp [lshift, substL, substL_lshift_self k E_arg E₁,
        substL_lshift_self (k + 2) (lshift 0 (lshift 0 E_arg)) E₂]
  | k, E_arg, LTerm.lamL A E => by
      simp [lshift, substL, substL_lshift_self (k + 1) (lshift 0 E_arg) E]
  | k, E_arg, LTerm.appL E₁ E₂ => by
      simp [lshift, substL, substL_lshift_self k E_arg E₁, substL_lshift_self k E_arg E₂]
  | _, _, LTerm.liftF _ => rfl
  | k, E_arg, LTerm.letF X E₁ E₂ => by
      simp [lshift, substL, substL_lshift_self k E_arg E₁,
        substL_lshift_self k (ishiftL 0 E_arg) E₂]
  | _, _, LTerm.derelictG _ => rfl

/-- `lshift` commutes with intuitionistic renaming `irenameL`. -/
theorem lshift_irenameL (c : Nat) (ρ : Nat → Nat) :
    ∀ E : LTerm, lshift c (irenameL ρ E) = irenameL ρ (lshift c E)
  | LTerm.lvar _ => rfl
  | LTerm.starL => rfl
  | LTerm.letUnitL E₁ E₂ => by
      simp [lshift, irenameL, lshift_irenameL c ρ E₁, lshift_irenameL c ρ E₂]
  | LTerm.pairL E₁ E₂ => by
      simp [lshift, irenameL, lshift_irenameL c ρ E₁, lshift_irenameL c ρ E₂]
  | LTerm.letPairL E₁ E₂ => by
      simp [lshift, irenameL, lshift_irenameL c ρ E₁, lshift_irenameL (c + 2) ρ E₂]
  | LTerm.lamL A E => by simp [lshift, irenameL, lshift_irenameL (c + 1) ρ E]
  | LTerm.appL E₁ E₂ => by
      simp [lshift, irenameL, lshift_irenameL c ρ E₁, lshift_irenameL c ρ E₂]
  | LTerm.liftF _ => rfl
  | LTerm.letF X E₁ E₂ => by
      simp [lshift, irenameL, lshift_irenameL c ρ E₁, lshift_irenameL c (liftRen ρ) E₂]
  | LTerm.derelictG _ => rfl

/-- `lshift` commutes with intuitionistic substitution `isubstL`. -/
theorem lshift_isubstL (c : Nat) (σ : Nat → ITerm) :
    ∀ E : LTerm, lshift c (isubstL σ E) = isubstL σ (lshift c E)
  | LTerm.lvar _ => rfl
  | LTerm.starL => rfl
  | LTerm.letUnitL E₁ E₂ => by
      simp [lshift, isubstL, lshift_isubstL c σ E₁, lshift_isubstL c σ E₂]
  | LTerm.pairL E₁ E₂ => by
      simp [lshift, isubstL, lshift_isubstL c σ E₁, lshift_isubstL c σ E₂]
  | LTerm.letPairL E₁ E₂ => by
      simp [lshift, isubstL, lshift_isubstL c σ E₁, lshift_isubstL (c + 2) σ E₂]
  | LTerm.lamL A E => by simp [lshift, isubstL, lshift_isubstL (c + 1) σ E]
  | LTerm.appL E₁ E₂ => by
      simp [lshift, isubstL, lshift_isubstL c σ E₁, lshift_isubstL c σ E₂]
  | LTerm.liftF _ => rfl
  | LTerm.letF X E₁ E₂ => by
      simp [lshift, isubstL, lshift_isubstL c σ E₁, lshift_isubstL c (liftISub σ) E₂]
  | LTerm.derelictG _ => rfl

/-- `irenameL` distributes over `substL`. -/
theorem irenameL_substL (ρ : Nat → Nat) :
    ∀ (k : Nat) (E₁ E₂ : LTerm),
      irenameL ρ (substL k E₁ E₂) = substL k (irenameL ρ E₁) (irenameL ρ E₂)
  | k, E₁, LTerm.lvar j => by
      simp only [substL, irenameL]
      split <;> rfl
  | _, _, LTerm.starL => rfl
  | k, E₁, LTerm.letUnitL a b => by
      simp [substL, irenameL, irenameL_substL ρ k E₁ a, irenameL_substL ρ k E₁ b]
  | k, E₁, LTerm.pairL a b => by
      simp [substL, irenameL, irenameL_substL ρ k E₁ a, irenameL_substL ρ k E₁ b]
  | k, E₁, LTerm.letPairL a b => by
      simp [substL, irenameL, irenameL_substL ρ k E₁ a,
        irenameL_substL ρ (k + 2) (lshift 0 (lshift 0 E₁)) b, lshift_irenameL]
  | k, E₁, LTerm.lamL A b => by
      simp [substL, irenameL, irenameL_substL ρ (k + 1) (lshift 0 E₁) b, lshift_irenameL]
  | k, E₁, LTerm.appL a b => by
      simp [substL, irenameL, irenameL_substL ρ k E₁ a, irenameL_substL ρ k E₁ b]
  | _, _, LTerm.liftF _ => rfl
  | k, E₁, LTerm.letF X a b => by
      simp only [substL, irenameL]
      rw [irenameL_substL ρ k E₁ a, irenameL_substL (liftRen ρ) k (ishiftL 0 E₁) b]
      congr 1
      simp only [ishiftL, irenameL_comp]
      congr 1
  | _, _, LTerm.derelictG _ => rfl

/-- `isubstL` distributes over `substL`. -/
theorem isubstL_substL (σ : Nat → ITerm) :
    ∀ (k : Nat) (E₁ E₂ : LTerm),
      isubstL σ (substL k E₁ E₂) = substL k (isubstL σ E₁) (isubstL σ E₂)
  | k, E₁, LTerm.lvar j => by
      simp only [substL, isubstL]
      split <;> rfl
  | _, _, LTerm.starL => rfl
  | k, E₁, LTerm.letUnitL a b => by
      simp [substL, isubstL, isubstL_substL σ k E₁ a, isubstL_substL σ k E₁ b]
  | k, E₁, LTerm.pairL a b => by
      simp [substL, isubstL, isubstL_substL σ k E₁ a, isubstL_substL σ k E₁ b]
  | k, E₁, LTerm.letPairL a b => by
      simp [substL, isubstL, isubstL_substL σ k E₁ a,
        isubstL_substL σ (k + 2) (lshift 0 (lshift 0 E₁)) b, lshift_isubstL]
  | k, E₁, LTerm.lamL A b => by
      simp [substL, isubstL, isubstL_substL σ (k + 1) (lshift 0 E₁) b, lshift_isubstL]
  | k, E₁, LTerm.appL a b => by
      simp [substL, isubstL, isubstL_substL σ k E₁ a, isubstL_substL σ k E₁ b]
  | _, _, LTerm.liftF _ => rfl
  | k, E₁, LTerm.letF X a b => by
      simp only [substL, isubstL]
      rw [isubstL_substL σ k E₁ a, isubstL_substL (liftISub σ) k (ishiftL 0 E₁) b]
      congr 1
      simp only [ishiftL, isubstL_irenameL, irenameL_isubstL]
      congr 1
  | _, _, LTerm.derelictG _ => rfl

/-- Linear shifting commute law (`c₁ ≤ c₂`). -/
theorem lshift_lshift (c₁ c₂ : Nat) (h : c₁ ≤ c₂) :
    ∀ E : LTerm, lshift (c₂ + 1) (lshift c₁ E) = lshift c₁ (lshift c₂ E)
  | LTerm.lvar j => by
      simp only [lshift]
      by_cases h1 : j < c₁
      · have h2 : j < c₂ := by omega
        have h3 : j < c₂ + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : j < c₂
        · have h3 : j + 1 < c₂ + 1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (j + 1 < c₂ + 1) := by omega
          have h4 : ¬ (j + 1 < c₁) := by omega
          simp [h1, h2, h3, h4]
  | LTerm.starL => rfl
  | LTerm.letUnitL a b => by
      simp [lshift, lshift_lshift c₁ c₂ h a, lshift_lshift c₁ c₂ h b]
  | LTerm.pairL a b => by
      simp [lshift, lshift_lshift c₁ c₂ h a, lshift_lshift c₁ c₂ h b]
  | LTerm.letPairL a b => by
      simp [lshift, lshift_lshift c₁ c₂ h a, lshift_lshift (c₁ + 2) (c₂ + 2) (by omega) b]
  | LTerm.lamL A b => by
      simp [lshift, lshift_lshift (c₁ + 1) (c₂ + 1) (by omega) b]
  | LTerm.appL a b => by
      simp [lshift, lshift_lshift c₁ c₂ h a, lshift_lshift c₁ c₂ h b]
  | LTerm.liftF _ => rfl
  | LTerm.letF X a b => by
      simp [lshift, lshift_lshift c₁ c₂ h a, lshift_lshift c₁ c₂ h b]
  | LTerm.derelictG _ => rfl

/-- Shifting after `substL` when shifting at `c ≤ k`. -/
theorem lshift_substL_le (c k : Nat) (h : c ≤ k) :
    ∀ (E₁ E₂ : LTerm),
      lshift c (substL k E₁ E₂) = substL (k + 1) (lshift c E₁) (lshift c E₂)
  | E₁, LTerm.lvar j => by
      simp only [substL, lshift]
      by_cases hjk : j = k
      · subst hjk
        have hlt : ¬ (j < c) := by omega
        simp [hlt]
      · have hne : (j == k) = false := beq_false_of_ne hjk
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hjc : j < c
        · have hjk' : j < k := by omega
          have hne' : (j == k + 1) = false := beq_false_of_ne (by omega)
          have hjk'' : j < k + 1 := by omega
          simp [lshift, hjc, hjk', hne', hjk'']
        · have hne' : (j + 1 == k + 1) = false := beq_false_of_ne (by omega)
          by_cases hjk' : j < k
          · have hjk'' : j + 1 < k + 1 := by omega
            simp [lshift, hjc, hjk', hne', hjk'']
          · have hjk'' : ¬ (j + 1 < k + 1) := by omega
            have hsub : ¬ (j - 1 < c) := by omega
            have hsubeq : j - 1 + 1 = j := by omega
            simp [lshift, hjc, hjk', hne', hjk'', hsub, hsubeq]
  | _, LTerm.starL => rfl
  | E₁, LTerm.letUnitL a b => by
      simp [substL, lshift, lshift_substL_le c k h E₁ a, lshift_substL_le c k h E₁ b]
  | E₁, LTerm.pairL a b => by
      simp [substL, lshift, lshift_substL_le c k h E₁ a, lshift_substL_le c k h E₁ b]
  | E₁, LTerm.letPairL a b => by
      simp only [substL, lshift]
      rw [lshift_substL_le c k h E₁ a,
        lshift_substL_le (c + 2) (k + 2) (by omega) (lshift 0 (lshift 0 E₁)) b]
      congr 1
      rw [lshift_lshift 0 (c + 1) (Nat.zero_le _), lshift_lshift 0 c (Nat.zero_le _)]
  | E₁, LTerm.lamL A b => by
      simp only [substL, lshift]
      rw [lshift_substL_le (c + 1) (k + 1) (by omega) (lshift 0 E₁) b]
      congr 1
      rw [lshift_lshift 0 c (Nat.zero_le _)]
  | E₁, LTerm.appL a b => by
      simp [substL, lshift, lshift_substL_le c k h E₁ a, lshift_substL_le c k h E₁ b]
  | _, LTerm.liftF _ => rfl
  | E₁, LTerm.letF X a b => by
      simp only [substL, lshift]
      rw [lshift_substL_le c k h E₁ a, lshift_substL_le c k h (ishiftL 0 E₁) b]
      congr 1
      rw [lshift_irenameL]
  | _, LTerm.derelictG _ => rfl

/-- Composition / commutation of `substL` at `k₁ ≤ k₂`:
`substL k₁ E₁ (substL (k₂ + 1) E₂ E₃) = substL k₂ (substL k₁ E₁ E₂) (substL k₁ (lshift k₂ E₁) E₃)`. -/
theorem substL_substL (k₁ k₂ : Nat) (h : k₁ ≤ k₂) :
    ∀ (E₁ E₂ E₃ : LTerm),
      substL k₁ E₁ (substL (k₂ + 1) E₂ E₃) =
        substL k₂ (substL k₁ E₁ E₂) (substL k₁ (lshift k₂ E₁) E₃)
  | E₁, E₂, LTerm.lvar j => by
      simp only [substL]
      by_cases h2 : j = k₂ + 1
      · subst h2
        have hne1 : (k₂ + 1 == k₁) = false := beq_false_of_ne (by omega)
        have hlt1 : ¬ (k₂ + 1 < k₁) := by omega
        simp [substL, hne1, hlt1]
      · have hne2 : (j == k₂ + 1) = false := beq_false_of_ne h2
        simp only [hne2, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : j = k₁
        · subst h1
          have hlt2 : j < k₂ + 1 := by omega
          simp [substL, hlt2, substL_lshift_self]
        · have hne1 : (j == k₁) = false := beq_false_of_ne h1
          by_cases hlt1 : j < k₁
          · have hlt2 : j < k₂ + 1 := by omega
            have hne2' : (j == k₂) = false := beq_false_of_ne (by omega)
            have hlt2' : j < k₂ := by omega
            simp [hne1, hlt1, hlt2, hne2', hlt2', substL]
          · by_cases hlt2 : j < k₂ + 1
            · have hne2' : (j - 1 == k₂) = false := beq_false_of_ne (by omega)
              have hlt2' : j - 1 < k₂ := by omega
              simp [hne1, hlt1, hlt2, hne2', hlt2', substL]
            · have hne1' : (j - 1 == k₁) = false := beq_false_of_ne (by omega)
              have hlt1' : ¬ (j - 1 < k₁) := by omega
              have hne2' : (j - 1 == k₂) = false := beq_false_of_ne (by omega)
              have hlt2' : ¬ (j - 1 < k₂) := by omega
              simp [hne1, hlt1, hlt2, hne1', hlt1', hne2', hlt2', substL]
  | _, _, LTerm.starL => rfl
  | E₁, E₂, LTerm.letUnitL a b => by
      simp [substL, substL_substL k₁ k₂ h E₁ E₂ a, substL_substL k₁ k₂ h E₁ E₂ b]
  | E₁, E₂, LTerm.pairL a b => by
      simp [substL, substL_substL k₁ k₂ h E₁ E₂ a, substL_substL k₁ k₂ h E₁ E₂ b]
  | E₁, E₂, LTerm.letPairL a b => by
      simp only [substL]
      rw [substL_substL k₁ k₂ h E₁ E₂ a,
        substL_substL (k₁ + 2) (k₂ + 2) (by omega) (lshift 0 (lshift 0 E₁))
          (lshift 0 (lshift 0 E₂)) b]
      congr 1
      rw [lshift_substL_le 0 k₁ (Nat.zero_le _), lshift_substL_le 0 (k₁ + 1) (Nat.zero_le _),
        lshift_lshift 0 (k₂ + 1) (Nat.zero_le _), lshift_lshift 0 k₂ (Nat.zero_le _)]
  | E₁, E₂, LTerm.lamL A b => by
      simp only [substL]
      rw [substL_substL (k₁ + 1) (k₂ + 1) (by omega) (lshift 0 E₁) (lshift 0 E₂) b]
      congr 1
      rw [lshift_substL_le 0 k₁ (Nat.zero_le _), lshift_lshift 0 k₂ (Nat.zero_le _)]
  | E₁, E₂, LTerm.appL a b => by
      simp [substL, substL_substL k₁ k₂ h E₁ E₂ a, substL_substL k₁ k₂ h E₁ E₂ b]
  | _, _, LTerm.liftF _ => rfl
  | E₁, E₂, LTerm.letF X a b => by
      simp only [substL]
      rw [substL_substL k₁ k₂ h E₁ E₂ a,
        substL_substL k₁ k₂ h (ishiftL 0 E₁) (ishiftL 0 E₂) b]
      congr 1
      rw [← irenameL_substL, lshift_irenameL]
  | _, _, LTerm.derelictG _ => rfl

/-- Any linear term typed in a context of length `≤ c` has no free linear variables `≥ c`, so
`lshift c E = E`. -/
theorem lshift_of_derL_ge : ∀ {Θ : ICtx} {Δ : LCtx} {E : LTerm} {A : LTy},
    DerL Θ Δ E A → ∀ {c : Nat}, Δ.length ≤ c → lshift c E = E
  | _, _, _, _, DerL.lvar hs, c, hc => by
      have hlt : _ < c := Nat.lt_of_lt_of_le (singletonLin_lt_length hs) hc
      simp [lshift, hlt]
  | _, _, _, _, DerL.starL _, _, _ => rfl
  | _, _, _, _, DerL.letUnitL hs d₁ d₂, c, hc => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      rw [lshift, lshift_of_derL_ge d₁ (h₁ ▸ hc), lshift_of_derL_ge d₂ (h₂ ▸ hc)]
  | _, _, _, _, DerL.pairL hs d₁ d₂, c, hc => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      rw [lshift, lshift_of_derL_ge d₁ (h₁ ▸ hc), lshift_of_derL_ge d₂ (h₂ ▸ hc)]
  | _, _, _, _, DerL.letPairL hs d₁ d₂, c, hc => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      rw [lshift, lshift_of_derL_ge d₁ (h₁ ▸ hc),
        lshift_of_derL_ge d₂ (by simp only [List.length_cons]; rw [← h₂]; omega)]
  | _, _, _, _, DerL.lamL d, c, hc => by
      rw [lshift, lshift_of_derL_ge d (by simp only [List.length_cons]; omega)]
  | _, _, _, _, DerL.appL hs d₁ d₂, c, hc => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      rw [lshift, lshift_of_derL_ge d₁ (h₁ ▸ hc), lshift_of_derL_ge d₂ (h₂ ▸ hc)]
  | _, _, _, _, DerL.liftF _ _, _, _ => rfl
  | _, _, _, _, DerL.letF hs d₁ d₂, c, hc => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      rw [lshift, lshift_of_derL_ge d₁ (h₁ ▸ hc), lshift_of_derL_ge d₂ (h₂ ▸ hc)]
  | _, _, _, _, DerL.derelictG _ _, _, _ => rfl

/-- For any linear derivation with `Δ.length ≤ k + 1`, substituting `lvar k` for `lvar k` is
the exact syntactic identity `substL k (lvar k) E = E`. -/
theorem substL_lvar_of_derL : ∀ {Θ : ICtx} {Δ : LCtx} {E : LTerm} {B : LTy},
    DerL Θ Δ E B → ∀ {k : Nat}, Δ.length ≤ k + 1 → substL k (LTerm.lvar k) E = E
  | _, _, _, _, DerL.lvar (k := j) hs, k, hk => by
      have hle : j ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (singletonLin_lt_length hs) hk)
      simp only [substL]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : (j == k) = false := beq_false_of_ne hjk
        have hlt : j < k := Nat.lt_of_le_of_ne hle hjk
        simp [hne, hlt]
  | _, _, _, _, DerL.starL _, _, _ => rfl
  | _, _, _, _, DerL.letUnitL hs d₁ d₂, k, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      rw [substL, substL_lvar_of_derL d₁ (h₁ ▸ hk), substL_lvar_of_derL d₂ (h₂ ▸ hk)]
  | _, _, _, _, DerL.pairL hs d₁ d₂, k, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      rw [substL, substL_lvar_of_derL d₁ (h₁ ▸ hk), substL_lvar_of_derL d₂ (h₂ ▸ hk)]
  | _, _, _, _, DerL.letPairL hs d₁ d₂, k, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      simp only [substL, lshift, Nat.not_lt_zero, ↓reduceIte]
      rw [substL_lvar_of_derL d₁ (h₁ ▸ hk),
        substL_lvar_of_derL d₂ (by simp only [List.length_cons]; rw [← h₂]; omega)]
  | _, _, _, _, DerL.lamL d, k, hk => by
      simp only [substL, lshift, Nat.not_lt_zero, ↓reduceIte]
      rw [substL_lvar_of_derL d (by simp only [List.length_cons]; omega)]
  | _, _, _, _, DerL.appL hs d₁ d₂, k, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      rw [substL, substL_lvar_of_derL d₁ (h₁ ▸ hk), substL_lvar_of_derL d₂ (h₂ ▸ hk)]
  | _, _, _, _, DerL.liftF _ _, _, _ => rfl
  | _, _, _, _, DerL.letF hs d₁ d₂, k, hk => by
      have ⟨h₁, h₂⟩ := split_lengths hs
      simp only [substL, ishiftL, irenameL]
      rw [substL_lvar_of_derL d₁ (h₁ ▸ hk), substL_lvar_of_derL d₂ (h₂ ▸ hk)]
  | _, _, _, _, DerL.derelictG _ _, _, _ => rfl

/-- For any single-variable linear term `DerL Θ [some A] E B`, `substL0 (lvar 0) E = E`. -/
theorem substL0_lvar0_of_derL {Θ : ICtx} {A B : LTy} {E : LTerm}
    (d : DerL Θ [some A] E B) : substL0 (LTerm.lvar 0) E = E :=
  substL_lvar_of_derL d (by simp)

end PNP.Benton95LNLTypeSystemCore

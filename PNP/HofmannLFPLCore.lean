/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BinaryMachine

/-!
# Hofmann's Linear Functional Programming Language (`LFPL`): Core Type System & Resource Accounting

This module formalizes Martin Hofmann's affine resource type system `LFPL` with the diamond
allocation-credit modality `♢` (*LICS 1999* / *Information & Computation* 183(1), 2003,
*Linear types and non-size-increasing polynomial time computation*; see also Hofmann *POPL 2000* /
*ICC 2001* for in-place C compilation and higher-order complexity).

## Prior Formalizations and Context

- Beringer, Hofmann, Momigliano, and Pientka (*LPAR 2003*) verified bytecode heap-safety of
  first-order `LFPL` in Isabelle/HOL without proving the complexity-class characterizations
  `LFPL₁ = FP` versus higher-order `LFPL = DTIME(2^{O(n)})`.
- Aehlig and Schwichtenberg (*ACM TOCL 2002*) gave a syntactic polynomial-time analysis of
  strictly affine `LFPL` iteration, and Glover and Hoffmann (*2026*) mechanized high-level
  cost-semantics soundness and completeness of `LFPL` in Istari without compiling to a physical
  Turing machine model or formalizing concrete in-place heap semantics.
- Olivier Laurent's Coq library `Yalla` formalizes general linear logic proof theory without
  Hofmann's diamond modality `♢` or implicit computational complexity characterizations.

## Main Components

1. **Types, Predicates, and Raw Terms (`Section 1`):**
   Defines `LFPLTy` (`unit`, `bool`, `diamond` `♢`, `word` `Word_LFPL`, `tensor` `A ⊗ B`,
   `sum` `A ⊕ B`, `lollipop` `A ⊸ B`), the heap-free scalar predicate `IsHeapFree`, the
   first-order predicate `IsFirstOrder`, the recursion mode `LFPLMode` (`firstOrder` vs
   `higherOrder`), and de Bruijn terms `LFPLTerm` with explicit closure capture masks.
2. **Slot-Preserving Affine Contexts and Typing (`Section 2`):**
   Defines slot-preserving contexts `Ctx := List SlotUsage` (`dead`, `affine A`, `pureFun A B`),
   pointwise affine context splitting `CtxSplit` (allowing weakening and scalar sharing while
   forbidding contraction of any `♢`-bearing or heap-bearing type), closure capture filtering
   `CtxCap`, scalar projection `scalarOnly`, and the typing judgment `HasLFPLType`.
   Proves `twiceBad_not_typable`: attempting to duplicate a recycled `♢` to double a word is
   rejected by `HasLFPLType`.
3. **Values, Diamond Accounting, and Step-Counted Big-Step Semantics (`Section 3`):**
   Defines `LFPLVal`, exact diamond/cell accounting `valCells` and `envCells`, mutually inductive
   value/environment typing `ValTyped` / `EnvTyped`, the inductive step-counted big-step relation
   `EvalLFPL`, and its fuel-bounded computable evaluator `evalLFPLFuel`.
   Proves determinism (`evalLFPL_det`), type preservation, and **Theorem 1a**
   (`lfpl_diamond_conservation`: every well-typed evaluation preserves/decreases total diamond
   budget `valCells v ≤ envCells ρ Γ`).
4. **Constructive `LFPL₁` Combinator Library (`Section 4`):**
   Certifies concrete zero-allocation `LFPL₁` programs including identity (`idWordLFPL`), bit
   negation (`notWordLFPL`), and word concatenation (`appendWordLFPL`).
5. **Direct Diamond-Conserving `BinaryMachine → LFPL₁` Simulator (`Section 5`):**
   Compiles any concrete `BinaryMachine.Program` directly into a closed first-order `LFPL₁` term
   `simBM_LFPL p : Word ⊗ Word ⊢ Word ⊗ Word` (`hasLFPLType_simBM_LFPL`, `evalLFPL_simBM_LFPL`)
   that simulates `pad.length / 4` ticks with exact diamond conservation
   `out.length + rem.length = x.length + pad.length`.
-/

namespace PNP.HofmannLFPLCore

/-- Binary word alias (`List Bool`) shared with `PNP.BinaryMachine.Word`. -/
abbrev Word := PNP.BinaryMachine.Word

/-! ## Section 1: `LFPL` Types, Heap-Free / First-Order Predicates, & Raw Terms -/

/-- Types of Hofmann's affine resource calculus `LFPL`, featuring the diamond resource modality
`diamond` (`♢`), binary words `word` (`Word_LFPL`), multiplicative tensors `tensor` (`A ⊗ B`),
disjoint sums `sum` (`A ⊕ B`), and linear functions `lollipop` (`A ⊸ B`). -/
inductive LFPLTy : Type
  | unit : LFPLTy
  | bool : LFPLTy
  | diamond : LFPLTy
  | word : LFPLTy
  | tensor : LFPLTy → LFPLTy → LFPLTy
  | sum : LFPLTy → LFPLTy → LFPLTy
  | lollipop : LFPLTy → LFPLTy → LFPLTy
  deriving DecidableEq, Repr

/-- Decidable predicate identifying pure heap-free scalar types (values occupying `0` heap cells
and admitting safe duplication via `dupScalar` or `SlotSplit.shareScalar`). -/
def IsHeapFree : LFPLTy → Bool
  | .unit => true
  | .bool => true
  | .diamond => false
  | .word => false
  | .tensor A B => IsHeapFree A && IsHeapFree B
  | .sum A B => IsHeapFree A && IsHeapFree B
  | .lollipop _ _ => false

/-- Decidable predicate identifying first-order types (types containing no `lollipop` `⊸`). -/
def IsFirstOrder : LFPLTy → Bool
  | .unit => true
  | .bool => true
  | .diamond => true
  | .word => true
  | .tensor A B => IsFirstOrder A && IsFirstOrder B
  | .sum A B => IsFirstOrder A && IsFirstOrder B
  | .lollipop _ _ => false

/-- Every heap-free scalar type is automatically first-order. -/
theorem isHeapFree_imp_isFirstOrder : ∀ {A : LFPLTy}, IsHeapFree A = true → IsFirstOrder A = true
  | .unit, _ => rfl
  | .bool, _ => rfl
  | .diamond, h => nomatch h
  | .word, h => nomatch h
  | .tensor A B, h => by
      simp only [IsHeapFree, Bool.and_eq_true] at h
      simp only [IsFirstOrder, Bool.and_eq_true]
      exact ⟨isHeapFree_imp_isFirstOrder h.1, isHeapFree_imp_isFirstOrder h.2⟩
  | .sum A B, h => by
      simp only [IsHeapFree, Bool.and_eq_true] at h
      simp only [IsFirstOrder, Bool.and_eq_true]
      exact ⟨isHeapFree_imp_isFirstOrder h.1, isHeapFree_imp_isFirstOrder h.2⟩
  | .lollipop _ _, h => nomatch h

/-- Fragment selector distinguishing first-order `LFPL₁` (structural folds restricted to
`IsFirstOrder` return types) from higher-order `LFPL` (additionally permitting heap-free
first-order function folds returning `A ⊸ B`). -/
inductive LFPLMode : Type
  | firstOrder : LFPLMode
  | higherOrder : LFPLMode
  deriving DecidableEq, Repr

/-- Raw de Bruijn terms of `LFPL`.
- `cons diam bit tail` consumes one `♢` resource token to prepend `bit` onto `tail`.
- `matchWord scrut eNil eCons` yields `(0 : ♢, 1 : Bool, 2 : Word_LFPL)` in `eCons`.
- `foldWord scrut eNil eStep` performs right-to-left structural recursion over `scrut`, binding
  `(0 : ♢, 1 : Bool, 2 : acc)` in `eStep`.
- `lam argTy cap body` captures exactly the environment slots marked `true` in `cap`. -/
inductive LFPLTerm : Type
  | var (idx : Nat) : LFPLTerm
  | unit : LFPLTerm
  | bLit (b : Bool) : LFPLTerm
  | ifB (cond tBranch fBranch : LFPLTerm) : LFPLTerm
  | pair (fst snd : LFPLTerm) : LFPLTerm
  | letPair (scrut body : LFPLTerm) : LFPLTerm
  | inl (arg : LFPLTerm) : LFPLTerm
  | inr (arg : LFPLTerm) : LFPLTerm
  | caseSum (scrut lBranch rBranch : LFPLTerm) : LFPLTerm
  | nil : LFPLTerm
  | cons (diam bit tail : LFPLTerm) : LFPLTerm
  | matchWord (scrut eNil eCons : LFPLTerm) : LFPLTerm
  | foldWord (scrut eNil eStep : LFPLTerm) : LFPLTerm
  | dupScalar (arg : LFPLTerm) : LFPLTerm
  | letIn (bound body : LFPLTerm) : LFPLTerm
  | lam (argTy : LFPLTy) (cap : List Bool) (body : LFPLTerm) : LFPLTerm
  | app (fn arg : LFPLTerm) : LFPLTerm
  deriving DecidableEq, Repr

/-- Structural AST node count of an `LFPLTerm`. -/
def LFPLTerm.astSize : LFPLTerm → Nat
  | .var _ => 1
  | .unit => 1
  | .bLit _ => 1
  | .ifB c t f => 1 + c.astSize + t.astSize + f.astSize
  | .pair a b => 1 + a.astSize + b.astSize
  | .letPair e b => 1 + e.astSize + b.astSize
  | .inl e => 1 + e.astSize
  | .inr e => 1 + e.astSize
  | .caseSum e l r => 1 + e.astSize + l.astSize + r.astSize
  | .nil => 1
  | .cons d b t => 1 + d.astSize + b.astSize + t.astSize
  | .matchWord e n c => 1 + e.astSize + n.astSize + c.astSize
  | .foldWord e n s => 1 + e.astSize + n.astSize + s.astSize
  | .dupScalar e => 1 + e.astSize
  | .letIn e b => 1 + e.astSize + b.astSize
  | .lam _ _ b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

/-- Every `LFPLTerm` has positive AST size (`1 ≤ e.astSize`). -/
theorem LFPLTerm.astSize_pos (e : LFPLTerm) : 1 ≤ e.astSize := by
  cases e <;> simp only [LFPLTerm.astSize] <;> omega

/-! ## Section 2: Slot-Preserving Affine Contexts, Splitting, & Typing Judgment -/

/-- Resource usage discipline of a single de Bruijn slot:
- `dead`: consumed or out-of-scope slot (cannot be read or captured);
- `affine A`: available at most once (duplicable only when `IsHeapFree A = true`);
- `pureFun A B`: heap-free first-order closure of type `A ⊸ B` (occupies `0` heap cells and
  may be locally duplicated in higher-order `foldWord` bodies without violating heap bounds). -/
inductive SlotUsage : Type
  | dead : SlotUsage
  | affine (A : LFPLTy) : SlotUsage
  | pureFun (A B : LFPLTy) : SlotUsage
  deriving DecidableEq, Repr

/-- Slot-preserving typing context aligned one-for-one with runtime environments. -/
abbrev Ctx := List SlotUsage

/-- Pointwise affine splitting of a single context slot into left and right sub-contexts.
Weakening (`drop`) is always allowed; contraction is allowed ONLY for heap-free scalars
(`shareScalar`) and zero-cell higher-order fold accumulators (`sharePureFun`). -/
inductive SlotSplit : SlotUsage → SlotUsage → SlotUsage → Prop
  | dead : SlotSplit .dead .dead .dead
  | left (A : LFPLTy) : SlotSplit (.affine A) (.affine A) .dead
  | right (A : LFPLTy) : SlotSplit (.affine A) .dead (.affine A)
  | drop (A : LFPLTy) : SlotSplit (.affine A) .dead .dead
  | shareScalar (A : LFPLTy) (h : IsHeapFree A = true) :
      SlotSplit (.affine A) (.affine A) (.affine A)
  | pureLeft (A B : LFPLTy) : SlotSplit (.pureFun A B) (.pureFun A B) .dead
  | pureRight (A B : LFPLTy) : SlotSplit (.pureFun A B) .dead (.pureFun A B)
  | pureDrop (A B : LFPLTy) : SlotSplit (.pureFun A B) .dead .dead
  | sharePureFun (A B : LFPLTy) :
      SlotSplit (.pureFun A B) (.pureFun A B) (.pureFun A B)

/-- Pointwise affine context splitting `Γ ⇝ Γ₁ ⋈ Γ₂` preserving de Bruijn slot indices. -/
inductive CtxSplit : Ctx → Ctx → Ctx → Prop
  | nil : CtxSplit [] [] []
  | cons {s s₁ s₂ : SlotUsage} {Γ Γ₁ Γ₂ : Ctx} :
      SlotSplit s s₁ s₂ → CtxSplit Γ Γ₁ Γ₂ →
      CtxSplit (s :: Γ) (s₁ :: Γ₁) (s₂ :: Γ₂)

/-- Construct a all-dead context of the same length as `Γ`. -/
def deadCtx (Γ : Ctx) : Ctx := List.replicate Γ.length .dead

/-- Every context splits into itself on the left and `deadCtx Γ` on the right. -/
theorem ctxSplit_self_left : ∀ Γ : Ctx, CtxSplit Γ Γ (deadCtx Γ)
  | [] => .nil
  | .dead :: Γ => .cons .dead (ctxSplit_self_left Γ)
  | .affine A :: Γ => .cons (.left A) (ctxSplit_self_left Γ)
  | .pureFun A B :: Γ => .cons (.pureLeft A B) (ctxSplit_self_left Γ)

/-- Every context splits into `deadCtx Γ` on the left and itself on the right. -/
theorem ctxSplit_self_right : ∀ Γ : Ctx, CtxSplit Γ (deadCtx Γ) Γ
  | [] => .nil
  | .dead :: Γ => .cons .dead (ctxSplit_self_right Γ)
  | .affine A :: Γ => .cons (.right A) (ctxSplit_self_right Γ)
  | .pureFun A B :: Γ => .cons (.pureRight A B) (ctxSplit_self_right Γ)

/-- Splitting preserves context length across all three contexts. -/
theorem ctxSplit_length {Γ Γ₁ Γ₂ : Ctx} (h : CtxSplit Γ Γ₁ Γ₂) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩

/-- Keep only heap-free scalar slots (`affine A` with `IsHeapFree A = true`), masking all
heap-bearing slots and all `pureFun` slots to `dead`. Used for `foldWord` step contexts. -/
def scalarOnly : Ctx → Ctx
  | [] => []
  | .affine A :: Γ => (if IsHeapFree A then .affine A else .dead) :: scalarOnly Γ
  | _ :: Γ => .dead :: scalarOnly Γ

/-- `scalarOnly` preserves context length. -/
@[simp] theorem scalarOnly_length : ∀ Γ : Ctx, (scalarOnly Γ).length = Γ.length
  | [] => rfl
  | .dead :: Γ => congrArg (· + 1) (scalarOnly_length Γ)
  | .affine _ :: Γ => congrArg (· + 1) (scalarOnly_length Γ)
  | .pureFun _ _ :: Γ => congrArg (· + 1) (scalarOnly_length Γ)

/-- `scalarOnly` is idempotent. -/
theorem scalarOnly_idem : ∀ Γ : Ctx, scalarOnly (scalarOnly Γ) = scalarOnly Γ
  | [] => rfl
  | .dead :: Γ => congrArg (SlotUsage.dead :: ·) (scalarOnly_idem Γ)
  | .pureFun _ _ :: Γ => congrArg (SlotUsage.dead :: ·) (scalarOnly_idem Γ)
  | .affine A :: Γ => by
      simp only [scalarOnly]
      cases h : IsHeapFree A with
      | false => exact congrArg (SlotUsage.dead :: ·) (scalarOnly_idem Γ)
      | true => simp only [scalarOnly, h, ↓reduceIte, scalarOnly_idem Γ]

/-- Splitting a `scalarOnly` context keeps both halves `scalarOnly`-compatible: in fact
`scalarOnly Γ` splits into `(scalarOnly Γ, scalarOnly Γ)`. -/
theorem ctxSplit_scalarOnly_dup : ∀ Γ : Ctx,
    CtxSplit (scalarOnly Γ) (scalarOnly Γ) (scalarOnly Γ)
  | [] => .nil
  | .dead :: Γ => .cons .dead (ctxSplit_scalarOnly_dup Γ)
  | .pureFun _ _ :: Γ => .cons .dead (ctxSplit_scalarOnly_dup Γ)
  | .affine A :: Γ => by
      simp only [scalarOnly]
      cases h : IsHeapFree A with
      | false => exact .cons .dead (ctxSplit_scalarOnly_dup Γ)
      | true => exact .cons (.shareScalar A h) (ctxSplit_scalarOnly_dup Γ)

/-- Closure capture mask judgment `CtxCap Γ cap Γ'`:
ensures `cap` marks `true` ONLY on live slots of `Γ` (never capturing `.dead` slots) and
produces the exact captured context `Γ'` obtained by masking `false` entries to `.dead`. -/
inductive CtxCap : Ctx → List Bool → Ctx → Prop
  | nil : CtxCap [] [] []
  | keepAffine (A : LFPLTy) {Γ Γ' : Ctx} {cs : List Bool} :
      CtxCap Γ cs Γ' → CtxCap (.affine A :: Γ) (true :: cs) (.affine A :: Γ')
  | keepPureFun (A B : LFPLTy) {Γ Γ' : Ctx} {cs : List Bool} :
      CtxCap Γ cs Γ' → CtxCap (.pureFun A B :: Γ) (true :: cs) (.pureFun A B :: Γ')
  | drop (s : SlotUsage) {Γ Γ' : Ctx} {cs : List Bool} :
      CtxCap Γ cs Γ' → CtxCap (s :: Γ) (false :: cs) (.dead :: Γ')

/-- Boolean live-slot mask of a context `Γ` (`true` for `.affine` / `.pureFun`, `false` for `.dead`). -/
def liveMask : Ctx → List Bool
  | [] => []
  | .dead :: Γ => false :: liveMask Γ
  | .affine _ :: Γ => true :: liveMask Γ
  | .pureFun _ _ :: Γ => true :: liveMask Γ

/-- Capturing with `liveMask Γ` preserves `Γ` verbatim. -/
theorem ctxCap_liveMask : ∀ Γ : Ctx, CtxCap Γ (liveMask Γ) Γ
  | [] => .nil
  | .dead :: Γ => .drop .dead (ctxCap_liveMask Γ)
  | .affine A :: Γ => .keepAffine A (ctxCap_liveMask Γ)
  | .pureFun A B :: Γ => .keepPureFun A B (ctxCap_liveMask Γ)

/-- Capturing with all `false` produces `deadCtx Γ`. -/
theorem ctxCap_none : ∀ Γ : Ctx, CtxCap Γ (List.replicate Γ.length false) (deadCtx Γ)
  | [] => .nil
  | s :: Γ => .drop s (ctxCap_none Γ)

/-- `CtxCap` preserves length across `Γ`, `cap`, and `Γ'`. -/
theorem ctxCap_length {Γ Γ' : Ctx} {cap : List Bool} (h : CtxCap Γ cap Γ') :
    cap.length = Γ.length ∧ Γ'.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | keepAffine _ _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩
  | keepPureFun _ _ _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩
  | drop _ _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩

/-- Pointwise context subsumption (`Γ₁ ≼ Γ₂`: `Γ₂` has at least every live slot of `Γ₁`),
supporting affine weakening. -/
inductive SlotLe : SlotUsage → SlotUsage → Prop
  | dead (s : SlotUsage) : SlotLe .dead s
  | refl (s : SlotUsage) : SlotLe s s

/-- Context-level affine weakening order `CtxLe Γ₁ Γ₂`. -/
inductive CtxLe : Ctx → Ctx → Prop
  | nil : CtxLe [] []
  | cons {s₁ s₂ : SlotUsage} {Γ₁ Γ₂ : Ctx} :
      SlotLe s₁ s₂ → CtxLe Γ₁ Γ₂ → CtxLe (s₁ :: Γ₁) (s₂ :: Γ₂)

/-- Reflexivity of `CtxLe`. -/
theorem ctxLe_refl : ∀ Γ : Ctx, CtxLe Γ Γ
  | [] => .nil
  | s :: Γ => .cons (.refl s) (ctxLe_refl Γ)

/-- Every `SlotSplit` is preserved under weakening of the parent context. -/
theorem slotSplit_weaken {s s' s₁ s₂ : SlotUsage} (hle : SlotLe s s') (hs : SlotSplit s s₁ s₂) :
    SlotSplit s' s₁ s₂ := by
  cases hle with
  | refl _ => exact hs
  | dead s' =>
      cases hs
      cases s' with
      | dead => exact .dead
      | affine A => exact .drop A
      | pureFun A B => exact .pureDrop A B

/-- Context splitting lifts across `CtxLe` weakening of the parent context. -/
theorem ctxSplit_weaken {Γ Γ' Γ₁ Γ₂ : Ctx} (hle : CtxLe Γ Γ') (hs : CtxSplit Γ Γ₁ Γ₂) :
    CtxSplit Γ' Γ₁ Γ₂ := by
  induction hs generalizing Γ' with
  | nil =>
      cases hle
      exact .nil
  | cons hslot _ ih =>
      cases hle with
      | cons hleS hleT =>
          exact .cons (slotSplit_weaken hleS hslot) (ih hleT)

/-- `scalarOnly` is monotone with respect to `CtxLe`. -/
theorem scalarOnly_mono : ∀ {Γ Γ' : Ctx}, CtxLe Γ Γ' → CtxLe (scalarOnly Γ) (scalarOnly Γ')
  | _, _, .nil => .nil
  | _, _, .cons (.refl .dead) h => .cons (.refl _) (scalarOnly_mono h)
  | _, _, .cons (.refl (.affine _)) h => .cons (.refl _) (scalarOnly_mono h)
  | _, _, .cons (.refl (.pureFun _ _)) h => .cons (.refl _) (scalarOnly_mono h)
  | _, _, .cons (.dead .dead) h => .cons (.dead _) (scalarOnly_mono h)
  | _, _, .cons (.dead (.affine _)) h => .cons (.dead _) (scalarOnly_mono h)
  | _, _, .cons (.dead (.pureFun _ _)) h => .cons (.dead _) (scalarOnly_mono h)

/-- `CtxCap` lifts across `CtxLe` weakening of the outer context. -/
theorem ctxCap_weaken {Γ Γ' Γc : Ctx} {cap : List Bool} (hle : CtxLe Γ Γ')
    (hc : CtxCap Γ cap Γc) : CtxCap Γ' cap Γc := by
  induction hc generalizing Γ' with
  | nil =>
      cases hle
      exact .nil
  | keepAffine A _ ih =>
      cases hle with
      | cons hleS hleT =>
          cases hleS
          exact .keepAffine A (ih hleT)
  | keepPureFun A B _ ih =>
      cases hle with
      | cons hleS hleT =>
          cases hleS
          exact .keepPureFun A B (ih hleT)
  | drop s _ ih =>
      cases hle with
      | cons _ hleT =>
          exact .drop _ (ih hleT)

/-- **Hofmann's `LFPL` Typing Judgment `HasLFPLType mode Γ e A`:**
- In `mode = .firstOrder` (`LFPL₁`), structural word recursion (`foldWord`) is restricted to
  first-order return types `IsFirstOrder C = true` and strictly affine accumulators.
- In `mode = .higherOrder` (`HO-LFPL`), `foldWordHO` additionally permits folding into a
  heap-free first-order function type `A ⊸ B` (`IsFirstOrder A ∧ IsFirstOrder B`), whose
  step body receives the recursive closure in a duplicable `pureFun A B` slot with `0`
  captured diamonds (the current cons cell's `♢` slot is masked to `dead` so closures
  built inside `foldWordHO` never capture diamonds). -/
inductive HasLFPLType (mode : LFPLMode) : Ctx → LFPLTerm → LFPLTy → Prop
  | varAffine {Γ : Ctx} {i : Nat} {A : LFPLTy} :
      Γ[i]? = some (.affine A) →
      HasLFPLType mode Γ (.var i) A
  | varPureFun {Γ : Ctx} {i : Nat} {A B : LFPLTy} :
      IsFirstOrder A = true →
      IsFirstOrder B = true →
      Γ[i]? = some (.pureFun A B) →
      HasLFPLType mode Γ (.var i) (.lollipop A B)
  | unit {Γ : Ctx} :
      HasLFPLType mode Γ .unit .unit
  | bLit {Γ : Ctx} (b : Bool) :
      HasLFPLType mode Γ (.bLit b) .bool
  | ifB {Γ Γ₁ Γ₂ : Ctx} {c t f : LFPLTerm} {A : LFPLTy} :
      CtxSplit Γ Γ₁ Γ₂ →
      HasLFPLType mode Γ₁ c .bool →
      HasLFPLType mode Γ₂ t A →
      HasLFPLType mode Γ₂ f A →
      HasLFPLType mode Γ (.ifB c t f) A
  | pair {Γ Γ₁ Γ₂ : Ctx} {e₁ e₂ : LFPLTerm} {A B : LFPLTy} :
      CtxSplit Γ Γ₁ Γ₂ →
      HasLFPLType mode Γ₁ e₁ A →
      HasLFPLType mode Γ₂ e₂ B →
      HasLFPLType mode Γ (.pair e₁ e₂) (.tensor A B)
  | letPair {Γ Γ₁ Γ₂ : Ctx} {e body : LFPLTerm} {A B C : LFPLTy} :
      CtxSplit Γ Γ₁ Γ₂ →
      HasLFPLType mode Γ₁ e (.tensor A B) →
      HasLFPLType mode (.affine A :: .affine B :: Γ₂) body C →
      HasLFPLType mode Γ (.letPair e body) C
  | inl {Γ : Ctx} {e : LFPLTerm} {A B : LFPLTy} :
      HasLFPLType mode Γ e A →
      HasLFPLType mode Γ (.inl e) (.sum A B)
  | inr {Γ : Ctx} {e : LFPLTerm} {A B : LFPLTy} :
      HasLFPLType mode Γ e B →
      HasLFPLType mode Γ (.inr e) (.sum A B)
  | caseSum {Γ Γ₁ Γ₂ : Ctx} {e l r : LFPLTerm} {A B C : LFPLTy} :
      CtxSplit Γ Γ₁ Γ₂ →
      HasLFPLType mode Γ₁ e (.sum A B) →
      HasLFPLType mode (.affine A :: Γ₂) l C →
      HasLFPLType mode (.affine B :: Γ₂) r C →
      HasLFPLType mode Γ (.caseSum e l r) C
  | nil {Γ : Ctx} :
      HasLFPLType mode Γ .nil .word
  | cons {Γ Γ₁ Γ₂₃ Γ₂ Γ₃ : Ctx} {d b tl : LFPLTerm} :
      CtxSplit Γ Γ₁ Γ₂₃ →
      CtxSplit Γ₂₃ Γ₂ Γ₃ →
      HasLFPLType mode Γ₁ d .diamond →
      HasLFPLType mode Γ₂ b .bool →
      HasLFPLType mode Γ₃ tl .word →
      HasLFPLType mode Γ (.cons d b tl) .word
  | matchWord {Γ Γ₁ Γ₂ : Ctx} {e eNil eCons : LFPLTerm} {C : LFPLTy} :
      CtxSplit Γ Γ₁ Γ₂ →
      HasLFPLType mode Γ₁ e .word →
      HasLFPLType mode Γ₂ eNil C →
      HasLFPLType mode (.affine .diamond :: .affine .bool :: .affine .word :: Γ₂) eCons C →
      HasLFPLType mode Γ (.matchWord e eNil eCons) C
  | foldWord {Γ Γ₁ Γ₂ : Ctx} {w eNil eStep : LFPLTerm} {C : LFPLTy} :
      IsFirstOrder C = true →
      CtxSplit Γ Γ₁ Γ₂ →
      HasLFPLType mode Γ₁ w .word →
      HasLFPLType mode Γ₂ eNil C →
      HasLFPLType mode (.affine .diamond :: .affine .bool :: .affine C :: scalarOnly Γ) eStep C →
      HasLFPLType mode Γ (.foldWord w eNil eStep) C
  | foldWordHO {Γ : Ctx} {w eNil eStep : LFPLTerm} {A B : LFPLTy} :
      mode = .higherOrder →
      IsFirstOrder A = true →
      IsFirstOrder B = true →
      HasLFPLType mode Γ w .word →
      HasLFPLType mode (scalarOnly Γ) eNil (.lollipop A B) →
      HasLFPLType mode (.dead :: .affine .bool :: .pureFun A B :: scalarOnly Γ) eStep
        (.lollipop A B) →
      HasLFPLType mode Γ (.foldWord w eNil eStep) (.lollipop A B)
  | dupScalar {Γ : Ctx} {e : LFPLTerm} {A : LFPLTy} :
      IsHeapFree A = true →
      HasLFPLType mode Γ e A →
      HasLFPLType mode Γ (.dupScalar e) (.tensor A A)
  | letIn {Γ Γ₁ Γ₂ : Ctx} {e body : LFPLTerm} {A B : LFPLTy} :
      CtxSplit Γ Γ₁ Γ₂ →
      HasLFPLType mode Γ₁ e A →
      HasLFPLType mode (.affine A :: Γ₂) body B →
      HasLFPLType mode Γ (.letIn e body) B
  | lam {Γ Γ' : Ctx} {cap : List Bool} {A B : LFPLTy} {body : LFPLTerm} :
      CtxCap Γ cap Γ' →
      HasLFPLType mode (.affine A :: Γ') body B →
      HasLFPLType mode Γ (.lam A cap body) (.lollipop A B)
  | app {Γ Γ₁ Γ₂ : Ctx} {fn arg : LFPLTerm} {A B : LFPLTy} :
      CtxSplit Γ Γ₁ Γ₂ →
      HasLFPLType mode Γ₁ fn (.lollipop A B) →
      HasLFPLType mode Γ₂ arg A →
      HasLFPLType mode Γ (.app fn arg) B

/-- Lookups of live slots are preserved under `CtxLe` weakening. -/
theorem ctxLe_getElem?_live {Γ Γ' : Ctx} (hle : CtxLe Γ Γ') {i : Nat} {s : SlotUsage}
    (hs : s ≠ .dead) (hget : Γ[i]? = some s) : Γ'[i]? = some s := by
  induction hle generalizing i with
  | nil => simp at hget
  | cons hleS _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget ⊢
          subst hget
          cases hleS with
          | dead _ => exact absurd rfl hs
          | refl _ => rfl
      | succ k =>
          simp only [List.getElem?_cons_succ] at hget ⊢
          exact ih hget

/-- Admissibility of affine weakening (`CtxLe Γ Γ'`) for `HasLFPLType`. -/
theorem HasLFPLType.weaken {mode : LFPLMode} {Γ Γ' : Ctx} {e : LFPLTerm} {A : LFPLTy}
    (h : HasLFPLType mode Γ e A) (hle : CtxLe Γ Γ') : HasLFPLType mode Γ' e A := by
  induction h generalizing Γ' with
  | varAffine hget =>
      exact .varAffine (ctxLe_getElem?_live hle (by intro hc; cases hc) hget)
  | varPureFun hA hB hget =>
      exact .varPureFun hA hB (ctxLe_getElem?_live hle (by intro hc; cases hc) hget)
  | unit => exact .unit
  | bLit b => exact .bLit b
  | ifB hsp hc ht hf => exact .ifB (ctxSplit_weaken hle hsp) hc ht hf
  | pair hsp h₁ h₂ => exact .pair (ctxSplit_weaken hle hsp) h₁ h₂
  | letPair hsp he hb => exact .letPair (ctxSplit_weaken hle hsp) he hb
  | inl _ ih => exact .inl (ih hle)
  | inr _ ih => exact .inr (ih hle)
  | caseSum hsp he hl hr => exact .caseSum (ctxSplit_weaken hle hsp) he hl hr
  | nil => exact .nil
  | cons hsp1 hsp2 hd hb ht => exact .cons (ctxSplit_weaken hle hsp1) hsp2 hd hb ht
  | matchWord hsp he hn hc => exact .matchWord (ctxSplit_weaken hle hsp) he hn hc
  | foldWord hfo hsp hw hn hs _ _ ihs =>
      refine .foldWord hfo (ctxSplit_weaken hle hsp) hw hn ?_
      exact ihs (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (scalarOnly_mono hle))))
  | foldWordHO hm hA hB _ _ _ ihw ihn ihs =>
      refine .foldWordHO hm hA hB (ihw hle) (ihn (scalarOnly_mono hle)) ?_
      exact ihs (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (scalarOnly_mono hle))))
  | dupScalar hhf _ ih => exact .dupScalar hhf (ih hle)
  | letIn hsp he hb => exact .letIn (ctxSplit_weaken hle hsp) he hb
  | lam hcap hb => exact .lam (ctxCap_weaken hle hcap) hb
  | app hsp hf ha => exact .app (ctxSplit_weaken hle hsp) hf ha

/-- Every first-order `LFPL₁` typing derivation embeds directly into higher-order `LFPL`. -/
theorem HasLFPLType.toHigherOrder {Γ : Ctx} {e : LFPLTerm} {A : LFPLTy}
    (h : HasLFPLType .firstOrder Γ e A) : HasLFPLType .higherOrder Γ e A := by
  induction h with
  | varAffine hget => exact .varAffine hget
  | varPureFun hA hB hget => exact .varPureFun hA hB hget
  | unit => exact .unit
  | bLit b => exact .bLit b
  | ifB hsp _ _ _ ihc iht ihf => exact .ifB hsp ihc iht ihf
  | pair hsp _ _ ih1 ih2 => exact .pair hsp ih1 ih2
  | letPair hsp _ _ ihe ihb => exact .letPair hsp ihe ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | caseSum hsp _ _ _ ihe ihl ihr => exact .caseSum hsp ihe ihl ihr
  | nil => exact .nil
  | cons hsp1 hsp2 _ _ _ ihd ihb iht => exact .cons hsp1 hsp2 ihd ihb iht
  | matchWord hsp _ _ _ ihe ihn ihc => exact .matchWord hsp ihe ihn ihc
  | foldWord hfo hsp _ _ _ ihw ihn ihs => exact .foldWord hfo hsp ihw ihn ihs
  | foldWordHO hm => cases hm
  | dupScalar hhf _ ih => exact .dupScalar hhf ih
  | letIn hsp _ _ ihe ihb => exact .letIn hsp ihe ihb
  | lam hcap _ ihb => exact .lam hcap ihb
  | app hsp _ _ ihf iha => exact .app hsp ihf iha

/-- The classic illegal size-doubling `LFPL` attempt:
`twice(nil) = nil; twice(cons(d, b, tl)) = cons(d, b, cons(d, b, acc))`.
This term attempts to spend the single recycled diamond `var 0` twice inside `cons`. -/
def twiceBad : LFPLTerm :=
  .foldWord (.var 0) .nil
    (.cons (.var 0) (.var 1) (.cons (.var 0) (.var 1) (.var 2)))

private theorem slotSplit_diamond_not_both {s : SlotUsage}
    (hs : SlotSplit s (.affine .diamond) (.affine .diamond)) : False := by
  cases hs with
  | shareScalar _ hhf => cases hhf

/-- **Syntactic Rejection of Size-Doubling (`twiceBad_not_typable`):**
The diamond-duplicating term `twiceBad` is untypable in `HasLFPLType` in BOTH first-order and
higher-order modes, demonstrating that affine context splitting blocks contraction of `♢`. -/
theorem twiceBad_not_typable (mode : LFPLMode) :
    ¬ HasLFPLType mode [.affine .word] twiceBad .word := by
  intro h
  cases h with
  | foldWord _ _ _ _ hstep =>
      cases hstep with
      | cons hsp1 hsp2 hd1 _ hinner =>
          cases hinner with
          | cons hsp3 _ hd2 _ _ =>
              cases hd1 with
              | varAffine hg1 =>
                  cases hd2 with
                  | varAffine hg2 =>
                      cases hsp1 with
                      | cons hs0 _ =>
                          cases hsp2 with
                          | cons hs1 _ =>
                              cases hsp3 with
                              | cons hs2 _ =>
                                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hg1 hg2
                                  subst hg1
                                  subst hg2
                                  cases hs2 with
                                  | left =>
                                      cases hs1 with
                                      | right => exact slotSplit_diamond_not_both hs0
                                      | shareScalar _ hhf => cases hhf
                                  | shareScalar _ hhf => cases hhf

/-! ## Section 3: Values, Diamond Accounting, & Step-Counted Big-Step Semantics -/

/-- Runtime values of `LFPL`. Closures store their explicitly masked captured environment
together with their body term. -/
inductive LFPLVal : Type
  | unit : LFPLVal
  | bool (b : Bool) : LFPLVal
  | diamond : LFPLVal
  | word (w : Word) : LFPLVal
  | pair (v₁ v₂ : LFPLVal) : LFPLVal
  | inl (v : LFPLVal) : LFPLVal
  | inr (v : LFPLVal) : LFPLVal
  | clos (env : List LFPLVal) (body : LFPLTerm) : LFPLVal
  deriving Repr

mutual
  /-- Exact count of live heap cells / diamond tokens contained in an `LFPLVal`. -/
  def valCells : LFPLVal → Nat
    | .unit => 0
    | .bool _ => 0
    | .diamond => 1
    | .word w => w.length
    | .pair v₁ v₂ => valCells v₁ + valCells v₂
    | .inl v => valCells v
    | .inr v => valCells v
    | .clos env _ => listValCells env

  /-- Sum of `valCells` across a list of values. -/
  def listValCells : List LFPLVal → Nat
    | [] => 0
    | v :: vs => valCells v + listValCells vs
end

/-- Total diamond / heap-cell budget held by the live slots of runtime environment `ρ` under
context `Γ` (dead slots contribute `0`). -/
def envCells : List LFPLVal → Ctx → Nat
  | [], [] => 0
  | _ :: vs, .dead :: Γ => envCells vs Γ
  | v :: vs, .affine _ :: Γ => valCells v + envCells vs Γ
  | v :: vs, .pureFun _ _ :: Γ => valCells v + envCells vs Γ
  | _, _ => 0

/-- Mask runtime environment `ρ` according to a closure capture bitmask `cap`, replacing every
non-captured (`false`) slot with `.unit` (which holds `0` heap cells). -/
def maskEnv : List LFPLVal → List Bool → List LFPLVal
  | [], [] => []
  | v :: vs, true :: cs => v :: maskEnv vs cs
  | _ :: vs, false :: cs => .unit :: maskEnv vs cs
  | _, _ => []

/-- `maskEnv` preserves length when `ρ.length = cap.length`. -/
theorem maskEnv_length : ∀ {ρ : List LFPLVal} {cap : List Bool},
    ρ.length = cap.length → (maskEnv ρ cap).length = ρ.length
  | [], [], _ => rfl
  | _ :: vs, true :: cs, h =>
      congrArg (· + 1) (maskEnv_length (Nat.succ.inj h))
  | _ :: vs, false :: cs, h =>
      congrArg (· + 1) (maskEnv_length (Nat.succ.inj h))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

mutual
  /-- Value typing judgment `ValTyped mode v A`, ensuring closures only capture environments
  matching their body typing context. -/
  inductive ValTyped (mode : LFPLMode) : LFPLVal → LFPLTy → Prop
    | unit : ValTyped mode .unit .unit
    | bool (b : Bool) : ValTyped mode (.bool b) .bool
    | diamond : ValTyped mode .diamond .diamond
    | word (w : Word) : ValTyped mode (.word w) .word
    | pair {v₁ v₂ : LFPLVal} {A B : LFPLTy} :
        ValTyped mode v₁ A → ValTyped mode v₂ B →
        ValTyped mode (.pair v₁ v₂) (.tensor A B)
    | inl {v : LFPLVal} {A B : LFPLTy} :
        ValTyped mode v A → ValTyped mode (.inl v) (.sum A B)
    | inr {v : LFPLVal} {A B : LFPLTy} :
        ValTyped mode v B → ValTyped mode (.inr v) (.sum A B)
    | clos {Γ : Ctx} {env : List LFPLVal} {body : LFPLTerm} {A B : LFPLTy} :
        EnvTyped mode env Γ →
        HasLFPLType mode (.affine A :: Γ) body B →
        ValTyped mode (.clos env body) (.lollipop A B)

  /-- Environment typing judgment `EnvTyped mode ρ Γ`, enforcing that every `pureFun` slot
  holds a first-order function value with `valCells = 0`. -/
  inductive EnvTyped (mode : LFPLMode) : List LFPLVal → Ctx → Prop
    | nil : EnvTyped mode [] []
    | consDead {v : LFPLVal} {vs : List LFPLVal} {Γ : Ctx} :
        EnvTyped mode vs Γ →
        EnvTyped mode (v :: vs) (.dead :: Γ)
    | consAffine {v : LFPLVal} {vs : List LFPLVal} {A : LFPLTy} {Γ : Ctx} :
        ValTyped mode v A →
        EnvTyped mode vs Γ →
        EnvTyped mode (v :: vs) (.affine A :: Γ)
    | consPureFun {v : LFPLVal} {vs : List LFPLVal} {A B : LFPLTy} {Γ : Ctx} :
        IsFirstOrder A = true →
        IsFirstOrder B = true →
        ValTyped mode v (.lollipop A B) →
        valCells v = 0 →
        EnvTyped mode vs Γ →
        EnvTyped mode (v :: vs) (.pureFun A B :: Γ)
end

/-- `EnvTyped` enforces equal lengths of runtime environment and typing context. -/
theorem envTyped_length {mode : LFPLMode} :
    ∀ {ρ : List LFPLVal} {Γ : Ctx}, EnvTyped mode ρ Γ → ρ.length = Γ.length
  | _, _, .nil => rfl
  | _, _, .consDead h => congrArg (· + 1) (envTyped_length h)
  | _, _, .consAffine _ h => congrArg (· + 1) (envTyped_length h)
  | _, _, .consPureFun _ _ _ _ h => congrArg (· + 1) (envTyped_length h)

/-- Every value of a heap-free scalar type (`IsHeapFree A = true`) holds exactly `0` heap cells. -/
theorem valCells_zero_of_isHeapFree {mode : LFPLMode} :
    ∀ {v : LFPLVal} {A : LFPLTy}, ValTyped mode v A → IsHeapFree A = true → valCells v = 0
  | _, _, .unit, _ => rfl
  | _, _, .bool _, _ => rfl
  | _, _, .diamond, hhf => nomatch hhf
  | _, _, .word _, hhf => nomatch hhf
  | _, _, .pair h1 h2, hhf => by
      simp only [IsHeapFree, Bool.and_eq_true] at hhf
      simp only [valCells, valCells_zero_of_isHeapFree h1 hhf.1,
        valCells_zero_of_isHeapFree h2 hhf.2]
  | _, _, .inl h1, hhf => by
      simp only [IsHeapFree, Bool.and_eq_true] at hhf
      simp only [valCells]
      exact valCells_zero_of_isHeapFree h1 hhf.1
  | _, _, .inr h2, hhf => by
      simp only [IsHeapFree, Bool.and_eq_true] at hhf
      simp only [valCells]
      exact valCells_zero_of_isHeapFree h2 hhf.2
  | _, _, .clos _ _, hhf => nomatch hhf

/-- Looking up an affine variable slot in a well-typed environment yields a well-typed value
whose cell count is bounded by `envCells ρ Γ`. -/
theorem envTyped_lookup_affine {mode : LFPLMode} :
    ∀ {ρ : List LFPLVal} {Γ : Ctx}, EnvTyped mode ρ Γ →
      ∀ {i : Nat} {A : LFPLTy}, Γ[i]? = some (.affine A) →
        ∃ v, ρ[i]? = some v ∧ ValTyped mode v A ∧ valCells v ≤ envCells ρ Γ
  | _, _, .nil, _, _, hg => nomatch hg
  | _, _, .consDead _, 0, _, hg => nomatch hg
  | _, _, .consDead h, k + 1, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envTyped_lookup_affine h hg
  | _, _, .consAffine hvt _, 0, _, hg => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, SlotUsage.affine.injEq] at hg
      subst hg
      exact ⟨_, rfl, hvt, Nat.le_add_right _ _⟩
  | _, _, .consAffine _ h, k + 1, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      obtain ⟨v, hget, hvt', hle⟩ := envTyped_lookup_affine h hg
      exact ⟨v, hget, hvt', Nat.le_trans hle (Nat.le_add_left _ _)⟩
  | _, _, .consPureFun _ _ _ _ _, 0, _, hg => nomatch hg
  | _, _, .consPureFun _ _ _ _ h, k + 1, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      obtain ⟨v, hget, hvt', hle⟩ := envTyped_lookup_affine h hg
      exact ⟨v, hget, hvt', Nat.le_trans hle (Nat.le_add_left _ _)⟩

/-- Looking up a `pureFun` variable slot in a well-typed environment yields a well-typed
function value with `valCells v = 0`. -/
theorem envTyped_lookup_pureFun {mode : LFPLMode} :
    ∀ {ρ : List LFPLVal} {Γ : Ctx}, EnvTyped mode ρ Γ →
      ∀ {i : Nat} {A B : LFPLTy}, Γ[i]? = some (.pureFun A B) →
        ∃ v, ρ[i]? = some v ∧ ValTyped mode v (.lollipop A B) ∧ valCells v = 0
  | _, _, .nil, _, _, _, hg => nomatch hg
  | _, _, .consDead _, 0, _, _, hg => nomatch hg
  | _, _, .consDead h, k + 1, _, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envTyped_lookup_pureFun h hg
  | _, _, .consAffine _ _, 0, _, _, hg => nomatch hg
  | _, _, .consAffine _ h, k + 1, _, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envTyped_lookup_pureFun h hg
  | _, _, .consPureFun _ _ hvt hz _, 0, _, _, hg => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, SlotUsage.pureFun.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      exact ⟨_, rfl, hvt, hz⟩
  | _, _, .consPureFun _ _ _ _ h, k + 1, _, _, hg => by
      simp only [List.getElem?_cons_succ] at hg ⊢
      exact envTyped_lookup_pureFun h hg

/-- **Fundamental Splitting Lemma (`envCells_split`):**
Splitting a well-typed environment along `CtxSplit Γ Γ₁ Γ₂` preserves typing on both halves and
sub-additively partitions the diamond/heap-cell budget:
`envCells ρ Γ₁ + envCells ρ Γ₂ ≤ envCells ρ Γ`. -/
theorem envCells_split {mode : LFPLMode} {ρ : List LFPLVal} {Γ Γ₁ Γ₂ : Ctx}
    (hsp : CtxSplit Γ Γ₁ Γ₂) (hwt : EnvTyped mode ρ Γ) :
    EnvTyped mode ρ Γ₁ ∧ EnvTyped mode ρ Γ₂ ∧
      envCells ρ Γ₁ + envCells ρ Γ₂ ≤ envCells ρ Γ := by
  induction hsp generalizing ρ with
  | nil =>
      cases hwt
      exact ⟨.nil, .nil, Nat.le_refl 0⟩
  | cons hs _ ih =>
      cases hwt with
      | consDead hwtT =>
          cases hs
          obtain ⟨h1, h2, hle⟩ := ih hwtT
          exact ⟨.consDead h1, .consDead h2, hle⟩
      | consAffine hvt hwtT =>
          obtain ⟨h1, h2, hle⟩ := ih hwtT
          cases hs with
          | left _ =>
              refine ⟨.consAffine hvt h1, .consDead h2, ?_⟩
              simp only [envCells]; omega
          | right _ =>
              refine ⟨.consDead h1, .consAffine hvt h2, ?_⟩
              simp only [envCells]; omega
          | drop _ =>
              refine ⟨.consDead h1, .consDead h2, ?_⟩
              simp only [envCells]; omega
          | shareScalar _ hhf =>
              have hz := valCells_zero_of_isHeapFree hvt hhf
              refine ⟨.consAffine hvt h1, .consAffine hvt h2, ?_⟩
              simp only [envCells, hz]; omega
      | consPureFun hA hB hvt hz hwtT =>
          obtain ⟨h1, h2, hle⟩ := ih hwtT
          cases hs with
          | pureLeft _ _ =>
              refine ⟨.consPureFun hA hB hvt hz h1, .consDead h2, ?_⟩
              simp only [envCells, hz]; omega
          | pureRight _ _ =>
              refine ⟨.consDead h1, .consPureFun hA hB hvt hz h2, ?_⟩
              simp only [envCells, hz]; omega
          | pureDrop _ _ =>
              refine ⟨.consDead h1, .consDead h2, ?_⟩
              simp only [envCells, hz]; omega
          | sharePureFun _ _ =>
              refine ⟨.consPureFun hA hB hvt hz h1, .consPureFun hA hB hvt hz h2, ?_⟩
              simp only [envCells, hz]; omega

/-- Restricting any well-typed environment to `scalarOnly Γ` preserves typing and drops the
diamond/heap-cell count to exactly `0`. -/
theorem envTyped_scalarOnly {mode : LFPLMode} :
    ∀ {ρ : List LFPLVal} {Γ : Ctx}, EnvTyped mode ρ Γ →
      EnvTyped mode ρ (scalarOnly Γ) ∧ envCells ρ (scalarOnly Γ) = 0
  | _, _, .nil => ⟨.nil, rfl⟩
  | _, _, .consDead h =>
      let ⟨h1, h2⟩ := envTyped_scalarOnly h
      ⟨.consDead h1, h2⟩
  | _, _, .consAffine (A := A) hvt h => by
      obtain ⟨h1, h2⟩ := envTyped_scalarOnly h
      simp only [scalarOnly]
      cases hhf : IsHeapFree A with
      | false =>
          exact ⟨.consDead h1, h2⟩
      | true =>
          have hz := valCells_zero_of_isHeapFree hvt hhf
          refine ⟨by simp only [↓reduceIte]; exact .consAffine hvt h1, ?_⟩
          simp only [↓reduceIte, envCells, hz, h2]
  | _, _, .consPureFun _ _ _ _ h =>
      let ⟨h1, h2⟩ := envTyped_scalarOnly h
      ⟨.consDead h1, h2⟩

/-- Masking an environment with `CtxCap Γ cap Γ'` preserves typing under `Γ'` and yields
exact closure cell accounting `listValCells (maskEnv ρ cap) = envCells ρ Γ' ≤ envCells ρ Γ`. -/
theorem envTyped_maskEnv {mode : LFPLMode} {ρ : List LFPLVal} {Γ Γ' : Ctx} {cap : List Bool}
    (hcap : CtxCap Γ cap Γ') (hwt : EnvTyped mode ρ Γ) :
    EnvTyped mode (maskEnv ρ cap) Γ' ∧
      listValCells (maskEnv ρ cap) = envCells ρ Γ' ∧
      envCells ρ Γ' ≤ envCells ρ Γ := by
  induction hcap generalizing ρ with
  | nil =>
      cases hwt
      exact ⟨.nil, rfl, Nat.le_refl 0⟩
  | keepAffine _ _ ih =>
      cases hwt with
      | consAffine hvt hwtT =>
          obtain ⟨h1, heq, hle⟩ := ih hwtT
          refine ⟨.consAffine hvt h1, ?_, ?_⟩
          · simp only [maskEnv, listValCells, envCells, heq]
          · simp only [envCells]; omega
  | keepPureFun _ _ _ ih =>
      cases hwt with
      | consPureFun hA hB hvt hz hwtT =>
          obtain ⟨h1, heq, hle⟩ := ih hwtT
          refine ⟨.consPureFun hA hB hvt hz h1, ?_, ?_⟩
          · simp only [maskEnv, listValCells, envCells, heq]
          · simp only [envCells]; omega
  | drop _ _ ih =>
      cases hwt with
      | consDead hwtT =>
          obtain ⟨h1, heq, hle⟩ := ih hwtT
          exact ⟨.consDead h1, by simp only [maskEnv, listValCells, valCells, envCells, heq]; omega, hle⟩
      | consAffine _ hwtT =>
          obtain ⟨h1, heq, hle⟩ := ih hwtT
          refine ⟨.consDead h1, ?_, ?_⟩
          · simp only [maskEnv, listValCells, valCells, envCells, heq]; omega
          · simp only [envCells]; omega
      | consPureFun _ _ _ _ hwtT =>
          obtain ⟨h1, heq, hle⟩ := ih hwtT
          refine ⟨.consDead h1, ?_, ?_⟩
          · simp only [maskEnv, listValCells, valCells, envCells, heq]; omega
          · simp only [envCells]; omega

mutual
  /-- Step-counted big-step evaluation relation `EvalLFPL ρ e v steps` for `LFPL`.
  Every term constructor, beta-reduction, and fold step charges `+ 1` step. -/
  inductive EvalLFPL : List LFPLVal → LFPLTerm → LFPLVal → Nat → Prop
    | var {ρ : List LFPLVal} {i : Nat} {v : LFPLVal} :
        ρ[i]? = some v →
        EvalLFPL ρ (.var i) v 1
    | unit {ρ : List LFPLVal} :
        EvalLFPL ρ .unit .unit 1
    | bLit {ρ : List LFPLVal} (b : Bool) :
        EvalLFPL ρ (.bLit b) (.bool b) 1
    | ifTrue {ρ : List LFPLVal} {c t f : LFPLTerm} {v : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ c (.bool true) s₁ →
        EvalLFPL ρ t v s₂ →
        EvalLFPL ρ (.ifB c t f) v (1 + s₁ + s₂)
    | ifFalse {ρ : List LFPLVal} {c t f : LFPLTerm} {v : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ c (.bool false) s₁ →
        EvalLFPL ρ f v s₂ →
        EvalLFPL ρ (.ifB c t f) v (1 + s₁ + s₂)
    | pair {ρ : List LFPLVal} {e₁ e₂ : LFPLTerm} {v₁ v₂ : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ e₁ v₁ s₁ →
        EvalLFPL ρ e₂ v₂ s₂ →
        EvalLFPL ρ (.pair e₁ e₂) (.pair v₁ v₂) (1 + s₁ + s₂)
    | letPair {ρ : List LFPLVal} {e body : LFPLTerm} {v₁ v₂ v : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ e (.pair v₁ v₂) s₁ →
        EvalLFPL (v₁ :: v₂ :: ρ) body v s₂ →
        EvalLFPL ρ (.letPair e body) v (1 + s₁ + s₂)
    | inl {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s : Nat} :
        EvalLFPL ρ e v s →
        EvalLFPL ρ (.inl e) (.inl v) (1 + s)
    | inr {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s : Nat} :
        EvalLFPL ρ e v s →
        EvalLFPL ρ (.inr e) (.inr v) (1 + s)
    | caseInl {ρ : List LFPLVal} {e l r : LFPLTerm} {v₁ v : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ e (.inl v₁) s₁ →
        EvalLFPL (v₁ :: ρ) l v s₂ →
        EvalLFPL ρ (.caseSum e l r) v (1 + s₁ + s₂)
    | caseInr {ρ : List LFPLVal} {e l r : LFPLTerm} {v₂ v : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ e (.inr v₂) s₁ →
        EvalLFPL (v₂ :: ρ) r v s₂ →
        EvalLFPL ρ (.caseSum e l r) v (1 + s₁ + s₂)
    | nil {ρ : List LFPLVal} :
        EvalLFPL ρ .nil (.word []) 1
    | cons {ρ : List LFPLVal} {d b tl : LFPLTerm} {bit : Bool} {ws : Word} {s₁ s₂ s₃ : Nat} :
        EvalLFPL ρ d .diamond s₁ →
        EvalLFPL ρ b (.bool bit) s₂ →
        EvalLFPL ρ tl (.word ws) s₃ →
        EvalLFPL ρ (.cons d b tl) (.word (bit :: ws)) (1 + s₁ + s₂ + s₃)
    | matchNil {ρ : List LFPLVal} {e eNil eCons : LFPLTerm} {v : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ e (.word []) s₁ →
        EvalLFPL ρ eNil v s₂ →
        EvalLFPL ρ (.matchWord e eNil eCons) v (1 + s₁ + s₂)
    | matchCons {ρ : List LFPLVal} {e eNil eCons : LFPLTerm} {b : Bool} {ws : Word}
        {v : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ e (.word (b :: ws)) s₁ →
        EvalLFPL (.diamond :: .bool b :: .word ws :: ρ) eCons v s₂ →
        EvalLFPL ρ (.matchWord e eNil eCons) v (1 + s₁ + s₂)
    | foldWord {ρ : List LFPLVal} {w eNil eStep : LFPLTerm} {ws : Word}
        {v₀ v : LFPLVal} {s₁ s₂ s₃ : Nat} :
        EvalLFPL ρ w (.word ws) s₁ →
        EvalLFPL ρ eNil v₀ s₂ →
        EvalFold ρ eStep ws v₀ v s₃ →
        EvalLFPL ρ (.foldWord w eNil eStep) v (1 + s₁ + s₂ + s₃)
    | dupScalar {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s : Nat} :
        EvalLFPL ρ e v s →
        EvalLFPL ρ (.dupScalar e) (.pair v v) (1 + s)
    | letIn {ρ : List LFPLVal} {e body : LFPLTerm} {v₁ v : LFPLVal} {s₁ s₂ : Nat} :
        EvalLFPL ρ e v₁ s₁ →
        EvalLFPL (v₁ :: ρ) body v s₂ →
        EvalLFPL ρ (.letIn e body) v (1 + s₁ + s₂)
    | lam {ρ : List LFPLVal} (A : LFPLTy) (cap : List Bool) (body : LFPLTerm) :
        EvalLFPL ρ (.lam A cap body) (.clos (maskEnv ρ cap) body) 1
    | app {ρ env : List LFPLVal} {fn arg body : LFPLTerm} {va vr : LFPLVal}
        {s₁ s₂ s₃ : Nat} :
        EvalLFPL ρ fn (.clos env body) s₁ →
        EvalLFPL ρ arg va s₂ →
        EvalLFPL (va :: env) body vr s₃ →
        EvalLFPL ρ (.app fn arg) vr (1 + s₁ + s₂ + (1 + s₃))

  /-- Right-to-left structural fold evaluation relation `EvalFold ρ eStep ws v₀ v steps` for
  `foldWord`, recycling one `.diamond` per bit of `ws`. -/
  inductive EvalFold : List LFPLVal → LFPLTerm → Word → LFPLVal → LFPLVal → Nat → Prop
    | nil {ρ : List LFPLVal} {eStep : LFPLTerm} {v₀ : LFPLVal} :
        EvalFold ρ eStep [] v₀ v₀ 0
    | cons {ρ : List LFPLVal} {eStep : LFPLTerm} {b : Bool} {ws : Word}
        {v₀ acc v : LFPLVal} {s₁ s₂ : Nat} :
        EvalFold ρ eStep ws v₀ acc s₁ →
        EvalLFPL (.diamond :: .bool b :: acc :: ρ) eStep v s₂ →
        EvalFold ρ eStep (b :: ws) v₀ v (1 + s₁ + s₂)
end

mutual
  /-- Determinism of `EvalLFPL`: both result value and step count are uniquely determined. -/
  theorem evalLFPL_det :
      ∀ {ρ : List LFPLVal} {e : LFPLTerm} {v₁ v₂ : LFPLVal} {s₁ s₂ : Nat},
        EvalLFPL ρ e v₁ s₁ → EvalLFPL ρ e v₂ s₂ → v₁ = v₂ ∧ s₁ = s₂
    | _, _, _, _, _, _, .var hg, .var hg' => by
        rw [hg] at hg'; exact ⟨Option.some.inj hg', rfl⟩
    | _, _, _, _, _, _, .unit, .unit => ⟨rfl, rfl⟩
    | _, _, _, _, _, _, .bLit _, .bLit _ => ⟨rfl, rfl⟩
    | _, _, _, _, _, _, .ifTrue hc ht, .ifTrue hc' ht' => by
        obtain ⟨_, hs1⟩ := evalLFPL_det hc hc'
        obtain ⟨hv, hs2⟩ := evalLFPL_det ht ht'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .ifTrue hc _, .ifFalse hc' _ => by
        obtain ⟨hb, _⟩ := evalLFPL_det hc hc'; cases hb
    | _, _, _, _, _, _, .ifFalse hc _, .ifTrue hc' _ => by
        obtain ⟨hb, _⟩ := evalLFPL_det hc hc'; cases hb
    | _, _, _, _, _, _, .ifFalse hc hf, .ifFalse hc' hf' => by
        obtain ⟨_, hs1⟩ := evalLFPL_det hc hc'
        obtain ⟨hv, hs2⟩ := evalLFPL_det hf hf'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .pair h1 h2, .pair h1' h2' => by
        obtain ⟨hv1, hs1⟩ := evalLFPL_det h1 h1'
        obtain ⟨hv2, hs2⟩ := evalLFPL_det h2 h2'
        subst hv1; subst hv2; exact ⟨rfl, by omega⟩
    | _, _, _, _, _, _, .letPair h1 h2, .letPair h1' h2' => by
        obtain ⟨hp, hs1⟩ := evalLFPL_det h1 h1'
        injection hp with ha hb; subst ha; subst hb
        obtain ⟨hv, hs2⟩ := evalLFPL_det h2 h2'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .inl h, .inl h' => by
        obtain ⟨hv, hs⟩ := evalLFPL_det h h'
        subst hv; exact ⟨rfl, by omega⟩
    | _, _, _, _, _, _, .inr h, .inr h' => by
        obtain ⟨hv, hs⟩ := evalLFPL_det h h'
        subst hv; exact ⟨rfl, by omega⟩
    | _, _, _, _, _, _, .caseInl h1 h2, .caseInl h1' h2' => by
        obtain ⟨he, hs1⟩ := evalLFPL_det h1 h1'
        injection he with ha; subst ha
        obtain ⟨hv, hs2⟩ := evalLFPL_det h2 h2'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .caseInl h1 _, .caseInr h1' _ => by
        obtain ⟨he, _⟩ := evalLFPL_det h1 h1'; cases he
    | _, _, _, _, _, _, .caseInr h1 _, .caseInl h1' _ => by
        obtain ⟨he, _⟩ := evalLFPL_det h1 h1'; cases he
    | _, _, _, _, _, _, .caseInr h1 h2, .caseInr h1' h2' => by
        obtain ⟨he, hs1⟩ := evalLFPL_det h1 h1'
        injection he with hb; subst hb
        obtain ⟨hv, hs2⟩ := evalLFPL_det h2 h2'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .nil, .nil => ⟨rfl, rfl⟩
    | _, _, _, _, _, _, .cons h1 h2 h3, .cons h1' h2' h3' => by
        obtain ⟨_, hs1⟩ := evalLFPL_det h1 h1'
        obtain ⟨hb, hs2⟩ := evalLFPL_det h2 h2'
        obtain ⟨hw, hs3⟩ := evalLFPL_det h3 h3'
        injection hb with hbe; injection hw with hwe
        subst hbe; subst hwe
        exact ⟨rfl, by omega⟩
    | _, _, _, _, _, _, .matchNil h1 h2, .matchNil h1' h2' => by
        obtain ⟨_, hs1⟩ := evalLFPL_det h1 h1'
        obtain ⟨hv, hs2⟩ := evalLFPL_det h2 h2'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .matchNil h1 _, .matchCons h1' _ => by
        obtain ⟨hw, _⟩ := evalLFPL_det h1 h1'; cases hw
    | _, _, _, _, _, _, .matchCons h1 _, .matchNil h1' _ => by
        obtain ⟨hw, _⟩ := evalLFPL_det h1 h1'; cases hw
    | _, _, _, _, _, _, .matchCons h1 h2, .matchCons h1' h2' => by
        obtain ⟨hw, hs1⟩ := evalLFPL_det h1 h1'
        injection hw with hwe; injection hwe with hb hws
        subst hb; subst hws
        obtain ⟨hv, hs2⟩ := evalLFPL_det h2 h2'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .foldWord hw hn hf, .foldWord hw' hn' hf' => by
        obtain ⟨hwv, hs1⟩ := evalLFPL_det hw hw'
        obtain ⟨hnv, hs2⟩ := evalLFPL_det hn hn'
        injection hwv with hwe; subst hwe; subst hnv
        obtain ⟨hv, hs3⟩ := evalFold_det hf hf'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .dupScalar h, .dupScalar h' => by
        obtain ⟨hv, hs⟩ := evalLFPL_det h h'
        subst hv; exact ⟨rfl, by omega⟩
    | _, _, _, _, _, _, .letIn h1 h2, .letIn h1' h2' => by
        obtain ⟨hv1, hs1⟩ := evalLFPL_det h1 h1'
        subst hv1
        obtain ⟨hv, hs2⟩ := evalLFPL_det h2 h2'
        exact ⟨hv, by omega⟩
    | _, _, _, _, _, _, .lam _ _ _, .lam _ _ _ => ⟨rfl, rfl⟩
    | _, _, _, _, _, _, .app hf ha hb, .app hf' ha' hb' => by
        obtain ⟨hfc, hs1⟩ := evalLFPL_det hf hf'
        obtain ⟨hva, hs2⟩ := evalLFPL_det ha ha'
        injection hfc with henv hbody
        subst henv; subst hbody; subst hva
        obtain ⟨hv, hs3⟩ := evalLFPL_det hb hb'
        exact ⟨hv, by omega⟩

  /-- Determinism of `EvalFold`. -/
  theorem evalFold_det :
      ∀ {ρ : List LFPLVal} {eStep : LFPLTerm} {ws : Word} {v₀ v₁ v₂ : LFPLVal} {s₁ s₂ : Nat},
        EvalFold ρ eStep ws v₀ v₁ s₁ → EvalFold ρ eStep ws v₀ v₂ s₂ → v₁ = v₂ ∧ s₁ = s₂
    | _, _, _, _, _, _, _, _, .nil, .nil => ⟨rfl, rfl⟩
    | _, _, _, _, _, _, _, _, .cons hf hs, .cons hf' hs' => by
        obtain ⟨hacc, hs1⟩ := evalFold_det hf hf'
        subst hacc
        obtain ⟨hv, hs2⟩ := evalLFPL_det hs hs'
        exact ⟨hv, by omega⟩
end

/-- Every `EvalLFPL` derivation charges at least `1` evaluation step (`1 ≤ steps`). -/
theorem evalLFPL_steps_pos {ρ : List LFPLVal} {e : LFPLTerm} {v : LFPLVal} {s : Nat}
    (h : EvalLFPL ρ e v s) : 1 ≤ s := by
  cases h <;> omega

/-- Value equality corollary of `evalLFPL_det`. -/
theorem evalLFPL_val_unique {ρ : List LFPLVal} {e : LFPLTerm} {v₁ v₂ : LFPLVal} {s₁ s₂ : Nat}
    (h₁ : EvalLFPL ρ e v₁ s₁) (h₂ : EvalLFPL ρ e v₂ s₂) : v₁ = v₂ :=
  (evalLFPL_det h₁ h₂).1

/-- Step-count equality corollary of `evalLFPL_det`. -/
theorem evalLFPL_steps_unique {ρ : List LFPLVal} {e : LFPLTerm} {v₁ v₂ : LFPLVal} {s₁ s₂ : Nat}
    (h₁ : EvalLFPL ρ e v₁ s₁) (h₂ : EvalLFPL ρ e v₂ s₂) : s₁ = s₂ :=
  (evalLFPL_det h₁ h₂).2

private theorem envCells_le_listValCells {mode : LFPLMode} :
    ∀ {ρ : List LFPLVal} {Γ : Ctx}, EnvTyped mode ρ Γ → envCells ρ Γ ≤ listValCells ρ
  | _, _, .nil => Nat.le_refl 0
  | _, _, .consDead h => by
      have ih := envCells_le_listValCells h
      simp only [envCells, listValCells]; omega
  | _, _, .consAffine _ h => by
      have ih := envCells_le_listValCells h
      simp only [envCells, listValCells]; omega
  | _, _, .consPureFun _ _ _ _ h => by
      have ih := envCells_le_listValCells h
      simp only [envCells, listValCells]; omega

mutual
  /-- **Theorem 1a (Type Preservation & Exact Diamond Conservation, `lfpl_diamond_conservation`):**
  For EVERY well-typed `LFPL` expression (both `firstOrder` `LFPL₁` and `higherOrder` `LFPL`),
  every big-step evaluation preserves value typing and NEVER creates fresh heap cells or diamonds:
  `valCells v ≤ envCells ρ Γ`. -/
  theorem lfpl_diamond_conservation {mode : LFPLMode} :
      ∀ {ρ : List LFPLVal} {Γ : Ctx} {e : LFPLTerm} {A : LFPLTy} {v : LFPLVal} {steps : Nat},
        EvalLFPL ρ e v steps →
        HasLFPLType mode Γ e A →
        EnvTyped mode ρ Γ →
        ValTyped mode v A ∧ valCells v ≤ envCells ρ Γ
    | _, _, _, _, v, _, .var hg, ht, hwt => by
        cases ht with
        | varAffine hga =>
            obtain ⟨v', hg', hvt, hle⟩ := envTyped_lookup_affine hwt hga
            rw [hg] at hg'
            have hveq : v' = v := (Option.some.inj hg').symm
            subst hveq
            exact ⟨hvt, hle⟩
        | varPureFun _ _ hgp =>
            obtain ⟨v', hg', hvt, hz⟩ := envTyped_lookup_pureFun hwt hgp
            rw [hg] at hg'
            have hveq : v' = v := (Option.some.inj hg').symm
            subst hveq
            exact ⟨hvt, by omega⟩
    | _, _, _, _, _, _, .unit, ht, _ => by
        cases ht; exact ⟨.unit, Nat.zero_le _⟩
    | _, _, _, _, _, _, .bLit b, ht, _ => by
        cases ht; exact ⟨.bool b, Nat.zero_le _⟩
    | _, _, _, _, _, _, .ifTrue _ htEv, ht, hwt => by
        cases ht with
        | ifB hsp _ ht' _ =>
            obtain ⟨_, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation htEv ht' hwt2
            exact ⟨hvt, Nat.le_trans hvc (by omega)⟩
    | _, _, _, _, _, _, .ifFalse _ hfEv, ht, hwt => by
        cases ht with
        | ifB hsp _ _ hf' =>
            obtain ⟨_, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation hfEv hf' hwt2
            exact ⟨hvt, Nat.le_trans hvc (by omega)⟩
    | _, _, _, _, _, _, .pair h1Ev h2Ev, ht, hwt => by
        cases ht with
        | pair hsp h1 h2 =>
            obtain ⟨hwt1, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨ht1, hc1⟩ := lfpl_diamond_conservation h1Ev h1 hwt1
            obtain ⟨ht2, hc2⟩ := lfpl_diamond_conservation h2Ev h2 hwt2
            exact ⟨.pair ht1 ht2, by simp only [valCells]; omega⟩
    | _, _, _, _, _, _, .letPair h1Ev h2Ev, ht, hwt => by
        cases ht with
        | letPair hsp he hb =>
            obtain ⟨hwt1, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨htp, hcp⟩ := lfpl_diamond_conservation h1Ev he hwt1
            cases htp with
            | pair hta htb =>
                obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation h2Ev hb (.consAffine hta (.consAffine htb hwt2))
                simp only [valCells] at hcp
                simp only [envCells] at hvc
                exact ⟨hvt, by omega⟩
    | _, _, _, _, _, _, .inl hEv, ht, hwt => by
        cases ht with
        | inl h1 =>
            obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation hEv h1 hwt
            exact ⟨.inl hvt, hvc⟩
    | _, _, _, _, _, _, .inr hEv, ht, hwt => by
        cases ht with
        | inr h2 =>
            obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation hEv h2 hwt
            exact ⟨.inr hvt, hvc⟩
    | _, _, _, _, _, _, .caseInl h1Ev h2Ev, ht, hwt => by
        cases ht with
        | caseSum hsp he hl _ =>
            obtain ⟨hwt1, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨hts, hcs⟩ := lfpl_diamond_conservation h1Ev he hwt1
            cases hts with
            | inl hta =>
                obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation h2Ev hl (.consAffine hta hwt2)
                simp only [valCells] at hcs
                simp only [envCells] at hvc
                exact ⟨hvt, by omega⟩
    | _, _, _, _, _, _, .caseInr h1Ev h2Ev, ht, hwt => by
        cases ht with
        | caseSum hsp he _ hr =>
            obtain ⟨hwt1, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨hts, hcs⟩ := lfpl_diamond_conservation h1Ev he hwt1
            cases hts with
            | inr htb =>
                obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation h2Ev hr (.consAffine htb hwt2)
                simp only [valCells] at hcs
                simp only [envCells] at hvc
                exact ⟨hvt, by omega⟩
    | _, _, _, _, _, _, .nil, ht, _ => by
        cases ht; exact ⟨.word [], Nat.zero_le _⟩
    | _, _, _, _, _, _, .cons h1Ev h2Ev h3Ev, ht, hwt => by
        cases ht with
        | cons hsp1 hsp2 hd hb htl =>
            obtain ⟨hwt1, hwt23, hle1⟩ := envCells_split hsp1 hwt
            obtain ⟨hwt2, hwt3, hle2⟩ := envCells_split hsp2 hwt23
            obtain ⟨_, hc1⟩ := lfpl_diamond_conservation h1Ev hd hwt1
            obtain ⟨_, _⟩ := lfpl_diamond_conservation h2Ev hb hwt2
            obtain ⟨_, hc3⟩ := lfpl_diamond_conservation h3Ev htl hwt3
            simp only [valCells, List.length_cons] at hc1 hc3 ⊢
            exact ⟨.word _, by omega⟩
    | _, _, _, _, _, _, .matchNil _ h2Ev, ht, hwt => by
        cases ht with
        | matchWord hsp _ hn _ =>
            obtain ⟨_, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation h2Ev hn hwt2
            exact ⟨hvt, Nat.le_trans hvc (by omega)⟩
    | _, _, _, _, _, _, .matchCons h1Ev h2Ev, ht, hwt => by
        cases ht with
        | matchWord hsp he _ hc =>
            obtain ⟨hwt1, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨_, hcw⟩ := lfpl_diamond_conservation h1Ev he hwt1
            obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation h2Ev hc
              (.consAffine .diamond (.consAffine (.bool _) (.consAffine (.word _) hwt2)))
            simp only [valCells, List.length_cons] at hcw
            simp only [envCells, valCells] at hvc
            exact ⟨hvt, by omega⟩
    | _, _, _, _, _, _, .foldWord (v₀ := v₀) hw hn hf, ht, hwt => by
        cases ht with
        | foldWord _ hsp htw htn hts =>
            obtain ⟨hwt1, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨_, hcw⟩ := lfpl_diamond_conservation hw htw hwt1
            obtain ⟨hvn_t, hvn_c⟩ := lfpl_diamond_conservation hn htn hwt2
            obtain ⟨hwt_sc, hsc_z⟩ := envTyped_scalarOnly hwt
            obtain ⟨hvt, hvc⟩ := lfpl_fold_conservation_firstOrder hf hts hwt_sc hsc_z hvn_t
            simp only [valCells] at hcw
            exact ⟨hvt, by omega⟩
        | foldWordHO hmode hA hB _ htn hts =>
            subst hmode
            obtain ⟨hwt_sc, hsc_z⟩ := envTyped_scalarOnly hwt
            obtain ⟨hvn_t, hvn_c⟩ := lfpl_diamond_conservation hn htn hwt_sc
            have hv0_z : valCells v₀ = 0 := by omega
            obtain ⟨hvt, hvc⟩ := lfpl_fold_conservation_higherOrder hf hA hB hts hwt_sc hsc_z hvn_t hv0_z
            exact ⟨hvt, by omega⟩
    | _, _, _, _, _, _, .dupScalar hEv, ht, hwt => by
        cases ht with
        | dupScalar hhf he =>
            obtain ⟨hvt, _⟩ := lfpl_diamond_conservation hEv he hwt
            have hz := valCells_zero_of_isHeapFree hvt hhf
            exact ⟨.pair hvt hvt, by simp only [valCells, hz]; exact Nat.zero_le _⟩
    | _, _, _, _, _, _, .letIn h1Ev h2Ev, ht, hwt => by
        cases ht with
        | letIn hsp he hb =>
            obtain ⟨hwt1, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨hvt1, hvc1⟩ := lfpl_diamond_conservation h1Ev he hwt1
            obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation h2Ev hb (.consAffine hvt1 hwt2)
            simp only [envCells] at hvc
            exact ⟨hvt, by omega⟩
    | _, _, _, _, _, _, .lam _ _ _, ht, hwt => by
        cases ht with
        | lam hcap hb =>
            obtain ⟨hwt_m, hcells_m, hle_m⟩ := envTyped_maskEnv hcap hwt
            exact ⟨.clos hwt_m hb, by simp only [valCells, hcells_m]; exact hle_m⟩
    | _, _, _, _, _, _, .app hfEv haEv hbEv, ht, hwt => by
        cases ht with
        | app hsp hf ha =>
            obtain ⟨hwt1, hwt2, hle⟩ := envCells_split hsp hwt
            obtain ⟨hvft, hvfc⟩ := lfpl_diamond_conservation hfEv hf hwt1
            obtain ⟨hvat, hvac⟩ := lfpl_diamond_conservation haEv ha hwt2
            cases hvft with
            | clos henv_c hbody_c =>
                obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation hbEv hbody_c (.consAffine hvat henv_c)
                simp only [valCells] at hvfc
                simp only [envCells] at hvc
                have hcl := envCells_le_listValCells henv_c
                exact ⟨hvt, by omega⟩

  /-- First-order fold diamond conservation companion lemma to `lfpl_diamond_conservation`. -/
  theorem lfpl_fold_conservation_firstOrder {mode : LFPLMode} :
      ∀ {ρ : List LFPLVal} {Γ : Ctx} {eStep : LFPLTerm} {C : LFPLTy}
        {ws : Word} {v₀ v : LFPLVal} {steps : Nat},
        EvalFold ρ eStep ws v₀ v steps →
        HasLFPLType mode (.affine .diamond :: .affine .bool :: .affine C :: scalarOnly Γ) eStep C →
        EnvTyped mode ρ (scalarOnly Γ) →
        envCells ρ (scalarOnly Γ) = 0 →
        ValTyped mode v₀ C →
        ValTyped mode v C ∧ valCells v ≤ ws.length + valCells v₀
    | _, _, _, _, [], _, _, _, .nil, _, _, _, hv0 =>
        ⟨hv0, by simp only [List.length_nil, Nat.zero_add]; exact Nat.le_refl _⟩
    | _, _, _, _, b :: _, _, _, _, .cons hf hst, hts, hwt_sc, hsc_z, hv0 => by
        obtain ⟨hacc_t, hacc_c⟩ := lfpl_fold_conservation_firstOrder hf hts hwt_sc hsc_z hv0
        have henv : EnvTyped mode (.diamond :: .bool b :: _ :: _)
            (.affine .diamond :: .affine .bool :: .affine _ :: scalarOnly _) :=
          .consAffine .diamond (.consAffine (.bool b) (.consAffine hacc_t hwt_sc))
        obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation hst hts henv
        simp only [envCells, valCells, hsc_z, List.length_cons] at hvc ⊢
        exact ⟨hvt, by omega⟩

  /-- Higher-order fold zero-cell preservation companion lemma to `lfpl_diamond_conservation`. -/
  theorem lfpl_fold_conservation_higherOrder :
      ∀ {ρ : List LFPLVal} {Γ : Ctx} {eStep : LFPLTerm} {A B : LFPLTy}
        {ws : Word} {v₀ v : LFPLVal} {steps : Nat},
        EvalFold ρ eStep ws v₀ v steps →
        IsFirstOrder A = true →
        IsFirstOrder B = true →
        HasLFPLType .higherOrder (.dead :: .affine .bool :: .pureFun A B :: scalarOnly Γ) eStep
          (.lollipop A B) →
        EnvTyped .higherOrder ρ (scalarOnly Γ) →
        envCells ρ (scalarOnly Γ) = 0 →
        ValTyped .higherOrder v₀ (.lollipop A B) →
        valCells v₀ = 0 →
        ValTyped .higherOrder v (.lollipop A B) ∧ valCells v = 0
    | _, _, _, _, _, [], _, _, _, .nil, _, _, _, _, _, hv0, hz0 => ⟨hv0, hz0⟩
    | _, _, _, _, _, b :: _, _, _, _, .cons hf hst, hA, hB, hts, hwt_sc, hsc_z, hv0, hz0 => by
        obtain ⟨hacc_t, hacc_z⟩ :=
          lfpl_fold_conservation_higherOrder hf hA hB hts hwt_sc hsc_z hv0 hz0
        have henv : EnvTyped .higherOrder (.diamond :: .bool b :: _ :: _)
            (.dead :: .affine .bool :: .pureFun _ _ :: scalarOnly _) :=
          .consDead (.consAffine (.bool b) (.consPureFun hA hB hacc_t hacc_z hwt_sc))
        obtain ⟨hvt, hvc⟩ := lfpl_diamond_conservation hst hts henv
        simp only [envCells, valCells, hacc_z, hsc_z] at hvc
        exact ⟨hvt, by omega⟩
end

/-- Exact non-size-increasing corollary for closed `LFPL` word functions `w : Word ⊢ e : Word`:
`|out| ≤ |w|` for EVERY input word `w` (requiring `0` fresh heap allocations beyond `|w|`). -/
theorem lfpl_word_nonSizeIncreasing {mode : LFPLMode} {e : LFPLTerm} {w out : Word} {steps : Nat}
    (ht : HasLFPLType mode [.affine .word] e .word)
    (hev : EvalLFPL [.word w] e (.word out) steps) :
    out.length ≤ w.length := by
  have hwt : EnvTyped mode [.word w] [.affine .word] := .consAffine (.word w) .nil
  have ⟨_, hle⟩ := lfpl_diamond_conservation hev ht hwt
  simpa only [valCells, envCells, Nat.add_zero] using hle

/-- Exact non-size-increasing corollary for closed `LFPL` word-pair functions
`(x, pad) : Word ⊗ Word ⊢ e : Word ⊗ Word`:
`|out| + |rem| ≤ |x| + |pad|`. -/
theorem lfpl_wordPair_nonSizeIncreasing {mode : LFPLMode} {e : LFPLTerm}
    {x pad out rem : Word} {steps : Nat}
    (ht : HasLFPLType mode [.affine (.tensor .word .word)] e (.tensor .word .word))
    (hev : EvalLFPL [.pair (.word x) (.word pad)] e (.pair (.word out) (.word rem)) steps) :
    out.length + rem.length ≤ x.length + pad.length := by
  have hwt : EnvTyped mode [.pair (.word x) (.word pad)] [.affine (.tensor .word .word)] :=
    .consAffine (.pair (.word x) (.word pad)) .nil
  have ⟨_, hle⟩ := lfpl_diamond_conservation hev ht hwt
  simpa only [valCells, envCells, Nat.add_zero] using hle

mutual
  /-- Fuel-bounded computable big-step evaluator corresponding to `EvalLFPL`. -/
  def evalLFPLFuel : Nat → List LFPLVal → LFPLTerm → Option (LFPLVal × Nat)
    | 0, _, _ => none
    | _ + 1, ρ, .var i => (ρ[i]?).map (·, 1)
    | _ + 1, _, .unit => some (.unit, 1)
    | _ + 1, _, .bLit b => some (.bool b, 1)
    | fuel + 1, ρ, .ifB c t f => do
        let (vc, s₁) ← evalLFPLFuel fuel ρ c
        match vc with
        | .bool true =>
            let (vt, s₂) ← evalLFPLFuel fuel ρ t
            pure (vt, 1 + s₁ + s₂)
        | .bool false =>
            let (vf, s₂) ← evalLFPLFuel fuel ρ f
            pure (vf, 1 + s₁ + s₂)
        | _ => none
    | fuel + 1, ρ, .pair e₁ e₂ => do
        let (v₁, s₁) ← evalLFPLFuel fuel ρ e₁
        let (v₂, s₂) ← evalLFPLFuel fuel ρ e₂
        pure (.pair v₁ v₂, 1 + s₁ + s₂)
    | fuel + 1, ρ, .letPair e body => do
        let (vp, s₁) ← evalLFPLFuel fuel ρ e
        match vp with
        | .pair v₁ v₂ =>
            let (v, s₂) ← evalLFPLFuel fuel (v₁ :: v₂ :: ρ) body
            pure (v, 1 + s₁ + s₂)
        | _ => none
    | fuel + 1, ρ, .inl e => do
        let (v, s) ← evalLFPLFuel fuel ρ e
        pure (.inl v, 1 + s)
    | fuel + 1, ρ, .inr e => do
        let (v, s) ← evalLFPLFuel fuel ρ e
        pure (.inr v, 1 + s)
    | fuel + 1, ρ, .caseSum e l r => do
        let (vs, s₁) ← evalLFPLFuel fuel ρ e
        match vs with
        | .inl v₁ =>
            let (v, s₂) ← evalLFPLFuel fuel (v₁ :: ρ) l
            pure (v, 1 + s₁ + s₂)
        | .inr v₂ =>
            let (v, s₂) ← evalLFPLFuel fuel (v₂ :: ρ) r
            pure (v, 1 + s₁ + s₂)
        | _ => none
    | _ + 1, _, .nil => some (.word [], 1)
    | fuel + 1, ρ, .cons d b tl => do
        let (vd, s₁) ← evalLFPLFuel fuel ρ d
        let (vb, s₂) ← evalLFPLFuel fuel ρ b
        let (vt, s₃) ← evalLFPLFuel fuel ρ tl
        match vd, vb, vt with
        | .diamond, .bool bit, .word ws => pure (.word (bit :: ws), 1 + s₁ + s₂ + s₃)
        | _, _, _ => none
    | fuel + 1, ρ, .matchWord e eNil eCons => do
        let (vw, s₁) ← evalLFPLFuel fuel ρ e
        match vw with
        | .word [] =>
            let (v, s₂) ← evalLFPLFuel fuel ρ eNil
            pure (v, 1 + s₁ + s₂)
        | .word (b :: ws) =>
            let (v, s₂) ← evalLFPLFuel fuel (.diamond :: .bool b :: .word ws :: ρ) eCons
            pure (v, 1 + s₁ + s₂)
        | _ => none
    | fuel + 1, ρ, .foldWord w eNil eStep => do
        let (vw, s₁) ← evalLFPLFuel fuel ρ w
        match vw with
        | .word ws =>
            let (v₀, s₂) ← evalLFPLFuel fuel ρ eNil
            let (v, s₃) ← evalFoldFuel fuel ρ eStep ws v₀
            pure (v, 1 + s₁ + s₂ + s₃)
        | _ => none
    | fuel + 1, ρ, .dupScalar e => do
        let (v, s) ← evalLFPLFuel fuel ρ e
        pure (.pair v v, 1 + s)
    | fuel + 1, ρ, .letIn e body => do
        let (v₁, s₁) ← evalLFPLFuel fuel ρ e
        let (v, s₂) ← evalLFPLFuel fuel (v₁ :: ρ) body
        pure (v, 1 + s₁ + s₂)
    | _ + 1, ρ, .lam _ cap body => some (.clos (maskEnv ρ cap) body, 1)
    | fuel + 1, ρ, .app fn arg => do
        let (vf, s₁) ← evalLFPLFuel fuel ρ fn
        let (va, s₂) ← evalLFPLFuel fuel ρ arg
        match vf with
        | .clos env body =>
            let (vr, s₃) ← evalLFPLFuel fuel (va :: env) body
            pure (vr, 1 + s₁ + s₂ + (1 + s₃))
        | _ => none

  /-- Fuel-bounded computable fold helper corresponding to `EvalFold`. -/
  def evalFoldFuel : Nat → List LFPLVal → LFPLTerm → Word → LFPLVal → Option (LFPLVal × Nat)
    | _, _, _, [], v₀ => some (v₀, 0)
    | 0, _, _, _ :: _, _ => none
    | fuel + 1, ρ, eStep, b :: ws, v₀ => do
        let (acc, s₁) ← evalFoldFuel fuel ρ eStep ws v₀
        let (v, s₂) ← evalLFPLFuel fuel (.diamond :: .bool b :: acc :: ρ) eStep
        pure (v, 1 + s₁ + s₂)
end

/-- Soundness of `evalLFPLFuel` and `evalFoldFuel`: every `some (v, s)` return certifies an
exact `EvalLFPL` / `EvalFold` derivation. -/
theorem evalLFPLFuel_sound_both :
    ∀ fuel : Nat,
      (∀ ρ e v s, evalLFPLFuel fuel ρ e = some (v, s) → EvalLFPL ρ e v s) ∧
      (∀ ρ eStep ws v₀ v s, evalFoldFuel fuel ρ eStep ws v₀ = some (v, s) →
        EvalFold ρ eStep ws v₀ v s)
  | 0 => by
      constructor
      · intro _ _ _ _ h
        nomatch h
      · intro _ _ ws _ _ _ h
        cases ws with
        | nil =>
            simp only [evalFoldFuel, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact .nil
        | cons _ _ => nomatch h
  | fuel + 1 => by
      obtain ⟨ihE, ihF⟩ := evalLFPLFuel_sound_both fuel
      refine ⟨fun ρ e v s h => ?_, fun ρ eStep ws v₀ v s h => ?_⟩
      · cases e with
        | var i =>
            simp only [evalLFPLFuel, Option.map_eq_some_iff, Prod.mk.injEq] at h
            rcases h with ⟨v', hg, rfl, rfl⟩
            exact .var hg
        | unit =>
            simp only [evalLFPLFuel, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact .unit
        | bLit b =>
            simp only [evalLFPLFuel, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact .bLit b
        | ifB c t f =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff] at h
            rcases h with ⟨⟨vc, s₁⟩, hc, hrest⟩
            cases vc with
            | bool b =>
                cases b with
                | true =>
                    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                    rcases hrest with ⟨⟨vt, s₂⟩, ht, rfl, rfl⟩
                    exact .ifTrue (ihE _ _ _ _ hc) (ihE _ _ _ _ ht)
                | false =>
                    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                    rcases hrest with ⟨⟨vf, s₂⟩, hf, rfl, rfl⟩
                    exact .ifFalse (ihE _ _ _ _ hc) (ihE _ _ _ _ hf)
            | _ => cases hrest
        | pair e₁ e₂ =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨⟨v₁, s₁⟩, h1, ⟨v₂, s₂⟩, h2, rfl, rfl⟩
            exact .pair (ihE _ _ _ _ h1) (ihE _ _ _ _ h2)
        | letPair e body =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff] at h
            rcases h with ⟨⟨vp, s₁⟩, h1, hrest⟩
            cases vp with
            | pair v₁ v₂ =>
                simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                rcases hrest with ⟨⟨vr, s₂⟩, h2, rfl, rfl⟩
                exact .letPair (ihE _ _ _ _ h1) (ihE _ _ _ _ h2)
            | _ => cases hrest
        | inl e =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨⟨v₁, s₁⟩, h1, rfl, rfl⟩
            exact .inl (ihE _ _ _ _ h1)
        | inr e =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨⟨v₁, s₁⟩, h1, rfl, rfl⟩
            exact .inr (ihE _ _ _ _ h1)
        | caseSum e l r =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff] at h
            rcases h with ⟨⟨vs, s₁⟩, h1, hrest⟩
            cases vs with
            | inl v₁ =>
                simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                rcases hrest with ⟨⟨vr, s₂⟩, h2, rfl, rfl⟩
                exact .caseInl (ihE _ _ _ _ h1) (ihE _ _ _ _ h2)
            | inr v₂ =>
                simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                rcases hrest with ⟨⟨vr, s₂⟩, h2, rfl, rfl⟩
                exact .caseInr (ihE _ _ _ _ h1) (ihE _ _ _ _ h2)
            | _ => cases hrest
        | nil =>
            simp only [evalLFPLFuel, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact .nil
        | cons d b tl =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff] at h
            rcases h with ⟨⟨vd, s₁⟩, h1, ⟨vb, s₂⟩, h2, ⟨vt, s₃⟩, h3, hrest⟩
            cases vd with
            | diamond =>
                cases vb with
                | bool bit =>
                    cases vt with
                    | word ws =>
                        simp only [pure, Option.some.injEq, Prod.mk.injEq] at hrest
                        rcases hrest with ⟨rfl, rfl⟩
                        exact .cons (ihE _ _ _ _ h1) (ihE _ _ _ _ h2) (ihE _ _ _ _ h3)
                    | _ => cases hrest
                | _ => cases hrest
            | _ => cases hrest
        | matchWord e eNil eCons =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff] at h
            rcases h with ⟨⟨vw, s₁⟩, h1, hrest⟩
            cases vw with
            | word ws =>
                cases ws with
                | nil =>
                    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                    rcases hrest with ⟨⟨vr, s₂⟩, h2, rfl, rfl⟩
                    exact .matchNil (ihE _ _ _ _ h1) (ihE _ _ _ _ h2)
                | cons b bs =>
                    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                    rcases hrest with ⟨⟨vr, s₂⟩, h2, rfl, rfl⟩
                    exact .matchCons (ihE _ _ _ _ h1) (ihE _ _ _ _ h2)
            | _ => cases hrest
        | foldWord w eNil eStep =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff] at h
            rcases h with ⟨⟨vw, s₁⟩, h1, hrest⟩
            cases vw with
            | word ws =>
                simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                rcases hrest with ⟨⟨v₀, s₂⟩, h2, ⟨vr, s₃⟩, h3, rfl, rfl⟩
                exact .foldWord (ihE _ _ _ _ h1) (ihE _ _ _ _ h2) (ihF _ _ _ _ _ _ h3)
            | _ => cases hrest
        | dupScalar e =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨⟨v₁, s₁⟩, h1, rfl, rfl⟩
            exact .dupScalar (ihE _ _ _ _ h1)
        | letIn e body =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨⟨v₁, s₁⟩, h1, ⟨vr, s₂⟩, h2, rfl, rfl⟩
            exact .letIn (ihE _ _ _ _ h1) (ihE _ _ _ _ h2)
        | lam A cap body =>
            simp only [evalLFPLFuel, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact .lam A cap body
        | app fn arg =>
            simp only [evalLFPLFuel, bind, Option.bind_eq_some_iff] at h
            rcases h with ⟨⟨vf, s₁⟩, h1, ⟨va, s₂⟩, h2, hrest⟩
            cases vf with
            | clos env body =>
                simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hrest
                rcases hrest with ⟨⟨vr, s₃⟩, h3, rfl, rfl⟩
                exact .app (ihE _ _ _ _ h1) (ihE _ _ _ _ h2) (ihE _ _ _ _ h3)
            | _ => cases hrest
      · cases ws with
        | nil =>
            simp only [evalFoldFuel, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact .nil
        | cons b bs =>
            simp only [evalFoldFuel, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
              Prod.mk.injEq] at h
            rcases h with ⟨⟨acc, s₁⟩, h1, ⟨vr, s₂⟩, h2, rfl, rfl⟩
            exact .cons (ihF _ _ _ _ _ _ h1) (ihE _ _ _ _ h2)

/-! ## Section 4: Constructive Zero-Allocation `LFPL₁` Examples -/

/-- Zero-allocation word identity in `LFPL₁`: reconstructs every cons cell in place using its
own recycled `♢`. -/
def idWordLFPL : LFPLTerm :=
  .foldWord (.var 0) .nil (.cons (.var 0) (.var 1) (.var 2))

/-- Typing certification of `idWordLFPL : Word ⊢ Word` in `LFPL₁`. -/
theorem hasLFPLType_idWordLFPL :
    HasLFPLType .firstOrder [.affine .word] idWordLFPL .word := by
  refine .foldWord rfl (ctxSplit_self_left _) (.varAffine rfl) .nil ?_
  refine .cons (.cons (.left _) (.cons (.right _) (.cons (.right _) (.cons .dead .nil))))
    (.cons .dead (.cons (.left _) (.cons (.right _) (.cons .dead .nil))))
    (.varAffine rfl) (.varAffine rfl) (.varAffine rfl)

/-- Exact evaluation of `idWordLFPL` on any binary word `w`: returns `w` verbatim in
`3 + 5 * w.length` steps. -/
theorem evalLFPL_idWordLFPL (w : Word) :
    EvalLFPL [.word w] idWordLFPL (.word w) (3 + 5 * w.length) := by
  have hfold : ∀ ws : Word,
      EvalFold [.word w] (.cons (.var 0) (.var 1) (.var 2)) ws (.word []) (.word ws)
        (5 * ws.length) := by
    intro ws
    induction ws with
    | nil => exact .nil
    | cons b bs ih =>
        have hst : EvalLFPL [.diamond, .bool b, .word bs, .word w]
            (.cons (.var 0) (.var 1) (.var 2)) (.word (b :: bs)) 4 :=
          .cons (.var (i := 0) rfl) (.var (i := 1) rfl) (.var (i := 2) rfl)
        have h := EvalFold.cons ih hst
        rwa [show 1 + 5 * bs.length + 4 = 5 * (b :: bs).length by simp; omega] at h
  have h := EvalLFPL.foldWord (.var (i := 0) rfl) .nil (hfold w)
  rwa [show 1 + 1 + 1 + 5 * w.length = 3 + 5 * w.length by omega] at h

/-- Zero-allocation bitwise negation in `LFPL₁`: flips every bit of `w` in place using the
recycled `♢` from each cons cell. -/
def notWordLFPL : LFPLTerm :=
  .foldWord (.var 0) .nil
    (.cons (.var 0) (.ifB (.var 1) (.bLit false) (.bLit true)) (.var 2))

/-- Typing certification of `notWordLFPL : Word ⊢ Word` in `LFPL₁`. -/
theorem hasLFPLType_notWordLFPL :
    HasLFPLType .firstOrder [.affine .word] notWordLFPL .word := by
  refine .foldWord rfl (ctxSplit_self_left _) (.varAffine rfl) .nil ?_
  refine .cons (.cons (.left _) (.cons (.right _) (.cons (.right _) (.cons .dead .nil))))
    (.cons .dead (.cons (.left _) (.cons (.right _) (.cons .dead .nil))))
    (.varAffine rfl)
    (.ifB (ctxSplit_self_left _) (.varAffine rfl) (.bLit false) (.bLit true))
    (.varAffine rfl)

/-- Exact evaluation of `notWordLFPL` on any word `w`: returns `w.map (! ·)`. -/
theorem evalLFPL_notWordLFPL (w : Word) :
    EvalLFPL [.word w] notWordLFPL (.word (w.map (! ·))) (3 + 7 * w.length) := by
  have hfold : ∀ ws : Word,
      EvalFold [.word w] (.cons (.var 0) (.ifB (.var 1) (.bLit false) (.bLit true)) (.var 2))
        ws (.word []) (.word (ws.map (! ·))) (7 * ws.length) := by
    intro ws
    induction ws with
    | nil => exact .nil
    | cons b bs ih =>
        have hbit : EvalLFPL [.diamond, .bool b, .word (bs.map (! ·)), .word w]
            (.ifB (.var 1) (.bLit false) (.bLit true)) (.bool (!b)) 3 := by
          cases b with
          | false => exact .ifFalse (.var (i := 1) rfl) (.bLit true)
          | true => exact .ifTrue (.var (i := 1) rfl) (.bLit false)
        have hst : EvalLFPL [.diamond, .bool b, .word (bs.map (! ·)), .word w]
            (.cons (.var 0) (.ifB (.var 1) (.bLit false) (.bLit true)) (.var 2))
            (.word ((!b) :: bs.map (! ·))) 6 :=
          .cons (.var (i := 0) rfl) hbit (.var (i := 2) rfl)
        have h := EvalFold.cons ih hst
        rwa [show 1 + 7 * bs.length + 6 = 7 * (b :: bs).length by simp; omega] at h
  have h := EvalLFPL.foldWord (.var (i := 0) rfl) .nil (hfold w)
  rwa [show 1 + 1 + 1 + 7 * w.length = 3 + 7 * w.length by omega] at h

/-- Zero-allocation word concatenation `appendWordLFPL : Word ⊗ Word ⊢ Word` in `LFPL₁`:
folds over the first word `x` starting from the second word `y` using `x`'s recycled `♢` cells. -/
def appendWordLFPL : LFPLTerm :=
  .letPair (.var 0)
    (.foldWord (.var 0) (.var 1) (.cons (.var 0) (.var 1) (.var 2)))

/-- Typing certification of `appendWordLFPL : Word ⊗ Word ⊢ Word` in `LFPL₁`. -/
theorem hasLFPLType_appendWordLFPL :
    HasLFPLType .firstOrder [.affine (.tensor .word .word)] appendWordLFPL .word := by
  refine .letPair (ctxSplit_self_left _) (.varAffine rfl) ?_
  refine .foldWord rfl
    (.cons (.left _) (.cons (.right _) (.cons .dead .nil)))
    (.varAffine rfl) (.varAffine rfl) ?_
  refine .cons
    (.cons (.left _) (.cons (.right _) (.cons (.right _) (.cons .dead (.cons .dead (.cons .dead .nil))))))
    (.cons .dead (.cons (.left _) (.cons (.right _) (.cons .dead (.cons .dead (.cons .dead .nil))))))
    (.varAffine rfl) (.varAffine rfl) (.varAffine rfl)

/-- Exact evaluation of `appendWordLFPL` on `(x, y)`: returns `x ++ y` with zero extra allocations. -/
theorem evalLFPL_appendWordLFPL (x y : Word) :
    EvalLFPL [.pair (.word x) (.word y)] appendWordLFPL (.word (x ++ y)) (5 + 5 * x.length) := by
  have hfold : ∀ ws : Word,
      EvalFold [.word x, .word y, .pair (.word x) (.word y)]
        (.cons (.var 0) (.var 1) (.var 2)) ws (.word y) (.word (ws ++ y)) (5 * ws.length) := by
    intro ws
    induction ws with
    | nil => exact .nil
    | cons b bs ih =>
        have hst : EvalLFPL [.diamond, .bool b, .word (bs ++ y), .word x, .word y, .pair (.word x) (.word y)]
            (.cons (.var 0) (.var 1) (.var 2)) (.word (b :: (bs ++ y))) 4 :=
          .cons (.var (i := 0) rfl) (.var (i := 1) rfl) (.var (i := 2) rfl)
        have h := EvalFold.cons ih hst
        rwa [show 1 + 5 * bs.length + 4 = 5 * (b :: bs).length by simp; omega] at h
  have hbody := EvalLFPL.foldWord (.var (i := 0) rfl) (.var (i := 1) rfl) (hfold x)
  have h := EvalLFPL.letPair (.var (i := 0) rfl) hbody
  rwa [show 1 + 1 + (1 + 1 + 1 + 5 * x.length) = 5 + 5 * x.length by omega] at h

/-! ## Section 5: Direct Diamond-Conserving `BinaryMachine → LFPL₁` Simulator -/

section DirectMachineSimulation

/-- `LFPL` representation of `BinaryMachine.Symbol` (`none` = `inl ()`, `some b` = `inr b`). -/
abbrev SymTy : LFPLTy := .sum .unit .bool

/-- Finite control-state sum type representing states `{0, ..., n}` inside `LFPL₁`. -/
def StateTy : Nat → LFPLTy
  | 0 => .unit
  | n + 1 => .sum .unit (StateTy n)

/-- Every `StateTy n` is heap-free (carries zero diamonds). -/
theorem isHeapFree_stateTy : ∀ n : Nat, IsHeapFree (StateTy n) = true
  | 0 => rfl
  | n + 1 => by simp only [StateTy, IsHeapFree, isHeapFree_stateTy n, Bool.and_self]

/-- Every `StateTy n` is first-order. -/
theorem isFirstOrder_stateTy (n : Nat) : IsFirstOrder (StateTy n) = true :=
  isHeapFree_imp_isFirstOrder (isHeapFree_stateTy n)

/-- `LFPL₁` machine-configuration type `((q, head), ((leftW, rightW), pool))`. -/
abbrev CfgTy (n : Nat) : LFPLTy :=
  .tensor (.tensor (StateTy n) SymTy) (.tensor (.tensor .word .word) .word)

/-- Every `CfgTy n` is first-order (admitted as a `foldWord` accumulator in `LFPL₁`). -/
theorem isFirstOrder_cfgTy (n : Nat) : IsFirstOrder (CfgTy n) = true := by
  simp only [IsFirstOrder, isFirstOrder_stateTy n, Bool.and_self]

/-- Encode a `BinaryMachine.Symbol` as an `LFPLVal` of type `SymTy`. -/
def symToLFPL : BinaryMachine.Symbol → LFPLVal
  | none => .inl .unit
  | some b => .inr (.bool b)

/-- Encode state index `q` as a value of `StateTy n` (clamped to `n` for out-of-range indices). -/
def natToStateVal : Nat → Nat → LFPLVal
  | 0, _ => .unit
  | _ + 1, 0 => .inl .unit
  | n + 1, q + 1 => .inr (natToStateVal n q)

/-- Closed `LFPLTerm` literal evaluating to `natToStateVal n q`. -/
def natToStateTerm : Nat → Nat → LFPLTerm
  | 0, _ => .unit
  | _ + 1, 0 => .inl .unit
  | n + 1, q + 1 => .inr (natToStateTerm n q)

private theorem hasLFPLType_natToStateTerm (n q : Nat) (Γ : Ctx) :
    HasLFPLType .firstOrder Γ (natToStateTerm n q) (StateTy n) := by
  induction n generalizing q with
  | zero => exact .unit
  | succ n ih =>
      cases q with
      | zero => exact .inl .unit
      | succ q' => exact .inr (ih q')

private theorem evalLFPL_natToStateTerm (n q : Nat) (ρ : List LFPLVal) :
    ∃ s, EvalLFPL ρ (natToStateTerm n q) (natToStateVal n q) s := by
  induction n generalizing q with
  | zero => exact ⟨1, .unit⟩
  | succ n ih =>
      cases q with
      | zero => exact ⟨2, .inl .unit⟩
      | succ q' =>
          obtain ⟨s, hs⟩ := ih q'
          exact ⟨1 + s, .inr hs⟩

/-- Two-bit prefix-free half-tape encoding: `none ↦ [false, false]`, `some b ↦ [true, b]`. -/
def encHalf2 : List BinaryMachine.Symbol → Word
  | [] => []
  | none :: rest => false :: false :: encHalf2 rest
  | some b :: rest => true :: b :: encHalf2 rest

/-- Exact bit-length of `encHalf2 xs` is `2 * xs.length`. -/
theorem encHalf2_length : ∀ xs : List BinaryMachine.Symbol, (encHalf2 xs).length = 2 * xs.length
  | [] => rfl
  | none :: rest => by
      simp only [encHalf2, List.length_cons, encHalf2_length rest]; omega
  | some _ :: rest => by
      simp only [encHalf2, List.length_cons, encHalf2_length rest]; omega

private theorem ctxSplit_dead_all : ∀ Γ : Ctx, CtxSplit (deadCtx Γ) (deadCtx Γ) (deadCtx Γ)
  | [] => .nil
  | _ :: Γ => .cons .dead (ctxSplit_dead_all Γ)

private theorem ctxSplit_drop_all : ∀ Γ : Ctx, CtxSplit Γ (deadCtx Γ) (deadCtx Γ)
  | [] => .nil
  | .dead :: Γ => .cons .dead (ctxSplit_drop_all Γ)
  | .affine A :: Γ => .cons (.drop A) (ctxSplit_drop_all Γ)
  | .pureFun A B :: Γ => .cons (.pureDrop A B) (ctxSplit_drop_all Γ)

/-- Diamond-conserving word reclamation: folds `w` (`var wIdx`) into `acc` (`var accIdx`),
recycling every cell of `w` onto `acc`. -/
def reclaimWordLFPL (wIdx accIdx : Nat) : LFPLTerm :=
  .foldWord (.var wIdx) (.var accIdx) (.cons (.var 0) (.bLit true) (.var 2))

private theorem hasLFPLType_reclaimWord {Γ Γ₁ Γ₂ : Ctx} {wIdx accIdx : Nat}
    (hsp : CtxSplit Γ Γ₁ Γ₂)
    (hw : Γ₁[wIdx]? = some (.affine .word))
    (ha : Γ₂[accIdx]? = some (.affine .word)) :
    HasLFPLType .firstOrder Γ (reclaimWordLFPL wIdx accIdx) .word := by
  refine .foldWord rfl hsp (.varAffine hw) (.varAffine ha) ?_
  let dS := deadCtx (scalarOnly Γ)
  have hsp1 : CtxSplit (.affine .diamond :: .affine .bool :: .affine .word :: scalarOnly Γ)
      (.affine .diamond :: .dead :: .dead :: dS)
      (.dead :: .dead :: .affine .word :: dS) :=
    .cons (.left .diamond) (.cons (.drop .bool) (.cons (.right .word)
      (ctxSplit_drop_all (scalarOnly Γ))))
  have hsp2 : CtxSplit (.dead :: .dead :: .affine .word :: dS)
      (.dead :: .dead :: .dead :: dS)
      (.dead :: .dead :: .affine .word :: dS) :=
    .cons .dead (.cons .dead (.cons (.right .word) (ctxSplit_dead_all (scalarOnly Γ))))
  exact .cons hsp1 hsp2 (.varAffine rfl) (.bLit true) (.varAffine rfl)

private theorem evalLFPL_reclaimWord {ρ : List LFPLVal} {wIdx accIdx : Nat} {w acc : Word}
    (hw : ρ[wIdx]? = some (.word w)) (ha : ρ[accIdx]? = some (.word acc)) :
    ∃ s, EvalLFPL ρ (reclaimWordLFPL wIdx accIdx) (.word (List.replicate w.length true ++ acc)) s := by
  have hfold : ∀ ws : Word, ∃ s,
      EvalFold ρ (.cons (.var 0) (.bLit true) (.var 2)) ws (.word acc)
        (.word (List.replicate ws.length true ++ acc)) s := by
    intro ws; induction ws with
    | nil => exact ⟨0, .nil⟩
    | cons _ bs ih =>
        obtain ⟨s1, hf⟩ := ih
        refine ⟨1 + s1 + 4, .cons hf ?_⟩
        simpa only [List.length_cons, List.replicate_succ, List.cons_append] using
          EvalLFPL.cons (.var rfl) (.bLit true) (.var rfl)
  obtain ⟨sf, hsf⟩ := hfold w
  exact ⟨1 + 1 + 1 + sf, .foldWord (.var hw) (.var ha) hsf⟩

private abbrev SplitTy : LFPLTy := .tensor (.tensor .bool .bool) (.tensor .word .word)

private def splitStepLFPL : LFPLTerm :=
  .letPair (.var 2) <|
  .letPair (.var 0) <|
  .letPair (.var 3) <|
  .ifB (.var 2)
    (.ifB (.var 3)
      (.pair (.pair (.bLit false) (.bLit false))
        (.pair (.cons (.var 6) (.bLit true) (.var 0)) (.var 1)))
      (.pair (.pair (.bLit true) (.bLit true))
        (.pair (.var 0) (.cons (.var 6) (.bLit true) (.var 1)))))
    (.ifB (.var 3)
      (.pair (.pair (.bLit true) (.bLit false))
        (.pair (.var 0) (.cons (.var 6) (.bLit true) (.var 1))))
      (.pair (.pair (.bLit false) (.bLit true))
        (.pair (.var 0) (.cons (.var 6) (.bLit true) (.var 1)))))

/-- First-order `LFPL₁` gadget splitting `pad` (`var 0`) into `(fuel, pool)` with
`fuel.length = pad.length / 4` and `fuel.length + pool.length = pad.length`. -/
def splitQuarterLFPL : LFPLTerm :=
  .letPair (.foldWord (.var 0) (.pair (.pair (.bLit false) (.bLit false)) (.pair .nil .nil))
    splitStepLFPL) (.var 1)

private theorem hasLFPLType_splitQuarterLFPL (Γ : Ctx) :
    HasLFPLType .firstOrder (.affine .word :: deadCtx Γ) splitQuarterLFPL (.tensor .word .word) := by
  have hd : ∀ (s₁ s₂ : Ctx), s₁.length = s₂.length → CtxSplit (deadCtx s₁) (deadCtx s₁) (deadCtx s₁) :=
    fun s₁ _ _ => ctxSplit_dead_all s₁
  have hstep : HasLFPLType .firstOrder
      (.affine .diamond :: .affine .bool :: .affine SplitTy :: scalarOnly (.affine .word :: deadCtx Γ))
      splitStepLFPL SplitTy := by
    let tail := scalarOnly (.affine .word :: deadCtx Γ)
    have ht_drop : CtxSplit tail (deadCtx tail) (deadCtx tail) := ctxSplit_drop_all tail
    let dT := deadCtx tail
    have hdT : CtxSplit dT dT dT := ctxSplit_dead_all tail
    -- Helper for building the pair branch putting diamond into `fl` (var 0) or `pl` (var 1)
    have hfl (p1 p2 : Bool) : HasLFPLType .firstOrder
        (.affine .word :: .affine .word :: .dead :: .dead :: .dead :: .dead :: .affine .diamond ::
          .dead :: .dead :: dT)
        (.pair (.pair (.bLit p1) (.bLit p2))
          (.pair (.cons (.var 6) (.bLit true) (.var 0)) (.var 1))) SplitTy := by
      refine .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead hdT))))))))) (.bLit p1) (.bLit p2)) ?_
      refine .pair (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons (.left .diamond) (.cons .dead (.cons .dead hdT)))))))))
        ?_ (.varAffine rfl)
      refine .cons (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons (.left .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hdT)))))))))
        (.varAffine rfl) (.bLit true) (.varAffine rfl)
    have hpl (p1 p2 : Bool) : HasLFPLType .firstOrder
        (.affine .word :: .affine .word :: .dead :: .dead :: .dead :: .dead :: .affine .diamond ::
          .dead :: .dead :: dT)
        (.pair (.pair (.bLit p1) (.bLit p2))
          (.pair (.var 0) (.cons (.var 6) (.bLit true) (.var 1)))) SplitTy := by
      refine .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead hdT))))))))) (.bLit p1) (.bLit p2)) ?_
      refine .pair (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.varAffine rfl) ?_
      refine .cons (.cons .dead (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons (.left .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.cons .dead (.cons (.right .word) (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hdT)))))))))
        (.varAffine rfl) (.bLit true) (.varAffine rfl)
    refine .letPair (.cons (.right .diamond) (.cons (.drop .bool) (.cons (.left SplitTy) ht_drop)))
      (.varAffine rfl) ?_
    refine .letPair (.cons (.left (.tensor .bool .bool)) (.cons (.right (.tensor .word .word))
      (.cons (.right .diamond) (.cons .dead (.cons .dead hdT))))) (.varAffine rfl) ?_
    refine .letPair (.cons (.right .bool) (.cons (.right .bool) (.cons .dead
      (.cons (.left (.tensor .word .word)) (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))
      (.varAffine rfl) ?_
    refine .ifB (.cons (.right .word) (.cons (.right .word) (.cons (.left .bool) (.cons (.right .bool)
      (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
      (.varAffine rfl) ?_ ?_
    · exact .ifB (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.left .bool)
        (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.varAffine rfl) (hfl false false) (hpl true true)
    · exact .ifB (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.left .bool)
        (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.varAffine rfl) (hpl true false) (hpl false true)
  have hfold : HasLFPLType .firstOrder (.affine .word :: deadCtx Γ)
      (.foldWord (.var 0) (.pair (.pair (.bLit false) (.bLit false)) (.pair .nil .nil)) splitStepLFPL)
      SplitTy :=
    .foldWord rfl (.cons (.left .word) (ctxSplit_dead_all Γ)) (.varAffine rfl)
      (.pair (.cons .dead (ctxSplit_dead_all Γ))
        (.pair (.cons .dead (ctxSplit_dead_all Γ)) (.bLit false) (.bLit false))
        (.pair (.cons .dead (ctxSplit_dead_all Γ)) .nil .nil))
      hstep
  exact .letPair (.cons (.left .word) (ctxSplit_dead_all Γ)) hfold (.varAffine rfl)

private theorem evalLFPL_splitQuarterLFPL (pad : Word) (ρ : List LFPLVal) :
    ∃ fuel pool s,
      EvalLFPL (.word pad :: ρ) splitQuarterLFPL (.pair (.word fuel) (.word pool)) s ∧
      fuel.length = pad.length / 4 ∧
      pool.length = pad.length - pad.length / 4 := by
  have hfold : ∀ ws : Word, ∃ fuel pool s,
      EvalFold (.word pad :: ρ) splitStepLFPL ws
        (.pair (.pair (.bool false) (.bool false)) (.pair (.word []) (.word [])))
        (.pair (.pair (.bool (decide (2 ≤ ws.length % 4))) (.bool (decide (ws.length % 4 % 2 = 1))))
          (.pair (.word fuel) (.word pool))) s ∧
      fuel.length = ws.length / 4 ∧ pool.length = ws.length - ws.length / 4 := by
    intro ws; induction ws with
    | nil => exact ⟨[], [], 0, .nil, rfl, rfl⟩
    | cons b bs ih =>
        obtain ⟨fl, pl, sf, hsf, hfl, hpl⟩ := ih
        have hrem : bs.length % 4 = 0 ∨ bs.length % 4 = 1 ∨ bs.length % 4 = 2 ∨ bs.length % 4 = 3 := by
          omega
        rcases hrem with h0 | h1 | h2 | h3
        · have hb1 : decide (2 ≤ bs.length % 4) = false := by simp [h0]
          have hb0 : decide (bs.length % 4 % 2 = 1) = false := by simp [h0]
          have hn1 : decide (2 ≤ (b :: bs).length % 4) = false := by simp [List.length_cons]; omega
          have hn0 : decide ((b :: bs).length % 4 % 2 = 1) = true := by simp [List.length_cons]; omega
          rw [hb1, hb0] at hsf; rw [hn1, hn0]
          exact ⟨fl, true :: pl, _, .cons hsf
            (.letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
              (.ifFalse (.var rfl) (.ifFalse (.var rfl)
                (.pair (.pair (.bLit false) (.bLit true))
                  (.pair (.var rfl) (.cons (.var rfl) (.bLit true) (.var rfl))))))))),
            by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
        · have hb1 : decide (2 ≤ bs.length % 4) = false := by simp [h1]
          have hb0 : decide (bs.length % 4 % 2 = 1) = true := by simp [h1]
          have hn1 : decide (2 ≤ (b :: bs).length % 4) = true := by simp [List.length_cons]; omega
          have hn0 : decide ((b :: bs).length % 4 % 2 = 1) = false := by simp [List.length_cons]; omega
          rw [hb1, hb0] at hsf; rw [hn1, hn0]
          exact ⟨fl, true :: pl, _, .cons hsf
            (.letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
              (.ifFalse (.var rfl) (.ifTrue (.var rfl)
                (.pair (.pair (.bLit true) (.bLit false))
                  (.pair (.var rfl) (.cons (.var rfl) (.bLit true) (.var rfl))))))))),
            by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
        · have hb1 : decide (2 ≤ bs.length % 4) = true := by simp [h2]
          have hb0 : decide (bs.length % 4 % 2 = 1) = false := by simp [h2]
          have hn1 : decide (2 ≤ (b :: bs).length % 4) = true := by simp [List.length_cons]; omega
          have hn0 : decide ((b :: bs).length % 4 % 2 = 1) = true := by simp [List.length_cons]; omega
          rw [hb1, hb0] at hsf; rw [hn1, hn0]
          exact ⟨fl, true :: pl, _, .cons hsf
            (.letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
              (.ifTrue (.var rfl) (.ifFalse (.var rfl)
                (.pair (.pair (.bLit true) (.bLit true))
                  (.pair (.var rfl) (.cons (.var rfl) (.bLit true) (.var rfl))))))))),
            by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
        · have hb1 : decide (2 ≤ bs.length % 4) = true := by simp [h3]
          have hb0 : decide (bs.length % 4 % 2 = 1) = true := by simp [h3]
          have hn1 : decide (2 ≤ (b :: bs).length % 4) = false := by simp [List.length_cons]; omega
          have hn0 : decide ((b :: bs).length % 4 % 2 = 1) = false := by simp [List.length_cons]; omega
          rw [hb1, hb0] at hsf; rw [hn1, hn0]
          exact ⟨true :: fl, pl, _, .cons hsf
            (.letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
              (.ifTrue (.var rfl) (.ifTrue (.var rfl)
                (.pair (.pair (.bLit false) (.bLit false))
                  (.pair (.cons (.var rfl) (.bLit true) (.var rfl)) (.var rfl)))))))),
            by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
  obtain ⟨fl, pl, sf, hsf, hfl, hpl⟩ := hfold pad
  refine ⟨fl, pl, _, .letPair (.foldWord (.var rfl)
    (.pair (.pair (.bLit false) (.bLit false)) (.pair .nil .nil)) hsf) (.var rfl), hfl, hpl⟩

/-- Push one 2-bit symbol (`var 0 : SymTy`) onto `half` (`var 1 : Word`) consuming 2 diamonds from
`pool` (`var 2 : Word`), returning `(half', pool')`. -/
def pushSym2LFPL : LFPLTerm :=
  .matchWord (.var 2)
    (.pair (.var 1) .nil)
    (.matchWord (.var 2)
      (.pair (.var 4) (.cons (.var 0) (.bLit true) .nil))
      (.caseSum (.var 6)
        (.pair (.cons (.var 4) (.bLit false) (.cons (.var 1) (.bLit false) (.var 8))) (.var 3))
        (.pair (.cons (.var 4) (.bLit true) (.cons (.var 1) (.var 0) (.var 8))) (.var 3))))

private theorem hasLFPLType_pushSym2LFPL (Γ : Ctx) :
    HasLFPLType .firstOrder (.affine SymTy :: .affine .word :: .affine .word :: deadCtx Γ)
      pushSym2LFPL (.tensor .word .word) := by
  have hd := ctxSplit_dead_all Γ
  refine .matchWord (.cons (.right SymTy) (.cons (.right .word) (.cons (.left .word) hd)))
    (.varAffine rfl)
    (.pair (.cons (.drop SymTy) (.cons (.left .word) (.cons .dead hd))) (.varAffine rfl) .nil) ?_
  refine .matchWord (.cons (.right .diamond) (.cons (.drop .bool) (.cons (.left .word)
    (.cons (.right SymTy) (.cons (.right .word) (.cons .dead hd))))))
    (.varAffine rfl) ?_ ?_
  · refine .pair (.cons (.right .diamond) (.cons .dead (.cons .dead
      (.cons (.drop SymTy) (.cons (.left .word) (.cons .dead hd))))))
      (.varAffine rfl) ?_
    exact .cons (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))
      (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))
      (.varAffine rfl) (.bLit true) .nil
  · refine .caseSum (.cons (.right .diamond) (.cons (.drop .bool) (.cons (.right .word)
      (.cons (.right .diamond) (.cons .dead (.cons .dead
        (.cons (.left SymTy) (.cons (.right .word) (.cons .dead hd)))))))))
      (.varAffine rfl) ?_ ?_
    · refine .pair (.cons (.drop .unit) (.cons (.left .diamond) (.cons .dead (.cons (.right .word)
        (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.left .word) (.cons .dead hd))))))))))
        ?_ (.varAffine rfl)
      refine .cons (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead
        (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
        (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
        (.varAffine rfl) (.bLit false) ?_
      exact .cons (.cons .dead (.cons (.left .diamond) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
        (.varAffine rfl) (.bLit false) (.varAffine rfl)
    · refine .pair (.cons (.left .bool) (.cons (.left .diamond) (.cons .dead (.cons (.right .word)
        (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.left .word) (.cons .dead hd))))))))))
        ?_ (.varAffine rfl)
      refine .cons (.cons (.right .bool) (.cons (.right .diamond) (.cons .dead (.cons .dead
        (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
        (.cons (.right .bool) (.cons (.right .diamond) (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
        (.varAffine rfl) (.bLit true) ?_
      exact .cons (.cons (.right .bool) (.cons (.left .diamond) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
        (.cons (.left .bool) (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
        (.varAffine rfl) (.varAffine rfl) (.varAffine rfl)

private theorem evalLFPL_pushSym2LFPL (sym : BinaryMachine.Symbol) (xs : List BinaryMachine.Symbol)
    (b₁ b₂ : Bool) (pl : Word) (ρ : List LFPLVal) :
    ∃ s, EvalLFPL (symToLFPL sym :: .word (encHalf2 xs) :: .word (b₁ :: b₂ :: pl) :: ρ)
      pushSym2LFPL (.pair (.word (encHalf2 (sym :: xs))) (.word pl)) s := by
  cases sym with
  | none =>
      refine ⟨_, .matchCons (.var rfl) (.matchCons (.var rfl) (.caseInl (.var rfl)
        (.pair (.cons (.var rfl) (.bLit false) (.cons (.var rfl) (.bLit false) (.var rfl)))
          (.var rfl))))⟩
  | some b =>
      refine ⟨_, .matchCons (.var rfl) (.matchCons (.var rfl) (.caseInr (.var rfl)
        (.pair (.cons (.var rfl) (.bLit true) (.cons (.var rfl) (.var rfl) (.var rfl)))
          (.var rfl))))⟩

/-- Pop one 2-bit symbol from `half` (`var 0 : Word`), returning `(sym, (half', pool'))` and
recycling 2 diamonds into `pool` (`var 1 : Word`) whenever `half` is non-empty. -/
def popSym2LFPL : LFPLTerm :=
  .matchWord (.var 0)
    (.pair (.inl .unit) (.pair .nil (.var 1)))
    (.matchWord (.var 2)
      (.pair (.inl .unit) (.pair .nil (.cons (.var 0) (.bLit true) (.var 4))))
      (.pair (.ifB (.var 4) (.inr (.var 1)) (.inl .unit))
        (.pair (.var 2) (.cons (.var 3) (.bLit true) (.cons (.var 0) (.bLit true) (.var 7))))))

private theorem hasLFPLType_popSym2LFPL (Γ : Ctx) :
    HasLFPLType .firstOrder (.affine .word :: .affine .word :: deadCtx Γ)
      popSym2LFPL (.tensor SymTy (.tensor .word .word)) := by
  have hd := ctxSplit_dead_all Γ
  refine .matchWord (.cons (.left .word) (.cons (.right .word) hd)) (.varAffine rfl)
    (.pair (.cons .dead (.cons (.right .word) hd)) (.inl .unit)
      (.pair (.cons .dead (.cons (.right .word) hd)) .nil (.varAffine rfl))) ?_
  refine .matchWord (.cons (.right .diamond) (.cons (.right .bool) (.cons (.left .word)
    (.cons .dead (.cons (.right .word) hd))))) (.varAffine rfl) ?_ ?_
  · refine .pair (.cons (.right .diamond) (.cons (.drop .bool) (.cons .dead
      (.cons .dead (.cons (.right .word) hd))))) (.inl .unit) ?_
    refine .pair (.cons (.right .diamond) (.cons .dead (.cons .dead
      (.cons .dead (.cons (.right .word) hd))))) .nil ?_
    exact .cons (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd)))))
      (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd)))))
      (.varAffine rfl) (.bLit true) (.varAffine rfl)
  · refine .pair (.cons (.right .diamond) (.cons (.left .bool) (.cons (.right .word)
      (.cons (.right .diamond) (.cons (.left .bool) (.cons .dead (.cons .dead (.cons (.right .word) hd))))))))
      (.ifB (.cons .dead (.cons (.right .bool) (.cons .dead (.cons .dead
        (.cons (.left .bool) (.cons .dead (.cons .dead (.cons .dead hd))))))))
        (.varAffine rfl) (.inr (.varAffine rfl)) (.inl .unit)) ?_
    refine .pair (.cons (.right .diamond) (.cons .dead (.cons (.left .word)
      (.cons (.right .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd))))))))
      (.varAffine rfl) ?_
    refine .cons (.cons (.right .diamond) (.cons .dead (.cons .dead
      (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd))))))))
      (.cons (.right .diamond) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd))))))))
      (.varAffine rfl) (.bLit true) ?_
    exact .cons (.cons (.left .diamond) (.cons .dead (.cons .dead
      (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd))))))))
      (.cons .dead (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd))))))))
      (.varAffine rfl) (.bLit true) (.varAffine rfl)

private theorem evalLFPL_popSym2LFPL (xs : List BinaryMachine.Symbol) (pl : Word) (ρ : List LFPLVal) :
    ∃ pl' s,
      EvalLFPL (.word (encHalf2 xs) :: .word pl :: ρ) popSym2LFPL
        (.pair (symToLFPL (xs.head?.getD none)) (.pair (.word (encHalf2 xs.tail)) (.word pl'))) s ∧
      pl'.length = pl.length + (if xs.isEmpty then 0 else 2) := by
  cases xs with
  | nil =>
      exact ⟨pl, _, .matchNil (.var rfl) (.pair (.inl .unit) (.pair .nil (.var rfl))), rfl⟩
  | cons sym rest =>
      cases sym with
      | none =>
          refine ⟨true :: true :: pl, _,
            .matchCons (.var rfl) (.matchCons (.var rfl)
              (.pair (.ifFalse (.var rfl) (.inl .unit))
                (.pair (.var rfl) (.cons (.var rfl) (.bLit true)
                  (.cons (.var rfl) (.bLit true) (.var rfl)))))),
            by simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]⟩
      | some b =>
          refine ⟨true :: true :: pl, _,
            .matchCons (.var rfl) (.matchCons (.var rfl)
              (.pair (.ifTrue (.var rfl) (.inr (.var rfl)))
                (.pair (.var rfl) (.cons (.var rfl) (.bLit true)
                  (.cons (.var rfl) (.bLit true) (.var rfl)))))),
            by simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]⟩

/-- Single `BinaryMachine` instruction transition in `LFPL₁` under environment
`[head, L, R, pool, ...]` returning `CfgTy n`. -/
def stepInstrLFPL (n q : Nat) (oins : Option BinaryMachine.Instruction) : LFPLTerm :=
  let stay : LFPLTerm :=
    .pair (.pair (natToStateTerm n q) (.var 0)) (.pair (.pair (.var 1) (.var 2)) (.var 3))
  match oins with
  | none => stay
  | some (q', op) =>
      if q' < n then
        if op = 1 then
          .letIn (.var 3) <| .letIn (.var 2) <|
          .letPair popSym2LFPL <| .letPair (.var 1) <|
          .letIn (.var 1) <| .letIn (.var 9) <| .letIn (.var 8) <|
          .letPair pushSym2LFPL <|
          .pair (.pair (natToStateTerm n q') (.var 7)) (.pair (.pair (.var 5) (.var 0)) (.var 1))
        else if op = 2 then
          .letIn (.var 3) <| .letIn (.var 3) <|
          .letPair popSym2LFPL <| .letPair (.var 1) <|
          .letIn (.var 1) <| .letIn (.var 8) <| .letIn (.var 8) <|
          .letPair pushSym2LFPL <|
          .pair (.pair (natToStateTerm n q') (.var 7)) (.pair (.pair (.var 0) (.var 5)) (.var 1))
        else if op = 3 then
          .pair (.pair (natToStateTerm n q') (.inl .unit))
            (.pair (.pair (.var 1) (.var 2)) (.var 3))
        else if op = 4 then
          .pair (.pair (natToStateTerm n q') (.inr (.bLit false)))
            (.pair (.pair (.var 1) (.var 2)) (.var 3))
        else if op = 5 then
          .pair (.pair (natToStateTerm n q') (.inr (.bLit true)))
            (.pair (.pair (.var 1) (.var 2)) (.var 3))
        else stay
      else stay

private theorem hasLFPLType_stepInstrLFPL (n q : Nat) (oins : Option BinaryMachine.Instruction)
    (Γ : Ctx) :
    HasLFPLType .firstOrder
      (.affine SymTy :: .affine .word :: .affine .word :: .affine .word :: deadCtx Γ)
      (stepInstrLFPL n q oins) (CfgTy n) := by
  have hd := ctxSplit_dead_all Γ
  have hstay : HasLFPLType .firstOrder
      (.affine SymTy :: .affine .word :: .affine .word :: .affine .word :: deadCtx Γ)
      (.pair (.pair (natToStateTerm n q) (.var 0)) (.pair (.pair (.var 1) (.var 2)) (.var 3)))
      (CfgTy n) :=
    .pair (.cons (.left SymTy) (.cons (.right .word) (.cons (.right .word) (.cons (.right .word) hd))))
      (.pair (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead hd))))
        (hasLFPLType_natToStateTerm n q _) (.varAffine rfl))
      (.pair (.cons .dead (.cons (.left .word) (.cons (.left .word) (.cons (.right .word) hd))))
        (.pair (.cons .dead (.cons (.left .word) (.cons (.right .word) (.cons .dead hd))))
          (.varAffine rfl) (.varAffine rfl))
        (.varAffine rfl))
  have hwrite (q' : Nat) (sTerm : LFPLTerm)
      (hsT : HasLFPLType .firstOrder (.dead :: .dead :: .dead :: .dead :: deadCtx Γ) sTerm SymTy) :
      HasLFPLType .firstOrder
        (.affine SymTy :: .affine .word :: .affine .word :: .affine .word :: deadCtx Γ)
        (.pair (.pair (natToStateTerm n q') sTerm) (.pair (.pair (.var 1) (.var 2)) (.var 3)))
        (CfgTy n) :=
    .pair (.cons (.drop SymTy) (.cons (.right .word) (.cons (.right .word) (.cons (.right .word) hd))))
      (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))
        (hasLFPLType_natToStateTerm n q' _) hsT)
      (.pair (.cons .dead (.cons (.left .word) (.cons (.left .word) (.cons (.right .word) hd))))
        (.pair (.cons .dead (.cons (.left .word) (.cons (.right .word) (.cons .dead hd))))
          (.varAffine rfl) (.varAffine rfl))
        (.varAffine rfl))
  unfold stepInstrLFPL
  cases oins with
  | none => exact hstay
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only
      split_ifs with hlt h1 h2 h3 h4 h5
      · -- op = 1 (left)
        refine .letIn (.cons (.right SymTy) (.cons (.right .word) (.cons (.right .word)
          (.cons (.left .word) hd)))) (.varAffine rfl) ?_
        refine .letIn (.cons (.right .word) (.cons (.right SymTy) (.cons (.left .word)
          (.cons (.right .word) (.cons .dead hd))))) (.varAffine rfl) ?_
        refine .letPair (.cons (.left .word) (.cons (.left .word) (.cons (.right SymTy)
          (.cons .dead (.cons (.right .word) (.cons .dead hd))))))
          (hasLFPLType_popSym2LFPL (.affine SymTy :: .dead :: .affine .word :: .dead :: Γ)) ?_
        refine .letPair (.cons (.right SymTy) (.cons (.left (.tensor .word .word)) (.cons .dead
          (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))
          (.varAffine rfl) ?_
        refine .letIn (.cons (.right .word) (.cons (.left .word) (.cons (.right SymTy)
          (.cons .dead (.cons .dead (.cons .dead (.cons (.right SymTy)
            (.cons .dead (.cons (.right .word) (.cons .dead hd))))))))))
          (.varAffine rfl) ?_
        refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.right SymTy)
          (.cons .dead (.cons .dead (.cons .dead (.cons (.right SymTy)
            (.cons .dead (.cons (.left .word) (.cons .dead hd)))))))))))
          (.varAffine rfl) ?_
        refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons (.right .word)
          (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead
            (.cons (.left SymTy) (.cons .dead (.cons .dead (.cons .dead hd))))))))))))
          (.varAffine rfl) ?_
        refine .letPair (.cons (.left SymTy) (.cons (.left .word) (.cons (.left .word)
          (.cons (.right .word) (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))
          (hasLFPLType_pushSym2LFPL (.affine .word :: .dead :: .affine SymTy ::
            .dead :: .dead :: .dead :: .dead :: .dead :: .dead :: .dead :: Γ)) ?_
        refine .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead
          (.cons (.right .word) (.cons .dead (.cons (.left SymTy) (.cons .dead (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
          (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
            (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
              (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
            (hasLFPLType_natToStateTerm n q' _) (.varAffine rfl))
          (.pair (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead
            (.cons (.left .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
              (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
            (.pair (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
              (.cons (.left .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
                (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
              (.varAffine rfl) (.varAffine rfl))
            (.varAffine rfl))
      · -- op = 2 (right)
        refine .letIn (.cons (.right SymTy) (.cons (.right .word) (.cons (.right .word)
          (.cons (.left .word) hd)))) (.varAffine rfl) ?_
        refine .letIn (.cons (.right .word) (.cons (.right SymTy) (.cons (.right .word)
          (.cons (.left .word) (.cons .dead hd))))) (.varAffine rfl) ?_
        refine .letPair (.cons (.left .word) (.cons (.left .word) (.cons (.right SymTy)
          (.cons (.right .word) (.cons .dead (.cons .dead hd))))))
          (hasLFPLType_popSym2LFPL (.affine SymTy :: .affine .word :: .dead :: .dead :: Γ)) ?_
        refine .letPair (.cons (.right SymTy) (.cons (.left (.tensor .word .word)) (.cons .dead
          (.cons .dead (.cons (.right SymTy) (.cons (.right .word) (.cons .dead (.cons .dead hd))))))))
          (.varAffine rfl) ?_
        refine .letIn (.cons (.right .word) (.cons (.left .word) (.cons (.right SymTy)
          (.cons .dead (.cons .dead (.cons .dead (.cons (.right SymTy)
            (.cons (.right .word) (.cons .dead (.cons .dead hd))))))))))
          (.varAffine rfl) ?_
        refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.right SymTy)
          (.cons .dead (.cons .dead (.cons .dead (.cons (.right SymTy)
            (.cons (.left .word) (.cons .dead (.cons .dead hd)))))))))))
          (.varAffine rfl) ?_
        refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons (.right .word)
          (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead
            (.cons (.left SymTy) (.cons .dead (.cons .dead (.cons .dead hd))))))))))))
          (.varAffine rfl) ?_
        refine .letPair (.cons (.left SymTy) (.cons (.left .word) (.cons (.left .word)
          (.cons (.right .word) (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))
          (hasLFPLType_pushSym2LFPL (.affine .word :: .dead :: .affine SymTy ::
            .dead :: .dead :: .dead :: .dead :: .dead :: .dead :: .dead :: Γ)) ?_
        refine .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead
          (.cons (.right .word) (.cons .dead (.cons (.left SymTy) (.cons .dead (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
          (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
            (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
              (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
            (hasLFPLType_natToStateTerm n q' _) (.varAffine rfl))
          (.pair (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead
            (.cons (.left .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
              (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
            (.pair (.cons (.left .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
              (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
                (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
              (.varAffine rfl) (.varAffine rfl))
            (.varAffine rfl))
      · exact hwrite q' (.inl .unit) (.inl .unit)
      · exact hwrite q' (.inr (.bLit false)) (.inr (.bLit false))
      · exact hwrite q' (.inr (.bLit true)) (.inr (.bLit true))
      · exact hstay
      · exact hstay

/-- Unpack `((L, R), pool)` at `tIdx` and push `headTerm`, putting `[head, L, R, pool]` at indices
`0, 1, 2, 3` before evaluating `cont`. -/
def unpackTapeAndRun (tIdx : Nat) (headTerm cont : LFPLTerm) : LFPLTerm :=
  .letPair (.var tIdx) <| .letPair (.var 0) <|
  .letIn (.var 3) <| .letIn (.var 2) <| .letIn (.var 2) <| .letIn headTerm cont

/-- Dispatch on `body = (head, ((L, R), pool))` at `bIdx` for control row `row`. -/
def dispatchSymLFPL (n q : Nat) (bIdx : Nat) (row : List BinaryMachine.Instruction) : LFPLTerm :=
  .letPair (.var bIdx) <|
  .caseSum (.var 0)
    (unpackTapeAndRun 2 (.inl .unit) (stepInstrLFPL n q (row[0]?)))
    (.ifB (.var 0)
      (unpackTapeAndRun 2 (.inr (.bLit true)) (stepInstrLFPL n q (row[2]?)))
      (unpackTapeAndRun 2 (.inr (.bLit false)) (stepInstrLFPL n q (row[1]?))))

/-- Recursive state-dispatch tree over rows of a `BinaryMachine.Program`. -/
def dispatchStateLFPL (n : Nat) : Nat → Nat → List (List BinaryMachine.Instruction) → LFPLTerm
  | q, bIdx, [] =>
      .letPair (.var bIdx) <|
      .caseSum (.var 0)
        (unpackTapeAndRun 2 (.inl .unit) (stepInstrLFPL n q none))
        (.ifB (.var 0)
          (unpackTapeAndRun 2 (.inr (.bLit true)) (stepInstrLFPL n q none))
          (unpackTapeAndRun 2 (.inr (.bLit false)) (stepInstrLFPL n q none)))
  | q, bIdx, row :: rest =>
      .caseSum (.var 0)
        (dispatchSymLFPL n q (bIdx + 1) row)
        (dispatchStateLFPL n (q + 1) (bIdx + 1) rest)

/-- Single-tick `BinaryMachine` step function in `LFPL₁`: takes `cfg : CfgTy p.length` at `var 0`,
simulates one `BinaryMachine.tick p` transition when `pool.length ≥ 2`, conserving all cells. -/
def tickBM_LFPL (p : BinaryMachine.Program) : LFPLTerm :=
  .letPair (.var 0) <|
  .letPair (.var 0) <|
  .letIn (.pair (.var 1) (.var 3)) <|
  .letIn (.var 1) <|
  dispatchStateLFPL p.length 0 1 p

/-- Configuration relation linking a concrete `BinaryMachine.Config` and diamond pool to its
`LFPLVal` encoding inside `CfgTy p.length`. -/
def CfgVal (n : Nat) (cfg : BinaryMachine.Config) (pool : Word) : LFPLVal :=
  .pair (.pair (natToStateVal n cfg.1) (symToLFPL cfg.2.2.1))
    (.pair (.pair (.word (encHalf2 cfg.2.1)) (.word (encHalf2 cfg.2.2.2))) (.word pool))

private theorem hasLFPLType_headLit (sym : BinaryMachine.Symbol) (Γ : Ctx) :
    HasLFPLType .firstOrder Γ
      (match sym with | none => .inl .unit | some b => .inr (.bLit b)) SymTy := by
  cases sym with
  | none => exact .inl .unit
  | some b => exact .inr (.bLit b)

private theorem hasLFPLType_unpackTape (tIdx : Nat) (sym : BinaryMachine.Symbol)
    (cont : LFPLTerm) (C : LFPLTy) (Γ : Ctx)
    (ht : Γ[tIdx]? = some (.affine (.tensor (.tensor .word .word) .word)))
    (hcont : ∀ Γd : Ctx,
      HasLFPLType .firstOrder
        (.affine SymTy :: .affine .word :: .affine .word :: .affine .word :: deadCtx Γd)
        cont C) :
    HasLFPLType .firstOrder Γ
      (unpackTapeAndRun tIdx (match sym with | none => .inl .unit | some b => .inr (.bLit b)) cont)
      C := by
  have hd := ctxSplit_dead_all Γ
  refine .letPair (ctxSplit_self_left Γ) (.varAffine ht) ?_
  refine .letPair (.cons (.left (.tensor .word .word)) (.cons (.right .word) hd)) (.varAffine rfl) ?_
  refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.left .word) hd))))
    (.varAffine rfl) ?_
  refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons (.left .word)
    (.cons .dead (.cons .dead hd))))) (.varAffine rfl) ?_
  refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons (.left .word)
    (.cons .dead (.cons .dead (.cons .dead hd)))))) (.varAffine rfl) ?_
  refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons (.right .word)
    (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))
    (hasLFPLType_headLit sym _) ?_
  exact hcont (.dead :: .dead :: .dead :: .dead :: Γ)

private theorem hasLFPLType_dispatchSymLFPL (n q bIdx : Nat) (row : List BinaryMachine.Instruction)
    (Γ : Ctx) (hb : Γ[bIdx]? = some (.affine (.tensor SymTy (.tensor (.tensor .word .word) .word)))) :
    HasLFPLType .firstOrder Γ (dispatchSymLFPL n q bIdx row) (CfgTy n) := by
  have hd := ctxSplit_dead_all Γ
  refine .letPair (ctxSplit_self_left Γ) (.varAffine hb) ?_
  refine .caseSum (.cons (.left SymTy) (.cons (.right (.tensor (.tensor .word .word) .word)) hd))
    (.varAffine rfl) ?_ ?_
  · exact hasLFPLType_unpackTape 2 none _ (CfgTy n) _ rfl (fun Γd => hasLFPLType_stepInstrLFPL n q _ Γd)
  · refine .ifB (.cons (.left .bool) (.cons .dead (.cons (.right (.tensor (.tensor .word .word) .word)) hd)))
      (.varAffine rfl) ?_ ?_
    · exact hasLFPLType_unpackTape 2 (some true) _ (CfgTy n) _ rfl
        (fun Γd => hasLFPLType_stepInstrLFPL n q _ Γd)
    · exact hasLFPLType_unpackTape 2 (some false) _ (CfgTy n) _ rfl
        (fun Γd => hasLFPLType_stepInstrLFPL n q _ Γd)

private theorem hasLFPLType_dispatchStateLFPL (n : Nat) :
    ∀ (rows : List (List BinaryMachine.Instruction)) (q bIdx : Nat) (Γ : Ctx),
      Γ[bIdx]? = some (.affine (.tensor SymTy (.tensor (.tensor .word .word) .word))) →
      HasLFPLType .firstOrder (.affine (StateTy rows.length) :: Γ)
        (dispatchStateLFPL n q (bIdx + 1) rows) (CfgTy n)
  | [], q, bIdx, Γ, hb => by
      have hd := ctxSplit_dead_all Γ
      refine .letPair (.cons (.drop .unit) (ctxSplit_self_left Γ))
        (.varAffine (by simpa only [List.getElem?_cons_succ] using hb)) ?_
      refine .caseSum (.cons (.left SymTy) (.cons (.right (.tensor (.tensor .word .word) .word))
        (.cons .dead hd))) (.varAffine rfl) ?_ ?_
      · exact hasLFPLType_unpackTape 2 none _ (CfgTy n) _ rfl
          (fun Γd => hasLFPLType_stepInstrLFPL n q none Γd)
      · refine .ifB (.cons (.left .bool) (.cons .dead
          (.cons (.right (.tensor (.tensor .word .word) .word)) (.cons .dead hd))))
          (.varAffine rfl) ?_ ?_
        · exact hasLFPLType_unpackTape 2 (some true) _ (CfgTy n) _ rfl
            (fun Γd => hasLFPLType_stepInstrLFPL n q none Γd)
        · exact hasLFPLType_unpackTape 2 (some false) _ (CfgTy n) _ rfl
            (fun Γd => hasLFPLType_stepInstrLFPL n q none Γd)
  | row :: rest, q, bIdx, Γ, hb => by
      refine .caseSum (.cons (.left (StateTy (rest.length + 1))) (ctxSplit_self_right Γ))
        (.varAffine rfl) ?_ ?_
      · exact hasLFPLType_dispatchSymLFPL n q (bIdx + 2) row _
          (by simpa only [List.getElem?_cons_succ] using hb)
      · exact hasLFPLType_dispatchStateLFPL n rest (q + 1) (bIdx + 1) (.dead :: Γ)
          (by simpa only [List.getElem?_cons_succ] using hb)

/-- Typing theorem for `tickBM_LFPL p`: well-typed in pure first-order `LFPL₁`. -/
theorem hasLFPLType_tickBM_LFPL (p : BinaryMachine.Program) (Γ : Ctx) :
    HasLFPLType .firstOrder (.affine (CfgTy p.length) :: deadCtx Γ)
      (tickBM_LFPL p) (CfgTy p.length) := by
  have hd := ctxSplit_dead_all Γ
  refine .letPair (.cons (.left (CfgTy p.length)) hd) (.varAffine rfl) ?_
  refine .letPair (.cons (.left (.tensor (StateTy p.length) SymTy))
    (.cons (.right (.tensor (.tensor .word .word) .word)) (.cons .dead hd))) (.varAffine rfl) ?_
  refine .letIn (.cons (.right (StateTy p.length)) (.cons (.left SymTy) (.cons .dead
    (.cons (.left (.tensor (.tensor .word .word) .word)) (.cons .dead hd)))))
    (.pair (.cons .dead (.cons (.left SymTy) (.cons .dead
      (.cons (.right (.tensor (.tensor .word .word) .word)) (.cons .dead hd)))))
      (.varAffine rfl) (.varAffine rfl)) ?_
  refine .letIn (.cons (.right (.tensor SymTy (.tensor (.tensor .word .word) .word)))
    (.cons (.left (StateTy p.length)) (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))
    (.varAffine rfl) ?_
  exact hasLFPLType_dispatchStateLFPL p.length p 0 0 _ rfl

private theorem evalLFPL_stepInstrLFPL (p : BinaryMachine.Program) (q : Nat)
    (oins : Option BinaryMachine.Instruction) (t : BinaryMachine.TapeData) (pool : Word)
    (hpl : 2 ≤ pool.length) (ρ : List LFPLVal) :
    let nextCfg : BinaryMachine.Config :=
      match oins.bind (fun ins => if ins.1 < p.length then
          (BinaryMachine.action ins.2 t).map (ins.1, ·) else none) with
      | some c' => c'
      | none => (q, t)
    ∃ pool' s,
      EvalLFPL (symToLFPL t.2.1 :: .word (encHalf2 t.1) :: .word (encHalf2 t.2.2) :: .word pool :: ρ)
        (stepInstrLFPL p.length q oins) (CfgVal p.length nextCfg pool') s ∧
      2 * nextCfg.2.1.length + 2 * nextCfg.2.2.2.length + pool'.length =
        2 * t.1.length + 2 * t.2.2.length + pool.length ∧
      pool.length ≤ pool'.length + 2 := by
  rcases t with ⟨L, hd, R⟩
  dsimp only [stepInstrLFPL]
  have hstay : ∃ pool' s,
      EvalLFPL (symToLFPL hd :: .word (encHalf2 L) :: .word (encHalf2 R) :: .word pool :: ρ)
        (.pair (.pair (natToStateTerm p.length q) (.var 0)) (.pair (.pair (.var 1) (.var 2)) (.var 3)))
        (CfgVal p.length (q, L, hd, R) pool') s ∧
      2 * L.length + 2 * R.length + pool'.length = 2 * L.length + 2 * R.length + pool.length ∧
      pool.length ≤ pool'.length + 2 := by
    obtain ⟨sq, hsq⟩ := evalLFPL_natToStateTerm p.length q _
    exact ⟨pool, _, .pair (.pair hsq (.var rfl)) (.pair (.pair (.var rfl) (.var rfl)) (.var rfl)),
      rfl, by omega⟩
  cases oins with
  | none => exact hstay
  | some ins =>
      rcases ins with ⟨q', op⟩
      dsimp only
      split_ifs with hlt h1 h2 h3 h4 h5
      · -- op = 1 (left)
        subst h1
        simp only [hlt, BinaryMachine.action, ↓reduceIte, Option.map_some, Option.bind_some,
          BinaryMachine.left]
        obtain ⟨pl1, sp1, hpop, hpl1⟩ := evalLFPL_popSym2LFPL L pool _
        have hpl1_ge : 2 ≤ pl1.length := by omega
        rcases pl1 with _ | ⟨a1, _ | ⟨a2, pl2⟩⟩
        · simp only [List.length_nil] at hpl1_ge; omega
        · simp only [List.length_cons, List.length_nil] at hpl1_ge; omega
        · obtain ⟨sp2, hpush⟩ := evalLFPL_pushSym2LFPL hd R a1 a2 pl2 _
          obtain ⟨sq', hsq'⟩ := evalLFPL_natToStateTerm p.length q' _
          refine ⟨pl2, _,
            .letIn (.var rfl) (.letIn (.var rfl) (.letPair hpop (.letPair (.var rfl)
              (.letIn (.var rfl) (.letIn (.var rfl) (.letIn (.var rfl) (.letPair hpush
                (.pair (.pair hsq' (.var rfl)) (.pair (.pair (.var rfl) (.var rfl)) (.var rfl)))))))))),
            ?_, ?_⟩
          · cases L with
            | nil =>
                simp only [List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
                  List.tail_nil] at hpl1 ⊢
                omega
            | cons _ ls =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                  List.tail_cons] at hpl1 ⊢
                omega
          · simp only [List.length_cons] at hpl1; omega
      · -- op = 2 (right)
        subst h2
        simp only [hlt, BinaryMachine.action, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, Option.map_some,
          Option.bind_some, BinaryMachine.right]
        obtain ⟨pl1, sp1, hpop, hpl1⟩ := evalLFPL_popSym2LFPL R pool _
        have hpl1_ge : 2 ≤ pl1.length := by omega
        rcases pl1 with _ | ⟨a1, _ | ⟨a2, pl2⟩⟩
        · simp only [List.length_nil] at hpl1_ge; omega
        · simp only [List.length_cons, List.length_nil] at hpl1_ge; omega
        · obtain ⟨sp2, hpush⟩ := evalLFPL_pushSym2LFPL hd L a1 a2 pl2 _
          obtain ⟨sq', hsq'⟩ := evalLFPL_natToStateTerm p.length q' _
          refine ⟨pl2, _,
            .letIn (.var rfl) (.letIn (.var rfl) (.letPair hpop (.letPair (.var rfl)
              (.letIn (.var rfl) (.letIn (.var rfl) (.letIn (.var rfl) (.letPair hpush
                (.pair (.pair hsq' (.var rfl)) (.pair (.pair (.var rfl) (.var rfl)) (.var rfl)))))))))),
            ?_, ?_⟩
          · cases R with
            | nil =>
                simp only [List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
                  List.tail_nil] at hpl1 ⊢
                omega
            | cons _ rs =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                  List.tail_cons] at hpl1 ⊢
                omega
          · simp only [List.length_cons] at hpl1; omega
      · -- op = 3 (write none)
        subst h3
        simp only [hlt, BinaryMachine.action, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
          ↓reduceIte, Option.map_some, Option.bind_some, BinaryMachine.write]
        obtain ⟨sq', hsq'⟩ := evalLFPL_natToStateTerm p.length q' _
        exact ⟨pool, _, .pair (.pair hsq' (.inl .unit)) (.pair (.pair (.var rfl) (.var rfl)) (.var rfl)),
          rfl, by omega⟩
      · -- op = 4 (write some false)
        subst h4
        simp only [hlt, BinaryMachine.action, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide,
          show (4 : Nat) ≠ 3 by decide, ↓reduceIte, Option.map_some, Option.bind_some,
          BinaryMachine.write]
        obtain ⟨sq', hsq'⟩ := evalLFPL_natToStateTerm p.length q' _
        exact ⟨pool, _,
          .pair (.pair hsq' (.inr (.bLit false))) (.pair (.pair (.var rfl) (.var rfl)) (.var rfl)),
          rfl, by omega⟩
      · -- op = 5 (write some true)
        subst h5
        simp only [hlt, BinaryMachine.action, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide,
          show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte, Option.map_some,
          Option.bind_some, BinaryMachine.write]
        obtain ⟨sq', hsq'⟩ := evalLFPL_natToStateTerm p.length q' _
        exact ⟨pool, _,
          .pair (.pair hsq' (.inr (.bLit true))) (.pair (.pair (.var rfl) (.var rfl)) (.var rfl)),
          rfl, by omega⟩
      · -- op ∉ {1..5}
        simp only [hlt, BinaryMachine.action, h1, h2, h3, h4, h5, ↓reduceIte, Option.map_none,
          Option.bind_some]
        exact hstay
      · -- q' ≥ p.length
        simp only [hlt, ↓reduceIte, Option.bind_some]
        exact hstay

private theorem evalLFPL_unpackTapeAndRun (tIdx : Nat) (sym : BinaryMachine.Symbol)
    (cont : LFPLTerm) (L R : List BinaryMachine.Symbol) (pool : Word) (ρ : List LFPLVal)
    (v : LFPLVal) (s : Nat)
    (ht : ρ[tIdx]? = some (.pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool)))
    (hcont : EvalLFPL (symToLFPL sym :: .word (encHalf2 L) :: .word (encHalf2 R) :: .word pool ::
      .word (encHalf2 L) :: .word (encHalf2 R) :: .pair (.word (encHalf2 L)) (.word (encHalf2 R)) ::
      .word pool :: ρ) cont v s) :
    ∃ s', EvalLFPL ρ
      (unpackTapeAndRun tIdx (match sym with | none => .inl .unit | some b => .inr (.bLit b)) cont)
      v s' := by
  have hhd : ∃ sh, EvalLFPL (.word (encHalf2 L) :: .word (encHalf2 R) :: .word pool ::
      .word (encHalf2 L) :: .word (encHalf2 R) :: .pair (.word (encHalf2 L)) (.word (encHalf2 R)) ::
      .word pool :: ρ)
      (match sym with | none => .inl .unit | some b => .inr (.bLit b)) (symToLFPL sym) sh := by
    cases sym with
    | none => exact ⟨_, .inl .unit⟩
    | some b => exact ⟨_, .inr (.bLit b)⟩
  obtain ⟨sh, hsh⟩ := hhd
  exact ⟨_, .letPair (.var ht) (.letPair (.var rfl) (.letIn (.var rfl)
    (.letIn (.var rfl) (.letIn (.var rfl) (.letIn hsh hcont)))))⟩

private theorem encode_sym_val :
    Encodable.encode (none : BinaryMachine.Symbol) = 0 ∧
    Encodable.encode (some false : BinaryMachine.Symbol) = 1 ∧
    Encodable.encode (some true : BinaryMachine.Symbol) = 2 := by
  decide

private theorem evalLFPL_dispatchSymLFPL (p : BinaryMachine.Program) (q bIdx : Nat)
    (row : List BinaryMachine.Instruction) (t : BinaryMachine.TapeData) (pool : Word)
    (hpl : 2 ≤ pool.length) (ρ : List LFPLVal)
    (hb : ρ[bIdx]? = some (.pair (symToLFPL t.2.1)
      (.pair (.pair (.word (encHalf2 t.1)) (.word (encHalf2 t.2.2))) (.word pool)))) :
    let nextCfg : BinaryMachine.Config :=
      match (row[Encodable.encode t.2.1]?).bind (fun ins => if ins.1 < p.length then
          (BinaryMachine.action ins.2 t).map (ins.1, ·) else none) with
      | some c' => c'
      | none => (q, t)
    ∃ pool' s,
      EvalLFPL ρ (dispatchSymLFPL p.length q bIdx row) (CfgVal p.length nextCfg pool') s ∧
      2 * nextCfg.2.1.length + 2 * nextCfg.2.2.2.length + pool'.length =
        2 * t.1.length + 2 * t.2.2.length + pool.length ∧
      pool.length ≤ pool'.length + 2 := by
  rcases t with ⟨L, hd, R⟩
  obtain ⟨he0, he1, he2⟩ := encode_sym_val
  cases hd with
  | none =>
      rw [he0]
      let ρ' : List LFPLVal := .unit :: symToLFPL none ::
        .pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool) :: ρ
      obtain ⟨pool', sc, hsc, hcons, hdec⟩ := evalLFPL_stepInstrLFPL p q (row[0]?) (L, none, R) pool hpl
        (.word (encHalf2 L) :: .word (encHalf2 R) ::
          .pair (.word (encHalf2 L)) (.word (encHalf2 R)) :: .word pool :: ρ')
      obtain ⟨su, hsu⟩ := evalLFPL_unpackTapeAndRun 2 none (stepInstrLFPL p.length q (row[0]?))
        L R pool ρ' _ sc rfl hsc
      exact ⟨pool', _, .letPair (.var hb) (.caseInl (.var rfl) hsu), hcons, hdec⟩
  | some b =>
      cases b with
      | false =>
          rw [he1]
          let ρ' : List LFPLVal := .bool false :: symToLFPL (some false) ::
            .pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool) :: ρ
          obtain ⟨pool', sc, hsc, hcons, hdec⟩ :=
            evalLFPL_stepInstrLFPL p q (row[1]?) (L, some false, R) pool hpl
              (.word (encHalf2 L) :: .word (encHalf2 R) ::
                .pair (.word (encHalf2 L)) (.word (encHalf2 R)) :: .word pool :: ρ')
          obtain ⟨su, hsu⟩ := evalLFPL_unpackTapeAndRun 2 (some false)
            (stepInstrLFPL p.length q (row[1]?)) L R pool ρ' _ sc rfl hsc
          exact ⟨pool', _, .letPair (.var hb) (.caseInr (.var rfl) (.ifFalse (.var rfl) hsu)),
            hcons, hdec⟩
      | true =>
          rw [he2]
          let ρ' : List LFPLVal := .bool true :: symToLFPL (some true) ::
            .pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool) :: ρ
          obtain ⟨pool', sc, hsc, hcons, hdec⟩ :=
            evalLFPL_stepInstrLFPL p q (row[2]?) (L, some true, R) pool hpl
              (.word (encHalf2 L) :: .word (encHalf2 R) ::
                .pair (.word (encHalf2 L)) (.word (encHalf2 R)) :: .word pool :: ρ')
          obtain ⟨su, hsu⟩ := evalLFPL_unpackTapeAndRun 2 (some true)
            (stepInstrLFPL p.length q (row[2]?)) L R pool ρ' _ sc rfl hsc
          exact ⟨pool', _, .letPair (.var hb) (.caseInr (.var rfl) (.ifTrue (.var rfl) hsu)),
            hcons, hdec⟩

private theorem natToStateVal_ge : ∀ (n q : Nat), n ≤ q → natToStateVal n q = natToStateVal n n
  | 0, _, _ => rfl
  | n + 1, q + 1, h => by
      simp only [natToStateVal]
      exact congrArg LFPLVal.inr (natToStateVal_ge n q (by omega))

private theorem evalLFPL_dispatchStateLFPL (p : BinaryMachine.Program) :
    ∀ (rows : List (List BinaryMachine.Instruction)) (base q bIdx : Nat)
      (t : BinaryMachine.TapeData) (pool : Word) (ρ : List LFPLVal),
      base + rows.length = p.length →
      2 ≤ pool.length →
      ρ[bIdx]? = some (.pair (symToLFPL t.2.1)
        (.pair (.pair (.word (encHalf2 t.1)) (.word (encHalf2 t.2.2))) (.word pool))) →
      let oins := (rows[q]?).bind (fun row => row[Encodable.encode t.2.1]?)
      let nextCfg : BinaryMachine.Config :=
        match oins.bind (fun ins => if ins.1 < p.length then
            (BinaryMachine.action ins.2 t).map (ins.1, ·) else none) with
        | some c' => c'
        | none => (base + q, t)
      ∃ pool' s,
        EvalLFPL (natToStateVal rows.length q :: ρ)
          (dispatchStateLFPL p.length base (bIdx + 1) rows)
          (CfgVal p.length nextCfg pool') s ∧
        2 * nextCfg.2.1.length + 2 * nextCfg.2.2.2.length + pool'.length =
          2 * t.1.length + 2 * t.2.2.length + pool.length ∧
        pool.length ≤ pool'.length + 2
  | [], base, q, bIdx, t, pool, ρ, hbase, hpl, hb => by
      rcases t with ⟨L, hd, R⟩
      have hbp : base = p.length := by simpa only [List.length_nil, Nat.add_zero] using hbase
      have hst_eq : natToStateVal p.length (base + q) = natToStateVal p.length base := by
        rw [hbp]
        exact natToStateVal_ge p.length (p.length + q) (Nat.le_add_right p.length q)
      have hcfg_eq (pl : Word) : CfgVal p.length (base + q, L, hd, R) pl =
          CfgVal p.length (base, L, hd, R) pl := by
        simp only [CfgVal, hst_eq]
      simp only [List.getElem?_nil, Option.bind_none, dispatchStateLFPL]
      simp_rw [hcfg_eq]
      have hb' : (natToStateVal 0 q :: ρ)[bIdx + 1]? = some (.pair (symToLFPL hd)
          (.pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool))) := hb
      cases hd with
      | none =>
          let ρ' : List LFPLVal := .unit :: symToLFPL none ::
            .pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool) ::
            natToStateVal 0 q :: ρ
          obtain ⟨pool', sc, hsc, hcons, hdec⟩ :=
            evalLFPL_stepInstrLFPL p base none (L, none, R) pool hpl
              (.word (encHalf2 L) :: .word (encHalf2 R) ::
                .pair (.word (encHalf2 L)) (.word (encHalf2 R)) :: .word pool :: ρ')
          obtain ⟨su, hsu⟩ := evalLFPL_unpackTapeAndRun 2 none (stepInstrLFPL p.length base none)
            L R pool ρ' _ sc rfl hsc
          exact ⟨pool', _, .letPair (.var hb') (.caseInl (.var rfl) hsu), hcons, hdec⟩
      | some b =>
          cases b with
          | false =>
              let ρ' : List LFPLVal := .bool false :: symToLFPL (some false) ::
                .pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool) ::
                natToStateVal 0 q :: ρ
              obtain ⟨pool', sc, hsc, hcons, hdec⟩ :=
                evalLFPL_stepInstrLFPL p base none (L, some false, R) pool hpl
                  (.word (encHalf2 L) :: .word (encHalf2 R) ::
                    .pair (.word (encHalf2 L)) (.word (encHalf2 R)) :: .word pool :: ρ')
              obtain ⟨su, hsu⟩ := evalLFPL_unpackTapeAndRun 2 (some false)
                (stepInstrLFPL p.length base none) L R pool ρ' _ sc rfl hsc
              exact ⟨pool', _, .letPair (.var hb') (.caseInr (.var rfl) (.ifFalse (.var rfl) hsu)),
                hcons, hdec⟩
          | true =>
              let ρ' : List LFPLVal := .bool true :: symToLFPL (some true) ::
                .pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool) ::
                natToStateVal 0 q :: ρ
              obtain ⟨pool', sc, hsc, hcons, hdec⟩ :=
                evalLFPL_stepInstrLFPL p base none (L, some true, R) pool hpl
                  (.word (encHalf2 L) :: .word (encHalf2 R) ::
                    .pair (.word (encHalf2 L)) (.word (encHalf2 R)) :: .word pool :: ρ')
              obtain ⟨su, hsu⟩ := evalLFPL_unpackTapeAndRun 2 (some true)
                (stepInstrLFPL p.length base none) L R pool ρ' _ sc rfl hsc
              exact ⟨pool', _, .letPair (.var hb') (.caseInr (.var rfl) (.ifTrue (.var rfl) hsu)),
                hcons, hdec⟩
  | row :: rest, base, q, bIdx, t, pool, ρ, hbase, hpl, hb => by
      cases q with
      | zero =>
          simp only [List.length_cons, natToStateVal, dispatchStateLFPL, List.getElem?_cons_zero,
            Option.bind_some, Nat.add_zero]
          obtain ⟨pool', s, hs, hcons, hdec⟩ := evalLFPL_dispatchSymLFPL p base (bIdx + 2) row t pool
            hpl (.unit :: natToStateVal (rest.length + 1) 0 :: ρ) hb
          exact ⟨pool', _, .caseInl (.var rfl) hs, hcons, hdec⟩
      | succ q' =>
          simp only [List.length_cons, natToStateVal, dispatchStateLFPL, List.getElem?_cons_succ]
          have hbase' : (base + 1) + rest.length = p.length := by
            simp only [List.length_cons] at hbase; omega
          have ih := evalLFPL_dispatchStateLFPL p rest (base + 1) q' (bIdx + 1) t pool
            (natToStateVal (rest.length + 1) (q' + 1) :: ρ) hbase' hpl hb
          rw [show base + 1 + q' = base + (q' + 1) by omega] at ih
          obtain ⟨pool', s, hs, hcons, hdec⟩ := ih
          exact ⟨pool', _, .caseInr (.var rfl) hs, hcons, hdec⟩

/-- Exact simulation of `BinaryMachine.tick p` by `tickBM_LFPL p` whenever `pool.length ≥ 2`. -/
theorem evalLFPL_tickBM_LFPL (p : BinaryMachine.Program) (cfg : BinaryMachine.Config) (pool : Word)
    (hpl : 2 ≤ pool.length) (ρ : List LFPLVal) :
    let nextCfg := (BinaryMachine.tick p (cfg, 0)).1
    ∃ pool' s,
      EvalLFPL (CfgVal p.length cfg pool :: ρ) (tickBM_LFPL p)
        (CfgVal p.length nextCfg pool') s ∧
      2 * nextCfg.2.1.length + 2 * nextCfg.2.2.2.length + pool'.length =
        2 * cfg.2.1.length + 2 * cfg.2.2.2.length + pool.length ∧
      pool.length ≤ pool'.length + 2 := by
  rcases cfg with ⟨q, t⟩
  have hdisp := evalLFPL_dispatchStateLFPL p p 0 q 0 t pool
    (.pair (symToLFPL t.2.1) (.pair (.pair (.word (encHalf2 t.1)) (.word (encHalf2 t.2.2))) (.word pool)) ::
      natToStateVal p.length q :: symToLFPL t.2.1 ::
      .pair (natToStateVal p.length q) (symToLFPL t.2.1) ::
      .pair (.pair (.word (encHalf2 t.1)) (.word (encHalf2 t.2.2))) (.word pool) ::
      CfgVal p.length (q, t) pool :: ρ)
    (Nat.zero_add p.length) hpl rfl
  have htick : (BinaryMachine.tick p ((q, t), 0)).1 =
      match ((p[q]?).bind (fun row => row[Encodable.encode t.2.1]?)).bind
          (fun ins => if ins.1 < p.length then (BinaryMachine.action ins.2 t).map (ins.1, ·) else none) with
      | some c' => c'
      | none => (0 + q, t) := by
    simp only [BinaryMachine.tick, BinaryMachine.step, BinaryMachine.lookup, Nat.zero_add]
    cases ((p[q]?).bind (fun row => row[Encodable.encode t.2.1]?)).bind
        (fun ins => if ins.1 < p.length then (BinaryMachine.action ins.2 t).map (ins.1, ·) else none) <;> rfl
  obtain ⟨pool', sd, hsd, hcons, hdec⟩ := hdisp
  dsimp only
  rw [htick]
  exact ⟨pool', _,
    .letPair (.var rfl) (.letPair (.var rfl)
      (.letIn (.pair (.var rfl) (.var rfl)) (.letIn (.var rfl) hsd))),
    hcons, hdec⟩

/-- Read the maximal leading run of non-blank bits from a symbol list. -/
def bmReadPrefix : List BinaryMachine.Symbol → Word
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: bmReadPrefix rest

/-- Prefix length never exceeds symbol-list length. -/
theorem bmReadPrefix_length_le : ∀ xs : List BinaryMachine.Symbol, (bmReadPrefix xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | none :: _ => Nat.zero_le _
  | some _ :: rest => Nat.succ_le_succ (bmReadPrefix_length_le rest)

private def encRightStepLFPL : LFPLTerm :=
  .letPair (.var 2) <|
  .matchWord (.var 1)
    (.pair (.cons (.var 2) (.var 3) (.var 0)) .nil)
    (.pair (.cons (.var 5) (.bLit true) (.cons (.var 0) (.var 6) (.var 3))) (.var 2))

private theorem hasLFPLType_encRightStepLFPL (Γ : Ctx) :
    HasLFPLType .firstOrder
      (.affine .diamond :: .affine .bool :: .affine (.tensor .word .word) :: scalarOnly Γ)
      encRightStepLFPL (.tensor .word .word) := by
  let tail := scalarOnly Γ
  have ht_drop : CtxSplit tail (deadCtx tail) (deadCtx tail) := ctxSplit_drop_all tail
  let dT := deadCtx tail
  have hdT : CtxSplit dT dT dT := ctxSplit_dead_all tail
  refine .letPair (.cons (.right .diamond) (.cons (.right .bool) (.cons (.left (.tensor .word .word)) ht_drop)))
    (.varAffine rfl) ?_
  refine .matchWord (.cons (.right .word) (.cons (.left .word)
    (.cons (.right .diamond) (.cons (.right .bool) (.cons .dead hdT))))) (.varAffine rfl) ?_ ?_
  · refine .pair (.cons (.left .word) (.cons .dead
      (.cons (.left .diamond) (.cons (.left .bool) (.cons .dead hdT))))) ?_ .nil
    refine .cons (.cons (.right .word) (.cons .dead
        (.cons (.left .diamond) (.cons (.right .bool) (.cons .dead hdT)))))
      (.cons (.right .word) (.cons .dead (.cons .dead (.cons (.left .bool) (.cons .dead hdT)))))
      (.varAffine rfl) (.varAffine rfl) (.varAffine rfl)
  · refine .pair (.cons (.left .diamond) (.cons (.drop .bool) (.cons (.right .word)
      (.cons (.left .word) (.cons .dead (.cons (.left .diamond) (.cons (.left .bool) (.cons .dead hdT))))))))
      ?_ (.varAffine rfl)
    refine .cons (.cons (.right .diamond) (.cons .dead (.cons .dead (.cons (.right .word)
        (.cons .dead (.cons (.left .diamond) (.cons (.right .bool) (.cons .dead hdT))))))))
      (.cons (.right .diamond) (.cons .dead (.cons .dead (.cons (.right .word)
        (.cons .dead (.cons .dead (.cons (.right .bool) (.cons .dead hdT))))))))
      (.varAffine rfl) (.bLit true) ?_
    exact .cons (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons (.right .word)
        (.cons .dead (.cons .dead (.cons (.right .bool) (.cons .dead hdT))))))))
      (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word)
        (.cons .dead (.cons .dead (.cons (.left .bool) (.cons .dead hdT))))))))
      (.varAffine rfl) (.varAffine rfl) (.varAffine rfl)

/-- Initialize `CfgTy p.length` from input word `x` (`var 0`) and diamond pool `pool₀` (`var 1`),
constructing `CfgVal p.length (BinaryMachine.initial x) pool₁` with exact diamond conservation. -/
def initTapeLFPL (p : BinaryMachine.Program) : LFPLTerm :=
  .matchWord (.var 0)
    (.pair (.pair (natToStateTerm p.length 0) (.inl .unit)) (.pair (.pair .nil .nil) (.var 1)))
    (.letPair
      (.foldWord (.var 2) (.pair .nil (.cons (.var 0) (.bLit true) (.var 4))) encRightStepLFPL)
      (.pair (.pair (natToStateTerm p.length 0) (.inr (.var 3)))
        (.pair (.pair .nil (.var 0)) (.var 1))))

private theorem hasLFPLType_initTapeLFPL (p : BinaryMachine.Program) (Γ : Ctx) :
    HasLFPLType .firstOrder (.affine .word :: .affine .word :: deadCtx Γ)
      (initTapeLFPL p) (CfgTy p.length) := by
  have hd := ctxSplit_dead_all Γ
  refine .matchWord (.cons (.left .word) (.cons (.right .word) hd)) (.varAffine rfl) ?_ ?_
  · exact .pair (.cons .dead (.cons (.right .word) hd))
      (.pair (.cons .dead (.cons .dead hd)) (hasLFPLType_natToStateTerm p.length 0 _) (.inl .unit))
      (.pair (.cons .dead (.cons (.right .word) hd))
        (.pair (.cons .dead (.cons .dead hd)) .nil .nil) (.varAffine rfl))
  · refine .letPair (A := .word) (B := .word) (.cons (.left .diamond) (.cons (.right .bool)
      (.cons (.left .word) (.cons .dead (.cons (.left .word) hd))))) ?_ ?_
    · refine .foldWord rfl (.cons (.right .diamond) (.cons .dead (.cons (.left .word)
        (.cons .dead (.cons (.right .word) hd))))) (.varAffine rfl) ?_
        (hasLFPLType_encRightStepLFPL _)
      refine .pair (.cons (.right .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd)))))
        .nil ?_
      exact .cons (.cons (.left .diamond) (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd)))))
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons (.right .word) hd)))))
        (.varAffine rfl) (.bLit true) (.varAffine rfl)
    · exact .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.left .bool)
        (.cons .dead (.cons .dead (.cons .dead hd)))))))
        (.pair (.cons .dead (.cons .dead (.cons .dead (.cons (.right .bool)
          (.cons .dead (.cons .dead (.cons .dead hd)))))))
          (hasLFPLType_natToStateTerm p.length 0 _) (.inr (.varAffine rfl)))
        (.pair (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead hd)))))))
          (.pair (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead hd))))))) .nil (.varAffine rfl))
          (.varAffine rfl))

private theorem evalLFPL_initTapeLFPL (p : BinaryMachine.Program) (x pool0 : Word)
    (hpl : x.length ≤ pool0.length + 1) (ρ : List LFPLVal) :
    ∃ pool1 s,
      EvalLFPL (.word x :: .word pool0 :: ρ) (initTapeLFPL p)
        (CfgVal p.length (BinaryMachine.initial x) pool1) s ∧
      2 * (BinaryMachine.initial x).2.1.length +
          2 * (BinaryMachine.initial x).2.2.2.length + pool1.length =
        x.length + pool0.length ∧
      pool0.length - x.length ≤ pool1.length := by
  cases x with
  | nil =>
      obtain ⟨sq, hsq⟩ := evalLFPL_natToStateTerm p.length 0 (.word [] :: .word pool0 :: ρ)
      exact ⟨pool0, _, .matchNil (.var rfl)
        (.pair (.pair hsq (.inl .unit)) (.pair (.pair .nil .nil) (.var rfl))),
        by simp only [BinaryMachine.initial, List.map_nil, List.tail_nil, List.length_nil,
          Nat.mul_zero, Nat.zero_add],
        by simp only [List.length_nil, Nat.sub_zero, Nat.le_refl]⟩
  | cons b rest =>
      have hrest : rest.length ≤ (true :: pool0).length := by
        simp only [List.length_cons] at hpl ⊢; omega
      let ρ1 : List LFPLVal := .diamond :: .bool b :: .word rest :: .word (b :: rest) :: .word pool0 :: ρ
      have hfold : ∀ ws : Word, ws.length ≤ (true :: pool0).length →
          ∃ pl s,
            EvalFold ρ1 encRightStepLFPL ws (.pair (.word []) (.word (true :: pool0)))
              (.pair (.word (encHalf2 (ws.map some))) (.word pl)) s ∧
            pl.length = (true :: pool0).length - ws.length := by
        intro ws
        induction ws with
        | nil => intro _; exact ⟨true :: pool0, 0, .nil, rfl⟩
        | cons b' bs ih =>
            intro hle
            obtain ⟨pl, sf, hsf, hplen⟩ := ih (by simp only [List.length_cons] at hle ⊢; omega)
            have hpos : 1 ≤ pl.length := by simp only [List.length_cons] at hle hplen ⊢; omega
            rcases pl with _ | ⟨bp, pl'⟩
            · simp only [List.length_nil] at hpos; omega
            · refine ⟨pl', _, .cons hsf (.letPair (.var rfl) (.matchCons (.var rfl)
                (.pair (.cons (.var rfl) (.bLit true) (.cons (.var rfl) (.var rfl) (.var rfl)))
                  (.var rfl)))), ?_⟩
              simp only [List.length_cons] at hplen ⊢; omega
      obtain ⟨pool1, sf, hsf, hplen⟩ := hfold rest hrest
      obtain ⟨sq, hsq⟩ := evalLFPL_natToStateTerm p.length 0
        (.word (encHalf2 (rest.map some)) :: .word pool1 :: ρ1)
      refine ⟨pool1, _,
        .matchCons (.var rfl) (.letPair (.foldWord (.var rfl)
          (.pair .nil (.cons (.var rfl) (.bLit true) (.var rfl))) hsf)
          (.pair (.pair hsq (.inr (.var rfl))) (.pair (.pair .nil (.var rfl)) (.var rfl)))),
        ?_, ?_⟩
      · simp only [BinaryMachine.initial, List.map_cons, List.tail_cons, List.length_nil,
          List.length_map, List.length_cons] at hplen hrest ⊢
        omega
      · simp only [List.length_cons] at hplen hrest ⊢
        omega

private abbrev ExtAccTy : LFPLTy := .tensor (.tensor .bool .bool) (.tensor .word .word)

private def extStepLFPL : LFPLTerm :=
  .letPair (.var 2) <|
  .letPair (.var 0) <|
  .letPair (.var 3) <|
  .ifB (.var 2)
    (.ifB (.var 7)
      (.pair (.pair (.bLit false) (.bLit false))
        (.pair (.cons (.var 6) (.var 3) (.var 0)) (.var 1)))
      (.pair (.pair (.bLit false) (.bLit false))
        (.pair .nil (.cons (.var 6) (.bLit true) (reclaimWordLFPL 0 1)))))
    (.pair (.pair (.bLit true) (.var 7))
      (.pair (.var 0) (.cons (.var 6) (.bLit true) (.var 1))))

private theorem hasLFPLType_extStepLFPL (Γ : Ctx) :
    HasLFPLType .firstOrder
      (.affine .diamond :: .affine .bool :: .affine ExtAccTy :: scalarOnly Γ)
      extStepLFPL ExtAccTy := by
  let tail := scalarOnly Γ
  have ht_drop : CtxSplit tail (deadCtx tail) (deadCtx tail) := ctxSplit_drop_all tail
  let dT := deadCtx tail
  have hdT : CtxSplit dT dT dT := ctxSplit_dead_all tail
  refine .letPair (.cons (.right .diamond) (.cons (.right .bool) (.cons (.left ExtAccTy) ht_drop)))
    (.varAffine rfl) ?_
  refine .letPair (.cons (.left (.tensor .bool .bool)) (.cons (.right (.tensor .word .word))
    (.cons (.right .diamond) (.cons (.right .bool) (.cons .dead hdT))))) (.varAffine rfl) ?_
  refine .letPair (.cons (.right .bool) (.cons (.right .bool) (.cons .dead
    (.cons (.left (.tensor .word .word)) (.cons (.right .diamond) (.cons (.right .bool) (.cons .dead hdT)))))))
    (.varAffine rfl) ?_
  refine .ifB (.cons (.right .word) (.cons (.right .word) (.cons (.left .bool) (.cons (.right .bool)
    (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons (.right .bool) (.cons .dead hdT)))))))))
    (.varAffine rfl) ?_ ?_
  · refine .ifB (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.right .bool)
      (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons (.left .bool) (.cons .dead hdT)))))))))
      (.varAffine rfl) ?_ ?_
    · refine .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.right .bool)
        (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hdT)))))))))
          (.bLit false) (.bLit false)) ?_
      refine .pair (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons (.left .bool)
        (.cons .dead (.cons .dead (.cons (.left .diamond) (.cons .dead (.cons .dead hdT)))))))))
        ?_ (.varAffine rfl)
      exact .cons (.cons (.right .word) (.cons .dead (.cons .dead (.cons (.right .bool)
          (.cons .dead (.cons .dead (.cons (.left .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.cons (.right .word) (.cons .dead (.cons .dead (.cons (.left .bool)
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hdT)))))))))
        (.varAffine rfl) (.varAffine rfl) (.varAffine rfl)
    · refine .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.drop .bool)
        (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hdT)))))))))
          (.bLit false) (.bLit false)) ?_
      refine .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
        .nil ?_
      refine .cons (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons (.left .diamond) (.cons .dead (.cons .dead hdT)))))))))
        (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hdT)))))))))
        (.varAffine rfl) (.bLit true) ?_
      exact hasLFPLType_reclaimWord
        (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hdT))))))))) rfl rfl
  · refine .pair (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons (.drop .bool)
      (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons (.left .bool) (.cons .dead hdT)))))))))
      (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons (.right .bool) (.cons .dead hdT)))))))))
        (.bLit true) (.varAffine rfl)) ?_
    refine .pair (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons .dead
      (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))))
      (.varAffine rfl) ?_
    exact .cons (.cons .dead (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons (.left .diamond) (.cons .dead (.cons .dead hdT)))))))))
      (.cons .dead (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hdT)))))))))
      (.varAffine rfl) (.bLit true) (.varAffine rfl)

/-- Extract `(bmReadPrefix (cfg.head :: cfg.right), rem)` from a `CfgTy n` value (`var 0`),
reclaiming every left-tape cell, blank cell, and unused diamond into `rem` without loss. -/
def extractOutputLFPL : LFPLTerm :=
  .letPair (.var 0) <|
  .letPair (.var 0) <|
  .letPair (.var 3) <|
  .letPair (.var 0) <|
  .letIn (reclaimWordLFPL 0 3) <|
  .letPair
    (.foldWord (.var 2) (.pair (.pair (.bLit false) (.bLit false)) (.pair .nil (.var 0)))
      extStepLFPL) <|
  .letPair (.var 1) <|
  .caseSum (.var 10)
    (.pair .nil (reclaimWordLFPL 1 2))
    (.matchWord (.var 2)
      (.pair (.var 1) .nil)
      (.pair (.cons (.var 0) (.var 3) (.var 4)) (.var 2)))

private theorem hasLFPLType_extractOutputLFPL (n : Nat) (Γ : Ctx) :
    HasLFPLType .firstOrder (.affine (CfgTy n) :: deadCtx Γ)
      extractOutputLFPL (.tensor .word .word) := by
  have hd := ctxSplit_dead_all Γ
  refine .letPair (.cons (.left (CfgTy n)) hd) (.varAffine rfl) ?_
  refine .letPair (.cons (.left (.tensor (StateTy n) SymTy))
    (.cons (.right (.tensor (.tensor .word .word) .word)) (.cons .dead hd))) (.varAffine rfl) ?_
  refine .letPair (.cons (.drop (StateTy n)) (.cons (.right SymTy) (.cons .dead
    (.cons (.left (.tensor (.tensor .word .word) .word)) (.cons .dead hd))))) (.varAffine rfl) ?_
  refine .letPair (.cons (.left (.tensor .word .word)) (.cons (.right .word) (.cons .dead
    (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead hd))))))) (.varAffine rfl) ?_
  refine .letIn (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons (.left .word)
    (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead hd)))))))))
    (hasLFPLType_reclaimWord
      (.cons (.left .word) (.cons .dead (.cons .dead (.cons (.right .word)
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))))) rfl rfl) ?_
  refine .letPair (A := .tensor .bool .bool) (B := .tensor .word .word)
    (.cons (.left .word) (.cons .dead (.cons (.left .word) (.cons .dead (.cons .dead
      (.cons .dead (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead hd)))))))))) ?_ ?_
  · refine .foldWord rfl (.cons (.right .word) (.cons .dead (.cons (.left .word) (.cons .dead (.cons .dead
      (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))) (.varAffine rfl) ?_
      (hasLFPLType_extStepLFPL _)
    exact .pair (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))))))
      (.pair (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))))))
        (.bLit false) (.bLit false))
      (.pair (.cons (.right .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))))))
        .nil (.varAffine rfl))
  · refine .letPair (.cons (.drop (.tensor .bool .bool)) (.cons (.left (.tensor .word .word))
      (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
        (.cons (.right SymTy) (.cons .dead (.cons .dead (.cons .dead hd)))))))))))) (.varAffine rfl) ?_
    refine .caseSum (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead
      (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
        (.cons (.left SymTy) (.cons .dead (.cons .dead (.cons .dead hd))))))))))))))
      (.varAffine rfl) ?_ ?_
    · refine .pair (.cons (.drop .unit) (.cons (.right .word) (.cons (.right .word)
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
        .nil ?_
      exact hasLFPLType_reclaimWord
        (.cons .dead (.cons (.left .word) (.cons (.right .word)
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
        rfl rfl
    · refine .matchWord (.cons (.right .bool) (.cons (.right .word) (.cons (.left .word)
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
        (.varAffine rfl)
        (.pair (.cons (.drop .bool) (.cons (.left .word) (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd)))))))))))))))
          (.varAffine rfl) .nil) ?_
      refine .pair (.cons (.left .diamond) (.cons (.drop .bool) (.cons (.right .word)
        (.cons (.left .bool) (.cons (.left .word) (.cons .dead
          (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))))))))))))))
        ?_ (.varAffine rfl)
      exact .cons (.cons (.left .diamond) (.cons .dead (.cons .dead
          (.cons (.right .bool) (.cons (.right .word) (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
              (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))))))))))))))
        (.cons .dead (.cons .dead (.cons .dead
          (.cons (.left .bool) (.cons (.right .word) (.cons .dead
            (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead
              (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead hd))))))))))))))))))
        (.varAffine rfl) (.varAffine rfl) (.varAffine rfl)

private theorem evalLFPL_extractOutputLFPL (n : Nat) (cfg : BinaryMachine.Config) (pool : Word)
    (hpl : 1 ≤ pool.length) (ρ : List LFPLVal) :
    ∃ rem s,
      EvalLFPL (CfgVal n cfg pool :: ρ) extractOutputLFPL
        (.pair (.word (bmReadPrefix (cfg.2.2.1 :: cfg.2.2.2))) (.word rem)) s ∧
      (bmReadPrefix (cfg.2.2.1 :: cfg.2.2.2)).length + rem.length =
        2 * cfg.2.1.length + 2 * cfg.2.2.2.length + pool.length := by
  rcases cfg with ⟨q, L, hd, R⟩
  let ρA : List LFPLVal := .word (encHalf2 L) :: .word (encHalf2 R) ::
    .pair (.word (encHalf2 L)) (.word (encHalf2 R)) :: .word pool ::
    natToStateVal n q :: symToLFPL hd ::
    .pair (natToStateVal n q) (symToLFPL hd) ::
    .pair (.pair (.word (encHalf2 L)) (.word (encHalf2 R))) (.word pool) ::
    CfgVal n (q, L, hd, R) pool :: ρ
  obtain ⟨sL, hsL⟩ := evalLFPL_reclaimWord (ρ := ρA) (wIdx := 0) (accIdx := 3) (w := encHalf2 L)
    (acc := pool) rfl rfl
  let rem0 : Word := List.replicate (encHalf2 L).length true ++ pool
  have hrem0 : rem0.length = 2 * L.length + pool.length := by
    simp only [rem0, List.length_append, List.length_replicate, encHalf2_length]
  let ρB : List LFPLVal := .word rem0 :: ρA
  have hfoldR : ∀ Rs : List BinaryMachine.Symbol, ∃ rem1 s,
      EvalFold ρB extStepLFPL (encHalf2 Rs)
        (.pair (.pair (.bool false) (.bool false)) (.pair (.word []) (.word rem0)))
        (.pair (.pair (.bool false) (.bool false))
          (.pair (.word (bmReadPrefix Rs)) (.word rem1))) s ∧
      (bmReadPrefix Rs).length + rem1.length = 2 * Rs.length + rem0.length := by
    intro Rs
    induction Rs with
    | nil => exact ⟨rem0, 0, .nil, rfl⟩
    | cons sym rest ih =>
        obtain ⟨rem1, sf, hsf, hlen⟩ := ih
        cases sym with
        | none =>
            have hstep1 : EvalLFPL
                (.diamond :: .bool false ::
                  .pair (.pair (.bool false) (.bool false))
                    (.pair (.word (bmReadPrefix rest)) (.word rem1)) :: ρB)
                extStepLFPL
                (.pair (.pair (.bool true) (.bool false))
                  (.pair (.word (bmReadPrefix rest)) (.word (true :: rem1)))) _ :=
              .letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
                (.ifFalse (.var rfl)
                  (.pair (.pair (.bLit true) (.var rfl))
                    (.pair (.var rfl) (.cons (.var rfl) (.bLit true) (.var rfl)))))))
            obtain ⟨sr, hsr⟩ := evalLFPL_reclaimWord (wIdx := 0) (accIdx := 1)
              (w := bmReadPrefix rest) (acc := true :: rem1)
              (ρ := .word (bmReadPrefix rest) :: .word (true :: rem1) :: .bool true :: .bool false ::
                .pair (.bool true) (.bool false) ::
                .pair (.word (bmReadPrefix rest)) (.word (true :: rem1)) ::
                .diamond :: .bool false ::
                .pair (.pair (.bool true) (.bool false))
                  (.pair (.word (bmReadPrefix rest)) (.word (true :: rem1))) :: ρB)
              rfl rfl
            let rem2 : Word := true :: (List.replicate (bmReadPrefix rest).length true ++ true :: rem1)
            have hstep2 : EvalLFPL
                (.diamond :: .bool false ::
                  .pair (.pair (.bool true) (.bool false))
                    (.pair (.word (bmReadPrefix rest)) (.word (true :: rem1))) :: ρB)
                extStepLFPL
                (.pair (.pair (.bool false) (.bool false)) (.pair (.word []) (.word rem2))) _ :=
              .letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
                (.ifTrue (.var rfl) (.ifFalse (.var rfl)
                  (.pair (.pair (.bLit false) (.bLit false))
                    (.pair .nil (.cons (.var rfl) (.bLit true) hsr)))))))
            refine ⟨rem2, _, .cons (.cons hsf hstep1) hstep2, ?_⟩
            simp only [rem2, bmReadPrefix, List.length_cons, List.length_nil, List.length_append,
              List.length_replicate] at hlen ⊢
            omega
        | some b =>
            have hstep1 : EvalLFPL
                (.diamond :: .bool b ::
                  .pair (.pair (.bool false) (.bool false))
                    (.pair (.word (bmReadPrefix rest)) (.word rem1)) :: ρB)
                extStepLFPL
                (.pair (.pair (.bool true) (.bool b))
                  (.pair (.word (bmReadPrefix rest)) (.word (true :: rem1)))) _ :=
              .letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
                (.ifFalse (.var rfl)
                  (.pair (.pair (.bLit true) (.var rfl))
                    (.pair (.var rfl) (.cons (.var rfl) (.bLit true) (.var rfl)))))))
            have hstep2 : EvalLFPL
                (.diamond :: .bool true ::
                  .pair (.pair (.bool true) (.bool b))
                    (.pair (.word (bmReadPrefix rest)) (.word (true :: rem1))) :: ρB)
                extStepLFPL
                (.pair (.pair (.bool false) (.bool false))
                  (.pair (.word (b :: bmReadPrefix rest)) (.word (true :: rem1)))) _ :=
              .letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
                (.ifTrue (.var rfl) (.ifTrue (.var rfl)
                  (.pair (.pair (.bLit false) (.bLit false))
                    (.pair (.cons (.var rfl) (.var rfl) (.var rfl)) (.var rfl)))))))
            refine ⟨true :: rem1, _, .cons (.cons hsf hstep1) hstep2, ?_⟩
            simp only [bmReadPrefix, List.length_cons] at hlen ⊢
            omega
  obtain ⟨rem1, sR, hsR, hlenR⟩ := hfoldR R
  have hbase_f : EvalLFPL ρB
      (.pair (.pair (.bLit false) (.bLit false)) (.pair .nil (.var 0)))
      (.pair (.pair (.bool false) (.bool false)) (.pair (.word []) (.word rem0))) _ :=
    .pair (.pair (.bLit false) (.bLit false)) (.pair .nil (.var rfl))
  let ρC : List LFPLVal := .word (bmReadPrefix R) :: .word rem1 ::
    .pair (.bool false) (.bool false) :: .pair (.word (bmReadPrefix R)) (.word rem1) :: ρB
  cases hd with
  | none =>
      obtain ⟨so, hso⟩ := evalLFPL_reclaimWord (ρ := .unit :: ρC) (wIdx := 1) (accIdx := 2)
        (w := bmReadPrefix R) (acc := rem1) rfl rfl
      refine ⟨List.replicate (bmReadPrefix R).length true ++ rem1, _,
        .letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
          (.letIn hsL (.letPair (.foldWord (.var rfl) hbase_f hsR)
            (.letPair (.var rfl) (.caseInl (.var rfl) (.pair .nil hso)))))))), ?_⟩
      simp only [bmReadPrefix, List.length_nil, List.length_append, List.length_replicate] at hlenR ⊢
      omega
  | some b =>
      have hrem1_pos : 1 ≤ rem1.length := by
        have hle := bmReadPrefix_length_le R
        omega
      rcases rem1 with _ | ⟨br, rem2⟩
      · simp only [List.length_nil] at hrem1_pos; omega
      · refine ⟨rem2, _,
          .letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl) (.letPair (.var rfl)
            (.letIn hsL (.letPair (.foldWord (.var rfl) hbase_f hsR)
              (.letPair (.var rfl) (.caseInr (.var rfl)
                (.matchCons (.var rfl) (.pair (.cons (.var rfl) (.var rfl) (.var rfl)) (.var rfl)))))))))),
          ?_⟩
        simp only [bmReadPrefix, List.length_cons] at hlenR ⊢
        omega

/-- One fold step of the machine simulation: recycles the fold's fuel diamond `d` (`var 0`) onto
`cfg`'s pool (`pool ↦ true :: pool`) and executes `tickBM_LFPL p`. -/
def foldTickStepLFPL (p : BinaryMachine.Program) : LFPLTerm :=
  .letPair (.var 2) <|
  .letPair (.var 1) <|
  .letIn (.pair (.var 2) (.pair (.var 0) (.cons (.var 4) (.bLit true) (.var 1)))) <|
  tickBM_LFPL p

private theorem hasLFPLType_foldTickStepLFPL (p : BinaryMachine.Program) (Γ : Ctx) :
    HasLFPLType .firstOrder
      (.affine .diamond :: .affine .bool :: .affine (CfgTy p.length) :: scalarOnly Γ)
      (foldTickStepLFPL p) (CfgTy p.length) := by
  let tail := scalarOnly Γ
  have ht_drop : CtxSplit tail (deadCtx tail) (deadCtx tail) := ctxSplit_drop_all tail
  let dT := deadCtx tail
  have hdT : CtxSplit dT dT dT := ctxSplit_dead_all tail
  refine .letPair (.cons (.right .diamond) (.cons (.drop .bool) (.cons (.left (CfgTy p.length)) ht_drop)))
    (.varAffine rfl) ?_
  refine .letPair (.cons (.right (.tensor (StateTy p.length) SymTy))
    (.cons (.left (.tensor (.tensor .word .word) .word))
      (.cons (.right .diamond) (.cons .dead (.cons .dead hdT))))) (.varAffine rfl) ?_
  refine .letIn (A := CfgTy p.length) (.cons (.left (.tensor .word .word)) (.cons (.left .word)
    (.cons (.left (.tensor (StateTy p.length) SymTy)) (.cons .dead
      (.cons (.left .diamond) (.cons .dead (.cons .dead hdT))))))) ?_ ?_
  · refine .pair (.cons (.right (.tensor .word .word)) (.cons (.right .word)
      (.cons (.left (.tensor (StateTy p.length) SymTy)) (.cons .dead
        (.cons (.right .diamond) (.cons .dead (.cons .dead hdT))))))) (.varAffine rfl) ?_
    refine .pair (.cons (.left (.tensor .word .word)) (.cons (.right .word)
      (.cons .dead (.cons .dead (.cons (.right .diamond) (.cons .dead (.cons .dead hdT)))))))
      (.varAffine rfl) ?_
    exact .cons (.cons .dead (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons (.left .diamond) (.cons .dead (.cons .dead hdT)))))))
      (.cons .dead (.cons (.right .word) (.cons .dead (.cons .dead
        (.cons .dead (.cons .dead (.cons .dead hdT)))))))
      (.varAffine rfl) (.bLit true) (.varAffine rfl)
  · exact hasLFPLType_tickBM_LFPL p (.dead :: .dead :: .dead :: .dead :: .dead :: .dead :: .dead :: tail)

/-- Complete diamond-conserving `BinaryMachine → LFPL₁` simulator:
takes `(x, pad) : Word ⊗ Word` at `var 0`, splits `pad` into `(fuel, pool₀)` with
`fuel.length = pad.length / 4`, initializes `BinaryMachine.initial x`, runs `fuel.length` ticks
of `p`, and extracts `(bmReadPrefix (hd :: R), rem)` conserving every diamond cell. -/
def simBM_LFPL (p : BinaryMachine.Program) : LFPLTerm :=
  .letPair (.var 0) <|
  .letIn (.var 1) <|
  .letPair splitQuarterLFPL <|
  .letIn (.var 1) <|
  .letIn (.var 4) <|
  .letIn (initTapeLFPL p) <|
  .letIn (.foldWord (.var 3) (.var 0) (foldTickStepLFPL p)) <|
  extractOutputLFPL

/-- First-order `LFPL₁` typing certification of `simBM_LFPL p : Word ⊗ Word ⊢ Word ⊗ Word`. -/
theorem hasLFPLType_simBM_LFPL (p : BinaryMachine.Program) :
    HasLFPLType .firstOrder [.affine (.tensor .word .word)] (simBM_LFPL p) (.tensor .word .word) := by
  refine .letPair (.cons (.left (.tensor .word .word)) .nil) (.varAffine rfl) ?_
  refine .letIn (.cons (.right .word) (.cons (.left .word) (.cons .dead .nil))) (.varAffine rfl) ?_
  refine .letPair (.cons (.left .word) (.cons (.right .word) (.cons .dead (.cons .dead .nil))))
    (hasLFPLType_splitQuarterLFPL [.dead, .dead, .dead]) ?_
  refine .letIn (.cons (.right .word) (.cons (.left .word)
    (.cons .dead (.cons (.right .word) (.cons .dead (.cons .dead .nil)))))) (.varAffine rfl) ?_
  refine .letIn (.cons (.right .word) (.cons (.right .word) (.cons .dead (.cons .dead
    (.cons (.left .word) (.cons .dead (.cons .dead .nil))))))) (.varAffine rfl) ?_
  refine .letIn (.cons (.left .word) (.cons (.left .word) (.cons (.right .word)
    (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead .nil))))))))
    (hasLFPLType_initTapeLFPL p [.dead, .dead, .dead, .dead, .dead, .dead]) ?_
  refine .letIn (A := CfgTy p.length) (.cons (.left (CfgTy p.length)) (.cons .dead (.cons .dead
    (.cons (.left .word) (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead .nil)))))))))
    ?_ ?_
  · exact .foldWord (isFirstOrder_cfgTy p.length)
      (.cons (.right (CfgTy p.length)) (.cons .dead (.cons .dead (.cons (.left .word)
        (.cons .dead (.cons .dead (.cons .dead (.cons .dead (.cons .dead .nil)))))))))
      (.varAffine rfl) (.varAffine rfl) (hasLFPLType_foldTickStepLFPL p _)
  · exact hasLFPLType_extractOutputLFPL p.length
      [.dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead]

private theorem boundedRun_fst_succ (p : BinaryMachine.Program) (n : Nat) (c : BinaryMachine.Config) :
    (BinaryMachine.boundedRun p (n + 1) c).1 =
      (BinaryMachine.tick p ((BinaryMachine.boundedRun p n c).1, 0)).1 := by
  rw [BinaryMachine.boundedRun_succ]
  cases h : BinaryMachine.step p (BinaryMachine.boundedRun p n c).1 <;>
    simp only [BinaryMachine.tick, h]

/-- Exact evaluation theorem for `simBM_LFPL p`: for any input `x` and scratch word `pad` with
`2 * x.length + 8 ≤ pad.length`, `simBM_LFPL p` evaluates on `(x, pad)` to `(out, rem)` where
`out = bmReadPrefix (cfgFin.head :: cfgFin.right)` for `cfgFin = (boundedRun p (pad.length / 4) (initial x)).1`
and every diamond cell is conserved: `out.length + rem.length = x.length + pad.length`. -/
theorem evalLFPL_simBM_LFPL (p : BinaryMachine.Program) (x pad : Word)
    (hpad : 2 * x.length + 8 ≤ pad.length) :
    let cfgFin := (BinaryMachine.boundedRun p (pad.length / 4) (BinaryMachine.initial x)).1
    let out := bmReadPrefix (cfgFin.2.2.1 :: cfgFin.2.2.2)
    ∃ rem s,
      EvalLFPL [.pair (.word x) (.word pad)] (simBM_LFPL p) (.pair (.word out) (.word rem)) s ∧
      out.length + rem.length = x.length + pad.length := by
  let ρ0 : List LFPLVal := [.pair (.word x) (.word pad)]
  let ρ1 : List LFPLVal := .word pad :: .word x :: .word pad :: ρ0
  obtain ⟨fuel, pool0, sQ, hsQ, hflen, hp0len⟩ := evalLFPL_splitQuarterLFPL pad (.word x :: .word pad :: ρ0)
  have hx_le : x.length ≤ pool0.length + 1 := by omega
  let ρ2 : List LFPLVal := .word fuel :: .word pool0 :: ρ1
  let ρ3 : List LFPLVal := .word x :: .word pool0 :: .word fuel :: .word pool0 :: ρ1
  obtain ⟨pool1, sI, hsI, hconsI, hp1_ge⟩ := evalLFPL_initTapeLFPL p x pool0 hx_le ρ2
  have hp1_enough : fuel.length + 1 ≤ pool1.length := by omega
  let cfg0 := BinaryMachine.initial x
  let ρ4 : List LFPLVal := CfgVal p.length cfg0 pool1 :: ρ3
  have hfold : ∀ ws : Word, ws.length + 1 ≤ pool1.length →
      ∃ poolW sW,
        EvalFold ρ4 (foldTickStepLFPL p) ws (CfgVal p.length cfg0 pool1)
          (CfgVal p.length (BinaryMachine.boundedRun p ws.length cfg0).1 poolW) sW ∧
        2 * (BinaryMachine.boundedRun p ws.length cfg0).1.2.1.length +
            2 * (BinaryMachine.boundedRun p ws.length cfg0).1.2.2.2.length + poolW.length =
          x.length + pool0.length + ws.length ∧
        pool1.length - ws.length ≤ poolW.length := by
    intro ws
    induction ws with
    | nil =>
        intro _
        exact ⟨pool1, 0, .nil,
          by change 2 * cfg0.2.1.length + 2 * cfg0.2.2.2.length + pool1.length =
               x.length + pool0.length + 0
             omega,
          by simp only [List.length_nil, Nat.sub_zero, Nat.le_refl]⟩
    | cons b bs ih =>
        intro hws
        obtain ⟨poolM, sM, hsM, hconsM, hpM⟩ := ih (by simp only [List.length_cons] at hws; omega)
        have hplus_ge : 2 ≤ (true :: poolM).length := by
          simp only [List.length_cons] at hws ⊢; omega
        let cfgM := (BinaryMachine.boundedRun p bs.length cfg0).1
        let ρStep : List LFPLVal :=
          .pair (.word (encHalf2 cfgM.2.1)) (.word (encHalf2 cfgM.2.2.2)) :: .word poolM ::
          .pair (natToStateVal p.length cfgM.1) (symToLFPL cfgM.2.2.1) ::
          .pair (.pair (.word (encHalf2 cfgM.2.1)) (.word (encHalf2 cfgM.2.2.2))) (.word poolM) ::
          .diamond :: .bool b :: CfgVal p.length cfgM poolM :: ρ4
        obtain ⟨poolN, sT, hsT, hconsT, hdecT⟩ :=
          evalLFPL_tickBM_LFPL p cfgM (true :: poolM) hplus_ge ρStep
        obtain ⟨sStep, hstep⟩ : ∃ sStep,
            EvalLFPL (.diamond :: .bool b :: CfgVal p.length cfgM poolM :: ρ4)
              (foldTickStepLFPL p)
              (CfgVal p.length (BinaryMachine.boundedRun p (b :: bs).length cfg0).1 poolN) sStep := by
          rw [List.length_cons, boundedRun_fst_succ]
          exact ⟨_, .letPair (.var rfl) (.letPair (.var rfl)
            (.letIn (.pair (.var rfl) (.pair (.var rfl) (.cons (.var rfl) (.bLit true) (.var rfl))))
              hsT))⟩
        refine ⟨poolN, _, .cons hsM hstep, ?_, ?_⟩
        · rw [List.length_cons, boundedRun_fst_succ]
          dsimp only [cfgM] at hconsT
          simp only [List.length_cons] at hconsT ⊢
          omega
        · simp only [List.length_cons] at hdecT hws ⊢
          omega
  obtain ⟨poolF, sF, hsF, hconsF, hpF⟩ := hfold fuel hp1_enough
  have hpF_pos : 1 ≤ poolF.length := by omega
  let cfgFin := (BinaryMachine.boundedRun p (pad.length / 4) cfg0).1
  have hcfgF : (BinaryMachine.boundedRun p fuel.length cfg0).1 = cfgFin := by rw [hflen]
  rw [hcfgF] at hsF hconsF
  obtain ⟨rem, sE, hsE, hconsE⟩ :=
    evalLFPL_extractOutputLFPL p.length cfgFin poolF hpF_pos ρ4
  dsimp only [cfgFin, cfg0] at hconsE hconsF ⊢
  refine ⟨rem, _,
    .letPair (.var rfl) (.letIn (.var rfl) (.letPair hsQ (.letIn (.var rfl) (.letIn (.var rfl)
      (.letIn hsI (.letIn (.foldWord (.var rfl) (.var rfl) hsF) hsE)))))),
    ?_⟩
  omega

end DirectMachineSimulation

end PNP.HofmannLFPLCore

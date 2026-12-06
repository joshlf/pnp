/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Geometry of Interaction, Partial Involutions, Nilpotent Execution, & `Int(PInj)`

This module formalizes finite and arbitrary partial injections (`PInj`), partial involutions,
Girard's execution formula `EX(u, σ)` (*Studies in Logic and the Foundations of Mathematics*, 1989,
`doi:10.1016/S0049-237X(08)70271-4`), and the Abramsky–Haghverdi–Scott traced symmetric monoidal
category `Int(PInj)` (*Mathematical Structures in Computer Science*, 2002,
`doi:10.1017/S0960129502003730`).

## Main Contents

1. **Partial Injections & Partial Involutions (`Section 1`):**
   - `PInj α β`: constructive partial bijections storing `toFun : α → Option β`,
     `invFun : β → Option α`, and explicit mutual inverse laws `left_inv`, `right_inv`.
   - Category operations (`PInj.id`, `PInj.comp`), dagger involution (`PInj.symm`), zero
     morphism (`PInj.zero`), disjoint-union tensor (`PInj.sum`), and structural symmetric
     monoidal isomorphisms (`PInj.swap`, `PInj.assocSum`, `PInj.emptyLeft`).
   - `PartialInvolution α`: symmetric self-dual partial injections (`toPInj.invFun = toPInj.toFun`).
2. **Nilpotent Feedback Termination Guard & `execTrace` (`Section 2`):**
   - `feedbackIter f n u`: `n`-step internal feedback path along `U` in `PInj (X ⊕ U) (Y ⊕ U)`.
   - `IsNilpotentFeedback f k`: constructive nilpotency guard (`∀ u, feedbackIter f k u = none`,
     i.e., `u^k = 0`) guaranteeing finite excursion termination without classical search.
   - `execTrace f hk : PInj X Y`: constructive traced morphism proved invariant under excess fuel
     (`traceBounded_stabilizes`) and bijective on its defined domain via `feedbackIter_symm_iff`.
   - **Divergence Counterexamples:** explicit 2-state cycle `cycle2State` on `Fin 2` (checked via
     `decide` and proved non-nilpotent for all `k`) and an unbounded `Nat`-shift
     `shiftNatCounterexample` demonstrating non-termination without the nilpotency guard.
3. **Girard Execution Formula & Traced Monoidal Axioms (`Section 3`):**
   - `girardExec u σ k hk`: Girard's `EX(u, σ)` execution over a cut involution `σ`, proved
     equivalent to `execTrace (girardCutComposite u σ) hk` and characterized by unique finite
     excursion paths (`girardExec_toFun_eq_some_iff`).
   - Proofs of vanishing (empty & sum), superposing, yanking (`execTrace_yanking`), tightening, and
     sliding under explicit nilpotency bounds.
4. **Abramsky–Haghverdi–Scott `Int(PInj)` Construction (`Section 4`):**
   - `IntObj`, `IntHom`, `intId`, `intComp`, `intTensor`, `intDual`, and `intTrace` with identity
     and yanking laws.

## Attribution & Prior Art

Follows Girard (*Studies in Logic* 1989) and Abramsky–Haghverdi–Scott (*MSCS* 2002). Related
Lean 4 formalizations of the `Int` construction and excursion-style recursion appear in
`https://github.com/facebookresearch/atlas-lean` (`IntConstruction`) and
`https://github.com/cslib-community/cslib-frontier` (`ExcursionRecursion`).

All definitions and proofs in this module are strictly constructive (`0` `Classical.choice` axioms,
verified in `[propext]` / `[]`).
-/

set_option autoImplicit false

namespace PNP.GoIPartialInvolutionTraceCore

universe u₀ v₀ u_int

/-! ## Section 1: Partial Injections (`PInj`) & Partial Involutions -/

/-- A constructive partial bijection (partial injection) between `α` and `β`, storing both
forward and backward partial maps with mutual inverse proofs. -/
structure PInj (α : Type u₀) (β : Type v₀) : Type (max u₀ v₀) where
  -- Forward partial map from `α` to `Option β`.
  toFun : α → Option β
  -- Backward partial map from `β` to `Option α`.
  invFun : β → Option α
  -- Left-inverse witness: forward hits reverse back to the source.
  left_inv : ∀ a b, toFun a = some b → invFun b = some a
  -- Right-inverse witness: backward hits forward back to the target.
  right_inv : ∀ a b, invFun b = some a → toFun a = some b

namespace PInj

/-- Extensionality for `PInj`: equality of `toFun` determines equality of the partial bijection. -/
theorem ext {α β : Type _} {f g : PInj α β} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  have htf : f.toFun = g.toFun := funext h
  have hif : f.invFun = g.invFun := by
    funext b
    cases hfb : f.invFun b with
    | none =>
      cases hgb : g.invFun b with
      | none => rfl
      | some a =>
        have ha := g.right_inv a b hgb
        rw [← h a] at ha
        have contra := f.left_inv a b ha
        rw [hfb] at contra
        cases contra
    | some a =>
      have ha := f.right_inv a b hfb
      rw [h a] at ha
      exact (g.left_inv a b ha).symm
  cases f; cases g
  simp only [mk.injEq]
  exact ⟨htf, hif⟩

/-- Forward maps of a `PInj` are injective on their defined domain. -/
theorem toFun_inj {α β : Type _} (f : PInj α β) {a₁ a₂ : α} {b : β}
    (h₁ : f.toFun a₁ = some b) (h₂ : f.toFun a₂ = some b) : a₁ = a₂ := by
  have h1 := f.left_inv a₁ b h₁
  have h2 := f.left_inv a₂ b h₂
  rw [h1] at h2
  exact Option.some.inj h2

/-- Backward maps of a `PInj` are injective on their defined domain. -/
theorem invFun_inj {α β : Type _} (f : PInj α β) {a : α} {b₁ b₂ : β}
    (h₁ : f.invFun b₁ = some a) (h₂ : f.invFun b₂ = some a) : b₁ = b₂ := by
  have h1 := f.right_inv a b₁ h₁
  have h2 := f.right_inv a b₂ h₂
  rw [h1] at h2
  exact Option.some.inj h2

/-- Identity partial injection on `α`. -/
def id (α : Type _) : PInj α α where
  toFun := some
  invFun := some
  left_inv _ _ h := h.symm
  right_inv _ _ h := h.symm

/-- Empty (nowhere-defined) partial injection between `α` and `β`. -/
def zero (α β : Type _) : PInj α β where
  toFun _ := none
  invFun _ := none
  left_inv _ _ h := by cases h
  right_inv _ _ h := by cases h

/-- Dagger / reversal `f† : PInj β α` swapping forward and backward maps. -/
def symm {α β : Type _} (f : PInj α β) : PInj β α where
  toFun := f.invFun
  invFun := f.toFun
  left_inv b a h := f.right_inv a b h
  right_inv b a h := f.left_inv a b h

/-- Sequential composition `g ∘ f : PInj α γ` (`(f.toFun a).bind g.toFun`). -/
def comp {α β γ : Type _} (g : PInj β γ) (f : PInj α β) : PInj α γ where
  toFun a := (f.toFun a).bind g.toFun
  invFun c := (g.invFun c).bind f.invFun
  left_inv a c h := by
    cases hfa : f.toFun a with
    | none => simp [hfa] at h
    | some b =>
      simp only [hfa, Option.bind_some] at h
      rw [g.left_inv b c h, Option.bind_some, f.left_inv a b hfa]
  right_inv a c h := by
    cases hgc : g.invFun c with
    | none => simp [hgc] at h
    | some b =>
      simp only [hgc, Option.bind_some] at h
      rw [f.right_inv a b h, Option.bind_some, g.right_inv b c hgc]

/-- Disjoint-union monoidal product `f ⊕ g : PInj (α₁ ⊕ α₂) (β₁ ⊕ β₂)`. -/
def sum {α₁ α₂ β₁ β₂ : Type _} (f : PInj α₁ β₁) (g : PInj α₂ β₂) :
    PInj (α₁ ⊕ α₂) (β₁ ⊕ β₂) where
  toFun
    | .inl a => (f.toFun a).map Sum.inl
    | .inr a => (g.toFun a).map Sum.inr
  invFun
    | .inl b => (f.invFun b).map Sum.inl
    | .inr b => (g.invFun b).map Sum.inr
  left_inv a b h := by
    cases a with
    | inl a =>
      cases hfa : f.toFun a with
      | none => simp [hfa] at h
      | some b' =>
        simp only [hfa, Option.map_some, Option.some.injEq] at h
        subst h
        dsimp only
        rw [f.left_inv a b' hfa]
        rfl
    | inr a =>
      cases hga : g.toFun a with
      | none => simp [hga] at h
      | some b' =>
        simp only [hga, Option.map_some, Option.some.injEq] at h
        subst h
        dsimp only
        rw [g.left_inv a b' hga]
        rfl
  right_inv a b h := by
    cases b with
    | inl b =>
      cases hfb : f.invFun b with
      | none => simp [hfb] at h
      | some a' =>
        simp only [hfb, Option.map_some, Option.some.injEq] at h
        subst h
        dsimp only
        rw [f.right_inv a' b hfb]
        rfl
    | inr b =>
      cases hgb : g.invFun b with
      | none => simp [hgb] at h
      | some a' =>
        simp only [hgb, Option.map_some, Option.some.injEq] at h
        subst h
        dsimp only
        rw [g.right_inv a' b hgb]
        rfl

/-- Symmetry isomorphism `α ⊕ β ≃ β ⊕ α` in `PInj`. -/
def swap (α β : Type _) : PInj (α ⊕ β) (β ⊕ α) where
  toFun
    | .inl a => some (.inr a)
    | .inr b => some (.inl b)
  invFun
    | .inl b => some (.inr b)
    | .inr a => some (.inl a)
  left_inv x y h := by
    cases x <;> cases h <;> rfl
  right_inv x y h := by
    cases y <;> cases h <;> rfl

/-- Associativity isomorphism `(α ⊕ β) ⊕ γ ≃ α ⊕ (β ⊕ γ)` in `PInj`. -/
def assocSum (α β γ : Type _) : PInj ((α ⊕ β) ⊕ γ) (α ⊕ (β ⊕ γ)) where
  toFun
    | .inl (.inl a) => some (.inl a)
    | .inl (.inr b) => some (.inr (.inl b))
    | .inr c => some (.inr (.inr c))
  invFun
    | .inl a => some (.inl (.inl a))
    | .inr (.inl b) => some (.inl (.inr b))
    | .inr (.inr c) => some (.inr c)
  left_inv x y h := by
    rcases x with (a | b) | c <;> cases h <;> rfl
  right_inv x y h := by
    rcases y with a | (b | c) <;> cases h <;> rfl

/-- Left-unit isomorphism `Empty ⊕ α ≃ α` in `PInj`. -/
def emptyLeft (α : Type _) : PInj (Empty ⊕ α) α where
  toFun
    | .inl e => Empty.elim e
    | .inr a => some a
  invFun a := some (.inr a)
  left_inv x y h := by
    cases x with
    | inl e => exact Empty.elim e
    | inr a => cases h; rfl
  right_inv x y h := by cases h; rfl

/-- Left identity law for `PInj.comp`. -/
@[simp] theorem id_comp {α β : Type _} (f : PInj α β) : (PInj.id β).comp f = f := by
  apply ext; intro a
  dsimp only [comp, id]
  cases f.toFun a <;> rfl

/-- Right identity law for `PInj.comp`. -/
@[simp] theorem comp_id {α β : Type _} (f : PInj α β) : f.comp (PInj.id α) = f := by
  apply ext; intro a
  rfl

/-- Associativity law for `PInj.comp`. -/
theorem comp_assoc {α β γ δ : Type _} (h : PInj γ δ) (g : PInj β γ) (f : PInj α β) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  apply ext; intro a
  dsimp only [comp]
  cases f.toFun a <;> rfl

/-- Dagger is an involution: `(f.symm).symm = f`. -/
@[simp] theorem symm_symm {α β : Type _} (f : PInj α β) : f.symm.symm = f := by
  cases f; rfl

/-- Dagger fixes the identity morphism. -/
@[simp] theorem symm_id (α : Type _) : (PInj.id α).symm = PInj.id α := rfl

/-- Dagger is contravariant on composition: `(g ∘ f)† = f† ∘ g†`. -/
theorem symm_comp {α β γ : Type _} (g : PInj β γ) (f : PInj α β) :
    (g.comp f).symm = f.symm.comp g.symm := rfl

/-- Functoriality of `⊕` on identities. -/
@[simp] theorem sum_id (α β : Type _) : (PInj.id α).sum (PInj.id β) = PInj.id (α ⊕ β) := by
  apply ext; intro x; cases x <;> rfl

/-- Functoriality of `⊕` on composition: `(g₁ ⊕ g₂) ∘ (f₁ ⊕ f₂) = (g₁ ∘ f₁) ⊕ (g₂ ∘ f₂)`. -/
theorem sum_comp {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type _}
    (g₁ : PInj β₁ γ₁) (g₂ : PInj β₂ γ₂) (f₁ : PInj α₁ β₁) (f₂ : PInj α₂ β₂) :
    (g₁.sum g₂).comp (f₁.sum f₂) = (g₁.comp f₁).sum (g₂.comp f₂) := by
  apply ext; intro x
  dsimp only [comp, sum]
  cases x with
  | inl a =>
    cases h1 : f₁.toFun a <;> simp [h1]
  | inr a =>
    cases h2 : f₂.toFun a <;> simp [h2]

/-- Symmetry is self-inverse: `swap β α ∘ swap α β = id`. -/
@[simp] theorem swap_swap (α β : Type _) :
    (PInj.swap β α).comp (PInj.swap α β) = PInj.id (α ⊕ β) := by
  apply ext; intro x; cases x <;> rfl

/-- Symmetry has dagger `(swap α β)† = swap β α`. -/
@[simp] theorem symm_swap (α β : Type _) : (PInj.swap α β).symm = PInj.swap β α := by
  apply ext; intro x; cases x <;> rfl

/-- Lift a total bijection `(f, g)` into `PInj α β`. -/
def ofEquiv {α β : Type _} (f : α → β) (g : β → α)
    (hl : ∀ a, g (f a) = a) (hr : ∀ b, f (g b) = b) : PInj α β where
  toFun a := some (f a)
  invFun b := some (g b)
  left_inv a b h := by cases h; rw [hl a]
  right_inv a b h := by cases h; rw [hr b]

end PInj

/-- A partial involution on `α` is a self-dual partial injection (`u.symm = u`, equivalently
`u.toFun a = some b → u.toFun b = some a`). -/
structure PartialInvolution (α : Type _) : Type _ where
  -- Underlying partial injection on `α`.
  toPInj : PInj α α
  -- Self-duality law: backward and forward partial maps coincide.
  symm_eq : toPInj.invFun = toPInj.toFun

/-- Every `PartialInvolution` satisfies `toFun a = some b → toFun b = some a`. -/
theorem PartialInvolution.involutive {α : Type _} (u : PartialInvolution α) {a b : α}
    (h : u.toPInj.toFun a = some b) : u.toPInj.toFun b = some a := by
  rw [← u.symm_eq]
  exact u.toPInj.left_inv a b h

/-- Build a `PartialInvolution α` from a symmetric partial map `f : α → Option α`. -/
def PartialInvolution.mkOfSymm {α : Type _} (f : α → Option α)
    (hsymm : ∀ a b, f a = some b → f b = some a) : PartialInvolution α where
  toPInj :=
    { toFun := f
      invFun := f
      left_inv := hsymm
      right_inv := fun a b h => hsymm b a h }
  symm_eq := rfl

/-! ## Section 2: Nilpotent Feedback Guard, `execTrace`, & Divergence Counterexamples -/

/-- Single-step internal feedback transition along `U` for `f : PInj (X ⊕ U) (Y ⊕ U)`. -/
def feedbackMap {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) (u : U) : Option U :=
  match f.toFun (.inr u) with
  | some (.inr u') => some u'
  | _ => none

/-- `n`-fold iterate of the internal feedback map along `U`. -/
def feedbackIter {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) : Nat → U → Option U
  | 0, u => some u
  | n + 1, u => (feedbackIter f n u).bind (feedbackMap f)

/-- Stepping one additional feedback edge from the start (`feedbackIter f (n + 1)`). -/
theorem feedbackIter_succ_left {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) (n : Nat) (u : U) :
    feedbackIter f (n + 1) u = (feedbackMap f u).bind (feedbackIter f n) := by
  induction n generalizing u with
  | zero =>
    dsimp only [feedbackIter]
    change feedbackMap f u = (feedbackMap f u).bind some
    cases feedbackMap f u <;> rfl
  | succ n ih =>
    change (feedbackIter f (n + 1) u).bind (feedbackMap f) = _
    rw [ih u]
    cases feedbackMap f u <;> rfl

/-- Exact duality of feedback paths under dagger reversal: `f` reaches `uₙ` from `u₀` in `n`
feedback steps iff `f.symm` reaches `u₀` from `uₙ` in `n` feedback steps. -/
theorem feedbackIter_symm_iff {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) :
    ∀ (n : Nat) (u₀ uₙ : U),
      feedbackIter f n u₀ = some uₙ ↔ feedbackIter f.symm n uₙ = some u₀
  | 0, u₀, uₙ => by
    simp [feedbackIter, eq_comm]
  | n + 1, u₀, uₙ => by
    rw [feedbackIter_succ_left]
    constructor
    · intro h
      cases hfm : feedbackMap f u₀ with
      | none => simp [hfm] at h
      | some u₁ =>
        simp only [hfm, Option.bind_some] at h
        have hstep : feedbackMap f.symm u₁ = some u₀ := by
          dsimp only [feedbackMap] at hfm ⊢
          cases hf : f.toFun (.inr u₀) with
          | none => simp [hf] at hfm
          | some out =>
            cases out with
            | inl y => simp [hf] at hfm
            | inr u' =>
              simp only [hf, Option.some.injEq] at hfm
              have hinv := f.left_inv (.inr u₀) (.inr u') hf
              cases hfm
              change (match f.invFun (.inr u₁) with | some (.inr u'') => some u'' | _ => none) = _
              rw [hinv]
        have ih := (feedbackIter_symm_iff f n u₁ uₙ).mp h
        dsimp only [feedbackIter]
        rw [ih, Option.bind_some, hstep]
    · intro h
      dsimp only [feedbackIter] at h
      cases hprev : feedbackIter f.symm n uₙ with
      | none => simp [hprev] at h
      | some u₁ =>
        simp only [hprev, Option.bind_some] at h
        have hstep : feedbackMap f u₀ = some u₁ := by
          dsimp only [feedbackMap] at h ⊢
          cases hf : f.symm.toFun (.inr u₁) with
          | none => simp [hf] at h
          | some out =>
            cases out with
            | inl x => simp [hf] at h
            | inr u' =>
              simp only [hf, Option.some.injEq] at h
              cases h
              have hfw := f.right_inv (.inr u₀) (.inr u₁) hf
              rw [hfw]
        rw [hstep, Option.bind_some]
        exact (feedbackIter_symm_iff f n u₁ uₙ).mpr hprev

/-- Constructive nilpotency termination guard (`u^k = 0`): every internal feedback path along
`U` terminates strictly within `< k` internal transitions. -/
def IsNilpotentFeedback {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) (k : Nat) : Prop :=
  ∀ u : U, feedbackIter f k u = none

/-- Nilpotency is preserved symmetrically under dagger reversal `f.symm`. -/
theorem isNilpotentFeedback_symm_iff {X Y U : Type _}
    (f : PInj (X ⊕ U) (Y ⊕ U)) (k : Nat) :
    IsNilpotentFeedback f k ↔ IsNilpotentFeedback f.symm k := by
  constructor
  · intro hk uₙ
    cases h : feedbackIter f.symm k uₙ with
    | none => rfl
    | some u₀ =>
      have hf := (feedbackIter_symm_iff f k u₀ uₙ).mpr h
      rw [hk u₀] at hf
      cases hf
  · intro hk u₀
    cases h : feedbackIter f k u₀ with
    | none => rfl
    | some uₙ =>
      have hs := (feedbackIter_symm_iff f k u₀ uₙ).mp h
      rw [hk uₙ] at hs
      cases hs

/-- Once `feedbackIter f k u = none`, all longer iterates `m ≥ k` also evaluate to `none`. -/
theorem feedbackIter_eq_none_of_le {X Y U : Type _} {f : PInj (X ⊕ U) (Y ⊕ U)}
    {k m : Nat} (hle : k ≤ m) {u : U} (hk : feedbackIter f k u = none) :
    feedbackIter f m u = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← Nat.add_assoc]
    dsimp only [feedbackIter]
    rw [ih, Option.bind_none]

/-- Bounded internal trace starting from feedback port `u : U` with step budget `fuel`. -/
def traceFromU {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) : Nat → U → Option Y
  | 0, _ => none
  | fuel + 1, u =>
    match f.toFun (.inr u) with
    | none => none
    | some (.inl y) => some y
    | some (.inr u') => traceFromU f fuel u'

/-- Bounded trace starting from input port `x : X` with step budget `fuel` on `U`. -/
def traceBounded {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) (fuel : Nat) (x : X) : Option Y :=
  match f.toFun (.inl x) with
  | none => none
  | some (.inl y) => some y
  | some (.inr u) => traceFromU f fuel u

/-- Characterization of `traceFromU f fuel u = some y` in terms of `feedbackIter`: there exists
a path length `n < fuel` reaching `uₙ` whose next `f`-step exits to `.inl y`. -/
theorem traceFromU_eq_some_iff {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) :
    ∀ (fuel : Nat) (u : U) (y : Y),
      traceFromU f fuel u = some y ↔
        ∃ n < fuel, ∃ uₙ : U, feedbackIter f n u = some uₙ ∧ f.toFun (.inr uₙ) = some (.inl y)
  | 0, u, y => by
    simp [traceFromU]
  | fuel + 1, u, y => by
    dsimp only [traceFromU]
    cases hf : f.toFun (.inr u) with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨n, _, uₙ, hiter, hnext⟩
        cases n with
        | zero =>
          simp only [feedbackIter, Option.some.injEq] at hiter
          subst hiter; rw [hf] at hnext; cases hnext
        | succ n =>
          rw [feedbackIter_succ_left] at hiter
          simp [feedbackMap, hf] at hiter
    | some out =>
      cases out with
      | inl y' =>
        simp only [Option.some.injEq]
        constructor
        · intro hy; subst hy; exact ⟨0, Nat.zero_lt_succ fuel, u, rfl, hf⟩
        · rintro ⟨n, _, uₙ, hiter, hnext⟩
          cases n with
          | zero =>
            simp only [feedbackIter, Option.some.injEq] at hiter
            subst hiter; rw [hf] at hnext; cases hnext; rfl
          | succ n =>
            rw [feedbackIter_succ_left] at hiter
            simp [feedbackMap, hf] at hiter
      | inr u' =>
        rw [traceFromU_eq_some_iff f fuel u' y]
        constructor
        · rintro ⟨n, hn, uₙ, hiter, hnext⟩
          refine ⟨n + 1, Nat.succ_lt_succ hn, uₙ, ?_, hnext⟩
          rw [feedbackIter_succ_left]
          simp [feedbackMap, hf, hiter]
        · rintro ⟨n, hn, uₙ, hiter, hnext⟩
          cases n with
          | zero =>
            simp only [feedbackIter, Option.some.injEq] at hiter
            subst hiter; rw [hf] at hnext; cases hnext
          | succ n =>
            rw [feedbackIter_succ_left] at hiter
            simp only [feedbackMap, hf, Option.bind_some] at hiter
            exact ⟨n, Nat.lt_of_succ_lt_succ hn, uₙ, hiter, hnext⟩

/-- Under `IsNilpotentFeedback f k`, any `traceFromU` exit requires `< k` feedback steps. -/
theorem traceFromU_lt_of_nilpotent {X Y U : Type _} {f : PInj (X ⊕ U) (Y ⊕ U)} {k : Nat}
    (hk : IsNilpotentFeedback f k) {fuel : Nat} {u : U} {y : Y}
    (h : traceFromU f fuel u = some y) :
    ∃ n < k, ∃ uₙ : U, feedbackIter f n u = some uₙ ∧ f.toFun (.inr uₙ) = some (.inl y) := by
  obtain ⟨n, _, uₙ, hiter, hnext⟩ := (traceFromU_eq_some_iff f fuel u y).mp h
  refine ⟨n, ?_, uₙ, hiter, hnext⟩
  cases Nat.lt_or_ge n k with
  | inl hlt => exact hlt
  | inr hle =>
    have hnone := feedbackIter_eq_none_of_le hle (hk u)
    rw [hnone] at hiter
    cases hiter

/-- Under `IsNilpotentFeedback f k`, `traceFromU f` stabilizes at budget `k`. -/
theorem traceFromU_stabilizes {X Y U : Type _} {f : PInj (X ⊕ U) (Y ⊕ U)} {k : Nat}
    (hk : IsNilpotentFeedback f k) (fuel : Nat) (hf : k ≤ fuel) (u : U) :
    traceFromU f fuel u = traceFromU f k u := by
  cases h : traceFromU f k u with
  | some y =>
    obtain ⟨n, hn, uₙ, hiter, hnext⟩ := (traceFromU_eq_some_iff f k u y).mp h
    exact (traceFromU_eq_some_iff f fuel u y).mpr ⟨n, Nat.lt_of_lt_of_le hn hf, uₙ, hiter, hnext⟩
  | none =>
    cases hf_res : traceFromU f fuel u with
    | none => rfl
    | some y =>
      obtain ⟨n, hn, uₙ, hiter, hnext⟩ := traceFromU_lt_of_nilpotent hk hf_res
      have hk_some := (traceFromU_eq_some_iff f k u y).mpr ⟨n, hn, uₙ, hiter, hnext⟩
      rw [h] at hk_some
      cases hk_some

/-- Under `IsNilpotentFeedback f k`, `traceBounded f` stabilizes at budget `k`. -/
theorem traceBounded_stabilizes {X Y U : Type _} {f : PInj (X ⊕ U) (Y ⊕ U)} {k : Nat}
    (hk : IsNilpotentFeedback f k) (fuel : Nat) (hf : k ≤ fuel) (x : X) :
    traceBounded f fuel x = traceBounded f k x := by
  dsimp only [traceBounded]
  cases f.toFun (.inl x) with
  | none => rfl
  | some out =>
    cases out with
    | inl y => rfl
    | inr u => exact traceFromU_stabilizes hk fuel hf u

/-- Characterization of `traceBounded f k x = some y` via either direct 0-step exit or an internal
feedback excursion of length `n < k`. -/
theorem traceBounded_eq_some_iff {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) (k : Nat) (x : X)
    (y : Y) :
    traceBounded f k x = some y ↔
      f.toFun (.inl x) = some (.inl y) ∨
        ∃ u₀ : U, ∃ n < k, ∃ uₙ : U,
          f.toFun (.inl x) = some (.inr u₀) ∧
          feedbackIter f n u₀ = some uₙ ∧
          f.toFun (.inr uₙ) = some (.inl y) := by
  dsimp only [traceBounded]
  cases hf : f.toFun (.inl x) with
  | none =>
    simp
  | some out =>
    cases out with
    | inl y' =>
      simp [eq_comm]
    | inr u₀ =>
      rw [traceFromU_eq_some_iff]
      constructor
      · intro ⟨n, hn, uₙ, hiter, hnext⟩
        exact Or.inr ⟨u₀, n, hn, uₙ, rfl, hiter, hnext⟩
      · rintro (h | ⟨u₀', n, hn, uₙ, heq, hiter, hnext⟩)
        · cases h
        · cases heq
          exact ⟨n, hn, uₙ, hiter, hnext⟩

/-- Exact reversibility connecting `traceBounded f k` and `traceBounded f.symm k` under
`IsNilpotentFeedback f k`. -/
theorem traceBounded_left_inv {X Y U : Type _} {f : PInj (X ⊕ U) (Y ⊕ U)} {k : Nat}
    (_hk : IsNilpotentFeedback f k) {x : X} {y : Y}
    (h : traceBounded f k x = some y) :
    traceBounded f.symm k y = some x := by
  rcases (traceBounded_eq_some_iff f k x y).mp h with hdir | ⟨u₀, n, hn, uₙ, hx, hiter, hy⟩
  · exact (traceBounded_eq_some_iff f.symm k y x).mpr (Or.inl (f.left_inv (.inl x) (.inl y) hdir))
  · refine (traceBounded_eq_some_iff f.symm k y x).mpr (Or.inr ⟨uₙ, n, hn, u₀, ?_, ?_, ?_⟩)
    · exact f.left_inv (.inr uₙ) (.inl y) hy
    · exact (feedbackIter_symm_iff f n u₀ uₙ).mp hiter
    · exact f.left_inv (.inl x) (.inr u₀) hx

/-- **Constructive Traced Partial Injection (`execTrace`):**
Given `f : PInj (X ⊕ U) (Y ⊕ U)` and an explicit nilpotency witness `hk : IsNilpotentFeedback f k`,
constructs the traced morphism `Tr^U_{X,Y}(f) : PInj X Y` terminating constructively in `≤ k`
feedback steps. -/
def execTrace {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) {k : Nat}
    (hk : IsNilpotentFeedback f k) : PInj X Y where
  toFun := traceBounded f k
  invFun := traceBounded f.symm k
  left_inv _ _ h := traceBounded_left_inv hk h
  right_inv _ _ h :=
    traceBounded_left_inv ((isNilpotentFeedback_symm_iff f k).mp hk) h

/-- Dagger commutes with `execTrace`: `(execTrace f hk)† = execTrace f† hk'`. -/
theorem symm_execTrace {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) {k : Nat}
    (hk : IsNilpotentFeedback f k) :
    (execTrace f hk).symm = execTrace f.symm ((isNilpotentFeedback_symm_iff f k).mp hk) :=
  rfl

/-- `execTrace` is independent of the chosen nilpotency bound `k`. -/
theorem execTrace_bound_indep {X Y U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) {k₁ k₂ : Nat}
    (hk₁ : IsNilpotentFeedback f k₁) (hk₂ : IsNilpotentFeedback f k₂) :
    execTrace f hk₁ = execTrace f hk₂ := by
  apply PInj.ext; intro x
  rcases Nat.le_total k₁ k₂ with hle | hle
  · exact (traceBounded_stabilizes hk₁ k₂ hle x).symm
  · exact traceBounded_stabilizes hk₂ k₁ hle x

/-! ### Mandatory Counterexamples: Non-Nilpotent Feedback Divergence -/

/-- Explicit 2-state cycle partial injection on `X = Fin 1`, `Y = Fin 1`, `U = Fin 2`:
`inl 0 ↦ none` while the feedback loop swaps `inr 0 ↔ inr 1` (`u² = id` on `Fin 2`). -/
def cycle2State : PInj (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) where
  toFun
    | .inl _ => none
    | .inr ⟨0, _⟩ => some (.inr ⟨1, by decide⟩)
    | .inr ⟨1, _⟩ => some (.inr ⟨0, by decide⟩)
  invFun
    | .inl _ => none
    | .inr ⟨0, _⟩ => some (.inr ⟨1, by decide⟩)
    | .inr ⟨1, _⟩ => some (.inr ⟨0, by decide⟩)
  left_inv a b h := by
    rcases a with ⟨x, hx⟩ | ⟨u, hu⟩
    · simp at h
    · match u, hu with
      | 0, _ => cases h; rfl
      | 1, _ => cases h; rfl
  right_inv a b h := by
    rcases b with ⟨y, hy⟩ | ⟨u, hu⟩
    · simp at h
    · match u, hu with
      | 0, _ => cases h; rfl
      | 1, _ => cases h; rfl

/-- Computable decision procedure checking whether `f : PInj (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m)` is
`k`-nilpotent on `Fin m`. -/
def isNilpotentFeedbackFin {m : Nat}
    (f : PInj (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m)) (k : Nat) : Bool :=
  (List.finRange m).all fun u => (feedbackIter f k u).isNone

/-- Concrete `decide` witness showing `cycle2State` fails `4`-nilpotency (`u⁴ ≠ 0`). -/
theorem cycle2State_not_nilpotent_4_decide : isNilpotentFeedbackFin cycle2State 4 = false := by
  decide

/-- Concrete `decide` witness showing `cycle2State` returns to state `0` after 2 feedback steps. -/
theorem cycle2State_period2_decide :
    feedbackIter cycle2State 2 ⟨0, by decide⟩ = some ⟨0, by decide⟩ := by
  decide

/-- `cycle2State` oscillates between `0` and `1` forever: even steps give `some 0`, odd steps give
`some 1`. -/
theorem cycle2State_oscillates :
    ∀ n : Nat,
      feedbackIter cycle2State n ⟨0, by decide⟩ =
        some (if n % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [feedbackIter]
    rw [ih, Option.bind_some]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, feedbackMap, cycle2State]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, feedbackMap, cycle2State]

/-- **Counterexample Theorem (`cycle2State`):** `cycle2State` satisfies NO nilpotency bound `k`
(`¬ ∃ k, IsNilpotentFeedback cycle2State k`). -/
theorem cycle2State_non_nilpotent : ¬ ∃ k : Nat, IsNilpotentFeedback cycle2State k := by
  rintro ⟨k, hk⟩
  have h1 := hk ⟨0, by decide⟩
  have h2 := cycle2State_oscillates k
  rw [h1] at h2
  cases h2

/-- Unbounded `Nat`-shift partial injection `Fin 1 ⊕ Nat → Fin 1 ⊕ Nat`: sends `.inl 0 ↦ .inr 0`
and `.inr n ↦ .inr (n + 1)`, causing an infinite non-terminating forward excursion from `.inl 0`. -/
def shiftNatCounterexample : PInj (Fin 1 ⊕ Nat) (Fin 1 ⊕ Nat) where
  toFun
    | .inl _ => some (.inr 0)
    | .inr n => some (.inr (n + 1))
  invFun
    | .inl _ => none
    | .inr 0 => some (.inl ⟨0, by decide⟩)
    | .inr (n + 1) => some (.inr n)
  left_inv a b h := by
    rcases a with ⟨x, hx⟩ | n
    · match x, hx with
      | 0, _ => cases h; rfl
    · cases h; rfl
  right_inv a b h := by
    rcases b with ⟨y, hy⟩ | n
    · cases h
    · cases n with
      | zero =>
        cases h; rfl
      | succ n =>
        cases h; rfl

/-- In `shiftNatCounterexample`, every `k`-step feedback iterate starting at `0` reaches `some k`,
so `traceBounded shiftNatCounterexample fuel 0 = none` for every fuel budget `fuel`. -/
theorem shiftNatCounterexample_diverges :
    (∀ k : Nat, feedbackIter shiftNatCounterexample k 0 = some k) ∧
    (¬ ∃ k : Nat, IsNilpotentFeedback shiftNatCounterexample k) ∧
    (∀ fuel : Nat, traceBounded shiftNatCounterexample fuel ⟨0, by decide⟩ = none) := by
  have hiter : ∀ k : Nat, feedbackIter shiftNatCounterexample k 0 = some k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [feedbackIter]
      rw [ih]
      rfl
  refine ⟨hiter, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have h1 := hk 0
    rw [hiter k] at h1
    cases h1
  · intro fuel
    cases hres : traceBounded shiftNatCounterexample fuel ⟨0, by decide⟩ with
    | none => rfl
    | some y =>
      obtain hdir | ⟨_, _, _, _, _, _, hnext⟩ :=
        (traceBounded_eq_some_iff shiftNatCounterexample fuel ⟨0, by decide⟩ y).mp hres
      · simp [shiftNatCounterexample] at hdir
      · simp [shiftNatCounterexample] at hnext

/-! ## Section 3: Girard Execution Formula `EX(u, σ)` & Traced Monoidal Axioms -/

/-- Cut-wired composite of an operator `u : PInj (X ⊕ U) (Y ⊕ U)` and a cut involution
`σ : PartialInvolution U`: external `Y` outputs exit directly, while internal `U` outputs are
routed through `σ`. -/
def girardCutComposite {X Y U : Type _} (u : PInj (X ⊕ U) (Y ⊕ U))
    (σ : PartialInvolution U) : PInj (X ⊕ U) (Y ⊕ U) :=
  ((PInj.id Y).sum σ.toPInj).comp u

/-- Girard's execution formula `EX(u, σ)` evaluated constructively under nilpotency
`IsNilpotentFeedback (girardCutComposite u σ) k`. -/
def girardExec {X Y U : Type _} (u : PInj (X ⊕ U) (Y ⊕ U)) (σ : PartialInvolution U)
    (k : Nat) (hk : IsNilpotentFeedback (girardCutComposite u σ) k) : PInj X Y :=
  execTrace (girardCutComposite u σ) hk

/-- Exact path characterization of Girard's execution formula `EX(u, σ) = ∑ u (σ u)^n` under
nilpotency: `(girardExec u σ k hk).toFun x = some y` iff either `u` immediately outputs `y`
(`n = 0`) or a unique feedback chain of `n < k` alternating `(σ ∘ u)` steps reaches `y`. -/
theorem girardExec_toFun_eq_some_iff {X Y U : Type _} (u : PInj (X ⊕ U) (Y ⊕ U))
    (σ : PartialInvolution U) (k : Nat)
    (hk : IsNilpotentFeedback (girardCutComposite u σ) k) (x : X) (y : Y) :
    (girardExec u σ k hk).toFun x = some y ↔
      u.toFun (.inl x) = some (.inl y) ∨
        ∃ u₀ : U, ∃ n < k, ∃ uₙ : U,
          (girardCutComposite u σ).toFun (.inl x) = some (.inr u₀) ∧
          feedbackIter (girardCutComposite u σ) n u₀ = some uₙ ∧
          u.toFun (.inr uₙ) = some (.inl y) := by
  dsimp only [girardExec, execTrace]
  rw [traceBounded_eq_some_iff]
  have h0 : (girardCutComposite u σ).toFun (.inl x) = some (.inl y) ↔
      u.toFun (.inl x) = some (.inl y) := by
    dsimp only [girardCutComposite, PInj.comp, PInj.sum, PInj.id]
    cases hu : u.toFun (.inl x) with
    | none => simp
    | some out =>
      cases out with
      | inl y' => simp
      | inr u' =>
        cases hsig : σ.toPInj.toFun u' <;> simp
  have h1 : ∀ uₙ : U, (girardCutComposite u σ).toFun (.inr uₙ) = some (.inl y) ↔
      u.toFun (.inr uₙ) = some (.inl y) := by
    intro uₙ
    dsimp only [girardCutComposite, PInj.comp, PInj.sum, PInj.id]
    cases hu : u.toFun (.inr uₙ) with
    | none => simp
    | some out =>
      cases out with
      | inl y' => simp
      | inr u' =>
        cases hsig : σ.toPInj.toFun u' <;> simp
  constructor
  · rintro (h | ⟨u₀, n, hn, uₙ, hx, hiter, hy⟩)
    · exact Or.inl (h0.mp h)
    · exact Or.inr ⟨u₀, n, hn, uₙ, hx, hiter, (h1 uₙ).mp hy⟩
  · rintro (h | ⟨u₀, n, hn, uₙ, hx, hiter, hy⟩)
    · exact Or.inl (h0.mpr h)
    · exact Or.inr ⟨u₀, n, hn, uₙ, hx, hiter, (h1 uₙ).mpr hy⟩

/-- Every `f : PInj (X ⊕ Empty) (Y ⊕ Empty)` is trivially `0`-nilpotent (`IsNilpotentFeedback f 0`). -/
theorem isNilpotentFeedback_empty {X Y : Type _} (f : PInj (X ⊕ Empty) (Y ⊕ Empty)) :
    IsNilpotentFeedback f 0 :=
  fun e => Empty.elim e

/-- Extract the direct `X → Y` component of `PInj (X ⊕ Empty) (Y ⊕ Empty)`. -/
def stripEmpty {X Y : Type _} (f : PInj (X ⊕ Empty) (Y ⊕ Empty)) : PInj X Y where
  toFun x := match f.toFun (.inl x) with
    | some (.inl y) => some y
    | some (.inr e) => Empty.elim e
    | none => none
  invFun y := match f.invFun (.inl y) with
    | some (.inl x) => some x
    | some (.inr e) => Empty.elim e
    | none => none
  left_inv x y h := by
    cases hf : f.toFun (.inl x) with
    | none => simp [hf] at h
    | some out =>
      cases out with
      | inl y' =>
        simp only [hf, Option.some.injEq] at h
        subst h
        rw [f.left_inv (.inl x) (.inl y') hf]
      | inr e => exact Empty.elim e
  right_inv x y h := by
    cases hf : f.invFun (.inl y) with
    | none => simp [hf] at h
    | some out =>
      cases out with
      | inl x' =>
        simp only [hf, Option.some.injEq] at h
        subst h
        rw [f.right_inv (.inl x') (.inl y) hf]
      | inr e => exact Empty.elim e

/-- **Traced Monoidal Axiom — Vanishing I (`U = Empty`):**
Tracing over `Empty` requires zero feedback steps and coincides with `stripEmpty`. -/
theorem execTrace_vanishing_empty {X Y : Type _} (f : PInj (X ⊕ Empty) (Y ⊕ Empty)) :
    execTrace f (isNilpotentFeedback_empty f) = stripEmpty f := by
  apply PInj.ext; intro x
  dsimp only [execTrace, traceBounded, stripEmpty]
  cases hf : f.toFun (.inl x) with
  | none => rfl
  | some out =>
    cases out with
    | inl y => rfl
    | inr e => exact Empty.elim e

/-- `PInj.swap X X` is `1`-nilpotent because every `.inr x` exits directly to `.inl x`. -/
theorem isNilpotentFeedback_swap (X : Type _) : IsNilpotentFeedback (PInj.swap X X) 1 := by
  intro x
  rfl

/-- **Traced Monoidal Axiom — Yanking:**
`Tr^X_{X,X}(swap X X) = id X`. -/
theorem execTrace_yanking (X : Type _) :
    execTrace (PInj.swap X X) (isNilpotentFeedback_swap X) = PInj.id X := by
  apply PInj.ext; intro x
  rfl

/-- Helper lifting `f : PInj (X ⊕ U) (Y ⊕ U)` and `g : PInj Z W` to
`PInj ((X ⊕ Z) ⊕ U) ((Y ⊕ W) ⊕ U)` via `(id ⊕ swap)`. -/
def superposeLift {X Y Z W U : Type _} (f : PInj (X ⊕ U) (Y ⊕ U)) (g : PInj Z W) :
    PInj ((X ⊕ Z) ⊕ U) ((Y ⊕ W) ⊕ U) where
  toFun
    | .inl (.inl x) =>
      match f.toFun (.inl x) with
      | none => none
      | some (.inl y) => some (.inl (.inl y))
      | some (.inr u) => some (.inr u)
    | .inl (.inr z) => (g.toFun z).map (fun w => .inl (.inr w))
    | .inr u =>
      match f.toFun (.inr u) with
      | none => none
      | some (.inl y) => some (.inl (.inl y))
      | some (.inr u') => some (.inr u')
  invFun
    | .inl (.inl y) =>
      match f.invFun (.inl y) with
      | none => none
      | some (.inl x) => some (.inl (.inl x))
      | some (.inr u) => some (.inr u)
    | .inl (.inr w) => (g.invFun w).map (fun z => .inl (.inr z))
    | .inr u =>
      match f.invFun (.inr u) with
      | none => none
      | some (.inl x) => some (.inl (.inl x))
      | some (.inr u') => some (.inr u')
  left_inv a b h := by
    rcases a with (x | z) | u
    · cases hf : f.toFun (.inl x) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl y =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.left_inv (.inl x) (.inl y) hf]
        | inr u =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.left_inv (.inl x) (.inr u) hf]
    · cases hg : g.toFun z with
      | none => simp [hg] at h
      | some w =>
        simp only [hg, Option.map_some, Option.some.injEq] at h; subst h
        dsimp only; rw [g.left_inv z w hg]; rfl
    · cases hf : f.toFun (.inr u) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl y =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.left_inv (.inr u) (.inl y) hf]
        | inr u' =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.left_inv (.inr u) (.inr u') hf]
  right_inv a b h := by
    rcases b with (y | w) | u
    · cases hf : f.invFun (.inl y) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl x =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.right_inv (.inl x) (.inl y) hf]
        | inr u =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.right_inv (.inr u) (.inl y) hf]
    · cases hg : g.invFun w with
      | none => simp [hg] at h
      | some z =>
        simp only [hg, Option.map_some, Option.some.injEq] at h; subst h
        dsimp only; rw [g.right_inv z w hg]; rfl
    · cases hf : f.invFun (.inr u) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl x =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.right_inv (.inl x) (.inr u) hf]
        | inr u' =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.right_inv (.inr u') (.inr u) hf]

/-- Superposing preserves nilpotency bounds identically. -/
theorem isNilpotentFeedback_superposeLift {X Y Z W U : Type _}
    {f : PInj (X ⊕ U) (Y ⊕ U)} (g : PInj Z W) {k : Nat}
    (hk : IsNilpotentFeedback f k) :
    IsNilpotentFeedback (superposeLift f g) k := by
  have hiter : ∀ n u, feedbackIter (superposeLift f g) n u = feedbackIter f n u := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ n ih =>
      intro u
      dsimp only [feedbackIter]
      rw [ih u]
      cases feedbackIter f n u with
      | none => rfl
      | some u' =>
        simp only [Option.bind_some]
        dsimp only [feedbackMap, superposeLift]
        cases f.toFun (.inr u') with
        | none => rfl
        | some out =>
          cases out with
          | inl y => rfl
          | inr u'' => rfl
  intro u
  rw [hiter k u, hk u]

/-- **Traced Monoidal Axiom — Superposing:**
`Tr^U(superposeLift f g) = (Tr^U f) ⊕ g`. -/
theorem execTrace_superposing {X Y Z W U : Type _}
    (f : PInj (X ⊕ U) (Y ⊕ U)) (g : PInj Z W) {k : Nat}
    (hk : IsNilpotentFeedback f k) :
    execTrace (superposeLift f g) (isNilpotentFeedback_superposeLift g hk) =
      (execTrace f hk).sum g := by
  have hfrom : ∀ fuel u,
      traceFromU (superposeLift f g) fuel u = (traceFromU f fuel u).map Sum.inl := by
    intro fuel
    induction fuel with
    | zero => intro u; rfl
    | succ fuel ih =>
      intro u
      dsimp only [traceFromU, superposeLift]
      cases hf : f.toFun (.inr u) with
      | none => rfl
      | some out =>
        cases out with
        | inl y => rfl
        | inr u' => exact ih u'
  apply PInj.ext
  intro x
  cases x with
  | inl x =>
    dsimp only [execTrace, traceBounded, PInj.sum, superposeLift]
    cases hf : f.toFun (.inl x) with
    | none => rfl
    | some out =>
      cases out with
      | inl y => rfl
      | inr u => exact hfrom k u
  | inr z =>
    dsimp only [execTrace, traceBounded, PInj.sum, superposeLift]
    cases hg : g.toFun z with
    | none => rfl
    | some w => rfl

/-- Tightening retains the same nilpotency bound `k`, because the outer `h` and `g` morphisms do
not touch the feedback wire `U`. -/
theorem isNilpotentFeedback_tighten {X' X Y Y' U : Type _}
    (h : PInj Y Y') (f : PInj (X ⊕ U) (Y ⊕ U)) (g : PInj X' X) {k : Nat}
    (hk : IsNilpotentFeedback f k) :
    IsNilpotentFeedback ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U)))) k := by
  have hiter : ∀ n u,
      feedbackIter ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U)))) n u =
        feedbackIter f n u := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ n ih =>
      intro u
      dsimp only [feedbackIter]
      rw [ih u]
      cases feedbackIter f n u with
      | none => rfl
      | some u' =>
        simp only [Option.bind_some]
        dsimp only [feedbackMap, PInj.comp, PInj.sum, PInj.id]
        simp only [Option.map_some, Option.bind_some]
        cases f.toFun (.inr u') with
        | none => rfl
        | some out =>
          cases out with
          | inl y =>
            simp only [Option.bind_some]
            cases h.toFun y <;> rfl
          | inr u'' => rfl
  intro u
  rw [hiter k u, hk u]

/-- **Traced Monoidal Axiom — Tightening (Naturality):**
`h ∘ (Tr^U f) ∘ g = Tr^U((h ⊕ id_U) ∘ f ∘ (g ⊕ id_U))`. -/
theorem execTrace_tightening {X' X Y Y' U : Type _}
    (h : PInj Y Y') (f : PInj (X ⊕ U) (Y ⊕ U)) (g : PInj X' X) {k : Nat}
    (hk : IsNilpotentFeedback f k) :
    h.comp ((execTrace f hk).comp g) =
      execTrace ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U))))
        (isNilpotentFeedback_tighten h f g hk) := by
  have hfrom : ∀ fuel u,
      traceFromU ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U)))) fuel u =
        (traceFromU f fuel u).bind h.toFun := by
    intro fuel
    induction fuel with
    | zero => intro u; rfl
    | succ fuel ih =>
      intro u
      dsimp only [traceFromU, PInj.comp, PInj.sum, PInj.id]
      simp only [Option.map_some, Option.bind_some]
      cases f.toFun (.inr u) with
      | none => rfl
      | some out =>
        cases out with
        | inl y =>
          simp only [Option.bind_some]
          cases h.toFun y <;> rfl
        | inr u' =>
          simp only [Option.bind_some]
          exact ih u'
  apply PInj.ext; intro x'
  change ((g.toFun x').bind (traceBounded f k)).bind h.toFun =
    traceBounded ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U)))) k x'
  have hcomp_inl : ∀ z, ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U)))).toFun (.inl z) =
      (g.toFun z).bind fun x => (f.toFun (.inl x)).bind fun
        | .inl y => (h.toFun y).map Sum.inl
        | .inr u => some (.inr u) := by
    intro z
    dsimp only [PInj.comp, PInj.sum, PInj.id]
    cases g.toFun z with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some]
  rw [show traceBounded ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U)))) k x' =
      match ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U)))).toFun (.inl x') with
      | none => none
      | some (.inl y) => some y
      | some (.inr u) =>
        traceFromU ((h.sum (PInj.id U)).comp (f.comp (g.sum (PInj.id U)))) k u from rfl]
  rw [hcomp_inl]
  cases g.toFun x' with
  | none => rfl
  | some x =>
    dsimp only [traceBounded, Option.bind_some]
    cases f.toFun (.inl x) with
    | none => rfl
    | some out =>
      cases out with
      | inl y =>
        simp only [Option.bind_some]
        cases h.toFun y <;> rfl
      | inr u =>
        simp only [Option.bind_some]
        exact (hfrom k u).symm

/-- Reassociate a nested trace morphism `PInj ((X ⊕ U₁) ⊕ U₂) ((Y ⊕ U₁) ⊕ U₂)` into
`PInj (X ⊕ (U₁ ⊕ U₂)) (Y ⊕ (U₁ ⊕ U₂))` for Vanishing II. -/
def reassocTrace {X Y U₁ U₂ : Type _}
    (f : PInj ((X ⊕ U₁) ⊕ U₂) ((Y ⊕ U₁) ⊕ U₂)) :
    PInj (X ⊕ (U₁ ⊕ U₂)) (Y ⊕ (U₁ ⊕ U₂)) :=
  ((PInj.assocSum Y U₁ U₂).comp f).comp (PInj.assocSum X U₁ U₂).symm


/-- Helper predicate: for Vanishing II, tracing `U₂` out of `f` yields a nilpotent morphism on
`U₁`, and the combined `reassocTrace f` is nilpotent on `U₁ ⊕ U₂` when `f` has bounded internal
feedback paths. Here we prove **Vanishing II** directly when the inner trace `execTrace f hk2` is
nilpotent with bound `k1` and every excursion through `U₁ ⊕ U₂` terminates within `K`. -/
theorem execTrace_vanishing_sum {X Y U₁ U₂ : Type _}
    (f : PInj ((X ⊕ U₁) ⊕ U₂) ((Y ⊕ U₁) ⊕ U₂))
    {k2 k1 K : Nat}
    (hk2 : IsNilpotentFeedback f k2)
    (hk1 : IsNilpotentFeedback (execTrace f hk2) k1)
    (hK : IsNilpotentFeedback (reassocTrace f) K) :
    execTrace (execTrace f hk2) hk1 = execTrace (reassocTrace f) hK := by
  have hre_inl : ∀ x, (reassocTrace f).toFun (.inl x) =
      match f.toFun (.inl (.inl x)) with
      | none => none
      | some (.inl (.inl y)) => some (.inl y)
      | some (.inl (.inr u1)) => some (.inr (.inl u1))
      | some (.inr u2) => some (.inr (.inr u2)) := by
    intro x
    dsimp only [reassocTrace, PInj.comp, PInj.assocSum, PInj.symm]
    simp only [Option.bind_some]
    cases f.toFun (.inl (.inl x)) with
    | none => rfl
    | some out =>
      rcases out with (y | u1) | u2 <;> rfl
  have hre_u1 : ∀ u1, (reassocTrace f).toFun (.inr (.inl u1)) =
      match f.toFun (.inl (.inr u1)) with
      | none => none
      | some (.inl (.inl y)) => some (.inl y)
      | some (.inl (.inr u1')) => some (.inr (.inl u1'))
      | some (.inr u2) => some (.inr (.inr u2)) := by
    intro u1
    dsimp only [reassocTrace, PInj.comp, PInj.assocSum, PInj.symm]
    simp only [Option.bind_some]
    cases f.toFun (.inl (.inr u1)) with
    | none => rfl
    | some out =>
      rcases out with (y | u1') | u2 <;> rfl
  have hre_u2 : ∀ u2, (reassocTrace f).toFun (.inr (.inr u2)) =
      match f.toFun (.inr u2) with
      | none => none
      | some (.inl (.inl y)) => some (.inl y)
      | some (.inl (.inr u1)) => some (.inr (.inl u1))
      | some (.inr u2') => some (.inr (.inr u2')) := by
    intro u2
    dsimp only [reassocTrace, PInj.comp, PInj.assocSum, PInj.symm]
    simp only [Option.bind_some]
    cases f.toFun (.inr u2) with
    | none => rfl
    | some out =>
      rcases out with (y | u1) | u2' <;> rfl
  have hfromU2 : ∀ fuel2 u2 y,
      traceFromU f fuel2 u2 = some (.inl y) →
        ∃ fuelR, traceFromU (reassocTrace f) fuelR (.inr u2) = some y := by
    intro fuel2
    induction fuel2 with
    | zero => intro u2 y h; cases h
    | succ fuel2 ih =>
      intro u2 y h
      dsimp only [traceFromU] at h
      cases hf : f.toFun (.inr u2) with
      | none => simp [hf] at h
      | some out =>
        rcases out with (y' | u1') | u2'
        · simp only [hf, Option.some.injEq] at h
          cases h
          refine ⟨1, ?_⟩
          dsimp only [traceFromU]; rw [hre_u2 u2, hf]
        · simp [hf] at h
        · simp only [hf] at h
          obtain ⟨fuelR, hR⟩ := ih u2' y h
          refine ⟨fuelR + 1, ?_⟩
          dsimp only [traceFromU]; rw [hre_u2 u2, hf]; exact hR
  have hfromU2_iter : ∀ fuel2 u2 u1,
      traceFromU f fuel2 u2 = some (.inr u1) →
        ∃ n, feedbackIter (reassocTrace f) n (.inr u2) = some (.inl u1) := by
    intro fuel2
    induction fuel2 with
    | zero => intro u2 u1 h; cases h
    | succ fuel2 ih =>
      intro u2 u1 h
      dsimp only [traceFromU] at h
      cases hf : f.toFun (.inr u2) with
      | none => simp [hf] at h
      | some out =>
        rcases out with (y' | u1') | u2'
        · simp [hf] at h
        · simp only [hf, Option.some.injEq] at h; cases h
          exact ⟨1, by simp [feedbackIter, feedbackMap, hre_u2, hf]⟩
        · simp only [hf] at h
          obtain ⟨n, hn⟩ := ih u2' u1 h
          refine ⟨n + 1, ?_⟩
          rw [feedbackIter_succ_left]
          simp [feedbackMap, hre_u2, hf, hn]
  have hiter_append : ∀ n1 n2 (a b c : U₁ ⊕ U₂),
      feedbackIter (reassocTrace f) n1 a = some b →
      feedbackIter (reassocTrace f) n2 b = some c →
      feedbackIter (reassocTrace f) (n1 + n2) a = some c := by
    intro n1 n2 a b c h1 h2
    induction n1 generalizing a b with
    | zero =>
      simp only [feedbackIter, Option.some.injEq] at h1
      cases h1; rw [Nat.zero_add]; exact h2
    | succ n1 ih =>
      rw [feedbackIter_succ_left] at h1
      cases hm : feedbackMap (reassocTrace f) a with
      | none => simp [hm] at h1
      | some a1 =>
        simp only [hm, Option.bind_some] at h1
        rw [Nat.succ_add, feedbackIter_succ_left, hm, Option.bind_some]
        exact ih a1 b h1 h2
  have hiter_fromU1 : ∀ fuel1 u1 y,
      traceFromU (execTrace f hk2) fuel1 u1 = some y →
        ∃ n, ∃ w : U₁ ⊕ U₂,
          feedbackIter (reassocTrace f) n (.inl u1) = some w ∧
          (reassocTrace f).toFun (.inr w) = some (.inl y) := by
    intro fuel1
    induction fuel1 with
    | zero => intro u1 y h; cases h
    | succ fuel1 ih =>
      intro u1 y h
      dsimp only [traceFromU] at h
      cases hf1 : (execTrace f hk2).toFun (.inr u1) with
      | none => simp [hf1] at h
      | some out =>
        cases out with
        | inl y' =>
          simp only [hf1, Option.some.injEq] at h; subst h
          dsimp only [execTrace, traceBounded] at hf1
          cases hfu1 : f.toFun (.inl (.inr u1)) with
          | none => simp [hfu1] at hf1
          | some out2 =>
            rcases out2 with (y'' | u1'') | u2
            · simp only [hfu1, Option.some.injEq] at hf1; cases hf1
              exact ⟨0, .inl u1, rfl, by rw [hre_u1, hfu1]⟩
            · simp [hfu1] at hf1
            · simp only [hfu1] at hf1
              obtain ⟨n2, hn2, u2ₙ, hiter2, hnext2⟩ := (traceFromU_eq_some_iff f k2 u2 (.inl y')).mp hf1
              have hiter_re : ∀ m u₀ uₙ, feedbackIter f m u₀ = some uₙ →
                  feedbackIter (reassocTrace f) m (.inr u₀) = some (.inr uₙ) := by
                intro m
                induction m with
                | zero => intro u₀ uₙ hm; simp only [feedbackIter, Option.some.injEq] at hm; subst hm; rfl
                | succ m ihm =>
                  intro u₀ uₙ hm
                  rw [feedbackIter_succ_left] at hm ⊢
                  cases hfm : feedbackMap f u₀ with
                  | none => simp [hfm] at hm
                  | some u1' =>
                    simp only [hfm, Option.bind_some] at hm
                    dsimp only [feedbackMap] at hfm ⊢
                    cases hfu0 : f.toFun (.inr u₀) with
                    | none => simp [hfu0] at hfm
                    | some o0 =>
                      cases o0 with
                      | inl _ => simp [hfu0] at hfm
                      | inr u1'' =>
                        simp only [hfu0, Option.some.injEq] at hfm; cases hfm
                        rw [hre_u2, hfu0, Option.bind_some]
                        exact ihm u1' uₙ hm
              have hstep0 : feedbackMap (reassocTrace f) (.inl u1) = some (.inr u2) := by
                dsimp only [feedbackMap]; rw [hre_u1, hfu1]
              have hr1 : feedbackIter (reassocTrace f) (1 + n2) (.inl u1) = some (.inr u2ₙ) :=
                hiter_append 1 n2 (.inl u1) (.inr u2) (.inr u2ₙ)
                  (by simp [feedbackIter, hstep0]) (hiter_re n2 u2 u2ₙ hiter2)
              exact ⟨1 + n2, .inr u2ₙ, hr1, by rw [hre_u2, hnext2]⟩
        | inr u1' =>
          simp only [hf1] at h
          obtain ⟨n, w, hiter_w, hnext_w⟩ := ih u1' y h
          dsimp only [execTrace, traceBounded] at hf1
          cases hfu1 : f.toFun (.inl (.inr u1)) with
          | none => simp [hfu1] at hf1
          | some out2 =>
            rcases out2 with (y'' | u1'') | u2
            · simp [hfu1] at hf1
            · simp only [hfu1, Option.some.injEq] at hf1; cases hf1
              have hstep0 : feedbackIter (reassocTrace f) 1 (.inl u1) = some (.inl u1') := by
                simp [feedbackIter, feedbackMap, hre_u1, hfu1]
              exact ⟨1 + n, w, hiter_append 1 n (.inl u1) (.inl u1') w hstep0 hiter_w, hnext_w⟩
            · simp only [hfu1] at hf1
              obtain ⟨m2, hm2⟩ := hfromU2_iter k2 u2 u1' hf1
              have hstep0 : feedbackIter (reassocTrace f) 1 (.inl u1) = some (.inr u2) := by
                simp [feedbackIter, feedbackMap, hre_u1, hfu1]
              exact ⟨1 + m2 + n, w,
                hiter_append (1 + m2) n (.inl u1) (.inl u1') w
                  (hiter_append 1 m2 (.inl u1) (.inr u2) (.inl u1') hstep0 hm2) hiter_w,
                hnext_w⟩
  have hre_to_nested : ∀ fuelR w y,
      traceFromU (reassocTrace f) fuelR w = some y →
        match w with
        | .inl u1 => traceFromU (execTrace f hk2) k1 u1 = some y
        | .inr u2 =>
          match traceFromU f k2 u2 with
          | none => False
          | some (.inl y') => y' = y
          | some (.inr u1) => traceFromU (execTrace f hk2) k1 u1 = some y := by
    intro fuelR
    induction fuelR with
    | zero => intro w y h; cases h
    | succ fuelR ih =>
      intro w y h
      cases w with
      | inl u1 =>
        dsimp only [traceFromU] at h
        rw [hre_u1] at h
        cases hfu1 : f.toFun (.inl (.inr u1)) with
        | none => simp [hfu1] at h
        | some out =>
          rcases out with (y' | u1') | u2
          · simp only [hfu1, Option.some.injEq] at h; subst h
            have hstep : (execTrace f hk2).toFun (.inr u1) = some (.inl y') := by
              dsimp only [execTrace, traceBounded]; rw [hfu1]
            exact (traceFromU_eq_some_iff (execTrace f hk2) k1 u1 y').mpr
              (by
                by_cases hk1z : k1 = 0
                · subst hk1z; have hfalse := hk1 u1; cases hfalse
                · exact ⟨0, Nat.pos_of_ne_zero hk1z, u1, rfl, hstep⟩)
          · simp only [hfu1] at h
            have ih1 := ih (.inl u1') y h
            have hstep : (execTrace f hk2).toFun (.inr u1) = some (.inr u1') := by
              dsimp only [execTrace, traceBounded]; rw [hfu1]
            have htrace : traceFromU (execTrace f hk2) (k1 + 1) u1 = some y := by
              dsimp only [traceFromU]; rw [hstep]; exact ih1
            rwa [traceFromU_stabilizes hk1 (k1 + 1) (Nat.le_succ k1) u1] at htrace
          · simp only [hfu1] at h
            have ih2 := ih (.inr u2) y h
            cases htu2 : traceFromU f k2 u2 with
            | none => simp [htu2] at ih2
            | some out2 =>
              cases out2 with
              | inl y' =>
                simp only [htu2] at ih2; subst ih2
                have hstep : (execTrace f hk2).toFun (.inr u1) = some (.inl y') := by
                  dsimp only [execTrace, traceBounded]; rw [hfu1]; exact htu2
                by_cases hk1z : k1 = 0
                · subst hk1z; have hfalse := hk1 u1; cases hfalse
                · exact (traceFromU_eq_some_iff (execTrace f hk2) k1 u1 y').mpr
                    ⟨0, Nat.pos_of_ne_zero hk1z, u1, rfl, hstep⟩
              | inr u1' =>
                simp only [htu2] at ih2
                have hstep : (execTrace f hk2).toFun (.inr u1) = some (.inr u1') := by
                  dsimp only [execTrace, traceBounded]; rw [hfu1]; exact htu2
                have htrace : traceFromU (execTrace f hk2) (k1 + 1) u1 = some y := by
                  dsimp only [traceFromU]; rw [hstep]; exact ih2
                rwa [traceFromU_stabilizes hk1 (k1 + 1) (Nat.le_succ k1) u1] at htrace
      | inr u2 =>
        dsimp only [traceFromU] at h
        rw [hre_u2] at h
        cases hfu2 : f.toFun (.inr u2) with
        | none => simp [hfu2] at h
        | some out =>
          rcases out with (y' | u1') | u2'
          · simp only [hfu2, Option.some.injEq] at h; subst h
            have htu2 : traceFromU f (k2 + 1) u2 = some (.inl y') := by
              dsimp only [traceFromU]; rw [hfu2]
            rw [traceFromU_stabilizes hk2 (k2 + 1) (Nat.le_succ k2) u2] at htu2
            simp [htu2]
          · simp only [hfu2] at h
            have ih1 := ih (.inl u1') y h
            have htu2 : traceFromU f (k2 + 1) u2 = some (.inr u1') := by
              dsimp only [traceFromU]; rw [hfu2]
            rw [traceFromU_stabilizes hk2 (k2 + 1) (Nat.le_succ k2) u2] at htu2
            simp [htu2, ih1]
          · simp only [hfu2] at h
            have ih2 := ih (.inr u2') y h
            cases htu2' : traceFromU f k2 u2' with
            | none => simp [htu2'] at ih2
            | some res =>
              have htu2 : traceFromU f (k2 + 1) u2 = some res := by
                dsimp only [traceFromU]; rw [hfu2]; exact htu2'
              rw [traceFromU_stabilizes hk2 (k2 + 1) (Nat.le_succ k2) u2] at htu2
              simp only [htu2'] at ih2
              dsimp only
              rw [htu2]
              exact ih2
  apply PInj.ext; intro x
  cases hleft : (execTrace (execTrace f hk2) hk1).toFun x with
  | none =>
    cases hright : (execTrace (reassocTrace f) hK).toFun x with
    | none => rfl
    | some y =>
      exfalso
      change traceBounded (reassocTrace f) K x = some y at hright
      dsimp only [traceBounded] at hright
      rw [hre_inl] at hright
      cases hfx : f.toFun (.inl (.inl x)) with
      | none => simp [hfx] at hright
      | some out =>
        rcases out with (y' | u1) | u2
        · simp only [hfx, Option.some.injEq] at hright; subst hright
          have h1 : (execTrace f hk2).toFun (.inl x) = some (.inl y') := by
            change traceBounded f k2 (.inl x) = _; dsimp only [traceBounded]; rw [hfx]
          have hl : traceBounded (execTrace f hk2) k1 x = none := hleft
          dsimp only [traceBounded] at hl
          rw [h1] at hl; cases hl
        · simp only [hfx] at hright
          have h1 := hre_to_nested K (.inl u1) y hright
          dsimp at h1
          have h2 : (execTrace f hk2).toFun (.inl x) = some (.inr u1) := by
            change traceBounded f k2 (.inl x) = _; dsimp only [traceBounded]; rw [hfx]
          have hl : traceBounded (execTrace f hk2) k1 x = none := hleft
          dsimp only [traceBounded] at hl
          rw [h2] at hl; dsimp only at hl; rw [h1] at hl; cases hl
        · simp only [hfx] at hright
          have h2 := hre_to_nested K (.inr u2) y hright
          dsimp at h2
          cases htu2 : traceFromU f k2 u2 with
          | none => simp [htu2] at h2
          | some out2 =>
            cases out2 with
            | inl y' =>
              simp only [htu2] at h2; subst h2
              have h1 : (execTrace f hk2).toFun (.inl x) = some (.inl y') := by
                change traceBounded f k2 (.inl x) = _
                dsimp only [traceBounded]; rw [hfx]; exact htu2
              have hl : traceBounded (execTrace f hk2) k1 x = none := hleft
              dsimp only [traceBounded] at hl
              rw [h1] at hl; cases hl
            | inr u1 =>
              simp only [htu2] at h2
              have h1 : (execTrace f hk2).toFun (.inl x) = some (.inr u1) := by
                change traceBounded f k2 (.inl x) = _
                dsimp only [traceBounded]; rw [hfx]; exact htu2
              have hl : traceBounded (execTrace f hk2) k1 x = none := hleft
              dsimp only [traceBounded] at hl
              rw [h1] at hl; dsimp only at hl; rw [h2] at hl; cases hl
  | some y =>
    have hre_res : (execTrace (reassocTrace f) hK).toFun x = some y := by
      change traceBounded (execTrace f hk2) k1 x = some y at hleft
      dsimp only [traceBounded] at hleft
      change traceBounded (reassocTrace f) K x = some y
      dsimp only [traceBounded]
      cases hx : (execTrace f hk2).toFun (.inl x) with
      | none => rw [hx] at hleft; cases hleft
      | some out1 =>
        cases out1 with
        | inl y' =>
          rw [hx] at hleft
          simp only [Option.some.injEq] at hleft; subst hleft
          change traceBounded f k2 (.inl x) = some (.inl y') at hx
          dsimp only [traceBounded] at hx
          cases hfx : f.toFun (.inl (.inl x)) with
          | none => rw [hfx] at hx; cases hx
          | some out2 =>
            rcases out2 with (y'' | u1) | u2
            · rw [hfx] at hx; cases hx
              rw [hre_inl, hfx]
            · rw [hfx] at hx; cases hx
            · rw [hfx] at hx
              obtain ⟨fuelR, hR⟩ := hfromU2 k2 u2 y' hx
              rw [hre_inl, hfx]
              cases Nat.le_total K fuelR with
              | inl hle =>
                rw [traceFromU_stabilizes hK fuelR hle (.inr u2)] at hR
                exact hR
              | inr hle =>
                obtain ⟨n, hn, uₙ, hiter, hnext⟩ := (traceFromU_eq_some_iff _ fuelR _ _).mp hR
                exact (traceFromU_eq_some_iff _ K _ _).mpr
                  ⟨n, Nat.lt_of_lt_of_le hn hle, uₙ, hiter, hnext⟩
        | inr u1 =>
          rw [hx] at hleft
          obtain ⟨n, w, hiter_w, hnext_w⟩ := hiter_fromU1 k1 u1 y hleft
          change traceBounded f k2 (.inl x) = some (.inr u1) at hx
          dsimp only [traceBounded] at hx
          cases hfx : f.toFun (.inl (.inl x)) with
          | none => rw [hfx] at hx; cases hx
          | some out2 =>
            rcases out2 with (y'' | u1') | u2
            · rw [hfx] at hx; cases hx
            · rw [hfx] at hx; cases hx
              rw [hre_inl, hfx]
              refine (traceFromU_eq_some_iff _ K _ _).mpr ⟨n, ?_, w, hiter_w, hnext_w⟩
              cases Nat.lt_or_ge n K with
              | inl hlt => exact hlt
              | inr hle =>
                have hnone := feedbackIter_eq_none_of_le hle (hK (.inl u1))
                rw [hnone] at hiter_w; cases hiter_w
            · rw [hfx] at hx
              obtain ⟨m2, hm2⟩ := hfromU2_iter k2 u2 u1 hx
              have hcomb := hiter_append m2 n (.inr u2) (.inl u1) w hm2 hiter_w
              rw [hre_inl, hfx]
              refine (traceFromU_eq_some_iff _ K _ _).mpr ⟨m2 + n, ?_, w, hcomb, hnext_w⟩
              cases Nat.lt_or_ge (m2 + n) K with
              | inl hlt => exact hlt
              | inr hle =>
                have hnone := feedbackIter_eq_none_of_le hle (hK (.inr u2))
                rw [hnone] at hcomb; cases hcomb
    exact hre_res.symm

/-- **Traced Monoidal Axiom — Sliding (Dinaturality in `U`):**
`Tr^V((id_Y ⊕ g) ∘ f) = Tr^U(f ∘ (id_X ⊕ g))` for `f : PInj (X ⊕ V) (Y ⊕ U)` and `g : PInj U V`
under nilpotency. -/
theorem execTrace_sliding {X Y U V : Type _}
    (f : PInj (X ⊕ V) (Y ⊕ U)) (g : PInj U V) {k₁ k₂ : Nat}
    (hk₁ : IsNilpotentFeedback (((PInj.id Y).sum g).comp f) k₁)
    (hk₂ : IsNilpotentFeedback (f.comp ((PInj.id X).sum g)) k₂) :
    execTrace (((PInj.id Y).sum g).comp f) hk₁ =
      execTrace (f.comp ((PInj.id X).sum g)) hk₂ := by
  let L := ((PInj.id Y).sum g).comp f
  let R := f.comp ((PInj.id X).sum g)
  have hR_to_L : ∀ fuel u y, traceFromU R fuel u = some y →
      ∃ v, g.toFun u = some v ∧ traceFromU L fuel v = some y := by
    intro fuel
    induction fuel with
    | zero => intro u y h; cases h
    | succ fuel ih =>
      intro u y h
      dsimp only [traceFromU, R, PInj.comp, PInj.sum, PInj.id] at h
      cases hg : g.toFun u with
      | none => simp [hg] at h
      | some v =>
        refine ⟨v, rfl, ?_⟩
        simp only [hg, Option.map_some, Option.bind_some] at h
        dsimp only [traceFromU, L, PInj.comp, PInj.sum, PInj.id]
        cases hf : f.toFun (.inr v) with
        | none => simp [hf] at h
        | some out =>
          cases out with
          | inl y' =>
            simp only [hf, Option.some.injEq] at h
            subst h; rfl
          | inr u' =>
            simp only [hf] at h
            obtain ⟨v', hg', hL'⟩ := ih u' y h
            simp only [hg', Option.map_some, Option.bind_some]
            exact hL'
  have hL_to_R : ∀ fuel v y, traceFromU L fuel v = some y →
      ∀ u, g.toFun u = some v → traceFromU R fuel u = some y := by
    intro fuel
    induction fuel with
    | zero => intro v y h; cases h
    | succ fuel ih =>
      intro v y h u hgu
      dsimp only [traceFromU, L, PInj.comp, PInj.sum, PInj.id] at h
      dsimp only [traceFromU, R, PInj.comp, PInj.sum, PInj.id]
      simp only [hgu, Option.map_some, Option.bind_some]
      cases hf : f.toFun (.inr v) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl y' =>
          simp only [hf, Option.bind_some] at h
          exact h
        | inr u' =>
          simp only [hf, Option.bind_some] at h
          cases hgu' : g.toFun u' with
          | none => simp [hgu'] at h
          | some v' =>
            simp only [hgu', Option.map_some] at h
            exact ih v' y h u' hgu'
  apply PInj.ext; intro x
  change traceBounded L k₁ x = traceBounded R k₂ x
  have hL_x : L.toFun (.inl x) = (f.toFun (.inl x)).bind (fun
      | .inl y => some (.inl y)
      | .inr u => (g.toFun u).map Sum.inr) := by
    dsimp only [L, PInj.comp, PInj.sum, PInj.id]
    cases f.toFun (.inl x) with
    | none => rfl
    | some out =>
      cases out with
      | inl y => rfl
      | inr u =>
        simp only [Option.bind_some]
  have hR_x : R.toFun (.inl x) = f.toFun (.inl x) := rfl
  change (match L.toFun (.inl x) with
      | none => none
      | some (.inl y) => some y
      | some (.inr v) => traceFromU L k₁ v) =
    (match R.toFun (.inl x) with
      | none => none
      | some (.inl y) => some y
      | some (.inr u) => traceFromU R k₂ u)
  rw [hL_x, hR_x]
  cases f.toFun (.inl x) with
  | none => rfl
  | some out =>
    cases out with
    | inl y => rfl
    | inr u =>
      simp only [Option.bind_some]
      cases hg : g.toFun u with
      | none =>
        simp only [Option.map_none]
        cases k₂ with
        | zero => rfl
        | succ k₂' =>
          dsimp only [traceFromU, R, PInj.comp, PInj.sum, PInj.id]
          simp [hg]
      | some v =>
        simp only [Option.map_some]
        cases hres : traceFromU R k₂ u with
        | some y =>
          obtain ⟨v', hg', hL'⟩ := hR_to_L k₂ u y hres
          rw [hg] at hg'; cases hg'
          cases Nat.le_total k₁ k₂ with
          | inl hle =>
            rw [← traceFromU_stabilizes hk₁ k₂ hle v]
            exact hL'
          | inr hle =>
            obtain ⟨n, hn, uₙ, hiter, hnext⟩ := (traceFromU_eq_some_iff L k₂ v y).mp hL'
            exact (traceFromU_eq_some_iff L k₁ v y).mpr
              ⟨n, Nat.lt_of_lt_of_le hn hle, uₙ, hiter, hnext⟩
        | none =>
          cases hresL : traceFromU L k₁ v with
          | none => rfl
          | some y =>
            have hR1 := hL_to_R k₁ v y hresL u hg
            cases Nat.le_total k₁ k₂ with
            | inl hle =>
              obtain ⟨n, hn, uₙ, hiter, hnext⟩ := (traceFromU_eq_some_iff R k₁ u y).mp hR1
              have hR2 : traceFromU R k₂ u = some y :=
                (traceFromU_eq_some_iff R k₂ u y).mpr ⟨n, Nat.lt_of_lt_of_le hn hle, uₙ, hiter, hnext⟩
              rw [hR2] at hres; cases hres
            | inr hle =>
              rw [traceFromU_stabilizes hk₂ k₁ hle u] at hR1
              rw [hres] at hR1; cases hR1

/-! ## Section 4: Abramsky–Haghverdi–Scott `Int(PInj)` Traced Category Construction -/

/-- Object of `Int(PInj)` consisting of positive (covariant) and negative (contravariant) port
types `(A⁺, A⁻)`. -/
structure IntObj : Type (u_int + 1) where
  -- Positive (output-facing / covariant) ports.
  pos : Type u_int
  -- Negative (input-facing / contravariant) ports.
  neg : Type u_int

/-- Morphism in `Int(PInj)` from `A` to `B`: a partial injection `A⁺ ⊕ B⁻ → B⁺ ⊕ A⁻`. -/
abbrev IntHom (A B : IntObj) : Type _ :=
  PInj (A.pos ⊕ B.neg) (B.pos ⊕ A.neg)

/-- Identity morphism in `Int(PInj)`. -/
def intId (A : IntObj) : IntHom A A :=
  PInj.id (A.pos ⊕ A.neg)

/-- Tensor product of objects in `Int(PInj)`. -/
def intTensor (A B : IntObj) : IntObj :=
  ⟨A.pos ⊕ B.pos, A.neg ⊕ B.neg⟩

/-- Compact-closed dual object `(A⁺, A⁻)* = (A⁻, A⁺)` in `Int(PInj)`. -/
def intDual (A : IntObj) : IntObj :=
  ⟨A.neg, A.pos⟩

/-- Internal feedback wiring of `f : IntHom A B` and `g : IntHom B C` over the shared cut
interface `B⁺ ⊕ B⁻` prior to tracing. -/
def intWiring {A B C : IntObj} (f : IntHom A B) (g : IntHom B C) :
    PInj ((A.pos ⊕ C.neg) ⊕ (B.pos ⊕ B.neg)) ((C.pos ⊕ A.neg) ⊕ (B.pos ⊕ B.neg)) where
  toFun
    | .inl (.inl aPos) =>
      match f.toFun (.inl aPos) with
      | none => none
      | some (.inl bPos) => some (.inr (.inl bPos))
      | some (.inr aNeg) => some (.inl (.inr aNeg))
    | .inl (.inr cNeg) =>
      match g.toFun (.inr cNeg) with
      | none => none
      | some (.inl cPos) => some (.inl (.inl cPos))
      | some (.inr bNeg) => some (.inr (.inr bNeg))
    | .inr (.inl bPos) =>
      match g.toFun (.inl bPos) with
      | none => none
      | some (.inl cPos) => some (.inl (.inl cPos))
      | some (.inr bNeg) => some (.inr (.inr bNeg))
    | .inr (.inr bNeg) =>
      match f.toFun (.inr bNeg) with
      | none => none
      | some (.inl bPos) => some (.inr (.inl bPos))
      | some (.inr aNeg) => some (.inl (.inr aNeg))
  invFun
    | .inl (.inl cPos) =>
      match g.invFun (.inl cPos) with
      | none => none
      | some (.inl bPos) => some (.inr (.inl bPos))
      | some (.inr cNeg) => some (.inl (.inr cNeg))
    | .inl (.inr aNeg) =>
      match f.invFun (.inr aNeg) with
      | none => none
      | some (.inl aPos) => some (.inl (.inl aPos))
      | some (.inr bNeg) => some (.inr (.inr bNeg))
    | .inr (.inl bPos) =>
      match f.invFun (.inl bPos) with
      | none => none
      | some (.inl aPos) => some (.inl (.inl aPos))
      | some (.inr bNeg) => some (.inr (.inr bNeg))
    | .inr (.inr bNeg) =>
      match g.invFun (.inr bNeg) with
      | none => none
      | some (.inl bPos) => some (.inr (.inl bPos))
      | some (.inr cNeg) => some (.inl (.inr cNeg))
  left_inv x y h := by
    rcases x with (aPos | cNeg) | (bPos | bNeg)
    · cases hf : f.toFun (.inl aPos) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl bPos =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.left_inv (.inl aPos) (.inl bPos) hf]
        | inr aNeg =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.left_inv (.inl aPos) (.inr aNeg) hf]
    · cases hg : g.toFun (.inr cNeg) with
      | none => simp [hg] at h
      | some out =>
        cases out with
        | inl cPos =>
          simp only [hg, Option.some.injEq] at h; subst h
          dsimp only; rw [g.left_inv (.inr cNeg) (.inl cPos) hg]
        | inr bNeg =>
          simp only [hg, Option.some.injEq] at h; subst h
          dsimp only; rw [g.left_inv (.inr cNeg) (.inr bNeg) hg]
    · cases hg : g.toFun (.inl bPos) with
      | none => simp [hg] at h
      | some out =>
        cases out with
        | inl cPos =>
          simp only [hg, Option.some.injEq] at h; subst h
          dsimp only; rw [g.left_inv (.inl bPos) (.inl cPos) hg]
        | inr bNeg =>
          simp only [hg, Option.some.injEq] at h; subst h
          dsimp only; rw [g.left_inv (.inl bPos) (.inr bNeg) hg]
    · cases hf : f.toFun (.inr bNeg) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl bPos =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.left_inv (.inr bNeg) (.inl bPos) hf]
        | inr aNeg =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.left_inv (.inr bNeg) (.inr aNeg) hf]
  right_inv x y h := by
    rcases y with (cPos | aNeg) | (bPos | bNeg)
    · cases hg : g.invFun (.inl cPos) with
      | none => simp [hg] at h
      | some out =>
        cases out with
        | inl bPos =>
          simp only [hg, Option.some.injEq] at h; subst h
          dsimp only; rw [g.right_inv (.inl bPos) (.inl cPos) hg]
        | inr cNeg =>
          simp only [hg, Option.some.injEq] at h; subst h
          dsimp only; rw [g.right_inv (.inr cNeg) (.inl cPos) hg]
    · cases hf : f.invFun (.inr aNeg) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl aPos =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.right_inv (.inl aPos) (.inr aNeg) hf]
        | inr bNeg =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.right_inv (.inr bNeg) (.inr aNeg) hf]
    · cases hf : f.invFun (.inl bPos) with
      | none => simp [hf] at h
      | some out =>
        cases out with
        | inl aPos =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.right_inv (.inl aPos) (.inl bPos) hf]
        | inr bNeg =>
          simp only [hf, Option.some.injEq] at h; subst h
          dsimp only; rw [f.right_inv (.inr bNeg) (.inl bPos) hf]
    · cases hg : g.invFun (.inr bNeg) with
      | none => simp [hg] at h
      | some out =>
        cases out with
        | inl bPos =>
          simp only [hg, Option.some.injEq] at h; subst h
          dsimp only; rw [g.right_inv (.inl bPos) (.inr bNeg) hg]
        | inr cNeg =>
          simp only [hg, Option.some.injEq] at h; subst h
          dsimp only; rw [g.right_inv (.inr cNeg) (.inr bNeg) hg]

/-- Composition `g ∘ f` in `Int(PInj)` via nilpotent trace over `B⁺ ⊕ B⁻`. -/
def intComp {A B C : IntObj} (f : IntHom A B) (g : IntHom B C) {k : Nat}
    (hk : IsNilpotentFeedback (intWiring f g) k) : IntHom A C :=
  execTrace (intWiring f g) hk

/-- Left identity wiring `intWiring (intId A) f` is `2`-nilpotent. -/
theorem isNilpotentFeedback_intWiring_id_left {A B : IntObj} (f : IntHom A B) :
    IsNilpotentFeedback (intWiring (intId A) f) 2 := by
  intro u
  rw [feedbackIter_succ_left]
  rcases u with aPos | aNeg
  · have hfm : feedbackMap (intWiring (intId A) f) (.inl aPos) =
        match f.toFun (.inl aPos) with
        | some (.inr aNeg) => some (.inr aNeg)
        | _ => none := by
      dsimp only [feedbackMap, intWiring, intId, PInj.id]
      cases f.toFun (.inl aPos) with
      | none => rfl
      | some out => cases out <;> rfl
    rw [hfm]
    cases f.toFun (.inl aPos) with
    | none => rfl
    | some out =>
      cases out with
      | inl bPos => rfl
      | inr aNeg => rfl
  · rfl

/-- Right identity wiring `intWiring f (intId B)` is `2`-nilpotent. -/
theorem isNilpotentFeedback_intWiring_id_right {A B : IntObj} (f : IntHom A B) :
    IsNilpotentFeedback (intWiring f (intId B)) 2 := by
  intro u
  rw [feedbackIter_succ_left]
  rcases u with bPos | bNeg
  · rfl
  · have hfm : feedbackMap (intWiring f (intId B)) (.inr bNeg) =
        match f.toFun (.inr bNeg) with
        | some (.inl bPos) => some (.inl bPos)
        | _ => none := by
      dsimp only [feedbackMap, intWiring, intId, PInj.id]
      cases f.toFun (.inr bNeg) with
      | none => rfl
      | some out => cases out <;> rfl
    rw [hfm]
    cases f.toFun (.inr bNeg) with
    | none => rfl
    | some out =>
      cases out with
      | inl bPos => rfl
      | inr aNeg => rfl

/-- **Left Identity in `Int(PInj)`:** `intComp (intId A) f _ = f`. -/
theorem intComp_id_left {A B : IntObj} (f : IntHom A B) :
    intComp (intId A) f (isNilpotentFeedback_intWiring_id_left f) = f := by
  apply PInj.ext; intro x
  rcases x with aPos | bNeg
  · dsimp only [intComp, execTrace, traceBounded, traceFromU, intWiring, intId, PInj.id]
    cases f.toFun (.inl aPos) with
    | none => rfl
    | some out => cases out <;> rfl
  · dsimp only [intComp, execTrace, traceBounded, traceFromU, intWiring, intId, PInj.id]
    cases f.toFun (.inr bNeg) with
    | none => rfl
    | some out => cases out <;> rfl

/-- **Right Identity in `Int(PInj)`:** `intComp f (intId B) _ = f`. -/
theorem intComp_id_right {A B : IntObj} (f : IntHom A B) :
    intComp f (intId B) (isNilpotentFeedback_intWiring_id_right f) = f := by
  apply PInj.ext; intro x
  rcases x with aPos | bNeg
  · dsimp only [intComp, execTrace, traceBounded, traceFromU, intWiring, intId, PInj.id]
    cases f.toFun (.inl aPos) with
    | none => rfl
    | some out => cases out <;> rfl
  · dsimp only [intComp, execTrace, traceBounded, traceFromU, intWiring, intId, PInj.id]
    cases f.toFun (.inr bNeg) with
    | none => rfl
    | some out => cases out <;> rfl

/-- Rewire `IntHom (intTensor A U) (intTensor B U)` into `PInj ((A⁺ ⊕ B⁻) ⊕ (U⁺ ⊕ U⁻))
((B⁺ ⊕ A⁻) ⊕ (U⁺ ⊕ U⁻))` for the canonical trace in `Int(PInj)`. -/
def intTraceWiring {A B U : IntObj} (f : IntHom (intTensor A U) (intTensor B U)) :
    PInj ((A.pos ⊕ B.neg) ⊕ (U.pos ⊕ U.neg)) ((B.pos ⊕ A.neg) ⊕ (U.pos ⊕ U.neg)) :=
  let isoIn : PInj ((A.pos ⊕ B.neg) ⊕ (U.pos ⊕ U.neg)) ((A.pos ⊕ U.pos) ⊕ (B.neg ⊕ U.neg)) :=
    PInj.ofEquiv
      (fun
        | .inl (.inl a) => .inl (.inl a)
        | .inl (.inr b) => .inr (.inl b)
        | .inr (.inl u1) => .inl (.inr u1)
        | .inr (.inr u2) => .inr (.inr u2))
      (fun
        | .inl (.inl a) => .inl (.inl a)
        | .inl (.inr u1) => .inr (.inl u1)
        | .inr (.inl b) => .inl (.inr b)
        | .inr (.inr u2) => .inr (.inr u2))
      (fun x => by rcases x with (a | b) | (u1 | u2) <;> rfl)
      (fun y => by rcases y with (a | u1) | (b | u2) <;> rfl)
  let isoOut : PInj ((B.pos ⊕ U.pos) ⊕ (A.neg ⊕ U.neg)) ((B.pos ⊕ A.neg) ⊕ (U.pos ⊕ U.neg)) :=
    PInj.ofEquiv
      (fun
        | .inl (.inl b) => .inl (.inl b)
        | .inl (.inr u1) => .inr (.inl u1)
        | .inr (.inl a) => .inl (.inr a)
        | .inr (.inr u2) => .inr (.inr u2))
      (fun
        | .inl (.inl b) => .inl (.inl b)
        | .inl (.inr a) => .inr (.inl a)
        | .inr (.inl u1) => .inl (.inr u1)
        | .inr (.inr u2) => .inr (.inr u2))
      (fun x => by rcases x with (b | u1) | (a | u2) <;> rfl)
      (fun y => by rcases y with (b | a) | (u1 | u2) <;> rfl)
  (isoOut.comp f).comp isoIn

/-- Trace `Tr^U_{A,B}` in `Int(PInj)` under a nilpotency bound `IsNilpotentFeedback`. -/
def intTrace {A B U : IntObj} (f : IntHom (intTensor A U) (intTensor B U)) {k : Nat}
    (hk : IsNilpotentFeedback (intTraceWiring f) k) : IntHom A B :=
  execTrace (intTraceWiring f) hk

/-- Symmetry morphism `intSwap A B : IntHom (intTensor A B) (intTensor B A)` in `Int(PInj)`. -/
def intSwap (A B : IntObj) : IntHom (intTensor A B) (intTensor B A) :=
  (PInj.swap A.pos B.pos).sum (PInj.swap B.neg A.neg)

/-- Tracing `intSwap A A` in `Int(PInj)` is `1`-nilpotent. -/
theorem isNilpotentFeedback_intSwap (A : IntObj) :
    IsNilpotentFeedback (intTraceWiring (intSwap A A)) 1 := by
  intro u
  rcases u with aPos | aNeg <;> rfl

/-- **Yanking in `Int(PInj)`:** `intTrace (intSwap A A) _ = intId A`. -/
theorem intTrace_yanking (A : IntObj) :
    intTrace (intSwap A A) (isNilpotentFeedback_intSwap A) = intId A := by
  apply PInj.ext; intro x
  rcases x with aPos | aNeg <;> rfl

end PNP.GoIPartialInvolutionTraceCore

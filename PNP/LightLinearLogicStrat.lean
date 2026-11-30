/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Research Team
-/

import PNP.LightLinearLogicComplete

/-!
# Light Linear Logic (`LLL2`) Payload Bounds & Stratified Unchecked Normalizer

This module proves linear payload bounds and builds the unchecked stratified depth-`0` reducer and
polynomial normalizer used by `PNP.LightLinearLogicTokens` for the soundness direction
`LLL2 → FP` (`InLLLComputable F → BMPolyTimeFn F`), following Girard (1998), Asperti–Roversi
(2002), Olivier Laurent's Coq `Yalla` conventions, and Yves Lafont (2004):

1. **Linear Payload Bound (`maxNat`, `maxNat_le_of_hasLLLType`, Section 1):**
   Proves `maxNat t ≤ Γ.length + 2 * termSize t` for every well-typed `LLL2` term.
2. **Stratified Depth-Bounded Reducer (`rawFindStep0?`, `normAtDepthOf`, Section 2):**
   Defines an unchecked depth-`0` step finder `rawFindStep0? hasA hasB` in preorder Polish child
   order, proves soundness/completeness against `Step0` on typed terms, and builds
   `normAtDepthOf gas d` realizing Girard's `(2 * S) ^ (2 ^ (d + 1))` bound.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LightLinearLogic

/-! ## Section 1: Natural-Number Payload Invariants for Closed/Typed `LLL2` Terms -/

mutual
  /-- Maximum natural-number payload (de Bruijn variable index or list arity) appearing
  anywhere inside an `LLL2` term `t`. -/
  def maxNat : LLLTerm → Nat
    | .var i => i
    | .unitVal => 0
    | .letUnit s b => Nat.max (maxNat s) (maxNat b)
    | .lam _ b => maxNat b
    | .app f a => Nat.max (maxNat f) (maxNat a)
    | .pair a b => Nat.max (maxNat a) (maxNat b)
    | .letPair s b => Nat.max (maxNat s) (maxNat b)
    | .inl _ v => maxNat v
    | .inr _ v => maxNat v
    | .caseSum env s u₁ u₂ =>
        Nat.max env.length (Nat.max (maxNatList env)
          (Nat.max (maxNat s) (Nat.max (maxNat u₁) (maxNat u₂))))
    | .tLam b => maxNat b
    | .tApp f _ => maxNat f
    | .lightProm arg? b => Nat.max (maxNatOpt arg?) (maxNat b)
    | .paraProm args b => Nat.max args.length (Nat.max (maxNatList args) (maxNat b))
    | .weakenBang s b => Nat.max (maxNat s) (maxNat b)
    | .contractBang s b => Nat.max (maxNat s) (maxNat b)

  /-- Maximum natural-number payload inside an optional `LLL2` term. -/
  def maxNatOpt : Option LLLTerm → Nat
    | none => 0
    | some t => maxNat t

  /-- Maximum natural-number payload across a list of `LLL2` terms. -/
  def maxNatList : List LLLTerm → Nat
    | [] => 0
    | t :: ts => Nat.max (maxNat t) (maxNatList ts)
end

private theorem list_length_le_termSizeList : ∀ ts : List LLLTerm, ts.length ≤ termSizeList ts
  | [] => Nat.le_refl 0
  | t :: ts => by
      have h1 : 1 ≤ termSize t := termSize_pos t
      have h2 := list_length_le_termSizeList ts
      simp only [List.length_cons, termSizeList]
      rw [Nat.add_comm ts.length 1]
      exact Nat.add_le_add h1 h2

private theorem getElem?_some_lt_tok {α : Type _} :
    ∀ {xs : List α} {i : Nat} {a : α}, xs[i]? = some a → i < xs.length
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (getElem?_some_lt_tok (xs := xs) h)

/-- Every well-typed `LLL2` term satisfies `maxNat t ≤ Γ.length + 2 * termSize t`. -/
theorem maxNat_le_of_hasLLLType :
    (∀ {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}, HasLLLType Γ t A →
      maxNat t ≤ Γ.length + 2 * termSize t) ∧
    (∀ {Γ : LinCtx} {ts : List LLLTerm} {As : List LLLTy}, HasLLLTypeList Γ ts As →
      maxNatList ts ≤ Γ.length + 2 * termSizeList ts) := by
  have hmono : ∀ {Γ₁ Γ₂ : LinCtx} {s S m : Nat},
      Γ₁.length = Γ₂.length → m ≤ Γ₁.length + 2 * s → s ≤ S → m ≤ Γ₂.length + 2 * S :=
    fun hlen hm hs => Nat.le_trans hm (hlen ▸ Nat.add_le_add_left (Nat.mul_le_mul_left 2 hs) _)
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi; exact Nat.le_trans (Nat.le_of_lt (getElem?_some_lt_tok hi)) (Nat.le_add_right _ _)
  · intro _; exact Nat.zero_le _
  · intro Γ₁ Γ₂ Γ s b C hsp _ _ ihs ihb
    exact Nat.max_le.mpr
      ⟨hmono hsp.length_eq.1 ihs (by simp only [termSize]; omega),
       hmono hsp.length_eq.2 ihb (by simp only [termSize]; omega)⟩
  · intro Γ A B b _ ihb
    simp only [List.length_cons] at ihb
    simp only [maxNat, termSize]; omega
  · intro Γ₁ Γ₂ Γ A B f a hsp _ _ ihf iha
    exact Nat.max_le.mpr
      ⟨hmono hsp.length_eq.1 ihf (by simp only [termSize]; omega),
       hmono hsp.length_eq.2 iha (by simp only [termSize]; omega)⟩
  · intro Γ₁ Γ₂ Γ A B a b hsp _ _ iha ihb
    exact Nat.max_le.mpr
      ⟨hmono hsp.length_eq.1 iha (by simp only [termSize]; omega),
       hmono hsp.length_eq.2 ihb (by simp only [termSize]; omega)⟩
  · intro Γ₁ Γ₂ Γ A B C s b hsp _ _ ihs ihb
    simp only [List.length_cons] at ihb
    have hs := hmono (S := termSize (.letPair s b)) hsp.length_eq.1 ihs (by simp only [termSize]; omega)
    have hb : maxNat b ≤ Γ.length + 2 * termSize (.letPair s b) := by
      have := hsp.length_eq.2; simp only [termSize]; omega
    exact Nat.max_le.mpr ⟨hs, hb⟩
  · intro Γ A B v _ ihv; simp only [maxNat, termSize]; omega
  · intro Γ A B v _ ihv; simp only [maxNat, termSize]; omega
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp henv _ _ _ ihe ihs ih1 ih2
    let S := termSize (.caseSum env s u₁ u₂)
    have hlen : env.length = Bs.length := henv.length_eq
    have he1 := list_length_le_termSizeList env
    have h1 : maxNat u₁ ≤ Γ.length + 2 * S := by
      simp only [List.length_cons, List.length_map, ← hlen] at ih1
      simp only [S, termSize] at *; omega
    have h2 : maxNat u₂ ≤ Γ.length + 2 * S := by
      simp only [List.length_cons, List.length_map, ← hlen] at ih2
      simp only [S, termSize] at *; omega
    have hle : env.length ≤ Γ.length + 2 * S := by simp only [S, termSize]; omega
    exact Nat.max_le.mpr ⟨hle, Nat.max_le.mpr
      ⟨hmono hsp.length_eq.2 ihe (by simp only [S, termSize]; omega),
       Nat.max_le.mpr ⟨hmono hsp.length_eq.1 ihs (by simp only [S, termSize]; omega),
         Nat.max_le.mpr ⟨h1, h2⟩⟩⟩⟩
  · intro Γ A b _ ihb; simp only [ctxTyRename, List.length_map] at ihb; simp only [maxNat, termSize]; omega
  · intro Γ A B f _ ihf; simp only [maxNat, termSize]; omega
  · intro Γ A b _ ihb
    simp only [List.length_nil, Nat.zero_add] at ihb
    simp only [maxNat, maxNatOpt, termSize, termSizeOpt]
    exact Nat.max_le.mpr ⟨Nat.zero_le _, by omega⟩
  · intro Γ A B s b _ _ ihs ihb
    simp only [List.length_cons, List.length_nil] at ihb
    simp only [maxNat, maxNatOpt, termSize, termSizeOpt]
    have := termSize_pos b
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  · intro Γ Bs C args b hargs _ iha ihb
    have hlen : args.length = Bs.length := by simpa [List.length_map] using hargs.length_eq
    have he1 := list_length_le_termSizeList args
    simp only [List.length_map, ← hlen] at ihb
    simp only [maxNat, termSize]
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ihs ihb
    exact Nat.max_le.mpr
      ⟨hmono hsp.length_eq.1 ihs (by simp only [termSize]; omega),
       hmono hsp.length_eq.2 ihb (by simp only [termSize]; omega)⟩
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ihs ihb
    simp only [List.length_cons] at ihb
    have hs := hmono (S := termSize (.contractBang s b)) hsp.length_eq.1 ihs (by simp only [termSize]; omega)
    have hb : maxNat b ≤ Γ.length + 2 * termSize (.contractBang s b) := by
      have := hsp.length_eq.2; simp only [termSize]; omega
    exact Nat.max_le.mpr ⟨hs, hb⟩
  · intro _; exact Nat.zero_le _
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts
    exact Nat.max_le.mpr
      ⟨hmono hsp.length_eq.1 iht (by simp only [termSizeList]; omega),
       hmono hsp.length_eq.2 ihts (by simp only [termSizeList]; omega)⟩

/-- For any closed typed `LLL2` term, every natural-number payload is bounded by `2 * termSize t`. -/
theorem maxNat_le_of_closed_typed {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A) :
    maxNat t ≤ 2 * termSize t := by
  simpa using maxNat_le_of_hasLLLType.1 ht

/-! ## Section 2: Unchecked Preorder-Order Depth-0 Reducer and Stratified Normalizer -/

/-- Unchecked first-box contraction in `paraProm (pfx ++ rest) b`, skipping `occCount`/`closedAt`
guards (valid whenever typed). -/
def rawFindParaBox? (b : LLLTerm) : List LLLTerm → List LLLTerm → Option LLLTerm
  | _, [] => none
  | pfx, a :: rest =>
      match a with
      | .lightProm none b₀ => some (.paraProm (pfx ++ rest) (substSplice pfx.length 0 b₀ b))
      | .lightProm (some s) b₀ =>
          some (.paraProm (pfx ++ [s] ++ rest) (substSplice pfx.length 1 b₀ b))
      | .paraProm iargs b₀ =>
          some (.paraProm (pfx ++ iargs ++ rest) (substSplice pfx.length iargs.length b₀ b))
      | _ => rawFindParaBox? b (pfx ++ [a]) rest

/-- Unchecked root depth-`0` contraction parameterized by phase flags `(hasA, hasB)`. -/
def rawContractRoot0? (hasA hasB : Bool) : LLLTerm → Option LLLTerm
  | .letUnit .unitVal b => if hasA then some b else none
  | .letUnit (.weakenBang sc a) b => if hasA then some (.weakenBang sc (.letUnit a b)) else none
  | .letUnit (.contractBang sc a) b =>
      if hasA then some (.contractBang sc (.letUnit a (rename (fun x => x + 2) b))) else none
  | .app (.lam _ b) a => if hasA then some (substTop a b) else none
  | .app (.weakenBang sc fn) a => if hasA then some (.weakenBang sc (.app fn a)) else none
  | .app (.contractBang sc fn) a =>
      if hasA then some (.contractBang sc (.app fn (rename (fun x => x + 2) a))) else none
  | .letPair (.pair x y) b => if hasA then some (substPair x y b) else none
  | .letPair (.weakenBang sc p) b => if hasA then some (.weakenBang sc (.letPair p b)) else none
  | .letPair (.contractBang sc p) b =>
      if hasA then some (.contractBang sc (.letPair p (rename (liftRen 2 (fun x => x + 2)) b))) else none
  | .caseSum env (.inl _ v) u₁ _ => if hasA then some (substPrefix (v :: env) u₁) else none
  | .caseSum env (.inr _ v) _ u₂ => if hasA then some (substPrefix (v :: env) u₂) else none
  | .caseSum env (.weakenBang sc scr) u₁ u₂ =>
      if hasA then some (.weakenBang sc (.caseSum env scr u₁ u₂)) else none
  | .caseSum env (.contractBang sc scr) u₁ u₂ =>
      if hasA then some (.contractBang sc (.caseSum (renameList (fun x => x + 2) env) scr u₁ u₂)) else none
  | .tApp (.tLam b) ty => if hasA then some (tySubstTermTop b ty) else none
  | .tApp (.weakenBang sc fn) ty => if hasA then some (.weakenBang sc (.tApp fn ty)) else none
  | .tApp (.contractBang sc fn) ty => if hasA then some (.contractBang sc (.tApp fn ty)) else none
  | .lightProm (some (.lightProm none b₀)) b => some (.lightProm none (substTop b₀ b))
  | .lightProm (some (.lightProm (some s₀) b₀)) b => some (.lightProm (some s₀) (substTop b₀ b))
  | .paraProm args b => rawFindParaBox? b [] args
  | .weakenBang (.lightProm none _) b => some b
  | .weakenBang (.lightProm (some s₀) _) b => some (.weakenBang s₀ b)
  | .weakenBang (.weakenBang sc s₁) b => some (.weakenBang sc (.weakenBang s₁ b))
  | .weakenBang (.contractBang sc s₁) b =>
      some (.contractBang sc (.weakenBang s₁ (rename (fun x => x + 2) b)))
  | .contractBang (.lightProm none b₀) b =>
      if hasB then some (substPair (.lightProm none b₀) (.lightProm none b₀) b) else none
  | .contractBang (.lightProm (some s₀) b₀) b =>
      if hasB then
        some (.contractBang s₀
          (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) b))
      else none
  | .contractBang (.weakenBang sc s₁) b => some (.weakenBang sc (.contractBang s₁ b))
  | .contractBang (.contractBang sc s₁) b =>
      some (.contractBang sc (.contractBang s₁ (rename (liftRen 2 (fun x => x + 2)) b)))
  | _ => none

private def rawStepOr2 {α β γ : Type} (f : α → γ) (g : β → γ)
    (oa : Option α) (ob : Option β) : Option γ :=
  match oa with
  | some a => some (f a)
  | none => ob.map g

mutual
  /-- Unchecked depth-`0` step finder matching preorder Polish serialization order
  (`caseSum` visits `s` before `env`, `u₁`, `u₂`; `paraProm` checks root boxes then `args`). -/
  def rawFindStep0? (hasA hasB : Bool) : LLLTerm → Option LLLTerm
    | .var _ | .unitVal | .lightProm none _ => none
    | .letUnit s b =>
        match rawContractRoot0? hasA hasB (.letUnit s b) with
        | some r => some r
        | none => rawStepOr2 (fun s' => .letUnit s' b) (fun b' => .letUnit s b')
            (rawFindStep0? hasA hasB s) (rawFindStep0? hasA hasB b)
    | .lam ty b => (rawFindStep0? hasA hasB b).map (.lam ty)
    | .app f a =>
        match rawContractRoot0? hasA hasB (.app f a) with
        | some r => some r
        | none => rawStepOr2 (fun f' => .app f' a) (fun a' => .app f a')
            (rawFindStep0? hasA hasB f) (rawFindStep0? hasA hasB a)
    | .pair a b =>
        rawStepOr2 (fun a' => .pair a' b) (fun b' => .pair a b')
          (rawFindStep0? hasA hasB a) (rawFindStep0? hasA hasB b)
    | .letPair s b =>
        match rawContractRoot0? hasA hasB (.letPair s b) with
        | some r => some r
        | none => rawStepOr2 (fun s' => .letPair s' b) (fun b' => .letPair s b')
            (rawFindStep0? hasA hasB s) (rawFindStep0? hasA hasB b)
    | .inl ty v => (rawFindStep0? hasA hasB v).map (.inl ty)
    | .inr ty v => (rawFindStep0? hasA hasB v).map (.inr ty)
    | .caseSum env s u₁ u₂ =>
        match rawContractRoot0? hasA hasB (.caseSum env s u₁ u₂) with
        | some r => some r
        | none =>
            match rawFindStep0? hasA hasB s with
            | some s' => some (.caseSum env s' u₁ u₂)
            | none =>
                match rawFindStep0List? hasA hasB env with
                | some env' => some (.caseSum env' s u₁ u₂)
                | none => rawStepOr2 (fun u₁' => .caseSum env s u₁' u₂)
                    (fun u₂' => .caseSum env s u₁ u₂')
                    (rawFindStep0? hasA hasB u₁) (rawFindStep0? hasA hasB u₂)
    | .tLam b => (rawFindStep0? hasA hasB b).map .tLam
    | .tApp f ty =>
        match rawContractRoot0? hasA hasB (.tApp f ty) with
        | some r => some r
        | none => (rawFindStep0? hasA hasB f).map (·.tApp ty)
    | .lightProm (some s) b =>
        match rawContractRoot0? hasA hasB (.lightProm (some s) b) with
        | some r => some r
        | none => (rawFindStep0? hasA hasB s).map (fun s' => .lightProm (some s') b)
    | .paraProm args b =>
        match rawContractRoot0? hasA hasB (.paraProm args b) with
        | some r => some r
        | none => (rawFindStep0List? hasA hasB args).map (fun args' => .paraProm args' b)
    | .weakenBang s b =>
        match rawContractRoot0? hasA hasB (.weakenBang s b) with
        | some r => some r
        | none => rawStepOr2 (fun s' => .weakenBang s' b) (fun b' => .weakenBang s b')
            (rawFindStep0? hasA hasB s) (rawFindStep0? hasA hasB b)
    | .contractBang s b =>
        match rawContractRoot0? hasA hasB (.contractBang s b) with
        | some r => some r
        | none => rawStepOr2 (fun s' => .contractBang s' b) (fun b' => .contractBang s b')
            (rawFindStep0? hasA hasB s) (rawFindStep0? hasA hasB b)

  /-- List version of `rawFindStep0?`. -/
  def rawFindStep0List? (hasA hasB : Bool) : List LLLTerm → Option (List LLLTerm)
    | [] => none
    | t :: ts => rawStepOr2 (fun t' => t' :: ts) (fun ts' => t :: ts')
        (rawFindStep0? hasA hasB t) (rawFindStep0List? hasA hasB ts)
end

private theorem hasLLLTypeList_getElem_tok :
    ∀ {Γ : LinCtx} {ts : List LLLTerm} {As : List LLLTy},
      HasLLLTypeList Γ ts As → ∀ {i : Nat} {t : LLLTerm} {A : LLLTy},
      ts[i]? = some t → As[i]? = some A → ∃ Γᵢ, HasLLLType Γᵢ t A
  | _, _ :: _, _ :: _, .cons _ ht _, 0, _, _, ht0, hA0 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht0 hA0
      subst ht0; subst hA0; exact ⟨_, ht⟩
  | _, _ :: _, _ :: _, .cons _ _ hts, _ + 1, _, _, ht, hA =>
      hasLLLTypeList_getElem_tok hts ht hA

private theorem lightProm0_inner_wf_tok {Γ : LinCtx} {b₀ : LLLTerm} {T : LLLTy}
    (h : HasLLLType Γ (.lightProm none b₀) T) : closedAt 0 b₀ = true := by
  cases h with | lightProm0 hb => exact (hasLLLType_occ_closed.1 hb).2

private theorem lightProm1_inner_wf_tok {Γ : LinCtx} {s b₀ : LLLTerm} {T : LLLTy}
    (h : HasLLLType Γ (.lightProm (some s) b₀) T) :
    occCount 0 b₀ ≤ 1 ∧ closedAt 1 b₀ = true := by
  cases h with
  | lightProm1 _ hb =>
      have hoc := hasLLLType_occ_closed.1 hb
      exact ⟨by simpa [lllSlotWt] using hoc.1 0, hoc.2⟩

private theorem paraProm_inner_wf_tok {Γ : LinCtx} {iargs : List LLLTerm} {b₀ : LLLTerm} {T : LLLTy}
    (h : HasLLLType Γ (.paraProm iargs b₀) T) :
    (∀ i, i < iargs.length → occCount i b₀ ≤ 1) ∧ closedAt iargs.length b₀ = true := by
  cases h with
  | @paraProm _ Bs _ _ _ hargs hb =>
      have hlen : iargs.length = Bs.length := by simpa [List.length_map] using hargs.length_eq
      have hoc := hasLLLType_occ_closed.1 hb
      refine ⟨fun i hi => ?_, by simpa [List.length_map, hlen] using hoc.2⟩
      have hgt : i < (Bs.map (fun p => some p.2)).length := by simp [← hlen, hi]
      have hget := List.getElem?_eq_getElem hgt
      simp only [List.getElem_map] at hget
      simpa [hget, lllSlotWt] using hoc.1 i

private theorem rawFindParaBox_cons_nonbox (b : LLLTerm) (pfx rest : List LLLTerm) (a : LLLTerm)
    (h1 : ∀ o b₀, a ≠ .lightProm o b₀) (h2 : ∀ ia b₀, a ≠ .paraProm ia b₀) :
    rawFindParaBox? b pfx (a :: rest) = rawFindParaBox? b (pfx ++ [a]) rest := by
  cases a with
  | lightProm o b₀ => exact absurd rfl (h1 o b₀)
  | paraProm ia b₀ => exact absurd rfl (h2 ia b₀)
  | _ => rfl

private theorem rawFindParaBox_sound {hasA hasB : Bool} {Γ : LinCtx} {Bs : List (Bool × LLLTy)}
    {C : LLLTy} {b : LLLTerm} (hb : HasLLLType (Bs.map (fun p => some p.2)) b C) :
    ∀ (pfx rest : List LLLTerm) {r : LLLTerm},
      HasLLLTypeList Γ (pfx ++ rest) (Bs.map paraOuterTy) →
      rawFindParaBox? b pfx rest = some r → Step0 hasA hasB (.paraProm (pfx ++ rest) b) r
  | _, [], _, _, h => by simp [rawFindParaBox?] at h
  | pfx, a :: rest, r, hargs, h => by
      have hlen : (pfx ++ a :: rest).length = Bs.length := by
        simpa [List.length_map] using hargs.length_eq
      have hp_lt : pfx.length < Bs.length := by
        rw [← hlen]; simp only [List.length_append, List.length_cons]; omega
      have hocc : occCount pfx.length b ≤ 1 := by
        have hgt : pfx.length < (Bs.map (fun p => some p.2)).length := by simp [hp_lt]
        have hget := List.getElem?_eq_getElem hgt
        simp only [List.getElem_map] at hget
        simpa [hget, lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 pfx.length
      let xs := pfx ++ a :: rest
      let ys := Bs.map paraOuterTy
      have hts_get : xs[pfx.length]? = some a := by
        dsimp only [xs]
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hBs_get : ys[pfx.length]? = some (paraOuterTy Bs[pfx.length]) := by
        dsimp only [ys]
        rw [List.getElem?_map, List.getElem?_eq_getElem hp_lt]
        rfl
      obtain ⟨Γa, ha_ty⟩ := hasLLLTypeList_getElem_tok hargs hts_get hBs_get
      by_cases hbox : (∃ arg? b₀, a = .lightProm arg? b₀) ∨ (∃ iargs b₀, a = .paraProm iargs b₀)
      · rcases hbox with ⟨arg?, b₀, rfl⟩ | ⟨iargs, b₀, rfl⟩
        · cases arg? with
          | none =>
              simp only [rawFindParaBox?, Option.some.injEq] at h; subst h
              have hc0 := lightProm0_inner_wf_tok ha_ty
              simpa [List.append_assoc] using Step0.betaParaLight0 pfx rest b₀ b hocc hc0
          | some s =>
              simp only [rawFindParaBox?, Option.some.injEq] at h; subst h
              have hc1 := lightProm1_inner_wf_tok ha_ty
              simpa [List.append_assoc] using
                Step0.betaParaLight1 pfx rest s b₀ b hocc hc1.1 hc1.2
        · simp only [rawFindParaBox?, Option.some.injEq] at h; subst h
          have hcb := paraProm_inner_wf_tok ha_ty
          simpa [List.append_assoc] using
            Step0.betaParaPara pfx rest iargs b₀ b hocc hcb.1 hcb.2
      · have hnb := rawFindParaBox_cons_nonbox b pfx rest a
          (fun o b₀ he => hbox (Or.inl ⟨o, b₀, he⟩))
          (fun ia b₀ he => hbox (Or.inr ⟨ia, b₀, he⟩))
        rw [hnb] at h
        have hargs' : HasLLLTypeList Γ ((pfx ++ [a]) ++ rest) (Bs.map paraOuterTy) := by
          simpa [List.append_assoc, List.singleton_append] using hargs
        simpa [List.append_assoc] using
          rawFindParaBox_sound hb (pfx ++ [a]) rest hargs' h

private theorem rawFindParaBox_none_of_step {b : LLLTerm} :
    ∀ (pfx rest vs₁ vs₂ : List LLLTerm) (a : LLLTerm),
      rawFindParaBox? b pfx rest = none →
      pfx ++ rest = vs₁ ++ [a] ++ vs₂ → pfx.length ≤ vs₁.length →
      (∀ b₀, a ≠ .lightProm none b₀) ∧
      (∀ s b₀, a ≠ .lightProm (some s) b₀) ∧
      (∀ iargs b₀, a ≠ .paraProm iargs b₀)
  | _, [], _, _, _, _, heq, hlen => by
      have := congrArg List.length heq; simp at this; omega
  | pfx, x :: rest, vs₁, vs₂, a, h, heq, hlen => by
      have hsplit := list_split_drop_prefix pfx (x :: rest) vs₁ ([a] ++ vs₂)
        (by simpa [List.append_assoc] using heq) hlen
      rcases hsplit with ⟨tail₁, rfl, hrest⟩
      cases tail₁ with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hrest
          rcases hrest with ⟨rfl, rfl⟩
          refine ⟨fun b₀ he => ?_, fun s b₀ he => ?_, fun iargs b₀ he => ?_⟩
          · rw [he] at h; simp [rawFindParaBox?] at h
          · rw [he] at h; simp [rawFindParaBox?] at h
          · rw [he] at h; simp [rawFindParaBox?] at h
      | cons t ts =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          rcases hrest with ⟨hxt, htail⟩
          subst hxt
          have hsub : rawFindParaBox? b (pfx ++ [x]) rest = none := by
            cases hx : x <;> rw [hx] at h
            all_goals try exact h
            case lightProm arg? b₀ => cases arg? <;> simp [rawFindParaBox?] at h
            case paraProm iargs b₀ => simp [rawFindParaBox?] at h
          simpa [List.length_append, Nat.add_assoc] using
            rawFindParaBox_none_of_step (pfx ++ [x]) rest (pfx ++ [x] ++ ts) vs₂ a hsub
              (by simpa [List.append_assoc] using htail) (by simp)

private theorem rawContractRoot0_sound {hasA hasB : Bool} {Γ : LinCtx} {t t' : LLLTerm} {A : LLLTy}
    (ht : HasLLLType Γ t A) (h : rawContractRoot0? hasA hasB t = some t') :
    Step0 hasA hasB t t' := by
  cases t with
  | letUnit s b =>
      cases s with
      | unitVal =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h; exact .betaUnit b rfl
      | weakenBang sc a =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commLetUnitWeak sc a b rfl
      | contractBang sc a =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commLetUnitCont sc a b rfl
      | _ => simp [rawContractRoot0?] at h
  | app f a =>
      cases f with
      | lam ty b =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          cases ht with | lolliE _ hf _ =>
          cases hf with | lolliI hb =>
          exact .betaLolli ty b a rfl (by simpa [lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 0)
      | weakenBang sc fn =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commAppWeak sc fn a rfl
      | contractBang sc fn =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commAppCont sc fn a rfl
      | _ => simp [rawContractRoot0?] at h
  | letPair s b =>
      cases s with
      | pair x y =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          cases ht with | tensorE _ _ hb =>
          have hoc := hasLLLType_occ_closed.1 hb
          exact .betaTensor x y b rfl
            (by simpa [lllSlotWt] using hoc.1 0) (by simpa [lllSlotWt] using hoc.1 1)
      | weakenBang sc p =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commLetPairWeak sc p b rfl
      | contractBang sc p =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commLetPairCont sc p b rfl
      | _ => simp [rawContractRoot0?] at h
  | caseSum env s u₁ u₂ =>
      cases s with
      | inl ty v =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          cases ht with | @oplusE _ _ _ Bs _ _ _ _ _ _ _ _ henv _ hu₁ _ =>
          have hlen := henv.length_eq
          have hoc := hasLLLType_occ_closed.1 hu₁
          refine .betaOplusL env ty v u₁ u₂ rfl (by simpa [lllSlotWt] using hoc.1 0) (fun i hi => ?_) ?_
          · have ho := hoc.1 (i + 1)
            have hgt : i < Bs.length := by rw [← hlen]; exact hi
            simp only [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hgt,
              Option.map_some, lllSlotWt] at ho
            exact ho
          · simpa [List.length_cons, List.length_map, hlen] using hoc.2
      | inr ty v =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          cases ht with | @oplusE _ _ _ Bs _ _ _ _ _ _ _ _ henv _ _ hu₂ =>
          have hlen := henv.length_eq
          have hoc := hasLLLType_occ_closed.1 hu₂
          refine .betaOplusR env ty v u₁ u₂ rfl (by simpa [lllSlotWt] using hoc.1 0) (fun i hi => ?_) ?_
          · have ho := hoc.1 (i + 1)
            have hgt : i < Bs.length := by rw [← hlen]; exact hi
            simp only [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hgt,
              Option.map_some, lllSlotWt] at ho
            exact ho
          · simpa [List.length_cons, List.length_map, hlen] using hoc.2
      | weakenBang sc scr =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commCaseSumWeak env sc scr u₁ u₂ rfl
      | contractBang sc scr =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commCaseSumCont env sc scr u₁ u₂ rfl
      | _ => simp [rawContractRoot0?] at h
  | tApp f ty =>
      cases f with
      | tLam b =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .betaForall b ty rfl
      | weakenBang sc fn =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commTAppWeak sc fn ty rfl
      | contractBang sc fn =>
          simp only [rawContractRoot0?] at h; cases hasA <;> simp at h; subst h
          exact .commTAppCont sc fn ty rfl
      | _ => simp [rawContractRoot0?] at h
  | lightProm arg? b =>
      cases arg? with
      | none => simp [rawContractRoot0?] at h
      | some s =>
          cases s with
          | lightProm o₀ b₀ =>
              cases o₀ with
              | none =>
                  simp only [rawContractRoot0?, Option.some.injEq] at h; subst h
                  cases ht with | lightProm1 hs hb =>
                  have hoc := hasLLLType_occ_closed.1 hb
                  exact .betaLightLight0 b₀ b (by simpa [lllSlotWt] using hoc.1 0) hoc.2
                    (lightProm0_inner_wf_tok hs)
              | some s₀ =>
                  simp only [rawContractRoot0?, Option.some.injEq] at h; subst h
                  cases ht with | lightProm1 hs hb =>
                  have hoc := hasLLLType_occ_closed.1 hb
                  have hc1 := lightProm1_inner_wf_tok hs
                  exact .betaLightLight1 s₀ b₀ b (by simpa [lllSlotWt] using hoc.1 0) hoc.2 hc1.1 hc1.2
          | _ => simp [rawContractRoot0?] at h
  | paraProm args b =>
      cases ht with | paraProm hargs hb =>
      exact rawFindParaBox_sound hb [] args hargs h
  | weakenBang s b =>
      cases s with
      | lightProm o₀ b₀ =>
          cases o₀ with
          | none => simp only [rawContractRoot0?, Option.some.injEq] at h; subst h; exact .betaWeaken0 b₀ b
          | some s₀ =>
              simp only [rawContractRoot0?, Option.some.injEq] at h; subst h; exact .betaWeaken1 s₀ b₀ b
      | weakenBang sc s₁ =>
          simp only [rawContractRoot0?, Option.some.injEq] at h; subst h; exact .commWeakWeak sc s₁ b
      | contractBang sc s₁ =>
          simp only [rawContractRoot0?, Option.some.injEq] at h; subst h; exact .commWeakCont sc s₁ b
      | _ => simp [rawContractRoot0?] at h
  | contractBang s b =>
      cases s with
      | lightProm o₀ b₀ =>
          cases o₀ with
          | none =>
              simp only [rawContractRoot0?] at h; cases hasB <;> simp at h; subst h
              cases ht with | contract _ hs hb =>
              have hoc := hasLLLType_occ_closed.1 hb
              exact .betaContract0 b₀ b rfl (by simpa [lllSlotWt] using hoc.1 0)
                (by simpa [lllSlotWt] using hoc.1 1) (lightProm0_inner_wf_tok hs)
          | some s₀ =>
              simp only [rawContractRoot0?] at h; cases hasB <;> simp at h; subst h
              cases ht with | contract _ hs hb =>
              have hoc := hasLLLType_occ_closed.1 hb
              have hc1 := lightProm1_inner_wf_tok hs
              exact .betaContract1 s₀ b₀ b rfl (by simpa [lllSlotWt] using hoc.1 0)
                (by simpa [lllSlotWt] using hoc.1 1) hc1.1 hc1.2
      | weakenBang sc s₁ =>
          simp only [rawContractRoot0?, Option.some.injEq] at h; subst h; exact .commContWeak sc s₁ b
      | contractBang sc s₁ =>
          simp only [rawContractRoot0?, Option.some.injEq] at h; subst h; exact .commContCont sc s₁ b
      | _ => simp [rawContractRoot0?] at h
  | _ => simp [rawContractRoot0?] at h

/-- On any well-typed term, `rawFindStep0? hasA hasB t = some t'` witnesses `Step0 hasA hasB t t'`. -/
theorem rawFindStep0_sound {hasA hasB : Bool} :
    (∀ t : LLLTerm, ∀ {Γ t' A}, HasLLLType Γ t A → rawFindStep0? hasA hasB t = some t' →
      Step0 hasA hasB t t') ∧
    (∀ ts : List LLLTerm, ∀ {Γ ts' As}, HasLLLTypeList Γ ts As → rawFindStep0List? hasA hasB ts = some ts' →
      Step0List hasA hasB ts ts') := by
  have hstep2 : ∀ {α β γ : Type} {f1 : α → γ} {f2 : β → γ} {o1 : Option α} {o2 : Option β} {z : γ},
      rawStepOr2 f1 f2 o1 o2 = some z → (∃ a, o1 = some a ∧ z = f1 a) ∨ (∃ b, o2 = some b ∧ z = f2 b) := by
    intro α β γ f1 f2 o1 o2 z h
    cases o1 with
    | some a => simp [rawStepOr2] at h; exact Or.inl ⟨a, rfl, h.symm⟩
    | none => simp only [rawStepOr2, Option.map_eq_some_iff] at h; rcases h with ⟨b, hb, rfl⟩; exact Or.inr ⟨b, hb, rfl⟩
  have hall : (∀ t : LLLTerm, ∀ {Γ t' A}, HasLLLType Γ t A → rawFindStep0? hasA hasB t = some t' →
        Step0 hasA hasB t t') ∧
      (∀ o : Option LLLTerm, ∀ s, o = some s → ∀ {Γ s' A}, HasLLLType Γ s A →
        rawFindStep0? hasA hasB s = some s' → Step0 hasA hasB s s') ∧
      (∀ ts : List LLLTerm, ∀ {Γ ts' As}, HasLLLTypeList Γ ts As → rawFindStep0List? hasA hasB ts = some ts' →
        Step0List hasA hasB ts ts') := by
    refine lllTerm_inductWithList
      (P := fun t => ∀ {Γ t' A}, HasLLLType Γ t A → rawFindStep0? hasA hasB t = some t' → Step0 hasA hasB t t')
      (Popt := fun o => ∀ s, o = some s → ∀ {Γ s' A}, HasLLLType Γ s A →
        rawFindStep0? hasA hasB s = some s' → Step0 hasA hasB s s')
      (Plist := fun ts => ∀ {Γ ts' As}, HasLLLTypeList Γ ts As → rawFindStep0List? hasA hasB ts = some ts' →
        Step0List hasA hasB ts ts')
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _ _ _ _ _ h; simp [rawFindStep0?] at h
    · intro _ _ _ _ h; simp [rawFindStep0?] at h
    · intro s b ihs ihb _ _ _ ht h; rw [rawFindStep0?] at h
      cases hr : rawContractRoot0? hasA hasB (.letUnit s b) with
      | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
      | none =>
          simp only [hr] at h; cases ht with | unitE _ hs hb =>
          rcases hstep2 h with ⟨s', hs', rfl⟩ | ⟨b', hb', rfl⟩
          · exact .stepLetUnitL (ihs hs hs')
          · exact .stepLetUnitR (ihb hb hb')
    · intro ty b ihb _ _ _ ht h; rw [rawFindStep0?] at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨b', hb', rfl⟩; cases ht with | lolliI hb => exact .stepLam (ihb hb hb')
    · intro f a ihf iha _ _ _ ht h; rw [rawFindStep0?] at h
      cases hr : rawContractRoot0? hasA hasB (.app f a) with
      | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
      | none =>
          simp only [hr] at h; cases ht with | lolliE _ hf ha =>
          rcases hstep2 h with ⟨f', hf', rfl⟩ | ⟨a', ha', rfl⟩
          · exact .stepAppL (ihf hf hf')
          · exact .stepAppR (iha ha ha')
    · intro a b iha ihb _ _ _ ht h; rw [rawFindStep0?] at h
      cases ht with | tensorI _ ha hb =>
      rcases hstep2 h with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
      · exact .stepPairL (iha ha ha')
      · exact .stepPairR (ihb hb hb')
    · intro s b ihs ihb _ _ _ ht h; rw [rawFindStep0?] at h
      cases hr : rawContractRoot0? hasA hasB (.letPair s b) with
      | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
      | none =>
          simp only [hr] at h; cases ht with | tensorE _ hs hb =>
          rcases hstep2 h with ⟨s', hs', rfl⟩ | ⟨b', hb', rfl⟩
          · exact .stepLetPairL (ihs hs hs')
          · exact .stepLetPairR (ihb hb hb')
    · intro ty v ihv _ _ _ ht h; rw [rawFindStep0?] at h; simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨v', hv', rfl⟩; cases ht with | oplusIL hv => exact .stepInl (ihv hv hv')
    · intro ty v ihv _ _ _ ht h; rw [rawFindStep0?] at h; simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨v', hv', rfl⟩; cases ht with | oplusIR hv => exact .stepInr (ihv hv hv')
    · intro env s u₁ u₂ ihe ihs ih1 ih2 _ _ _ ht h; rw [rawFindStep0?] at h
      cases hr : rawContractRoot0? hasA hasB (.caseSum env s u₁ u₂) with
      | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
      | none =>
          simp only [hr] at h; cases ht with | oplusE _ henv hs hu₁ hu₂ =>
          cases hs' : rawFindStep0? hasA hasB s with
          | some s' => simp [hs'] at h; subst h; exact .stepCaseScrut (ihs hs hs')
          | none =>
              simp only [hs'] at h
              cases he' : rawFindStep0List? hasA hasB env with
              | some env' => simp [he'] at h; subst h; exact .stepCaseEnv (ihe henv he')
              | none =>
                  simp only [he'] at h
                  rcases hstep2 h with ⟨u₁', h1', rfl⟩ | ⟨u₂', h2', rfl⟩
                  · exact .stepCaseL (ih1 hu₁ h1')
                  · exact .stepCaseR (ih2 hu₂ h2')
    · intro b ihb _ _ _ ht h; rw [rawFindStep0?] at h; simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨b', hb', rfl⟩; cases ht with | forallI hb => exact .stepTLam (ihb hb hb')
    · intro f ty ihf _ _ _ ht h; rw [rawFindStep0?] at h
      cases hr : rawContractRoot0? hasA hasB (.tApp f ty) with
      | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
      | none =>
          simp only [hr, Option.map_eq_some_iff] at h
          rcases h with ⟨f', hf', rfl⟩; cases ht with | forallE hf => exact .stepTApp (ihf hf hf')
    · intro arg? b iha _ _ _ _ ht h
      cases arg? with
      | none => simp [rawFindStep0?] at h
      | some s =>
          rw [rawFindStep0?] at h
          cases hr : rawContractRoot0? hasA hasB (.lightProm (some s) b) with
          | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
          | none =>
              simp only [hr, Option.map_eq_some_iff] at h
              rcases h with ⟨s', hs', rfl⟩; cases ht with | lightProm1 hs _ =>
              exact .stepLightPromArg (iha s rfl hs hs')
    · intro args b iha _ _ _ _ ht h; rw [rawFindStep0?] at h
      cases hr : rawContractRoot0? hasA hasB (.paraProm args b) with
      | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
      | none =>
          simp only [hr, Option.map_eq_some_iff] at h
          rcases h with ⟨args', ha', rfl⟩; cases ht with | paraProm hargs _ =>
          exact .stepParaPromArgs (iha hargs ha')
    · intro s b ihs ihb _ _ _ ht h; rw [rawFindStep0?] at h
      cases hr : rawContractRoot0? hasA hasB (.weakenBang s b) with
      | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
      | none =>
          simp only [hr] at h; cases ht with | weaken _ hs hb =>
          rcases hstep2 h with ⟨s', hs', rfl⟩ | ⟨b', hb', rfl⟩
          · exact .stepWeakenScrut (ihs hs hs')
          · exact .stepWeakenBody (ihb hb hb')
    · intro s b ihs ihb _ _ _ ht h; rw [rawFindStep0?] at h
      cases hr : rawContractRoot0? hasA hasB (.contractBang s b) with
      | some r => simp [hr] at h; subst h; exact rawContractRoot0_sound ht hr
      | none =>
          simp only [hr] at h; cases ht with | contract _ hs hb =>
          rcases hstep2 h with ⟨s', hs', rfl⟩ | ⟨b', hb', rfl⟩
          · exact .stepContractScrut (ihs hs hs')
          · exact .stepContractBody (ihb hb hb')
    · intro s hs; cases hs
    · intro t iht s he; cases he; exact iht
    · intro _ _ _ _ h; simp [rawFindStep0List?] at h
    · intro t ts iht ihts _ _ _ ht h; rw [rawFindStep0List?] at h
      cases ht with | cons _ h1 h2 =>
      rcases hstep2 h with ⟨t', ht', rfl⟩ | ⟨ts'', hts'', rfl⟩
      · exact .head (iht h1 ht')
      · exact .tail (ihts h2 hts'')
  exact ⟨hall.1, hall.2.2⟩

private theorem rawStepOr2_eq_none_iff {α β γ : Type} {f : α → γ} {g : β → γ}
    {oa : Option α} {ob : Option β} :
    rawStepOr2 f g oa ob = none ↔ oa = none ∧ ob = none := by
  cases oa <;> simp [rawStepOr2]

private theorem match_root_none_iff {r? f : Option LLLTerm} :
    (match r? with | some r => some r | none => f) = none ↔ r? = none ∧ f = none := by
  cases r? <;> simp

private theorem match_opt_none_iff {α : Type} {o : Option α} {f : α → Option LLLTerm}
    {g : Option LLLTerm} :
    (match o with | some a => f a | none => g) = none ↔
      (∀ a, o = some a → f a = none) ∧ (o = none → g = none) := by
  cases o <;> simp

mutual
  /-- Completeness of `rawFindStep0?`: returning `none` implies `Step0 hasA hasB` normal form. -/
  theorem rawFindStep0_none {hasA hasB : Bool} :
      ∀ {t t' : LLLTerm}, Step0 hasA hasB t t' → rawFindStep0? hasA hasB t = none → False
    | _, _, .betaUnit b hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .betaLolli _ _ _ hA _, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .betaTensor _ _ _ hA _ _, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .betaOplusL _ _ _ _ _ hA _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .betaOplusR _ _ _ _ _ hA _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .betaForall _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .betaWeaken0 _ _, h => by simp [rawFindStep0?, rawContractRoot0?] at h
    | _, _, .betaWeaken1 _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?] at h
    | _, _, .betaContract0 _ _ hB _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?, hB] at h
    | _, _, .betaContract1 _ _ _ hB _ _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?, hB] at h
    | _, _, .betaLightLight0 _ _ _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?] at h
    | _, _, .betaLightLight1 _ _ _ _ _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?] at h
    | _, _, .betaParaLight0 vs₁ vs₂ b₀ b _ _, h => by
        rw [rawFindStep0?, rawContractRoot0?] at h
        cases hfp : rawFindParaBox? b [] (vs₁ ++ [.lightProm none b₀] ++ vs₂) with
        | some r => rw [hfp] at h; cases h
        | none =>
            exact (rawFindParaBox_none_of_step [] (vs₁ ++ [.lightProm none b₀] ++ vs₂)
              vs₁ vs₂ (.lightProm none b₀) hfp rfl (Nat.zero_le _)).1 b₀ rfl
    | _, _, .betaParaLight1 vs₁ vs₂ s b₀ b _ _ _, h => by
        rw [rawFindStep0?, rawContractRoot0?] at h
        cases hfp : rawFindParaBox? b [] (vs₁ ++ [.lightProm (some s) b₀] ++ vs₂) with
        | some r => rw [hfp] at h; cases h
        | none =>
            exact (rawFindParaBox_none_of_step [] (vs₁ ++ [.lightProm (some s) b₀] ++ vs₂)
              vs₁ vs₂ (.lightProm (some s) b₀) hfp rfl (Nat.zero_le _)).2.1 s b₀ rfl
    | _, _, .betaParaPara vs₁ vs₂ iargs b₀ b _ _ _, h => by
        rw [rawFindStep0?, rawContractRoot0?] at h
        cases hfp : rawFindParaBox? b [] (vs₁ ++ [.paraProm iargs b₀] ++ vs₂) with
        | some r => rw [hfp] at h; cases h
        | none =>
            exact (rawFindParaBox_none_of_step [] (vs₁ ++ [.paraProm iargs b₀] ++ vs₂)
              vs₁ vs₂ (.paraProm iargs b₀) hfp rfl (Nat.zero_le _)).2.2 iargs b₀ rfl
    | _, _, .commLetUnitWeak _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commLetUnitCont _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commAppWeak _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commAppCont _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commLetPairWeak _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commLetPairCont _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commCaseSumWeak _ _ _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commCaseSumCont _ _ _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commTAppWeak _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commTAppCont _ _ _ hA, h => by simp [rawFindStep0?, rawContractRoot0?, hA] at h
    | _, _, .commWeakWeak _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?] at h
    | _, _, .commWeakCont _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?] at h
    | _, _, .commContWeak _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?] at h
    | _, _, .commContCont _ _ _, h => by simp [rawFindStep0?, rawContractRoot0?] at h
    | _, _, .stepLetUnitL (s := s) (b := b) hs, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hs h.2.1
    | _, _, .stepLetUnitR (s := s) (b := b) hb, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hb h.2.2
    | _, _, .stepLam (b := b) hb, h => by
        rw [rawFindStep0?, Option.map_eq_none_iff] at h
        exact rawFindStep0_none hb h
    | _, _, .stepAppL (f := f) (a := a) hf, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hf h.2.1
    | _, _, .stepAppR (f := f) (a := a) ha, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none ha h.2.2
    | _, _, .stepPairL (a := a) ha, h => by
        rw [rawFindStep0?, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none ha h.1
    | _, _, .stepPairR (a := a) (b := b) hb, h => by
        rw [rawFindStep0?, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hb h.2
    | _, _, .stepLetPairL (s := s) (b := b) hs, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hs h.2.1
    | _, _, .stepLetPairR (s := s) (b := b) hb, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hb h.2.2
    | _, _, .stepInl (v := v) hv, h => by
        rw [rawFindStep0?, Option.map_eq_none_iff] at h
        exact rawFindStep0_none hv h
    | _, _, .stepInr (v := v) hv, h => by
        rw [rawFindStep0?, Option.map_eq_none_iff] at h
        exact rawFindStep0_none hv h
    | _, _, .stepCaseEnv (env := env) (s := s) (u₁ := u₁) (u₂ := u₂) henv, h => by
        rw [rawFindStep0?, match_root_none_iff] at h
        have h2 := h.2
        cases hs' : rawFindStep0? hasA hasB s with
        | some s' => simp [hs'] at h2
        | none =>
            simp only [hs'] at h2
            cases he' : rawFindStep0List? hasA hasB env with
            | some env' => simp [he'] at h2
            | none => exact rawFindStep0List_none henv he'
    | _, _, .stepCaseScrut (env := env) (s := s) (u₁ := u₁) (u₂ := u₂) hs, h => by
        rw [rawFindStep0?, match_root_none_iff] at h
        cases hs' : rawFindStep0? hasA hasB s with
        | some s' => have h2 := h.2; simp [hs'] at h2
        | none => exact rawFindStep0_none hs hs'
    | _, _, .stepCaseL (env := env) (s := s) (u₁ := u₁) (u₂ := u₂) h1, h => by
        rw [rawFindStep0?, match_root_none_iff] at h
        have h2 := h.2
        cases hs' : rawFindStep0? hasA hasB s with
        | some s' => simp [hs'] at h2
        | none =>
            simp only [hs'] at h2
            cases he' : rawFindStep0List? hasA hasB env with
            | some env' => simp [he'] at h2
            | none =>
                simp only [he'] at h2
                rw [rawStepOr2_eq_none_iff] at h2
                exact rawFindStep0_none h1 h2.1
    | _, _, .stepCaseR (env := env) (s := s) (u₁ := u₁) (u₂ := u₂) h2, h => by
        rw [rawFindStep0?, match_root_none_iff] at h
        have hm := h.2
        cases hs' : rawFindStep0? hasA hasB s with
        | some s' => simp [hs'] at hm
        | none =>
            simp only [hs'] at hm
            cases he' : rawFindStep0List? hasA hasB env with
            | some env' => simp [he'] at hm
            | none =>
                simp only [he'] at hm
                rw [rawStepOr2_eq_none_iff] at hm
                exact rawFindStep0_none h2 hm.2
    | _, _, .stepTLam (b := b) hb, h => by
        rw [rawFindStep0?, Option.map_eq_none_iff] at h
        exact rawFindStep0_none hb h
    | _, _, .stepTApp (f := f) (ty := ty) hf, h => by
        rw [rawFindStep0?, match_root_none_iff, Option.map_eq_none_iff] at h
        exact rawFindStep0_none hf h.2
    | _, _, .stepLightPromArg (s := s) (b := b) hs, h => by
        rw [rawFindStep0?, match_root_none_iff, Option.map_eq_none_iff] at h
        exact rawFindStep0_none hs h.2
    | _, _, .stepParaPromArgs (args := args) (b := b) ha, h => by
        rw [rawFindStep0?, match_root_none_iff, Option.map_eq_none_iff] at h
        exact rawFindStep0List_none ha h.2
    | _, _, .stepWeakenScrut (s := s) (b := b) hs, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hs h.2.1
    | _, _, .stepWeakenBody (s := s) (b := b) hb, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hb h.2.2
    | _, _, .stepContractScrut (s := s) (b := b) hs, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hs h.2.1
    | _, _, .stepContractBody (s := s) (b := b) hb, h => by
        rw [rawFindStep0?, match_root_none_iff, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none hb h.2.2

  /-- List version of `rawFindStep0_none`. -/
  theorem rawFindStep0List_none {hasA hasB : Bool} :
      ∀ {ts ts' : List LLLTerm}, Step0List hasA hasB ts ts' →
        rawFindStep0List? hasA hasB ts = none → False
    | _, _, .head (t := t) ht, h => by
        rw [rawFindStep0List?, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0_none ht h.1
    | _, _, .tail (t := t) (ts := ts) hts, h => by
        rw [rawFindStep0List?, rawStepOr2_eq_none_iff] at h
        exact rawFindStep0List_none hts h.2
end

/-- Single-step totalized depth-`0` reducer `(rawFindStep0? hasA hasB t).getD t`. -/
def rawStep0 (hasA hasB : Bool) (t : LLLTerm) : LLLTerm :=
  (rawFindStep0? hasA hasB t).getD t

/-- Iterative `Phase 0a` followed by `Phase 0b` depth-`0` normalizer with budget `gas` per phase. -/
def normDepth0Of (gas : Nat) (t : LLLTerm) : LLLTerm :=
  Nat.iterate (rawStep0 false true) gas (Nat.iterate (rawStep0 true false) gas t)

mutual
  /-- Apply `f` to every immediate depth-`1` modal box body (`lightProm _ b`, `paraProm _ b`)
  while traversing depth-`0` subterms (`caseSum`, `args`, `lightProm (some s)`). -/
  def mapDepth1Boxes (f : LLLTerm → LLLTerm) : LLLTerm → LLLTerm
    | .var i => .var i
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (mapDepth1Boxes f s) (mapDepth1Boxes f b)
    | .lam ty b => .lam ty (mapDepth1Boxes f b)
    | .app g a => .app (mapDepth1Boxes f g) (mapDepth1Boxes f a)
    | .pair a b => .pair (mapDepth1Boxes f a) (mapDepth1Boxes f b)
    | .letPair s b => .letPair (mapDepth1Boxes f s) (mapDepth1Boxes f b)
    | .inl ty v => .inl ty (mapDepth1Boxes f v)
    | .inr ty v => .inr ty (mapDepth1Boxes f v)
    | .caseSum env s u₁ u₂ =>
        .caseSum (mapDepth1BoxesList f env) (mapDepth1Boxes f s)
          (mapDepth1Boxes f u₁) (mapDepth1Boxes f u₂)
    | .tLam b => .tLam (mapDepth1Boxes f b)
    | .tApp g ty => .tApp (mapDepth1Boxes f g) ty
    | .lightProm arg? b => .lightProm (mapDepth1BoxesOpt f arg?) (f b)
    | .paraProm args b => .paraProm (mapDepth1BoxesList f args) (f b)
    | .weakenBang s b => .weakenBang (mapDepth1Boxes f s) (mapDepth1Boxes f b)
    | .contractBang s b => .contractBang (mapDepth1Boxes f s) (mapDepth1Boxes f b)

  /-- Optional subterm version of `mapDepth1Boxes`. -/
  def mapDepth1BoxesOpt (f : LLLTerm → LLLTerm) : Option LLLTerm → Option LLLTerm
    | none => none
    | some t => some (mapDepth1Boxes f t)

  /-- List version of `mapDepth1Boxes`. -/
  def mapDepth1BoxesList (f : LLLTerm → LLLTerm) : List LLLTerm → List LLLTerm
    | [] => []
    | t :: ts => mapDepth1Boxes f t :: mapDepth1BoxesList f ts
end

/-- Stratified depth-`d` normalizer using phase step budget `gas`: runs `normDepth0Of gas`, then
normalizes all immediate depth-`1` box bodies at depth `d - 1`. -/
def normAtDepthOf (gas : Nat) : Nat → LLLTerm → LLLTerm
  | 0, t => normDepth0Of gas t
  | d + 1, t => mapDepth1Boxes (normAtDepthOf gas d) (normDepth0Of gas t)

private theorem iterRawStep0a_spec :
    ∀ (gas : Nat) {Γ : LinCtx} {t : LLLTerm} {A : LLLTy},
      HasLLLType Γ t A → meas0a t ≤ gas →
      let t' := Nat.iterate (rawStep0 true false) gas t
      ∃ n ≤ meas0a t, LLLSteps t n t' ∧ NormalForm Step0a t' ∧
        termSize t' ≤ termSize t ∧ boxDepth t' ≤ boxDepth t
  | 0, _, t, _, _, hgas => by
      have hm := (size0_bounds t).1
      simp only [meas0a] at hgas; omega
  | gas + 1, Γ, t, A, ht, hgas => by
      rw [Function.iterate_succ_apply, show rawStep0 true false t = (rawFindStep0? true false t).getD t from rfl]
      cases hf : rawFindStep0? true false t with
      | none =>
          have hnf : NormalForm Step0a t := fun _ hs => rawFindStep0_none hs hf
          have hidem : ∀ n, Nat.iterate (rawStep0 true false) n t = t := by
            intro n; induction n with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply, rawStep0, hf, Option.getD_none, ih]
          simp only [Option.getD_none, hidem]
          exact ⟨0, Nat.zero_le _, .refl t, hnf, Nat.le_refl _, Nat.le_refl _⟩
      | some u =>
          simp only [Option.getD_some]
          have hs0 : Step0a t u := rawFindStep0_sound.1 t ht hf
          have hlstep : LLLStep t u := step0_to_lllStep hs0
          have hu : HasLLLType Γ u A := lllSteps_preserves_typing (.step hlstep (.refl u)) ht
          have hdec := (step0a_decreases_meas0a hs0).2.2.2
          have hsz := step0a_preserves_termSize hs0
          have hbd := lllStep_preserves_boxDepth hlstep
          obtain ⟨n, hn, hred, hnf, hsz', hbd'⟩ := iterRawStep0a_spec gas hu (by omega)
          exact ⟨n + 1, by omega, .step hlstep hred, hnf,
            Nat.le_trans hsz' hsz, Nat.le_trans hbd' hbd⟩

private theorem iterRawStep0b_spec :
    ∀ (gas : Nat) {Γ : LinCtx} {t : LLLTerm} {A : LLLTy},
      HasLLLType Γ t A → meas0b t ≤ gas → NoBetaMulAndElimComm0 t →
      let t' := Nat.iterate (rawStep0 false true) gas t
      ∃ n ≤ meas0b t, LLLSteps t n t' ∧ NormalForm StepAt0 t' ∧
        termSize t' ≤ termSize t + spineWeight 0 t ∧ boxDepth t' ≤ boxDepth t
  | 0, _, t, _, _, hgas, _ => by
      have hm : 1 ≤ meas0b t := by have := termSize_pos t; simp only [meas0b]; omega
      omega
  | gas + 1, Γ, t, A, ht, hgas, hno => by
      rw [Function.iterate_succ_apply, show rawStep0 false true t = (rawFindStep0? false true t).getD t from rfl]
      cases hf : rawFindStep0? false true t with
      | none =>
          have hnf0b : NormalForm Step0b t := fun _ hs => rawFindStep0_none hs hf
          have hnf0 : NormalForm StepAt0 t := fun _ hs =>
            normal_step0b_noBetaMul_to_stepAt0 hnf0b hno hs
          have hidem : ∀ n, Nat.iterate (rawStep0 false true) n t = t := by
            intro n; induction n with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply, rawStep0, hf, Option.getD_none, ih]
          simp only [Option.getD_none, hidem]
          exact ⟨0, Nat.zero_le _, .refl t, hnf0, Nat.le_add_right _ _, Nat.le_refl _⟩
      | some u =>
          simp only [Option.getD_some]
          have hs0 : Step0b t u := rawFindStep0_sound.1 t ht hf
          have hlstep : LLLStep t u := step0_to_lllStep hs0
          have hu : HasLLLType Γ u A := lllSteps_preserves_typing (.step hlstep (.refl u)) ht
          have hdec := step0b_decreases_meas0b hs0
          have hno' := step0b_preserves_noBetaMul hs0 hno
          have hbd := lllStep_preserves_boxDepth hlstep
          obtain ⟨n, hn, hred, hnf, hsz', hbd'⟩ := iterRawStep0b_spec gas hu (by omega) hno'
          exact ⟨n + 1, by omega, .step hlstep hred, hnf,
            by have := hdec.2; omega, Nat.le_trans hbd' hbd⟩

private theorem three_mul_two_sq_tok (n : Nat) :
    (3 * n + 2) * (3 * n + 2) = 9 * (n * n) + 12 * n + 4 := by
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have h1 : 3 * n * (3 * n) = 9 * (n * n) := by
    rw [Nat.mul_assoc 3 n (3 * n), Nat.mul_left_comm n 3 n, ← Nat.mul_assoc 3 3 (n * n)]
  have h2 : 3 * n * 2 = 6 * n := by rw [Nat.mul_right_comm 3 n 2]
  have h3 : 2 * (3 * n) = 6 * n := by rw [← Nat.mul_assoc]
  omega

private theorem normDepth0Of_spec {gas : Nat} {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType Γ t A) (hgas : (2 * termSize t) * (2 * termSize t) ≤ gas) :
    let res := normDepth0Of gas t
    ∃ n, LLLSteps t n res ∧ NormalForm StepAt0 res ∧ boxDepth res ≤ boxDepth t ∧
      (boxDepth t = 0 → n ≤ (2 * termSize t) * (2 * termSize t)) ∧
      (2 ≤ termSize t → termSize res ≤ 2 * (termSize t * termSize t) - 1 ∧
        n ≤ 3 * (termSize t * termSize t)) ∧
      termSize res ≤ (2 * termSize t) * (2 * termSize t) := by
  have h2S : (2 * termSize t) * (2 * termSize t) = 4 * (termSize t * termSize t) := by
    rw [Nat.mul_assoc 2, Nat.mul_left_comm (termSize t) 2, ← Nat.mul_assoc]
  have hm0a := meas0a_le_quad t
  have hg1 : meas0a t ≤ gas := by
    rcases Nat.lt_or_ge (termSize t) 2 with hlt | hge
    · have ht1 : termSize t = 1 := by have := termSize_pos t; omega
      rw [ht1] at hm0a hgas; omega
    · have hmul : 2 * termSize t ≤ termSize t * termSize t := Nat.mul_le_mul_right _ hge
      omega
  obtain ⟨n1, hn1, hred1, hnf1, hsz1, hbd1⟩ := iterRawStep0a_spec gas ht hg1
  let r1 := Nat.iterate (rawStep0 true false) gas t
  have hr1_ty : HasLLLType Γ r1 A := lllSteps_preserves_typing hred1 ht
  have hno : NoBetaMulAndElimComm0 r1 := step0a_normal_to_noBetaMul hnf1
  have hm0b := meas0b_le_quad r1
  have hsp := spineWeight_zero_bounds r1
  have hsz1' : termSize r1 ≤ termSize t := hsz1
  have hbd1' : boxDepth r1 ≤ boxDepth t := hbd1
  have hsq : termSize r1 * termSize r1 ≤ termSize t * termSize t := Nat.mul_le_mul hsz1' hsz1'
  have hg2 : meas0b r1 ≤ gas := by
    rw [h2S] at hgas
    rcases Nat.lt_or_ge (termSize t) 2 with hlt | hge
    · have ht1 : termSize t = 1 := by have := termSize_pos t; omega
      have hr1_1 : termSize r1 = 1 := by have := termSize_pos r1; omega
      have hm0b1 := hm0b.2
      rw [hr1_1] at hm0b1; rw [ht1] at hgas; omega
    · have hm0b2 := hm0b.2
      have hdiv2 : termSize r1 * termSize r1 / 8 ≤ termSize t * termSize t / 8 :=
        Nat.div_le_div_right hsq
      have hsp2 : 16 * spineWeight 0 r1 ≤ 9 * (termSize r1 * termSize r1) + 12 * termSize r1 + 4 := by
        rw [three_mul_two_sq_tok] at hsp; exact hsp.2
      have hmul : 2 * termSize t ≤ termSize t * termSize t := Nat.mul_le_mul_right _ hge
      omega
  obtain ⟨n2, hn2, hred2, hnf2, hsz2, hbd2⟩ := iterRawStep0b_spec gas hr1_ty hg2 hno
  let r2 := Nat.iterate (rawStep0 false true) gas r1
  have hsz2' : termSize r2 ≤ termSize r1 + spineWeight 0 r1 := hsz2
  have hbd2' : boxDepth r2 ≤ boxDepth r1 := hbd2
  have hred2' : LLLSteps r1 n2 r2 := hred2
  have hnf2' : NormalForm StepAt0 r2 := hnf2
  have hbd_res : boxDepth r2 ≤ boxDepth t := Nat.le_trans hbd2' hbd1'
  have hsz_res : termSize r2 ≤ (2 * termSize t) * (2 * termSize t) := by
    rw [h2S]
    rcases Nat.lt_or_ge (termSize t) 2 with hlt | hge
    · have ht1 : termSize t = 1 := by have := termSize_pos t; omega
      have hr1_1 : termSize r1 = 1 := by have := termSize_pos r1; omega
      have hsp1 := hsp.2
      rw [hr1_1] at hsp1
      rw [ht1]; omega
    · have hsp2 : 16 * spineWeight 0 r1 ≤ 9 * (termSize r1 * termSize r1) + 12 * termSize r1 + 4 := by
        rw [three_mul_two_sq_tok] at hsp; exact hsp.2
      have hmul : 2 * termSize t ≤ termSize t * termSize t := Nat.mul_le_mul_right _ hge
      omega
  refine ⟨n1 + n2, lllSteps_trans hred1 hred2', hnf2', hbd_res, fun hd0 => ?_, fun hS => ?_, hsz_res⟩
  · have hdr1 : boxDepth r1 = 0 := by omega
    have hb0 := hm0b.1 hdr1
    have hdiv2 : termSize r1 * termSize r1 / 8 ≤ termSize t * termSize t / 8 :=
      Nat.div_le_div_right hsq
    rw [h2S]
    rcases Nat.lt_or_ge (termSize t) 2 with hlt | hge
    · have ht1 : termSize t = 1 := by have := termSize_pos t; omega
      have hr1_1 : termSize r1 = 1 := by have := termSize_pos r1; omega
      rw [ht1] at hm0a; rw [hr1_1] at hb0; rw [ht1]; omega
    · have hmul : 2 * termSize t ≤ termSize t * termSize t := Nat.mul_le_mul_right _ hge
      omega
  · have hsp2 : 16 * spineWeight 0 r1 ≤ 9 * (termSize r1 * termSize r1) + 12 * termSize r1 + 4 := by
      rw [three_mul_two_sq_tok] at hsp; exact hsp.2
    have hm0b2 := hm0b.2
    have hmul : 2 * termSize t ≤ termSize t * termSize t := Nat.mul_le_mul_right _ hS
    have h4 : 4 ≤ termSize t * termSize t := Nat.mul_le_mul hS hS
    have hdiv2 : termSize r1 * termSize r1 / 8 ≤ termSize t * termSize t / 8 :=
      Nat.div_le_div_right hsq
    change termSize r2 ≤ 2 * (termSize t * termSize t) - 1 ∧ n1 + n2 ≤ 3 * (termSize t * termSize t)
    omega

private theorem topKind_eq_1 {s} (h : topKind s = 1) : s = .unitVal := by
  cases s with | unitVal => rfl | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_3 {s} (h : topKind s = 3) : ∃ A b, s = .lam A b := by
  cases s with
  | lam _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_5 {s} (h : topKind s = 5) : ∃ a b, s = .pair a b := by
  cases s with
  | pair _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_7 {s} (h : topKind s = 7) : ∃ A v, s = .inl A v := by
  cases s with
  | inl _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_8 {s} (h : topKind s = 8) : ∃ A v, s = .inr A v := by
  cases s with
  | inr _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_10 {s} (h : topKind s = 10) : ∃ b, s = .tLam b := by
  cases s with
  | tLam _ => exact ⟨_, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_12 {s} (h : topKind s = 12) : ∃ b, s = .lightProm none b := by
  cases s with
  | lightProm o _ => (cases o with | none => exact ⟨_, rfl⟩ | some _ => simp [topKind] at h)
  | _ => simp [topKind] at h
private theorem topKind_eq_14 {s} (h : topKind s = 14) : ∃ a b, s = .weakenBang a b := by
  cases s with
  | weakenBang _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_15 {s} (h : topKind s = 15) : ∃ a b, s = .contractBang a b := by
  cases s with
  | contractBang _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_16 {s} (h : topKind s = 16) : ∃ a b, s = .lightProm (some a) b := by
  cases s with
  | lightProm o _ => (cases o with | none => simp [topKind] at h | some _ => exact ⟨_, _, rfl⟩)
  | _ => simp [topKind] at h

private theorem list_split_at : ∀ (xs : List LLLTerm) (i : Nat) (hi : i < xs.length),
    xs = xs.take i ++ xs[i]'hi :: xs.drop (i + 1)
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
      simp only [List.take, List.drop, List.getElem_cons_succ]
      exact congrArg (x :: ·) (list_split_at xs i (Nat.lt_of_succ_lt_succ hi))

private theorem betaOplus_occ_of_typed {Bs : List LLLTy} {env : List LLLTerm} {A : LLLTy} {u : LLLTerm}
    {C : LLLTy} (hlen : Bs.length = env.length) (hu : HasLLLType (some A :: Bs.map some) u C) :
    occCount 0 u ≤ 1 ∧ (∀ i, i < env.length → occCount (i + 1) u ≤ 1) ∧ closedAt (env.length + 1) u = true := by
  have hc := hasLLLType_occ_closed.1 hu
  refine ⟨by simpa [lllSlotWt] using hc.1 0, ?_, by simpa [hlen] using hc.2⟩
  intro i hi; have hg := List.getElem?_eq_getElem (by simp [hlen, hi] : i < (Bs.map some).length)
  simp only [List.getElem_map] at hg; simpa [hg, lllSlotWt] using hc.1 (i + 1)

private inductive TopKindList : List LLLTerm → List LLLTerm → Prop where
  | nil : TopKindList [] []
  | cons {x y : LLLTerm} {xs ys : List LLLTerm} :
      topKind y = topKind x → TopKindList xs ys → TopKindList (x :: xs) (y :: ys)

private theorem topKindList_split : ∀ {xs ys : List LLLTerm}, TopKindList xs ys →
    ∀ (vs₁ vs₂ : List LLLTerm) (y : LLLTerm), ys = vs₁ ++ [y] ++ vs₂ →
    ∃ i, ∃ hi : i < xs.length, topKind y = topKind (xs[i]'hi)
  | _, _, .nil, _, _, _, heq => by
      have := congrArg List.length heq; simp at this
  | _ :: _, _ :: _, .cons hk _, [], _, _, heq => by
      simp only [List.nil_append, List.singleton_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨0, Nat.zero_lt_succ _, hk⟩
  | _ :: _, _ :: _, .cons _ hrest, _ :: vs₁, vs₂, y, heq => by
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨_, h2⟩
      obtain ⟨i, hi, hk'⟩ := topKindList_split hrest vs₁ vs₂ y h2
      exact ⟨i + 1, Nat.succ_lt_succ hi, hk'⟩

private theorem hasLLLTypeList_getElem_idx {Γ : LinCtx} {ts : List LLLTerm} {As : List LLLTy}
    (hts : HasLLLTypeList Γ ts As) {i : Nat} (hi : i < ts.length) :
    ∃ Γᵢ, HasLLLType Γᵢ (ts[i]'hi) (As[i]'(by rw [← hts.length_eq]; exact hi)) :=
  let hi_as : i < As.length := by rw [← hts.length_eq]; exact hi
  hasLLLTypeList_getElem_tok hts (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi_as)

private theorem pow_add_linear_lower_tok (a b : Nat) :
    ∀ {m : Nat}, 1 ≤ m → a ^ m + m * a ^ (m - 1) * b ≤ (a + b) ^ m
  | 0, hm => False.elim (Nat.not_succ_le_zero 0 hm)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := pow_add_linear_lower_tok a b (m := k + 1) (Nat.le_add_left 1 k)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hpow : a ^ (k + 1) ≤ (a + b) ^ (k + 1) :=
        Nat.pow_le_pow_left (Nat.le_add_right a b) (k + 1)
      have hm1 : a ^ (k + 1) * a + (k + 1) * a ^ k * b * a ≤ (a + b) ^ (k + 1) * a := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right a ih
      have hm2 : a ^ (k + 1) * b ≤ (a + b) ^ (k + 1) * b := Nat.mul_le_mul_right b hpow
      have hmid : (k + 1) * a ^ k * b * a = (k + 1) * a ^ (k + 1) * b := by
        rw [Nat.mul_right_comm ((k + 1) * a ^ k) b a, Nat.mul_assoc (k + 1) (a ^ k) a,
          ← Nat.pow_succ a k]
      have hadd : (k + 2) * a ^ (k + 1) * b =
          (k + 1) * a ^ (k + 1) * b + a ^ (k + 1) * b := by
        rw [Nat.succ_mul, Nat.add_mul]
      have hsub : k + 2 - 1 = k + 1 := rfl
      rw [hsub, Nat.pow_succ (a + b) (k + 1), Nat.mul_add, Nat.pow_succ a (k + 1), hadd]
      omega

private theorem normDepth0_mapBoxes_rec (d S_max : Nat) (f : LLLTerm → LLLTerm)
    (ih : ∀ {Γ' : LinCtx} {u : LLLTerm} {B : LLLTy},
      HasLLLType Γ' u B → boxDepth u ≤ d → termSize u ≤ S_max →
      ∃ m, LLLSteps u m (f u) ∧ NormalForm LLLStep (f u) ∧
        m ≤ (2 * termSize u) ^ (2 ^ (d + 1)) ∧ termSize (f u) ≤ (2 * termSize u) ^ (2 ^ (d + 1))) :
    (∀ {Γ : LinCtx} {u : LLLTerm} {A : LLLTy},
      HasLLLType Γ u A → NormalForm StepAt0 u → boxDepth u ≤ d + 1 → termSize u ≤ S_max →
      ∃ m, LLLSteps u m (mapDepth1Boxes f u) ∧ NormalForm LLLStep (mapDepth1Boxes f u) ∧
        topKind (mapDepth1Boxes f u) = topKind u ∧
        m ≤ sumBox1Pow (2 ^ (d + 1)) u ∧
        termSize (mapDepth1Boxes f u) ≤ (2 * termSize u) ^ (2 ^ (d + 1))) ∧
    (∀ {Γ : LinCtx} {us : List LLLTerm} {As : List LLLTy},
      HasLLLTypeList Γ us As → NormalForm StepAt0List us → boxDepthList us ≤ d + 1 →
      termSizeList us ≤ S_max →
      ∃ m, LLLStepsList us m (mapDepth1BoxesList f us) ∧ NormalForm LLLStepList (mapDepth1BoxesList f us) ∧
        TopKindList us (mapDepth1BoxesList f us) ∧
        m ≤ sumBox1PowList (2 ^ (d + 1)) us ∧
        termSizeList (mapDepth1BoxesList f us) ≤ (2 * termSizeList us) ^ (2 ^ (d + 1))) := by
  let M := 2 ^ (d + 1)
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  have hpow2 : ∀ {a b c : Nat}, a + b ≤ c → (2 * a) ^ M + (2 * b) ^ M ≤ (2 * c) ^ M := by
    intro a b c hsum
    have hpow : ∀ {x y m : Nat}, 1 ≤ m → x ^ m + y ^ m ≤ (x + y) ^ m := by
      intro x y m hm
      induction m with
      | zero => cases hm
      | succ k ihk =>
          cases k with
          | zero => simp
          | succ m' =>
              have ik := ihk (Nat.succ_pos _)
              have hx : x ^ (m' + 1) ≤ (x + y) ^ (m' + 1) := Nat.pow_le_pow_left (Nat.le_add_right x y) _
              have hy : y ^ (m' + 1) ≤ (x + y) ^ (m' + 1) := Nat.pow_le_pow_left (Nat.le_add_left y x) _
              have h1 := Nat.mul_le_mul_right x hx
              have h2 := Nat.mul_le_mul_right y hy
              rw [Nat.pow_succ _ (m' + 1), Nat.pow_succ _ (m' + 1), Nat.pow_succ _ (m' + 1), Nat.mul_add]
              omega
    exact Nat.le_trans (hpow hM_pos (x := 2 * a) (y := 2 * b)) (Nat.pow_le_pow_left (by omega) M)
  have hpow_mono : ∀ {a b : Nat}, a ≤ b → (2 * a) ^ M ≤ (2 * b) ^ M := fun hab =>
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hab) M
  have hbin_sz : ∀ {s₁ s₂ a b c : Nat}, s₁ ≤ (2 * a) ^ M → s₂ ≤ (2 * b) ^ M →
      a + b + 1 ≤ c → 1 + s₁ + s₂ ≤ (2 * c) ^ M := by
    intro s₁ s₂ a b c hs₁ hs₂ hsum
    have h1 : 1 ≤ (2 * 1) ^ M := Nat.one_le_pow _ _ (by decide)
    have hp1 := hpow2 (a := a) (b := b) (c := a + b) (Nat.le_refl _)
    have hp2 := hpow2 (a := a + b) (b := 1) (c := c) hsum
    omega
  have hun_sz : ∀ {s₁ a c : Nat}, s₁ ≤ (2 * a) ^ M → a + 1 ≤ c → 1 + s₁ ≤ (2 * c) ^ M := by
    intro s₁ a c hs₁ hsum
    have h1 : 1 ≤ (2 * 1) ^ M := Nat.one_le_pow _ _ (by decide)
    have hp := hpow2 (a := a) (b := 1) (c := c) hsum
    omega
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi _ _ _
    refine ⟨0, .refl _, (fun z hs => by cases hs), rfl, Nat.zero_le _, ?_⟩
    simp [mapDepth1Boxes, termSize]; exact Nat.one_le_pow _ _ (by decide)
  · intro Γ _ _ _
    refine ⟨0, .refl _, (fun z hs => by cases hs), rfl, Nat.zero_le _, ?_⟩
    simp [mapDepth1Boxes, termSize]; exact Nat.one_le_pow _ _ (by decide)
  · intro Γ₁ Γ₂ Γ s b C hsp hs hb ihs ihb hnf hd hsz
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨m₁, hr₁, hns', hks, hm₁, hsz₁⟩ :=
      ihs (fun z h => hnf _ (.stepLetUnitL h)) hd.1 (by simp [termSize] at hsz; omega)
    obtain ⟨m₂, hr₂, hnb', _, hm₂, hsz₂⟩ :=
      ihb (fun z h => hnf _ (.stepLetUnitR h)) hd.2 (by simp [termSize] at hsz; omega)
    refine ⟨m₁ + m₂, lllSteps_trans (lllSteps_letUnitL hr₁) (lllSteps_letUnitR hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega,
      by simp only [mapDepth1Boxes, termSize]; exact hbin_sz hsz₁ hsz₂ (by simp [termSize])⟩
    dsimp only [mapDepth1Boxes] at hstep
    generalize hms : mapDepth1Boxes f s = ms at hstep
    rw [hms] at hks
    cases hstep with
    | betaUnit _ =>
        rcases topKind_eq_1 (by simpa [topKind] using hks.symm) with rfl
        exact hnf b (.betaUnit b rfl)
    | commLetUnitWeak s₀ s₁ _ =>
        obtain ⟨a, c, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commLetUnitWeak a c b rfl)
    | commLetUnitCont s₀ s₁ _ =>
        obtain ⟨a, c, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commLetUnitCont a c b rfl)
    | stepLetUnitL h => exact hns' _ (hms ▸ h)
    | stepLetUnitR h => exact hnb' _ h
  · intro Γ A B b hb ihb hnf hd hsz
    simp only [boxDepth] at hd
    obtain ⟨m, hr, hnb', _, hm, hszb⟩ :=
      ihb (fun z h => hnf _ (.stepLam h)) hd (by simp [termSize] at hsz; omega)
    exact ⟨m, lllSteps_lam hr, fun z hs => by cases hs with | stepLam h => exact hnb' _ h,
      rfl, hm, by simp only [mapDepth1Boxes, termSize]; exact hun_sz hszb (by simp [termSize])⟩
  · intro Γ₁ Γ₂ Γ f_A f_B f₀ a hsp hf ha ihf iha hnf hd hsz
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨m₁, hr₁, hnf', hkf, hm₁, hsz₁⟩ :=
      ihf (fun z h => hnf _ (.stepAppL h)) hd.1 (by simp [termSize] at hsz; omega)
    obtain ⟨m₂, hr₂, hna', _, hm₂, hsz₂⟩ :=
      iha (fun z h => hnf _ (.stepAppR h)) hd.2 (by simp [termSize] at hsz; omega)
    refine ⟨m₁ + m₂, lllSteps_trans (lllSteps_appL hr₁) (lllSteps_appR hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega,
      by simp only [mapDepth1Boxes, termSize]; exact hbin_sz hsz₁ hsz₂ (by simp [termSize])⟩
    dsimp only [mapDepth1Boxes] at hstep
    generalize hmf : mapDepth1Boxes f f₀ = mf at hstep
    rw [hmf] at hkf
    cases hstep with
    | betaLolli _ body _ _ =>
        obtain ⟨ty₀, b₀, rfl⟩ := topKind_eq_3 (by simpa [topKind] using hkf.symm)
        cases hf with | lolliI hb₀ =>
        exact hnf _ (.betaLolli f_A b₀ a rfl (by simpa [lllSlotWt] using (hasLLLType_occ_closed.1 hb₀).1 0))
    | commAppWeak s₀ f₁ _ =>
        obtain ⟨s₀, f₁, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.commAppWeak s₀ f₁ a rfl)
    | commAppCont s₀ f₁ _ =>
        obtain ⟨s₀, f₁, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.commAppCont s₀ f₁ a rfl)
    | stepAppL h => exact hnf' _ (hmf ▸ h)
    | stepAppR h => exact hna' _ h
  · intro Γ₁ Γ₂ Γ A B a b hsp ha hb iha ihb hnf hd hsz
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨m₁, hr₁, hna', _, hm₁, hsz₁⟩ :=
      iha (fun z h => hnf _ (.stepPairL h)) hd.1 (by simp [termSize] at hsz; omega)
    obtain ⟨m₂, hr₂, hnb', _, hm₂, hsz₂⟩ :=
      ihb (fun z h => hnf _ (.stepPairR h)) hd.2 (by simp [termSize] at hsz; omega)
    refine ⟨m₁ + m₂, lllSteps_trans (lllSteps_pairL hr₁) (lllSteps_pairR hr₂),
      fun z hstep => by cases hstep with | stepPairL h => exact hna' _ h | stepPairR h => exact hnb' _ h,
      rfl, by simp only [sumBox1Pow]; omega,
      by simp only [mapDepth1Boxes, termSize]; exact hbin_sz hsz₁ hsz₂ (by simp [termSize])⟩
  · intro Γ₁ Γ₂ Γ A B C s b hsp hs hb ihs ihb hnf hd hsz
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨m₁, hr₁, hns', hks, hm₁, hsz₁⟩ :=
      ihs (fun z h => hnf _ (.stepLetPairL h)) hd.1 (by simp [termSize] at hsz; omega)
    obtain ⟨m₂, hr₂, hnb', _, hm₂, hsz₂⟩ :=
      ihb (fun z h => hnf _ (.stepLetPairR h)) hd.2 (by simp [termSize] at hsz; omega)
    refine ⟨m₁ + m₂, lllSteps_trans (lllSteps_letPairL hr₁) (lllSteps_letPairR hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega,
      by simp only [mapDepth1Boxes, termSize]; exact hbin_sz hsz₁ hsz₂ (by simp [termSize])⟩
    dsimp only [mapDepth1Boxes] at hstep
    generalize hms : mapDepth1Boxes f s = ms at hstep
    rw [hms] at hks
    cases hstep with
    | betaTensor x y _ _ _ =>
        obtain ⟨p₁, p₂, rfl⟩ := topKind_eq_5 (by simpa [topKind] using hks.symm)
        have h0 : occCount 0 b ≤ 1 := by simpa [lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 0
        have h1 : occCount 1 b ≤ 1 := by simpa [lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 1
        exact hnf _ (.betaTensor p₁ p₂ b rfl h0 h1)
    | commLetPairWeak s₀ p₀ _ =>
        obtain ⟨s₀, p₀, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commLetPairWeak s₀ p₀ b rfl)
    | commLetPairCont s₀ p₀ _ =>
        obtain ⟨s₀, p₀, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commLetPairCont s₀ p₀ b rfl)
    | stepLetPairL h => exact hns' _ (hms ▸ h)
    | stepLetPairR h => exact hnb' _ h
  · intro Γ A B v hv ihv hnf hd hsz
    obtain ⟨m, hr, hnv', _, hm, hszv⟩ :=
      ihv (fun z h => hnf _ (.stepInl h)) hd (by simp [termSize] at hsz; omega)
    exact ⟨m, lllSteps_inl hr, fun z hs => by cases hs with | stepInl h => exact hnv' _ h,
      rfl, hm, by simp only [mapDepth1Boxes, termSize]; exact hun_sz hszv (by simp [termSize])⟩
  · intro Γ A B v hv ihv hnf hd hsz
    obtain ⟨m, hr, hnv', _, hm, hszv⟩ :=
      ihv (fun z h => hnf _ (.stepInr h)) hd (by simp [termSize] at hsz; omega)
    exact ⟨m, lllSteps_inr hr, fun z hs => by cases hs with | stepInr h => exact hnv' _ h,
      rfl, hm, by simp only [mapDepth1Boxes, termSize]; exact hun_sz hszv (by simp [termSize])⟩
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp henv hs hu₁ hu₂ ihe ihs ih1 ih2 hnf hd hsz
    have hnfe : NormalForm StepAt0List env := fun z h => hnf _ (.stepCaseEnv h)
    have hnfs : NormalForm StepAt0 s := fun z h => hnf _ (.stepCaseScrut h)
    have hnf1 : NormalForm StepAt0 u₁ := fun z h => hnf _ (.stepCaseL h)
    have hnf2 : NormalForm StepAt0 u₂ := fun z h => hnf _ (.stepCaseR h)
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨me, hre, hne', _, hme, hsze⟩ := ihe hnfe hd.1.1 (by simp [termSize] at hsz; omega)
    obtain ⟨ms, hrs, hns', hks, hms, hszs⟩ := ihs hnfs hd.1.2 (by simp [termSize] at hsz; omega)
    obtain ⟨m1, hr1, hn1', _, hm1, hsz1⟩ := ih1 hnf1 hd.2.1 (by simp [termSize] at hsz; omega)
    obtain ⟨m2, hr2, hn2', _, hm2, hsz2⟩ := ih2 hnf2 hd.2.2 (by simp [termSize] at hsz; omega)
    have hsz_all : termSize (.caseSum (mapDepth1BoxesList f env) (mapDepth1Boxes f s)
          (mapDepth1Boxes f u₁) (mapDepth1Boxes f u₂)) ≤ (2 * termSize (.caseSum env s u₁ u₂)) ^ M := by
      have h12 := Nat.le_trans (Nat.add_le_add hsze hszs)
        (hpow2 (a := termSizeList env) (b := termSize s) (c := termSizeList env + termSize s)
          (Nat.le_refl _))
      have h34 := Nat.le_trans (Nat.add_le_add hsz1 hsz2)
        (hpow2 (a := termSize u₁) (b := termSize u₂) (c := termSize u₁ + termSize u₂)
          (Nat.le_refl _))
      have h1234 := Nat.le_trans (Nat.add_le_add h12 h34)
        (hpow2 (a := termSizeList env + termSize s) (b := termSize u₁ + termSize u₂)
          (c := termSizeList env + termSize s + termSize u₁ + termSize u₂) (by omega))
      have h1 : 1 ≤ (2 * 1) ^ M := Nat.one_le_pow _ _ (by decide)
      have hfin := hpow2 (a := termSizeList env + termSize s + termSize u₁ + termSize u₂) (b := 1)
        (c := termSize (.caseSum env s u₁ u₂)) (by simp [termSize])
      have hsum_sz : 1 + (termSizeList (mapDepth1BoxesList f env) + termSize (mapDepth1Boxes f s) +
            termSize (mapDepth1Boxes f u₁) + termSize (mapDepth1Boxes f u₂)) ≤
          (2 * (termSizeList env + termSize s + termSize u₁ + termSize u₂)) ^ M + (2 * 1) ^ M := by
        omega
      have hfin2 := Nat.le_trans hsum_sz hfin
      simpa only [termSize, Nat.add_assoc] using hfin2
    refine ⟨me + ms + (m1 + m2),
      lllSteps_trans (lllSteps_trans (lllSteps_caseEnv hre) (lllSteps_caseScrut hrs))
        (lllSteps_trans (lllSteps_caseL hr1) (lllSteps_caseR hr2)),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega, hsz_all⟩
    have hlenBs : Bs.length = env.length := henv.length_eq.symm
    dsimp only [mapDepth1Boxes] at hstep
    generalize hms : mapDepth1Boxes f s = ms at hstep
    rw [hms] at hks
    cases hstep with
    | betaOplusL _ ty v _ _ _ _ _ =>
        obtain ⟨ty₀, v₀, rfl⟩ := topKind_eq_7 (by simpa [topKind] using hks.symm)
        obtain ⟨h0, hi, hc⟩ := betaOplus_occ_of_typed hlenBs hu₁
        exact hnf _ (.betaOplusL env ty₀ v₀ u₁ u₂ rfl h0 hi hc)
    | betaOplusR _ ty v _ _ _ _ _ =>
        obtain ⟨ty₀, v₀, rfl⟩ := topKind_eq_8 (by simpa [topKind] using hks.symm)
        obtain ⟨h0, hi, hc⟩ := betaOplus_occ_of_typed hlenBs hu₂
        exact hnf _ (.betaOplusR env ty₀ v₀ u₁ u₂ rfl h0 hi hc)
    | commCaseSumWeak _ s₀ sc _ _ =>
        obtain ⟨s₀, sc, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commCaseSumWeak env s₀ sc u₁ u₂ rfl)
    | commCaseSumCont _ s₀ sc _ _ =>
        obtain ⟨s₀, sc, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commCaseSumCont env s₀ sc u₁ u₂ rfl)
    | stepCaseEnv h => exact hne' _ h
    | stepCaseScrut h => exact hns' _ (hms ▸ h)
    | stepCaseL h => exact hn1' _ h
    | stepCaseR h => exact hn2' _ h
  · intro Γ A b hb ihb hnf hd hsz
    obtain ⟨m, hr, hnb', _, hm, hszb⟩ :=
      ihb (fun z h => hnf _ (.stepTLam h)) hd (by simp [termSize] at hsz; omega)
    exact ⟨m, lllSteps_tLam hr, fun z hs => by cases hs with | stepTLam h => exact hnb' _ h,
      rfl, hm, by simp only [mapDepth1Boxes, termSize]; exact hun_sz hszb (by simp [termSize])⟩
  · intro Γ A B f₀ hf ihf hnf hd hsz
    obtain ⟨m, hr, hnf', hkf, hm, hszf⟩ :=
      ihf (fun z h => hnf _ (.stepTApp h)) hd (by simp [termSize] at hsz; omega)
    refine ⟨m, lllSteps_tApp hr, fun z hstep => ?_, rfl, hm,
      by simp only [mapDepth1Boxes, termSize]; exact hun_sz hszf (by simp [termSize])⟩
    dsimp only [mapDepth1Boxes] at hstep
    generalize hmf : mapDepth1Boxes f f₀ = mf at hstep
    rw [hmf] at hkf
    cases hstep with
    | betaForall _ _ =>
        obtain ⟨b₀, rfl⟩ := topKind_eq_10 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.betaForall b₀ B rfl)
    | commTAppWeak s₀ f₁ _ =>
        obtain ⟨s₀, f₁, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.commTAppWeak s₀ f₁ B rfl)
    | commTAppCont s₀ f₁ _ =>
        obtain ⟨s₀, f₁, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.commTAppCont s₀ f₁ B rfl)
    | stepTApp h => exact hnf' _ (hmf ▸ h)
  · intro Γ A b hb _ _ hd hsz
    simp only [boxDepth, boxDepthOpt, Nat.max_le] at hd
    obtain ⟨mb, hrb, hnb', hm_b, hsz_b⟩ := ih hb (by omega) (by simp [termSize, termSizeOpt] at hsz; omega)
    refine ⟨mb, lllSteps_lightPromBody hrb,
      fun z hs => by cases hs with | stepLightPromBody h => exact hnb' _ h,
      rfl, by simp [sumBox1Pow, sumBox1PowOpt]; exact hm_b, ?_⟩
    simp only [mapDepth1Boxes, mapDepth1BoxesOpt, termSize, termSizeOpt]
    exact hun_sz hsz_b (by simp [termSize, termSizeOpt])
  · intro Γ A B s b hs hb ihs _ hnf hd hsz
    have hnfs : NormalForm StepAt0 s := fun z h => hnf _ (.stepLightPromArg h)
    simp only [boxDepth, boxDepthOpt, Nat.max_le] at hd
    obtain ⟨ms, hrs, hns', hks, hms, hszs⟩ := ihs hnfs hd.1 (by simp [termSize, termSizeOpt] at hsz; omega)
    obtain ⟨mb, hrb, hnb', hm_b, hsz_b⟩ := ih hb (by omega) (by simp [termSize, termSizeOpt] at hsz; omega)
    refine ⟨ms + mb, lllSteps_trans (lllSteps_lightPromArg hrs) (lllSteps_lightPromBody hrb),
      fun z hstep => ?_, rfl, by simp [sumBox1Pow, sumBox1PowOpt]; omega, ?_⟩
    · dsimp only [mapDepth1Boxes, mapDepth1BoxesOpt] at hstep
      generalize hms : mapDepth1Boxes f s = ms' at hstep
      rw [hms] at hks
      cases hstep with
      | betaLightLight0 b₀ _ _ _ _ =>
          obtain ⟨b₀', rfl⟩ := topKind_eq_12 (by simpa [topKind] using hks.symm)
          have hb_sp := hasLLLType_occ_closed.1 hb
          exact hnf _ (.betaLightLight0 b₀' b (by simpa [lllSlotWt] using hb_sp.1 0) hb_sp.2
            (lightProm0_inner_wf_tok hs))
      | betaLightLight1 s₀ b₀ _ _ _ _ _ =>
          obtain ⟨s₀', b₀', rfl⟩ := topKind_eq_16 (by simpa [topKind] using hks.symm)
          have hc' := lightProm1_inner_wf_tok hs
          have hb_sp := hasLLLType_occ_closed.1 hb
          exact hnf _ (.betaLightLight1 s₀' b₀' b (by simpa [lllSlotWt] using hb_sp.1 0)
            hb_sp.2 hc'.1 hc'.2)
      | stepLightPromArg h => exact hns' _ (hms ▸ h)
      | stepLightPromBody h => exact hnb' _ h
    · simp only [mapDepth1Boxes, mapDepth1BoxesOpt, termSize, termSizeOpt]
      exact hbin_sz hszs hsz_b (by simp [termSize, termSizeOpt])
  · intro Γ Bs C args b hargs hb iha _ hnf hd hsz
    have hnfa : NormalForm StepAt0List args := fun z h => hnf _ (.stepParaPromArgs h)
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨ma, hra, hna', hka, hma, hsza⟩ := iha hnfa hd.1 (by simp [termSize] at hsz; omega)
    obtain ⟨mb, hrb, hnb', hm_b, hsz_b⟩ := ih hb (by omega) (by simp [termSize] at hsz; omega)
    refine ⟨ma + mb, lllSteps_trans (lllSteps_paraPromArgs hra) (lllSteps_paraPromBody hrb),
      fun z hstep => ?_, rfl, by simp [sumBox1Pow]; omega, ?_⟩
    · dsimp only [mapDepth1Boxes] at hstep
      generalize hma_eq : mapDepth1BoxesList f args = margs at hstep
      cases hstep with
      | betaParaLight0 vs₁ vs₂ b₀ _ _ _ =>
          rw [hma_eq] at hka
          obtain ⟨i, hi, hki⟩ := topKindList_split hka vs₁ vs₂ (.lightProm none b₀) (by simp)
          have hlenBs : Bs.length = args.length := by simpa [List.length_map] using hargs.length_eq.symm
          have hocc : occCount i b ≤ 1 := by
            have hgt : i < (Bs.map (fun p => some p.2)).length := by simp [hlenBs, hi]
            have hget := List.getElem?_eq_getElem hgt
            simp only [List.getElem_map] at hget
            simpa [hget, lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 i
          have htake := list_split_at args i hi
          have hlen_take : (args.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
          obtain ⟨Γᵢ, hxi⟩ := hasLLLTypeList_getElem_idx hargs hi
          cases hx : args[i]'hi with
          | lightProm o₀ b₀' =>
              cases o₀ with
              | none =>
                  have hc' := lightProm0_inner_wf_tok (hx ▸ hxi)
                  have heq : args = args.take i ++ [.lightProm none b₀'] ++ args.drop (i + 1) := by
                    simpa only [List.append_assoc, List.singleton_append, ← hx] using htake
                  rw [heq] at hnf
                  exact hnf _ (Step0.betaParaLight0 (args.take i) (args.drop (i + 1)) b₀' b
                    (by rw [hlen_take]; exact hocc) hc')
              | some _ => simp [hx, topKind] at hki
          | _ => simp [hx, topKind] at hki
      | betaParaLight1 vs₁ vs₂ s₀ b₀ _ _ _ _ =>
          rw [hma_eq] at hka
          obtain ⟨i, hi, hki⟩ := topKindList_split hka vs₁ vs₂ (.lightProm (some s₀) b₀) (by simp)
          have hlenBs : Bs.length = args.length := by simpa [List.length_map] using hargs.length_eq.symm
          have hocc : occCount i b ≤ 1 := by
            have hgt : i < (Bs.map (fun p => some p.2)).length := by simp [hlenBs, hi]
            have hget := List.getElem?_eq_getElem hgt
            simp only [List.getElem_map] at hget
            simpa [hget, lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 i
          have htake := list_split_at args i hi
          have hlen_take : (args.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
          obtain ⟨Γᵢ, hxi⟩ := hasLLLTypeList_getElem_idx hargs hi
          cases hx : args[i]'hi with
          | lightProm o₀ b₀' =>
              cases o₀ with
              | none => simp [hx, topKind] at hki
              | some s₀' =>
                  have hc' := lightProm1_inner_wf_tok (hx ▸ hxi)
                  have heq : args = args.take i ++ [.lightProm (some s₀') b₀'] ++ args.drop (i + 1) := by
                    simpa only [List.append_assoc, List.singleton_append, ← hx] using htake
                  rw [heq] at hnf
                  exact hnf _ (Step0.betaParaLight1 (args.take i) (args.drop (i + 1)) s₀' b₀' b
                    (by rw [hlen_take]; exact hocc) hc'.1 hc'.2)
          | _ => simp [hx, topKind] at hki
      | betaParaPara vs₁ vs₂ iargs b₀ _ _ _ _ =>
          rw [hma_eq] at hka
          obtain ⟨i, hi, hki⟩ := topKindList_split hka vs₁ vs₂ (.paraProm iargs b₀) (by simp)
          have hlenBs : Bs.length = args.length := by simpa [List.length_map] using hargs.length_eq.symm
          have hocc : occCount i b ≤ 1 := by
            have hgt : i < (Bs.map (fun p => some p.2)).length := by simp [hlenBs, hi]
            have hget := List.getElem?_eq_getElem hgt
            simp only [List.getElem_map] at hget
            simpa [hget, lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 i
          have htake := list_split_at args i hi
          have hlen_take : (args.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
          obtain ⟨Γᵢ, hxi⟩ := hasLLLTypeList_getElem_idx hargs hi
          cases hx : args[i]'hi with
          | paraProm iargs' b₀' =>
              have hc' := paraProm_inner_wf_tok (hx ▸ hxi)
              have heq : args = args.take i ++ [.paraProm iargs' b₀'] ++ args.drop (i + 1) := by
                simpa only [List.append_assoc, List.singleton_append, ← hx] using htake
              rw [heq] at hnf
              exact hnf _ (Step0.betaParaPara (args.take i) (args.drop (i + 1)) iargs' b₀' b
                (by rw [hlen_take]; exact hocc) hc'.1 hc'.2)
          | lightProm o₀ _ => cases o₀ <;> simp [hx, topKind] at hki
          | _ => simp [hx, topKind] at hki
      | stepParaPromArgs h => exact hna' _ (hma_eq ▸ h)
      | stepParaPromBody h => exact hnb' _ h
    · simp only [mapDepth1Boxes, termSize]
      exact hbin_sz hsza hsz_b (by simp [termSize])
  · intro Γ₁ Γ₂ Γ A C s b hsp hs hb ihs ihb hnf hd hsz
    have hnfs : NormalForm StepAt0 s := fun z h => hnf _ (.stepWeakenScrut h)
    have hnfb : NormalForm StepAt0 b := fun z h => hnf _ (.stepWeakenBody h)
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨m₁, hr₁, hns', hks, hm₁, hsz₁⟩ := ihs hnfs hd.1 (by simp [termSize] at hsz; omega)
    obtain ⟨m₂, hr₂, hnb', _, hm₂, hsz₂⟩ := ihb hnfb hd.2 (by simp [termSize] at hsz; omega)
    refine ⟨m₁ + m₂, lllSteps_trans (lllSteps_weakenScrut hr₁) (lllSteps_weakenBody hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega,
      by simp only [mapDepth1Boxes, termSize]; exact hbin_sz hsz₁ hsz₂ (by simp [termSize])⟩
    dsimp only [mapDepth1Boxes] at hstep
    generalize hms : mapDepth1Boxes f s = ms at hstep
    rw [hms] at hks
    cases hstep with
    | betaWeaken0 b₀ _ =>
        obtain ⟨b₀', rfl⟩ := topKind_eq_12 (by simpa [topKind] using hks.symm)
        exact hnf _ (.betaWeaken0 b₀' b)
    | betaWeaken1 s₀ b₀ _ =>
        obtain ⟨s₀', b₀', rfl⟩ := topKind_eq_16 (by simpa [topKind] using hks.symm)
        exact hnf _ (.betaWeaken1 s₀' b₀' b)
    | commWeakWeak s₀ s₁ _ =>
        obtain ⟨s₀', s₁', rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commWeakWeak s₀' s₁' b)
    | commWeakCont s₀ s₁ _ =>
        obtain ⟨s₀', s₁', rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commWeakCont s₀' s₁' b)
    | stepWeakenScrut h => exact hns' _ (hms ▸ h)
    | stepWeakenBody h => exact hnb' _ h
  · intro Γ₁ Γ₂ Γ A C s b hsp hs hb ihs ihb hnf hd hsz
    have hnfs : NormalForm StepAt0 s := fun z h => hnf _ (.stepContractScrut h)
    have hnfb : NormalForm StepAt0 b := fun z h => hnf _ (.stepContractBody h)
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨m₁, hr₁, hns', hks, hm₁, hsz₁⟩ := ihs hnfs hd.1 (by simp [termSize] at hsz; omega)
    obtain ⟨m₂, hr₂, hnb', _, hm₂, hsz₂⟩ := ihb hnfb hd.2 (by simp [termSize] at hsz; omega)
    refine ⟨m₁ + m₂, lllSteps_trans (lllSteps_contractScrut hr₁) (lllSteps_contractBody hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega,
      by simp only [mapDepth1Boxes, termSize]; exact hbin_sz hsz₁ hsz₂ (by simp [termSize])⟩
    have hb_sp := hasLLLType_occ_closed.1 hb
    have h0b : occCount 0 b ≤ 1 := by simpa [lllSlotWt] using hb_sp.1 0
    have h1b : occCount 1 b ≤ 1 := by simpa [lllSlotWt] using hb_sp.1 1
    dsimp only [mapDepth1Boxes] at hstep
    generalize hms : mapDepth1Boxes f s = ms at hstep
    rw [hms] at hks
    cases hstep with
    | betaContract0 b₀ _ _ _ _ =>
        obtain ⟨b₀', rfl⟩ := topKind_eq_12 (by simpa [topKind] using hks.symm)
        exact hnf _ (.betaContract0 b₀' b rfl h0b h1b (lightProm0_inner_wf_tok hs))
    | betaContract1 s₀ b₀ _ _ _ _ _ =>
        obtain ⟨s₀', b₀', rfl⟩ := topKind_eq_16 (by simpa [topKind] using hks.symm)
        have hc' := lightProm1_inner_wf_tok hs
        exact hnf _ (.betaContract1 s₀' b₀' b rfl h0b h1b hc'.1 hc'.2)
    | commContWeak s₀ s₁ _ =>
        obtain ⟨s₀', s₁', rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commContWeak s₀' s₁' b)
    | commContCont s₀ s₁ _ =>
        obtain ⟨s₀', s₁', rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commContCont s₀' s₁' b)
    | stepContractScrut h => exact hns' _ (hms ▸ h)
    | stepContractBody h => exact hnb' _ h
  · intro Γ _ _ _
    exact ⟨0, .refl [], (fun z hs => by cases hs), .nil, Nat.zero_le _, Nat.zero_le _⟩
  · intro Γ₁ Γ₂ Γ t ts A As hsp ht hts iht ihts hnf hd hsz
    have hnft : NormalForm StepAt0 t := fun z h => hnf _ (.head h)
    have hnfs : NormalForm StepAt0List ts := fun z h => hnf _ (.tail h)
    simp only [boxDepthList, Nat.max_le] at hd
    obtain ⟨m₁, hr₁, hnt', hkt, hm₁, hsz₁⟩ := iht hnft hd.1 (by simp [termSizeList] at hsz; omega)
    obtain ⟨m₂, hr₂, hns', hkts, hm₂, hsz₂⟩ := ihts hnfs hd.2 (by simp [termSizeList] at hsz; omega)
    refine ⟨m₁ + m₂, lllStepsList_trans (lllStepsList_head hr₁) (lllStepsList_tail hr₂),
      fun z hs => by cases hs with | head h => exact hnt' _ h | tail h => exact hns' _ h,
      .cons hkt hkts, by simp only [sumBox1PowList]; omega,
      by simp only [mapDepth1BoxesList, termSizeList]
         exact Nat.le_trans (Nat.add_le_add hsz₁ hsz₂)
           (hpow2 (a := termSize t) (b := termSizeList ts) (c := termSizeList (t :: ts))
             (by simp [termSizeList]))⟩

private theorem stepAt0_of_boxDepth_zero_tok :
    (∀ {t t' : LLLTerm}, LLLStep t t' → boxDepth t = 0 → StepAt0 t t') ∧
    (∀ {ts ts' : List LLLTerm}, LLLStepList ts ts' → boxDepthList ts = 0 → StepAt0List ts ts') := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b _; exact .betaUnit b rfl
  · intro ty b a h0 _; exact .betaLolli ty b a rfl h0
  · intro a b u h0 h1 _; exact .betaTensor a b u rfl h0 h1
  · intro env ty v u₁ u₂ h0 hi hc _; exact .betaOplusL env ty v u₁ u₂ rfl h0 hi hc
  · intro env ty v u₁ u₂ h0 hi hc _; exact .betaOplusR env ty v u₁ u₂ rfl h0 hi hc
  · intro b ty _; exact .betaForall b ty rfl
  · intro _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro s a b _; exact .commLetUnitWeak s a b rfl
  · intro s a b _; exact .commLetUnitCont s a b rfl
  · intro s f a _; exact .commAppWeak s f a rfl
  · intro s f a _; exact .commAppCont s f a rfl
  · intro s p b _; exact .commLetPairWeak s p b rfl
  · intro s p b _; exact .commLetPairCont s p b rfl
  · intro env s sc u₁ u₂ _; exact .commCaseSumWeak env s sc u₁ u₂ rfl
  · intro env s sc u₁ u₂ _; exact .commCaseSumCont env s sc u₁ u₂ rfl
  · intro s f ty _; exact .commTAppWeak s f ty rfl
  · intro s f ty _; exact .commTAppCont s f ty rfl
  · intro s s₁ u _; exact .commWeakWeak s s₁ u
  · intro s s₁ u _; exact .commWeakCont s s₁ u
  · intro s s₁ u _; exact .commContWeak s s₁ u
  · intro s s₁ u _; exact .commContCont s s₁ u
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepLetUnitL (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepLetUnitR (ih hd.2)
  · intro _ _ _ _ ih hd; exact .stepLam (ih hd)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepAppL (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepAppR (ih hd.2)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepPairL (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepPairR (ih hd.2)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepLetPairL (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepLetPairR (ih hd.2)
  · intro _ _ _ _ ih hd; exact .stepInl (ih hd)
  · intro _ _ _ _ ih hd; exact .stepInr (ih hd)
  · intro _ _ _ _ _ _ ih hd
    simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepCaseEnv (ih hd.1)
  · intro _ _ _ _ _ _ ih hd
    simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepCaseScrut (ih hd.2.1)
  · intro _ _ _ _ _ _ ih hd
    simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepCaseL (ih hd.2.2.1)
  · intro _ _ _ _ _ _ ih hd
    simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepCaseR (ih hd.2.2.2)
  · intro _ _ _ ih hd; exact .stepTLam (ih hd)
  · intro _ _ _ _ ih hd; exact .stepTApp (ih hd)
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepWeakenScrut (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepWeakenBody (ih hd.2)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepContractScrut (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepContractBody (ih hd.2)
  · intro _ _ _ _ ih hd; simp [boxDepthList, Nat.max_eq_zero_iff] at hd; exact .head (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepthList, Nat.max_eq_zero_iff] at hd; exact .tail (ih hd.2)

private theorem termSize_eq_one_tok : ∀ {t : LLLTerm}, termSize t = 1 →
    ∃ x, t = .var x ∨ t = .unitVal
  | .var x, _ => ⟨x, Or.inl rfl⟩
  | .unitVal, _ => ⟨0, Or.inr rfl⟩
  | .letUnit s _, h => by have := termSize_pos s; simp only [termSize] at h; omega
  | .lam _ b, h => by have := termSize_pos b; simp only [termSize] at h; omega
  | .app f _, h => by have := termSize_pos f; simp only [termSize] at h; omega
  | .pair a _, h => by have := termSize_pos a; simp only [termSize] at h; omega
  | .letPair s _, h => by have := termSize_pos s; simp only [termSize] at h; omega
  | .inl _ v, h => by have := termSize_pos v; simp only [termSize] at h; omega
  | .inr _ v, h => by have := termSize_pos v; simp only [termSize] at h; omega
  | .caseSum _ s _ _, h => by have := termSize_pos s; simp only [termSize] at h; omega
  | .tLam b, h => by have := termSize_pos b; simp only [termSize] at h; omega
  | .tApp f _, h => by have := termSize_pos f; simp only [termSize] at h; omega
  | .lightProm o b, h => by
      have := termSize_pos b
      cases o <;> simp only [termSize, termSizeOpt] at h <;> omega
  | .paraProm _ b, h => by have := termSize_pos b; simp only [termSize] at h; omega
  | .weakenBang s _, h => by have := termSize_pos s; simp only [termSize] at h; omega
  | .contractBang s _, h => by have := termSize_pos s; simp only [termSize] at h; omega

/-- Stratified normalizer correctness and `(2 * S) ^ (2 ^ (d + 1))` polynomial bound. -/
theorem normAtDepthOf_spec (gas : Nat) :
    ∀ (d : Nat) {Γ : LinCtx} {t : LLLTerm} {A : LLLTy},
      HasLLLType Γ t A → boxDepth t ≤ d → (2 * termSize t) ^ (2 ^ (d + 1)) ≤ gas →
      ∃ n, LLLSteps t n (normAtDepthOf gas d t) ∧ NormalForm LLLStep (normAtDepthOf gas d t) ∧
        n ≤ (2 * termSize t) ^ (2 ^ (d + 1)) ∧
        termSize (normAtDepthOf gas d t) ≤ (2 * termSize t) ^ (2 ^ (d + 1))
  | 0, Γ, t, A, ht, hd, hgas => by
      have hd0 : boxDepth t = 0 := Nat.le_zero.mp hd
      have hsq_eq : (2 * termSize t) ^ (2 ^ (0 + 1)) = (2 * termSize t) * (2 * termSize t) := by
        simp [Nat.pow_succ, Nat.pow_two]
      rw [hsq_eq] at hgas
      obtain ⟨n, hred, hnf0, hbd, h0, _, hsz⟩ := normDepth0Of_spec ht hgas
      have hbd0 : boxDepth (normDepth0Of gas t) = 0 := Nat.le_zero.mp (Nat.le_trans hbd hd)
      have hnf : NormalForm LLLStep (normDepth0Of gas t) := fun z hs =>
        hnf0 z (stepAt0_of_boxDepth_zero_tok.1 hs hbd0)
      refine ⟨n, hred, hnf, ?_, ?_⟩
      · rw [hsq_eq]; exact h0 hd0
      · rw [hsq_eq]; exact hsz
  | d + 1, Γ, t, A, ht, hd, hgas => by
      have hgas0 : (2 * termSize t) * (2 * termSize t) ≤ gas := by
        have hpos : 1 ≤ 2 * termSize t := by have := termSize_pos t; omega
        have hexp : 2 ≤ 2 ^ (d + 2) := by
          rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := d + 1); omega
        have hsq_le : (2 * termSize t) * (2 * termSize t) = (2 * termSize t) ^ 2 := (Nat.pow_two _).symm
        rw [hsq_le]
        exact Nat.le_trans (Nat.pow_le_pow_right hpos hexp) hgas
      obtain ⟨n₀, hred₀, hnf₀, hbd₀, _, hq₀, _⟩ := normDepth0Of_spec ht hgas0
      let t₂ := normDepth0Of gas t
      have ht₂ : HasLLLType Γ t₂ A := lllSteps_preserves_typing hred₀ ht
      have hbd₂ : boxDepth t₂ ≤ d + 1 := Nat.le_trans hbd₀ hd
      rcases Nat.lt_or_ge (termSize t) 2 with hlt | hge
      · have ht1 : termSize t = 1 := by have := termSize_pos t; omega
        have ht_atom := termSize_eq_one_tok ht1
        rcases ht_atom with ⟨x, rfl | rfl⟩
        · have hid : ∀ f g n, Nat.iterate (rawStep0 f g) n (.var x) = .var x := by
            intro f g n; induction n with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply, show rawStep0 f g (.var x) = .var x from rfl, ihk]
          simp only [normAtDepthOf, normDepth0Of, hid, mapDepth1Boxes]
          exact ⟨0, .refl _, (fun z hs => by cases hs), Nat.zero_le _,
            by simp [termSize]; exact Nat.one_le_pow _ _ (by decide)⟩
        · have hid : ∀ f g n, Nat.iterate (rawStep0 f g) n .unitVal = .unitVal := by
            intro f g n; induction n with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply, show rawStep0 f g .unitVal = .unitVal from rfl, ihk]
          simp only [normAtDepthOf, normDepth0Of, hid, mapDepth1Boxes]
          exact ⟨0, .refl _, (fun z hs => by cases hs), Nat.zero_le _,
            by simp [termSize]; exact Nat.one_le_pow _ _ (by decide)⟩
      · have hS : 2 ≤ termSize t := hge
        have ht2_sz : termSize t₂ ≤ 2 * (termSize t * termSize t) - 1 := (hq₀ hS).1
        have hn0_le : n₀ ≤ 3 * (termSize t * termSize t) := (hq₀ hS).2
        have hsub_gas : ∀ {u : LLLTerm}, termSize u ≤ termSize t₂ →
            (2 * termSize u) ^ (2 ^ (d + 1)) ≤ gas := by
          intro u hu
          have h2u : 2 * termSize u ≤ (2 * termSize t) ^ 2 := by
            have h4 : (2 * termSize t) ^ 2 = 4 * (termSize t * termSize t) := by
              rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (termSize t) 2, ← Nat.mul_assoc]
            rw [h4]; omega
          have hpow := Nat.pow_le_pow_left h2u (2 ^ (d + 1))
          have hexp : ((2 * termSize t) ^ 2) ^ (2 ^ (d + 1)) = (2 * termSize t) ^ (2 ^ (d + 2)) := by
            rw [← Nat.pow_mul, Nat.mul_comm 2 (2 ^ (d + 1)), ← Nat.pow_succ]
          exact Nat.le_trans (hexp ▸ hpow) hgas
        have ih_rec : ∀ {Γ' : LinCtx} {u : LLLTerm} {B : LLLTy},
            HasLLLType Γ' u B → boxDepth u ≤ d → termSize u ≤ termSize t₂ →
            ∃ m, LLLSteps u m (normAtDepthOf gas d u) ∧ NormalForm LLLStep (normAtDepthOf gas d u) ∧
              m ≤ (2 * termSize u) ^ (2 ^ (d + 1)) ∧
              termSize (normAtDepthOf gas d u) ≤ (2 * termSize u) ^ (2 ^ (d + 1)) :=
          fun hu hdu hsu => normAtDepthOf_spec gas d hu hdu (hsub_gas hsu)
        obtain ⟨n₁, hred₁, hnf, _, hn₁, hsz_fin⟩ :=
          (normDepth0_mapBoxes_rec d (termSize t₂) (normAtDepthOf gas d) ih_rec).1
            ht₂ hnf₀ hbd₂ (Nat.le_refl _)
        let M := 2 ^ (d + 1)
        have hM_pos : 1 ≤ M := Nat.one_le_two_pow
        have hM_ge2 : 2 ≤ M := by
          dsimp [M]; rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := d); omega
        have hs1 : n₁ ≤ (2 * termSize t₂) ^ M := Nat.le_trans hn₁ (sumBox1Pow_le M hM_pos t₂)
        have hs2 : 2 * termSize t₂ ≤ 4 * (termSize t * termSize t) - 2 := by omega
        have hs3 : n₁ ≤ (4 * (termSize t * termSize t) - 2) ^ M :=
          Nat.le_trans hs1 (Nat.pow_le_pow_left hs2 M)
        have hsz_fin2 : termSize (mapDepth1Boxes (normAtDepthOf gas d) t₂) ≤
            (4 * (termSize t * termSize t) - 2) ^ M :=
          Nat.le_trans hsz_fin (Nat.pow_le_pow_left hs2 M)
        have hlin : (4 * (termSize t * termSize t) - 2) ^ M +
            M * (4 * (termSize t * termSize t) - 2) ^ (M - 1) * 2 ≤
            (4 * (termSize t * termSize t)) ^ M := by
          have h4_ge : 4 * (termSize t * termSize t) ≥ 2 := by
            have : 4 ≤ termSize t * termSize t := Nat.mul_le_mul hS hS; omega
          have heq : (4 * (termSize t * termSize t) - 2) + 2 = 4 * (termSize t * termSize t) := by omega
          simpa [heq] using pow_add_linear_lower_tok (4 * (termSize t * termSize t) - 2) 2 hM_pos
        have htail : 3 * (termSize t * termSize t) ≤
            M * (4 * (termSize t * termSize t) - 2) ^ (M - 1) * 2 := by
          have hp1 : 4 * (termSize t * termSize t) - 2 ≤
              (4 * (termSize t * termSize t) - 2) ^ (M - 1) := by
            have h4S : 4 ≤ termSize t * termSize t := Nat.mul_le_mul hS hS
            exact Nat.le_self_pow (by omega) _
          have hm : 2 * (4 * (termSize t * termSize t) - 2) * 2 ≤
              M * (4 * (termSize t * termSize t) - 2) ^ (M - 1) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul hM_ge2 hp1)
          have h4S : 4 ≤ termSize t * termSize t := Nat.mul_le_mul hS hS
          omega
        have hpow_eq : (4 * (termSize t * termSize t)) ^ M = (2 * termSize t) ^ (2 ^ (d + 2)) := by
          have h4 : (2 * termSize t) ^ 2 = 4 * (termSize t * termSize t) := by
            rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (termSize t) 2, ← Nat.mul_assoc]
          have h2M : 2 * M = 2 ^ (d + 2) := by
            dsimp [M]; rw [Nat.pow_succ 2 (d + 1), Nat.mul_comm]
          rw [← h4, ← Nat.pow_mul, h2M]
        refine ⟨n₀ + n₁, lllSteps_trans hred₀ hred₁, hnf, ?_, ?_⟩
        · rw [← hpow_eq]; omega
        · rw [← hpow_eq]
          exact Nat.le_trans hsz_fin2 (Nat.le_trans (Nat.le_add_right _ _) hlin)


end PNP.LightLinearLogic

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BoundedLinearLogicSubjectReduction
import PNP.SoftLinearLogicComplete

/-!
# Polynomial Strong Normalization for Bounded Linear Logic (`PNP.BoundedLinearLogicNorm`)

This module proves the Girard–Scedrov–Scott (1992, *Bounded linear logic: a modular approach to
polynomial-time computability*, Theoretical Computer Science 97(1), 1–66) polynomial strong
normalization theorem for the `BLL2` calculus of `PNP.BoundedLinearLogicCore`, using the explicit
resource-polynomial weight carried by the typing judgment `HasBLLType Γ t A w` and the weighted
subject reduction theorem of `PNP.BoundedLinearLogicSubjectReduction`.

## Main Components

1. **Size Bound (`hasBLLType_termSize_le`):**
   Under every resource valuation, a well-typed proof term has at most `3 * w + 1` nodes, where
   `w` is its weight (storage boxes are non-empty, so every box body is counted at least once).
2. **Strictly Decreasing Potential (`bllPotential`, `bllStep_potential_lt`):**
   The potential `W * ((3 * W + 1) ^ 2 + 1) + commScore t` built from the evaluated weight `W`
   strictly decreases along every `BLLStep`, including the weight-neutral commuting conversions.
3. **Strong Normalization (`bll_strong_normalization_bound`,
   `bll_polynomial_strong_normalization`):**
   Every reduction sequence from a well-typed term has length at most `(3 * W + 2) ^ 3` and every
   reduct has at most `3 * W + 1` nodes; under a valuation bounded by `B`, `W` is bounded by the
   explicit monomial `coeffSum w * B ^ degree w`.
4. **Soft Embedding (`sll_hasType_embeds`):**
   Every derivation of Lafont's Soft Linear Logic (`SLL2`) is a `BLL2` derivation at any uniform
   storage capacity `c` dominating the multiplexing ranks, with Lafont's weight polynomial
   `softWeight c` as its Girard–Scedrov–Scott weight.
5. **Church Words and Programs (`WordBLL`, `InBLLComputable`, `bll_reduct_size_poly_bound`):**
   Resource-indexed binary Church words, `BLL2`-computability of word functions, and the
   polynomial bound in the input length on both the number of reduction steps and the size of
   every reduct of a `BLL2` program applied to a Church word.
6. **Safe Dereliction and Digging (`bll_safe_dereliction_and_digging_poly_bound`):**
   Dereliction, contraction, and digging are simultaneously typeable in `BLL2` while every typed
   term remains polynomially normalizable, because digging multiplies resource bounds
   (`degree (p * q) = degree p + degree q`).

Prior art and the exact formalized `BLL2` fragment are documented in
`PNP.BoundedLinearLogicCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic

/-! ## Section 1: Size Bound and Commuting Score Bound -/

-- Close a node-count goal after specializing every `ResPolyLe` hypothesis at `ρ`.
local macro "size_arith" ρ:term : tactic =>
  `(tactic| (repeat (specialize ‹ResPolyLe _ _› $ρ)
             simp only [termSize, termSizeList, ResPoly.eval_const, ResPoly.eval_add,
               ResPoly.eval_mul, ResPoly.eval_zero, ResPoly.eval_one, ResPoly.eval_three,
               List.length_cons, List.length_nil, Nat.one_mul] at *
             omega))

/-- **Size Bound:** under every resource valuation `ρ`, a well-typed `BLL2` proof term of weight
`w` has at most `3 * w + 1` nodes. -/
theorem hasBLLType_termSize_le (ρ : Nat → Nat) :
    (∀ {Γ t A w}, HasBLLType Γ t A w → termSize t ≤ 3 * w.eval ρ + 1) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w →
      termSizeList ts ≤ 3 * w.eval ρ + ts.length) := by
  apply HasBLLType.inductWithList
  · intro Γ i A w _
    size_arith ρ
  · intro Γ w _ hw
    size_arith ρ
  · intro Γ₁ Γ₂ Γ t u C w₁ w₂ w _ _ _ hw iht ihu
    size_arith ρ
  · intro Γ A B u w₁ w _ hw ihu
    size_arith ρ
  · intro Γ₁ Γ₂ Γ A B u v w₁ w₂ w _ _ _ hw ihu ihv
    size_arith ρ
  · intro Γ₁ Γ₂ Γ A B u v w₁ w₂ w _ _ _ hw ihu ihv
    size_arith ρ
  · intro Γ₁ Γ₂ Γ A B C t u w₁ w₂ w _ _ _ hw iht ihu
    size_arith ρ
  · intro Γ A B t w₁ w _ hw iht
    size_arith ρ
  · intro Γ A B t w₁ w _ hw iht
    size_arith ρ
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ w₀ wₑ w₁ w₂ w _ _ _ _ _ hw iht ihenv ihu₁ ihu₂
    size_arith ρ
  · intro Γ A u w₁ w _ hw ihu
    size_arith ρ
  · intro Γ A S u w₁ w _ hw ihu
    size_arith ρ
  · intro Γ As B p args v wₐ wᵥ w hp _ _ hw ihargs ihv
    have hmul := Nat.mul_le_mul_right (wᵥ.eval ρ) (hp ρ)
    size_arith ρ
  · intro Γ₁ Γ₂ Γ A C p r z u w₁ w₂ w _ _ hr _ hw ihz ihu
    size_arith ρ
  · intro Γ A P' p q z w₁ w _ hp hq hpq hw ihz
    size_arith ρ
  · intro Γ A P' p q z w₁ w _ hp hq hpq hw ihz
    size_arith ρ
  · intro Γ w _
    size_arith ρ
  · intro Γ₁ Γ₂ Γ t ts A As w₁ w₂ w _ _ _ hw iht ihts
    size_arith ρ

/-- The number of multiplexing nodes is bounded by the node count. -/
theorem bangCount_le_termSize :
    (∀ t : BLLTerm, bangCount t ≤ termSize t) ∧
    (∀ ts : List BLLTerm, bangCountList ts ≤ termSizeList ts) := by
  apply SLLTerm.inductWithList
  all_goals intros
  all_goals simp only [bangCount, bangCountList, termSize, termSizeList]
  all_goals omega

/-- Elementary square inequality `a² + b² ≤ (a + b)²`. -/
private theorem sq_add_le (a b : Nat) : a * a + b * b ≤ (a + b) * (a + b) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-- Elementary square inequality `a² + b² + a ≤ (a + b + 1)²`. -/
private theorem sq_add_one_le (a b : Nat) : a * a + b * b + a ≤ (a + b + 1) * (a + b + 1) := by
  have h1 := sq_add_le a b
  have h2 : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + 2 * (a + b) + 1 := by
    rw [Nat.add_mul, Nat.mul_add (a + b)]
    omega
  omega

/-- Elementary square inequality `a² ≤ (a + 1)²`. -/
private theorem sq_succ_le (a : Nat) : a * a ≤ (a + 1) * (a + 1) :=
  Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ a)

/-- The commuting score is bounded by the square of the node count. -/
theorem commScore_le_termSize_sq :
    (∀ t : BLLTerm, commScore t ≤ termSize t * termSize t) ∧
    (∀ ts : List BLLTerm, commScoreList ts ≤ termSizeList ts * termSizeList ts) := by
  apply SLLTerm.inductWithList
  · intro _
    exact Nat.zero_le _
  · exact Nat.zero_le _
  · intro t u iht ihu
    simp only [commScore, termSize]
    have h := sq_add_one_le (termSize t) (termSize u)
    omega
  · intro u ihu
    simp only [commScore, termSize]
    have h := sq_succ_le (termSize u)
    omega
  · intro u v ihu ihv
    simp only [commScore, termSize]
    have h1 := bangCount_le_termSize.1 u
    have h2 := sq_add_one_le (termSize u) (termSize v)
    omega
  · intro u v ihu ihv
    simp only [commScore, termSize]
    have h := sq_add_one_le (termSize u) (termSize v)
    omega
  · intro s u ihs ihu
    simp only [commScore, termSize]
    have h1 := bangCount_le_termSize.1 s
    have h2 := sq_add_one_le (termSize s) (termSize u)
    omega
  · intro t iht
    simp only [commScore, termSize]
    have h := sq_succ_le (termSize t)
    omega
  · intro t iht
    simp only [commScore, termSize]
    have h := sq_succ_le (termSize t)
    omega
  · intro env t u₁ u₂ ihe iht ih1 ih2
    simp only [commScore, termSize]
    have h1 := sq_add_le (termSizeList env) (termSize t)
    have h2 := sq_add_le (termSize u₁) (termSize u₂)
    have h3 := sq_add_le (termSizeList env + termSize t) (termSize u₁ + termSize u₂)
    have h4 : (termSizeList env + termSize t + (termSize u₁ + termSize u₂)) *
        (termSizeList env + termSize t + (termSize u₁ + termSize u₂)) ≤
        (termSizeList env + termSize t + termSize u₁ + termSize u₂ + 1) *
        (termSizeList env + termSize t + termSize u₁ + termSize u₂ + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro u ihu
    simp only [commScore, termSize]
    have h := sq_succ_le (termSize u)
    omega
  · intro u ihu
    simp only [commScore, termSize]
    have h := sq_succ_le (termSize u)
    omega
  · intro args v iha ihv
    simp only [commScore, termSize]
    have h := sq_add_one_le (termSizeList args) (termSize v)
    omega
  · intro _ z u ihz ihu
    simp only [commScore, termSize]
    have h := sq_add_one_le (termSize z) (termSize u)
    omega
  · exact Nat.zero_le _
  · intro t ts iht ihts
    simp only [commScoreList, termSizeList]
    have h := sq_add_le (termSize t) (termSizeList ts)
    omega

/-- The commuting score of a well-typed term of evaluated weight `W` is at most
`(3 * W + 1) ^ 2`. -/
theorem hasBLLType_commScore_le {Γ : BLLCtx} {t : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (ρ : Nat → Nat) :
    commScore t ≤ (3 * w.eval ρ + 1) * (3 * w.eval ρ + 1) := by
  have hsz := (hasBLLType_termSize_le ρ).1 ht
  exact Nat.le_trans (commScore_le_termSize_sq.1 t) (Nat.mul_le_mul hsz hsz)

/-! ## Section 2: Strictly Decreasing Potential and Strong Normalization -/

/-- Termination potential of a proof term `t` whose derivation has evaluated weight `W`:
`W * ((3 * W + 1) ^ 2 + 1) + commScore t`. -/
def bllPotential (W : Nat) (t : BLLTerm) : Nat :=
  W * ((3 * W + 1) * (3 * W + 1) + 1) + commScore t

/-- Cubic upper bound `bllPotential W t ≤ (3 * W + 2) ^ 3` for well-typed terms. -/
theorem bllPotential_le_cube {W : Nat} {t : BLLTerm}
    (hcs : commScore t ≤ (3 * W + 1) * (3 * W + 1)) : bllPotential W t ≤ (3 * W + 2) ^ 3 := by
  have h1 : (3 * W + 1) * (3 * W + 1) + 1 ≤ (3 * W + 2) * (3 * W + 2) := by
    have hsq := sq_add_one_le (3 * W + 1) 0
    simp only [Nat.add_zero, Nat.mul_zero] at hsq
    rw [show 3 * W + 2 = 3 * W + 1 + 1 by omega]
    omega
  have h2 : (W + 1) * ((3 * W + 1) * (3 * W + 1) + 1) ≤
      (3 * W + 2) * ((3 * W + 2) * (3 * W + 2)) :=
    Nat.mul_le_mul (by omega) h1
  have h3 : (3 * W + 2) ^ 3 = (3 * W + 2) * ((3 * W + 2) * (3 * W + 2)) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  unfold bllPotential
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- A strict decrease of the evaluated weight strictly decreases the potential. -/
private theorem bllPotential_lt_of_weight_lt {W W' : Nat} {t t' : BLLTerm}
    (hlt : W' < W) (hcs' : commScore t' ≤ (3 * W' + 1) * (3 * W' + 1)) :
    bllPotential W' t' < bllPotential W t := by
  have hB : (3 * W' + 1) * (3 * W' + 1) ≤ (3 * W + 1) * (3 * W + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul : (W' + 1) * ((3 * W + 1) * (3 * W + 1) + 1) ≤
      W * ((3 * W + 1) * (3 * W + 1) + 1) := Nat.mul_le_mul_right _ hlt
  have hmul' : W' * ((3 * W' + 1) * (3 * W' + 1) + 1) ≤
      W' * ((3 * W + 1) * (3 * W + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
  unfold bllPotential
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- **Strictly Decreasing Potential (`bllStep_potential_lt`):** every `BLLStep` from a
well-typed term yields a typing of the reduct at a weight that does not increase and whose
potential, under every resource valuation, is strictly smaller. -/
theorem bllStep_potential_lt {Γ : BLLCtx} {t t' : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (hs : BLLStep t t') (ρ : Nat → Nat) :
    ∃ w', HasBLLType Γ t' A w' ∧ ResPolyLe w' w ∧
      bllPotential (w'.eval ρ) t' < bllPotential (w.eval ρ) t := by
  obtain ⟨w', ht', hd⟩ := bllStep_weighted_subject_reduction hs ht
  refine ⟨w', ht', hd.le, ?_⟩
  have hcs' := hasBLLType_commScore_le ht' ρ
  rcases hd with hlt | ⟨hle, _, hcs⟩
  · have h := hlt ρ
    simp only [ResPoly.eval_add, ResPoly.eval_one] at h
    exact bllPotential_lt_of_weight_lt (by omega) hcs'
  · have h := hle ρ
    by_cases hstrict : w'.eval ρ < w.eval ρ
    · exact bllPotential_lt_of_weight_lt hstrict hcs'
    · have heq : w'.eval ρ = w.eval ρ := by omega
      unfold bllPotential
      rw [heq]
      omega

/-- **Strong Normalization Bound (`bll_strong_normalization_bound`):** under every resource
valuation `ρ`, every reduction sequence `BLLSteps t n t'` from a well-typed term of weight `w`
has length `n ≤ bllPotential (w.eval ρ) t`, and its reduct has at most `3 * w.eval ρ + 1`
nodes. -/
theorem bll_strong_normalization_bound {t t' : BLLTerm} {n : Nat} (hs : BLLSteps t n t') :
    ∀ {Γ : BLLCtx} {A : BLLTy} {w : ResPoly}, HasBLLType Γ t A w → ∀ ρ : Nat → Nat,
      n ≤ bllPotential (w.eval ρ) t ∧ termSize t' ≤ 3 * w.eval ρ + 1 := by
  induction hs with
  | refl _ =>
      intro Γ A w ht ρ
      exact ⟨Nat.zero_le _, (hasBLLType_termSize_le ρ).1 ht⟩
  | step h1 _ ih =>
      intro Γ A w ht ρ
      obtain ⟨w', ht', hle, hlt⟩ := bllStep_potential_lt ht h1 ρ
      obtain ⟨hn, hsz⟩ := ih ht' ρ
      have h := hle ρ
      exact ⟨by omega, by omega⟩

/-- **Polynomial Strong Normalization (`bll_polynomial_strong_normalization`):** under every
resource valuation bounded by `B ≥ 1`, every reduction sequence from a well-typed `BLL2` term of
weight `w` has length at most `(3 * (coeffSum w * B ^ degree w) + 2) ^ 3`, and every reduct has
at most `3 * (coeffSum w * B ^ degree w) + 1` nodes: an explicit polynomial of degree
`3 * degree w` in the resource bound `B`. -/
theorem bll_polynomial_strong_normalization {Γ : BLLCtx} {t t' : BLLTerm} {A : BLLTy}
    {w : ResPoly} {n : Nat} (ht : HasBLLType Γ t A w) (hs : BLLSteps t n t')
    {ρ : Nat → Nat} {B : Nat} (hB : 1 ≤ B) (hρ : ∀ i, ρ i ≤ B) :
    n ≤ (3 * (w.coeffSum * B ^ w.degree) + 2) ^ 3 ∧
      termSize t' ≤ 3 * (w.coeffSum * B ^ w.degree) + 1 := by
  obtain ⟨hn, hsz⟩ := bll_strong_normalization_bound hs ht ρ
  have hW := ResPoly.eval_le_coeffSum_mul_pow hB hρ w
  have hcube := bllPotential_le_cube (hasBLLType_commScore_le ht ρ)
  have hmono : (3 * w.eval ρ + 2) ^ 3 ≤ (3 * (w.coeffSum * B ^ w.degree) + 2) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  exact ⟨by omega, by omega⟩

/-! ## Section 3: Embedding Soft Linear Logic at Uniform Storage Capacity -/

/-- Translate a soft linear type into a bounded linear type by giving every soft exponential
`!A` the uniform storage capacity `c`. -/
def softTy (c : ResPoly) : SLLTy → BLLTy
  | .tvar i => .tvar i
  | .one => .one
  | .lolli A B => .lolli (softTy c A) (softTy c B)
  | .tensor A B => .tensor (softTy c A) (softTy c B)
  | .oplus A B => .oplus (softTy c A) (softTy c B)
  | .bang A => .bang c (softTy c A)
  | .forallTy A => .forallTy (softTy c A)

/-- Translate a soft linear context entrywise by `softTy c`. -/
def softCtx (c : ResPoly) (Γ : LinCtx) : BLLCtx :=
  Γ.map (Option.map (softTy c))

/-- `softTy` commutes with type-variable shifting. -/
theorem softTy_tyShift (c : ResPoly) (d : Nat) :
    ∀ (k : Nat) (A : SLLTy), softTy c (SoftLinearLogic.tyShift d k A) = tyShift d k (softTy c A)
  | k, .tvar i => by
      by_cases h : k ≤ i <;> simp [SoftLinearLogic.tyShift, tyShift, softTy, h]
  | _, .one => rfl
  | k, .lolli A B => by
      simp [SoftLinearLogic.tyShift, tyShift, softTy, softTy_tyShift c d k A,
        softTy_tyShift c d k B]
  | k, .tensor A B => by
      simp [SoftLinearLogic.tyShift, tyShift, softTy, softTy_tyShift c d k A,
        softTy_tyShift c d k B]
  | k, .oplus A B => by
      simp [SoftLinearLogic.tyShift, tyShift, softTy, softTy_tyShift c d k A,
        softTy_tyShift c d k B]
  | k, .bang A => by
      simp [SoftLinearLogic.tyShift, tyShift, softTy, softTy_tyShift c d k A]
  | k, .forallTy A => by
      simp [SoftLinearLogic.tyShift, tyShift, softTy, softTy_tyShift c d (k + 1) A]

/-- `softTy` commutes with type substitution. -/
theorem softTy_tySubst (c : ResPoly) :
    ∀ (k : Nat) (S A : SLLTy),
      softTy c (SoftLinearLogic.tySubst k S A) = tySubst k (softTy c S) (softTy c A)
  | k, S, .tvar i => by
      by_cases h₁ : i < k
      · simp [SoftLinearLogic.tySubst, tySubst, softTy, h₁]
      · by_cases h₂ : i = k
        · simp [SoftLinearLogic.tySubst, tySubst, softTy, h₁, h₂, softTy_tyShift]
        · simp [SoftLinearLogic.tySubst, tySubst, softTy, h₁, h₂]
  | _, _, .one => rfl
  | k, S, .lolli A B => by
      simp [SoftLinearLogic.tySubst, tySubst, softTy, softTy_tySubst c k S A,
        softTy_tySubst c k S B]
  | k, S, .tensor A B => by
      simp [SoftLinearLogic.tySubst, tySubst, softTy, softTy_tySubst c k S A,
        softTy_tySubst c k S B]
  | k, S, .oplus A B => by
      simp [SoftLinearLogic.tySubst, tySubst, softTy, softTy_tySubst c k S A,
        softTy_tySubst c k S B]
  | k, S, .bang A => by
      simp [SoftLinearLogic.tySubst, tySubst, softTy, softTy_tySubst c k S A]
  | k, S, .forallTy A => by
      simp [SoftLinearLogic.tySubst, tySubst, softTy, softTy_tySubst c (k + 1) S A]

/-- `softCtx` preserves all-`none` contexts. -/
theorem softCtx_allNone (c : ResPoly) {Γ : LinCtx} (h : SoftLinearLogic.AllNone Γ) :
    AllNone (softCtx c Γ) := by
  induction Γ with
  | nil => trivial
  | cons o Γ ih =>
      cases o with
      | none => exact ih h
      | some _ => cases h

/-- `softCtx` preserves singleton contexts. -/
theorem softCtx_singleton (c : ResPoly) {Γ : LinCtx} {i : Nat} {A : SLLTy}
    (h : SoftLinearLogic.IsSingletonCtx Γ i A) : IsSingletonCtx (softCtx c Γ) i (softTy c A) := by
  induction h with
  | head hn => exact .head (softCtx_allNone c hn)
  | tail _ ih => exact .tail ih

/-- `softCtx` preserves linear context splits. -/
theorem softCtx_split (c : ResPoly) {Γ₁ Γ₂ Γ : LinCtx} (h : SoftLinearLogic.CtxSplit Γ₁ Γ₂ Γ) :
    CtxSplit (softCtx c Γ₁) (softCtx c Γ₂) (softCtx c Γ) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.left (softTy c A)) ih
      | right A => exact .cons (.right (softTy c A)) ih

/-- `softCtx` commutes with entering a type-variable binder. -/
theorem softCtx_tyShift0 (c : ResPoly) (Γ : LinCtx) :
    softCtx c (SoftLinearLogic.ctxTyShift0 Γ) = ctxTyShift0 (softCtx c Γ) := by
  unfold softCtx SoftLinearLogic.ctxTyShift0 ctxTyShift0
  rw [List.map_map, List.map_map]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some T =>
      simp only [Function.comp_apply, Option.map_some]
      exact congrArg some (softTy_tyShift c 1 0 T)

/-- `softCtx` of a fully active context. -/
theorem softCtx_map_some (c : ResPoly) (As : List SLLTy) :
    softCtx c (As.map some) = (As.map (softTy c)).map some := by
  induction As with
  | nil => rfl
  | cons A As ih => exact congrArg (some (softTy c A) :: ·) ih

/-- `softCtx` of a block of `r` identical active entries. -/
theorem softCtx_replicate_append (c : ResPoly) (r : Nat) (A : SLLTy) (Γ : LinCtx) :
    softCtx c (List.replicate r (some A) ++ Γ) =
      List.replicate r (some (softTy c A)) ++ softCtx c Γ := by
  induction r with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      exact congrArg (some (softTy c A) :: ·) ih

mutual
/-- Lafont's weight polynomial at uniform storage capacity `c`: the Girard–Scedrov–Scott weight
of a soft proof term all of whose boxes have capacity `c`. -/
def softWeight (c : ResPoly) : SLLTerm → ResPoly
  | .var _ => 0
  | .unitVal => 1
  | .letUnit t u => softWeight c t + softWeight c u + 1
  | .lam u => softWeight c u + 1
  | .app u v => softWeight c u + softWeight c v + 1
  | .pair u v => softWeight c u + softWeight c v + 1
  | .letPair t u => softWeight c t + softWeight c u + 1
  | .inl t => softWeight c t + 1
  | .inr t => softWeight c t + 1
  | .caseSum env t u₁ u₂ =>
      softWeightList c env + ResPoly.const env.length + softWeight c t + softWeight c u₁ +
        softWeight c u₂ + 1
  | .tLam u => softWeight c u + 1
  | .tApp u => softWeight c u + 1
  | .promote args v =>
      softWeightList c args + ResPoly.const args.length + c * softWeight c v + 1
  | .letBang _ z u => softWeight c z + softWeight c u + 1

/-- Sum of `softWeight c` across a list of soft proof terms. -/
def softWeightList (c : ResPoly) : List SLLTerm → ResPoly
  | [] => 0
  | t :: ts => softWeight c t + softWeightList c ts
end

/-- Both arguments of a bounded `Nat.max` are bounded. -/
private theorem natMax_le {a b R : Nat} (h : Nat.max a b ≤ R) : a ≤ R ∧ b ≤ R :=
  Nat.max_le.mp h

/-- **Soft Embedding (`sll_hasType_embeds`):** every `SLL2` typing derivation is a `BLL2`
typing derivation of the same proof term at any uniform storage capacity `c ≥ 1` dominating the
multiplexing ranks of the term, with Lafont's weight polynomial `softWeight c` as its
Girard–Scedrov–Scott weight. -/
theorem sll_hasType_embeds {c : ResPoly} {R : Nat} (hc₁ : ResPolyLe 1 c)
    (hcR : ResPolyLe (ResPoly.const R) c) :
    (∀ {Γ t A}, HasType Γ t A → maxRank t ≤ R →
      HasBLLType (softCtx c Γ) t (softTy c A) (softWeight c t)) ∧
    (∀ {Γ ts As}, HasTypeList Γ ts As → maxRankList ts ≤ R →
      HasBLLTypeList (softCtx c Γ) ts (As.map (softTy c)) (softWeightList c ts)) := by
  apply HasType.inductWithList
    (P := fun Γ t A _ => maxRank t ≤ R →
      HasBLLType (softCtx c Γ) t (softTy c A) (softWeight c t))
    (Q := fun Γ ts As _ => maxRankList ts ≤ R →
      HasBLLTypeList (softCtx c Γ) ts (As.map (softTy c)) (softWeightList c ts))
  · intro Γ i A hs _
    exact .var (softCtx_singleton c hs)
  · intro Γ hn _
    simp only [softWeight]
    exact .unitI (softCtx_allNone c hn) (ResPolyLe.refl _)
  · intro Γ₁ Γ₂ Γ t u C hsp _ _ iht ihu hR
    simp only [maxRank] at hR
    obtain ⟨h1, h2⟩ := natMax_le hR
    simp only [softWeight]
    exact .unitE (softCtx_split c hsp) (iht h1) (ihu h2) (ResPolyLe.refl _)
  · intro Γ A B u _ ihu hR
    simp only [softWeight]
    exact .lolliI (ihu hR) (ResPolyLe.refl _)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv hR
    simp only [maxRank] at hR
    obtain ⟨h1, h2⟩ := natMax_le hR
    simp only [softWeight]
    exact .lolliE (softCtx_split c hsp) (ihu h1) (ihv h2) (ResPolyLe.refl _)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv hR
    simp only [maxRank] at hR
    obtain ⟨h1, h2⟩ := natMax_le hR
    simp only [softWeight]
    exact .tensorI (softCtx_split c hsp) (ihu h1) (ihv h2) (ResPolyLe.refl _)
  · intro Γ₁ Γ₂ Γ A B C t u hsp _ _ iht ihu hR
    simp only [maxRank] at hR
    obtain ⟨h1, h2⟩ := natMax_le hR
    simp only [softWeight]
    exact .tensorE (softCtx_split c hsp) (iht h1) (ihu h2) (ResPolyLe.refl _)
  · intro Γ A B t _ iht hR
    simp only [softWeight]
    exact .oplusIL (iht hR) (ResPolyLe.refl _)
  · intro Γ A B t _ iht hR
    simp only [softWeight]
    exact .oplusIR (iht hR) (ResPolyLe.refl _)
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ hsp _ _ _ _ iht ihenv ihu₁ ihu₂ hR
    simp only [maxRank] at hR
    obtain ⟨he, hR'⟩ := natMax_le hR
    obtain ⟨ht, hR''⟩ := natMax_le hR'
    obtain ⟨h1, h2⟩ := natMax_le hR''
    have hb₁ := ihu₁ h1
    have hb₂ := ihu₂ h2
    have hctx : ∀ X : SLLTy, softCtx c (some X :: As.map some) =
        some (softTy c X) :: (As.map (softTy c)).map some :=
      fun X => congrArg (some (softTy c X) :: ·) (softCtx_map_some c As)
    rw [hctx] at hb₁ hb₂
    simp only [softWeight]
    exact .oplusE (softCtx_split c hsp) (iht ht) (ihenv he) hb₁ hb₂ (ResPolyLe.refl _)
  · intro Γ A u _ ihu hR
    have h1 := ihu hR
    rw [softCtx_tyShift0] at h1
    simp only [softWeight]
    exact .forallI h1 (ResPolyLe.refl _)
  · intro Γ A S u _ ihu hR
    have hty : softTy c (SoftLinearLogic.tySubst0 S A) = tySubst0 (softTy c S) (softTy c A) :=
      softTy_tySubst c 0 S A
    rw [hty]
    simp only [softWeight]
    exact .forallE (softTy c S) (ihu hR) (ResPolyLe.refl _)
  · intro Γ As B args v _ _ ihargs ihv hR
    simp only [maxRank] at hR
    obtain ⟨ha, hv⟩ := natMax_le hR
    have hmap : (As.map SLLTy.bang).map (softTy c) = (As.map (softTy c)).map (BLLTy.bang c) := by
      simp [List.map_map, Function.comp_def, softTy]
    have h1 := ihargs ha
    rw [hmap] at h1
    have h2 := ihv hv
    rw [softCtx_map_some] at h2
    simp only [softWeight]
    exact .promote hc₁ h1 h2 (ResPolyLe.refl _)
  · intro Γ₁ Γ₂ Γ A C r z u hsp _ _ ihz ihu hR
    simp only [maxRank] at hR
    obtain ⟨hr, hR'⟩ := natMax_le hR
    obtain ⟨hz, hu⟩ := natMax_le hR'
    have h2 := ihu hu
    rw [softCtx_replicate_append] at h2
    have hrc : ResPolyLe (ResPoly.const r) c := fun ρ => Nat.le_trans hr (hcR ρ)
    simp only [softWeight]
    exact .multiplex r (softCtx_split c hsp) (ihz hz) hrc h2 (ResPolyLe.refl _)
  · intro Γ hn _
    exact .nil (softCtx_allNone c hn)
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts hR
    simp only [maxRankList] at hR
    obtain ⟨h1, h2⟩ := natMax_le hR
    simp only [softWeightList]
    exact .cons (softCtx_split c hsp) (iht h1) (ihts h2) (ResPolyLe.refl _)

/-! ## Section 4: Resource-Indexed Church Words and `BLL2`-Computability -/

/-- Resource-indexed binary Church word type
`WordBLL p := ∀α, !_p (α ⊸ α) ⊸ !_p (α ⊸ α) ⊸ α ⊸ α` of words of length at most `p`. -/
def WordBLL (p : ResPoly) : BLLTy :=
  .forallTy (.lolli (.bang p (.lolli (.tvar 0) (.tvar 0)))
    (.lolli (.bang p (.lolli (.tvar 0) (.tvar 0)))
      (.lolli (.tvar 0) (.tvar 0))))

/-- Generalized Church word type with `d`-fold storage of the two step functions at capacity
`p`: `WordBLLAt d p := ∀α, !_p^d (α ⊸ α) ⊸ !_p^d (α ⊸ α) ⊸ α ⊸ α`. -/
def WordBLLAt (d : Nat) (p : ResPoly) : BLLTy :=
  .forallTy (.lolli (iterBang p d (.lolli (.tvar 0) (.tvar 0)))
    (.lolli (iterBang p d (.lolli (.tvar 0) (.tvar 0)))
      (.lolli (.tvar 0) (.tvar 0))))

/-- `WordBLLAt 1 p` is definitionally `WordBLL p`. -/
theorem wordBLLAt_one (p : ResPoly) : WordBLLAt 1 p = WordBLL p := rfl

/-- The soft Church word type translates to the bounded Church word type. -/
theorem softTy_wordSLL (c : ResPoly) : softTy c WordSLL = WordBLL c := rfl

/-- `softTy` commutes with iterated exponentials. -/
theorem softTy_iterBang (c : ResPoly) :
    ∀ (d : Nat) (A : SLLTy), softTy c (SoftLinearLogic.iterBang d A) = iterBang c d (softTy c A)
  | 0, _ => rfl
  | d + 1, A => by
      simp [SoftLinearLogic.iterBang, iterBang, softTy, softTy_iterBang c d A]

/-- The generalized soft Church word type translates to the generalized bounded one. -/
theorem softTy_wordSLLAt (c : ResPoly) (d : Nat) : softTy c (WordSLLAt d) = WordBLLAt d c := by
  simp [WordSLLAt, WordBLLAt, softTy, softTy_iterBang]

/-- Resource instantiation of the Church word type instantiates its capacity. -/
theorem tyResSubst_wordBLL (σ : Nat → ResPoly) (p : ResPoly) :
    tyResSubst σ (WordBLL p) = WordBLL (p.subst σ) := rfl

/-- Promoting a Church word does not change its maximal multiplexing rank, which is bounded by
the word length. -/
theorem maxRank_promoteWordSLL_le (w : SLLWord) : ∀ d : Nat, maxRank (promoteWordSLL d w) ≤ w.length
  | 0 => (churchWordRaw_metrics w 0).2.1
  | d + 1 => by
      have ih := maxRank_promoteWordSLL_le w d
      simp only [promoteWordSLL, maxRank, maxRankList]
      exact Nat.max_le.mpr ⟨Nat.zero_le _, ih⟩

/-- **Bounded Typing of Stored Church Words:** the `d`-fold promoted Church word of `w` has type
`!_c^d (WordBLL c)` for every storage capacity `c ≥ 1` dominating `|w|`, with Lafont's weight
polynomial as its weight. -/
theorem promoteWordSLL_hasBLLType {c : ResPoly} (hc₁ : ResPolyLe 1 c) (d : Nat) (w : SLLWord)
    (hcw : ResPolyLe (ResPoly.const w.length) c) :
    HasBLLType [] (promoteWordSLL d w) (iterBang c d (WordBLL c))
      (softWeight c (promoteWordSLL d w)) := by
  have h := (sll_hasType_embeds hc₁ hcw).1 (promoteWordSLL_hasType d w)
    (maxRank_promoteWordSLL_le w d)
  rw [softTy_iterBang, softTy_wordSLL] at h
  exact h

/-- The weight of the application chain of a Church word is its length. -/
theorem softWeight_buildWordChain_eval (c : ResPoly) (ρ : Nat → Nat) (c₀ c₁ : Nat) :
    ∀ (w : List Bool) (i₀ i₁ : Nat),
      (softWeight c (buildWordChain c₀ c₁ w i₀ i₁)).eval ρ = w.length
  | [], _, _ => by
      simp [buildWordChain, softWeight]
  | false :: bs, i₀, i₁ => by
      simp [buildWordChain, softWeight, softWeight_buildWordChain_eval c ρ c₀ c₁ bs (i₀ + 1) i₁]
  | true :: bs, i₀, i₁ => by
      simp [buildWordChain, softWeight, softWeight_buildWordChain_eval c ρ c₀ c₁ bs i₀ (i₁ + 1)]

/-- The weight of the Church word of `w` is `|w| + 6`. -/
theorem softWeight_churchWordRaw_eval (c : ResPoly) (ρ : Nat → Nat) (w : List Bool) :
    (softWeight c (churchWordRaw w)).eval ρ = w.length + 6 := by
  simp [churchWordRaw, softWeight, softWeight_buildWordChain_eval]

/-- The weight of the `d`-fold stored Church word of `w` at capacity `c` is at most
`(c + 1) ^ d * (|w| + 7)`. -/
theorem softWeight_promoteWordSLL_eval_le (c : ResPoly) (ρ : Nat → Nat) (w : SLLWord) :
    ∀ d : Nat, (softWeight c (promoteWordSLL d w)).eval ρ ≤ (c.eval ρ + 1) ^ d * (w.length + 7)
  | 0 => by
      have h := softWeight_churchWordRaw_eval c ρ w
      simp only [promoteWordSLL, Nat.pow_zero, Nat.one_mul]
      omega
  | d + 1 => by
      have ih := softWeight_promoteWordSLL_eval_le c ρ w d
      have hpos : 1 ≤ (c.eval ρ + 1) ^ d * (w.length + 7) :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
      have hmul := Nat.mul_le_mul_left (c.eval ρ) ih
      simp only [promoteWordSLL, softWeight, softWeightList, ResPoly.eval_add, ResPoly.eval_mul,
        ResPoly.eval_const, ResPoly.eval_zero, ResPoly.eval_one, List.length_nil, Nat.pow_succ]
      have hrhs : (c.eval ρ + 1) ^ d * (c.eval ρ + 1) * (w.length + 7) =
          c.eval ρ * ((c.eval ρ + 1) ^ d * (w.length + 7)) +
            (c.eval ρ + 1) ^ d * (w.length + 7) := by
        ring
      rw [hrhs]
      omega

/-- Pure substructural polynomial-time computability in Girard–Scedrov–Scott `BLL2`:
`F : SLLWord → SLLWord` is `InBLLComputable` iff there are storage depths `d_in, d_out`, a
storage capacity polynomial `c` in the input-length resource variable `var 0` (with `1 ≤ c` and
`var 0 ≤ c`), an output capacity `q`, and a closed `BLL2` proof term
`P : !_c^{d_in} (WordBLL c) ⊸ WordBLLAt d_out q`, typed generically in the resource variable,
such that every normal form of `P` applied to the stored Church word of `w` decodes to `F w`.
Normal forms exist by `bll_strong_normalization_bound` and are unique by confluence
(`PNP.BoundedLinearLogicConfluence`). -/
def InBLLComputable (F : SLLWord → SLLWord) : Prop :=
  ∃ (d_in d_out : Nat) (c q : ResPoly) (P : BLLTerm) (wP : ResPoly),
    ResPolyLe 1 c ∧ ResPolyLe (ResPoly.var 0) c ∧
    HasBLLType [] P (.lolli (iterBang c d_in (WordBLL c)) (WordBLLAt d_out q)) wP ∧
    ∀ (w : SLLWord) (nf : BLLTerm),
      BLLReducesTo (.app P (promoteWordSLL d_in w)) nf → BLLNormal nf → decodeWordSLL nf = F w

/-- Resource substitution instantiating every resource variable by the input length `n`. -/
def lengthSubst (n : Nat) : Nat → ResPoly :=
  fun _ => ResPoly.const n

/-- Evaluating a polynomial instantiated at input length `n` evaluates it at the constant
valuation `n`. -/
theorem eval_subst_lengthSubst (ρ : Nat → Nat) (n : Nat) (p : ResPoly) :
    (p.subst (lengthSubst n)).eval ρ = p.eval (fun _ => n) := by
  rw [ResPoly.eval_subst]
  simp only [lengthSubst, ResPoly.eval_const]

/-- **Typing a Program on an Input Word:** a generically typed `BLL2` program
`P : !_c^d (WordBLL c) ⊸ T` applied to the stored Church word of `w` is typed at the
instantiated output type, with weight the instantiated program weight plus the word weight. -/
theorem bllProgram_app_hasType {d : Nat} {c : ResPoly} {T : BLLTy} {P : BLLTerm} {wP : ResPoly}
    (hc₁ : ResPolyLe 1 c) (hcn : ResPolyLe (ResPoly.var 0) c)
    (hP : HasBLLType [] P (.lolli (iterBang c d (WordBLL c)) T) wP) (w : SLLWord) :
    HasBLLType [] (.app P (promoteWordSLL d w)) (tyResSubst (lengthSubst w.length) T)
      (wP.subst (lengthSubst w.length) +
        softWeight (c.subst (lengthSubst w.length)) (promoteWordSLL d w) + 1) := by
  have hP' := (HasBLLType.resSubst_all (lengthSubst w.length)).1 hP
  have hty : tyResSubst (lengthSubst w.length) (.lolli (iterBang c d (WordBLL c)) T) =
      .lolli (iterBang (c.subst (lengthSubst w.length)) d
        (WordBLL (c.subst (lengthSubst w.length)))) (tyResSubst (lengthSubst w.length) T) := by
    simp only [tyResSubst, tyResSubst_iterBang, tyResSubst_wordBLL]
  rw [hty] at hP'
  have hword := promoteWordSLL_hasBLLType (hc₁.subst (lengthSubst w.length)) d w
    (hcn.subst (lengthSubst w.length))
  exact .lolliE .nil hP' hword (ResPolyLe.refl _)

/-- Arithmetic core of the program weight bound. -/
private theorem program_weight_arith (a da b db d N L X Y Wd : Nat) (hN : 1 ≤ N)
    (hL : L + 7 ≤ 7 * N) (hX : X ≤ a * N ^ da) (hY : Y ≤ b * N ^ db)
    (hWd : Wd ≤ (Y + 1) ^ d * (L + 7)) :
    X + Wd + 1 ≤ (a + 7 * (b + 1) ^ d + 1) * N ^ (da + db * d + 1) := by
  have hE1 : N ^ da ≤ N ^ (da + db * d + 1) := Nat.pow_le_pow_right hN (by omega)
  have hE2 : N ^ (db * d + 1) ≤ N ^ (da + db * d + 1) := Nat.pow_le_pow_right hN (by omega)
  have hE3 : 1 ≤ N ^ (da + db * d + 1) := Nat.pow_pos hN
  have hdb : 1 ≤ N ^ db := Nat.pow_pos hN
  have hYb : Y + 1 ≤ (b + 1) * N ^ db := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow : (Y + 1) ^ d ≤ (b + 1) ^ d * N ^ (db * d) := by
    have h := Nat.pow_le_pow_left hYb d
    rwa [Nat.mul_pow, ← Nat.pow_mul] at h
  have hWd' : Wd ≤ 7 * (b + 1) ^ d * N ^ (db * d + 1) := by
    have h := Nat.le_trans hWd (Nat.mul_le_mul hpow hL)
    have heq : (b + 1) ^ d * N ^ (db * d) * (7 * N) = 7 * (b + 1) ^ d * N ^ (db * d + 1) := by
      calc (b + 1) ^ d * N ^ (db * d) * (7 * N)
        _ = (b + 1) ^ d * N ^ (db * d) * 7 * N := (Nat.mul_assoc _ 7 N).symm
        _ = 7 * ((b + 1) ^ d * N ^ (db * d)) * N := by
              rw [Nat.mul_comm ((b + 1) ^ d * N ^ (db * d)) 7]
        _ = 7 * (b + 1) ^ d * N ^ (db * d) * N := by rw [Nat.mul_assoc 7 ((b + 1) ^ d)]
        _ = 7 * (b + 1) ^ d * (N ^ (db * d) * N) := Nat.mul_assoc _ _ _
        _ = 7 * (b + 1) ^ d * N ^ (db * d + 1) := by rw [← Nat.pow_succ]
    rwa [heq] at h
  have h1 := Nat.mul_le_mul_left a hE1
  have h2 := Nat.mul_le_mul_left (7 * (b + 1) ^ d) hE2
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Arithmetic core of the cubic step bound and the linear size bound. -/
private theorem program_cube_arith (K E N W n s : Nat) (hN : 1 ≤ N) (hW : W ≤ K * N ^ E)
    (hn : n ≤ (3 * W + 2) ^ 3) (hs : s ≤ 3 * W + 1) :
    n ≤ (3 * K + 2) ^ 3 * N ^ (3 * E) ∧ s ≤ (3 * K + 2) ^ 3 * N ^ (3 * E) := by
  have hE : 1 ≤ N ^ E := Nat.pow_pos hN
  have hbase : 3 * W + 2 ≤ (3 * K + 2) * N ^ E := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hcube : (3 * W + 2) ^ 3 ≤ (3 * K + 2) ^ 3 * N ^ (3 * E) := by
    have h := Nat.pow_le_pow_left hbase 3
    rwa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E 3] at h
  have hself : 3 * W + 2 ≤ (3 * W + 2) ^ 3 := Nat.le_self_pow (by omega) _
  exact ⟨Nat.le_trans hn hcube, by omega⟩

/-- **Polynomial Bound on Steps and Reduct Sizes (`bll_reduct_size_poly_bound`):** for every
generically typed `BLL2` program `P : !_c^d (WordBLL c) ⊸ T` there are constants `C, D` such
that, for every input word `w`, every reduction sequence from `P` applied to the stored Church
word of `w` has at most `C * (|w| + 1) ^ D` steps, and every intermediate reduct has at most
`C * (|w| + 1) ^ D` nodes. -/
theorem bll_reduct_size_poly_bound {d : Nat} {c : ResPoly} {T : BLLTy} {P : BLLTerm}
    {wP : ResPoly} (hc₁ : ResPolyLe 1 c) (hcn : ResPolyLe (ResPoly.var 0) c)
    (hP : HasBLLType [] P (.lolli (iterBang c d (WordBLL c)) T) wP) :
    ∃ C D : Nat, ∀ (w : SLLWord) (n : Nat) (t' : BLLTerm),
      BLLSteps (.app P (promoteWordSLL d w)) n t' →
        n ≤ C * (w.length + 1) ^ D ∧ termSize t' ≤ C * (w.length + 1) ^ D := by
  refine ⟨(3 * (wP.coeffSum + 7 * (c.coeffSum + 1) ^ d + 1) + 2) ^ 3,
    3 * (wP.degree + c.degree * d + 1), fun w n t' hs => ?_⟩
  have ht := bllProgram_app_hasType hc₁ hcn hP w
  let ρ₀ : Nat → Nat := fun _ => 0
  have hN : 1 ≤ w.length + 1 := Nat.succ_pos _
  have hρ : ∀ i : Nat, (fun _ : Nat => w.length) i ≤ w.length + 1 := fun _ => Nat.le_succ _
  have hX : (wP.subst (lengthSubst w.length)).eval ρ₀ ≤
      wP.coeffSum * (w.length + 1) ^ wP.degree := by
    rw [eval_subst_lengthSubst]
    exact ResPoly.eval_le_coeffSum_mul_pow hN hρ wP
  have hY : (c.subst (lengthSubst w.length)).eval ρ₀ ≤
      c.coeffSum * (w.length + 1) ^ c.degree := by
    rw [eval_subst_lengthSubst]
    exact ResPoly.eval_le_coeffSum_mul_pow hN hρ c
  have hWd := softWeight_promoteWordSLL_eval_le (c.subst (lengthSubst w.length)) ρ₀ w d
  have hW := program_weight_arith wP.coeffSum wP.degree c.coeffSum c.degree d (w.length + 1)
    w.length _ _ _ hN (by omega) hX hY hWd
  obtain ⟨hn, hsz⟩ := bll_strong_normalization_bound hs ht ρ₀
  have hcube := bllPotential_le_cube (hasBLLType_commScore_le ht ρ₀)
  simp only [ResPoly.eval_add, ResPoly.eval_one] at hn hsz hcube
  exact program_cube_arith _ _ _ _ n (termSize t') hN hW (Nat.le_trans hn hcube) hsz

/-! ## Section 5: Safe Dereliction and Digging -/

/-- **Safe Dereliction and Digging (`bll_safe_dereliction_and_digging_poly_bound`):** unlike
unindexed Linear Logic, where dereliction `!A ⊸ A` together with digging `!A ⊸ !!A` yields
non-elementary normalization, and unlike Soft Linear Logic, which must reject digging and
contraction altogether, `BLL2` types dereliction, contraction, and digging simultaneously while
every well-typed term stays polynomially normalizable. Digging multiplies resource bounds
(`!_{p * q} A ⊸ !_p !_q A` with `degree (p * q) = degree p + degree q`), so the weight of a
derivation remains an explicit resource polynomial. -/
theorem bll_safe_dereliction_and_digging_poly_bound :
    (∀ (p : ResPoly) (A : BLLTy), ResPolyLe 1 p →
      HasBLLType [] (.lam (.letBang 1 (.var 0) (.var 0))) (.lolli (.bang p A) A) 2) ∧
    (∀ (p q : ResPoly) (A : BLLTy), ResPolyLe 1 p → ResPolyLe 1 q →
      HasBLLType [] (.lam (bllContr (.var 0)))
        (.lolli (.bang (p + q) A) (.tensor (.bang p A) (.bang q A))) 4) ∧
    (∀ (p q : ResPoly) (A : BLLTy), ResPolyLe 1 p → ResPolyLe 1 q →
      HasBLLType [] (.lam (bllDig (.var 0)))
        (.lolli (.bang (p * q) A) (.bang p (.bang q A))) (p + 2)) ∧
    (∀ p q : ResPoly, (p * q).degree = p.degree + q.degree) ∧
    (∀ {Γ : BLLCtx} {t t' : BLLTerm} {A : BLLTy} {w : ResPoly} {n : Nat},
      HasBLLType Γ t A w → BLLSteps t n t' →
      ∀ {ρ : Nat → Nat} {B : Nat}, 1 ≤ B → (∀ i, ρ i ≤ B) →
        n ≤ (3 * (w.coeffSum * B ^ w.degree) + 2) ^ 3 ∧
          termSize t' ≤ 3 * (w.coeffSum * B ^ w.degree) + 1) := by
  refine ⟨fun p A hp => ?_, fun p q A hp hq => ?_, fun p q A hp hq => ?_,
    fun p q => rfl, fun ht hs _ _ hB hρ => bll_polynomial_strong_normalization ht hs hB hρ⟩
  · have hz : HasBLLType [some (.bang p A)] (.var 0) (.bang p A) 0 := .var (.head trivial)
    have hu : HasBLLType (List.replicate 1 (some A) ++ [none]) (.var 0) A 0 :=
      .var (.head trivial)
    have hbody : HasBLLType [some (.bang p A)] (.letBang 1 (.var 0) (.var 0)) A 1 := by
      refine .multiplex 1 (.cons (.left _) .nil) hz hp hu ?_
      respoly
    refine .lolliI hbody ?_
    respoly
  · have hz : HasBLLType [some (.bang (p + q) A)] (.var 0) (.bang (p + q) A) 0 :=
      .var (.head trivial)
    have hbody : HasBLLType [some (.bang (p + q) A)] (bllContr (.var 0))
        (.tensor (.bang p A) (.bang q A)) 3 := by
      refine .contr p q hz hp hq (ResPolyLe.refl _) ?_
      respoly
    refine .lolliI hbody ?_
    respoly
  · have hz : HasBLLType [some (.bang (p * q) A)] (.var 0) (.bang (p * q) A) 0 :=
      .var (.head trivial)
    have hbody : HasBLLType [some (.bang (p * q) A)] (bllDig (.var 0))
        (.bang p (.bang q A)) (p + 1) := by
      refine .dig p q hz hp hq (ResPolyLe.refl _) ?_
      respoly
    refine .lolliI hbody ?_
    respoly

end PNP.BoundedLinearLogic

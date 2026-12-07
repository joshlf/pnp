/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Soft Linear Logic Core Calculus and Subject Reduction (`PNP.SoftLinearLogicCore`)

This module mechanizes the core syntax, option-masked linear type system, cut-elimination
operational semantics, and subject-reduction theorem of Yves Lafont's (2004) second-order Soft
Linear Logic (`SLL2`, *Soft linear logic and polynomial time*, Theoretical Computer Science 318,
163–180). Polynomial-time strong normalization and the digging obstruction live in
`PNP.SoftLinearLogicNorm`; the exact equivalence with polynomial-time `BinaryMachine` functions
lives in `PNP.SoftLinearLogicFPEquiv`.

## Main Components

1. **Second-Order Soft Linear Types (`SLLTy`):**
   Multiplicative (`1`, `⊸`, `⊗`), additive (`⊕`), second-order polymorphic (`∀α`), and
   soft exponential (`!A`) formulas with de Bruijn type-variable shifting and substitution.
2. **Soft Proof Terms (`SLLTerm`) and Parallel Substitution:**
   Explicit sealed-box Soft Promotion (`promote args body`, lifting a strictly linear proof
   of `B` in `m` variables to `!B` from `!A_1, ..., !A_m`) and Rank-`r` Multiplexing
   (`letBang r scrut body`, unboxing `!A` into `r` linear copies of `A` in a single step,
   covering weakening at `r = 0`, dereliction at `r = 1`, and bounded `r`-fold duplication
   at `r ≥ 2`, with neither general contraction nor digging `!A ⊸ !!A`).
3. **Option-Masked Linear Typing (`HasType`):**
   Permutation-free co-de-Bruijn linear contexts (`LinCtx := List (Option SLLTy)`) enforcing
   exact single-use discipline on every active linear assumption, together with syntactic
   occurrence bounds (`hasType_occCount_le_one`, `hasType_closedAt`).
4. **Cut-Elimination / Soft β-Reduction (`SLLStep`) and Subject Reduction:**
   Full one-step reduction including exponential multiplexing-promotion reduction
   (`betaBang`), together with parallel substitution typing and subject reduction
   (`sllStep_preserves_typing`, `sllSteps_preserves_typing`).

Every declaration in this module is constructive and `Classical.choice`-free.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SoftLinearLogic

/-! ## Section 1: Second-Order Soft Linear Types (`SLLTy`) -/

/-- Formulas of second-order Intuitionistic Soft Linear Logic (`SLL2`), using de Bruijn
indices for universally quantified type variables (`forallTy`). -/
inductive SLLTy : Type
  | tvar (idx : Nat) : SLLTy
  | one : SLLTy
  | lolli (dom cod : SLLTy) : SLLTy
  | tensor (lhs rhs : SLLTy) : SLLTy
  | oplus (lhs rhs : SLLTy) : SLLTy
  | bang (inner : SLLTy) : SLLTy
  | forallTy (body : SLLTy) : SLLTy
  deriving DecidableEq, Repr

/-- Iterated soft exponential `!^d A` (`0` bangs is `A`, `d + 1` bangs is `!(!^d A)`). -/
def iterBang : Nat → SLLTy → SLLTy
  | 0, A => A
  | d + 1, A => .bang (iterBang d A)

/-- Shift de Bruijn type variables `≥ cutoff` up by `delta` inside an `SLLTy`. -/
def tyShift (delta cutoff : Nat) : SLLTy → SLLTy
  | .tvar i => if cutoff ≤ i then .tvar (i + delta) else .tvar i
  | .one => .one
  | .lolli A B => .lolli (tyShift delta cutoff A) (tyShift delta cutoff B)
  | .tensor A B => .tensor (tyShift delta cutoff A) (tyShift delta cutoff B)
  | .oplus A B => .oplus (tyShift delta cutoff A) (tyShift delta cutoff B)
  | .bang A => .bang (tyShift delta cutoff A)
  | .forallTy A => .forallTy (tyShift delta (cutoff + 1) A)

/-- Shift all free type variables in `A` up by `1` when entering a `forallTy` binder. -/
abbrev tyShift0 (A : SLLTy) : SLLTy := tyShift 1 0 A

/-- Substitute `S` for type variable `target` in `A`, shifting free variables above `target`
down by `1` to close the eliminated binder. -/
def tySubst (target : Nat) (S : SLLTy) : SLLTy → SLLTy
  | .tvar i =>
      if i < target then .tvar i
      else if i = target then tyShift target 0 S
      else .tvar (i - 1)
  | .one => .one
  | .lolli A B => .lolli (tySubst target S A) (tySubst target S B)
  | .tensor A B => .tensor (tySubst target S A) (tySubst target S B)
  | .oplus A B => .oplus (tySubst target S A) (tySubst target S B)
  | .bang A => .bang (tySubst target S A)
  | .forallTy A => .forallTy (tySubst (target + 1) S A)

/-- Instantiate the outermost `forallTy` binder (`tvar 0`) with type `S`. -/
abbrev tySubst0 (S A : SLLTy) : SLLTy := tySubst 0 S A

/-- Shifting by `0` leaves every `SLLTy` unchanged. -/
@[simp] theorem tyShift_zero (cutoff : Nat) : ∀ A : SLLTy, tyShift 0 cutoff A = A
  | .tvar i => by
      simp only [tyShift]
      split <;> simp
  | .one => rfl
  | .lolli A B => by simp [tyShift, tyShift_zero cutoff A, tyShift_zero cutoff B]
  | .tensor A B => by simp [tyShift, tyShift_zero cutoff A, tyShift_zero cutoff B]
  | .oplus A B => by simp [tyShift, tyShift_zero cutoff A, tyShift_zero cutoff B]
  | .bang A => by simp [tyShift, tyShift_zero cutoff A]
  | .forallTy A => by simp [tyShift, tyShift_zero (cutoff + 1) A]

/-- Merging two consecutive upward shifts on nested cutoffs `c₁ ≤ c₂ ≤ c₁ + d₁`. -/
theorem tyShift_tyShift_merge (d₁ d₂ c₁ c₂ : Nat) (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₁ + d₁) :
    ∀ A : SLLTy, tyShift d₂ c₂ (tyShift d₁ c₁ A) = tyShift (d₁ + d₂) c₁ A
  | .tvar i => by
      by_cases hi : c₁ ≤ i
      · have hi2 : c₂ ≤ i + d₁ := by omega
        simp [tyShift, hi, hi2, Nat.add_assoc]
      · have hi2 : ¬ c₂ ≤ i := by omega
        simp [tyShift, hi, hi2]
  | .one => rfl
  | .lolli A B => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ A,
        tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ B]
  | .tensor A B => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ A,
        tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ B]
  | .oplus A B => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ A,
        tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ B]
  | .bang A => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ c₁ c₂ h₁ h₂ A]
  | .forallTy A => by
      simp [tyShift, tyShift_tyShift_merge d₁ d₂ (c₁ + 1) (c₂ + 1) (by omega) (by omega) A]

/-- Commutation of two upward type shifts at ordered cutoffs `c₁ ≤ c₂`. -/
theorem tyShift_tyShift_comm (d₁ d₂ c₁ c₂ : Nat) (hc : c₁ ≤ c₂) :
    ∀ A : SLLTy, tyShift d₁ c₁ (tyShift d₂ c₂ A) = tyShift d₂ (c₂ + d₁) (tyShift d₁ c₁ A)
  | .tvar i => by
      by_cases h2 : c₂ ≤ i
      · have h1 : c₁ ≤ i := by omega
        have h1' : c₁ ≤ i + d₂ := by omega
        have h3 : c₂ + d₁ ≤ i + d₁ := by omega
        have hsum : i + d₂ + d₁ = i + d₁ + d₂ := by omega
        simp [tyShift, h1, h1', h2, h3, hsum]
      · by_cases h1 : c₁ ≤ i
        · have h3 : ¬ c₂ + d₁ ≤ i + d₁ := by omega
          simp [tyShift, h1, h2, h3]
        · have h3 : ¬ c₂ + d₁ ≤ i := by omega
          simp [tyShift, h1, h2, h3]
  | .one => rfl
  | .lolli A B => by
      simp [tyShift, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc A, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc B]
  | .tensor A B => by
      simp [tyShift, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc A, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc B]
  | .oplus A B => by
      simp [tyShift, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc A, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc B]
  | .bang A => by simp [tyShift, tyShift_tyShift_comm d₁ d₂ c₁ c₂ hc A]
  | .forallTy A => by
      have ih := tyShift_tyShift_comm d₁ d₂ (c₁ + 1) (c₂ + 1) (by omega) A
      rw [show c₂ + 1 + d₁ = c₂ + d₁ + 1 by omega] at ih
      simp [tyShift, ih]

/-- Substituting at `cutoff` right after shifting by `1` at `cutoff` cancels identically. -/
theorem tySubst_tyShift_cancel (cutoff : Nat) (S : SLLTy) :
    ∀ A : SLLTy, tySubst cutoff S (tyShift 1 cutoff A) = A
  | .tvar i => by
      by_cases hi : cutoff ≤ i
      · have hlt : ¬ i + 1 < cutoff := by omega
        have heq : i + 1 ≠ cutoff := by omega
        simp [tyShift, tySubst, hi, hlt, heq]
      · have hlt : i < cutoff := by omega
        simp [tyShift, tySubst, hi, hlt]
  | .one => rfl
  | .lolli A B => by
      simp [tyShift, tySubst, tySubst_tyShift_cancel cutoff S A, tySubst_tyShift_cancel cutoff S B]
  | .tensor A B => by
      simp [tyShift, tySubst, tySubst_tyShift_cancel cutoff S A, tySubst_tyShift_cancel cutoff S B]
  | .oplus A B => by
      simp [tyShift, tySubst, tySubst_tyShift_cancel cutoff S A, tySubst_tyShift_cancel cutoff S B]
  | .bang A => by simp [tyShift, tySubst, tySubst_tyShift_cancel cutoff S A]
  | .forallTy A => by
      simp [tyShift, tySubst, tySubst_tyShift_cancel (cutoff + 1) S A]

/-- `tySubst0 S (tyShift0 A) = A` for all `S, A : SLLTy`. -/
@[simp] theorem tySubst0_tyShift0 (S A : SLLTy) : tySubst0 S (tyShift0 A) = A :=
  tySubst_tyShift_cancel 0 S A

/-- Commutation of upward shift `tyShift d c` (`c ≤ target`) with `tySubst target S`. -/
theorem tyShift_tySubst_le (d c target : Nat) (hc : c ≤ target) (S : SLLTy) :
    ∀ A : SLLTy,
      tyShift d c (tySubst target S A) = tySubst (target + d) S (tyShift d c A)
  | .tvar i => by
      by_cases hlt : i < target
      · by_cases hci : c ≤ i
        · have hlt' : i + d < target + d := by omega
          simp [tySubst, tyShift, hlt, hci, hlt']
        · have hlt' : i < target + d := by omega
          simp [tySubst, tyShift, hlt, hci, hlt']
      · by_cases heq : i = target
        · subst heq
          have hlt' : ¬ i + d < i + d := by omega
          simp only [tySubst, tyShift, hlt, ↓reduceIte, hc, hlt']
          exact tyShift_tyShift_merge i d 0 c (Nat.zero_le c) (by omega) S
        · have hgt : target < i := by omega
          have hci : c ≤ i := by omega
          have hci' : c ≤ i - 1 := by omega
          have hlt' : ¬ i + d < target + d := by omega
          have heq' : i + d ≠ target + d := by omega
          have hsub : i - 1 + d = i + d - 1 := by omega
          simp [tySubst, tyShift, hlt, heq, hci, hci', hlt', heq', hsub]
  | .one => rfl
  | .lolli A B => by
      simp [tySubst, tyShift, tyShift_tySubst_le d c target hc S A,
        tyShift_tySubst_le d c target hc S B]
  | .tensor A B => by
      simp [tySubst, tyShift, tyShift_tySubst_le d c target hc S A,
        tyShift_tySubst_le d c target hc S B]
  | .oplus A B => by
      simp [tySubst, tyShift, tyShift_tySubst_le d c target hc S A,
        tyShift_tySubst_le d c target hc S B]
  | .bang A => by simp [tySubst, tyShift, tyShift_tySubst_le d c target hc S A]
  | .forallTy A => by
      have ih := tyShift_tySubst_le d (c + 1) (target + 1) (by omega) S A
      rw [show target + 1 + d = target + d + 1 by omega] at ih
      simp [tySubst, tyShift, ih]

/-- Commutation of upward shift `tyShift d (target + c)` with `tySubst target S`. -/
theorem tyShift_tySubst_ge (d target c : Nat) (S : SLLTy) :
    ∀ A : SLLTy,
      tyShift d (target + c) (tySubst target S A) =
        tySubst target (tyShift d c S) (tyShift d (target + c + 1) A)
  | .tvar i => by
      by_cases hlt : i < target
      · have h1 : ¬ target + c + 1 ≤ i := by omega
        have h2 : ¬ target + c ≤ i := by omega
        simp [tySubst, tyShift, hlt, h1, h2]
      · by_cases heq : i = target
        · subst heq
          have h1 : ¬ i + c + 1 ≤ i := by omega
          simp only [tySubst, tyShift, hlt, ↓reduceIte, h1]
          have hcomm := tyShift_tyShift_comm i d 0 c (Nat.zero_le c) S
          rw [Nat.add_comm c i] at hcomm
          exact hcomm.symm
        · have hgt : target < i := by omega
          by_cases hge : target + c + 1 ≤ i
          · have hge' : target + c ≤ i - 1 := by omega
            have hlt' : ¬ i + d < target := by omega
            have heq' : i + d ≠ target := by omega
            have hsub : i - 1 + d = i + d - 1 := by omega
            simp [tySubst, tyShift, hlt, heq, hge, hge', hlt', heq', hsub]
          · have hge' : ¬ target + c ≤ i - 1 := by omega
            simp [tySubst, tyShift, hlt, heq, hge, hge']
  | .one => rfl
  | .lolli A B => by
      simp [tySubst, tyShift, tyShift_tySubst_ge d target c S A,
        tyShift_tySubst_ge d target c S B]
  | .tensor A B => by
      simp [tySubst, tyShift, tyShift_tySubst_ge d target c S A,
        tyShift_tySubst_ge d target c S B]
  | .oplus A B => by
      simp [tySubst, tyShift, tyShift_tySubst_ge d target c S A,
        tyShift_tySubst_ge d target c S B]
  | .bang A => by simp [tySubst, tyShift, tyShift_tySubst_ge d target c S A]
  | .forallTy A => by
      have ih := tyShift_tySubst_ge d (target + 1) c S A
      rw [show target + 1 + c = target + c + 1 by omega] at ih
      simp [tySubst, tyShift, ih]

/-- Standard type-substitution distribution law (`tySubst` over `tySubst0`) used when
substituting a type inside a `forallE` typing rule. -/
theorem tySubst_tySubst0 (target : Nat) (S R : SLLTy) (A : SLLTy) :
    tySubst target S (tySubst0 R A) =
      tySubst0 (tySubst target S R) (tySubst (target + 1) S A) := by
  suffices hgen : ∀ (k : Nat) (B : SLLTy),
      tySubst (target + k) S (tySubst k R B) =
        tySubst k (tySubst target S R) (tySubst (target + k + 1) S B) by
    simpa using hgen 0 A
  intro k B
  induction B generalizing k with
  | tvar i =>
      by_cases hik : i < k
      · have h1 : i < target + k + 1 := by omega
        have h2 : i < target + k := by omega
        simp [tySubst, hik, h1, h2]
      · by_cases heqk : i = k
        · subst heqk
          have h1 : i < target + i + 1 := by omega
          simp only [tySubst, hik, ↓reduceIte, h1]
          exact (tyShift_tySubst_le i 0 target (Nat.zero_le target) S R).symm
        · have hgtk : k < i := by omega
          by_cases hlt2 : i < target + k + 1
          · have hlt3 : i - 1 < target + k := by omega
            simp [tySubst, hik, heqk, hlt2, hlt3]
          · by_cases heq2 : i = target + k + 1
            · subst heq2
              have heq3 : target + k + 1 - 1 = target + k := by omega
              have hnotlt3 : ¬ target + k < target + k := by omega
              have hm := tyShift_tyShift_merge (target + k) 1 0 k (Nat.zero_le k) (by omega) S
              have hc := tySubst_tyShift_cancel k (tySubst target S R) (tyShift (target + k) 0 S)
              simp [tySubst, hik, heqk, hlt2, heq3, hnotlt3, ← hm, hc]
            · have hgt2 : target + k + 1 < i := by omega
              have hnotlt3 : ¬ i - 1 < target + k := by omega
              have hne3 : i - 1 ≠ target + k := by omega
              have hik3 : ¬ i - 1 < k := by omega
              have hnek3 : i - 1 ≠ k := by omega
              simp [tySubst, hik, heqk, hlt2, heq2, hnotlt3, hne3, hik3, hnek3]
  | one => rfl
  | lolli B₁ B₂ ih₁ ih₂ => simp [tySubst, ih₁ k, ih₂ k]
  | tensor B₁ B₂ ih₁ ih₂ => simp [tySubst, ih₁ k, ih₂ k]
  | oplus B₁ B₂ ih₁ ih₂ => simp [tySubst, ih₁ k, ih₂ k]
  | bang B₁ ih₁ => simp [tySubst, ih₁ k]
  | forallTy B₁ ih₁ =>
      have h := ih₁ (k + 1)
      rw [show target + (k + 1) = target + k + 1 by omega] at h
      simp [tySubst, h]

/-! ## Section 2: Soft Proof Terms (`SLLTerm`), Metrics, Renaming, and Parallel Substitution -/

/-- Proof terms of second-order Soft Linear Logic (`SLL2`).
- `promote args body` represents Soft Promotion: `args = [s_0, ..., s_{m-1}]` supplies `m`
  terms of `!`-types `!A_0, ..., !A_{m-1}`, and `body` is sealed in the strictly linear
  `m`-variable scope `0 : A_0, ..., m - 1 : A_{m-1}`.
- `letBang r scrut body` represents Rank-`r` Multiplexing: unboxes `scrut : !A` into `r`
  fresh linear variables `0, ..., r - 1 : A` bound in `body`.
- `caseSum env scrut leftBranch rightBranch` represents Additive Sum Elimination with explicit
  shared linear environment `env = [e_0, ..., e_{p-1}]`: `leftBranch` and `rightBranch` are
  sealed in `p + 1` variables (`0` is the injected payload, `1 .. p` are `env`), avoiding
  syntactic tree-duplication of outer substitutions prior to branch selection. -/
inductive SLLTerm : Type
  | var (idx : Nat) : SLLTerm
  | unitVal : SLLTerm
  | letUnit (scrut body : SLLTerm) : SLLTerm
  | lam (body : SLLTerm) : SLLTerm
  | app (fn arg : SLLTerm) : SLLTerm
  | pair (fst snd : SLLTerm) : SLLTerm
  | letPair (scrut body : SLLTerm) : SLLTerm
  | inl (val : SLLTerm) : SLLTerm
  | inr (val : SLLTerm) : SLLTerm
  | caseSum (env : List SLLTerm) (scrut leftBranch rightBranch : SLLTerm) : SLLTerm
  | tLam (body : SLLTerm) : SLLTerm
  | tApp (fn : SLLTerm) : SLLTerm
  | promote (args : List SLLTerm) (body : SLLTerm) : SLLTerm
  | letBang (rank : Nat) (scrut body : SLLTerm) : SLLTerm
  deriving Repr

mutual
/-- Syntactic node count `|t|` of an `SLLTerm`. -/
def termSize : SLLTerm → Nat
  | .var _ => 1
  | .unitVal => 1
  | .letUnit t u => termSize t + termSize u + 1
  | .lam u => termSize u + 1
  | .app u v => termSize u + termSize v + 1
  | .pair u v => termSize u + termSize v + 1
  | .letPair t u => termSize t + termSize u + 1
  | .inl t => termSize t + 1
  | .inr t => termSize t + 1
  | .caseSum env t u₁ u₂ => termSizeList env + termSize t + termSize u₁ + termSize u₂ + 1
  | .tLam u => termSize u + 1
  | .tApp u => termSize u + 1
  | .promote args v => termSizeList args + termSize v + 1
  | .letBang _ z u => termSize z + termSize u + 1

/-- Total syntactic node count across a list of `SLLTerm`s. -/
def termSizeList : List SLLTerm → Nat
  | [] => 0
  | t :: ts => termSize t + termSizeList ts
end

mutual
/-- Exponential box nesting depth `boxDepth t` (incremented strictly inside `promote`'s
sealed `body`, not in `promote`'s outer `args`). -/
def boxDepth : SLLTerm → Nat
  | .var _ => 0
  | .unitVal => 0
  | .letUnit t u => Nat.max (boxDepth t) (boxDepth u)
  | .lam u => boxDepth u
  | .app u v => Nat.max (boxDepth u) (boxDepth v)
  | .pair u v => Nat.max (boxDepth u) (boxDepth v)
  | .letPair t u => Nat.max (boxDepth t) (boxDepth u)
  | .inl t => boxDepth t
  | .inr t => boxDepth t
  | .caseSum env t u₁ u₂ =>
      Nat.max (boxDepthList env) (Nat.max (boxDepth t) (Nat.max (boxDepth u₁) (boxDepth u₂)))
  | .tLam u => boxDepth u
  | .tApp u => boxDepth u
  | .promote args v => Nat.max (boxDepthList args) (boxDepth v + 1)
  | .letBang _ z u => Nat.max (boxDepth z) (boxDepth u)

/-- Maximum `boxDepth` across a list of `SLLTerm`s. -/
def boxDepthList : List SLLTerm → Nat
  | [] => 0
  | t :: ts => Nat.max (boxDepth t) (boxDepthList ts)
end

mutual
/-- Maximum multiplexing rank `r` occurring in any `letBang r` subterm of `t`. -/
def maxRank : SLLTerm → Nat
  | .var _ => 0
  | .unitVal => 0
  | .letUnit t u => Nat.max (maxRank t) (maxRank u)
  | .lam u => maxRank u
  | .app u v => Nat.max (maxRank u) (maxRank v)
  | .pair u v => Nat.max (maxRank u) (maxRank v)
  | .letPair t u => Nat.max (maxRank t) (maxRank u)
  | .inl t => maxRank t
  | .inr t => maxRank t
  | .caseSum env t u₁ u₂ =>
      Nat.max (maxRankList env) (Nat.max (maxRank t) (Nat.max (maxRank u₁) (maxRank u₂)))
  | .tLam u => maxRank u
  | .tApp u => maxRank u
  | .promote args v => Nat.max (maxRankList args) (maxRank v)
  | .letBang r z u => Nat.max r (Nat.max (maxRank z) (maxRank u))

/-- Maximum multiplexing rank across a list of `SLLTerm`s. -/
def maxRankList : List SLLTerm → Nat
  | [] => 0
  | t :: ts => Nat.max (maxRank t) (maxRankList ts)
end

mutual
/-- Count free occurrences of de Bruijn variable `x` in `t` (respecting the sealed scopes of
`promote`'s `body` and `caseSum`'s branches). -/
def occCount (x : Nat) : SLLTerm → Nat
  | .var y => if x == y then 1 else 0
  | .unitVal => 0
  | .letUnit t u => occCount x t + occCount x u
  | .lam u => occCount (x + 1) u
  | .app u v => occCount x u + occCount x v
  | .pair u v => occCount x u + occCount x v
  | .letPair t u => occCount x t + occCount (x + 2) u
  | .inl t => occCount x t
  | .inr t => occCount x t
  | .caseSum env t _ _ => occCountList x env + occCount x t
  | .tLam u => occCount x u
  | .tApp u => occCount x u
  | .promote args _ => occCountList x args
  | .letBang r z u => occCount x z + occCount (x + r) u

/-- Sum of `occCount x` across a list of `SLLTerm`s. -/
def occCountList (x : Nat) : List SLLTerm → Nat
  | [] => 0
  | t :: ts => occCount x t + occCountList x ts
end

mutual
/-- Boolean check that all free variables of `t` are strictly below `bound`. -/
def closedAt (bound : Nat) : SLLTerm → Bool
  | .var y => decide (y < bound)
  | .unitVal => true
  | .letUnit t u => closedAt bound t && closedAt bound u
  | .lam u => closedAt (bound + 1) u
  | .app u v => closedAt bound u && closedAt bound v
  | .pair u v => closedAt bound u && closedAt bound v
  | .letPair t u => closedAt bound t && closedAt (bound + 2) u
  | .inl t => closedAt bound t
  | .inr t => closedAt bound t
  | .caseSum env t u₁ u₂ =>
      closedAtList bound env && closedAt bound t &&
        closedAt (env.length + 1) u₁ && closedAt (env.length + 1) u₂
  | .tLam u => closedAt bound u
  | .tApp u => closedAt bound u
  | .promote args v => closedAtList bound args && closedAt args.length v
  | .letBang r z u => closedAt bound z && closedAt (bound + r) u

/-- Boolean check that every term in a list satisfies `closedAt bound`. -/
def closedAtList (bound : Nat) : List SLLTerm → Bool
  | [] => true
  | t :: ts => closedAt bound t && closedAtList bound ts
end

/-- Lift a variable renaming `ρ : Nat → Nat` across `b` newly bound inner de Bruijn variables. -/
def liftRen (b : Nat) (ρ : Nat → Nat) (x : Nat) : Nat :=
  if x < b then x else b + ρ (x - b)

mutual
/-- Apply a variable renaming `ρ : Nat → Nat` to free variables of `t`. -/
def rename (ρ : Nat → Nat) : SLLTerm → SLLTerm
  | .var x => .var (ρ x)
  | .unitVal => .unitVal
  | .letUnit t u => .letUnit (rename ρ t) (rename ρ u)
  | .lam u => .lam (rename (liftRen 1 ρ) u)
  | .app u v => .app (rename ρ u) (rename ρ v)
  | .pair u v => .pair (rename ρ u) (rename ρ v)
  | .letPair t u => .letPair (rename ρ t) (rename (liftRen 2 ρ) u)
  | .inl t => .inl (rename ρ t)
  | .inr t => .inr (rename ρ t)
  | .caseSum env t u₁ u₂ => .caseSum (renameList ρ env) (rename ρ t) u₁ u₂
  | .tLam u => .tLam (rename ρ u)
  | .tApp u => .tApp (rename ρ u)
  | .promote args v => .promote (renameList ρ args) v
  | .letBang r z u => .letBang r (rename ρ z) (rename (liftRen r ρ) u)

/-- Map `rename ρ` across a list of `SLLTerm`s. -/
def renameList (ρ : Nat → Nat) : List SLLTerm → List SLLTerm
  | [] => []
  | t :: ts => rename ρ t :: renameList ρ ts
end

/-- Lift a parallel substitution `σ : Nat → SLLTerm` across `b` inner de Bruijn binders. -/
def liftSubst (b : Nat) (σ : Nat → SLLTerm) (x : Nat) : SLLTerm :=
  if x < b then .var x else rename (· + b) (σ (x - b))

mutual
/-- Apply a parallel substitution `σ : Nat → SLLTerm` to free variables of `t`. -/
def subst (σ : Nat → SLLTerm) : SLLTerm → SLLTerm
  | .var x => σ x
  | .unitVal => .unitVal
  | .letUnit t u => .letUnit (subst σ t) (subst σ u)
  | .lam u => .lam (subst (liftSubst 1 σ) u)
  | .app u v => .app (subst σ u) (subst σ v)
  | .pair u v => .pair (subst σ u) (subst σ v)
  | .letPair t u => .letPair (subst σ t) (subst (liftSubst 2 σ) u)
  | .inl t => .inl (subst σ t)
  | .inr t => .inr (subst σ t)
  | .caseSum env t u₁ u₂ => .caseSum (substList σ env) (subst σ t) u₁ u₂
  | .tLam u => .tLam (subst σ u)
  | .tApp u => .tApp (subst σ u)
  | .promote args v => .promote (substList σ args) v
  | .letBang r z u => .letBang r (subst σ z) (subst (liftSubst r σ) u)

/-- Map `subst σ` across a list of `SLLTerm`s. -/
def substList (σ : Nat → SLLTerm) : List SLLTerm → List SLLTerm
  | [] => []
  | t :: ts => subst σ t :: substList σ ts
end

/-- Single-binder substitution `u[v / 0]`, shifting free variables above `0` down by `1`. -/
def subst1 (v u : SLLTerm) : SLLTerm :=
  subst (fun x => match x with | 0 => v | n + 1 => .var n) u

/-- Two-binder substitution `u[v₁ / 0, v₂ / 1]`, shifting free variables `≥ 2` down by `2`. -/
def subst2 (v₁ v₂ u : SLLTerm) : SLLTerm :=
  subst (fun x => match x with | 0 => v₁ | 1 => v₂ | n + 2 => .var n) u

/-- Substitution map opening a sealed `caseSum` branch with payload `v` at `0` and
shared environment `env` at `1 .. env.length`. -/
def caseSubstMap (v : SLLTerm) (env : List SLLTerm) : Nat → SLLTerm
  | 0 => v
  | i + 1 => env[i]?.getD (.var 0)

/-- Open a sealed `caseSum` branch `u` with payload `v` and shared environment `env`. -/
def substCase (v : SLLTerm) (env : List SLLTerm) (u : SLLTerm) : SLLTerm :=
  subst (caseSubstMap v env) u

/-- Renaming map placing the `i`-th variable (`0 ≤ i < m`) of a promoted box body at its `j`-th
multiplexed slot `(m - 1 - i) * r + j`. -/
def bangCopyRen (r m j i : Nat) : Nat :=
  if i < m then (m - 1 - i) * r + j else i

/-- Parallel substitution map for `letBang r (promote args v) u` (where `m = args.length`),
sending `0 ≤ j < r` to the `j`-th renamed copy of `v` and shifting ambient variables `r + y`
to `m * r + y`. -/
def bangSubstMap (r m : Nat) (v : SLLTerm) (x : Nat) : SLLTerm :=
  if x < r then rename (bangCopyRen r m x) v
  else .var (m * r + (x - r))

/-- Wrap `m` nested `letBang r` binders around `coreBody` for the `m` promoted arguments
`args = [s_0, ..., s_{m-1}]`, shifting `s_d` across the `d` outer `letBang r` binders. -/
def wrapLetBangs (r : Nat) : Nat → List SLLTerm → SLLTerm → SLLTerm
  | _, [], coreBody => coreBody
  | depth, s :: rest, coreBody =>
      .letBang r (rename (· + depth * r) s) (wrapLetBangs r (depth + 1) rest coreBody)

/-- Contract an exponential redex `letBang r (promote args v) u`. -/
def reduceBang (r : Nat) (args : List SLLTerm) (v u : SLLTerm) : SLLTerm :=
  wrapLetBangs r 0 args (subst (bangSubstMap r args.length v) u)

/-- Simultaneous structural induction principle over `SLLTerm` and `List SLLTerm`. -/
theorem SLLTerm.inductWithList
    {P : SLLTerm → Prop} {Q : List SLLTerm → Prop}
    (hVar : ∀ x, P (.var x))
    (hUnit : P .unitVal)
    (hLetUnit : ∀ t u, P t → P u → P (.letUnit t u))
    (hLam : ∀ u, P u → P (.lam u))
    (hApp : ∀ u v, P u → P v → P (.app u v))
    (hPair : ∀ u v, P u → P v → P (.pair u v))
    (hLetPair : ∀ t u, P t → P u → P (.letPair t u))
    (hInl : ∀ t, P t → P (.inl t))
    (hInr : ∀ t, P t → P (.inr t))
    (hCase : ∀ env t u₁ u₂, Q env → P t → P u₁ → P u₂ → P (.caseSum env t u₁ u₂))
    (hTLam : ∀ u, P u → P (.tLam u))
    (hTApp : ∀ u, P u → P (.tApp u))
    (hProm : ∀ args v, Q args → P v → P (.promote args v))
    (hBang : ∀ r z u, P z → P u → P (.letBang r z u))
    (hNil : Q [])
    (hCons : ∀ t ts, P t → Q ts → Q (t :: ts)) :
    (∀ t, P t) ∧ (∀ ts, Q ts) := by
  refine ⟨?_, ?_⟩
  · intro t
    exact @SLLTerm.rec (fun t => P t) (fun ts => Q ts)
      hVar hUnit hLetUnit hLam hApp hPair hLetPair hInl hInr hCase hTLam hTApp hProm hBang
      hNil hCons t
  · intro ts
    exact @SLLTerm.rec_1 (fun t => P t) (fun ts => Q ts)
      hVar hUnit hLetUnit hLam hApp hPair hLetPair hInl hInr hCase hTLam hTApp hProm hBang
      hNil hCons ts

/-- Length preservation for `renameList`. -/
@[simp] theorem renameList_length (ρ : Nat → Nat) : ∀ ts : List SLLTerm,
    (renameList ρ ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg Nat.succ (renameList_length ρ ts)

/-- Length preservation for `substList`. -/
@[simp] theorem substList_length (σ : Nat → SLLTerm) : ∀ ts : List SLLTerm,
    (substList σ ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg Nat.succ (substList_length σ ts)

private theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

/-- Pointwise extensionality for `rename` and `renameList`. -/
theorem rename_congr :
    (∀ (t : SLLTerm) (ρ₁ ρ₂ : Nat → Nat), (∀ x, ρ₁ x = ρ₂ x) → rename ρ₁ t = rename ρ₂ t) ∧
    (∀ (ts : List SLLTerm) (ρ₁ ρ₂ : Nat → Nat),
      (∀ x, ρ₁ x = ρ₂ x) → renameList ρ₁ ts = renameList ρ₂ ts) := by
  have hLift (b : Nat) {ρ₁ ρ₂ : Nat → Nat} (h : ∀ x, ρ₁ x = ρ₂ x) (x : Nat) :
      liftRen b ρ₁ x = liftRen b ρ₂ x := by
    simp only [liftRen]
    split <;> simp [h]
  exact SLLTerm.inductWithList
    (fun x _ _ h => congrArg SLLTerm.var (h x))
    (fun _ _ _ => rfl)
    (fun _ _ iht ihu _ _ h => congrArg₂ SLLTerm.letUnit (iht _ _ h) (ihu _ _ h))
    (fun _ ihu _ _ h => congrArg SLLTerm.lam (ihu _ _ (hLift 1 h)))
    (fun _ _ ihu ihv _ _ h => congrArg₂ SLLTerm.app (ihu _ _ h) (ihv _ _ h))
    (fun _ _ ihu ihv _ _ h => congrArg₂ SLLTerm.pair (ihu _ _ h) (ihv _ _ h))
    (fun _ _ iht ihu _ _ h => congrArg₂ SLLTerm.letPair (iht _ _ h) (ihu _ _ (hLift 2 h)))
    (fun _ iht _ _ h => congrArg SLLTerm.inl (iht _ _ h))
    (fun _ iht _ _ h => congrArg SLLTerm.inr (iht _ _ h))
    (fun _ _ _ _ ihe iht _ _ _ _ h => by simp only [rename]; rw [ihe _ _ h, iht _ _ h])
    (fun _ ihu _ _ h => congrArg SLLTerm.tLam (ihu _ _ h))
    (fun _ ihu _ _ h => congrArg SLLTerm.tApp (ihu _ _ h))
    (fun _ _ iha _ _ _ h => by simp only [rename]; rw [iha _ _ h])
    (fun r _ _ ihz ihu _ _ h => congrArg₂ (SLLTerm.letBang r) (ihz _ _ h) (ihu _ _ (hLift r h)))
    (fun _ _ _ => rfl)
    (fun _ _ iht ihts _ _ h => congrArg₂ List.cons (iht _ _ h) (ihts _ _ h))

/-- Identity renaming leaves every `SLLTerm` unchanged. -/
theorem rename_id_all :
    (∀ t : SLLTerm, rename (fun x => x) t = t) ∧
    (∀ ts : List SLLTerm, renameList (fun x => x) ts = ts) := by
  have hLift (b x : Nat) : liftRen b (fun y => y) x = x := by
    simp only [liftRen]
    split <;> omega
  exact SLLTerm.inductWithList
    (fun _ => rfl) rfl
    (fun _ _ iht ihu => congrArg₂ SLLTerm.letUnit iht ihu)
    (fun u ihu => congrArg SLLTerm.lam ((rename_congr.1 u _ _ (hLift 1)).trans ihu))
    (fun _ _ ihu ihv => congrArg₂ SLLTerm.app ihu ihv)
    (fun _ _ ihu ihv => congrArg₂ SLLTerm.pair ihu ihv)
    (fun _ u iht ihu => congrArg₂ SLLTerm.letPair iht ((rename_congr.1 u _ _ (hLift 2)).trans ihu))
    (fun _ iht => congrArg SLLTerm.inl iht)
    (fun _ iht => congrArg SLLTerm.inr iht)
    (fun _ _ _ _ ihe iht _ _ => by simp only [rename]; rw [ihe, iht])
    (fun _ ihu => congrArg SLLTerm.tLam ihu)
    (fun _ ihu => congrArg SLLTerm.tApp ihu)
    (fun _ _ iha _ => by simp only [rename]; rw [iha])
    (fun r _ u ihz ihu => congrArg₂ (SLLTerm.letBang r) ihz ((rename_congr.1 u _ _ (hLift r)).trans ihu))
    rfl
    (fun _ _ iht ihts => congrArg₂ List.cons iht ihts)

/-- Composition of two variable renamings `rename ρ₂ (rename ρ₁ t) = rename (ρ₂ ∘ ρ₁) t`. -/
theorem rename_comp_all :
    (∀ (t : SLLTerm) (ρ₁ ρ₂ : Nat → Nat),
      rename ρ₂ (rename ρ₁ t) = rename (fun x => ρ₂ (ρ₁ x)) t) ∧
    (∀ (ts : List SLLTerm) (ρ₁ ρ₂ : Nat → Nat),
      renameList ρ₂ (renameList ρ₁ ts) = renameList (fun x => ρ₂ (ρ₁ x)) ts) := by
  have hLift (b : Nat) (ρ₁ ρ₂ : Nat → Nat) (x : Nat) :
      liftRen b ρ₂ (liftRen b ρ₁ x) = liftRen b (fun y => ρ₂ (ρ₁ y)) x := by
    simp only [liftRen]
    by_cases hx : x < b
    · simp [hx]
    · have hx2 : ¬ b + ρ₁ (x - b) < b := by omega
      have hsub : b + ρ₁ (x - b) - b = ρ₁ (x - b) := by omega
      simp [hx, hx2, hsub]
  exact SLLTerm.inductWithList
    (fun _ _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ iht ihu ρ₁ ρ₂ => congrArg₂ SLLTerm.letUnit (iht ρ₁ ρ₂) (ihu ρ₁ ρ₂))
    (fun u ihu ρ₁ ρ₂ => congrArg SLLTerm.lam
      ((ihu _ _).trans (rename_congr.1 u _ _ (hLift 1 ρ₁ ρ₂))))
    (fun _ _ ihu ihv ρ₁ ρ₂ => congrArg₂ SLLTerm.app (ihu ρ₁ ρ₂) (ihv ρ₁ ρ₂))
    (fun _ _ ihu ihv ρ₁ ρ₂ => congrArg₂ SLLTerm.pair (ihu ρ₁ ρ₂) (ihv ρ₁ ρ₂))
    (fun _ u iht ihu ρ₁ ρ₂ => congrArg₂ SLLTerm.letPair (iht ρ₁ ρ₂)
      ((ihu _ _).trans (rename_congr.1 u _ _ (hLift 2 ρ₁ ρ₂))))
    (fun _ iht ρ₁ ρ₂ => congrArg SLLTerm.inl (iht ρ₁ ρ₂))
    (fun _ iht ρ₁ ρ₂ => congrArg SLLTerm.inr (iht ρ₁ ρ₂))
    (fun _ _ _ _ ihe iht _ _ ρ₁ ρ₂ => by simp only [rename]; rw [ihe ρ₁ ρ₂, iht ρ₁ ρ₂])
    (fun _ ihu ρ₁ ρ₂ => congrArg SLLTerm.tLam (ihu ρ₁ ρ₂))
    (fun _ ihu ρ₁ ρ₂ => congrArg SLLTerm.tApp (ihu ρ₁ ρ₂))
    (fun _ _ iha _ ρ₁ ρ₂ => by simp only [rename]; rw [iha ρ₁ ρ₂])
    (fun r _ u ihz ihu ρ₁ ρ₂ => congrArg₂ (SLLTerm.letBang r) (ihz ρ₁ ρ₂)
      ((ihu _ _).trans (rename_congr.1 u _ _ (hLift r ρ₁ ρ₂))))
    (fun _ _ => rfl)
    (fun _ _ iht ihts ρ₁ ρ₂ => congrArg₂ List.cons (iht ρ₁ ρ₂) (ihts ρ₁ ρ₂))

/-- Pointwise extensionality for `subst` and `substList`. -/
theorem subst_congr :
    (∀ (t : SLLTerm) (σ₁ σ₂ : Nat → SLLTerm),
      (∀ x, σ₁ x = σ₂ x) → subst σ₁ t = subst σ₂ t) ∧
    (∀ (ts : List SLLTerm) (σ₁ σ₂ : Nat → SLLTerm),
      (∀ x, σ₁ x = σ₂ x) → substList σ₁ ts = substList σ₂ ts) := by
  have hLift (b : Nat) {σ₁ σ₂ : Nat → SLLTerm} (h : ∀ x, σ₁ x = σ₂ x) (x : Nat) :
      liftSubst b σ₁ x = liftSubst b σ₂ x := by
    simp only [liftSubst]
    split <;> simp [h]
  exact SLLTerm.inductWithList
    (fun x _ _ h => h x)
    (fun _ _ _ => rfl)
    (fun _ _ iht ihu _ _ h => congrArg₂ SLLTerm.letUnit (iht _ _ h) (ihu _ _ h))
    (fun _ ihu _ _ h => congrArg SLLTerm.lam (ihu _ _ (hLift 1 h)))
    (fun _ _ ihu ihv _ _ h => congrArg₂ SLLTerm.app (ihu _ _ h) (ihv _ _ h))
    (fun _ _ ihu ihv _ _ h => congrArg₂ SLLTerm.pair (ihu _ _ h) (ihv _ _ h))
    (fun _ _ iht ihu _ _ h => congrArg₂ SLLTerm.letPair (iht _ _ h) (ihu _ _ (hLift 2 h)))
    (fun _ iht _ _ h => congrArg SLLTerm.inl (iht _ _ h))
    (fun _ iht _ _ h => congrArg SLLTerm.inr (iht _ _ h))
    (fun _ _ _ _ ihe iht _ _ _ _ h => by simp only [subst]; rw [ihe _ _ h, iht _ _ h])
    (fun _ ihu _ _ h => congrArg SLLTerm.tLam (ihu _ _ h))
    (fun _ ihu _ _ h => congrArg SLLTerm.tApp (ihu _ _ h))
    (fun _ _ iha _ _ _ h => by simp only [subst]; rw [iha _ _ h])
    (fun r _ _ ihz ihu _ _ h => congrArg₂ (SLLTerm.letBang r) (ihz _ _ h) (ihu _ _ (hLift r h)))
    (fun _ _ _ => rfl)
    (fun _ _ iht ihts _ _ h => congrArg₂ List.cons (iht _ _ h) (ihts _ _ h))

/-- Agreement of `subst` on terms satisfying `closedAt bound`. -/
theorem subst_congr_below :
    (∀ (t : SLLTerm) (bound : Nat) (σ₁ σ₂ : Nat → SLLTerm),
      closedAt bound t = true → (∀ x < bound, σ₁ x = σ₂ x) → subst σ₁ t = subst σ₂ t) ∧
    (∀ (ts : List SLLTerm) (bound : Nat) (σ₁ σ₂ : Nat → SLLTerm),
      closedAtList bound ts = true → (∀ x < bound, σ₁ x = σ₂ x) →
        substList σ₁ ts = substList σ₂ ts) := by
  have hLift (b bound : Nat) {σ₁ σ₂ : Nat → SLLTerm}
      (h : ∀ x < bound, σ₁ x = σ₂ x) (x : Nat) (hx : x < bound + b) :
      liftSubst b σ₁ x = liftSubst b σ₂ x := by
    simp only [liftSubst]
    by_cases hlt : x < b
    · simp [hlt]
    · simp [hlt, h (x - b) (by omega)]
  exact SLLTerm.inductWithList
    (fun x bound _ _ hc h => by
      simp only [closedAt, decide_eq_true_eq] at hc
      exact h x hc)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ iht ihu bound _ _ hc h => by
      simp only [closedAt, Bool.and_eq_true] at hc
      exact congrArg₂ SLLTerm.letUnit (iht bound _ _ hc.1 h) (ihu bound _ _ hc.2 h))
    (fun _ ihu bound _ _ hc h =>
      congrArg SLLTerm.lam (ihu (bound + 1) _ _ hc (hLift 1 bound h)))
    (fun _ _ ihu ihv bound _ _ hc h => by
      simp only [closedAt, Bool.and_eq_true] at hc
      exact congrArg₂ SLLTerm.app (ihu bound _ _ hc.1 h) (ihv bound _ _ hc.2 h))
    (fun _ _ ihu ihv bound _ _ hc h => by
      simp only [closedAt, Bool.and_eq_true] at hc
      exact congrArg₂ SLLTerm.pair (ihu bound _ _ hc.1 h) (ihv bound _ _ hc.2 h))
    (fun _ _ iht ihu bound _ _ hc h => by
      simp only [closedAt, Bool.and_eq_true] at hc
      exact congrArg₂ SLLTerm.letPair (iht bound _ _ hc.1 h) (ihu (bound + 2) _ _ hc.2 (hLift 2 bound h)))
    (fun _ iht bound _ _ hc h => congrArg SLLTerm.inl (iht bound _ _ hc h))
    (fun _ iht bound _ _ hc h => congrArg SLLTerm.inr (iht bound _ _ hc h))
    (fun _ _ _ _ ihe iht _ _ bound _ _ hc h => by
      simp only [closedAt, Bool.and_eq_true] at hc
      simp only [subst]; rw [ihe bound _ _ hc.1.1.1 h, iht bound _ _ hc.1.1.2 h])
    (fun _ ihu bound _ _ hc h => congrArg SLLTerm.tLam (ihu bound _ _ hc h))
    (fun _ ihu bound _ _ hc h => congrArg SLLTerm.tApp (ihu bound _ _ hc h))
    (fun _ _ iha _ bound _ _ hc h => by
      simp only [closedAt, Bool.and_eq_true] at hc
      simp only [subst]; rw [iha bound _ _ hc.1 h])
    (fun r _ _ ihz ihu bound _ _ hc h => by
      simp only [closedAt, Bool.and_eq_true] at hc
      exact congrArg₂ (SLLTerm.letBang r) (ihz bound _ _ hc.1 h)
        (ihu (bound + r) _ _ hc.2 (hLift r bound h)))
    (fun _ _ _ _ _ => rfl)
    (fun _ _ iht ihts bound _ _ hc h => by
      simp only [closedAtList, Bool.and_eq_true] at hc
      exact congrArg₂ List.cons (iht bound _ _ hc.1 h) (ihts bound _ _ hc.2 h))

/-- Every variable renaming `rename ρ t` equals the parallel substitution `subst (.var ∘ ρ) t`. -/
theorem rename_eq_subst :
    (∀ (t : SLLTerm) (ρ : Nat → Nat), rename ρ t = subst (fun x => .var (ρ x)) t) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat),
      renameList ρ ts = substList (fun x => .var (ρ x)) ts) := by
  have hLift (b : Nat) (ρ : Nat → Nat) (x : Nat) :
      (fun y => SLLTerm.var (liftRen b ρ y)) x = liftSubst b (fun y => .var (ρ y)) x := by
    simp only [liftRen, liftSubst]
    by_cases hx : x < b
    · simp [hx]
    · simp [hx, rename, Nat.add_comm]
  exact SLLTerm.inductWithList
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ iht ihu ρ => congrArg₂ SLLTerm.letUnit (iht ρ) (ihu ρ))
    (fun u ihu ρ => congrArg SLLTerm.lam ((ihu _).trans (subst_congr.1 u _ _ (hLift 1 ρ))))
    (fun _ _ ihu ihv ρ => congrArg₂ SLLTerm.app (ihu ρ) (ihv ρ))
    (fun _ _ ihu ihv ρ => congrArg₂ SLLTerm.pair (ihu ρ) (ihv ρ))
    (fun _ u iht ihu ρ => congrArg₂ SLLTerm.letPair (iht ρ)
      ((ihu _).trans (subst_congr.1 u _ _ (hLift 2 ρ))))
    (fun _ iht ρ => congrArg SLLTerm.inl (iht ρ))
    (fun _ iht ρ => congrArg SLLTerm.inr (iht ρ))
    (fun _ _ _ _ ihe iht _ _ ρ => by simp only [rename, subst]; rw [ihe ρ, iht ρ])
    (fun _ ihu ρ => congrArg SLLTerm.tLam (ihu ρ))
    (fun _ ihu ρ => congrArg SLLTerm.tApp (ihu ρ))
    (fun _ _ iha _ ρ => by simp only [rename, subst]; rw [iha ρ])
    (fun r _ u ihz ihu ρ => congrArg₂ (SLLTerm.letBang r) (ihz ρ)
      ((ihu _).trans (subst_congr.1 u _ _ (hLift r ρ))))
    (fun _ => rfl)
    (fun _ _ iht ihts ρ => congrArg₂ List.cons (iht ρ) (ihts ρ))

/-- Pushing a parallel substitution `σ` after a variable renaming `ρ` (`subst σ (rename ρ t)`). -/
theorem subst_rename_all :
    (∀ (t : SLLTerm) (ρ : Nat → Nat) (σ : Nat → SLLTerm),
      subst σ (rename ρ t) = subst (fun x => σ (ρ x)) t) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat) (σ : Nat → SLLTerm),
      substList σ (renameList ρ ts) = substList (fun x => σ (ρ x)) ts) := by
  have hLift (b : Nat) (ρ : Nat → Nat) (σ : Nat → SLLTerm) (x : Nat) :
      liftSubst b σ (liftRen b ρ x) = liftSubst b (fun y => σ (ρ y)) x := by
    simp only [liftRen, liftSubst]
    by_cases hx : x < b
    · simp [hx]
    · have hx2 : ¬ b + ρ (x - b) < b := by omega
      have hsub : b + ρ (x - b) - b = ρ (x - b) := by omega
      simp [hx, hx2, hsub]
  exact SLLTerm.inductWithList
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ iht ihu ρ σ => congrArg₂ SLLTerm.letUnit (iht ρ σ) (ihu ρ σ))
    (fun u ihu ρ σ => congrArg SLLTerm.lam
      ((ihu _ _).trans (subst_congr.1 u _ _ (hLift 1 ρ σ))))
    (fun _ _ ihu ihv ρ σ => congrArg₂ SLLTerm.app (ihu ρ σ) (ihv ρ σ))
    (fun _ _ ihu ihv ρ σ => congrArg₂ SLLTerm.pair (ihu ρ σ) (ihv ρ σ))
    (fun _ u iht ihu ρ σ => congrArg₂ SLLTerm.letPair (iht ρ σ)
      ((ihu _ _).trans (subst_congr.1 u _ _ (hLift 2 ρ σ))))
    (fun _ iht ρ σ => congrArg SLLTerm.inl (iht ρ σ))
    (fun _ iht ρ σ => congrArg SLLTerm.inr (iht ρ σ))
    (fun _ _ _ _ ihe iht _ _ ρ σ => by simp only [rename, subst]; rw [ihe ρ σ, iht ρ σ])
    (fun _ ihu ρ σ => congrArg SLLTerm.tLam (ihu ρ σ))
    (fun _ ihu ρ σ => congrArg SLLTerm.tApp (ihu ρ σ))
    (fun _ _ iha _ ρ σ => by simp only [rename, subst]; rw [iha ρ σ])
    (fun r _ u ihz ihu ρ σ => congrArg₂ (SLLTerm.letBang r) (ihz ρ σ)
      ((ihu _ _).trans (subst_congr.1 u _ _ (hLift r ρ σ))))
    (fun _ _ => rfl)
    (fun _ _ iht ihts ρ σ => congrArg₂ List.cons (iht ρ σ) (ihts ρ σ))

/-- Pushing a variable renaming `ρ` after a parallel substitution `σ` (`rename ρ (subst σ t)`). -/
theorem rename_subst_all :
    (∀ (t : SLLTerm) (ρ : Nat → Nat) (σ : Nat → SLLTerm),
      rename ρ (subst σ t) = subst (fun x => rename ρ (σ x)) t) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat) (σ : Nat → SLLTerm),
      renameList ρ (substList σ ts) = substList (fun x => rename ρ (σ x)) ts) := by
  have hLift (b : Nat) (ρ : Nat → Nat) (σ : Nat → SLLTerm) (x : Nat) :
      rename (liftRen b ρ) (liftSubst b σ x) = liftSubst b (fun y => rename ρ (σ y)) x := by
    simp only [liftSubst]
    by_cases hx : x < b
    · simp [hx, rename, liftRen]
    · simp only [hx, ↓reduceIte]
      rw [rename_comp_all.1, rename_comp_all.1]
      apply rename_congr.1
      intro y
      simp only [liftRen]
      have hy : ¬ y + b < b := by omega
      have hy2 : ¬ b + y < b := by omega
      have hsub : y + b - b = y := by omega
      have hsub2 : b + y - b = y := by omega
      simp [hy, hy2, hsub, hsub2, Nat.add_comm]
  exact SLLTerm.inductWithList
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ iht ihu ρ σ => congrArg₂ SLLTerm.letUnit (iht ρ σ) (ihu ρ σ))
    (fun u ihu ρ σ => congrArg SLLTerm.lam
      ((ihu _ _).trans (subst_congr.1 u _ _ (hLift 1 ρ σ))))
    (fun _ _ ihu ihv ρ σ => congrArg₂ SLLTerm.app (ihu ρ σ) (ihv ρ σ))
    (fun _ _ ihu ihv ρ σ => congrArg₂ SLLTerm.pair (ihu ρ σ) (ihv ρ σ))
    (fun _ u iht ihu ρ σ => congrArg₂ SLLTerm.letPair (iht ρ σ)
      ((ihu _ _).trans (subst_congr.1 u _ _ (hLift 2 ρ σ))))
    (fun _ iht ρ σ => congrArg SLLTerm.inl (iht ρ σ))
    (fun _ iht ρ σ => congrArg SLLTerm.inr (iht ρ σ))
    (fun _ _ _ _ ihe iht _ _ ρ σ => by simp only [rename, subst]; rw [ihe ρ σ, iht ρ σ])
    (fun _ ihu ρ σ => congrArg SLLTerm.tLam (ihu ρ σ))
    (fun _ ihu ρ σ => congrArg SLLTerm.tApp (ihu ρ σ))
    (fun _ _ iha _ ρ σ => by simp only [rename, subst]; rw [iha ρ σ])
    (fun r _ u ihz ihu ρ σ => congrArg₂ (SLLTerm.letBang r) (ihz ρ σ)
      ((ihu _ _).trans (subst_congr.1 u _ _ (hLift r ρ σ))))
    (fun _ _ => rfl)
    (fun _ _ iht ihts ρ σ => congrArg₂ List.cons (iht ρ σ) (ihts ρ σ))

/-! ## Section 3: Option-Masked Linear Contexts and `SLL2` Typing (`HasType`) -/

/-- Option-masked de Bruijn linear context: `some A` at position `i` provides linear variable `i`
of type `A` (which must be consumed exactly once), while `none` marks an in-scope variable slot
owned by a disjoint subderivation. -/
abbrev LinCtx := List (Option SLLTy)

/--Shift all active types in a `LinCtx` up by `1` when entering a `forallTy` binder. -/
def ctxTyShift0 (Γ : LinCtx) : LinCtx :=
  Γ.map (Option.map tyShift0)

/-- Predicate asserting that a `LinCtx` contains zero active linear assumptions (`none` everywhere). -/
def AllNone : LinCtx → Prop
  | [] => True
  | none :: Γ => AllNone Γ
  | some _ :: _ => False

/-- Predicate asserting that `Γ` has `some A` at position `i` and `none` at every other position. -/
inductive IsSingletonCtx : LinCtx → Nat → SLLTy → Prop
  | head {Γ : LinCtx} {A : SLLTy} :
      AllNone Γ → IsSingletonCtx (some A :: Γ) 0 A
  | tail {Γ : LinCtx} {i : Nat} {A : SLLTy} :
      IsSingletonCtx Γ i A → IsSingletonCtx (none :: Γ) (i + 1) A

/-- Exact partition of a single `Option SLLTy` slot into left and right linear sub-slots
(no duplication, no dropping). -/
inductive EntrySplit : Option SLLTy → Option SLLTy → Option SLLTy → Prop
  | none : EntrySplit none none none
  | left (A : SLLTy) : EntrySplit (some A) none (some A)
  | right (A : SLLTy) : EntrySplit none (some A) (some A)

/-- Pointwise disjoint partition `Γ = Γ₁ ⋈ Γ₂` of an option-masked linear context. -/
inductive CtxSplit : LinCtx → LinCtx → LinCtx → Prop
  | nil : CtxSplit [] [] []
  | cons {o₁ o₂ o : Option SLLTy} {Γ₁ Γ₂ Γ : LinCtx} :
      EntrySplit o₁ o₂ o → CtxSplit Γ₁ Γ₂ Γ →
      CtxSplit (o₁ :: Γ₁) (o₂ :: Γ₂) (o :: Γ)

mutual
/-- Typing judgment `HasType Γ t A` for second-order Soft Linear Logic (`SLL2`). -/
inductive HasType : LinCtx → SLLTerm → SLLTy → Prop
  | var {Γ : LinCtx} {i : Nat} {A : SLLTy} :
      IsSingletonCtx Γ i A → HasType Γ (.var i) A
  | unitI {Γ : LinCtx} :
      AllNone Γ → HasType Γ .unitVal .one
  | unitE {Γ₁ Γ₂ Γ : LinCtx} {t u : SLLTerm} {C : SLLTy} :
      CtxSplit Γ₁ Γ₂ Γ → HasType Γ₁ t .one → HasType Γ₂ u C →
      HasType Γ (.letUnit t u) C
  | lolliI {Γ : LinCtx} {A B : SLLTy} {u : SLLTerm} :
      HasType (some A :: Γ) u B → HasType Γ (.lam u) (.lolli A B)
  | lolliE {Γ₁ Γ₂ Γ : LinCtx} {A B : SLLTy} {u v : SLLTerm} :
      CtxSplit Γ₁ Γ₂ Γ → HasType Γ₁ u (.lolli A B) → HasType Γ₂ v A →
      HasType Γ (.app u v) B
  | tensorI {Γ₁ Γ₂ Γ : LinCtx} {A B : SLLTy} {u v : SLLTerm} :
      CtxSplit Γ₁ Γ₂ Γ → HasType Γ₁ u A → HasType Γ₂ v B →
      HasType Γ (.pair u v) (.tensor A B)
  | tensorE {Γ₁ Γ₂ Γ : LinCtx} {A B C : SLLTy} {t u : SLLTerm} :
      CtxSplit Γ₁ Γ₂ Γ → HasType Γ₁ t (.tensor A B) →
      HasType (some A :: some B :: Γ₂) u C →
      HasType Γ (.letPair t u) C
  | oplusIL {Γ : LinCtx} {A B : SLLTy} {t : SLLTerm} :
      HasType Γ t A → HasType Γ (.inl t) (.oplus A B)
  | oplusIR {Γ : LinCtx} {A B : SLLTy} {t : SLLTerm} :
      HasType Γ t B → HasType Γ (.inr t) (.oplus A B)
  | oplusE {Γ₁ Γ₂ Γ : LinCtx} {As : List SLLTy} {A B C : SLLTy}
      {env : List SLLTerm} {t u₁ u₂ : SLLTerm} :
      CtxSplit Γ₁ Γ₂ Γ →
      HasType Γ₁ t (.oplus A B) →
      HasTypeList Γ₂ env As →
      HasType (some A :: As.map some) u₁ C →
      HasType (some B :: As.map some) u₂ C →
      HasType Γ (.caseSum env t u₁ u₂) C
  | forallI {Γ : LinCtx} {A : SLLTy} {u : SLLTerm} :
      HasType (ctxTyShift0 Γ) u A → HasType Γ (.tLam u) (.forallTy A)
  | forallE {Γ : LinCtx} {A : SLLTy} (S : SLLTy) {u : SLLTerm} :
      HasType Γ u (.forallTy A) → HasType Γ (.tApp u) (tySubst0 S A)
  | softProm {Γ : LinCtx} {As : List SLLTy} {B : SLLTy}
      {args : List SLLTerm} {v : SLLTerm} :
      HasTypeList Γ args (As.map .bang) →
      HasType (As.map some) v B →
      HasType Γ (.promote args v) (.bang B)
  | multiplex {Γ₁ Γ₂ Γ : LinCtx} {A C : SLLTy} (r : Nat) {z u : SLLTerm} :
      CtxSplit Γ₁ Γ₂ Γ →
      HasType Γ₁ z (.bang A) →
      HasType (List.replicate r (some A) ++ Γ₂) u C →
      HasType Γ (.letBang r z u) C

/-- Linearly partitioned list typing `HasTypeList Γ [t_0, ..., t_{m-1}] [A_0, ..., A_{m-1}]`. -/
inductive HasTypeList : LinCtx → List SLLTerm → List SLLTy → Prop
  | nil {Γ : LinCtx} :
      AllNone Γ → HasTypeList Γ [] []
  | cons {Γ₁ Γ₂ Γ : LinCtx} {t : SLLTerm} {ts : List SLLTerm} {A : SLLTy} {As : List SLLTy} :
      CtxSplit Γ₁ Γ₂ Γ →
      HasType Γ₁ t A →
      HasTypeList Γ₂ ts As →
      HasTypeList Γ (t :: ts) (A :: As)
end

/-- `List.replicate n none` satisfies `AllNone`. -/
theorem allNone_replicate (n : Nat) : AllNone (List.replicate n none) := by
  induction n with
  | zero => trivial
  | succ k ih => exact ih

/-- Appending two `AllNone` contexts preserves `AllNone`. -/
theorem allNone_append {Γ₁ Γ₂ : LinCtx} (h₁ : AllNone Γ₁) (h₂ : AllNone Γ₂) :
    AllNone (Γ₁ ++ Γ₂) := by
  induction Γ₁ with
  | nil => exact h₂
  | cons o Γ₁ ih =>
      cases o with
      | none => exact ih h₁
      | some _ => cases h₁

/-- Every context splits trivially with `List.replicate Γ.length none` on the left. -/
theorem ctxSplit_none_left : ∀ Γ : LinCtx, CtxSplit (List.replicate Γ.length none) Γ Γ
  | [] => .nil
  | none :: Γ => .cons .none (ctxSplit_none_left Γ)
  | some A :: Γ => .cons (.right A) (ctxSplit_none_left Γ)

/-- Every context splits trivially with `List.replicate Γ.length none` on the right. -/
theorem ctxSplit_none_right : ∀ Γ : LinCtx, CtxSplit Γ (List.replicate Γ.length none) Γ
  | [] => .nil
  | none :: Γ => .cons .none (ctxSplit_none_right Γ)
  | some A :: Γ => .cons (.left A) (ctxSplit_none_right Γ)

/-- Symmetry of `CtxSplit`. -/
theorem CtxSplit.symm {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ) : CtxSplit Γ₂ Γ₁ Γ := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.right A) ih
      | right A => exact .cons (.left A) ih

/-- Length equality across `CtxSplit`. -/
theorem CtxSplit.length_eq {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

/-- Splitting with an `AllNone` left context forces `Γ₂ = Γ`. -/
theorem CtxSplit.eq_of_allNone_left {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    (hn : AllNone Γ₁) : Γ₂ = Γ := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
      cases he with
      | none => exact congrArg (none :: ·) (ih hn)
      | left _ => cases hn
      | right A => exact congrArg (some A :: ·) (ih hn)

/-- Splitting with an `AllNone` right context forces `Γ₁ = Γ`. -/
theorem CtxSplit.eq_of_allNone_right {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    (hn : AllNone Γ₂) : Γ₁ = Γ :=
  h.symm.eq_of_allNone_left hn

/-- Combining two `AllNone` contexts via `CtxSplit` yields an `AllNone` context. -/
theorem CtxSplit.allNone {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    (h₁ : AllNone Γ₁) (h₂ : AllNone Γ₂) : AllNone Γ := by
  rw [← h.eq_of_allNone_left h₁]
  exact h₂

/-- Splitting an `AllNone` context yields two `AllNone` sub-contexts. -/
theorem CtxSplit.of_allNone {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ)
    (hn : AllNone Γ) : AllNone Γ₁ ∧ AllNone Γ₂ := by
  induction h with
  | nil => exact ⟨trivial, trivial⟩
  | cons he _ ih =>
      cases he with
      | none => exact ih hn
      | left _ => cases hn
      | right _ => cases hn

/-- Equal lengths of `ts` and `As` in `HasTypeList Γ ts As`. -/
theorem HasTypeList.length_eq {Γ : LinCtx} {ts : List SLLTerm} {As : List SLLTy}
    (h : HasTypeList Γ ts As) : ts.length = As.length := by
  cases h with
  | nil _ => rfl
  | cons _ _ hts => exact congrArg Nat.succ hts.length_eq

/-- Simultaneous structural induction principle over `HasType` and `HasTypeList`. -/
theorem HasType.inductWithList
    {P : ∀ Γ t A, HasType Γ t A → Prop}
    {Q : ∀ Γ ts As, HasTypeList Γ ts As → Prop}
    (hVar : ∀ {Γ i A} (hs : IsSingletonCtx Γ i A), P Γ (.var i) A (.var hs))
    (hUnitI : ∀ {Γ} (hn : AllNone Γ), P Γ .unitVal .one (.unitI hn))
    (hUnitE : ∀ {Γ₁ Γ₂ Γ t u C} (hsp : CtxSplit Γ₁ Γ₂ Γ) (ht : HasType Γ₁ t .one)
      (hu : HasType Γ₂ u C), P Γ₁ t .one ht → P Γ₂ u C hu →
      P Γ (.letUnit t u) C (.unitE hsp ht hu))
    (hLolliI : ∀ {Γ A B u} (hu : HasType (some A :: Γ) u B),
      P (some A :: Γ) u B hu → P Γ (.lam u) (.lolli A B) (.lolliI hu))
    (hLolliE : ∀ {Γ₁ Γ₂ Γ A B u v} (hsp : CtxSplit Γ₁ Γ₂ Γ) (hu : HasType Γ₁ u (.lolli A B))
      (hv : HasType Γ₂ v A), P Γ₁ u (.lolli A B) hu → P Γ₂ v A hv →
      P Γ (.app u v) B (.lolliE hsp hu hv))
    (hTensorI : ∀ {Γ₁ Γ₂ Γ A B u v} (hsp : CtxSplit Γ₁ Γ₂ Γ) (hu : HasType Γ₁ u A)
      (hv : HasType Γ₂ v B), P Γ₁ u A hu → P Γ₂ v B hv →
      P Γ (.pair u v) (.tensor A B) (.tensorI hsp hu hv))
    (hTensorE : ∀ {Γ₁ Γ₂ Γ A B C t u} (hsp : CtxSplit Γ₁ Γ₂ Γ) (ht : HasType Γ₁ t (.tensor A B))
      (hu : HasType (some A :: some B :: Γ₂) u C), P Γ₁ t (.tensor A B) ht →
      P (some A :: some B :: Γ₂) u C hu → P Γ (.letPair t u) C (.tensorE hsp ht hu))
    (hOplusIL : ∀ {Γ A B t} (ht : HasType Γ t A), P Γ t A ht →
      P Γ (.inl t) (.oplus A B) (.oplusIL ht))
    (hOplusIR : ∀ {Γ A B t} (ht : HasType Γ t B), P Γ t B ht →
      P Γ (.inr t) (.oplus A B) (.oplusIR ht))
    (hOplusE : ∀ {Γ₁ Γ₂ Γ : LinCtx} {As : List SLLTy} {A B C : SLLTy}
      {env : List SLLTerm} {t u₁ u₂ : SLLTerm} (hsp : CtxSplit Γ₁ Γ₂ Γ)
      (ht : HasType Γ₁ t (.oplus A B)) (henv : HasTypeList Γ₂ env As)
      (hu₁ : HasType (some A :: As.map some) u₁ C)
      (hu₂ : HasType (some B :: As.map some) u₂ C),
      P Γ₁ t (.oplus A B) ht → Q Γ₂ env As henv →
      P (some A :: As.map some) u₁ C hu₁ → P (some B :: As.map some) u₂ C hu₂ →
      P Γ (.caseSum env t u₁ u₂) C (.oplusE hsp ht henv hu₁ hu₂))
    (hForallI : ∀ {Γ A u} (hu : HasType (ctxTyShift0 Γ) u A),
      P (ctxTyShift0 Γ) u A hu → P Γ (.tLam u) (.forallTy A) (.forallI hu))
    (hForallE : ∀ {Γ A} (S : SLLTy) {u} (hu : HasType Γ u (.forallTy A)),
      P Γ u (.forallTy A) hu → P Γ (.tApp u) (tySubst0 S A) (.forallE S hu))
    (hProm : ∀ {Γ : LinCtx} {As : List SLLTy} {B : SLLTy} {args : List SLLTerm} {v : SLLTerm}
      (hargs : HasTypeList Γ args (As.map .bang))
      (hv : HasType (As.map some) v B),
      Q Γ args (As.map .bang) hargs → P (As.map some) v B hv →
      P Γ (.promote args v) (.bang B) (.softProm hargs hv))
    (hMux : ∀ {Γ₁ Γ₂ Γ A C} (r : Nat) {z u} (hsp : CtxSplit Γ₁ Γ₂ Γ)
      (hz : HasType Γ₁ z (.bang A)) (hu : HasType (List.replicate r (some A) ++ Γ₂) u C),
      P Γ₁ z (.bang A) hz → P (List.replicate r (some A) ++ Γ₂) u C hu →
      P Γ (.letBang r z u) C (.multiplex r hsp hz hu))
    (hNil : ∀ {Γ} (hn : AllNone Γ), Q Γ [] [] (.nil hn))
    (hCons : ∀ {Γ₁ Γ₂ Γ t ts A As} (hsp : CtxSplit Γ₁ Γ₂ Γ) (ht : HasType Γ₁ t A)
      (hts : HasTypeList Γ₂ ts As), P Γ₁ t A ht → Q Γ₂ ts As hts →
      Q Γ (t :: ts) (A :: As) (.cons hsp ht hts)) :
    (∀ {Γ t A} (h : HasType Γ t A), P Γ t A h) ∧
    (∀ {Γ ts As} (h : HasTypeList Γ ts As), Q Γ ts As h) := by
  refine ⟨?_, ?_⟩
  · intro Γ t A h
    exact @HasType.rec P Q hVar hUnitI hUnitE hLolliI hLolliE hTensorI hTensorE
      hOplusIL hOplusIR hOplusE hForallI hForallE hProm hMux hNil hCons Γ t A h
  · intro Γ ts As h
    exact @HasTypeList.rec P Q hVar hUnitI hUnitE hLolliI hLolliE hTensorI hTensorE
      hOplusIL hOplusIR hOplusE hForallI hForallE hProm hMux hNil hCons Γ ts As h

/-- Slot-usage weight (`1` for `some _`, `0` for `none`) of entry `x` in `Γ`. -/
def ctxSlotWeight (Γ : LinCtx) (x : Nat) : Nat :=
  match Γ[x]? with
  | some (some _) => 1
  | _ => 0

/-- `CtxSplit` partitions `ctxSlotWeight` additively at every variable index `x`. -/
theorem CtxSplit.slotWeight_add {Γ₁ Γ₂ Γ : LinCtx} (h : CtxSplit Γ₁ Γ₂ Γ) :
    ∀ x : Nat, ctxSlotWeight Γ₁ x + ctxSlotWeight Γ₂ x = ctxSlotWeight Γ x := by
  induction h with
  | nil => intro x; simp [ctxSlotWeight]
  | cons he _ ih =>
      intro x
      cases x with
      | zero =>
          cases he <;> rfl
      | succ y =>
          exact ih y

/-- `AllNone Γ` implies `ctxSlotWeight Γ x = 0` for all `x`. -/
theorem AllNone.slotWeight_zero {Γ : LinCtx} (h : AllNone Γ) :
    ∀ x : Nat, ctxSlotWeight Γ x = 0 := by
  induction Γ with
  | nil => intro _; rfl
  | cons o Γ ih =>
      intro x
      cases o with
      | none =>
          cases x with
          | zero => rfl
          | succ y => exact ih h y
      | some _ => cases h

/-- `IsSingletonCtx Γ i A` has slot weight `1` at `i` and `0` everywhere else. -/
theorem IsSingletonCtx.slotWeight_eq {Γ : LinCtx} {i : Nat} {A : SLLTy}
    (h : IsSingletonCtx Γ i A) (x : Nat) :
    ctxSlotWeight Γ x = (if x == i then 1 else 0) := by
  induction h generalizing x with
  | head hn =>
      cases x with
      | zero => rfl
      | succ y => exact hn.slotWeight_zero y
  | tail _ ih =>
      cases x with
      | zero => rfl
      | succ y =>
          simpa [ctxSlotWeight] using ih y

private theorem replicate_append_getElem (r x : Nat) (A : SLLTy) (Γ₂ : LinCtx) :
    (List.replicate r (some A) ++ Γ₂)[x + r]? = Γ₂[x]? := by
  induction r with
  | zero => simp
  | succ k ihk =>
      rw [List.replicate_succ, List.cons_append, show x + (k + 1) = (x + k) + 1 by omega]
      exact ihk

/-- Every well-typed `SLL2` term uses each free variable `x` **exact** `ctxSlotWeight Γ x` times
(`1` time if `Γ[x]? = some (some A)` and `0` times otherwise), and satisfies `closedAt Γ.length`. -/
theorem hasType_occCount_and_closed :
    (∀ {Γ t A}, HasType Γ t A →
      (∀ x, occCount x t = ctxSlotWeight Γ x) ∧ closedAt Γ.length t = true) ∧
    (∀ {Γ ts As}, HasTypeList Γ ts As →
      (∀ x, occCountList x ts = ctxSlotWeight Γ x) ∧ closedAtList Γ.length ts = true) := by
  apply HasType.inductWithList
  · intro Γ i A hs
    refine ⟨fun x => ?_, ?_⟩
    · simp [occCount, hs.slotWeight_eq x]
    · simp only [closedAt, decide_eq_true_eq]
      induction hs with
      | head _ => exact Nat.zero_lt_succ _
      | tail _ ih => exact Nat.succ_lt_succ ih
  · intro Γ hn
    exact ⟨fun x => (hn.slotWeight_zero x).symm, rfl⟩
  · intro Γ₁ Γ₂ Γ t u C hsp _ _ iht ihu
    have hlen := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · simp only [occCount, iht.1 x, ihu.1 x, hsp.slotWeight_add x]
    · simp [closedAt, hlen.1 ▸ iht.2, hlen.2 ▸ ihu.2]
  · intro Γ A B u _ ihu
    refine ⟨fun x => ?_, ?_⟩
    · simpa [occCount, ctxSlotWeight] using ihu.1 (x + 1)
    · simpa [closedAt] using ihu.2
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv
    have hlen := hsp.length_eq
    refine ⟨fun x => by simp [occCount, ihu.1 x, ihv.1 x, hsp.slotWeight_add x], ?_⟩
    · simp [closedAt, hlen.1 ▸ ihu.2, hlen.2 ▸ ihv.2]
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv
    have hlen := hsp.length_eq
    refine ⟨fun x => by simp [occCount, ihu.1 x, ihv.1 x, hsp.slotWeight_add x], ?_⟩
    · simp [closedAt, hlen.1 ▸ ihu.2, hlen.2 ▸ ihv.2]
  · intro Γ₁ Γ₂ Γ A B C t u hsp _ _ iht ihu
    have hlen := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have hu := ihu.1 (x + 2)
      simp only [ctxSlotWeight] at hu
      simp [occCount, iht.1 x, hu, ← hsp.slotWeight_add x]
      rfl
    · have hu2 : closedAt (Γ₂.length + 2) u = true := ihu.2
      simp [closedAt, hlen.1 ▸ iht.2, hlen.2 ▸ hu2]
  · intro Γ A B t _ iht
    exact ⟨fun x => iht.1 x, iht.2⟩
  · intro Γ A B t _ iht
    exact ⟨fun x => iht.1 x, iht.2⟩
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ hsp _ henv _ _ iht ihenv ihu₁ ihu₂
    have hlen := hsp.length_eq
    have henvLen : env.length = As.length := henv.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · rw [occCount, ihenv.1 x, iht.1 x, Nat.add_comm, hsp.slotWeight_add x]
    · have hc1 : closedAt (env.length + 1) u₁ = true := by
        simpa [henvLen] using ihu₁.2
      have hc2 : closedAt (env.length + 1) u₂ = true := by
        simpa [henvLen] using ihu₂.2
      simp [closedAt, hlen.2 ▸ ihenv.2, hlen.1 ▸ iht.2, hc1, hc2]
  · intro Γ A u _ ihu
    refine ⟨fun x => ?_, ?_⟩
    · rw [occCount, ihu.1 x]
      simp only [ctxSlotWeight, ctxTyShift0, List.getElem?_map]
      cases Γ[x]? with
      | none => rfl
      | some o => cases o <;> rfl
    · simpa [closedAt, ctxTyShift0] using ihu.2
  · intro Γ A S u _ ihu
    exact ⟨fun x => ihu.1 x, ihu.2⟩
  · intro Γ As B args v hargs _ ihargs ihv
    have hlen : args.length = As.length := by
      simpa using hargs.length_eq
    refine ⟨fun x => ihargs.1 x, ?_⟩
    · have hv : closedAt args.length v = true := by simpa [hlen] using ihv.2
      simp [closedAt, ihargs.2, hv]
  · intro Γ₁ Γ₂ Γ A C r z u hsp _ _ ihz ihu
    have hlen := hsp.length_eq
    refine ⟨fun x => ?_, ?_⟩
    · have hu := ihu.1 (x + r)
      have hslot : ctxSlotWeight (List.replicate r (some A) ++ Γ₂) (x + r) = ctxSlotWeight Γ₂ x := by
        simp [ctxSlotWeight, replicate_append_getElem]
      rw [occCount, ihz.1 x, hu, hslot, hsp.slotWeight_add x]
    · have hu2 : closedAt (Γ₂.length + r) u = true := by
        simpa [Nat.add_comm] using ihu.2
      simp [closedAt, hlen.1 ▸ ihz.2, hlen.2 ▸ hu2]
  · intro Γ hn
    exact ⟨fun x => (hn.slotWeight_zero x).symm, rfl⟩
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts
    have hlen := hsp.length_eq
    refine ⟨fun x => by simp [occCountList, iht.1 x, ihts.1 x, hsp.slotWeight_add x], ?_⟩
    · simp [closedAtList, hlen.1 ▸ iht.2, hlen.2 ▸ ihts.2]

/-- Every free variable in ANY well-typed `SLL2` term occurs **at most once** (`occCount x t ≤ 1`). -/
theorem hasType_occCount_le_one {Γ : LinCtx} {t : SLLTerm} {A : SLLTy}
    (ht : HasType Γ t A) (x : Nat) : occCount x t ≤ 1 := by
  rw [(hasType_occCount_and_closed.1 ht).1 x]
  unfold ctxSlotWeight
  cases Γ[x]? with
  | none => exact Nat.zero_le 1
  | some o =>
      cases o with
      | none => exact Nat.zero_le 1
      | some _ => exact Nat.le_refl 1

/-! ## Section 4: Cut-Elimination (`SLLStep`), Parallel Substitution Typing, and Subject Reduction -/

mutual
/-- One-step cut-elimination / soft β-reduction `SLLStep t t'` for `SLL2` proof terms.
All redex contractions carry decidable soft-linearity guards that hold automatically on
every well-typed `SLL2` term (`hasType_occCount_and_closed`), ensuring unconditional strong
normalization even on untyped soft-linear reduction sequences. -/
inductive SLLStep : SLLTerm → SLLTerm → Prop
  | betaUnit {u : SLLTerm} :
      SLLStep (.letUnit .unitVal u) u
  | betaLam {u v : SLLTerm} :
      occCount 0 u ≤ 1 →
      SLLStep (.app (.lam u) v) (subst1 v u)
  | betaPair {v₁ v₂ u : SLLTerm} :
      occCount 0 u ≤ 1 → occCount 1 u ≤ 1 →
      SLLStep (.letPair (.pair v₁ v₂) u) (subst2 v₁ v₂ u)
  | betaInl {env : List SLLTerm} {v u₁ u₂ : SLLTerm} :
      occCount 0 u₁ ≤ 1 →
      (∀ i < env.length, occCount (i + 1) u₁ ≤ 1) →
      closedAt (env.length + 1) u₁ = true →
      SLLStep (.caseSum env (.inl v) u₁ u₂) (substCase v env u₁)
  | betaInr {env : List SLLTerm} {v u₁ u₂ : SLLTerm} :
      occCount 0 u₂ ≤ 1 →
      (∀ i < env.length, occCount (i + 1) u₂ ≤ 1) →
      closedAt (env.length + 1) u₂ = true →
      SLLStep (.caseSum env (.inr v) u₁ u₂) (substCase v env u₂)
  | betaTy {u : SLLTerm} :
      SLLStep (.tApp (.tLam u)) u
  | betaBang {r : Nat} {args : List SLLTerm} {v u : SLLTerm} :
      (∀ j < r, occCount j u ≤ 1) →
      closedAt args.length v = true →
      SLLStep (.letBang r (.promote args v) u) (reduceBang r args v u)
  | commBangApp {r : Nat} {z u v : SLLTerm} :
      SLLStep (.app (.letBang r z u) v) (.letBang r z (.app u (rename (· + r) v)))
  | commBangPair {r : Nat} {z u w : SLLTerm} :
      SLLStep (.letPair (.letBang r z u) w)
        (.letBang r z (.letPair u (rename (liftRen 2 (· + r)) w)))
  | stepLetUnitL {t t' u : SLLTerm} :
      SLLStep t t' → SLLStep (.letUnit t u) (.letUnit t' u)
  | stepLetUnitR {t u u' : SLLTerm} :
      SLLStep u u' → SLLStep (.letUnit t u) (.letUnit t u')
  | stepLam {u u' : SLLTerm} :
      SLLStep u u' → SLLStep (.lam u) (.lam u')
  | stepAppL {u u' v : SLLTerm} :
      SLLStep u u' → SLLStep (.app u v) (.app u' v)
  | stepAppR {u v v' : SLLTerm} :
      SLLStep v v' → SLLStep (.app u v) (.app u v')
  | stepPairL {u u' v : SLLTerm} :
      SLLStep u u' → SLLStep (.pair u v) (.pair u' v)
  | stepPairR {u v v' : SLLTerm} :
      SLLStep v v' → SLLStep (.pair u v) (.pair u v')
  | stepLetPairL {t t' u : SLLTerm} :
      SLLStep t t' → SLLStep (.letPair t u) (.letPair t' u)
  | stepLetPairR {t u u' : SLLTerm} :
      SLLStep u u' → SLLStep (.letPair t u) (.letPair t u')
  | stepInl {t t' : SLLTerm} :
      SLLStep t t' → SLLStep (.inl t) (.inl t')
  | stepInr {t t' : SLLTerm} :
      SLLStep t t' → SLLStep (.inr t) (.inr t')
  | stepCaseEnv {env env' : List SLLTerm} {t u₁ u₂ : SLLTerm} :
      SLLStepList env env' → SLLStep (.caseSum env t u₁ u₂) (.caseSum env' t u₁ u₂)
  | stepCaseScrut {env : List SLLTerm} {t t' u₁ u₂ : SLLTerm} :
      SLLStep t t' → SLLStep (.caseSum env t u₁ u₂) (.caseSum env t' u₁ u₂)
  | stepCaseL {env : List SLLTerm} {t u₁ u₁' u₂ : SLLTerm} :
      SLLStep u₁ u₁' → SLLStep (.caseSum env t u₁ u₂) (.caseSum env t u₁' u₂)
  | stepCaseR {env : List SLLTerm} {t u₁ u₂ u₂' : SLLTerm} :
      SLLStep u₂ u₂' → SLLStep (.caseSum env t u₁ u₂) (.caseSum env t u₁ u₂')
  | stepTLam {u u' : SLLTerm} :
      SLLStep u u' → SLLStep (.tLam u) (.tLam u')
  | stepTApp {u u' : SLLTerm} :
      SLLStep u u' → SLLStep (.tApp u) (.tApp u')
  | stepPromoteArgs {args args' : List SLLTerm} {v : SLLTerm} :
      SLLStepList args args' → SLLStep (.promote args v) (.promote args' v)
  | stepPromoteBody {args : List SLLTerm} {v v' : SLLTerm} :
      SLLStep v v' → SLLStep (.promote args v) (.promote args v')
  | stepBangScrut {r : Nat} {z z' u : SLLTerm} :
      SLLStep z z' → SLLStep (.letBang r z u) (.letBang r z' u)
  | stepBangBody {r : Nat} {z u u' : SLLTerm} :
      SLLStep u u' → SLLStep (.letBang r z u) (.letBang r z u')

/-- Single-element reduction `SLLStepList ts ts'` inside a list of `SLLTerm`s. -/
inductive SLLStepList : List SLLTerm → List SLLTerm → Prop
  | head {t t' : SLLTerm} {ts : List SLLTerm} :
      SLLStep t t' → SLLStepList (t :: ts) (t' :: ts)
  | tail {t : SLLTerm} {ts ts' : List SLLTerm} :
      SLLStepList ts ts' → SLLStepList (t :: ts) (t :: ts')
end

/-- Step-counted multi-step `SLL2` reduction `SLLSteps t n t'`. -/
inductive SLLSteps : SLLTerm → Nat → SLLTerm → Prop
  | refl (t : SLLTerm) : SLLSteps t 0 t
  | step {t₁ t₂ t₃ : SLLTerm} {n : Nat} :
      SLLStep t₁ t₂ → SLLSteps t₂ n t₃ → SLLSteps t₁ (n + 1) t₃

/-- Predicate asserting that `t` has no outgoing `SLLStep` reduction. -/
def IsNormal (t : SLLTerm) : Prop :=
  ∀ t', ¬ SLLStep t t'

/-- Length invariance under `SLLStepList`. -/
theorem SLLStepList.length_eq {ts ts' : List SLLTerm} (h : SLLStepList ts ts') :
    ts'.length = ts.length := by
  cases h with
  | head _ => rfl
  | tail htl => exact congrArg Nat.succ htl.length_eq

/-- Simultaneous induction principle over `SLLStep` and `SLLStepList`. -/
theorem SLLStep.inductWithList
    {P : ∀ t t', SLLStep t t' → Prop}
    {Q : ∀ ts ts', SLLStepList ts ts' → Prop}
    (hBetaUnit : ∀ {u}, P (.letUnit .unitVal u) u .betaUnit)
    (hBetaLam : ∀ {u v} (h0 : occCount 0 u ≤ 1),
      P (.app (.lam u) v) (subst1 v u) (.betaLam h0))
    (hBetaPair : ∀ {v₁ v₂ u} (h0 : occCount 0 u ≤ 1) (h1 : occCount 1 u ≤ 1),
      P (.letPair (.pair v₁ v₂) u) (subst2 v₁ v₂ u) (.betaPair h0 h1))
    (hBetaInl : ∀ {env : List SLLTerm} {v u₁ u₂} (h0 : occCount 0 u₁ ≤ 1)
      (he : ∀ i < env.length, occCount (i + 1) u₁ ≤ 1)
      (hc : closedAt (env.length + 1) u₁ = true),
      P (.caseSum env (.inl v) u₁ u₂) (substCase v env u₁) (.betaInl h0 he hc))
    (hBetaInr : ∀ {env : List SLLTerm} {v u₁ u₂} (h0 : occCount 0 u₂ ≤ 1)
      (he : ∀ i < env.length, occCount (i + 1) u₂ ≤ 1)
      (hc : closedAt (env.length + 1) u₂ = true),
      P (.caseSum env (.inr v) u₁ u₂) (substCase v env u₂) (.betaInr h0 he hc))
    (hBetaTy : ∀ {u}, P (.tApp (.tLam u)) u .betaTy)
    (hBetaBang : ∀ {r : Nat} {args : List SLLTerm} {v u}
      (hr : ∀ j < r, occCount j u ≤ 1) (hc : closedAt args.length v = true),
      P (.letBang r (.promote args v) u) (reduceBang r args v u) (.betaBang hr hc))
    (hCommBangApp : ∀ {r : Nat} {z u v},
      P (.app (.letBang r z u) v) (.letBang r z (.app u (rename (· + r) v))) .commBangApp)
    (hCommBangPair : ∀ {r : Nat} {z u w},
      P (.letPair (.letBang r z u) w)
        (.letBang r z (.letPair u (rename (liftRen 2 (· + r)) w))) .commBangPair)
    (hLetUnitL : ∀ {t t' u} (hs : SLLStep t t'), P t t' hs →
      P (.letUnit t u) (.letUnit t' u) (.stepLetUnitL hs))
    (hLetUnitR : ∀ {t u u'} (hs : SLLStep u u'), P u u' hs →
      P (.letUnit t u) (.letUnit t u') (.stepLetUnitR hs))
    (hLam : ∀ {u u'} (hs : SLLStep u u'), P u u' hs → P (.lam u) (.lam u') (.stepLam hs))
    (hAppL : ∀ {u u' v} (hs : SLLStep u u'), P u u' hs →
      P (.app u v) (.app u' v) (.stepAppL hs))
    (hAppR : ∀ {u v v'} (hs : SLLStep v v'), P v v' hs →
      P (.app u v) (.app u v') (.stepAppR hs))
    (hPairL : ∀ {u u' v} (hs : SLLStep u u'), P u u' hs →
      P (.pair u v) (.pair u' v) (.stepPairL hs))
    (hPairR : ∀ {u v v'} (hs : SLLStep v v'), P v v' hs →
      P (.pair u v) (.pair u v') (.stepPairR hs))
    (hLetPairL : ∀ {t t' u} (hs : SLLStep t t'), P t t' hs →
      P (.letPair t u) (.letPair t' u) (.stepLetPairL hs))
    (hLetPairR : ∀ {t u u'} (hs : SLLStep u u'), P u u' hs →
      P (.letPair t u) (.letPair t u') (.stepLetPairR hs))
    (hInl : ∀ {t t'} (hs : SLLStep t t'), P t t' hs → P (.inl t) (.inl t') (.stepInl hs))
    (hInr : ∀ {t t'} (hs : SLLStep t t'), P t t' hs → P (.inr t) (.inr t') (.stepInr hs))
    (hCaseEnv : ∀ {env env' : List SLLTerm} {t u₁ u₂} (hs : SLLStepList env env'),
      Q env env' hs → P (.caseSum env t u₁ u₂) (.caseSum env' t u₁ u₂) (.stepCaseEnv hs))
    (hCaseScrut : ∀ {env : List SLLTerm} {t t' u₁ u₂} (hs : SLLStep t t'),
      P t t' hs → P (.caseSum env t u₁ u₂) (.caseSum env t' u₁ u₂) (.stepCaseScrut hs))
    (hCaseL : ∀ {env : List SLLTerm} {t u₁ u₁' u₂} (hs : SLLStep u₁ u₁'),
      P u₁ u₁' hs → P (.caseSum env t u₁ u₂) (.caseSum env t u₁' u₂) (.stepCaseL hs))
    (hCaseR : ∀ {env : List SLLTerm} {t u₁ u₂ u₂'} (hs : SLLStep u₂ u₂'),
      P u₂ u₂' hs → P (.caseSum env t u₁ u₂) (.caseSum env t u₁ u₂') (.stepCaseR hs))
    (hTLam : ∀ {u u'} (hs : SLLStep u u'), P u u' hs → P (.tLam u) (.tLam u') (.stepTLam hs))
    (hTApp : ∀ {u u'} (hs : SLLStep u u'), P u u' hs → P (.tApp u) (.tApp u') (.stepTApp hs))
    (hPromArgs : ∀ {args args' : List SLLTerm} {v} (hs : SLLStepList args args'),
      Q args args' hs → P (.promote args v) (.promote args' v) (.stepPromoteArgs hs))
    (hPromBody : ∀ {args : List SLLTerm} {v v'} (hs : SLLStep v v'),
      P v v' hs → P (.promote args v) (.promote args v') (.stepPromoteBody hs))
    (hBangScrut : ∀ {r : Nat} {z z' u} (hs : SLLStep z z'),
      P z z' hs → P (.letBang r z u) (.letBang r z' u) (.stepBangScrut hs))
    (hBangBody : ∀ {r : Nat} {z u u'} (hs : SLLStep u u'),
      P u u' hs → P (.letBang r z u) (.letBang r z u') (.stepBangBody hs))
    (hHead : ∀ {t t' : SLLTerm} {ts : List SLLTerm} (hs : SLLStep t t'),
      P t t' hs → Q (t :: ts) (t' :: ts) (.head hs))
    (hTail : ∀ {t : SLLTerm} {ts ts' : List SLLTerm} (hs : SLLStepList ts ts'),
      Q ts ts' hs → Q (t :: ts) (t :: ts') (.tail hs)) :
    (∀ {t t'} (h : SLLStep t t'), P t t' h) ∧
    (∀ {ts ts'} (h : SLLStepList ts ts'), Q ts ts' h) := by
  refine ⟨?_, ?_⟩
  · intro t t' h
    exact @SLLStep.rec P Q hBetaUnit hBetaLam hBetaPair hBetaInl hBetaInr hBetaTy hBetaBang
      hCommBangApp hCommBangPair
      hLetUnitL hLetUnitR hLam hAppL hAppR hPairL hPairR hLetPairL hLetPairR hInl hInr
      hCaseEnv hCaseScrut hCaseL hCaseR hTLam hTApp hPromArgs hPromBody hBangScrut hBangBody
      hHead hTail t t' h
  · intro ts ts' h
    exact @SLLStepList.rec P Q hBetaUnit hBetaLam hBetaPair hBetaInl hBetaInr hBetaTy hBetaBang
      hCommBangApp hCommBangPair
      hLetUnitL hLetUnitR hLam hAppL hAppR hPairL hPairR hLetPairL hLetPairR hInl hInr
      hCaseEnv hCaseScrut hCaseL hCaseR hTLam hTApp hPromArgs hPromBody hBangScrut hBangBody
      hHead hTail ts ts' h

/-- Apply a type-level map `f : SLLTy → SLLTy` across all active entries of a `LinCtx`. -/
def mapCtx (f : SLLTy → SLLTy) (Γ : LinCtx) : LinCtx :=
  Γ.map (Option.map f)

private theorem allNone_mapCtx (f : SLLTy → SLLTy) {Γ : LinCtx} (h : AllNone Γ) :
    AllNone (mapCtx f Γ) := by
  induction Γ with
  | nil => trivial
  | cons o Γ ih =>
      cases o with
      | none => exact ih h
      | some _ => cases h

private theorem singleton_mapCtx (f : SLLTy → SLLTy) {Γ : LinCtx} {i : Nat} {A : SLLTy}
    (h : IsSingletonCtx Γ i A) : IsSingletonCtx (mapCtx f Γ) i (f A) := by
  induction h with
  | head hn => exact .head (allNone_mapCtx f hn)
  | tail _ ih => exact .tail ih

private theorem ctxSplit_mapCtx (f : SLLTy → SLLTy) {Γ₁ Γ₂ Γ : LinCtx}
    (h : CtxSplit Γ₁ Γ₂ Γ) : CtxSplit (mapCtx f Γ₁) (mapCtx f Γ₂) (mapCtx f Γ) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      cases he with
      | none => exact .cons .none ih
      | left A => exact .cons (.left (f A)) ih
      | right A => exact .cons (.right (f A)) ih

private theorem mapCtx_replicate_append (f : SLLTy → SLLTy) (r : Nat) (A : SLLTy) (Γ : LinCtx) :
    mapCtx f (List.replicate r (some A) ++ Γ) =
      List.replicate r (some (f A)) ++ mapCtx f Γ := by
  induction r with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, mapCtx, List.map_cons, Option.map_some]
      exact congrArg (some (f A) :: ·) ih

private theorem mapCtx_map_some (f : SLLTy → SLLTy) (As : List SLLTy) :
    mapCtx f (As.map some) = (As.map f).map some := by
  induction As with
  | nil => rfl
  | cons A As ih => exact congrArg (some (f A) :: ·) ih

/-- Type-variable shifting preserves `HasType` and `HasTypeList`. -/
theorem HasType.tyShift_all :
    (∀ {Γ t A}, HasType Γ t A → ∀ d c,
      HasType (mapCtx (tyShift d c) Γ) t (tyShift d c A)) ∧
    (∀ {Γ ts As}, HasTypeList Γ ts As → ∀ d c,
      HasTypeList (mapCtx (tyShift d c) Γ) ts (As.map (tyShift d c))) := by
  apply HasType.inductWithList
  · intro Γ i A hs d c; exact .var (singleton_mapCtx _ hs)
  · intro Γ hn d c; exact .unitI (allNone_mapCtx _ hn)
  · intro Γ₁ Γ₂ Γ t u C hsp _ _ iht ihu d c
    exact .unitE (ctxSplit_mapCtx _ hsp) (iht d c) (ihu d c)
  · intro Γ A B u _ ihu d c; exact .lolliI (ihu d c)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv d c
    exact .lolliE (ctxSplit_mapCtx _ hsp) (ihu d c) (ihv d c)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv d c
    exact .tensorI (ctxSplit_mapCtx _ hsp) (ihu d c) (ihv d c)
  · intro Γ₁ Γ₂ Γ A B C t u hsp _ _ iht ihu d c
    exact .tensorE (ctxSplit_mapCtx _ hsp) (iht d c) (ihu d c)
  · intro Γ A B t _ iht d c; exact .oplusIL (iht d c)
  · intro Γ A B t _ iht d c; exact .oplusIR (iht d c)
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ hsp _ _ _ _ iht ihenv ihu₁ ihu₂ d c
    refine .oplusE (ctxSplit_mapCtx _ hsp) (iht d c) (ihenv d c) ?_ ?_
    · simpa only [mapCtx, List.map_cons, Option.map_some, ← mapCtx_map_some] using ihu₁ d c
    · simpa only [mapCtx, List.map_cons, Option.map_some, ← mapCtx_map_some] using ihu₂ d c
  · intro Γ A u _ ihu d c
    apply HasType.forallI
    have hctx : ctxTyShift0 (mapCtx (tyShift d c) Γ) =
        mapCtx (tyShift d (c + 1)) (ctxTyShift0 Γ) := by
      unfold ctxTyShift0 mapCtx
      rw [List.map_map, List.map_map]
      congr 1
      funext o
      cases o with
      | none => rfl
      | some T =>
          simp only [Function.comp_apply, Option.map_some]
          refine congrArg some ?_
          exact (tyShift_tyShift_comm 1 d 0 c (Nat.zero_le c) T).trans (by
            rw [Nat.add_comm c 1])
    rw [hctx]
    exact ihu d (c + 1)
  · intro Γ A S u _ ihu d c
    have hsub := tyShift_tySubst_ge d 0 c S A
    simp only [Nat.zero_add] at hsub
    rw [hsub]
    exact .forallE (tyShift d c S) (ihu d c)
  · intro Γ As B args v _ _ ihargs ihv d c
    have hmap : (As.map .bang).map (tyShift d c) = (As.map (tyShift d c)).map .bang := by
      simp [List.map_map, Function.comp_def, tyShift]
    refine .softProm (hmap ▸ ihargs d c) ?_
    simpa only [← mapCtx_map_some] using ihv d c
  · intro Γ₁ Γ₂ Γ A C r z u hsp _ _ ihz ihu d c
    refine .multiplex r (ctxSplit_mapCtx _ hsp) (ihz d c) ?_
    simpa only [← mapCtx_replicate_append] using ihu d c
  · intro Γ hn d c; exact .nil (allNone_mapCtx _ hn)
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts d c
    exact .cons (ctxSplit_mapCtx _ hsp) (iht d c) (ihts d c)

/-- Type-variable substitution preserves `HasType` and `HasTypeList`. -/
theorem HasType.tySubst_all :
    (∀ {Γ t A}, HasType Γ t A → ∀ target S,
      HasType (mapCtx (tySubst target S) Γ) t (tySubst target S A)) ∧
    (∀ {Γ ts As}, HasTypeList Γ ts As → ∀ target S,
      HasTypeList (mapCtx (tySubst target S) Γ) ts (As.map (tySubst target S))) := by
  apply HasType.inductWithList
  · intro Γ i A hs target S; exact .var (singleton_mapCtx _ hs)
  · intro Γ hn target S; exact .unitI (allNone_mapCtx _ hn)
  · intro Γ₁ Γ₂ Γ t u C hsp _ _ iht ihu target S
    exact .unitE (ctxSplit_mapCtx _ hsp) (iht target S) (ihu target S)
  · intro Γ A B u _ ihu target S; exact .lolliI (ihu target S)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv target S
    exact .lolliE (ctxSplit_mapCtx _ hsp) (ihu target S) (ihv target S)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv target S
    exact .tensorI (ctxSplit_mapCtx _ hsp) (ihu target S) (ihv target S)
  · intro Γ₁ Γ₂ Γ A B C t u hsp _ _ iht ihu target S
    exact .tensorE (ctxSplit_mapCtx _ hsp) (iht target S) (ihu target S)
  · intro Γ A B t _ iht target S; exact .oplusIL (iht target S)
  · intro Γ A B t _ iht target S; exact .oplusIR (iht target S)
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ hsp _ _ _ _ iht ihenv ihu₁ ihu₂ target S
    refine .oplusE (ctxSplit_mapCtx _ hsp) (iht target S) (ihenv target S) ?_ ?_
    · simpa only [mapCtx, List.map_cons, Option.map_some, ← mapCtx_map_some] using ihu₁ target S
    · simpa only [mapCtx, List.map_cons, Option.map_some, ← mapCtx_map_some] using ihu₂ target S
  · intro Γ A u _ ihu target S
    apply HasType.forallI
    have hctx : ctxTyShift0 (mapCtx (tySubst target S) Γ) =
        mapCtx (tySubst (target + 1) S) (ctxTyShift0 Γ) := by
      unfold ctxTyShift0 mapCtx
      rw [List.map_map, List.map_map]
      congr 1
      funext o
      cases o with
      | none => rfl
      | some T =>
          simp only [Function.comp_apply, Option.map_some]
          exact congrArg some (tyShift_tySubst_le 1 0 target (Nat.zero_le target) S T)
    rw [hctx]
    exact ihu (target + 1) S
  · intro Γ A R u _ ihu target S
    rw [tySubst_tySubst0 target S R A]
    exact .forallE (tySubst target S R) (ihu target S)
  · intro Γ As B args v _ _ ihargs ihv target S
    have hmap : (As.map .bang).map (tySubst target S) =
        (As.map (tySubst target S)).map .bang := by
      simp [List.map_map, Function.comp_def, tySubst]
    refine .softProm (hmap ▸ ihargs target S) ?_
    simpa only [← mapCtx_map_some] using ihv target S
  · intro Γ₁ Γ₂ Γ A C r z u hsp _ _ ihz ihu target S
    refine .multiplex r (ctxSplit_mapCtx _ hsp) (ihz target S) ?_
    simpa only [← mapCtx_replicate_append] using ihu target S
  · intro Γ hn target S; exact .nil (allNone_mapCtx _ hn)
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts target S
    exact .cons (ctxSplit_mapCtx _ hsp) (iht target S) (ihts target S)

/-- Associativity of `CtxSplit`: if `Γ₁ ⋈ Γ₂ = Γ` and `Γ₂₁ ⋈ Γ₂₂ = Γ₂`, then there exists `Δ`
such that `Γ₁ ⋈ Γ₂₁ = Δ` and `Δ ⋈ Γ₂₂ = Γ`. -/
theorem CtxSplit.assoc_right {Γ₁ Γ₂ Γ Γ₂₁ Γ₂₂ : LinCtx}
    (h : CtxSplit Γ₁ Γ₂ Γ) (h₂ : CtxSplit Γ₂₁ Γ₂₂ Γ₂) :
    ∃ Δ : LinCtx, CtxSplit Γ₁ Γ₂₁ Δ ∧ CtxSplit Δ Γ₂₂ Γ := by
  induction h generalizing Γ₂₁ Γ₂₂ with
  | nil =>
      cases h₂
      exact ⟨[], .nil, .nil⟩
  | cons he _ ih =>
      cases h₂ with
      | cons he₂ htl₂ =>
          obtain ⟨Δ, hΔ₁, hΔ₂⟩ := ih htl₂
          cases he with
          | none =>
              cases he₂
              exact ⟨none :: Δ, .cons .none hΔ₁, .cons .none hΔ₂⟩
          | left A =>
              cases he₂
              exact ⟨some A :: Δ, .cons (.left A) hΔ₁, .cons (.left A) hΔ₂⟩
          | right A =>
              cases he₂ with
              | left _ => exact ⟨some A :: Δ, .cons (.right A) hΔ₁, .cons (.left A) hΔ₂⟩
              | right _ => exact ⟨none :: Δ, .cons .none hΔ₁, .cons (.right A) hΔ₂⟩

private theorem ctxSplit_allNone_self {Δ : LinCtx} (h : AllNone Δ) : CtxSplit Δ Δ Δ := by
  induction Δ with
  | nil => exact .nil
  | cons o Δ ih =>
      cases o with
      | none => exact .cons .none (ih h)
      | some _ => cases h

/-- Build a singleton context of length `n` with `some A` at position `i < n` and `none` elsewhere. -/
def mkSingletonCtx : Nat → Nat → SLLTy → LinCtx
  | 0, _, _ => []
  | n + 1, 0, A => some A :: List.replicate n none
  | n + 1, i + 1, A => none :: mkSingletonCtx n i A

private theorem mkSingletonCtx_length : ∀ n i A, (mkSingletonCtx n i A).length = n
  | 0, _, _ => rfl
  | n + 1, 0, _ => by simp [mkSingletonCtx]
  | n + 1, i + 1, A => congrArg Nat.succ (mkSingletonCtx_length n i A)

private theorem mkSingletonCtx_isSingleton : ∀ {n i : Nat} (A : SLLTy), i < n →
    IsSingletonCtx (mkSingletonCtx n i A) i A
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, 0, _, _ => .head (allNone_replicate n)
  | _ + 1, _ + 1, A, hi => .tail (mkSingletonCtx_isSingleton A (Nat.lt_of_succ_lt_succ hi))

/-- Linear substitution typing witness `SubstCtx Γ Δ σ`: partitions target context `Δ` linearly
among the active assumptions of `Γ` so that each `some A` at position `x` in `Γ` types `σ x : A`
in its slice of `Δ`. -/
inductive SubstCtx : LinCtx → LinCtx → (Nat → SLLTerm) → Prop
  | nil {Δ : LinCtx} {σ : Nat → SLLTerm} :
      AllNone Δ → SubstCtx [] Δ σ
  | consNone {Γ Δ : LinCtx} {σ : Nat → SLLTerm} :
      SubstCtx Γ Δ (fun x => σ (x + 1)) →
      SubstCtx (none :: Γ) Δ σ
  | consSome {A : SLLTy} {Γ Δ₁ Δ₂ Δ : LinCtx} {σ : Nat → SLLTerm} :
      CtxSplit Δ₁ Δ₂ Δ →
      HasType Δ₁ (σ 0) A →
      SubstCtx Γ Δ₂ (fun x => σ (x + 1)) →
      SubstCtx (some A :: Γ) Δ σ

private theorem SubstCtx.congr {Γ Δ : LinCtx} {σ₁ σ₂ : Nat → SLLTerm}
    (h : SubstCtx Γ Δ σ₁) (heq : ∀ x, σ₁ x = σ₂ x) : SubstCtx Γ Δ σ₂ := by
  induction h generalizing σ₂ with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone (ih (fun x => heq (x + 1)))
  | consSome hsp ht _ ih =>
      exact .consSome hsp (heq 0 ▸ ht) (ih (fun x => heq (x + 1)))

private theorem SubstCtx.allNone {Γ Δ : LinCtx} {σ : Nat → SLLTerm}
    (h : SubstCtx Γ Δ σ) (hn : AllNone Γ) : AllNone Δ := by
  induction h with
  | nil hΔ => exact hΔ
  | consNone _ ih => exact ih hn
  | consSome _ _ _ _ => cases hn

private theorem SubstCtx.singleton {Γ Δ : LinCtx} {σ : Nat → SLLTerm} {i : Nat} {A : SLLTy}
    (h : SubstCtx Γ Δ σ) (hs : IsSingletonCtx Γ i A) : HasType Δ (σ i) A := by
  induction h generalizing i with
  | nil _ => cases hs
  | consNone _ ih =>
      cases hs with
      | tail hs' => exact ih hs'
  | consSome hsp ht hrest _ =>
      cases hs with
      | head hn =>
          have hnone : AllNone _ := hrest.allNone hn
          have heq := hsp.eq_of_allNone_right hnone
          exact heq ▸ ht

private theorem SubstCtx.split {Γ₁ Γ₂ Γ Δ : LinCtx} {σ : Nat → SLLTerm}
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (hsub : SubstCtx Γ Δ σ) :
    ∃ Δ₁ Δ₂, CtxSplit Δ₁ Δ₂ Δ ∧ SubstCtx Γ₁ Δ₁ σ ∧ SubstCtx Γ₂ Δ₂ σ := by
  induction hsp generalizing Δ σ with
  | nil =>
      cases hsub with
      | nil hn => exact ⟨Δ, Δ, ctxSplit_allNone_self hn, .nil hn, .nil hn⟩
  | cons he _ ih =>
      cases he with
      | none =>
          cases hsub with
          | consNone hrest =>
              obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := ih hrest
              exact ⟨Δ₁, Δ₂, hdsp, .consNone hs₁, .consNone hs₂⟩
      | left A =>
          cases hsub with
          | consSome hd0 ht hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hs₁, hs₂⟩ := ih hrest
              obtain ⟨Δ₁, hd_left, hd_top⟩ := hd0.assoc_right hdr
              exact ⟨Δ₁, Δ_r2, hd_top, .consSome hd_left ht hs₁, .consNone hs₂⟩
      | right A =>
          cases hsub with
          | consSome hd0 ht hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hs₁, hs₂⟩ := ih hrest
              obtain ⟨Δ₂, hd_right, hd_top⟩ := hd0.assoc_right hdr.symm
              exact ⟨Δ_r1, Δ₂, hd_top.symm, .consNone hs₁, .consSome hd_right ht hs₂⟩

/-- Linear variable-renaming context relation `RenameCtx Γ Δ ρ`: maps each `some A` at position
`x` in `Γ` injectively onto `some A` at `ρ x` in `Δ` with no leftover active entries in `Δ`. -/
inductive RenameCtx : LinCtx → LinCtx → (Nat → Nat) → Prop
  | nil {Δ : LinCtx} {ρ : Nat → Nat} :
      AllNone Δ → RenameCtx [] Δ ρ
  | consNone {Γ Δ : LinCtx} {ρ : Nat → Nat} :
      RenameCtx Γ Δ (fun x => ρ (x + 1)) →
      RenameCtx (none :: Γ) Δ ρ
  | consSome {A : SLLTy} {Γ Δ₁ Δ₂ Δ : LinCtx} {ρ : Nat → Nat} :
      CtxSplit Δ₁ Δ₂ Δ →
      IsSingletonCtx Δ₁ (ρ 0) A →
      RenameCtx Γ Δ₂ (fun x => ρ (x + 1)) →
      RenameCtx (some A :: Γ) Δ ρ

private theorem RenameCtx.congr {Γ Δ : LinCtx} {ρ₁ ρ₂ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ₁) (heq : ∀ x, ρ₁ x = ρ₂ x) : RenameCtx Γ Δ ρ₂ := by
  induction h generalizing ρ₂ with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone (ih (fun x => heq (x + 1)))
  | consSome hsp hs _ ih =>
      exact .consSome hsp (heq 0 ▸ hs) (ih (fun x => heq (x + 1)))

private theorem RenameCtx.allNone {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) (hn : AllNone Γ) : AllNone Δ := by
  induction h with
  | nil hΔ => exact hΔ
  | consNone _ ih => exact ih hn
  | consSome _ _ _ _ => cases hn

private theorem RenameCtx.singleton {Γ Δ : LinCtx} {ρ : Nat → Nat} {i : Nat} {A : SLLTy}
    (h : RenameCtx Γ Δ ρ) (hs : IsSingletonCtx Γ i A) : IsSingletonCtx Δ (ρ i) A := by
  induction h generalizing i with
  | nil _ => cases hs
  | consNone _ ih =>
      cases hs with
      | tail hs' => exact ih hs'
  | consSome hsp hs₀ hrest _ =>
      cases hs with
      | head hn =>
          have hnone : AllNone _ := hrest.allNone hn
          have heq := hsp.eq_of_allNone_right hnone
          exact heq ▸ hs₀

private theorem RenameCtx.split {Γ₁ Γ₂ Γ Δ : LinCtx} {ρ : Nat → Nat}
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (hren : RenameCtx Γ Δ ρ) :
    ∃ Δ₁ Δ₂, CtxSplit Δ₁ Δ₂ Δ ∧ RenameCtx Γ₁ Δ₁ ρ ∧ RenameCtx Γ₂ Δ₂ ρ := by
  induction hsp generalizing Δ ρ with
  | nil =>
      cases hren with
      | nil hn => exact ⟨Δ, Δ, ctxSplit_allNone_self hn, .nil hn, .nil hn⟩
  | cons he _ ih =>
      cases he with
      | none =>
          cases hren with
          | consNone hrest =>
              obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := ih hrest
              exact ⟨Δ₁, Δ₂, hdsp, .consNone hr₁, .consNone hr₂⟩
      | left A =>
          cases hren with
          | consSome hd0 hs₀ hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hr₁, hr₂⟩ := ih hrest
              obtain ⟨Δ₁, hd_left, hd_top⟩ := hd0.assoc_right hdr
              exact ⟨Δ₁, Δ_r2, hd_top, .consSome hd_left hs₀ hr₁, .consNone hr₂⟩
      | right A =>
          cases hren with
          | consSome hd0 hs₀ hrest =>
              obtain ⟨Δ_r1, Δ_r2, hdr, hr₁, hr₂⟩ := ih hrest
              obtain ⟨Δ₂, hd_right, hd_top⟩ := hd0.assoc_right hdr.symm
              exact ⟨Δ_r1, Δ₂, hd_top.symm, .consNone hr₁, .consSome hd_right hs₀ hr₂⟩

private theorem RenameCtx.padOne {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx Γ (none :: Δ) (fun x => 1 + ρ x) := by
  induction h with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone ih
  | @consSome A_t _ Δ₁_t _ _ ρ_t hsp hs₀ _ ih =>
      have hs' : IsSingletonCtx (none :: Δ₁_t) (1 + ρ_t 0) A_t := by
        rw [Nat.add_comm 1 (ρ_t 0)]
        exact .tail hs₀
      exact .consSome (.cons .none hsp) hs' ih

private theorem RenameCtx.liftOne (B : SLLTy) {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx (some B :: Γ) (some B :: Δ) (liftRen 1 ρ) := by
  have hsp : CtxSplit (some B :: List.replicate Δ.length none) (none :: Δ) (some B :: Δ) :=
    .cons (.left B) (ctxSplit_none_left Δ)
  have hs₀ : IsSingletonCtx (some B :: List.replicate Δ.length none) (liftRen 1 ρ 0) B :=
    .head (allNone_replicate Δ.length)
  have hrest : RenameCtx Γ (none :: Δ) (fun x => liftRen 1 ρ (x + 1)) :=
    h.padOne.congr fun x => by simp [liftRen]
  exact .consSome hsp hs₀ hrest

private theorem RenameCtx.liftTwo (A B : SLLTy) {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) :
    RenameCtx (some A :: some B :: Γ) (some A :: some B :: Δ) (liftRen 2 ρ) := by
  refine ((h.liftOne B).liftOne A).congr fun x => ?_
  simp only [liftRen]
  by_cases hx0 : x < 1
  · have hx2 : x < 2 := by omega
    simp [hx0, hx2]
  · by_cases hx1 : x - 1 < 1
    · have hx2 : x < 2 := by omega
      have hval : 1 + (x - 1) = x := by omega
      simp [hx0, hx1, hx2, hval]
    · have hx2 : ¬ x < 2 := by omega
      have hsub : x - 1 - 1 = x - 2 := by omega
      have hadd : 1 + (1 + ρ (x - 2)) = 2 + ρ (x - 2) := by omega
      simp [hx0, hx1, hx2, hsub, hadd]

private theorem RenameCtx.liftRep : ∀ (r : Nat) (A : SLLTy) {Γ Δ : LinCtx} {ρ : Nat → Nat},
    RenameCtx Γ Δ ρ →
    RenameCtx (List.replicate r (some A) ++ Γ) (List.replicate r (some A) ++ Δ) (liftRen r ρ)
  | 0, _, _, _, _, h =>
      h.congr fun x => by simp [liftRen]
  | r + 1, A, _, _, ρ, h => by
      have ih := (RenameCtx.liftRep r A h).liftOne A
      refine ih.congr fun x => ?_
      simp only [liftRen]
      by_cases hx0 : x < 1
      · have hxr : x < r + 1 := by omega
        simp [hx0, hxr]
      · by_cases hxr : x - 1 < r
        · have hxr' : x < r + 1 := by omega
          have hval : 1 + (x - 1) = x := by omega
          simp [hx0, hxr, hxr', hval]
        · have hxr' : ¬ x < r + 1 := by omega
          have hsub : x - 1 - r = x - (r + 1) := by omega
          have hadd : 1 + (r + ρ (x - (r + 1))) = r + 1 + ρ (x - (r + 1)) := by omega
          simp [hx0, hxr, hxr', hsub, hadd]

private theorem RenameCtx.tyShift0 {Γ Δ : LinCtx} {ρ : Nat → Nat}
    (h : RenameCtx Γ Δ ρ) : RenameCtx (ctxTyShift0 Γ) (ctxTyShift0 Δ) ρ := by
  induction h with
  | nil hn => exact .nil (allNone_mapCtx _ hn)
  | consNone _ ih => exact .consNone ih
  | consSome hsp hs₀ _ ih =>
      exact .consSome (ctxSplit_mapCtx _ hsp) (singleton_mapCtx _ hs₀) ih

private theorem RenameCtx.id : ∀ Γ : LinCtx, RenameCtx Γ Γ (fun x => x)
  | [] => .nil trivial
  | none :: Γ =>
      .consNone ((RenameCtx.id Γ).padOne.congr fun x => Nat.add_comm 1 x)
  | some A :: Γ =>
      ((RenameCtx.id Γ).liftOne A).congr fun x => by
        simp only [liftRen]
        split <;> omega

/-- Variable renaming preserves `HasType` and `HasTypeList`. -/
theorem HasType.rename_all :
    (∀ {Γ t A}, HasType Γ t A → ∀ {Δ ρ}, RenameCtx Γ Δ ρ → HasType Δ (rename ρ t) A) ∧
    (∀ {Γ ts As}, HasTypeList Γ ts As → ∀ {Δ ρ},
      RenameCtx Γ Δ ρ → HasTypeList Δ (renameList ρ ts) As) := by
  apply HasType.inductWithList
  · intro Γ i A hs Δ ρ hr; exact .var (hr.singleton hs)
  · intro Γ hn Δ ρ hr; exact .unitI (hr.allNone hn)
  · intro Γ₁ Γ₂ Γ t u C hsp _ _ iht ihu Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .unitE hdsp (iht hr₁) (ihu hr₂)
  · intro Γ A B u _ ihu Δ ρ hr
    exact .lolliI (ihu (hr.liftOne A))
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .lolliE hdsp (ihu hr₁) (ihv hr₂)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .tensorI hdsp (ihu hr₁) (ihv hr₂)
  · intro Γ₁ Γ₂ Γ A B C t u hsp _ _ iht ihu Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .tensorE hdsp (iht hr₁) (ihu (hr₂.liftTwo A B))
  · intro Γ A B t _ iht Δ ρ hr; exact .oplusIL (iht hr)
  · intro Γ A B t _ iht Δ ρ hr; exact .oplusIR (iht hr)
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ hsp _ _ hu₁ hu₂ iht ihenv _ _ Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .oplusE hdsp (iht hr₁) (ihenv hr₂) hu₁ hu₂
  · intro Γ A u _ ihu Δ ρ hr
    exact .forallI (ihu hr.tyShift0)
  · intro Γ A S u _ ihu Δ ρ hr
    exact .forallE S (ihu hr)
  · intro Γ As B args v _ hv ihargs _ Δ ρ hr
    exact .softProm (ihargs hr) hv
  · intro Γ₁ Γ₂ Γ A C r z u hsp _ _ ihz ihu Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .multiplex r hdsp (ihz hr₁) (ihu (hr₂.liftRep r A))
  · intro Γ hn Δ ρ hr; exact .nil (hr.allNone hn)
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts Δ ρ hr
    obtain ⟨Δ₁, Δ₂, hdsp, hr₁, hr₂⟩ := hr.split hsp
    exact .cons hdsp (iht hr₁) (ihts hr₂)

/-- Prepending `none` to a linear context types `rename (· + 1) t`. -/
theorem HasType.padOne {Γ : LinCtx} {t : SLLTerm} {A : SLLTy} (ht : HasType Γ t A) :
    HasType (none :: Γ) (rename (· + 1) t) A := by
  have hr : RenameCtx Γ (none :: Γ) (· + 1) :=
    (RenameCtx.id Γ).padOne.congr fun x => Nat.add_comm 1 x
  exact HasType.rename_all.1 ht hr

/-- Prepending `b` `none` entries to a linear context types `rename (· + b) t`. -/
theorem HasType.padRep : ∀ (b : Nat) {Γ : LinCtx} {t : SLLTerm} {A : SLLTy},
    HasType Γ t A → HasType (List.replicate b none ++ Γ) (rename (· + b) t) A
  | 0, _, t, _, ht => by
      simpa [rename_id_all.1 t] using ht
  | b + 1, _, t, _, ht => by
      have ih := (HasType.padRep b ht).padOne
      rw [rename_comp_all.1] at ih
      have heq : rename (fun x => x + b + 1) t = rename (· + (b + 1)) t :=
        rename_congr.1 t _ _ fun x => by omega
      simpa only [List.replicate_succ, List.cons_append, heq] using ih

private theorem SubstCtx.padOne {Γ Δ : LinCtx} {σ : Nat → SLLTerm}
    (h : SubstCtx Γ Δ σ) : SubstCtx Γ (none :: Δ) (fun x => rename (· + 1) (σ x)) := by
  induction h with
  | nil hn => exact .nil hn
  | consNone _ ih => exact .consNone ih
  | consSome hsp ht _ ih =>
      exact .consSome (.cons .none hsp) ht.padOne ih

private theorem SubstCtx.liftOne (B : SLLTy) {Γ Δ : LinCtx} {σ : Nat → SLLTerm}
    (h : SubstCtx Γ Δ σ) : SubstCtx (some B :: Γ) (some B :: Δ) (liftSubst 1 σ) := by
  have hsp : CtxSplit (some B :: List.replicate Δ.length none) (none :: Δ) (some B :: Δ) :=
    .cons (.left B) (ctxSplit_none_left Δ)
  have ht₀ : HasType (some B :: List.replicate Δ.length none) (liftSubst 1 σ 0) B :=
    .var (.head (allNone_replicate Δ.length))
  have hrest : SubstCtx Γ (none :: Δ) (fun x => liftSubst 1 σ (x + 1)) :=
    h.padOne.congr fun x => by simp [liftSubst]
  exact .consSome hsp ht₀ hrest

private theorem SubstCtx.liftTwo (A B : SLLTy) {Γ Δ : LinCtx} {σ : Nat → SLLTerm}
    (h : SubstCtx Γ Δ σ) :
    SubstCtx (some A :: some B :: Γ) (some A :: some B :: Δ) (liftSubst 2 σ) := by
  refine ((h.liftOne B).liftOne A).congr fun x => ?_
  simp only [liftSubst]
  by_cases hx0 : x < 1
  · have hx2 : x < 2 := by omega
    simp [hx0, hx2]
  · by_cases hx1 : x - 1 < 1
    · have hx2 : x < 2 := by omega
      have hxval : x = 1 := by omega
      subst hxval
      rfl
    · have hx2 : ¬ x < 2 := by omega
      have hsub : x - 1 - 1 = x - 2 := by omega
      simp only [hx0, hx1, hx2, ↓reduceIte, hsub, rename_comp_all.1]
      try exact rename_congr.1 _ _ _ fun y => by omega

private theorem SubstCtx.liftRep : ∀ (r : Nat) (A : SLLTy) {Γ Δ : LinCtx} {σ : Nat → SLLTerm},
    SubstCtx Γ Δ σ →
    SubstCtx (List.replicate r (some A) ++ Γ) (List.replicate r (some A) ++ Δ) (liftSubst r σ)
  | 0, _, _, _, _, h =>
      h.congr fun x => by simp [liftSubst, rename_id_all.1]
  | r + 1, A, _, _, σ, h => by
      have ih := (SubstCtx.liftRep r A h).liftOne A
      refine ih.congr fun x => ?_
      simp only [liftSubst]
      by_cases hx0 : x < 1
      · have hxr : x < r + 1 := by omega
        simp [hx0, hxr]
      · by_cases hxr : x - 1 < r
        · have hxr' : x < r + 1 := by omega
          have hval : x - 1 + 1 = x := by omega
          simp [hx0, hxr, hxr', rename, hval]
        · have hxr' : ¬ x < r + 1 := by omega
          have hsub : x - 1 - r = x - (r + 1) := by omega
          simp only [hx0, hxr, hxr', ↓reduceIte, hsub, rename_comp_all.1]
          exact rename_congr.1 _ _ _ fun y => by omega

private theorem SubstCtx.tyShift0 {Γ Δ : LinCtx} {σ : Nat → SLLTerm}
    (h : SubstCtx Γ Δ σ) : SubstCtx (ctxTyShift0 Γ) (ctxTyShift0 Δ) σ := by
  induction h with
  | nil hn => exact .nil (allNone_mapCtx _ hn)
  | consNone _ ih => exact .consNone ih
  | consSome hsp ht _ ih =>
      exact .consSome (ctxSplit_mapCtx _ hsp) (HasType.tyShift_all.1 ht 1 0) ih

private theorem SubstCtx.id : ∀ Γ : LinCtx, SubstCtx Γ Γ SLLTerm.var
  | [] => .nil trivial
  | none :: Γ =>
      .consNone ((SubstCtx.id Γ).padOne.congr fun x => rfl)
  | some A :: Γ => by
      refine ((SubstCtx.id Γ).liftOne A).congr fun x => ?_
      cases x <;> rfl

/-- Master Parallel Substitution Typing Theorem: `SubstCtx Γ Δ σ` transports `HasType Γ t A`
to `HasType Δ (subst σ t) A`. -/
theorem HasType.subst_all :
    (∀ {Γ t A}, HasType Γ t A → ∀ {Δ σ}, SubstCtx Γ Δ σ → HasType Δ (subst σ t) A) ∧
    (∀ {Γ ts As}, HasTypeList Γ ts As → ∀ {Δ σ},
      SubstCtx Γ Δ σ → HasTypeList Δ (substList σ ts) As) := by
  apply HasType.inductWithList
  · intro Γ i A hs Δ σ hsub; exact hsub.singleton hs
  · intro Γ hn Δ σ hsub; exact .unitI (hsub.allNone hn)
  · intro Γ₁ Γ₂ Γ t u C hsp _ _ iht ihu Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .unitE hdsp (iht hs₁) (ihu hs₂)
  · intro Γ A B u _ ihu Δ σ hsub
    exact .lolliI (ihu (hsub.liftOne A))
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .lolliE hdsp (ihu hs₁) (ihv hs₂)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .tensorI hdsp (ihu hs₁) (ihv hs₂)
  · intro Γ₁ Γ₂ Γ A B C t u hsp _ _ iht ihu Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .tensorE hdsp (iht hs₁) (ihu (hs₂.liftTwo A B))
  · intro Γ A B t _ iht Δ σ hsub; exact .oplusIL (iht hsub)
  · intro Γ A B t _ iht Δ σ hsub; exact .oplusIR (iht hsub)
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ hsp _ _ hu₁ hu₂ iht ihenv _ _ Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .oplusE hdsp (iht hs₁) (ihenv hs₂) hu₁ hu₂
  · intro Γ A u _ ihu Δ σ hsub
    exact .forallI (ihu hsub.tyShift0)
  · intro Γ A S u _ ihu Δ σ hsub
    exact .forallE S (ihu hsub)
  · intro Γ As B args v _ hv ihargs _ Δ σ hsub
    exact .softProm (ihargs hsub) hv
  · intro Γ₁ Γ₂ Γ A C r z u hsp _ _ ihz ihu Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .multiplex r hdsp (ihz hs₁) (ihu (hs₂.liftRep r A))
  · intro Γ hn Δ σ hsub; exact .nil (hsub.allNone hn)
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts Δ σ hsub
    obtain ⟨Δ₁, Δ₂, hdsp, hs₁, hs₂⟩ := hsub.split hsp
    exact .cons hdsp (iht hs₁) (ihts hs₂)

private theorem substCtx_of_hasTypeList :
    ∀ {Γ : LinCtx} {env : List SLLTerm} {As : List SLLTy},
      HasTypeList Γ env As →
      SubstCtx (As.map some) Γ (fun i => env[i]?.getD (.var 0))
  | _, [], [], .nil hn => .nil hn
  | _, _ :: _, _ :: _, .cons hsp ht hts =>
      .consSome hsp ht ((substCtx_of_hasTypeList hts).congr fun _ => rfl)

/-- Context block of length `r` activating `none` at `< s` and `some A` at `s ≤ idx < r`. -/
def mkSuffixBlock : Nat → Nat → SLLTy → LinCtx
  | 0, _, _ => []
  | r + 1, 0, A => some A :: mkSuffixBlock r 0 A
  | r + 1, s + 1, A => none :: mkSuffixBlock r s A

private theorem mkSuffixBlock_length : ∀ r s A, (mkSuffixBlock r s A).length = r
  | 0, _, _ => rfl
  | r + 1, 0, A => congrArg Nat.succ (mkSuffixBlock_length r 0 A)
  | r + 1, s + 1, A => congrArg Nat.succ (mkSuffixBlock_length r s A)

private theorem mkSuffixBlock_self (r : Nat) (A : SLLTy) :
    mkSuffixBlock r r A = List.replicate r none := by
  induction r with
  | zero => rfl
  | succ k ih => exact congrArg (none :: ·) ih

private theorem mkSuffixBlock_zero (r : Nat) (A : SLLTy) :
    mkSuffixBlock r 0 A = List.replicate r (some A) := by
  induction r with
  | zero => rfl
  | succ k ih => exact congrArg (some A :: ·) ih

private theorem mkSuffixBlock_split : ∀ {r s : Nat} (A : SLLTy), s < r →
    CtxSplit (mkSingletonCtx r s A) (mkSuffixBlock r (s + 1) A) (mkSuffixBlock r s A)
  | 0, _, _, hs => False.elim (Nat.not_lt_zero _ hs)
  | r + 1, 0, A, _ => by
      have hsp := ctxSplit_none_left (mkSuffixBlock r 0 A)
      rw [mkSuffixBlock_length] at hsp
      exact .cons (.left A) hsp
  | _ + 1, _ + 1, A, hs =>
      .cons .none (mkSuffixBlock_split A (Nat.lt_of_succ_lt_succ hs))

/-- Concatenation of `mkSuffixBlock r s A` across a reversed list of promoted argument types. -/
def multiplexSuffixCtx (r s : Nat) : List SLLTy → LinCtx
  | [] => []
  | A :: RevAs => mkSuffixBlock r s A ++ multiplexSuffixCtx r s RevAs

/-- Concatenation of single-slot `mkSingletonCtx r j A` blocks across a list of types. -/
def multiplexSingleSlice (r j : Nat) : List SLLTy → LinCtx
  | [] => []
  | A :: RevAs => mkSingletonCtx r j A ++ multiplexSingleSlice r j RevAs

private theorem ctxSplit_append {Γ₁ Γ₂ Γ Δ₁ Δ₂ Δ : LinCtx}
    (h₁ : CtxSplit Γ₁ Γ₂ Γ) (h₂ : CtxSplit Δ₁ Δ₂ Δ) :
    CtxSplit (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) (Γ ++ Δ) := by
  induction h₁ with
  | nil => exact h₂
  | cons he _ ih => exact .cons he ih

private theorem isSingletonCtx_append_right {Pre Γ : LinCtx} {i : Nat} {A : SLLTy}
    (hpre : AllNone Pre) (hs : IsSingletonCtx Γ i A) :
    IsSingletonCtx (Pre ++ Γ) (Pre.length + i) A := by
  induction Pre with
  | nil => simpa using hs
  | cons o Pre ih =>
      cases o with
      | none =>
          have ih' := ih hpre
          simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using IsSingletonCtx.tail ih'
      | some _ => cases hpre

private theorem isSingletonCtx_append_left {Γ Post : LinCtx} {i : Nat} {A : SLLTy}
    (hs : IsSingletonCtx Γ i A) (hpost : AllNone Post) :
    IsSingletonCtx (Γ ++ Post) i A := by
  induction hs with
  | head hn => exact .head (allNone_append hn hpost)
  | tail _ ih => exact .tail ih

private theorem multiplexSingleSlice_length (r j : Nat) : ∀ RevAs : List SLLTy,
    (multiplexSingleSlice r j RevAs).length = RevAs.length * r
  | [] => by simp [multiplexSingleSlice]
  | _ :: RevAs => by
      simp only [multiplexSingleSlice, List.length_append, mkSingletonCtx_length,
        multiplexSingleSlice_length r j RevAs, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem multiplexSingleSlice_append (r j : Nat) (Xs Ys : List SLLTy) :
    multiplexSingleSlice r j (Xs ++ Ys) =
      multiplexSingleSlice r j Xs ++ multiplexSingleSlice r j Ys := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
      simp [multiplexSingleSlice, ih, List.append_assoc]

private theorem multiplexSuffixCtx_split (r s : Nat) (hs : s < r) : ∀ RevAs : List SLLTy,
    CtxSplit (multiplexSingleSlice r s RevAs) (multiplexSuffixCtx r (s + 1) RevAs)
      (multiplexSuffixCtx r s RevAs)
  | [] => .nil
  | A :: RevAs =>
      ctxSplit_append (mkSuffixBlock_split A hs) (multiplexSuffixCtx_split r s hs RevAs)

private theorem renameCtx_multiplexSingle (r j : Nat) (hj : j < r) :
    ∀ (As : List SLLTy) (Post : LinCtx), AllNone Post →
      RenameCtx (As.map some) (multiplexSingleSlice r j As.reverse ++ Post)
        (bangCopyRen r As.length j) := by
  intro As
  induction As with
  | nil =>
      intro Post hpost
      exact .nil hpost
  | cons A As ihAs =>
      intro Post hpost
      rw [List.reverse_cons, multiplexSingleSlice_append]
      simp only [multiplexSingleSlice, List.append_nil, List.append_assoc]
      let L := As.length * r
      have hL : (multiplexSingleSlice r j As.reverse).length = L := by
        simp [L, multiplexSingleSlice_length]
      let Δ₁ := List.replicate L none ++ (mkSingletonCtx r j A ++ List.replicate Post.length none)
      let Δ₂ := multiplexSingleSlice r j As.reverse ++ (List.replicate r none ++ Post)
      have hsp₁ : CtxSplit (List.replicate L none) (multiplexSingleSlice r j As.reverse)
          (multiplexSingleSlice r j As.reverse) := by
        have h := ctxSplit_none_left (multiplexSingleSlice r j As.reverse)
        rwa [hL] at h
      have hsp₂ : CtxSplit (mkSingletonCtx r j A) (List.replicate r none) (mkSingletonCtx r j A) := by
        have h := ctxSplit_none_right (mkSingletonCtx r j A)
        rwa [mkSingletonCtx_length] at h
      have hsp₃ : CtxSplit (List.replicate Post.length none) Post Post :=
        ctxSplit_none_left Post
      have hsp : CtxSplit Δ₁ Δ₂
          (multiplexSingleSlice r j As.reverse ++ (mkSingletonCtx r j A ++ Post)) :=
        ctxSplit_append hsp₁ (ctxSplit_append hsp₂ hsp₃)
      have hs_mid : IsSingletonCtx (mkSingletonCtx r j A ++ List.replicate Post.length none) j A :=
        isSingletonCtx_append_left (mkSingletonCtx_isSingleton A hj) (allNone_replicate Post.length)
      have hs₀_raw : IsSingletonCtx Δ₁ (L + j) A := by
        simpa [Δ₁] using isSingletonCtx_append_right (allNone_replicate L) hs_mid
      have hidx : bangCopyRen r (A :: As).length j 0 = L + j := by
        simp [bangCopyRen, L]
      have hs₀ : IsSingletonCtx Δ₁ (bangCopyRen r (A :: As).length j 0) A := hidx ▸ hs₀_raw
      have ih := ihAs (List.replicate r none ++ Post)
        (allNone_append (allNone_replicate r) hpost)
      have hren_eq : ∀ x < As.length,
          bangCopyRen r As.length j x = bangCopyRen r (A :: As).length j (x + 1) := by
        intro x hx
        have hx' : x + 1 < (A :: As).length := by simp; omega
        have hsub : As.length - 1 - x = As.length - (x + 1) := by omega
        simp [bangCopyRen, hx, hx', hsub]
      have hcongr : ∀ {Xs : List SLLTy} {Δ : LinCtx} {ρ₁ ρ₂ : Nat → Nat},
          RenameCtx (Xs.map some) Δ ρ₁ → (∀ x < Xs.length, ρ₁ x = ρ₂ x) →
          RenameCtx (Xs.map some) Δ ρ₂ := by
        intro Xs
        induction Xs with
        | nil => intro Δ ρ₁ ρ₂ hr _; cases hr with | nil hn => exact .nil hn
        | cons X Xs ihX =>
            intro Δ ρ₁ ρ₂ hr heq
            cases hr with
            | consSome hd hs htl =>
                exact .consSome hd (heq 0 (Nat.zero_lt_succ _) ▸ hs)
                  (ihX htl fun x hx => heq (x + 1) (Nat.succ_lt_succ hx))
      exact .consSome hsp hs₀ (hcongr ih hren_eq)

private theorem replicate_append_replicate {α : Type} (m n : Nat) (a : α) :
    List.replicate m a ++ List.replicate n a = List.replicate (m + n) a := by
  induction m with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem multiplexSuffixCtx_self_eq (r : Nat) : ∀ Xs : List SLLTy,
    multiplexSuffixCtx r r Xs = List.replicate (Xs.length * r) none
  | [] => by simp [multiplexSuffixCtx]
  | T :: Ts => by
      simp only [multiplexSuffixCtx, mkSuffixBlock_self, multiplexSuffixCtx_self_eq r Ts,
        replicate_append_replicate, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm r]

private theorem substCtx_bangCopies (r : Nat) (As : List SLLTy) {B : SLLTy} {v : SLLTerm}
    (hv : HasType (As.map some) v B) (Γ_u : LinCtx) :
    ∀ k : Nat, k ≤ r →
      SubstCtx (List.replicate k (some B) ++ Γ_u)
        (multiplexSuffixCtx r (r - k) As.reverse ++ Γ_u)
        (fun x => bangSubstMap r As.length v (x + (r - k))) := by
  intro k hk
  induction k with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, Nat.sub_zero]
      have hpad : ∀ (b : Nat) {Γ Δ : LinCtx} {σ : Nat → SLLTerm},
          SubstCtx Γ Δ σ →
          SubstCtx Γ (List.replicate b none ++ Δ) (fun x => rename (· + b) (σ x)) := by
        intro b
        induction b with
        | zero =>
            intro Γ Δ σ h
            exact h.congr fun x => (rename_id_all.1 (σ x)).symm
        | succ b ihb =>
            intro Γ Δ σ h
            refine (ihb h).padOne.congr fun x => ?_
            rw [rename_comp_all.1]
            exact rename_congr.1 _ _ _ fun y => by omega
      have hpre_eq : multiplexSuffixCtx r r As.reverse = List.replicate (As.length * r) none := by
        simpa using multiplexSuffixCtx_self_eq r As.reverse
      rw [hpre_eq]
      refine (hpad (As.length * r) (SubstCtx.id Γ_u)).congr fun x => ?_
      have hnotlt : ¬ x + r < r := by omega
      have hsub : x + r - r = x := by omega
      simp only [bangSubstMap, rename, hnotlt, ↓reduceIte, hsub]
      exact congrArg SLLTerm.var (Nat.add_comm x (As.length * r))
  | succ b ih =>
      let s := r - (b + 1)
      have hs_lt : s < r := by omega
      have hs_succ : s + 1 = r - b := by omega
      have ihb := ih (by omega)
      rw [← hs_succ] at ihb
      have hsp_pre := multiplexSuffixCtx_split r s hs_lt As.reverse
      have hsp_tot : CtxSplit
          (multiplexSingleSlice r s As.reverse ++ List.replicate Γ_u.length none)
          (multiplexSuffixCtx r (s + 1) As.reverse ++ Γ_u)
          (multiplexSuffixCtx r s As.reverse ++ Γ_u) :=
        ctxSplit_append hsp_pre (ctxSplit_none_left Γ_u)
      have hren := renameCtx_multiplexSingle r s hs_lt As (List.replicate Γ_u.length none)
        (allNone_replicate Γ_u.length)
      have ht₀_raw : HasType (multiplexSingleSlice r s As.reverse ++ List.replicate Γ_u.length none)
          (rename (bangCopyRen r As.length s) v) B :=
        HasType.rename_all.1 hv hren
      have ht₀ : HasType (multiplexSingleSlice r s As.reverse ++ List.replicate Γ_u.length none)
          (bangSubstMap r As.length v (0 + s)) B := by
        simpa [bangSubstMap, hs_lt] using ht₀_raw
      have ihb' : SubstCtx (List.replicate b (some B) ++ Γ_u)
          (multiplexSuffixCtx r (s + 1) As.reverse ++ Γ_u)
          (fun x => bangSubstMap r As.length v (x + 1 + s)) :=
        ihb.congr fun x => by
          have : x + (s + 1) = x + 1 + s := by omega
          rw [this]
      simpa only [List.replicate_succ, List.cons_append] using
        SubstCtx.consSome hsp_tot ht₀ ihb'

private theorem multiplexSuffixCtx_zero_eq (r : Nat) : ∀ Xs : List SLLTy,
    multiplexSuffixCtx r 0 Xs = Xs.flatMap (fun A => List.replicate r (some A))
  | [] => rfl
  | A :: Xs => by
      simp [multiplexSuffixCtx, mkSuffixBlock_zero, multiplexSuffixCtx_zero_eq r Xs]

private theorem wrapLetBangs_preserves_typing (r : Nat) {C : SLLTy} :
    ∀ {As : List SLLTy} {args : List SLLTerm} {Γ_prom Γ_u Γ : LinCtx} (depth : Nat)
      (Pre : LinCtx) (core : SLLTerm),
      Pre.length = depth * r →
      CtxSplit Γ_prom Γ_u Γ →
      HasTypeList Γ_prom args (As.map .bang) →
      HasType (As.reverse.flatMap (fun A => List.replicate r (some A)) ++ Pre ++ Γ_u) core C →
      HasType (Pre ++ Γ) (wrapLetBangs r depth args core) C := by
  intro As
  induction As with
  | nil =>
      intro args Γ_prom Γ_u Γ _ Pre core _ hsp hargs hcore
      cases hargs with
      | nil hn =>
          have heq := hsp.eq_of_allNone_left hn
          subst heq
          simpa [wrapLetBangs] using hcore
  | cons A As ihAs =>
      intro args Γ_prom Γ_u Γ depth Pre core hpreLen hsp hargs hcore
      cases hargs with
      | @cons Γ_s Γ_rest _ s rest _ _ hsp_args hs hrest =>
          obtain ⟨Γ_ru, h1, h2⟩ := hsp.symm.assoc_right hsp_args.symm
          have hsp_mid : CtxSplit Γ_rest Γ_u Γ_ru := h1.symm
          have hsp_outer : CtxSplit Γ_s Γ_ru Γ := h2.symm
          have hsp_pre_outer : CtxSplit
              (List.replicate Pre.length none ++ Γ_s) (Pre ++ Γ_ru) (Pre ++ Γ) :=
            ctxSplit_append (ctxSplit_none_left Pre) hsp_outer
          have hs_pad : HasType (List.replicate Pre.length none ++ Γ_s)
              (rename (· + depth * r) s) (.bang A) :=
            hpreLen ▸ hs.padRep Pre.length
          let Pre' := List.replicate r (some A) ++ Pre
          have hpreLen' : Pre'.length = (depth + 1) * r := by
            simp only [Pre', List.length_append, List.length_replicate, hpreLen, Nat.add_mul,
              Nat.one_mul]
            omega
          have hcore' : HasType
              (As.reverse.flatMap (fun T => List.replicate r (some T)) ++ Pre' ++ Γ_u) core C := by
            simpa only [Pre', List.reverse_cons, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, List.append_assoc] using hcore
          have ih := ihAs (depth + 1) Pre' core hpreLen' hsp_mid hrest hcore'
          exact .multiplex r hsp_pre_outer hs_pad (by simpa only [Pre', List.append_assoc] using ih)

/-- Exponential `betaBang` contraction preserves `SLL2` typing (`HasType`). -/
theorem reduceBang_preserves_typing {Γ₁ Γ₂ Γ : LinCtx} {As : List SLLTy} {B C : SLLTy}
    (r : Nat) {args : List SLLTerm} {v u : SLLTerm}
    (hsp : CtxSplit Γ₁ Γ₂ Γ)
    (hargs : HasTypeList Γ₁ args (As.map .bang))
    (hv : HasType (As.map some) v B)
    (hu : HasType (List.replicate r (some B) ++ Γ₂) u C) :
    HasType Γ (reduceBang r args v u) C := by
  have hlen : args.length = As.length := by
    have h := hargs.length_eq
    simpa using h
  have hsub_raw := substCtx_bangCopies r As hv Γ₂ r (Nat.le_refl r)
  simp only [Nat.sub_self, Nat.add_zero, multiplexSuffixCtx_zero_eq] at hsub_raw
  have hsub : SubstCtx (List.replicate r (some B) ++ Γ₂)
      (As.reverse.flatMap (fun A => List.replicate r (some A)) ++ Γ₂)
      (bangSubstMap r args.length v) := hlen ▸ hsub_raw
  have hcore : HasType (As.reverse.flatMap (fun A => List.replicate r (some A)) ++ [] ++ Γ₂)
      (subst (bangSubstMap r args.length v) u) C := by
    simpa using HasType.subst_all.1 hu hsub
  simpa [reduceBang] using wrapLetBangs_preserves_typing r 0 [] _ (by simp) hsp hargs hcore

/-- **Subject Reduction (`sllStep_preserves_typing`):** Every single-step cut-elimination /
soft β-reduction `SLLStep t t'` preserves `SLL2` linear typing `HasType Γ t A → HasType Γ t' A`. -/
theorem sllStep_preserves_typing :
    (∀ {t t'}, SLLStep t t' → ∀ {Γ A}, HasType Γ t A → HasType Γ t' A) ∧
    (∀ {ts ts'}, SLLStepList ts ts' → ∀ {Γ As}, HasTypeList Γ ts As → HasTypeList Γ ts' As) := by
  apply SLLStep.inductWithList
  · intro u Γ C ht
    cases ht with
    | unitE hsp h1 hu =>
        cases h1 with
        | unitI hn =>
            exact hsp.eq_of_allNone_left hn ▸ hu
  · intro u v _ Γ B ht
    cases ht with
    | lolliE hsp hfn harg =>
        cases hfn with
        | lolliI hu =>
            have hsub : SubstCtx (some _ :: _) Γ (fun x => match x with | 0 => v | n + 1 => .var n) :=
              .consSome hsp.symm harg (SubstCtx.id _)
            exact HasType.subst_all.1 hu hsub
  · intro v₁ v₂ u _ _ Γ C ht
    cases ht with
    | tensorE hsp hp hu =>
        cases hp with
        | tensorI hsp_p hv₁ hv₂ =>
            obtain ⟨Δ_rest, h1, h2⟩ := hsp.symm.assoc_right hsp_p.symm
            have hsub₁ : SubstCtx (some _ :: _) Δ_rest
                (fun x => match x with | 0 => v₂ | n + 1 => .var n) :=
              .consSome h1.symm hv₂ (SubstCtx.id _)
            have hsub : SubstCtx (some _ :: some _ :: _) Γ
                (fun x => match x with | 0 => v₁ | 1 => v₂ | n + 2 => .var n) :=
              .consSome h2.symm hv₁ (hsub₁.congr fun x => by cases x <;> rfl)
            exact HasType.subst_all.1 hu hsub
  · intro env v u₁ u₂ _ _ _ Γ C ht
    cases ht with
    | oplusE hsp hscrut henv hu₁ _ =>
        cases hscrut with
        | oplusIL hv =>
            have hsub : SubstCtx (some _ :: _) Γ (caseSubstMap v env) :=
              .consSome hsp hv (substCtx_of_hasTypeList henv)
            exact HasType.subst_all.1 hu₁ hsub
  · intro env v u₁ u₂ _ _ _ Γ C ht
    cases ht with
    | oplusE hsp hscrut henv _ hu₂ =>
        cases hscrut with
        | oplusIR hv =>
            have hsub : SubstCtx (some _ :: _) Γ (caseSubstMap v env) :=
              .consSome hsp hv (substCtx_of_hasTypeList henv)
            exact HasType.subst_all.1 hu₂ hsub
  · intro u Γ T ht
    cases ht with
    | forallE S hfn =>
        cases hfn with
        | forallI hu =>
            have hsub := HasType.tySubst_all.1 hu 0 S
            have hctx : mapCtx (tySubst 0 S) (ctxTyShift0 Γ) = Γ := by
              unfold mapCtx ctxTyShift0
              rw [List.map_map]
              have hid : (Option.map (tySubst 0 S) ∘ Option.map tyShift0) = id := by
                funext o
                cases o with
                | none => rfl
                | some A => simp [tySubst0_tyShift0]
              rw [hid, List.map_id]
            exact hctx ▸ hsub
  · intro r args v u _ _ Γ C ht
    cases ht with
    | multiplex _ hsp hz hu =>
        cases hz with
        | softProm hargs hv =>
            exact reduceBang_preserves_typing r hsp hargs hv hu
  · intro r z u v Γ C ht
    cases ht with
    | @lolliE Γ₁ Γ₂ _ _ _ _ _ hsp hlb hv =>
        cases hlb with
        | @multiplex Γ₁₁ Γ₁₂ _ A _ _ _ _ hsp1 hz hu =>
            obtain ⟨Δ, hΔ₁, hΔ₂⟩ := hsp.symm.assoc_right hsp1.symm
            have hpad : RenameCtx Γ₂ (List.replicate r none ++ Γ₂) (· + r) := by
              have aux : ∀ k : Nat, RenameCtx Γ₂ (List.replicate k none ++ Γ₂) (· + k) := by
                intro k; induction k with
                | zero => exact (RenameCtx.id Γ₂).congr (fun _ => rfl)
                | succ k ih => exact ih.padOne.congr fun x => by omega
              exact aux r
            have hv' := HasType.rename_all.1 hv hpad
            have hsp_in : CtxSplit (List.replicate r (some A) ++ Γ₁₂)
                (List.replicate r none ++ Γ₂) (List.replicate r (some A) ++ Δ) := by
              have aux : ∀ k : Nat, CtxSplit (List.replicate k (some A) ++ Γ₁₂)
                  (List.replicate k none ++ Γ₂) (List.replicate k (some A) ++ Δ) := by
                intro k; induction k with
                | zero => exact hΔ₁.symm
                | succ k ih => exact .cons (.left A) ih
              exact aux r
            exact .multiplex r hΔ₂.symm hz (.lolliE hsp_in hu hv')
  · intro r z u w Γ C ht
    cases ht with
    | @tensorE Γ₁ Γ₂ _ A_t B_t _ _ _ hsp hlb hw =>
        cases hlb with
        | @multiplex Γ₁₁ Γ₁₂ _ A_b _ _ _ _ hsp1 hz hu =>
            obtain ⟨Δ, hΔ₁, hΔ₂⟩ := hsp.symm.assoc_right hsp1.symm
            have hpad : RenameCtx Γ₂ (List.replicate r none ++ Γ₂) (· + r) := by
              have aux : ∀ k : Nat, RenameCtx Γ₂ (List.replicate k none ++ Γ₂) (· + k) := by
                intro k; induction k with
                | zero => exact (RenameCtx.id Γ₂).congr (fun _ => rfl)
                | succ k ih => exact ih.padOne.congr fun x => by omega
              exact aux r
            have hw' := HasType.rename_all.1 hw (hpad.liftTwo A_t B_t)
            have hsp_in : CtxSplit (List.replicate r (some A_b) ++ Γ₁₂)
                (List.replicate r none ++ Γ₂) (List.replicate r (some A_b) ++ Δ) := by
              have aux : ∀ k : Nat, CtxSplit (List.replicate k (some A_b) ++ Γ₁₂)
                  (List.replicate k none ++ Γ₂) (List.replicate k (some A_b) ++ Δ) := by
                intro k; induction k with
                | zero => exact hΔ₁.symm
                | succ k ih => exact .cons (.left A_b) ih
              exact aux r
            exact .multiplex r hΔ₂.symm hz (.tensorE hsp_in hu hw')
  · intro t t' u _ ih Γ C ht
    cases ht with | unitE hsp h1 h2 => exact .unitE hsp (ih h1) h2
  · intro t u u' _ ih Γ C ht
    cases ht with | unitE hsp h1 h2 => exact .unitE hsp h1 (ih h2)
  · intro u u' _ ih Γ T ht
    cases ht with | lolliI h1 => exact .lolliI (ih h1)
  · intro u u' v _ ih Γ B ht
    cases ht with | lolliE hsp h1 h2 => exact .lolliE hsp (ih h1) h2
  · intro u v v' _ ih Γ B ht
    cases ht with | lolliE hsp h1 h2 => exact .lolliE hsp h1 (ih h2)
  · intro u u' v _ ih Γ T ht
    cases ht with | tensorI hsp h1 h2 => exact .tensorI hsp (ih h1) h2
  · intro u v v' _ ih Γ T ht
    cases ht with | tensorI hsp h1 h2 => exact .tensorI hsp h1 (ih h2)
  · intro t t' u _ ih Γ C ht
    cases ht with | tensorE hsp h1 h2 => exact .tensorE hsp (ih h1) h2
  · intro t u u' _ ih Γ C ht
    cases ht with | tensorE hsp h1 h2 => exact .tensorE hsp h1 (ih h2)
  · intro t t' _ ih Γ T ht
    cases ht with | oplusIL h1 => exact .oplusIL (ih h1)
  · intro t t' _ ih Γ T ht
    cases ht with | oplusIR h1 => exact .oplusIR (ih h1)
  · intro env env' t u₁ u₂ hs ih Γ C ht
    cases ht with | oplusE hsp h1 h2 h3 h4 => exact .oplusE hsp h1 (ih h2) h3 h4
  · intro env t t' u₁ u₂ _ ih Γ C ht
    cases ht with | oplusE hsp h1 h2 h3 h4 => exact .oplusE hsp (ih h1) h2 h3 h4
  · intro env t u₁ u₁' u₂ _ ih Γ C ht
    cases ht with | oplusE hsp h1 h2 h3 h4 => exact .oplusE hsp h1 h2 (ih h3) h4
  · intro env t u₁ u₂ u₂' _ ih Γ C ht
    cases ht with | oplusE hsp h1 h2 h3 h4 => exact .oplusE hsp h1 h2 h3 (ih h4)
  · intro u u' _ ih Γ T ht
    cases ht with | forallI h1 => exact .forallI (ih h1)
  · intro u u' _ ih Γ T ht
    cases ht with | forallE S h1 => exact .forallE S (ih h1)
  · intro args args' v _ ih Γ T ht
    cases ht with | softProm h1 h2 => exact .softProm (ih h1) h2
  · intro args v v' _ ih Γ T ht
    cases ht with | softProm h1 h2 => exact .softProm h1 (ih h2)
  · intro r z z' u _ ih Γ C ht
    cases ht with | multiplex _ hsp h1 h2 => exact .multiplex r hsp (ih h1) h2
  · intro r z u u' _ ih Γ C ht
    cases ht with | multiplex _ hsp h1 h2 => exact .multiplex r hsp h1 (ih h2)
  · intro t t' ts _ ih Γ As hts
    cases hts with | cons hsp h1 h2 => exact .cons hsp (ih h1) h2
  · intro t ts ts' _ ih Γ As hts
    cases hts with | cons hsp h1 h2 => exact .cons hsp h1 (ih h2)

/-- Multi-step reduction `SLLSteps` preserves `SLL2` typing (`HasType`). -/
theorem sllSteps_preserves_typing {Γ : LinCtx} {t t' : SLLTerm} {n : Nat} {A : SLLTy}
    (hs : SLLSteps t n t') (ht : HasType Γ t A) : HasType Γ t' A := by
  induction hs with
  | refl _ => exact ht
  | step h1 _ ih => exact ih (sllStep_preserves_typing.1 h1 ht)

/-! ### Renaming, Parallel Substitution, and Multi-Step Congruence for `SLLStep` -/

private theorem liftRen_comp_k (a b : Nat) (ρ : Nat → Nat) :
    ∀ x, liftRen a (liftRen b ρ) x = liftRen (b + a) ρ x := by
  intro x; simp only [liftRen]
  by_cases h1 : x < a
  · have h2 : x < b + a := by omega
    simp [h1, h2]
  · by_cases h2 : x - a < b
    · have h3 : x < b + a := by omega
      simp [h1, h2, h3]; omega
    · have h3 : ¬ x < b + a := by omega
      have hs : x - a - b = x - (b + a) := by omega
      simp [h1, h2, h3, hs]; omega

private theorem liftSubst_comp_k (a b : Nat) (σ : Nat → SLLTerm) :
    ∀ x, liftSubst a (liftSubst b σ) x = liftSubst (b + a) σ x := by
  intro x; simp only [liftSubst]
  by_cases h1 : x < a
  · have h2 : x < b + a := by omega
    simp [h1, h2]
  · by_cases h2 : x - a < b
    · have h3 : x < b + a := by omega
      simp only [h1, h2, h3, ↓reduceIte, rename]
      exact congrArg SLLTerm.var (by omega)
    · have h3 : ¬ x < b + a := by omega
      have hs : x - a - b = x - (b + a) := by omega
      simp only [h1, h2, h3, ↓reduceIte, hs, rename_comp_all.1]
      exact rename_congr.1 (σ (x - (b + a))) _ _ fun y => by omega

/-- Identity substitution `SLLTerm.var` acts as the identity on all `SLLTerm`s. -/
theorem subst_id_all :
    (∀ t : SLLTerm, subst SLLTerm.var t = t) ∧
    (∀ ts : List SLLTerm, substList SLLTerm.var ts = ts) := by
  refine ⟨fun t => ?_, fun ts => ?_⟩
  · change subst (fun x => SLLTerm.var (id x)) t = t
    rw [← rename_eq_subst.1 t id]; exact rename_id_all.1 t
  · change substList (fun x => SLLTerm.var (id x)) ts = ts
    rw [← rename_eq_subst.2 ts id]; exact rename_id_all.2 ts

/-- Composition law for parallel substitution on `SLLTerm`s. -/
theorem subst_comp_all :
    (∀ (t : SLLTerm) (σ₁ σ₂ : Nat → SLLTerm),
      subst σ₁ (subst σ₂ t) = subst (fun x => subst σ₁ (σ₂ x)) t) ∧
    (∀ (ts : List SLLTerm) (σ₁ σ₂ : Nat → SLLTerm),
      substList σ₁ (substList σ₂ ts) = substList (fun x => subst σ₁ (σ₂ x)) ts) := by
  have hlift : ∀ (k : Nat) (σ₁ σ₂ : Nat → SLLTerm) (x : Nat),
      subst (liftSubst k σ₁) (liftSubst k σ₂ x) = liftSubst k (fun y => subst σ₁ (σ₂ y)) x := by
    intro k σ₁ σ₂ x
    simp only [liftSubst]
    by_cases hx : x < k
    · simp [hx, subst, liftSubst]
    · simp only [hx, ↓reduceIte, subst_rename_all.1, rename_subst_all.1]
      apply subst_congr.1; intro y
      have hny : ¬ y + k < k := by omega
      simp [liftSubst, hny]
  apply SLLTerm.inductWithList
  · intros; rfl
  · intros; rfl
  · intro s u ihs ihu σ₁ σ₂; simp [subst, ihs, ihu]
  · intro u ihu σ₁ σ₂
    simp only [subst, ihu]; congr 1; exact subst_congr.1 u _ _ (hlift 1 σ₁ σ₂)
  · intro u v ihu ihv σ₁ σ₂; simp [subst, ihu, ihv]
  · intro u v ihu ihv σ₁ σ₂; simp [subst, ihu, ihv]
  · intro s u ihs ihu σ₁ σ₂
    simp only [subst, ihs, ihu]; congr 1; exact subst_congr.1 u _ _ (hlift 2 σ₁ σ₂)
  · intro s ihs σ₁ σ₂; simp [subst, ihs]
  · intro s ihs σ₁ σ₂; simp [subst, ihs]
  · intro env s u₁ u₂ ihe ihs _ _ σ₁ σ₂; simp [subst, ihe, ihs]
  · intro u ihu σ₁ σ₂; simp [subst, ihu]
  · intro u ihu σ₁ σ₂; simp [subst, ihu]
  · intro args v iha _ σ₁ σ₂; simp [subst, iha]
  · intro r z u ihz ihu σ₁ σ₂
    simp only [subst, ihz, ihu]; congr 1; exact subst_congr.1 u _ _ (hlift r σ₁ σ₂)
  · intros; rfl
  · intro t ts iht ihts σ₁ σ₂; simp [substList, iht, ihts]

private theorem occCount_rename_lift (k : Nat) (ρ : Nat → Nat) :
    (∀ (t : SLLTerm) (i : Nat), i < k → occCount i (rename (liftRen k ρ) t) = occCount i t) ∧
    (∀ (ts : List SLLTerm) (i : Nat), i < k → occCountList i (renameList (liftRen k ρ) ts) = occCountList i ts) := by
  have haux :
      (∀ (t : SLLTerm) (m : Nat) (ρ' : Nat → Nat) (i : Nat),
        i < m → occCount i (rename (liftRen m ρ') t) = occCount i t) ∧
      (∀ (ts : List SLLTerm) (m : Nat) (ρ' : Nat → Nat) (i : Nat),
        i < m → occCountList i (renameList (liftRen m ρ') ts) = occCountList i ts) := by
    apply SLLTerm.inductWithList
    · intro x m ρ' i hi
      simp only [rename, occCount, liftRen]
      by_cases hx : x < m
      · simp [hx]
      · have hne1 : i ≠ m + ρ' (x - m) := by omega
        have hne2 : i ≠ x := by omega
        simp [hx, hne1, hne2, Nat.add_comm]
    · intros; rfl
    · intro t u iht ihu m ρ' i hi; simp [rename, occCount, iht m ρ' i hi, ihu m ρ' i hi]
    · intro u ihu m ρ' i hi
      simp only [rename, occCount]
      rw [rename_congr.1 u _ (liftRen (m + 1) ρ') (liftRen_comp_k 1 m ρ')]
      exact ihu (m + 1) ρ' (i + 1) (by omega)
    · intro u v ihu ihv m ρ' i hi; simp [rename, occCount, ihu m ρ' i hi, ihv m ρ' i hi]
    · intro u v ihu ihv m ρ' i hi; simp [rename, occCount, ihu m ρ' i hi, ihv m ρ' i hi]
    · intro t u iht ihu m ρ' i hi
      simp only [rename, occCount, iht m ρ' i hi]
      rw [rename_congr.1 u _ (liftRen (m + 2) ρ') (liftRen_comp_k 2 m ρ')]
      rw [ihu (m + 2) ρ' (i + 2) (by omega)]
    · intro t iht m ρ' i hi; exact iht m ρ' i hi
    · intro t iht m ρ' i hi; exact iht m ρ' i hi
    · intro env t u₁ u₂ ihe iht _ _ m ρ' i hi
      simp [rename, occCount, ihe m ρ' i hi, iht m ρ' i hi]
    · intro u ihu m ρ' i hi; exact ihu m ρ' i hi
    · intro u ihu m ρ' i hi; exact ihu m ρ' i hi
    · intro args v iha _ m ρ' i hi; exact iha m ρ' i hi
    · intro r z u ihz ihu m ρ' i hi
      simp only [rename, occCount, ihz m ρ' i hi]
      rw [rename_congr.1 u _ (liftRen (m + r) ρ') (liftRen_comp_k r m ρ')]
      rw [ihu (m + r) ρ' (i + r) (by omega)]
    · intros; rfl
    · intro t ts iht ihts m ρ' i hi; simp [renameList, occCountList, iht m ρ' i hi, ihts m ρ' i hi]
  exact ⟨fun t i hi => haux.1 t k ρ i hi, fun ts i hi => haux.2 ts k ρ i hi⟩

private theorem rename_subst1 (ρ : Nat → Nat) (v u : SLLTerm) :
    rename ρ (subst1 v u) = subst1 (rename ρ v) (rename (liftRen 1 ρ) u) := by
  simp only [subst1, rename_subst_all.1, subst_rename_all.1]
  apply subst_congr.1
  intro x; cases x with
  | zero => simp [liftRen]
  | succ n =>
      simp only [liftRen, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel, rename]
      rw [Nat.add_comm 1 (ρ n)]

private theorem rename_subst2 (ρ : Nat → Nat) (v₁ v₂ u : SLLTerm) :
    rename ρ (subst2 v₁ v₂ u) = subst2 (rename ρ v₁) (rename ρ v₂) (rename (liftRen 2 ρ) u) := by
  simp only [subst2, rename_subst_all.1, subst_rename_all.1]
  apply subst_congr.1
  intro x; cases x with
  | zero => simp [liftRen]
  | succ y => cases y with
    | zero => simp [liftRen]
    | succ n =>
        simp only [liftRen, show ¬ n + 2 < 2 by omega, ↓reduceIte,
          show n + 2 - 2 = n by omega, rename]
        rw [Nat.add_comm 2 (ρ n)]

private theorem rename_substCase (ρ : Nat → Nat) (v : SLLTerm) (env : List SLLTerm) (u : SLLTerm)
    (hc : closedAt (env.length + 1) u = true) :
    rename ρ (substCase v env u) = substCase (rename ρ v) (renameList ρ env) u := by
  simp only [substCase, rename_subst_all.1]
  let env' := renameList ρ env
  have hlen : env'.length = env.length := by
    dsimp only [env']; induction env with | nil => rfl | cons _ _ ih => simp [renameList, ih]
  have hget : ∀ (es : List SLLTerm) (i : Nat), i < es.length →
      (let xs := renameList ρ es; xs[i]?).getD (.var 0) = rename ρ (es[i]?.getD (.var 0)) := by
    intro es; induction es with
    | nil => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
    | cons e es ih =>
        intro i hi; cases i with
        | zero => rfl
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)
  apply subst_congr_below.1 u (env.length + 1) _ _ hc
  intro x hx; cases x with
  | zero => rfl
  | succ i =>
      have hi : i < env.length := by omega
      cases he : env[i]? with
      | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp he; omega)
      | some e =>
          cases hre : env'[i]? with
          | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp hre; omega)
          | some e' =>
              have hg := hget env i hi; change env'[i]?.getD (.var 0) = _ at hg
              rw [he, hre] at hg; simp only [Option.getD_some] at hg
              simp [caseSubstMap, env', he, hre, hg]

private theorem rename_wrapLetBangs (r : Nat) :
    ∀ (depth : Nat) (args : List SLLTerm) (ρ : Nat → Nat) (core : SLLTerm),
      rename (liftRen (depth * r) ρ) (wrapLetBangs r depth args core) =
        wrapLetBangs r depth (renameList ρ args) (rename (liftRen ((depth + args.length) * r) ρ) core)
  | depth, [], ρ, core => by simp [wrapLetBangs, renameList]
  | depth, a :: as, ρ, core => by
      simp only [wrapLetBangs, renameList, rename, List.length_cons]
      have ha : rename (liftRen (depth * r) ρ) (rename (· + depth * r) a) =
          rename (· + depth * r) (rename ρ a) := by
        rw [rename_comp_all.1, rename_comp_all.1]
        apply rename_congr.1; intro x
        have hnot : ¬ x + depth * r < depth * r := by omega
        simp [liftRen, hnot, Nat.add_sub_cancel, Nat.add_comm]
      have hlift : liftRen r (liftRen (depth * r) ρ) = liftRen ((depth + 1) * r) ρ := by
        funext x
        rw [liftRen_comp_k r (depth * r) ρ x]
        have heq : depth * r + r = (depth + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
        rw [heq]
      rw [ha, hlift, rename_wrapLetBangs r (depth + 1) as ρ core]
      have heq : depth + 1 + as.length = depth + (as.length + 1) := by omega
      rw [heq]

private theorem rename_reduceBang (r : Nat) (ρ : Nat → Nat) (args : List SLLTerm) (v u : SLLTerm)
    (hc : closedAt args.length v = true) :
    rename ρ (reduceBang r args v u) = reduceBang r (renameList ρ args) v (rename (liftRen r ρ) u) := by
  have hlen : (renameList ρ args).length = args.length := by
    induction args with | nil => rfl | cons _ _ ih => simp [renameList, ih]
  have h0 : liftRen (0 * r) ρ = ρ := by funext x; simp [liftRen]
  have hwrap := rename_wrapLetBangs r 0 args ρ (subst (bangSubstMap r args.length v) u)
  rw [h0, Nat.zero_add] at hwrap
  simp only [reduceBang, hwrap, hlen]
  congr 1
  rw [rename_subst_all.1, subst_rename_all.1]
  apply subst_congr.1
  intro x
  by_cases hx : x < r
  · simp only [bangSubstMap, liftRen, hx, ↓reduceIte, rename_comp_all.1]
    rw [rename_eq_subst.1, rename_eq_subst.1]
    apply subst_congr_below.1 v args.length _ _ hc
    intro y hy
    have hlt : bangCopyRen r args.length x y < args.length * r := by
      simp only [bangCopyRen, hy, ↓reduceIte]
      have h1 : args.length - 1 - y + 1 ≤ args.length := by omega
      have h2 := Nat.mul_le_mul_right r h1
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    simp [liftRen, hlt]
  · have hnot : ¬ r + ρ (x - r) < r := by omega
    have hnot2 : ¬ args.length * r + (x - r) < args.length * r := by omega
    have hsub1 : r + ρ (x - r) - r = ρ (x - r) := by omega
    have hsub2 : args.length * r + (x - r) - args.length * r = x - r := by omega
    simp only [bangSubstMap, liftRen, hx, hnot, hnot2, hsub1, hsub2, ↓reduceIte, rename]

/-- Renaming stability of one-step `SLLStep` reduction. -/
theorem sllStep_rename :
    (∀ {t t'}, SLLStep t t' → ∀ ρ : Nat → Nat, SLLStep (rename ρ t) (rename ρ t')) ∧
    (∀ {ts ts'}, SLLStepList ts ts' → ∀ ρ : Nat → Nat, SLLStepList (renameList ρ ts) (renameList ρ ts')) := by
  apply SLLStep.inductWithList
  · intro u ρ; exact .betaUnit
  · intro u v h0 ρ
    rw [rename_subst1]
    exact .betaLam (by rw [occCount_rename_lift 1 ρ |>.1 u 0 (by omega)]; exact h0)
  · intro v₁ v₂ u h0 h1 ρ
    rw [rename_subst2]
    exact .betaPair
      (by rw [occCount_rename_lift 2 ρ |>.1 u 0 (by omega)]; exact h0)
      (by rw [occCount_rename_lift 2 ρ |>.1 u 1 (by omega)]; exact h1)
  · intro env v u₁ u₂ h0 he hc ρ
    rw [rename_substCase ρ v env u₁ hc]
    have hlen : (renameList ρ env).length = env.length := by
      induction env with | nil => rfl | cons _ _ ih => simp [renameList, ih]
    exact .betaInl h0 (by simpa [hlen] using he) (by simpa [hlen] using hc)
  · intro env v u₁ u₂ h0 he hc ρ
    rw [rename_substCase ρ v env u₂ hc]
    have hlen : (renameList ρ env).length = env.length := by
      induction env with | nil => rfl | cons _ _ ih => simp [renameList, ih]
    exact .betaInr h0 (by simpa [hlen] using he) (by simpa [hlen] using hc)
  · intro u ρ; exact .betaTy
  · intro r args v u hr hc ρ
    rw [rename_reduceBang r ρ args v u hc]
    have hlen : (renameList ρ args).length = args.length := by
      induction args with | nil => rfl | cons _ _ ih => simp [renameList, ih]
    exact .betaBang (fun i hi => by rw [occCount_rename_lift r ρ |>.1 u i hi]; exact hr i hi)
      (by simpa [hlen] using hc)
  · intro r z u v ρ
    simp only [rename]
    have hv : rename (liftRen r ρ) (rename (· + r) v) = rename (· + r) (rename ρ v) := by
      rw [rename_comp_all.1, rename_comp_all.1]
      apply rename_congr.1; intro x
      simp only [Function.comp_apply, liftRen, show ¬ x + r < r by omega, ↓reduceIte,
        Nat.add_sub_cancel]; omega
    rw [hv]; exact .commBangApp
  · intro r z u w ρ
    simp only [rename]
    have hw : rename (liftRen 2 (liftRen r ρ)) (rename (liftRen 2 (· + r)) w) =
        rename (liftRen 2 (· + r)) (rename (liftRen 2 ρ) w) := by
      rw [rename_comp_all.1, rename_comp_all.1]
      apply rename_congr.1; intro x
      simp only [Function.comp_apply, liftRen]
      by_cases hx : x < 2
      · simp [hx]
      · simp only [hx, ↓reduceIte, show ¬ 2 + (x - 2 + r) < 2 by omega,
          show 2 + (x - 2 + r) - 2 = x - 2 + r by omega, show ¬ x - 2 + r < r by omega,
          Nat.add_sub_cancel, show ¬ 2 + ρ (x - 2) < 2 by omega,
          show 2 + ρ (x - 2) - 2 = ρ (x - 2) by omega]
        omega
    rw [hw]; exact .commBangPair
  · intro _ _ _ _ ih ρ; exact .stepLetUnitL (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepLetUnitR (ih ρ)
  · intro _ _ _ ih ρ; exact .stepLam (ih _)
  · intro _ _ _ _ ih ρ; exact .stepAppL (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepAppR (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepPairL (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepPairR (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepLetPairL (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepLetPairR (ih _)
  · intro _ _ _ ih ρ; exact .stepInl (ih ρ)
  · intro _ _ _ ih ρ; exact .stepInr (ih ρ)
  · intro _ _ _ _ _ _ ih ρ; exact .stepCaseEnv (ih ρ)
  · intro _ _ _ _ _ _ ih ρ; exact .stepCaseScrut (ih ρ)
  · intro _ _ _ _ _ hs _ _; exact .stepCaseL hs
  · intro _ _ _ _ _ hs _ _; exact .stepCaseR hs
  · intro _ _ _ ih ρ; exact .stepTLam (ih ρ)
  · intro _ _ _ ih ρ; exact .stepTApp (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepPromoteArgs (ih ρ)
  · intro _ _ _ hs _ _; exact .stepPromoteBody hs
  · intro _ _ _ _ _ ih ρ; exact .stepBangScrut (ih ρ)
  · intro _ _ _ _ _ ih ρ; exact .stepBangBody (ih _)
  · intro _ _ _ _ ih ρ; exact .head (ih ρ)
  · intro _ _ _ _ ih ρ; exact .tail (ih ρ)

/-- Transitivity of multi-step `SLLSteps`. -/
theorem sllSteps_trans {t₁ t₂ t₃ : SLLTerm} {m n : Nat}
    (h₁ : SLLSteps t₁ m t₂) (h₂ : SLLSteps t₂ n t₃) : SLLSteps t₁ (m + n) t₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h₂)

/-- Lift a one-step `SLLStep` into a 1-step `SLLSteps`. -/
theorem sllSteps_single {t t' : SLLTerm} (h : SLLStep t t') : SLLSteps t 1 t' :=
  .step h (.refl t')

/-- Multi-step renaming stability of `SLLSteps`. -/
theorem sllSteps_rename {t t' : SLLTerm} {n : Nat} (ρ : Nat → Nat)
    (h : SLLSteps t n t') : SLLSteps (rename ρ t) n (rename ρ t') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (sllStep_rename.1 hs ρ) ih

/-- Multi-step congruence lemmas for all `SLLTerm` constructors. -/
theorem sllSteps_letUnitL {s s' u : SLLTerm} {n : Nat} (h : SLLSteps s n s') :
    SLLSteps (.letUnit s u) n (.letUnit s' u) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLetUnitL hs) ih

/-- Multi-step congruence on the body of `letUnit`. -/
theorem sllSteps_letUnitR {s u u' : SLLTerm} {n : Nat} (h : SLLSteps u n u') :
    SLLSteps (.letUnit s u) n (.letUnit s u') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLetUnitR hs) ih

/-- Multi-step congruence under `lam`. -/
theorem sllSteps_lam {u u' : SLLTerm} {n : Nat} (h : SLLSteps u n u') :
    SLLSteps (.lam u) n (.lam u') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLam hs) ih

/-- Multi-step congruence on the function of `app`. -/
theorem sllSteps_appL {u u' v : SLLTerm} {n : Nat} (h : SLLSteps u n u') :
    SLLSteps (.app u v) n (.app u' v) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepAppL hs) ih

/-- Multi-step congruence on the argument of `app`. -/
theorem sllSteps_appR {u v v' : SLLTerm} {n : Nat} (h : SLLSteps v n v') :
    SLLSteps (.app u v) n (.app u v') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepAppR hs) ih

/-- Multi-step congruence on the left component of `pair`. -/
theorem sllSteps_pairL {u u' v : SLLTerm} {n : Nat} (h : SLLSteps u n u') :
    SLLSteps (.pair u v) n (.pair u' v) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepPairL hs) ih

/-- Multi-step congruence on the right component of `pair`. -/
theorem sllSteps_pairR {u v v' : SLLTerm} {n : Nat} (h : SLLSteps v n v') :
    SLLSteps (.pair u v) n (.pair u v') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepPairR hs) ih

/-- Multi-step congruence on the scrutinee of `letPair`. -/
theorem sllSteps_letPairL {s s' u : SLLTerm} {n : Nat} (h : SLLSteps s n s') :
    SLLSteps (.letPair s u) n (.letPair s' u) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLetPairL hs) ih

/-- Multi-step congruence on the body of `letPair`. -/
theorem sllSteps_letPairR {s u u' : SLLTerm} {n : Nat} (h : SLLSteps u n u') :
    SLLSteps (.letPair s u) n (.letPair s u') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLetPairR hs) ih

/-- Multi-step congruence under `inl`. -/
theorem sllSteps_inl {s s' : SLLTerm} {n : Nat} (h : SLLSteps s n s') :
    SLLSteps (.inl s) n (.inl s') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepInl hs) ih

/-- Multi-step congruence under `inr`. -/
theorem sllSteps_inr {s s' : SLLTerm} {n : Nat} (h : SLLSteps s n s') :
    SLLSteps (.inr s) n (.inr s') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepInr hs) ih

/-- Multi-step congruence on the scrutinee of `caseSum`. -/
theorem sllSteps_caseScrut {env : List SLLTerm} {s s' u₁ u₂ : SLLTerm} {n : Nat}
    (h : SLLSteps s n s') : SLLSteps (.caseSum env s u₁ u₂) n (.caseSum env s' u₁ u₂) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepCaseScrut hs) ih

/-- Multi-step congruence on the left branch of `caseSum`. -/
theorem sllSteps_caseL {env : List SLLTerm} {s u₁ u₁' u₂ : SLLTerm} {n : Nat}
    (h : SLLSteps u₁ n u₁') : SLLSteps (.caseSum env s u₁ u₂) n (.caseSum env s u₁' u₂) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepCaseL hs) ih

/-- Multi-step congruence on the right branch of `caseSum`. -/
theorem sllSteps_caseR {env : List SLLTerm} {s u₁ u₂ u₂' : SLLTerm} {n : Nat}
    (h : SLLSteps u₂ n u₂') : SLLSteps (.caseSum env s u₁ u₂) n (.caseSum env s u₁ u₂') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepCaseR hs) ih

/-- Multi-step congruence under `tLam`. -/
theorem sllSteps_tLam {u u' : SLLTerm} {n : Nat} (h : SLLSteps u n u') :
    SLLSteps (.tLam u) n (.tLam u') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepTLam hs) ih

/-- Multi-step congruence under `tApp`. -/
theorem sllSteps_tApp {u u' : SLLTerm} {n : Nat} (h : SLLSteps u n u') :
    SLLSteps (.tApp u) n (.tApp u') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepTApp hs) ih

/-- Multi-step congruence on the body of `promote`. -/
theorem sllSteps_promoteBody {args : List SLLTerm} {v v' : SLLTerm} {n : Nat}
    (h : SLLSteps v n v') : SLLSteps (.promote args v) n (.promote args v') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepPromoteBody hs) ih

/-- Multi-step congruence on the scrutinee of `letBang`. -/
theorem sllSteps_bangScrut {r : Nat} {z z' u : SLLTerm} {n : Nat} (h : SLLSteps z n z') :
    SLLSteps (.letBang r z u) n (.letBang r z' u) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepBangScrut hs) ih

/-- Multi-step congruence on the body of `letBang`. -/
theorem sllSteps_bangBody {r : Nat} {z u u' : SLLTerm} {n : Nat} (h : SLLSteps u n u') :
    SLLSteps (.letBang r z u) n (.letBang r z u') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepBangBody hs) ih

/-- Multi-step reduction on `List SLLTerm`. -/
inductive SLLStepsList : List SLLTerm → Nat → List SLLTerm → Prop
  | refl (ts : List SLLTerm) : SLLStepsList ts 0 ts
  | step {ts₁ ts₂ ts₃ : List SLLTerm} {n : Nat} :
      SLLStepList ts₁ ts₂ → SLLStepsList ts₂ n ts₃ → SLLStepsList ts₁ (n + 1) ts₃

/-- Transitivity of multi-step list reduction `SLLStepsList`. -/
theorem sllStepsList_trans {a b c : List SLLTerm} {m n : Nat}
    (h₁ : SLLStepsList a m b) (h₂ : SLLStepsList b n c) : SLLStepsList a (m + n) c := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h₂)

/-- Multi-step list congruence for `cons`. -/
theorem sllStepsList_cons {t t' : SLLTerm} {ts ts' : List SLLTerm} {m n : Nat}
    (ht : SLLSteps t m t') (hts : SLLStepsList ts n ts') :
    SLLStepsList (t :: ts) (m + n) (t' :: ts') := by
  have h1 : SLLStepsList (t :: ts) m (t' :: ts) := by
    clear hts
    induction ht with | refl => exact .refl _ | step hs _ ih => exact .step (.head hs) ih
  have h2 : SLLStepsList (t' :: ts) n (t' :: ts') := by
    clear h1 ht
    induction hts with | refl => exact .refl _ | step hs _ ih => exact .step (.tail hs) ih
  exact sllStepsList_trans h1 h2

/-- Multi-step congruence on the environment list of `caseSum`. -/
theorem sllSteps_caseEnv {env env' : List SLLTerm} {s u₁ u₂ : SLLTerm} {n : Nat}
    (h : SLLStepsList env n env') : SLLSteps (.caseSum env s u₁ u₂) n (.caseSum env' s u₁ u₂) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepCaseEnv hs) ih

/-- Multi-step congruence on the argument list of `promote`. -/
theorem sllSteps_promoteArgs {args args' : List SLLTerm} {v : SLLTerm} {n : Nat}
    (h : SLLStepsList args n args') : SLLSteps (.promote args v) n (.promote args' v) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepPromoteArgs hs) ih

/-- Single-step argument-list congruence through `wrapLetBangs`. -/
theorem sllSteps_wrapLetBangs_args (r : Nat) :
    ∀ (depth : Nat) {args args' : List SLLTerm} (core : SLLTerm),
      SLLStepList args args' →
      SLLStep (wrapLetBangs r depth args core) (wrapLetBangs r depth args' core)
  | depth, _, _, _, .head hs => .stepBangScrut (sllStep_rename.1 hs (· + depth * r))
  | depth, _, _, core, .tail hs => .stepBangBody (sllSteps_wrapLetBangs_args r (depth + 1) core hs)

/-- Multi-step core congruence through `wrapLetBangs`. -/
theorem sllSteps_wrapLetBangs_core (r : Nat) :
    ∀ (depth : Nat) (args : List SLLTerm) {core core' : SLLTerm} {n : Nat},
      SLLSteps core n core' →
      SLLSteps (wrapLetBangs r depth args core) n (wrapLetBangs r depth args core')
  | _, [], _, _, _, h => h
  | depth, _ :: rest, _, _, _, h =>
      sllSteps_bangBody (sllSteps_wrapLetBangs_core r (depth + 1) rest h)

/-- Pointwise multi-step reduction under parallel substitution `subst`. -/
theorem sllSteps_subst_pointwise :
    (∀ (t : SLLTerm) {σ₁ σ₂ : Nat → SLLTerm},
      (∀ x, ∃ n, SLLSteps (σ₁ x) n (σ₂ x)) →
      ∃ n, SLLSteps (subst σ₁ t) n (subst σ₂ t)) ∧
    (∀ (ts : List SLLTerm) {σ₁ σ₂ : Nat → SLLTerm},
      (∀ x, ∃ n, SLLSteps (σ₁ x) n (σ₂ x)) →
      ∃ n, SLLStepsList (substList σ₁ ts) n (substList σ₂ ts)) := by
  have hlift : ∀ (k : Nat) {σ₁ σ₂ : Nat → SLLTerm},
      (∀ x, ∃ n, SLLSteps (σ₁ x) n (σ₂ x)) →
      ∀ x, ∃ n, SLLSteps (liftSubst k σ₁ x) n (liftSubst k σ₂ x) := by
    intro k σ₁ σ₂ h x
    by_cases hx : x < k
    · exact ⟨0, by simp [liftSubst, hx]; exact .refl _⟩
    · obtain ⟨n, hn⟩ := h (x - k)
      exact ⟨n, by simp [liftSubst, hx]; exact sllSteps_rename (· + k) hn⟩
  apply SLLTerm.inductWithList
  · intro x σ₁ σ₂ h; exact h x
  · intros; exact ⟨0, .refl _⟩
  · intro s u ihs ihu σ₁ σ₂ h
    obtain ⟨m, hm⟩ := ihs h; obtain ⟨n, hn⟩ := ihu h
    exact ⟨m + n, sllSteps_trans (sllSteps_letUnitL hm) (sllSteps_letUnitR hn)⟩
  · intro u ihu σ₁ σ₂ h
    obtain ⟨n, hn⟩ := ihu (hlift 1 h); exact ⟨n, sllSteps_lam hn⟩
  · intro u v ihu ihv σ₁ σ₂ h
    obtain ⟨m, hm⟩ := ihu h; obtain ⟨n, hn⟩ := ihv h
    exact ⟨m + n, sllSteps_trans (sllSteps_appL hm) (sllSteps_appR hn)⟩
  · intro u v ihu ihv σ₁ σ₂ h
    obtain ⟨m, hm⟩ := ihu h; obtain ⟨n, hn⟩ := ihv h
    exact ⟨m + n, sllSteps_trans (sllSteps_pairL hm) (sllSteps_pairR hn)⟩
  · intro s u ihs ihu σ₁ σ₂ h
    obtain ⟨m, hm⟩ := ihs h; obtain ⟨n, hn⟩ := ihu (hlift 2 h)
    exact ⟨m + n, sllSteps_trans (sllSteps_letPairL hm) (sllSteps_letPairR hn)⟩
  · intro s ihs σ₁ σ₂ h; obtain ⟨n, hn⟩ := ihs h; exact ⟨n, sllSteps_inl hn⟩
  · intro s ihs σ₁ σ₂ h; obtain ⟨n, hn⟩ := ihs h; exact ⟨n, sllSteps_inr hn⟩
  · intro env s u₁ u₂ ihe ihs _ _ σ₁ σ₂ h
    obtain ⟨m, hm⟩ := ihe h; obtain ⟨n, hn⟩ := ihs h
    exact ⟨m + n, sllSteps_trans (sllSteps_caseEnv hm) (sllSteps_caseScrut hn)⟩
  · intro u ihu σ₁ σ₂ h; obtain ⟨n, hn⟩ := ihu h; exact ⟨n, sllSteps_tLam hn⟩
  · intro u ihu σ₁ σ₂ h; obtain ⟨n, hn⟩ := ihu h; exact ⟨n, sllSteps_tApp hn⟩
  · intro args v iha _ σ₁ σ₂ h; obtain ⟨n, hn⟩ := iha h; exact ⟨n, sllSteps_promoteArgs hn⟩
  · intro r z u ihz ihu σ₁ σ₂ h
    obtain ⟨m, hm⟩ := ihz h; obtain ⟨n, hn⟩ := ihu (hlift r h)
    exact ⟨m + n, sllSteps_trans (sllSteps_bangScrut hm) (sllSteps_bangBody hn)⟩
  · intros; exact ⟨0, .refl _⟩
  · intro t ts iht ihts σ₁ σ₂ h
    obtain ⟨m, hm⟩ := iht h; obtain ⟨n, hn⟩ := ihts h
    exact ⟨m + n, sllStepsList_cons hm hn⟩

private theorem occCount_rename_shift (k : Nat) :
    (∀ (t : SLLTerm) (i : Nat), i < k → occCount i (rename (· + k) t) = 0) ∧
    (∀ (ts : List SLLTerm) (i : Nat), i < k → occCountList i (renameList (· + k) ts) = 0) := by
  have hm :
      (∀ (t : SLLTerm) (m d : Nat) (i : Nat),
        m ≤ i → i < m + d → occCount i (rename (liftRen m (· + d)) t) = 0) ∧
      (∀ (ts : List SLLTerm) (m d : Nat) (i : Nat),
        m ≤ i → i < m + d → occCountList i (renameList (liftRen m (· + d)) ts) = 0) := by
    apply SLLTerm.inductWithList
    · intro x m d i h1 h2
      simp only [rename, occCount, liftRen]
      by_cases hx : x < m
      · have hne : i ≠ x := by omega
        simp [hx, hne]
      · have hne : i ≠ m + (d + (x - m)) := by omega
        simp [hx, hne, Nat.add_comm]
    · intros; rfl
    · intro s u ihs ihu m d i h1 h2; simp [rename, occCount, ihs m d i h1 h2, ihu m d i h1 h2]
    · intro u ihu m d i h1 h2
      simp only [rename, occCount]
      rw [rename_congr.1 u _ (liftRen (m + 1) (· + d)) (liftRen_comp_k 1 m (· + d))]
      exact ihu (m + 1) d (i + 1) (by omega) (by omega)
    · intro u v ihu ihv m d i h1 h2; simp [rename, occCount, ihu m d i h1 h2, ihv m d i h1 h2]
    · intro u v ihu ihv m d i h1 h2; simp [rename, occCount, ihu m d i h1 h2, ihv m d i h1 h2]
    · intro s u ihs ihu m d i h1 h2
      simp only [rename, occCount, ihs m d i h1 h2]
      rw [rename_congr.1 u _ (liftRen (m + 2) (· + d)) (liftRen_comp_k 2 m (· + d))]
      simp [ihu (m + 2) d (i + 2) (by omega) (by omega)]
    · intro s ihs m d i h1 h2; exact ihs m d i h1 h2
    · intro s ihs m d i h1 h2; exact ihs m d i h1 h2
    · intro env s u₁ u₂ ihe ihs _ _ m d i h1 h2; simp [rename, occCount, ihe m d i h1 h2, ihs m d i h1 h2]
    · intro u ihu m d i h1 h2; exact ihu m d i h1 h2
    · intro u ihu m d i h1 h2; exact ihu m d i h1 h2
    · intro args v iha _ m d i h1 h2; exact iha m d i h1 h2
    · intro r z u ihz ihu m d i h1 h2
      simp only [rename, occCount, ihz m d i h1 h2]
      rw [rename_congr.1 u _ (liftRen (m + r) (· + d)) (liftRen_comp_k r m (· + d))]
      simp [ihu (m + r) d (i + r) (by omega) (by omega)]
    · intros; rfl
    · intro t ts iht ihts m d i h1 h2; simp [renameList, occCountList, iht m d i h1 h2, ihts m d i h1 h2]
  have h0 : liftRen 0 (· + k) = (· + k) := by funext x; simp [liftRen]
  exact ⟨fun t i hi => by rw [← h0]; exact hm.1 t 0 k i (Nat.zero_le _) (by omega),
    fun ts i hi => by rw [← h0]; exact hm.2 ts 0 k i (Nat.zero_le _) (by omega)⟩

private theorem occCount_subst_lift (k : Nat) (σ : Nat → SLLTerm) :
    (∀ (t : SLLTerm) (i : Nat), i < k → occCount i (subst (liftSubst k σ) t) = occCount i t) ∧
    (∀ (ts : List SLLTerm) (i : Nat), i < k → occCountList i (substList (liftSubst k σ) ts) = occCountList i ts) := by
  have hm :
      (∀ (t : SLLTerm) (m : Nat) (σ' : Nat → SLLTerm) (i : Nat),
        i < m → occCount i (subst (liftSubst m σ') t) = occCount i t) ∧
      (∀ (ts : List SLLTerm) (m : Nat) (σ' : Nat → SLLTerm) (i : Nat),
        i < m → occCountList i (substList (liftSubst m σ') ts) = occCountList i ts) := by
    apply SLLTerm.inductWithList
    · intro x m σ' i hi
      simp only [subst, liftSubst]
      by_cases hx : x < m
      · simp [hx]
      · have hne : i ≠ x := by omega
        simp [hx, occCount, hne, occCount_rename_shift m |>.1 (σ' (x - m)) i hi]
    · intros; rfl
    · intro s u ihs ihu m σ' i hi; simp [subst, occCount, ihs m σ' i hi, ihu m σ' i hi]
    · intro u ihu m σ' i hi
      simp only [subst, occCount]
      rw [subst_congr.1 u _ (liftSubst (m + 1) σ') (liftSubst_comp_k 1 m σ')]
      exact ihu (m + 1) σ' (i + 1) (by omega)
    · intro u v ihu ihv m σ' i hi; simp [subst, occCount, ihu m σ' i hi, ihv m σ' i hi]
    · intro u v ihu ihv m σ' i hi; simp [subst, occCount, ihu m σ' i hi, ihv m σ' i hi]
    · intro s u ihs ihu m σ' i hi
      simp only [subst, occCount, ihs m σ' i hi]
      rw [subst_congr.1 u _ (liftSubst (m + 2) σ') (liftSubst_comp_k 2 m σ')]
      rw [ihu (m + 2) σ' (i + 2) (by omega)]
    · intro s ihs m σ' i hi; exact ihs m σ' i hi
    · intro s ihs m σ' i hi; exact ihs m σ' i hi
    · intro env s u₁ u₂ ihe ihs _ _ m σ' i hi; simp [subst, occCount, ihe m σ' i hi, ihs m σ' i hi]
    · intro u ihu m σ' i hi; exact ihu m σ' i hi
    · intro u ihu m σ' i hi; exact ihu m σ' i hi
    · intro args v iha _ m σ' i hi; exact iha m σ' i hi
    · intro r z u ihz ihu m σ' i hi
      simp only [subst, occCount, ihz m σ' i hi]
      rw [subst_congr.1 u _ (liftSubst (m + r) σ') (liftSubst_comp_k r m σ')]
      rw [ihu (m + r) σ' (i + r) (by omega)]
    · intros; rfl
    · intro t ts iht ihts m σ' i hi; simp [substList, occCountList, iht m σ' i hi, ihts m σ' i hi]
  exact ⟨fun t i hi => hm.1 t k σ i hi, fun ts i hi => hm.2 ts k σ i hi⟩

private theorem subst_subst1 (σ : Nat → SLLTerm) (v u : SLLTerm) :
    subst σ (subst1 v u) = subst1 (subst σ v) (subst (liftSubst 1 σ) u) := by
  simp only [subst1, subst_comp_all.1]
  apply subst_congr.1; intro x
  cases x with
  | zero => simp [liftSubst, subst]
  | succ n =>
      simp only [liftSubst, Nat.not_lt_zero, show ¬ n + 1 < 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel, subst, subst_rename_all.1]
      exact (subst_id_all.1 (σ n)).symm

private theorem subst_subst2 (σ : Nat → SLLTerm) (v₁ v₂ u : SLLTerm) :
    subst σ (subst2 v₁ v₂ u) = subst2 (subst σ v₁) (subst σ v₂) (subst (liftSubst 2 σ) u) := by
  simp only [subst2, subst_comp_all.1]
  apply subst_congr.1; intro x
  cases x with
  | zero => simp [liftSubst, subst]
  | succ y => cases y with
    | zero => simp [liftSubst, subst]
    | succ n =>
        simp only [liftSubst, show ¬ n + 2 < 2 by omega, ↓reduceIte,
          show n + 2 - 2 = n by omega, subst, subst_rename_all.1]
        exact (subst_id_all.1 (σ n)).symm

private theorem subst_substCase (σ : Nat → SLLTerm) (v : SLLTerm) (env : List SLLTerm) (u : SLLTerm)
    (hc : closedAt (env.length + 1) u = true) :
    subst σ (substCase v env u) = substCase (subst σ v) (substList σ env) u := by
  simp only [substCase, subst_comp_all.1]
  let env' := substList σ env
  have hlen : env'.length = env.length := by
    dsimp only [env']; induction env with | nil => rfl | cons _ _ ih => simp [substList, ih]
  have hget : ∀ (es : List SLLTerm) (i : Nat), i < es.length →
      (let xs := substList σ es; xs[i]?).getD (.var 0) = subst σ (es[i]?.getD (.var 0)) := by
    intro es; induction es with
    | nil => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
    | cons e es ih =>
        intro i hi; cases i with | zero => rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)
  apply subst_congr_below.1 u (env.length + 1) _ _ hc
  intro x hx; cases x with
  | zero => rfl
  | succ i =>
      have hi : i < env.length := by omega
      cases he : env[i]? with
      | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp he; omega)
      | some e =>
          cases hse : env'[i]? with
          | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp hse; omega)
          | some e' =>
              have hg := hget env i hi; change env'[i]?.getD (.var 0) = _ at hg
              rw [he, hse] at hg; simp only [Option.getD_some] at hg
              simp [caseSubstMap, env', he, hse, hg]

private theorem subst_wrapLetBangs (r : Nat) :
    ∀ (depth : Nat) (args : List SLLTerm) (σ : Nat → SLLTerm) (core : SLLTerm),
      subst (liftSubst (depth * r) σ) (wrapLetBangs r depth args core) =
        wrapLetBangs r depth (substList σ args) (subst (liftSubst ((depth + args.length) * r) σ) core)
  | depth, [], σ, core => by simp [wrapLetBangs, substList]
  | depth, a :: as, σ, core => by
      simp only [wrapLetBangs, substList, subst, List.length_cons]
      have ha : subst (liftSubst (depth * r) σ) (rename (· + depth * r) a) =
          rename (· + depth * r) (subst σ a) := by
        rw [subst_rename_all.1, rename_subst_all.1]
        apply subst_congr.1; intro x
        have hnot : ¬ x + depth * r < depth * r := by omega
        simp [liftSubst, hnot]
      have hlift : liftSubst r (liftSubst (depth * r) σ) = liftSubst ((depth + 1) * r) σ := by
        funext x
        rw [liftSubst_comp_k r (depth * r) σ x]
        have heq : depth * r + r = (depth + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
        rw [heq]
      rw [ha, hlift, subst_wrapLetBangs r (depth + 1) as σ core]
      have heq : depth + 1 + as.length = depth + (as.length + 1) := by omega
      rw [heq]

private theorem subst_reduceBang (r : Nat) (σ : Nat → SLLTerm) (args : List SLLTerm) (v u : SLLTerm)
    (hc : closedAt args.length v = true) :
    subst σ (reduceBang r args v u) = reduceBang r (substList σ args) v (subst (liftSubst r σ) u) := by
  have hlen : (substList σ args).length = args.length := by
    induction args with | nil => rfl | cons _ _ ih => simp [substList, ih]
  have h0 : liftSubst (0 * r) σ = σ := by
    funext x; simp [liftSubst, rename_id_all.1]
  have hwrap := subst_wrapLetBangs r 0 args σ (subst (bangSubstMap r args.length v) u)
  rw [h0, Nat.zero_add] at hwrap
  simp only [reduceBang, hwrap, hlen]
  congr 1
  rw [subst_comp_all.1, subst_comp_all.1]
  apply subst_congr.1; intro x
  by_cases hx : x < r
  · simp only [bangSubstMap, liftSubst, hx, ↓reduceIte, subst, subst_rename_all.1]
    rw [rename_eq_subst.1 v (bangCopyRen r args.length x)]
    apply subst_congr_below.1 v args.length _ _ hc
    intro y hy
    have hlt : bangCopyRen r args.length x y < args.length * r := by
      simp only [bangCopyRen, hy, ↓reduceIte]
      have h1 : args.length - 1 - y + 1 ≤ args.length := by omega
      have h2 := Nat.mul_le_mul_right r h1
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    simp [liftSubst, hlt]
  · have hnot : ¬ args.length * r + (x - r) < args.length * r := by omega
    have hsub : args.length * r + (x - r) - args.length * r = x - r := by omega
    simp only [bangSubstMap, liftSubst, hx, hnot, hsub, ↓reduceIte, subst, subst_rename_all.1]
    rw [rename_eq_subst.1]
    apply subst_congr.1; intro y
    have hny : ¬ y + r < r := by omega
    simp only [bangSubstMap, hny, ↓reduceIte, Nat.add_sub_cancel]
    exact congrArg SLLTerm.var (Nat.add_comm _ _)

/-- Parallel substitution commutes with single-step `SLLStep` reduction. -/
theorem sllStep_subst :
    (∀ {t t'}, SLLStep t t' → ∀ σ : Nat → SLLTerm, SLLStep (subst σ t) (subst σ t')) ∧
    (∀ {ts ts'}, SLLStepList ts ts' → ∀ σ : Nat → SLLTerm, SLLStepList (substList σ ts) (substList σ ts')) := by
  apply SLLStep.inductWithList
  · intro u σ; exact .betaUnit
  · intro u v h0 σ
    rw [subst_subst1]
    exact .betaLam (by rw [occCount_subst_lift 1 σ |>.1 u 0 (by omega)]; exact h0)
  · intro v₁ v₂ u h0 h1 σ
    rw [subst_subst2]
    exact .betaPair
      (by rw [occCount_subst_lift 2 σ |>.1 u 0 (by omega)]; exact h0)
      (by rw [occCount_subst_lift 2 σ |>.1 u 1 (by omega)]; exact h1)
  · intro env v u₁ u₂ h0 he hc σ
    rw [subst_substCase σ v env u₁ hc]
    have hlen : (substList σ env).length = env.length := by
      induction env with | nil => rfl | cons _ _ ih => simp [substList, ih]
    exact .betaInl h0 (by simpa [hlen] using he) (by simpa [hlen] using hc)
  · intro env v u₁ u₂ h0 he hc σ
    rw [subst_substCase σ v env u₂ hc]
    have hlen : (substList σ env).length = env.length := by
      induction env with | nil => rfl | cons _ _ ih => simp [substList, ih]
    exact .betaInr h0 (by simpa [hlen] using he) (by simpa [hlen] using hc)
  · intro u σ; exact .betaTy
  · intro r args v u hr hc σ
    rw [subst_reduceBang r σ args v u hc]
    have hlen : (substList σ args).length = args.length := by
      induction args with | nil => rfl | cons _ _ ih => simp [substList, ih]
    exact .betaBang (fun i hi => by rw [occCount_subst_lift r σ |>.1 u i hi]; exact hr i hi)
      (by simpa [hlen] using hc)
  · intro r z u v σ
    simp only [subst]
    have hv : subst (liftSubst r σ) (rename (· + r) v) = rename (· + r) (subst σ v) := by
      rw [subst_rename_all.1, rename_subst_all.1]
      apply subst_congr.1; intro x
      simp only [Function.comp_apply, liftSubst, show ¬ x + r < r by omega, ↓reduceIte,
        Nat.add_sub_cancel]
    rw [hv]; exact .commBangApp
  · intro r z u w σ
    simp only [subst]
    have hw : subst (liftSubst 2 (liftSubst r σ)) (rename (liftRen 2 (· + r)) w) =
        rename (liftRen 2 (· + r)) (subst (liftSubst 2 σ) w) := by
      rw [subst_rename_all.1, rename_subst_all.1]
      apply subst_congr.1; intro x
      simp only [Function.comp_apply, liftRen, liftSubst]
      by_cases hx : x < 2
      · simp [hx, rename, liftRen]
      · simp only [hx, ↓reduceIte, show ¬ 2 + (x - 2 + r) < 2 by omega,
          show 2 + (x - 2 + r) - 2 = x - 2 + r by omega, show ¬ x - 2 + r < r by omega,
          Nat.add_sub_cancel, rename_comp_all.1]
        apply rename_congr.1; intro y
        simp only [Function.comp_apply, liftRen, show ¬ y + 2 < 2 by omega, ↓reduceIte]; omega
    rw [hw]; exact .commBangPair
  · intro _ _ _ _ ih σ; exact .stepLetUnitL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetUnitR (ih σ)
  · intro _ _ _ ih σ; exact .stepLam (ih _)
  · intro _ _ _ _ ih σ; exact .stepAppL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepAppR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepPairL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepPairR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetPairL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetPairR (ih _)
  · intro _ _ _ ih σ; exact .stepInl (ih σ)
  · intro _ _ _ ih σ; exact .stepInr (ih σ)
  · intro _ _ _ _ _ _ ih σ; exact .stepCaseEnv (ih σ)
  · intro _ _ _ _ _ _ ih σ; exact .stepCaseScrut (ih σ)
  · intro _ _ _ _ _ hs _ _; exact .stepCaseL hs
  · intro _ _ _ _ _ hs _ _; exact .stepCaseR hs
  · intro _ _ _ ih σ; exact .stepTLam (ih σ)
  · intro _ _ _ ih σ; exact .stepTApp (ih σ)
  · intro _ _ _ _ ih σ; exact .stepPromoteArgs (ih σ)
  · intro _ _ _ hs _ _; exact .stepPromoteBody hs
  · intro _ _ _ _ _ ih σ; exact .stepBangScrut (ih σ)
  · intro _ _ _ _ _ ih σ; exact .stepBangBody (ih _)
  · intro _ _ _ _ ih σ; exact .head (ih σ)
  · intro _ _ _ _ ih σ; exact .tail (ih σ)


end PNP.SoftLinearLogic
